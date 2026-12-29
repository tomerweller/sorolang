//! Test values keep enough of their declarations to distinguish records from
//! maps and variant payloads from ordinary tuple fields with identical XDR.
use super::*;
use crate::ir::Contract;
use std::borrow::Cow;

#[derive(Clone)]
pub(super) enum Binding {
    Wire(ScVal, Type),
    Sequence(Vec<Self>, Option<Layout>),
    Map {
        record: bool,
        entries: Vec<(Self, Self)>,
    },
}

impl From<ScVal> for Binding {
    fn from(value: ScVal) -> Self {
        Self::Wire(value, Type::Val)
    }
}

// A typed value can also be compared with a hand-written wire fixture. Use
// the known layout on either side, never the shape of a tuple alone.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Layout {
    Union,
    Invocation,
    Event,
}

fn matching_events<'a>(
    c: &'a Contract,
    topics: &[ScVal],
) -> impl Iterator<Item = &'a syntax::Event> {
    c.events.values().filter(move |e| {
        e.prefix.len() + e.topics == topics.len()
            && e.prefix
                .iter()
                .zip(topics)
                .all(|(name, t)| matches!(t, ScVal::Symbol(s) if s.0.as_slice() == name.as_bytes()))
    })
}

impl Layout {
    // Only read the tag, target or emitter and its topics. In particular,
    // comparing two methods doesn't require serializing both child trees.
    fn same_case(self, x: &[Binding], y: &[Binding], c: &Contract) -> Result<bool> {
        let (Some(a), Some(b)) = (x.first(), y.first()) else {
            return Ok(false);
        };
        if a.as_value()? != b.as_value()? {
            return Ok(false);
        }
        if self == Self::Union {
            return Ok(true);
        }
        let (Some(a), Some(b)) = (x.get(1), y.get(1)) else {
            return Ok(false);
        };
        let (a, b) = (a.as_value()?, b.as_value()?);
        if self == Self::Invocation {
            return Ok(a == b);
        }
        let (ScVal::Vec(Some(a)), ScVal::Vec(Some(b))) = (&*a, &*b) else {
            return Ok(false);
        };
        let prefix = |topics: &[ScVal]| {
            matching_events(c, topics)
                .map(|e| e.prefix.len())
                .max()
                .unwrap_or_else(|| usize::from(matches!(topics.first(), Some(ScVal::Symbol(_)))))
        };
        Ok(a.len() == b.len() && a[..prefix(a)] == b[..prefix(b)])
    }
}

fn check_integer_tag(x: &Type, value: &ScVal) -> Result<()> {
    if x.is_integer()
        && let Some(y) = scalar_type(value)
        && y.is_integer()
        && x != &y
    {
        return Err(format!(
            "cannot compare {x} and {y}; use env::same_value for exact host equality"
        ));
    }
    Ok(())
}

impl Binding {
    pub(super) fn sequence(items: Vec<Self>) -> Self {
        Self::Sequence(items, None)
    }

    // `some` has no wrapper in XDR. Its payload keeps the declared wire type.
    fn wire_type(mut ty: &Type) -> &Type {
        while let Type::Optional(inner) = ty {
            ty = inner;
        }
        ty
    }

    pub(super) fn present(self) -> Option<Self> {
        (!matches!(self, Self::Wire(ScVal::Void, _))).then_some(self)
    }

    pub(super) fn typed(value: ScVal, ty: &Type) -> Self {
        Self::Wire(value, Self::wire_type(ty).clone())
    }

    // Restore declarations only for matching local observations. Raw emits
    // and custom auth scopes may carry values outside the declared schema.
    fn observed(v: ScVal, ty: &Type, c: &Contract) -> Self {
        if matches_type(c, &v, ty) {
            Self::typed(v, ty)
        } else {
            v.into()
        }
    }

    pub(super) fn event(value: ScVal, local: Option<&ContractId>, c: &Contract) -> Self {
        let ScVal::Vec(Some(v)) = value else {
            return value.into();
        };
        let schema = match v.as_slice() {
            [
                ScVal::Address(ScAddress::Contract(id)),
                ScVal::Vec(Some(topics)),
                _,
            ] if Some(id) == local => {
                let mut events = matching_events(c, topics);
                events.next().filter(|_| events.next().is_none())
            }
            _ => None,
        };
        let Some(schema) = schema else {
            return Self::Sequence(
                v.0.into_iter().map(Into::into).collect(),
                Some(Layout::Event),
            );
        };
        let (topics, fields) = schema.fields.split_at(schema.topics);
        let items = v
            .0
            .into_iter()
            .enumerate()
            .map(|(i, item)| match (i, schema.format, item) {
                (1, _, ScVal::Vec(Some(xs))) => Self::fields(xs, topics, schema.prefix.len(), c),
                (2, syntax::EventFormat::Vec, ScVal::Vec(Some(xs))) => {
                    Self::fields(xs, fields, 0, c)
                }
                (2, syntax::EventFormat::Single, data) if !fields.is_empty() => {
                    Self::observed(data, &fields[0].1, c)
                }
                (2, syntax::EventFormat::Map, ScVal::Map(Some(m))) => Self::Map {
                    record: false,
                    entries: m
                        .0
                        .into_iter()
                        .map(|e| {
                            let ty = named_field(fields, &e.key).unwrap_or(&Type::Val);
                            (e.key.into(), Self::observed(e.val, ty, c))
                        })
                        .collect(),
                },
                (_, _, item) => item.into(),
            })
            .collect();
        Self::Sequence(items, Some(Layout::Event))
    }

    pub(super) fn fields(
        items: ScVec,
        fields: &[(String, Type)],
        offset: usize,
        c: &Contract,
    ) -> Self {
        let mut types = vec![Type::Symbol; offset];
        types.extend(fields.iter().map(|(_, ty)| ty.clone()));
        Self::observed(ScVal::Vec(Some(items)), &Type::Tuple(types), c)
    }

    fn vector(&self) -> bool {
        matches!(
            self,
            Self::Sequence(..) | Self::Wire(ScVal::Vec(Some(_)), _)
        )
    }

    // Preserve invocation boundaries in a supplied child tree, even when
    // the children are raw vectors. The host already supplies these directly.
    pub(super) fn children(self, c: &Contract) -> Self {
        let value = self.unpack(c);
        let Self::Sequence(items, _) = value else {
            return value;
        };
        Self::sequence(
            items
                .into_iter()
                .map(|v| match v.unpack(c) {
                    Self::Sequence(xs, None) => Self::invocation(xs, c),
                    other => other,
                })
                .collect(),
        )
    }

    fn invocation(mut args: Vec<Self>, c: &Contract) -> Self {
        if args.len() == 4 {
            let children = args.pop().unwrap();
            args.push(children.children(c));
        }
        Self::Sequence(args, Some(Layout::Invocation))
    }

    pub(super) fn observation(name: &str, mut args: Vec<Self>, c: &Contract) -> Result<Self> {
        use Binding::Wire;
        use ScVal::{Address, Symbol};
        match (name, args.as_slice()) {
            (helper::event, [Wire(Address(_), _), topics, _]) if topics.vector() => {
                Ok(Self::Sequence(args, Some(Layout::Event)))
            }
            (
                helper::auth,
                [
                    Wire(Address(_), _),
                    Wire(Address(_), _),
                    Wire(Symbol(_), _),
                    values,
                    children @ ..,
                ],
            ) if values.vector()
                && matches!(children, [] | [_])
                && children.iter().all(Self::vector) =>
            {
                let who = args.remove(0);
                if args.len() == 3 {
                    args.push(Self::sequence(vec![]));
                }
                Ok(Self::sequence(vec![who, Self::invocation(args, c)]))
            }
            _ => Err(format!(
                "unknown helper or invalid arguments for @env::{name}"
            )),
        }
    }

    // A collection update has the same type requirements as a typed let.
    // Raw fixtures can mix types and keep their individual bindings.
    pub(super) fn checked(self, c: &Contract, ty: Option<&Type>) -> Result<Self> {
        let Some(ty) = ty else { return Ok(self) };
        let v = self.value()?;
        if !ty.valid(c) || !matches_type(c, &v, ty) {
            return Err(format!("expected {ty}, found {}", format_scval(&v)));
        }
        Ok(Self::typed(v, ty))
    }

    // A typed record update may omit optional fields but cannot introduce
    // keys outside its declaration.
    pub(super) fn checked_update(self, c: &Contract, ty: Option<&Type>) -> Result<Self> {
        if let (Some(Type::Named(name)), Self::Map { entries, .. }) = (ty, &self)
            && let Some(fields) = c.records.get(name)
        {
            for (key, _) in entries {
                let value = key.clone().value()?;
                let ScVal::Symbol(symbol) = value else {
                    return Err(format!(
                        "expected {name}, found {}",
                        format_scval(&self.clone().value()?)
                    ));
                };
                if !fields
                    .iter()
                    .any(|(field, _)| field.as_bytes() == symbol.0.as_slice())
                {
                    return Err(format!(
                        "expected {name}, found {}",
                        format_scval(&self.clone().value()?)
                    ));
                }
            }
        }
        self.checked(c, ty)
    }

    pub(super) fn value(self) -> Result<ScVal> {
        match self {
            Self::Wire(v, _) => Ok(v),
            Self::Sequence(items, _) => {
                vector(items.into_iter().map(Self::value).collect::<Result<_>>()?)
            }
            Self::Map { entries, .. } => {
                let entries = entries
                    .into_iter()
                    .map(|(key, val)| {
                        Ok(ScMapEntry {
                            key: key.value()?,
                            val: val.value()?,
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                Ok(ScVal::Map(Some(entries.try_into().map_err(err)?)))
            }
        }
    }

    fn as_value(&self) -> Result<Cow<'_, ScVal>> {
        match self {
            Self::Wire(v, _) => Ok(Cow::Borrowed(v)),
            _ => self.clone().value().map(Cow::Owned),
        }
    }

    pub(super) fn map(entries: Vec<(Self, Self)>) -> Result<Self> {
        let mut sorted = BTreeMap::new();
        for (key, value) in entries {
            sorted.insert(key.clone().value()?, (key, value));
        }
        Ok(Self::Map {
            record: false,
            entries: sorted.into_values().collect(),
        })
    }

    // Open just the outer collection. Preserve the order and keys of raw XDR.
    pub(super) fn unpack(self, c: &Contract) -> Self {
        match self {
            Self::Wire(ScVal::Map(Some(m)), ty) => {
                let fields = ty.name().and_then(|n| c.records.get(n));
                let entries =
                    m.0.into_iter()
                        .map(|e| {
                            let (key, value) = ty.entries().unwrap_or_else(|| {
                                (
                                    &Type::Val,
                                    fields
                                        .and_then(|f| named_field(f, &e.key))
                                        .unwrap_or(&Type::Val),
                                )
                            });
                            (Self::typed(e.key, key), Self::typed(e.val, value))
                        })
                        .collect();
                Self::Map {
                    record: fields.is_some(),
                    entries,
                }
            }
            Self::Wire(ScVal::Vec(Some(v)), ty) => {
                let (offset, fields) = sequence_fields(c, &ty, &v).unwrap_or_default();
                Self::Sequence(
                    v.0.into_iter()
                        .enumerate()
                        .map(|(i, item)| {
                            let t = ty.item().or_else(|| fields.get(i.checked_sub(offset)?));
                            Self::typed(item, t.unwrap_or(&Type::Val))
                        })
                        .collect(),
                    (offset == 1).then_some(Layout::Union),
                )
            }
            v => v,
        }
    }

    // Lookups need one compatible candidate. Comparisons must check every
    // corresponding field, even after an earlier one differs.
    pub(super) fn compatible_tags(self, other: Self, c: &Contract) -> Result<bool> {
        let mut compatible = true;
        match (self.unpack(c), other.unpack(c)) {
            (Self::Wire(a, _), Self::Wire(b, _)) => {
                if a.discriminant() != b.discriminant() {
                    if let Some(t) = scalar_type(&a) {
                        check_integer_tag(&t, &b)?;
                    }
                    return Ok(false);
                }
            }
            (Self::Sequence(x, a), Self::Sequence(y, b)) => {
                if let Some(layout) = a.or(b)
                    && (a.is_some() && b.is_some() && a != b || !layout.same_case(&x, &y, c)?)
                {
                    return Ok(false);
                }
                compatible = x.is_empty() == y.is_empty();
                for (l, r) in x.into_iter().zip(y) {
                    compatible &= l.compatible_tags(r, c)?;
                }
            }
            (Self::Map { entries: x, .. }, Self::Map { entries: y, .. }) => {
                // Match common keys first, pairing duplicate keys in raw
                // XDR by occurrence. Extra keys don't constrain matched keys.
                compatible = x.is_empty() == y.is_empty();
                let mut right = BTreeMap::<_, VecDeque<_>>::new();
                for (k, b) in y {
                    right
                        .entry(k.clone().value()?)
                        .or_default()
                        .push_back((k, b));
                }
                let mut left = Vec::new();
                for (k, a) in x {
                    if let Some((_, b)) = right
                        .get_mut(k.as_value()?.as_ref())
                        .and_then(VecDeque::pop_front)
                    {
                        compatible &= a.compatible_tags(b, c)?;
                    } else {
                        left.push(k);
                    }
                }
                let right: Vec<_> = right.into_values().flatten().map(|(k, _)| k).collect();
                // Unmatched keys have no positional correspondence. Look
                // for a compatible candidate for each key on the smaller
                // side, and check both directions for equal-sized maps.
                for (keys, candidates) in [(&left, &right), (&right, &left)] {
                    if keys.len() <= candidates.len() {
                        for key in keys {
                            compatible &= key.has_compatible(candidates.iter(), c)?;
                        }
                    }
                }
            }
            _ => return Ok(false),
        }
        Ok(compatible)
    }

    pub(super) fn comparable(self, other: Self, c: &Contract) -> Result<(ScVal, ScVal)> {
        let a = self.clone().value()?;
        let b = other.clone().value()?;
        if a != b {
            self.compatible_tags(other, c)?;
        }
        Ok((a, b))
    }

    // A declared key or element type applies even to an empty collection.
    fn check_member(&self, c: &Contract, lookup: &Self) -> Result<()> {
        if let Self::Wire(_, Type::Map(key, _) | Type::Vector(key)) = self {
            let value = lookup.as_value()?;
            if matches_type(c, &value, key) {
                return Ok(());
            }
            let tag = Self::wire_type(key);
            let tag = match tag.name().and_then(|n| c.schemas.get(n)) {
                Some(syntax::Schema::Numeric(_)) => &Type::U32,
                _ => tag,
            };
            check_integer_tag(tag, &value)?;
            return Err(format!(
                "expected {key} for collection lookup, found {}",
                format_scval(&value)
            ));
        }
        Ok(())
    }

    // An exact match anywhere in a mixed fixture takes priority over a
    // mismatch on another entry. A compatible miss is also meaningful.
    fn position<'a>(
        self,
        items: impl Iterator<Item = &'a Self> + Clone,
        c: &Contract,
    ) -> Result<Option<usize>> {
        let key = self.as_value()?;
        for (i, item) in items.clone().enumerate() {
            if item.as_value()? == key {
                return Ok(Some(i));
            }
        }
        self.has_compatible(items, c)?;
        Ok(None)
    }

    fn has_compatible<'a>(
        &self,
        items: impl Iterator<Item = &'a Self>,
        c: &Contract,
    ) -> Result<bool> {
        let mut mismatch = None;
        for item in items {
            match item.clone().compatible_tags(self.clone(), c) {
                Ok(true) => return Ok(true),
                Ok(false) => (),
                Err(error) => mismatch = Some(error),
            }
        }
        mismatch.map_or(Ok(false), Err)
    }

    pub(super) fn contains(self, key: Self, c: &Contract) -> Result<bool> {
        self.check_member(c, &key)?;
        let found = match self.unpack(c) {
            Self::Sequence(items, _) => key.position(items.iter(), c)?,
            Self::Map { entries, .. } => key.position(entries.iter().map(|row| &row.0), c)?,
            _ => return Err("unknown test expression in:".into()),
        };
        Ok(found.is_some())
    }

    pub(super) fn index(self, key: Self, c: &Contract) -> Result<Option<Self>> {
        if matches!(self, Self::Wire(ScVal::Map(_), _)) {
            self.check_member(c, &key)?;
        }
        Ok(match (self.unpack(c), key) {
            // A map can hold a void value. Its presence comes from the key.
            (Self::Map { mut entries, .. }, key) => key
                .position(entries.iter().map(|row| &row.0), c)?
                .map(|i| entries.swap_remove(i).1),
            (Self::Sequence(v, _), Self::Wire(ScVal::U32(i), _)) => v
                .into_iter()
                .nth(i as usize)
                .ok_or("index out of range")?
                .present(),
            (Self::Wire(ScVal::Bytes(v), _), Self::Wire(ScVal::U32(i), _)) => {
                let byte = v.get(i as usize).ok_or("byte index out of bounds")?;
                Some(ScVal::U32(*byte as u32).into())
            }
            _ => return Err("invalid collection index".into()),
        })
    }
}
