//! Test values keep enough of their declarations to distinguish records from
//! maps and variant payloads from ordinary tuple fields with identical XDR.
use super::*;
use crate::ir::Contract;
use std::borrow::Cow;

#[derive(Clone)]
pub(super) enum Binding {
    Wire(ScVal, Type),
    Event(Vec<Self>),
    Invocation(Vec<Self>),
    Sequence(Vec<Self>),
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
enum Layout {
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
    fn discriminator<'a>(
        &self,
        v: &'a ScVal,
        c: &Contract,
    ) -> Option<(Option<&'a ScVal>, &'a [ScVal])> {
        let ScVal::Vec(Some(items)) = v else {
            return None;
        };
        match self {
            Self::Union => Some((None, items.get(..1)?)),
            Self::Invocation => Some((items.first(), items.get(1..2)?)),
            Self::Event => {
                let ScVal::Vec(Some(topics)) = items.get(1)? else {
                    return None;
                };
                let prefix = matching_events(c, topics)
                    .map(|e| e.prefix.len())
                    .max()
                    .unwrap_or_else(|| {
                        usize::from(matches!(topics.first(), Some(ScVal::Symbol(_))))
                    });
                Some((items.first(), &topics[..prefix]))
            }
        }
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
            return Self::Event(v.0.into_iter().map(Into::into).collect());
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
        Self::Event(items)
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
            Self::Sequence(_)
                | Self::Event(_)
                | Self::Invocation(_)
                | Self::Wire(ScVal::Vec(Some(_)), _)
        )
    }

    // Preserve invocation boundaries in a supplied child tree, even when
    // the children are raw vectors. The host already supplies these directly.
    fn child(self, c: &Contract) -> Self {
        if matches!(self, Self::Invocation(_)) {
            return self;
        }
        let value = self.unpack(c);
        let Self::Sequence(mut items) = value else {
            return value;
        };
        if items.len() == 4 {
            let children = items.pop().unwrap().unpack(c);
            items.push(match children {
                Self::Sequence(xs) => Self::Sequence(xs.into_iter().map(|v| v.child(c)).collect()),
                other => other,
            });
        }
        Self::Invocation(items)
    }

    pub(super) fn observation(name: &str, mut args: Vec<Self>, c: &Contract) -> Result<Self> {
        use Binding::Wire;
        use ScVal::{Address, Symbol};
        match (name, args.as_slice()) {
            (helper::event, [Wire(Address(_), _), topics, _]) if topics.vector() => {
                Ok(Self::Event(args))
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
                    args.push(Self::Sequence(vec![]));
                }
                Ok(Self::Sequence(vec![who, Self::Sequence(args).child(c)]))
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

    pub(super) fn value(self) -> Result<ScVal> {
        match self {
            Self::Wire(v, _) => Ok(v),
            Self::Sequence(items) | Self::Event(items) | Self::Invocation(items) => {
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

    fn keyed(entries: Vec<(Self, Self)>) -> Result<BTreeMap<ScVal, (Self, Self)>> {
        let mut sorted = BTreeMap::new();
        for (key, value) in entries {
            sorted.insert(key.clone().value()?, (key, value));
        }
        Ok(sorted)
    }

    pub(super) fn map(entries: Vec<(Self, Self)>) -> Result<Self> {
        Ok(Self::Map {
            record: false,
            entries: Self::keyed(entries)?.into_values().collect(),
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
                )
            }
            Self::Event(items) | Self::Invocation(items) => Self::Sequence(items),
            v => v,
        }
    }

    fn layout(&self, c: &Contract) -> Option<Layout> {
        match self {
            Self::Wire(_, Type::Named(n))
                if matches!(c.schemas.get(n), Some(syntax::Schema::Union(_))) =>
            {
                Some(Layout::Union)
            }
            Self::Invocation(_) => Some(Layout::Invocation),
            Self::Event(_) => Some(Layout::Event),
            _ => None,
        }
    }

    // Lookups need one compatible candidate. Comparisons must check every
    // corresponding field, even after an earlier one differs.
    pub(super) fn compatible_tags(self, other: Self, c: &Contract) -> Result<bool> {
        if let Some(layout) = self.layout(c).or_else(|| other.layout(c))
            && layout.discriminator(self.as_value()?.as_ref(), c)
                != layout.discriminator(other.as_value()?.as_ref(), c)
        {
            return Ok(false);
        }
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
            (Self::Sequence(x), Self::Sequence(y)) => {
                compatible = x.is_empty() == y.is_empty();
                for (l, r) in x.into_iter().zip(y) {
                    compatible &= l.compatible_tags(r, c)?;
                }
            }
            (Self::Map { entries: x, .. }, Self::Map { entries: y, .. }) => {
                // Match common keys first, including in raw XDR with a
                // different order. Extra keys in a subset comparison do
                // not constrain the types of keys already matched.
                compatible = x.is_empty() == y.is_empty();
                let mut right = Self::keyed(y)?;
                let mut left = Vec::new();
                for (key, (k, a)) in Self::keyed(x)? {
                    if let Some((_, b)) = right.remove(&key) {
                        compatible &= a.compatible_tags(b, c)?;
                    } else {
                        left.push(k);
                    }
                }
                let mut right: Vec<_> = right.into_values().map(|(k, _)| k).collect();
                if left.len() == right.len() {
                    for (l, r) in left.into_iter().zip(right) {
                        compatible &= l.compatible_tags(r, c)?;
                    }
                } else {
                    if left.len() > right.len() {
                        std::mem::swap(&mut left, &mut right);
                    }
                    for key in left {
                        compatible &= key.has_compatible(right.iter(), c)?;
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
            Self::Sequence(items) => key.position(items.iter(), c)?,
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
            (Self::Sequence(v), Self::Wire(ScVal::U32(i), _)) => v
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
