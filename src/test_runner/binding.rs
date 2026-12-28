//! Test values keep enough of their declarations to distinguish records from
//! maps and variant payloads from ordinary tuple fields with identical XDR.
use super::*;
use crate::ir::Contract;
use std::{borrow::Cow, cmp::Ordering};

#[derive(Clone)]
pub(super) enum Binding {
    Wire(ScVal, Type),
    Event(ScVal),
    Invocation(ScVal),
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
                let matches = |e: &&syntax::Event| {
                    e.prefix.len() + e.topics == topics.len()
                        && e.prefix.iter().zip(topics.iter()).all(|(name, t)| {
                            matches!(t, ScVal::Symbol(s) if s.0.as_slice() == name.as_bytes())
                        })
                };
                let prefix = c
                    .events
                    .values()
                    .filter(matches)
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
    pub(super) fn wire_type(mut ty: &Type) -> &Type {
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

    pub(super) fn auth(who: ScVal, invocation: ScVal) -> Self {
        Self::Sequence(vec![who.into(), Self::Invocation(invocation)])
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
            Self::Wire(v, _) | Self::Event(v) | Self::Invocation(v) => Ok(v),
            Self::Sequence(items) => {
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
            Self::Wire(v, _) | Self::Event(v) | Self::Invocation(v) => Ok(Cow::Borrowed(v)),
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

    pub(super) fn insert(entries: &mut Vec<(Self, Self)>, key: Self, item: Self) -> Result<()> {
        let needle = key.as_value()?;
        for (i, (k, value)) in entries.iter_mut().enumerate() {
            match k.as_value()?.cmp(&needle) {
                Ordering::Less => continue,
                Ordering::Equal => *value = item,
                Ordering::Greater => entries.insert(i, (key, item)),
            }
            return Ok(());
        }
        entries.push((key, item));
        Ok(())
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
            Self::Invocation(ScVal::Vec(Some(v))) => Self::Sequence(
                v.0.into_iter()
                    .enumerate()
                    .map(|(i, item)| match (i, item) {
                        (3, ScVal::Vec(Some(children))) => {
                            Self::Sequence(children.0.into_iter().map(Self::Invocation).collect())
                        }
                        (_, item) => item.into(),
                    })
                    .collect(),
            ),
            Self::Event(v) | Self::Invocation(v) => Self::from(v).unpack(c),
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
                for (l, r) in x.into_iter().zip(y) {
                    compatible &= l.compatible_tags(r, c)?;
                }
            }
            (Self::Map { entries: x, .. }, Self::Map { entries: y, .. }) => {
                // Align values by key so unrelated fields never impose a
                // type on one another.
                let (mut left, mut right) = (x.as_slice(), y.as_slice());
                while let ([(l, a), ls @ ..], [(r, b), rs @ ..]) = (left, right) {
                    let order = l.as_value()?.cmp(&r.as_value()?);
                    if order != Ordering::Equal {
                        compatible &= l.clone().compatible_tags(r.clone(), c)?;
                    }
                    match order {
                        Ordering::Less => left = ls,
                        Ordering::Greater => right = rs,
                        Ordering::Equal => {
                            compatible &= a.clone().compatible_tags(b.clone(), c)?;
                            (left, right) = (ls, rs);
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
        items: impl Iterator<Item = &'a Self>,
        c: &Contract,
    ) -> Result<Option<usize>> {
        let key = self.as_value()?;
        let mut compatible = false;
        let mut mismatch = None;
        for (i, item) in items.enumerate() {
            if item.as_value()? == key {
                return Ok(Some(i));
            }
            if !compatible {
                match item.clone().compatible_tags(self.clone(), c) {
                    Ok(found) => compatible = found,
                    Err(error) => mismatch = Some(error),
                }
            }
        }
        if !compatible && let Some(error) = mismatch {
            return Err(error);
        }
        Ok(None)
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
