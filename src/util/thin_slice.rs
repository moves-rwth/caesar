use std::{
    fmt,
    ops::{Deref, DerefMut},
};

use erasable::Thin;
use slice_dst::SliceWithHeader;

/// An owned, fixed-length slice with a one-pointer handle.
/// A nonempty slice stores its length alongside the elements, and an empty slice allocates nothing.
#[derive(Clone, PartialEq, Eq, Hash)]
pub struct ThinSlice<T>(Option<Thin<Box<SliceWithHeader<(), T>>>>);

impl<T> ThinSlice<T> {
    pub fn new(items: impl ExactSizeIterator<Item = T>) -> Self {
        if items.len() == 0 {
            return Self::default();
        }
        let data: Box<_> = SliceWithHeader::new((), items);
        Self(Some(data.into()))
    }

    pub fn as_slice(&self) -> &[T] {
        self.0.as_deref().map_or(&[], |data| &data.slice)
    }
}

impl<T> Default for ThinSlice<T> {
    fn default() -> Self {
        Self(None)
    }
}

impl<T> Deref for ThinSlice<T> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.as_slice()
    }
}

impl<T> DerefMut for ThinSlice<T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.0
            .as_deref_mut()
            .map_or(&mut [], |data| &mut data.slice)
    }
}

impl<T: fmt::Debug> fmt::Debug for ThinSlice<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.as_slice().fmt(f)
    }
}
