//! A generic map type that can have sub-scopes.

use std::{borrow::Borrow, hash::Hash, iter::FromIterator, marker::PhantomData};

use indexmap::IndexMap;

/// A map whose bindings can be shadowed in a nested scope and restored by [`ScopeMap::pop`].
#[derive(Debug)]
pub struct ScopeMap<K, V> {
    scopes: Vec<IndexMap<K, V>>,
}

pub struct ScopeParent<K, V> {
    depth: usize,
    phantom: PhantomData<(K, V)>,
}

impl<K, V> ScopeMap<K, V> {
    /// Returns the number of scopes in this scope map.
    pub fn depth(&self) -> usize {
        self.scopes.len()
    }
}

impl<K, V> ScopeMap<K, V>
where
    K: Eq + Hash,
{
    /// Increase the scope level.
    ///
    /// A [`ScopeParent`] object is returned and it is used in the call to
    /// [`ScopeMap::pop`] to check whether the `pop` corresponds to the `push`
    /// that generated this [`ScopeParent`].
    pub fn push(&mut self) -> ScopeParent<K, V> {
        self.scopes.push(IndexMap::new());
        ScopeParent {
            depth: self.scopes.len(),
            phantom: PhantomData,
        }
    }

    /// Decrease the scope level and undo all modifications that happened on
    /// this level.
    ///
    /// The `parent` object is used to assert that the scope level that is
    /// popped here corresponds to the [`ScopeMap::push`] that created the
    /// `parent` object.
    pub fn pop(&mut self, parent: ScopeParent<K, V>) {
        assert_eq!(parent.depth, self.scopes.len());
        assert!(self.scopes.len() > 1);
        self.scopes.pop();
    }

    /// Insert an entry at the current scope level. Can be undone with
    /// [`ScopeMap::pop`].
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        self.scopes.last_mut().unwrap().insert(key, value)
    }

    /// Iterate over entries with key `key` from inner to outer scope and return
    /// the first mapped result that is [`Some`].
    pub fn find_map<Q, T>(&self, key: &Q, mut f: impl FnMut(&V) -> Option<T>) -> Option<T>
    where
        K: Borrow<Q>,
        Q: Hash + Eq,
    {
        debug_assert!(!self.scopes.is_empty());
        for map in self.scopes.iter().rev() {
            if let Some(entry) = map.get(key)
                && let Some(res) = f(entry)
            {
                return Some(res);
            }
        }
        None
    }

    /// Retrieve an element from the map.
    pub fn get<Q>(&self, key: &Q) -> Option<&V>
    where
        K: Borrow<Q>,
        Q: Hash + Eq,
    {
        self.scopes.iter().rev().find_map(|scope| scope.get(key))
    }
}

/// Create a [`ScopeMap`] from an iterator. The order of entries is preserved.
impl<K: Eq + Hash, V> FromIterator<(K, V)> for ScopeMap<K, V> {
    fn from_iter<T: IntoIterator<Item = (K, V)>>(iter: T) -> Self {
        ScopeMap {
            scopes: vec![IndexMap::from_iter(iter)],
        }
    }
}
