use std::slice;

/// The standard library's `split_at_mut`, written out: two disjoint halves of one buffer.
pub fn split_at_mut(s: &mut [u32], mid: usize) -> (&mut [u32], &mut [u32]) {
    let len = s.len();
    let ptr = s.as_mut_ptr();
    assert!(mid <= len);
    unsafe { (slice::from_raw_parts_mut(ptr, mid), slice::from_raw_parts_mut(ptr.add(mid), len - mid)) }
}

/// Add one to every element, wrapping.
pub fn incr_all(s: &mut [u32]) {
    let mut i = 0;
    while i < s.len() {
        s[i] = s[i].wrapping_add(1);
        i += 1;
    }
}

/// Add one to every element of a buffer, a half at a time.
pub fn incr_halves(s: &mut [u32]) {
    let mid = s.len() / 2;
    let (a, b) = split_at_mut(s, mid);
    incr_all(a);
    incr_all(b);
}
