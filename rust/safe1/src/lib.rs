/// Add one, panicking on overflow.
pub fn incr(x: &mut u32) {
    *x = *x + 1;
}

/// Swap two values.
pub fn swap(a: &mut u32, b: &mut u32) {
    let t = *a;
    *a = *b;
    *b = t;
}
