/// Swap two values through raw pointers.
pub unsafe fn swap_raw(a: *mut u32, b: *mut u32) {
    let t = *a;
    *a = *b;
    *b = t;
}

/// Swap, then add one to the first: safe code calling unsafe code.
pub fn swap_incr(a: &mut u32, b: &mut u32) {
    unsafe { swap_raw(a, b) };
    *a = *a + 1;
}
