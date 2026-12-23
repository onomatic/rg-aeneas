/// Swap two values through raw pointers.
pub unsafe fn swap_raw(a: *mut u32, b: *mut u32) {
    let t = *a;
    *a = *b;
    *b = t;
}

/// Sum `n` values starting at `p`.
pub unsafe fn sum(p: *const u32, n: usize) -> u32 {
    let mut s: u32 = 0;
    let mut i: usize = 0;
    while i < n {
        s = s.wrapping_add(*p.add(i));
        i += 1;
    }
    s
}
