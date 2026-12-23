/// Move one unit from `from` to `to`, panicking on underflow or overflow.
pub fn transfer(from: &mut u32, to: &mut u32) {
    *from = *from - 1;
    *to = *to + 1;
}

/// Move two units between the cells raw pointers point to.
pub unsafe fn transfer_twice(from: *mut u32, to: *mut u32) {
    transfer(&mut *from, &mut *to);
    transfer(&mut *from, &mut *to);
}
