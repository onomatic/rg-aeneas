/// A counter that publishes its parity: the implementation.
pub struct Counter {
    pub n: u32,
    pub out: bool,
}

impl Counter {
    /// Count up, wrapping, and publish whether the count is odd.
    pub fn tick(&mut self) {
        self.n = self.n.wrapping_add(1);
        self.out = self.n % 2 == 1;
    }
}

/// A bit that flips and publishes itself: the specification.
pub struct Flag {
    pub bit: bool,
    pub out: bool,
}

impl Flag {
    /// Flip the bit, and publish it.
    pub fn tick(&mut self) {
        self.bit = !self.bit;
        self.out = self.bit;
    }
}
