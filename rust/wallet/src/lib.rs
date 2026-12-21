/// A wallet: a balance, the fees charged so far, and its owner.
pub struct Wallet {
    pub balance: u32,
    pub fees: u32,
    pub owner: u64,
}

impl Wallet {
    /// Add `amount` to the balance.
    pub fn deposit(&mut self, amount: u32) {
        self.balance = self.balance + amount;
    }

    /// Charge a fee: the fees double, plus one.
    pub fn charge(&mut self) {
        self.fees = 2 * self.fees + 1;
    }
}
