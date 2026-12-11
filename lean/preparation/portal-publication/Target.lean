import Mathlib

def wishpool_target_prop : Prop :=
  let entry (n k : ℕ) : ℤ :=
    let i := Nat.greatestFib n
    (Nat.fib (i - 1) : ℤ) ^ 2 + 1 - ((i - 1) % 2 : ℕ) +
      ((n : ℤ) - Nat.fib i) * Nat.fib (i - 2) +
      ((k : ℤ) - 1) * Nat.fib (i - 1)
  (∀ n k : ℕ, 1 ≤ k → k ≤ n → 0 < entry n k) ∧
    ∀ m : ℤ, 0 < m →
      ∃! cell : {p : ℕ × ℕ // 1 ≤ p.2 ∧ p.2 ≤ p.1},
        entry cell.val.1 cell.val.2 = m
