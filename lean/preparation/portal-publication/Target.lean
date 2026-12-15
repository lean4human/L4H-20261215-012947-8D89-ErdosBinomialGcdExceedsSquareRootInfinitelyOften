import Mathlib

def wishpool_target_prop : Prop := (
let f : ℕ → ℕ := fun n =>
  sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}
{n : ℕ | ¬ n.Prime ∧ 1 < n ∧ (f n) ^ 2 > n}.Infinite
)
