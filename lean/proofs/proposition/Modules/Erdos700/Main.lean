import Erdos700.Gcd
import Erdos700.Primes

-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/ukniusanqian-alt/erdos700-lean/blob/d664a291869092318f0620118a64076a312cc6ea/Erdos700/Main.lean
-- Palomar registration by ukniusanqian-alt. Formal proof written by Claude Fable 5.2 in Claude Code,
-- following Adam Tresmontant’s elementary argument (https://erdosproblemaday.com/submission/yzwb6a).
-- The definition and statement originate in google-deepmind/formal-conjectures (Apache-2.0).
-- Copyright 2026 The Formal Conjectures Authors.
-- Modified for 8D89: use ordinary Lean file headers.

/-!
# Erdős Problem 700, part (b)

Let `f n = min_{1 < k ≤ n / 2} gcd(n, C(n, k))`. Erdős and Szekeres asked whether `f n > n ^ (1/2)`
for infinitely many composite `n` (https://www.erdosproblems.com/700). The answer is yes.

Proof (following A. Tresmontant's elementary argument,
https://erdosproblemaday.com/submission/yzwb6a). Take primes `p < q < r` with `q - p < r - q` and
`2 * (r - p) ^ 2 < p`, and let `n = p * q * r`. By Lucas's theorem at least two of `p, q, r` divide
`C(n, k)` for every `0 < k ≤ n / 2` (`gcd_bound`), so `f n ≥ p * q > n ^ (1/2)`. Such triples exist
with `p` arbitrarily large (`exists_triple`): a Chebyshev-type bound and the pigeonhole principle
give many primes in a short interval, and among them three have increasing gaps.
-/

namespace Erdos700Proof

/-- `f n = min_{1 < k ≤ n/2} gcd(n, C(n,k))`, as in google-deepmind/formal-conjectures. -/
noncomputable def f (n : ℕ) : ℕ :=
  sInf {m | ∃ k, 1 < k ∧ k ≤ n / 2 ∧ m = Nat.gcd n (n.choose k)}

/-- For a triple as in `gcd_bound`, `n = p * q * r` is composite and `f n ^ 2 > n`. -/
theorem triple_mem {p d h : ℕ} (hp : p.Prime) (hq : (p + d).Prime) (hr : (p + d + h).Prime)
    (hd : 0 < d) (hdh : d < h) (hsmall : 2 * (d + h) ^ 2 < p) :
    p * (p + d) * (p + d + h) ∈ {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ (f n) ^ 2 > n} := by
  have hp2 : 2 ≤ p := hp.two_le
  have he : d + h < p := by nlinarith
  have h4 : 4 ≤ p * (p + d) := by nlinarith
  have hn4 : 8 ≤ p * (p + d) * (p + d + h) := by nlinarith
  refine ⟨?_, by omega, ?_⟩
  · rw [mul_assoc]
    exact Nat.not_prime_mul (by omega) (by nlinarith)
  · have hne : {m | ∃ k, 1 < k ∧ k ≤ p * (p + d) * (p + d + h) / 2 ∧
        m = Nat.gcd (p * (p + d) * (p + d + h)) ((p * (p + d) * (p + d + h)).choose k)}.Nonempty :=
      ⟨_, 2, by norm_num, by omega, rfl⟩
    obtain ⟨k, hk1, hk2, hkeq⟩ := Nat.sInf_mem hne
    have hfk : f (p * (p + d) * (p + d + h)) = _ := hkeq
    have hb := gcd_bound hp hq hr hd hdh hsmall (k := k) (by omega) (by omega)
    rw [← hfk] at hb
    have h1 : (p * (p + d)) ^ 2 ≤ f (p * (p + d) * (p + d + h)) ^ 2 := Nat.pow_le_pow_left hb 2
    have h2 : p * (p + d) * (p + d + h) < (p * (p + d)) ^ 2 := by
      have h3 : p + d + h < p * (p + d) := by nlinarith
      have h5 : 0 < p * (p + d) := by omega
      nlinarith
    exact lt_of_lt_of_le h2 h1

/-- Erdős Problem 700, part (b): there are infinitely many composite `n` with `f n ^ 2 > n`. -/
theorem parts_ii : {n : ℕ | ¬ n.Prime ∧ 1 < n ∧ (f n) ^ 2 > n}.Infinite := by
  refine Set.infinite_of_forall_exists_gt fun B => ?_
  obtain ⟨p, d, h, hB, hp, hq, hr, hd, hdh, hsmall⟩ := exists_triple B
  refine ⟨_, triple_mem hp hq hr hd hdh hsmall, ?_⟩
  have : 1 ≤ (p + d) * (p + d + h) := Nat.mul_pos hq.pos hr.pos
  nlinarith

end Erdos700Proof
