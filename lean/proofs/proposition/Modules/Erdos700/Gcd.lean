import Erdos700.Lucas

-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/ukniusanqian-alt/erdos700-lean/blob/d664a291869092318f0620118a64076a312cc6ea/Erdos700/Gcd.lean
-- Palomar registration by ukniusanqian-alt. Formal proof written by Claude Fable 5.2 in Claude Code,
-- following Adam Tresmontant’s elementary argument (https://erdosproblemaday.com/submission/yzwb6a).
-- Modified for 8D89: use ordinary Lean file headers.

/-!
# The gcd bound for a product of three close primes
-/

namespace Erdos700Proof

/-- If `s` is prime and `s ∤ C(s * m, k)`, then `k = s * k₁` with `s ∤ C(m, k₁)`. -/
theorem step_dvd {s : ℕ} (hs : s.Prime) {m k : ℕ} (h : ¬ s ∣ (s * m).choose k) :
    ∃ k₁, k = s * k₁ ∧ ¬ s ∣ m.choose k₁ := by
  obtain ⟨h0, h1⟩ := lucas_step hs h
  rw [Nat.mul_mod_right] at h0
  obtain ⟨k₁, rfl⟩ : s ∣ k := Nat.dvd_of_mod_eq_zero (Nat.le_zero.mp h0)
  refine ⟨k₁, rfl, ?_⟩
  rwa [Nat.mul_div_cancel_left _ hs.pos, Nat.mul_div_cancel_left _ hs.pos] at h1

/-- If two distinct primes `s, t` both fail to divide `C(s * t * u, k)` with
`0 < k ≤ s * t * u / 2`, then `k = s * t * j` with `0 < j ≤ u / 2`, `s ∤ C(t * u, t * j)` and
`t ∤ C(s * u, s * j)`. -/
theorem pair_reduce {s t u k : ℕ} (hs : s.Prime) (ht : t.Prime) (hst : s ≠ t) (hk0 : 0 < k)
    (hk : 2 * k ≤ s * t * u) (h1 : ¬ s ∣ (s * t * u).choose k)
    (h2 : ¬ t ∣ (s * t * u).choose k) :
    ∃ j, 0 < j ∧ 2 * j ≤ u ∧ ¬ s ∣ (t * u).choose (t * j) ∧ ¬ t ∣ (s * u).choose (s * j) := by
  rw [mul_assoc] at h1
  rw [show s * t * u = t * (s * u) by ring] at h2
  obtain ⟨k₁, rfl, h1'⟩ := step_dvd hs h1
  obtain ⟨k₂, hk₂, h2'⟩ := step_dvd ht h2
  have hcop : Nat.Coprime t s := (Nat.coprime_primes ht hs).mpr (Ne.symm hst)
  obtain ⟨j, rfl⟩ : t ∣ k₁ := hcop.dvd_of_dvd_mul_left ⟨k₂, hk₂⟩
  have hk₂' : k₂ = s * j := by
    have : t * k₂ = t * (s * j) := by rw [← hk₂]; ring
    exact Nat.eq_of_mul_eq_mul_left ht.pos this
  subst hk₂'
  have hj : 0 < j := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp at hk0
    · exact hj
  refine ⟨j, hj, ?_, h1', h2'⟩
  have : (s * t) * (2 * j) ≤ (s * t) * u := by nlinarith
  exact Nat.le_of_mul_le_mul_left this (Nat.mul_pos hs.pos ht.pos)

variable {p d h : ℕ}

/-- **Key lemma.** Let `p < q < r` be primes with `q - p < r - q` and `2 * (r - p) ^ 2 < p`, and
let `n = p * q * r`. For every `0 < k ≤ n / 2`, `gcd(n, C(n, k)) ≥ p * q`. -/
theorem gcd_bound (hp : p.Prime) (hq : (p + d).Prime) (hr : (p + d + h).Prime) (hd : 0 < d)
    (hdh : d < h) (hsmall : 2 * (d + h) ^ 2 < p) {k : ℕ} (hk0 : 0 < k)
    (hk : 2 * k ≤ p * (p + d) * (p + d + h)) :
    p * (p + d) ≤ Nat.gcd (p * (p + d) * (p + d + h)) ((p * (p + d) * (p + d + h)).choose k) := by
  set n := p * (p + d) * (p + d + h) with hn
  have hn0 : 0 < n := Nat.mul_pos (Nat.mul_pos hp.pos hq.pos) hr.pos
  have hpq : p ≠ p + d := by omega
  have hpr : p ≠ p + d + h := by omega
  have hqr : p + d ≠ p + d + h := by omega
  have hpn : p ∣ n := ⟨(p + d) * (p + d + h), by rw [hn]; ring⟩
  have hqn : (p + d) ∣ n := ⟨p * (p + d + h), by rw [hn]; ring⟩
  have hrn : (p + d + h) ∣ n := ⟨p * (p + d), by rw [hn]; ring⟩
  have hgpos : 0 < Nat.gcd n (n.choose k) := Nat.gcd_pos_of_pos_left _ hn0
  -- two distinct primes dividing `n` and `C(n, k)` give a divisor of the gcd
  have two : ∀ {s t : ℕ}, s.Prime → t.Prime → s ≠ t → s ∣ n → t ∣ n → s ∣ n.choose k →
      t ∣ n.choose k → s * t ≤ Nat.gcd n (n.choose k) := by
    intro s t hs ht hst hsn htn hsc htc
    have hcop : Nat.Coprime s t := (Nat.coprime_primes hs ht).mpr hst
    exact Nat.le_of_dvd hgpos (Nat.dvd_gcd (hcop.mul_dvd_of_dvd_of_dvd hsn htn)
      (hcop.mul_dvd_of_dvd_of_dvd hsc htc))
  by_cases c1 : p ∣ n.choose k
  · by_cases c2 : (p + d) ∣ n.choose k
    · exact two hp hq hpq hpn hqn c1 c2
    · by_cases c3 : (p + d + h) ∣ n.choose k
      · have := two hp hr hpr hpn hrn c1 c3
        nlinarith
      · exfalso
        have e : n = (p + d) * (p + d + h) * p := by rw [hn]; ring
        rw [e] at c2 c3 hk
        obtain ⟨j, hj, hj2, a1, a2⟩ := pair_reduce hq hr hqr hk0 hk c2 c3
        rw [mul_comm (p + d + h) p] at a1
        rw [mul_comm (p + d) p] at a2
        exact case_qr hq hr hd hdh hsmall hj hj2 a1 a2
  · by_cases c2 : (p + d) ∣ n.choose k
    · by_cases c3 : (p + d + h) ∣ n.choose k
      · have := two hq hr hqr hqn hrn c2 c3
        nlinarith
      · exfalso
        have e : n = p * (p + d + h) * (p + d) := by rw [hn]; ring
        rw [e] at c1 c3 hk
        obtain ⟨j, hj, hj2, a1, a2⟩ := pair_reduce hp hr hpr hk0 hk c1 c3
        rw [mul_comm (p + d + h) (p + d)] at a1
        exact case_pr hp hr hd hdh hsmall hj hj2 a1 a2
    · exfalso
      obtain ⟨j, hj, hj2, a1, a2⟩ := pair_reduce hp hq hpq hk0 hk c1 c2
      exact case_pq hp hq hd hdh hsmall hj hj2 a1 a2

end Erdos700Proof
