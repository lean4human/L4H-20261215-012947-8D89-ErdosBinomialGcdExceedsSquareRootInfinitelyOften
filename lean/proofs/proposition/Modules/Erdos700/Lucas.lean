import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/ukniusanqian-alt/erdos700-lean/blob/d664a291869092318f0620118a64076a312cc6ea/Erdos700/Lucas.lean
-- Palomar registration by ukniusanqian-alt. Formal proof written by Claude Fable 5.2 in Claude Code,
-- following Adam Tresmontant’s elementary argument (https://erdosproblemaday.com/submission/yzwb6a).
-- Modified for 8D89: use ordinary Lean file headers.

/-!
# Lucas digit conditions for a product of three close primes

Let `p < q = p + d < r = p + d + h` be primes with `0 < d < h` and `2 * (d + h) ^ 2 < p`.
This file proves three statements `case_pq`, `case_pr`, `case_qr`: for each pair of the three
primes, the two base-prime digit conditions of Lucas's theorem cannot hold together.
-/

namespace Erdos700Proof

/-- One step of Lucas's theorem: if `s ∤ a.choose b` then the last base-`s` digit of `b` is at most
that of `a`, and `s ∤ (a / s).choose (b / s)`. -/
theorem lucas_step {s : ℕ} (hs : s.Prime) {a b : ℕ} (h : ¬ s ∣ a.choose b) :
    b % s ≤ a % s ∧ ¬ s ∣ (a / s).choose (b / s) := by
  have := Fact.mk hs
  have key : a.choose b ≡ (a % s).choose (b % s) * (a / s).choose (b / s) [MOD s] :=
    Choose.choose_modEq_choose_mod_mul_choose_div_nat
  have h2 : ¬ s ∣ (a % s).choose (b % s) * (a / s).choose (b / s) := fun hd =>
    h ((Nat.modEq_zero_iff_dvd).mp (key.trans ((Nat.modEq_zero_iff_dvd).mpr hd)))
  refine ⟨?_, fun hd => h2 (Dvd.dvd.mul_left hd _)⟩
  by_contra hlt
  exact h2 (by simp [Nat.choose_eq_zero_of_lt (not_le.mp hlt)])

/-- Two steps of Lucas's theorem. -/
theorem lucas_two {s : ℕ} (hs : s.Prime) {a b : ℕ} (h : ¬ s ∣ a.choose b) :
    b % s ≤ a % s ∧ (b / s) % s ≤ (a / s) % s :=
  ⟨(lucas_step hs h).1, (lucas_step hs (lucas_step hs h).2).1⟩

/-- If `a + c = q * m` with `0 < c < q`, then `a % q = q - c` and `a / q = m - 1`. -/
theorem mod_div_of_add_eq {a c q m : ℕ} (hc0 : 0 < c) (hc : c < q) (h : a + c = q * m) :
    a % q = q - c ∧ a / q = m - 1 := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    rcases m with _ | m
    · simp at h; omega
    · exact ⟨m, rfl⟩
  have ha : a = (q - c) + q * m := by
    have : q * (m + 1) = q * m + q := by ring
    omega
  have hq : 0 < q := by omega
  subst ha
  refine ⟨?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt (by omega)
  · rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (by omega)]; simp

/-- `(c + s * m) % s = c` and `(c + s * m) / s = m` for `c < s`. -/
theorem mod_div_of_eq {a c s m : ℕ} (hc : c < s) (h : a = c + s * m) :
    a % s = c ∧ a / s = m := by
  subst h
  have hs : 0 < s := by omega
  exact ⟨by rw [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hc,
    by rw [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hc]; simp⟩

variable {p d h : ℕ}

/-- The pair `(p, q)`: not both `p ∤ C(qr, qj)` and `q ∤ C(pr, pj)`. -/
theorem case_pq (hp : p.Prime) (hq : (p + d).Prime) (hd : 0 < d) (hdh : d < h)
    (hsmall : 2 * (d + h) ^ 2 < p) {j : ℕ} (hj : 0 < j) (hj2 : 2 * j ≤ p + d + h)
    (h1 : ¬ p ∣ ((p + d) * (p + d + h)).choose ((p + d) * j))
    (h2 : ¬ (p + d) ∣ (p * (p + d + h)).choose (p * j)) : False := by
  have hp0 : 0 < p := hp.pos
  have he : d + h < p := by nlinarith
  -- base `p`
  obtain ⟨a0, a1⟩ := lucas_two hp h1
  have hA := mod_div_of_eq (a := (p + d) * (p + d + h)) (c := d * (d + h)) (s := p)
    (m := p + (d + (d + h))) (by nlinarith) (by ring)
  have hA' := mod_div_of_eq (a := p + (d + (d + h))) (c := d + (d + h)) (s := p) (m := 1)
    (by nlinarith) (by ring)
  have hB := mod_div_of_eq (a := (p + d) * j) (c := (d * j) % p) (s := p)
    (m := j + (d * j) / p) (Nat.mod_lt _ hp0) (by
      have := Nat.mod_add_div (d * j) p
      nlinarith)
  rw [hA.1, hB.1] at a0
  rw [hA.2, hB.2, hA'.1] at a1
  have hα : d * j / p ≤ d := by
    apply Nat.div_le_of_le_mul
    nlinarith
  have hlt : j + d * j / p < p := by nlinarith
  rw [Nat.mod_eq_of_lt hlt] at a1
  have hj1 : j ≤ d + (d + h) := le_trans (Nat.le_add_right _ _) a1
  have hdj : d * j < p := by nlinarith
  rw [Nat.mod_eq_of_lt hdj] at a0
  have hje : j ≤ d + h := Nat.le_of_mul_le_mul_left a0 hd
  -- base `q`
  obtain ⟨b0, b1⟩ := lucas_two hq h2
  have hC := mod_div_of_add_eq (a := p * (p + d + h)) (c := d * h) (q := p + d)
    (m := p + d + (h - d)) (Nat.mul_pos hd (by omega)) (by nlinarith) (by
      obtain ⟨g, rfl⟩ : ∃ g, h = d + g := ⟨h - d, by omega⟩
      have : d + g - d = g := by omega
      rw [this]; ring)
  have hD := mod_div_of_add_eq (a := p * j) (c := d * j) (q := p + d) (m := j)
    (Nat.mul_pos hd hj) (by omega) (by ring)
  rw [hC.1, hD.1] at b0
  rw [hC.2, hD.2] at b1
  have hdh' : d * h < p + d := by nlinarith
  have hhj : d * h ≤ d * j := by omega
  have hhj' : h ≤ j := Nat.le_of_mul_le_mul_left hhj hd
  have e1 : p + d + (h - d) - 1 = (h - d - 1) + (p + d) * 1 := by omega
  rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : h - d - 1 < p + d),
    Nat.mod_eq_of_lt (by omega : j - 1 < p + d)] at b1
  omega

/-- The pair `(p, r)`: not both `p ∤ C(qr, rj)` and `r ∤ C(pq, pj)`. -/
theorem case_pr (hp : p.Prime) (hr : (p + d + h).Prime) (hd : 0 < d) (hdh : d < h)
    (hsmall : 2 * (d + h) ^ 2 < p) {j : ℕ} (hj : 0 < j) (hj2 : 2 * j ≤ p + d)
    (h1 : ¬ p ∣ ((p + d) * (p + d + h)).choose ((p + d + h) * j))
    (h2 : ¬ (p + d + h) ∣ (p * (p + d)).choose (p * j)) : False := by
  have hp0 : 0 < p := hp.pos
  have he : 2 * (d + h) + d < p := by nlinarith
  -- base `p`
  obtain ⟨a0, a1⟩ := lucas_two hp h1
  have hA := mod_div_of_eq (a := (p + d) * (p + d + h)) (c := d * (d + h)) (s := p)
    (m := p + (d + (d + h))) (by nlinarith) (by ring)
  have hA' := mod_div_of_eq (a := p + (d + (d + h))) (c := d + (d + h)) (s := p) (m := 1)
    (by omega) (by ring)
  have hB := mod_div_of_eq (a := (p + d + h) * j) (c := ((d + h) * j) % p) (s := p)
    (m := j + ((d + h) * j) / p) (Nat.mod_lt _ hp0) (by
      have := Nat.mod_add_div ((d + h) * j) p
      nlinarith)
  rw [hA.1, hB.1] at a0
  rw [hA.2, hB.2, hA'.1] at a1
  have hα : (d + h) * j / p ≤ d + h := by
    apply Nat.div_le_of_le_mul
    nlinarith
  have hlt : j + (d + h) * j / p < p := by omega
  rw [Nat.mod_eq_of_lt hlt] at a1
  have hj1 : j ≤ d + (d + h) := le_trans (Nat.le_add_right _ _) a1
  have hej : (d + h) * j < p := by nlinarith
  rw [Nat.mod_eq_of_lt hej] at a0
  have hjd : j ≤ d := by
    have : (d + h) * j ≤ (d + h) * d := by linarith
    exact Nat.le_of_mul_le_mul_left this (by omega)
  -- base `r`
  obtain ⟨b0, -⟩ := lucas_two hr h2
  have hC := mod_div_of_eq (a := p * (p + d)) (c := (d + h) * h) (s := p + d + h) (m := p - h)
    (by nlinarith) (by
      obtain ⟨g, rfl⟩ : ∃ g, p = h + g := ⟨p - h, by omega⟩
      have : h + g - h = g := by omega
      rw [this]; ring)
  have hD := mod_div_of_add_eq (a := p * j) (c := (d + h) * j) (q := p + d + h) (m := j)
    (Nat.mul_pos (by omega) hj) (by omega) (by ring)
  rw [hC.1, hD.1] at b0
  have : (d + h) * j ≤ (d + h) * d := Nat.mul_le_mul_left _ hjd
  have h3 : p + d + h ≤ (d + h) * j + (d + h) * h := by omega
  nlinarith

/-- The pair `(q, r)`: not both `q ∤ C(pr, rj)` and `r ∤ C(pq, qj)`. -/
theorem case_qr (hq : (p + d).Prime) (hr : (p + d + h).Prime) (hd : 0 < d) (hdh : d < h)
    (hsmall : 2 * (d + h) ^ 2 < p) {j : ℕ} (hj : 0 < j) (hj2 : 2 * j ≤ p)
    (h1 : ¬ (p + d) ∣ (p * (p + d + h)).choose ((p + d + h) * j))
    (h2 : ¬ (p + d + h) ∣ (p * (p + d)).choose ((p + d) * j)) : False := by
  have he : 2 * (d + h) + d < p := by nlinarith
  have hq0 : 0 < p + d := by omega
  -- base `q`
  obtain ⟨a0, a1⟩ := lucas_two hq h1
  have hC := mod_div_of_add_eq (a := p * (p + d + h)) (c := d * h) (q := p + d)
    (m := p + d + (h - d)) (Nat.mul_pos hd (by omega)) (by nlinarith) (by
      obtain ⟨g, rfl⟩ : ∃ g, h = d + g := ⟨h - d, by omega⟩
      have : d + g - d = g := by omega
      rw [this]; ring)
  have hB := mod_div_of_eq (a := (p + d + h) * j) (c := (h * j) % (p + d)) (s := p + d)
    (m := j + (h * j) / (p + d)) (Nat.mod_lt _ hq0) (by
      have := Nat.mod_add_div (h * j) (p + d)
      nlinarith)
  rw [hC.2, hB.2] at a1
  have hα : h * j / (p + d) ≤ h := by
    apply Nat.div_le_of_le_mul
    nlinarith
  have hlt : j + h * j / (p + d) < p + d := by omega
  have e1 : p + d + (h - d) - 1 = (h - d - 1) + (p + d) * 1 := by omega
  rw [e1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : h - d - 1 < p + d),
    Nat.mod_eq_of_lt hlt] at a1
  have hjh : j < h := by
    have := le_trans (Nat.le_add_right j (h * j / (p + d))) a1
    omega
  -- base `r`
  obtain ⟨b0, -⟩ := lucas_two hr h2
  have hE := mod_div_of_eq (a := p * (p + d)) (c := (d + h) * h) (s := p + d + h) (m := p - h)
    (by nlinarith) (by
      obtain ⟨g, rfl⟩ : ∃ g, p = h + g := ⟨p - h, by omega⟩
      have : h + g - h = g := by omega
      rw [this]; ring)
  have hhj : h * j < p := by nlinarith
  have hD := mod_div_of_add_eq (a := (p + d) * j) (c := h * j) (q := p + d + h) (m := j)
    (Nat.mul_pos (by omega) hj) (by omega) (by ring)
  rw [hE.1, hD.1] at b0
  have h3 : p + d + h ≤ h * j + (d + h) * h := by omega
  nlinarith

end Erdos700Proof
