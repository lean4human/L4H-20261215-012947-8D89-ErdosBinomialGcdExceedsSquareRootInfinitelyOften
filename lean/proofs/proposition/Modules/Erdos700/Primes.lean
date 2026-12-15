import Mathlib.NumberTheory.Chebyshev
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

-- SPDX-License-Identifier: Apache-2.0
-- Source: https://github.com/ukniusanqian-alt/erdos700-lean/blob/d664a291869092318f0620118a64076a312cc6ea/Erdos700/Primes.lean
-- Palomar registration by ukniusanqian-alt. Formal proof written by Claude Fable 5.2 in Claude Code,
-- following Adam Tresmontant’s elementary argument (https://erdosproblemaday.com/submission/yzwb6a).
-- Modified for 8D89: use ordinary Lean file headers.

/-!
# Three close primes with increasing gaps

There are arbitrarily large primes `p < p + d < p + d + h` with `0 < d < h` and
`2 * (d + h) ^ 2 < p`.
-/

namespace Erdos700Proof

open Finset

/-- If a finite set of naturals with at least `m + 3` elements has no triple `a < b < c` with
`b - a < c - b`, then two of its elements differ by at least `2 ^ (m + 1)`. -/
theorem spread_of_no_triple : ∀ (m : ℕ) (S : Finset ℕ), m + 3 ≤ S.card →
    (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → c + a ≤ 2 * b) →
    ∃ x ∈ S, ∃ y ∈ S, x + 2 ^ (m + 1) ≤ y := by
  intro m
  induction m with
  | zero =>
    intro S hS hno
    have hne : S.Nonempty := card_pos.mp (by omega)
    set a := S.min' hne with ha
    have ha_mem : a ∈ S := S.min'_mem hne
    have h1 : 2 ≤ (S.erase a).card := by rw [card_erase_of_mem ha_mem]; omega
    have hne1 : (S.erase a).Nonempty := card_pos.mp (by omega)
    set b := (S.erase a).min' hne1 with hb
    have hb_mem : b ∈ S.erase a := (S.erase a).min'_mem hne1
    have h2 : 1 ≤ ((S.erase a).erase b).card := by rw [card_erase_of_mem hb_mem]; omega
    obtain ⟨c, hc⟩ : ((S.erase a).erase b).Nonempty := card_pos.mp (by omega)
    have hc1 : c ∈ S.erase a := mem_of_mem_erase hc
    have hcb : c ≠ b := ne_of_mem_erase hc
    have hbS : b ∈ S := mem_of_mem_erase hb_mem
    have hcS : c ∈ S := mem_of_mem_erase hc1
    have hab : a < b := lt_of_le_of_ne (S.min'_le b hbS) (Ne.symm (ne_of_mem_erase hb_mem))
    have hbc : b < c := lt_of_le_of_ne ((S.erase a).min'_le c hc1) (Ne.symm hcb)
    have := hno a ha_mem b hbS c hcS hab hbc
    exact ⟨a, ha_mem, c, hcS, by simp; omega⟩
  | succ m ih =>
    intro S hS hno
    have hne : S.Nonempty := card_pos.mp (by omega)
    set a := S.min' hne with ha
    have ha_mem : a ∈ S := S.min'_mem hne
    have h1 : m + 3 ≤ (S.erase a).card := by rw [card_erase_of_mem ha_mem]; omega
    obtain ⟨x, hx, y, hy, hxy⟩ := ih (S.erase a) h1 (fun a' ha' b' hb' c' hc' =>
      hno a' (mem_of_mem_erase ha') b' (mem_of_mem_erase hb') c' (mem_of_mem_erase hc'))
    have hxS : x ∈ S := mem_of_mem_erase hx
    have hyS : y ∈ S := mem_of_mem_erase hy
    have hax : a < x := lt_of_le_of_ne (S.min'_le x hxS) (Ne.symm (ne_of_mem_erase hx))
    have hpos : 0 < 2 ^ (m + 1) := by positivity
    have := hno a ha_mem x hxS y hyS hax (by omega)
    refine ⟨a, ha_mem, y, hyS, ?_⟩
    have : 2 ^ (m + 1 + 1) = 2 * 2 ^ (m + 1) := by ring
    omega

/-- A Chebyshev-type lower bound: `2 ^ n ≤ (n + 1) * n ^ π(n)`. -/
theorem two_pow_le (n : ℕ) (hn : n ≠ 0) : 2 ^ n ≤ (n + 1) * n ^ (Nat.primesLE n).card := by
  refine (Chebyshev.two_pow_le_mul_lcmUpto n).trans (Nat.mul_le_mul_left _ ?_)
  rw [Nat.lcmUpto_eq_prod_pow_log]
  exact Finset.prod_le_pow_card _ _ _ fun p _ => Nat.pow_log_le_self p hn

theorem poly_lt_two_pow : ∀ a : ℕ, 12 ≤ a → 8 * a ^ 2 + 24 * a + 1 < 2 ^ a := by
  intro a ha
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ a ha ih =>
    have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    nlinarith

/-- There are arbitrarily large prime triples `p < p + d < p + d + h` with `0 < d < h` and
`2 * (d + h) ^ 2 < p`. -/
theorem exists_triple (B : ℕ) : ∃ p d h : ℕ, B < p ∧ p.Prime ∧ (p + d).Prime ∧
    (p + d + h).Prime ∧ 0 < d ∧ d < h ∧ 2 * (d + h) ^ 2 < p := by
  obtain ⟨a, ha12, haB⟩ : ∃ a, 12 ≤ a ∧ B ≤ a := ⟨max 12 B, le_max_left _ _, le_max_right _ _⟩
  set X := 2 ^ a with hX
  have hXpos : 1 ≤ X := Nat.one_le_two_pow
  have hXa : a < X := Nat.lt_two_pow_self
  have hXbig : 8 * a ^ 2 + 24 * a + 1 < X := poly_lt_two_pow a ha12
  -- `N = X ^ 4`, `M = 2 * X ^ 2`, block length `X`
  set S := (Nat.primesLE (X ^ 4)).filter (fun x => 2 * X ^ 2 < x) with hS
  have hcard : (Nat.primesLE (X ^ 4)).card ≤ S.card + (2 * X ^ 2 + 1) := by
    have hsub : Nat.primesLE (X ^ 4) ⊆ S ∪ range (2 * X ^ 2 + 1) := by
      intro x hx
      by_cases hlt : 2 * X ^ 2 < x
      · exact mem_union_left _ (mem_filter.mpr ⟨hx, hlt⟩)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    calc _ ≤ (S ∪ range (2 * X ^ 2 + 1)).card := card_le_card hsub
      _ ≤ S.card + (range (2 * X ^ 2 + 1)).card := card_union_le _ _
      _ = _ := by simp
  -- Chebyshev: `X ^ 4 ≤ 4 * a + 1 + 4 * a * π(X ^ 4)`
  have hcheb : X ^ 4 ≤ 4 * a + 1 + 4 * a * (Nat.primesLE (X ^ 4)).card := by
    have h1 := two_pow_le (X ^ 4) (by positivity)
    have h2 : X ^ 4 = 2 ^ (4 * a) := by rw [hX, ← pow_mul, mul_comm]
    have h3 : X ^ 4 + 1 ≤ 2 ^ (4 * a + 1) := by
      have h0 : 2 ^ (4 * a + 1) = 2 * 2 ^ (4 * a) := by ring
      have h00 : 1 ≤ X ^ 4 := Nat.one_le_pow _ _ hXpos
      rw [h0, ← h2]
      linarith
    have h4 : (X ^ 4) ^ (Nat.primesLE (X ^ 4)).card
        = 2 ^ (4 * a * (Nat.primesLE (X ^ 4)).card) := by rw [h2, ← pow_mul]
    have h5 : 2 ^ (X ^ 4) ≤ 2 ^ (4 * a + 1 + 4 * a * (Nat.primesLE (X ^ 4)).card) := by
      rw [pow_add, ← h4]
      exact h1.trans (Nat.mul_le_mul_right _ h3)
    exact (Nat.pow_le_pow_iff_right (by norm_num)).mp h5
  -- pigeonhole
  have hpig : (range (X ^ 3 + 1)).card * (a + 1) < S.card := by
    rw [card_range]
    by_contra hcon
    push Not at hcon
    have hπ : (Nat.primesLE (X ^ 4)).card ≤ (X ^ 3 + 1) * (a + 1) + (2 * X ^ 2 + 1) := by omega
    have h6 : X ^ 4 ≤ 4 * a + 1 + 4 * a * ((X ^ 3 + 1) * (a + 1) + (2 * X ^ 2 + 1)) :=
      hcheb.trans (by gcongr)
    have hX2 : X ^ 2 ≤ X ^ 3 := Nat.pow_le_pow_right hXpos (by norm_num)
    have hX3 : 1 ≤ X ^ 3 := Nat.one_le_pow _ _ hXpos
    have h7 : 4 * a + 1 + 4 * a * ((X ^ 3 + 1) * (a + 1) + (2 * X ^ 2 + 1))
        ≤ (8 * a ^ 2 + 24 * a + 1) * X ^ 3 := by nlinarith
    have h8 : (8 * a ^ 2 + 24 * a + 1) * X ^ 3 < X * X ^ 3 :=
      Nat.mul_lt_mul_of_pos_right hXbig (by omega)
    have : X * X ^ 3 = X ^ 4 := by ring
    omega
  have hmaps : ∀ x ∈ S, x / X ∈ range (X ^ 3 + 1) := by
    intro x hx
    have hx' : x ≤ X ^ 4 := Nat.le_of_mem_primesLE (mem_filter.mp hx).1
    rw [mem_range, Nat.lt_succ_iff]
    calc x / X ≤ X ^ 4 / X := Nat.div_le_div_right hx'
      _ = X ^ 3 := by rw [show X ^ 4 = X ^ 3 * X by ring]; exact Nat.mul_div_cancel _ (by omega)
  obtain ⟨i, -, hi⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps hpig
  set T := S.filter (fun x => x / X = i) with hT
  have hblock : ∀ x ∈ T, X * i ≤ x ∧ x < X * i + X := by
    intro x hx
    have hxi : x / X = i := (mem_filter.mp hx).2
    rw [← hxi]
    exact ⟨Nat.mul_div_le x X, by have := Nat.lt_mul_div_succ x (show 0 < X by omega); linarith⟩
  have hTprime : ∀ x ∈ T, x.Prime ∧ 2 * X ^ 2 < x := by
    intro x hx
    have hxS := (mem_filter.mp hx).1
    exact ⟨Nat.prime_of_mem_primesLE (mem_filter.mp hxS).1, (mem_filter.mp hxS).2⟩
  -- a triple with increasing gaps
  obtain ⟨p, hp, q, hq, r, hr, hpq, hqr, hgap⟩ : ∃ p ∈ T, ∃ q ∈ T, ∃ r ∈ T, p < q ∧ q < r ∧
      2 * q < r + p := by
    by_contra hcon
    push Not at hcon
    obtain ⟨m, rfl⟩ : ∃ m, a = m + 1 := ⟨a - 1, by omega⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := spread_of_no_triple m T (by omega) hcon
    have := hblock x hx
    have := hblock y hy
    omega
  obtain ⟨hpp, hpM⟩ := hTprime p hp
  have hbp := hblock p hp
  have hbr := hblock r hr
  refine ⟨p, q - p, r - q, ?_, hpp, ?_, ?_, by omega, by omega, ?_⟩
  · have : X ≤ X ^ 2 := by nlinarith
    omega
  · rw [show p + (q - p) = q by omega]; exact (hTprime q hq).1
  · rw [show p + (q - p) + (r - q) = r by omega]; exact (hTprime r hr).1
  · have he : q - p + (r - q) ≤ X := by omega
    have : (q - p + (r - q)) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left he 2
    omega

end Erdos700Proof
