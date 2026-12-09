/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Char2Chowla.Part27b2DCompleteChowlaFq

set_option pp.unicode.fun true
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Part 31: Elementary Dilation-Collapse Power Saving on Single Irreducible & Rough-Composite Fibres

For **every** finite characteristic-2 field `K` (`[Field K] [Fintype K] [CharP K 2]`, `q = |K| = 2^r`),
**every** `m ≥ 4`, and **every** monic polynomial `F₁ ∈ K[X]` of degree `m` possessing a monic
irreducible divisor `P ∣ F₁` of degree `m_P > m / 2` (in particular every monic irreducible
`F₁ = P`, and the entire `> 1/2`-rough Regime-1 set of density `ln 2 ≈ 69.3%` of `MonicDegK K m`,
allowing arbitrarily squarefull cofactors `R = F₁ / P`), this module proves unconditional pointwise
power saving on the single Frobenius fibre `F = F₀² + X F₁²` using a completely elementary
8th-moment polynomial dilation-collapse argument (zero Weil bounds, zero `ℓ`-adic cohomology,
zero sum-product input):

1. `sum_mul_pow_eight_le`: 3-step Cauchy–Schwarz 8th-moment inequality
   `(∑ ν_i t_i)^8 ≤ (∑ ν_i)^6 · (∑ ν_i^2) · (∑ t_i^8)`.
2. `sum_reciprocal_char_pow_eight_le`: exact 8th-moment reciprocal character sum bound over any
   characteristic-2 finite field `E`, `∑_{ξ,ζ ∈ E} |∑_{w ∈ W} ψ(ζ/(ξ+w))|^8 ≤ |E| (105 |E| |W|^4 + 7 |W|^8)`.
3. `dilation_collision_M2_le`: polynomial dilation collision bound `M₂ ≤ 3 (h + 1) q^{α + β + h}`
   combining cubic root counting (`≤ 3`) with degree-`< m` linear Bézout lift in `K[X]`.
4. `thm_localPhiSimpleK_cofactor_weighted_bound`, `thm_localPhiSimpleK_weighted_bound`, and
   `cor_localPhiSimpleK_row_L1_bound`: arbitrary `R`-periodic / `β`-weighted and row-`L¹` power
   saving on `V_A × V_B` for `localPhiSimpleK P M`.
5. `thm_rough_composite_oddFibreSumK_power_saving` and `thm_single_irred_oddFibreSumK_power_saving`:
   pointwise power saving on `oddFibreSumK (fun _ : Fin 1 => 0) m F₁` for every `> 1/2`-rough
   monic `F₁` and every monic irreducible `P` of degree `m ≥ 4`, with concrete `GaloisField 2 r`
   and `ZMod 2` corollaries.

Every declaration depends only on `propext`, `Classical.choice`, and `Quot.sound`.
-/

namespace Char2Chowla.Part31

open Polynomial Finset
open Char2Chowla.Part27a1
open Char2Chowla.Part27a2A
open Char2Chowla.Part27a2B
open Char2Chowla.Part27a3A
open Char2Chowla.Part27a3B
open Char2Chowla.Part27b2C
open Char2Chowla.Part27b2D
open scoped Classical

/-! ## §1. Three-Step Cauchy–Schwarz 8th-Moment Inequality -/

section HolderEight

/-- Elementary 3-step Cauchy–Schwarz 8th-moment inequality for nonnegative weights `ν` and values `t`. -/
theorem sum_mul_pow_eight_le {ι : Type*} (s : Finset ι) (ν t : ι → ℝ)
    (hν : ∀ i ∈ s, 0 ≤ ν i) :
    (∑ i ∈ s, ν i * t i) ^ 8 ≤
      (∑ i ∈ s, ν i) ^ 6 * (∑ i ∈ s, ν i ^ 2) * (∑ i ∈ s, t i ^ 8) := by
  have h1 : (∑ i ∈ s, ν i * t i) ^ 2 ≤ (∑ i ∈ s, ν i) * (∑ i ∈ s, ν i * t i ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (ν i))
      (fun i => Real.sqrt (ν i) * t i)
    have hl : (∑ i ∈ s, Real.sqrt (ν i) * (Real.sqrt (ν i) * t i)) = ∑ i ∈ s, ν i * t i := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (hν i hi)]
    have hr1 : (∑ i ∈ s, Real.sqrt (ν i) ^ 2) = ∑ i ∈ s, ν i :=
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hν i hi))
    have hr2 : (∑ i ∈ s, (Real.sqrt (ν i) * t i) ^ 2) = ∑ i ∈ s, ν i * t i ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [mul_pow, Real.sq_sqrt (hν i hi)]
    rwa [hl, hr1, hr2] at hcs
  have h2 : (∑ i ∈ s, ν i * t i ^ 2) ^ 2 ≤ (∑ i ∈ s, ν i) * (∑ i ∈ s, ν i * t i ^ 4) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (ν i))
      (fun i => Real.sqrt (ν i) * t i ^ 2)
    have hl : (∑ i ∈ s, Real.sqrt (ν i) * (Real.sqrt (ν i) * t i ^ 2)) =
        ∑ i ∈ s, ν i * t i ^ 2 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [← mul_assoc, Real.mul_self_sqrt (hν i hi)]
    have hr1 : (∑ i ∈ s, Real.sqrt (ν i) ^ 2) = ∑ i ∈ s, ν i :=
      Finset.sum_congr rfl (fun i hi => Real.sq_sqrt (hν i hi))
    have hr2 : (∑ i ∈ s, (Real.sqrt (ν i) * t i ^ 2) ^ 2) = ∑ i ∈ s, ν i * t i ^ 4 := by
      refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [mul_pow, Real.sq_sqrt (hν i hi), ← pow_mul]
    rwa [hl, hr1, hr2] at hcs
  have h3 : (∑ i ∈ s, ν i * t i ^ 4) ^ 2 ≤ (∑ i ∈ s, ν i ^ 2) * (∑ i ∈ s, t i ^ 8) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ν i) (fun i => t i ^ 4)
    have hr2 : (∑ i ∈ s, (t i ^ 4) ^ 2) = ∑ i ∈ s, t i ^ 8 :=
      Finset.sum_congr rfl (fun i _ => by ring)
    rwa [hr2] at hcs
  have hSν_nn : 0 ≤ ∑ i ∈ s, ν i := Finset.sum_nonneg hν
  have hSt2_nn : 0 ≤ ∑ i ∈ s, ν i * t i ^ 2 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hν i hi) (sq_nonneg _))
  have hSt4_nn : 0 ≤ ∑ i ∈ s, ν i * t i ^ 4 :=
    Finset.sum_nonneg (fun i hi => mul_nonneg (hν i hi) (by positivity))
  have h4 : (∑ i ∈ s, ν i * t i) ^ 4 ≤ (∑ i ∈ s, ν i) ^ 3 * (∑ i ∈ s, ν i * t i ^ 4) := by
    calc (∑ i ∈ s, ν i * t i) ^ 4
        = ((∑ i ∈ s, ν i * t i) ^ 2) ^ 2 := by ring
      _ ≤ ((∑ i ∈ s, ν i) * (∑ i ∈ s, ν i * t i ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sq_nonneg _) h1 2
      _ = (∑ i ∈ s, ν i) ^ 2 * (∑ i ∈ s, ν i * t i ^ 2) ^ 2 := by ring
      _ ≤ (∑ i ∈ s, ν i) ^ 2 * ((∑ i ∈ s, ν i) * (∑ i ∈ s, ν i * t i ^ 4)) :=
          mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = (∑ i ∈ s, ν i) ^ 3 * (∑ i ∈ s, ν i * t i ^ 4) := by ring
  calc (∑ i ∈ s, ν i * t i) ^ 8
      = ((∑ i ∈ s, ν i * t i) ^ 4) ^ 2 := by ring
    _ ≤ ((∑ i ∈ s, ν i) ^ 3 * (∑ i ∈ s, ν i * t i ^ 4)) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h4 2
    _ = (∑ i ∈ s, ν i) ^ 6 * (∑ i ∈ s, ν i * t i ^ 4) ^ 2 := by ring
    _ ≤ (∑ i ∈ s, ν i) ^ 6 * ((∑ i ∈ s, ν i ^ 2) * (∑ i ∈ s, t i ^ 8)) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (∑ i ∈ s, ν i) ^ 6 * (∑ i ∈ s, ν i ^ 2) * (∑ i ∈ s, t i ^ 8) := by ring

end HolderEight

/-! ## §2. Exact 8th-Moment Reciprocal Character Sum Bound over `E` (`CharP E 2`) -/

section ReciprocalEighthMoment

/-- Double factorial `(2k - 1)!!` for even-fibre pairing counts (`oddDoubleFact 4 = 105`). -/
def oddDoubleFact : ℕ → ℕ
  | 0 => 1
  | k + 1 => (2 * k + 1) * oddDoubleFact k

theorem oddDoubleFact_four : oddDoubleFact 4 = 105 := by decide

/-- Counting `2k`-tuples in `W` where every distinct value occurs an even number of times. -/
theorem card_even_fibres_le {E : Type*} (W : Finset E) :
    ∀ k : ℕ,
      ((Fintype.piFinset (fun _ : Fin (2 * k) => W)).filter
        (fun w => ∀ z : E, Even ((Finset.univ.filter (fun j : Fin (2 * k) => w j = z)).card))).card ≤
      oddDoubleFact k * W.card ^ k
  | 0 => by
    calc _ ≤ (Fintype.piFinset (fun _ : Fin 0 => W)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ = oddDoubleFact 0 * W.card ^ 0 := by simp [oddDoubleFact]
  | k + 1 => by
    set S_ev := (Fintype.piFinset (fun _ : Fin (2 * (k + 1)) => W)).filter
      (fun w => ∀ z : E, Even ((Finset.univ.filter (fun j : Fin (2 * (k + 1)) => w j = z)).card))
    set S_prev := (Fintype.piFinset (fun _ : Fin (2 * k) => W)).filter
      (fun w => ∀ z : E, Even ((Finset.univ.filter (fun j : Fin (2 * k) => w j = z)).card))
    let dropPair (i : Fin (2 * k + 1)) : Fin (2 * k) ↪ Fin (2 * (k + 1)) :=
      (i.succAboveEmb).trans (Fin.succAboveEmb (0 : Fin (2 * k + 2)))
    have hdrop_ne0 : ∀ (i : Fin (2 * k + 1)) (r : Fin (2 * k)), dropPair i r ≠ 0 := by
      intro i r; exact Fin.succAbove_ne 0 _
    have hdrop_ne_succ : ∀ (i : Fin (2 * k + 1)) (r : Fin (2 * k)),
        dropPair i r ≠ i.succ := by
      intro i r h
      have h0 : Fin.succAbove (0 : Fin (2 * k + 2)) (i.succAbove r) =
          Fin.succAbove (0 : Fin (2 * k + 2)) i := by simp [dropPair] at h
      exact Fin.succAbove_ne i r ((Fin.succAboveEmb (0 : Fin (2 * k + 2))).injective h0)
    have hdrop_mem_range : ∀ (i : Fin (2 * k + 1)) (j : Fin (2 * (k + 1))),
        j ≠ 0 → j ≠ i.succ → ∃ r : Fin (2 * k), dropPair i r = j := by
      intro i j hj0 hji
      obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have hj'i : j' ≠ i := fun h => hji (congrArg Fin.succ h)
      obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq hj'i
      exact ⟨r, by simpa [dropPair, Fin.succAbove_zero] using congrArg Fin.succ hr⟩
    have hcov : S_ev ⊆ Finset.univ.biUnion
        (fun i : Fin (2 * k + 1) => S_ev.filter (fun w => w i.succ = w 0)) := by
      intro w hw
      have hev0 := (Finset.mem_filter.mp hw).2 (w 0)
      have h0mem : (0 : Fin (2 * (k + 1))) ∈ Finset.univ.filter (fun j => w j = w 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      have hcard_ge2 : 2 ≤ (Finset.univ.filter (fun j : Fin (2 * (k + 1)) => w j = w 0)).card := by
        obtain ⟨r, hr⟩ := hev0
        have hpos : 0 < (Finset.univ.filter (fun j : Fin (2 * (k + 1)) => w j = w 0)).card :=
          Finset.card_pos.mpr ⟨0, h0mem⟩
        omega
      obtain ⟨j, hjmem, hjne0⟩ := Finset.exists_mem_ne
        (s := Finset.univ.filter (fun j : Fin (2 * (k + 1)) => w j = w 0)) (by omega) 0
      obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hjne0
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
        Finset.mem_filter.mpr ⟨hw, (Finset.mem_filter.mp hjmem).2⟩⟩
    have hslice : ∀ i : Fin (2 * k + 1),
        (S_ev.filter (fun w => w i.succ = w 0)).card ≤ W.card * S_prev.card := by
      intro i
      rw [← Finset.card_product]
      refine Finset.card_le_card_of_injOn (fun w => (w 0, fun r => w (dropPair i r))) ?_ ?_
      · intro w hw
        have hw_ev := (Finset.mem_filter.mp hw).1
        have hw_eq := (Finset.mem_filter.mp hw).2
        have hw_pi := (Finset.mem_filter.mp hw_ev).1
        have hw_all := (Finset.mem_filter.mp hw_ev).2
        refine Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mp hw_pi 0,
          Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr (fun r => Fintype.mem_piFinset.mp hw_pi _),
            fun z => ?_⟩⟩
        have hfib_eq : (Finset.univ.filter (fun r : Fin (2 * k) => w (dropPair i r) = z)).card =
            ((Finset.univ.filter (fun j : Fin (2 * (k + 1)) => w j = z)).erase 0 |>.erase i.succ).card := by
          refine Finset.card_bij (fun r _ => dropPair i r) ?_ ?_ ?_
          · intro r hr
            refine Finset.mem_erase.mpr ⟨hdrop_ne_succ i r,
              Finset.mem_erase.mpr ⟨hdrop_ne0 i r,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩⟩
          · intro r₁ _ r₂ _ h; exact (dropPair i).injective h
          · intro j hj
            have hj1 := Finset.mem_erase.mp hj
            have hj2 := Finset.mem_erase.mp hj1.2
            obtain ⟨r, rfl⟩ := hdrop_mem_range i j hj2.1 hj1.1
            exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj2.2).2⟩, rfl⟩
        rw [hfib_eq]
        set Fz := Finset.univ.filter (fun j : Fin (2 * (k + 1)) => w j = z)
        have hFz_ev : Even Fz.card := hw_all z
        by_cases h0z : w 0 = z
        · have h0m : (0 : Fin (2 * (k + 1))) ∈ Fz := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0z⟩
          have him : i.succ ∈ Fz.erase 0 := Finset.mem_erase.mpr ⟨Fin.succ_ne_zero i,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq.trans h0z⟩⟩
          rw [Finset.card_erase_of_mem him, Finset.card_erase_of_mem h0m]
          obtain ⟨r, hr⟩ := hFz_ev
          have hge2 : 2 ≤ Fz.card := Finset.one_lt_card.mpr ⟨0, h0m, i.succ,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw_eq.trans h0z⟩, (Fin.succ_ne_zero i).symm⟩
          exact ⟨r - 1, by omega⟩
        · have h0nm : (0 : Fin (2 * (k + 1))) ∉ Fz := fun hm => h0z (Finset.mem_filter.mp hm).2
          have hinm : i.succ ∉ Fz.erase 0 := fun hm =>
            h0z (hw_eq.symm.trans (Finset.mem_filter.mp (Finset.mem_erase.mp hm).2).2)
          rw [Finset.erase_eq_of_notMem hinm, Finset.erase_eq_of_notMem h0nm]
          exact hFz_ev
      · intro w₁ hw₁ w₂ hw₂ heq
        have h0 : w₁ 0 = w₂ 0 := congrArg Prod.fst heq
        have hrest : (fun r => w₁ (dropPair i r)) = (fun r => w₂ (dropPair i r)) := congrArg Prod.snd heq
        funext j
        by_cases hj0 : j = 0
        · rw [hj0, h0]
        · by_cases hji : j = i.succ
          · rw [hji, (Finset.mem_filter.mp hw₁).2, (Finset.mem_filter.mp hw₂).2, h0]
          · obtain ⟨r, rfl⟩ := hdrop_mem_range i j hj0 hji
            exact congrFun hrest r
    have hih := card_even_fibres_le W k
    calc S_ev.card
        ≤ (Finset.univ.biUnion (fun i : Fin (2 * k + 1) =>
            S_ev.filter (fun w => w i.succ = w 0))).card := Finset.card_le_card hcov
      _ ≤ ∑ i : Fin (2 * k + 1), (S_ev.filter (fun w => w i.succ = w 0)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin (2 * k + 1), (W.card * S_prev.card) := Finset.sum_le_sum (fun i _ => hslice i)
      _ = (2 * k + 1) * (W.card * S_prev.card) := by simp
      _ ≤ (2 * k + 1) * (W.card * (oddDoubleFact k * W.card ^ k)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hih)
      _ = oddDoubleFact (k + 1) * W.card ^ (k + 1) := by
          simp only [oddDoubleFact, pow_succ]; ring

/-- In characteristic 2, summing `f (w j)` over `j : Fin n` cancels every even-multiplicity fibre,
leaving only values `z` whose fibre has odd cardinality. -/
theorem sum_fin_char2_eq_sum_odd_fibres {E : Type*} [Field E] [CharP E 2] {n : ℕ}
    (w : Fin n → E) (f : E → E) :
    (∑ j : Fin n, f (w j)) =
      ∑ z ∈ (Finset.univ.image w).filter
        (fun z => Odd ((Finset.univ.filter (fun j : Fin n => w j = z)).card)), f z := by
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin n)), w j ∈ Finset.univ.image w :=
    fun j _ => Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ z ∈ Finset.univ.image w,
      (∑ j ∈ Finset.univ.filter (fun j : Fin n => w j = z), f (w j)) =
        if Odd ((Finset.univ.filter (fun j : Fin n => w j = z)).card) then f z else 0 := by
    intro z _
    have hcongr : (∑ j ∈ Finset.univ.filter (fun j : Fin n => w j = z), f (w j)) =
        ((Finset.univ.filter (fun j : Fin n => w j = z)).card : E) * f z := by
      rw [Finset.sum_congr rfl (fun j hj => congrArg f (Finset.mem_filter.mp hj).2),
        Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    set c := (Finset.univ.filter (fun j : Fin n => w j = z)).card
    rcases Nat.even_or_odd c with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hnot : ¬ Odd c := Nat.not_odd_iff_even.mpr ⟨r, hr⟩
      rw [ite_eq_right hnot, hr, show (r + r : ℕ) = 2 * r by ring, Nat.cast_mul, Nat.cast_ofNat,
        two_eq_zero_K, zero_mul, zero_mul]
    · have hodd : Odd c := ⟨r, hr⟩
      rw [ite_eq_left hodd, hr, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
        two_eq_zero_K, zero_mul, zero_add, one_mul]
  rw [Finset.sum_congr rfl hfib, Finset.sum_ite, Finset.sum_const_zero, add_zero]

/-- **Elementary char-2 rational root bound**: for any nonempty `S : Finset E` (`CharP E 2`),
at most `S.card - 1` elements `ξ : E` avoid `S` and satisfy `∑_{z ∈ S} (ξ + z)⁻¹ = 0`. -/
theorem card_reciprocal_sum_zero_le {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (S : Finset E) (hS : S.Nonempty) :
    (Finset.univ.filter (fun ξ : E =>
        (∀ z ∈ S, ξ + z ≠ 0) ∧ (∑ z ∈ S, (ξ + z)⁻¹) = 0)).card ≤ S.card - 1 := by
  let G : E[X] := ∑ z ∈ S, ∏ y ∈ S.erase z, (Polynomial.X + Polynomial.C y)
  have hdeg_term : ∀ z ∈ S,
      (∏ y ∈ S.erase z, (Polynomial.X + Polynomial.C y)).natDegree ≤ S.card - 1 := by
    intro z hz
    have hle : (∏ y ∈ S.erase z, (Polynomial.X + Polynomial.C y)).natDegree ≤
        ∑ y ∈ S.erase z, (Polynomial.X + Polynomial.C y).natDegree :=
      Polynomial.natDegree_prod_le _ _
    refine hle.trans ?_
    have h1 : ∀ y : E, (Polynomial.X + Polynomial.C y).natDegree = 1 :=
      fun y => Polynomial.natDegree_X_add_C y
    simp only [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hz, le_refl]
  have hG_deg : G.natDegree ≤ S.card - 1 :=
    (Polynomial.natDegree_sum_le _ _).trans
      (Finset.sup_le (fun z hz => hdeg_term z hz))
  have hG_ne : G ≠ 0 := by
    obtain ⟨z₀, hz₀⟩ := hS
    intro h0
    have hev : G.eval z₀ = 0 := by rw [h0, Polynomial.eval_zero]
    have hval : G.eval z₀ = ∏ y ∈ S.erase z₀, (z₀ + y) := by
      dsimp only [G]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      rw [Finset.sum_eq_single z₀]
      · simp
      · intro z hz hne
        simp only [Polynomial.coe_evalRingHom, Polynomial.eval_prod]
        refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hne.symm, hz₀⟩) ?_
        simp [add_self_K]
      · intro h; exact absurd hz₀ h
    rw [hval] at hev
    have hnz : ∏ y ∈ S.erase z₀, (z₀ + y) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr (fun y hy => ?_)
      intro hzy
      exact (Finset.mem_erase.mp hy).1 ((add_eq_zero_iff_eq_K.mp hzy).symm)
    exact hnz hev
  have hsub : Finset.univ.filter (fun ξ : E =>
        (∀ z ∈ S, ξ + z ≠ 0) ∧ (∑ z ∈ S, (ξ + z)⁻¹) = 0) ⊆ G.roots.toFinset := by
    intro ξ hξ
    obtain ⟨havoid, hsum0⟩ := (Finset.mem_filter.mp hξ).2
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hG_ne, Polynomial.IsRoot.def]
    have hprod_eval : (∏ y ∈ S, (ξ + y)) * (∑ z ∈ S, (ξ + z)⁻¹) = G.eval ξ := by
      rw [Finset.mul_sum]
      dsimp only [G]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl (fun z hz => ?_)
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_prod, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_C]
      rw [← Finset.mul_prod_erase S (fun y => ξ + y) hz, mul_comm (ξ + z), mul_assoc,
        mul_inv_cancel₀ (havoid z hz), mul_one]
    rw [← hprod_eval, hsum0, mul_zero]
  calc (Finset.univ.filter (fun ξ : E =>
          (∀ z ∈ S, ξ + z ≠ 0) ∧ (∑ z ∈ S, (ξ + z)⁻¹) = 0)).card
      ≤ G.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ G.roots.card := Multiset.toFinset_card_le _
    _ ≤ G.natDegree := Polynomial.card_roots' G
    _ ≤ S.card - 1 := hG_deg

/-- Additive character orthogonality for `signZ2 (tr (ζ * y))` over a char-2 finite field `E`. -/
theorem sum_signZ2_tr_mul_K {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (tr : E →+ ZMod 2) (htr : ∃ z : E, tr z ≠ 0) (y : E) :
    (∑ ζ : E, Char2Chowla.Part1.signZ2 (tr (ζ * y))) =
      if y = 0 then (Fintype.card E : ℤ) else 0 := by
  by_cases hy : y = 0
  · subst hy; simp [Char2Chowla.Part1.signZ2_zero]
  · rw [ite_eq_right hy]
    obtain ⟨z₀, hz₀⟩ := htr
    have htr1 : tr z₀ = 1 := by
      have hdich : tr z₀ = 0 ∨ tr z₀ = 1 := by
        generalize tr z₀ = x; fin_cases x
        · exact Or.inl rfl
        · exact Or.inr rfl
      exact hdich.resolve_left hz₀
    set δ : E := z₀ * y⁻¹
    have hδy : tr (δ * y) = 1 := by
      dsimp only [δ]; rw [mul_assoc, inv_mul_cancel₀ hy, mul_one, htr1]
    have hneg : (∑ ζ : E, Char2Chowla.Part1.signZ2 (tr (ζ * y))) =
        -(∑ ζ : E, Char2Chowla.Part1.signZ2 (tr (ζ * y))) := by
      calc (∑ ζ : E, Char2Chowla.Part1.signZ2 (tr (ζ * y)))
          = ∑ ζ : E, Char2Chowla.Part1.signZ2 (tr ((ζ + δ) * y)) := by
              refine (Equiv.sum_comp (Equiv.addRight δ)
                (fun ζ : E => Char2Chowla.Part1.signZ2 (tr (ζ * y)))).symm
        _ = ∑ ζ : E, (-Char2Chowla.Part1.signZ2 (tr (ζ * y))) := by
              refine Finset.sum_congr rfl (fun ζ _ => ?_)
              rw [add_mul, map_add, hδy, Char2Chowla.Part1.signZ2_add, Char2Chowla.Part1.signZ2_one]
              ring
        _ = -(∑ ζ : E, Char2Chowla.Part1.signZ2 (tr (ζ * y))) :=
            Finset.sum_neg_distrib (f := fun ζ : E => Char2Chowla.Part1.signZ2 (tr (ζ * y)))
    omega

/-- **Exact 8th-moment reciprocal character sum bound** over any characteristic-2 finite field `E`:
`∑_{ξ, ζ ∈ E} |∑_{w ∈ W, ξ + w ≠ 0} ψ(ζ / (ξ + w))|^8 ≤ |E| · (105 |E| |W|^4 + 7 |W|^8)`. -/
theorem sum_reciprocal_char_pow_eight_le {E : Type*} [Field E] [Fintype E] [CharP E 2]
    (tr : E →+ ZMod 2) (htr : ∃ z : E, tr z ≠ 0) (W : Finset E) :
    (∑ ξ : E, ∑ ζ : E,
        ((∑ w ∈ W, if ξ + w = 0 then (0 : ℤ) else Char2Chowla.Part1.signZ2 (tr (ζ / (ξ + w))) : ℤ) : ℝ) ^ 8) ≤
      (Fintype.card E : ℝ) *
        (105 * (Fintype.card E : ℝ) * (W.card : ℝ) ^ 4 + 7 * (W.card : ℝ) ^ 8) := by
  let f : E → E → E → ℤ := fun ξ ζ w =>
    if ξ + w = 0 then 0 else Char2Chowla.Part1.signZ2 (tr (ζ / (ξ + w)))
  have hinner_int : ∀ ξ : E,
      (∑ ζ : E, (∑ w ∈ W, f ξ ζ w) ^ 8) =
        (Fintype.card E : ℤ) *
          (((Fintype.piFinset (fun _ : Fin 8 => W)).filter
            (fun w => (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card : ℤ) := by
    intro ξ
    have hexp : ∀ ζ : E, (∑ w ∈ W, f ξ ζ w) ^ 8 =
        ∑ w ∈ Fintype.piFinset (fun _ : Fin 8 => W), ∏ j : Fin 8, f ξ ζ (w j) := by
      intro ζ
      exact Finset.sum_pow' W (f ξ ζ) 8
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hterm : ∀ w ∈ Fintype.piFinset (fun _ : Fin 8 => W),
        (∑ ζ : E, ∏ j : Fin 8, f ξ ζ (w j)) =
          if (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0
          then (Fintype.card E : ℤ) else 0 := by
      intro w _
      by_cases hall : ∀ j : Fin 8, ξ + w j ≠ 0
      · have hprod : ∀ ζ : E, (∏ j : Fin 8, f ξ ζ (w j)) =
            Char2Chowla.Part1.signZ2 (tr (ζ * ∑ j : Fin 8, (ξ + w j)⁻¹)) := by
          intro ζ
          have h1 : (∏ j : Fin 8, f ξ ζ (w j)) =
              ∏ j : Fin 8, Char2Chowla.Part1.signZ2 (tr (ζ * (ξ + w j)⁻¹)) := by
            refine Finset.prod_congr rfl (fun j _ => ?_)
            dsimp only [f]; rw [ite_eq_right (hall j), div_eq_mul_inv]
          rw [h1, prod_signZ2_K, ← map_sum, ← Finset.mul_sum]
        simp_rw [hprod]
        rw [sum_signZ2_tr_mul_K tr htr]
        by_cases hsum0 : (∑ j : Fin 8, (ξ + w j)⁻¹) = 0
        · simp [hall, hsum0]
        · simp [hall, hsum0]
      · rw [ite_eq_right (fun h => hall h.1)]
        push Not at hall
        obtain ⟨j₀, hj₀⟩ := hall
        refine Finset.sum_eq_zero (fun ζ _ => ?_)
        exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by dsimp only [f]; rw [ite_eq_left hj₀])
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  set W8 := Fintype.piFinset (fun _ : Fin 8 => W)
  have hcount :
      (∑ ξ : E, (W8.filter (fun w =>
          (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card) ≤
        105 * Fintype.card E * W.card ^ 4 + 7 * W.card ^ 8 := by
    have hswap :
        (∑ ξ : E, (W8.filter (fun w =>
            (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card) =
          ∑ w ∈ W8, (Finset.univ.filter (fun ξ : E =>
            (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    let isEvenW : (Fin 8 → E) → Prop := fun w =>
      ∀ z : E, Even ((Finset.univ.filter (fun j : Fin 8 => w j = z)).card)
    rw [← Finset.sum_filter_add_sum_filter_not W8 isEvenW]
    have hpart1 : (∑ w ∈ W8.filter isEvenW,
          (Finset.univ.filter (fun ξ : E =>
            (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card) ≤
        105 * Fintype.card E * W.card ^ 4 := by
      calc _ ≤ ∑ _w ∈ W8.filter isEvenW, Fintype.card E :=
            Finset.sum_le_sum (fun w _ => (Finset.card_filter_le _ _).trans_eq Finset.card_univ)
        _ = (W8.filter isEvenW).card * Fintype.card E := by simp
        _ ≤ (oddDoubleFact 4 * W.card ^ 4) * Fintype.card E := by
            refine Nat.mul_le_mul_right _ ?_
            convert card_even_fibres_le W 4
        _ = 105 * Fintype.card E * W.card ^ 4 := by rw [oddDoubleFact_four]; ring
    have hpart2 : (∑ w ∈ W8.filter (fun w => ¬ isEvenW w),
          (Finset.univ.filter (fun ξ : E =>
            (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card) ≤
        7 * W.card ^ 8 := by
      have hper : ∀ w ∈ W8.filter (fun w => ¬ isEvenW w),
          (Finset.univ.filter (fun ξ : E =>
            (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card ≤ 7 := by
        intro w hw
        have hnot : ¬ isEvenW w := (Finset.mem_filter.mp hw).2
        set S := (Finset.univ.image w).filter
          (fun z => Odd ((Finset.univ.filter (fun j : Fin 8 => w j = z)).card))
        have hSne : S.Nonempty := by
          dsimp only [isEvenW] at hnot; push Not at hnot
          obtain ⟨z₀, hz₀⟩ := hnot
          have hpos : 0 < (Finset.univ.filter (fun j : Fin 8 => w j = z₀)).card := by
            obtain ⟨r, hr⟩ := hz₀; omega
          obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp hpos
          exact ⟨z₀, Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨j₀, Finset.mem_univ _, (Finset.mem_filter.mp hj₀).2⟩, hz₀⟩⟩
        have hScard : S.card ≤ 8 := by
          calc S.card ≤ (Finset.univ.image w).card := Finset.card_filter_le _ _
            _ ≤ (Finset.univ : Finset (Fin 8)).card := Finset.card_image_le
            _ = 8 := Fintype.card_fin 8
        have hsub : Finset.univ.filter (fun ξ : E =>
              (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0) ⊆
            Finset.univ.filter (fun ξ : E =>
              (∀ z ∈ S, ξ + z ≠ 0) ∧ (∑ z ∈ S, (ξ + z)⁻¹) = 0) := by
          intro ξ hξ
          obtain ⟨havoid, hsum0⟩ := (Finset.mem_filter.mp hξ).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro z hz
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hz).1
            exact havoid j
          · rw [← sum_fin_char2_eq_sum_odd_fibres w (fun z => (ξ + z)⁻¹)]
            exact hsum0
        exact (Finset.card_le_card hsub).trans
          ((card_reciprocal_sum_zero_le S hSne).trans (by omega))
      calc _ ≤ ∑ _w ∈ W8.filter (fun w => ¬ isEvenW w), 7 := Finset.sum_le_sum hper
        _ = (W8.filter (fun w => ¬ isEvenW w)).card * 7 := by simp
        _ ≤ W8.card * 7 := Nat.mul_le_mul_right _ (Finset.card_filter_le _ _)
        _ = 7 * W.card ^ 8 := by simp [W8, Fintype.card_piFinset, mul_comm]
    exact Nat.add_le_add hpart1 hpart2
  have hcast :
      (∑ ξ : E, ∑ ζ : E, ((∑ w ∈ W, f ξ ζ w : ℤ) : ℝ) ^ 8) =
        (((∑ ξ : E, ∑ ζ : E, (∑ w ∈ W, f ξ ζ w) ^ 8 : ℤ) : ℝ)) := by
    push_cast; rfl
  rw [hcast]
  simp_rw [hinner_int]
  rw [← Finset.mul_sum]
  push_cast
  have hcountR :
      (∑ ξ : E, ((W8.filter (fun w =>
          (∀ j : Fin 8, ξ + w j ≠ 0) ∧ (∑ j : Fin 8, (ξ + w j)⁻¹) = 0)).card : ℝ)) ≤
        105 * (Fintype.card E : ℝ) * (W.card : ℝ) ^ 4 + 7 * (W.card : ℝ) ^ 8 := by
    exact_mod_cast hcount
  exact mul_le_mul_of_nonneg_left hcountR (by positivity)

end ReciprocalEighthMoment

/-! ## §3. Polynomial Dilation Collision Bound (`M₂ ≤ 3 (h + 1) q^{α + β + h}`) -/

section DilationCollision

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- Injectivity of `AdjoinRoot.mk P` on `degreeLT K d` whenever `d ≤ P.natDegree`. -/
theorem mk_injOn_degreeLTK {P : K[X]} {d : ℕ} (hd : d ≤ P.natDegree) :
    ∀ a₁ a₂ : Polynomial.degreeLT K d, AdjoinRoot.mk P a₁.1 = AdjoinRoot.mk P a₂.1 → a₁ = a₂ := by
  intro a₁ a₂ hmk
  apply Subtype.ext
  have hdvd : P ∣ a₁.1 - a₂.1 := AdjoinRoot.mk_eq_zero.mp (by rw [map_sub, hmk, sub_self])
  have hmem : a₁.1 - a₂.1 ∈ Polynomial.degreeLT K d := Submodule.sub_mem _ a₁.2 a₂.2
  by_contra hne
  have hsub_ne : a₁.1 - a₂.1 ≠ 0 := sub_ne_zero.mpr hne
  have hlt : (a₁.1 - a₂.1).natDegree < P.natDegree :=
    (natDegree_lt_of_mem_degreeLTK hmem hsub_ne).trans_le hd
  have hle : P.natDegree ≤ (a₁.1 - a₂.1).natDegree := Polynomial.natDegree_le_of_dvd hdvd hsub_ne
  omega

/-- Cubic root bound in any field `E`: for `lam : E`, at most `3` elements `y : E` satisfy `y^3 = lam`. -/
theorem card_cube_eq_le_three {E : Type*} [Field E] [Fintype E] (lam : E) :
    (Finset.univ.filter (fun y : E => y ^ 3 = lam)).card ≤ 3 := by
  let Q : E[X] := Polynomial.X ^ 3 - Polynomial.C lam
  have hQm : Q.Monic := by
    refine (Polynomial.monic_X_pow 3).sub_of_left ?_
    rw [Polynomial.degree_X_pow]
    exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  have hQd : Q.natDegree = 3 := by
    have hlt : (Polynomial.C lam).natDegree < (Polynomial.X ^ 3 : E[X]).natDegree := by
      rw [Polynomial.natDegree_C, Polynomial.natDegree_X_pow]; omega
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]
  have hsub : Finset.univ.filter (fun y : E => y ^ 3 = lam) ⊆ Q.roots.toFinset := by
    intro y hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQm.ne_zero, Polynomial.IsRoot.def]
    simp [Q, (Finset.mem_filter.mp hy).2]
  calc (Finset.univ.filter (fun y : E => y ^ 3 = lam)).card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ = 3 := hQd

/-- Standard combinatorial identity: sum of squared fibre sizes equals number of colliding pairs. -/
theorem sum_card_filter_sq_eq_card_pairs {ι₁ ι₂ : Type*} [Fintype ι₂]
    (s : Finset ι₁) (f : ι₁ → ι₂) :
    (∑ y : ι₂, (s.filter (fun x => f x = y)).card ^ 2) =
      ((s ×ˢ s).filter (fun p => f p.1 = f p.2)).card := by
  have h1 : ∀ y : ι₂, (s.filter (fun x => f x = y)).card ^ 2 =
      ((s ×ˢ s).filter (fun p => f p.1 = y ∧ f p.2 = y)).card := by
    intro y
    rw [sq, ← Finset.card_product]
    congr 1; ext ⟨a, b⟩; simp [and_left_comm, and_assoc]
  simp_rw [h1]
  rw [← Finset.card_biUnion]
  · congr 1; ext ⟨a, b⟩
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨y, ⟨hab, h1, h2⟩⟩; exact ⟨hab, h1.trans h2.symm⟩
    · rintro ⟨hab, heq⟩; exact ⟨f a, hab, rfl, heq.symm⟩
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact hne ((Finset.mem_filter.mp hp1).2.1.symm.trans (Finset.mem_filter.mp hp2).2.1)

omit [Fintype K] [CharP K 2] in
/-- Monic gcd of two nonzero polynomials `u₁, u₂ : K[X]`, dividing both with coprime quotients. -/
theorem exists_monic_gcd_coprime {u₁ u₂ : K[X]} (hu₁ : u₁ ≠ 0) :
    ∃ g : K[X], g.Monic ∧ g ∣ u₁ ∧ g ∣ u₂ ∧ IsCoprime (u₁ / g) (u₂ / g) := by
  set g₀ := EuclideanDomain.gcd u₁ u₂
  have hg₀_ne : g₀ ≠ 0 := fun hz => hu₁ (zero_dvd_iff.mp (hz ▸ EuclideanDomain.gcd_dvd_left u₁ u₂))
  set c := g₀.leadingCoeff⁻¹
  set g := Polynomial.C c * g₀
  have hgm : g.Monic := by
    unfold Polynomial.Monic; dsimp only [g, c]
    rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
      inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne)]
  have hg1 : g ∣ u₁ := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_left u₁ u₂
    refine ⟨Polynomial.C g₀.leadingCoeff * q, ?_⟩
    dsimp only [g, c]
    rw [show Polynomial.C g₀.leadingCoeff⁻¹ * g₀ * (Polynomial.C g₀.leadingCoeff * q) =
        Polynomial.C (g₀.leadingCoeff⁻¹ * g₀.leadingCoeff) * (g₀ * q) by rw [map_mul]; ring]
    rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne), map_one, one_mul, ← hq]
  have hg2 : g ∣ u₂ := by
    obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right u₁ u₂
    refine ⟨Polynomial.C g₀.leadingCoeff * q, ?_⟩
    dsimp only [g, c]
    rw [show Polynomial.C g₀.leadingCoeff⁻¹ * g₀ * (Polynomial.C g₀.leadingCoeff * q) =
        Polynomial.C (g₀.leadingCoeff⁻¹ * g₀.leadingCoeff) * (g₀ * q) by rw [map_mul]; ring]
    rw [inv_mul_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr hg₀_ne), map_one, one_mul, ← hq]
  have hbez : g = u₁ * (Polynomial.C c * EuclideanDomain.gcdA u₁ u₂) +
      u₂ * (Polynomial.C c * EuclideanDomain.gcdB u₁ u₂) := by
    have h0 := EuclideanDomain.gcd_eq_gcd_ab u₁ u₂
    dsimp only [g]
    calc Polynomial.C c * g₀ = Polynomial.C c * (u₁ * EuclideanDomain.gcdA u₁ u₂ +
            u₂ * EuclideanDomain.gcdB u₁ u₂) := by rw [← h0]
      _ = _ := by ring
  have hv1 : g * (u₁ / g) = u₁ := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1
  have hv2 : g * (u₂ / g) = u₂ := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg2
  have hcop : IsCoprime (u₁ / g) (u₂ / g) := by
    refine ⟨Polynomial.C c * EuclideanDomain.gcdA u₁ u₂,
      Polynomial.C c * EuclideanDomain.gcdB u₁ u₂, ?_⟩
    apply mul_left_cancel₀ hgm.ne_zero
    calc g * (Polynomial.C c * EuclideanDomain.gcdA u₁ u₂ * (u₁ / g) +
            Polynomial.C c * EuclideanDomain.gcdB u₁ u₂ * (u₂ / g))
        = (g * (u₁ / g)) * (Polynomial.C c * EuclideanDomain.gcdA u₁ u₂) +
          (g * (u₂ / g)) * (Polynomial.C c * EuclideanDomain.gcdB u₁ u₂) := by ring
      _ = u₁ * (Polynomial.C c * EuclideanDomain.gcdA u₁ u₂) +
          u₂ * (Polynomial.C c * EuclideanDomain.gcdB u₁ u₂) := by rw [hv1, hv2]
      _ = g := hbez.symm
      _ = g * 1 := (mul_one g).symm
  exact ⟨g, hgm, hg1, hg2, hcop⟩

/-- Linear polynomial equation bound: for fixed `u₁, u₂ : MonicDegK K h` with monic gcd `g` and
coprime quotients, at most `q^{α - h + deg g}` pairs `(a₁, a₂) ∈ (degreeLT K α)²` satisfy
`u₂ * a₁ + u₁ * a₂ = R` in `K[X]`. -/
theorem card_linear_poly_eq_le {α h : ℕ} (hh : h ≤ α)
    (u₁ u₂ : MonicDegK K h) (g : K[X]) (hgm : g.Monic)
    (hg1 : g ∣ u₁.1) (hg2 : g ∣ u₂.1)
    (hcop : IsCoprime (u₁.1 / g) (u₂.1 / g)) (R : K[X]) :
    letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
    (Finset.univ.filter (fun p : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
      u₂.1 * p.1.1 + u₁.1 * p.2.1 = R)).card ≤ qK K ^ (α - h + g.natDegree) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K (α - h + g.natDegree)) :=
    fintypeDegreeLTK K (α - h + g.natDegree)
  set S := Finset.univ.filter (fun p : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
    u₂.1 * p.1.1 + u₁.1 * p.2.1 = R)
  by_cases hne : S.Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    have hp₀eq : u₂.1 * p₀.1.1 + u₁.1 * p₀.2.1 = R := (Finset.mem_filter.mp hp₀).2
    set v₁ := u₁.1 / g
    set v₂ := u₂.1 / g
    have hv1 : g * v₁ = u₁.1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg1
    have hv2 : g * v₂ = u₂.1 := EuclideanDomain.mul_div_cancel' hgm.ne_zero hg2
    have hv1_ne : v₁ ≠ 0 := fun hz => u₁.2.1.ne_zero (by rw [← hv1, hz, mul_zero])
    have hv2_ne : v₂ ≠ 0 := fun hz => u₂.2.1.ne_zero (by rw [← hv2, hz, mul_zero])
    have hgd : g.natDegree ≤ h := by
      have := Polynomial.natDegree_le_of_dvd hg1 u₁.2.1.ne_zero; rwa [u₁.2.2] at this
    have hv1_deg : v₁.natDegree = h - g.natDegree := by
      have hmul := Polynomial.natDegree_mul hgm.ne_zero hv1_ne
      rw [hv1, u₁.2.2] at hmul; omega
    have hdiff_v : ∀ p ∈ S, v₂ * (p.1.1 + p₀.1.1) = v₁ * (p.2.1 + p₀.2.1) := by
      intro p hp
      have hpeq : u₂.1 * p.1.1 + u₁.1 * p.2.1 = R := (Finset.mem_filter.mp hp).2
      have hdiff : u₂.1 * (p.1.1 + p₀.1.1) = u₁.1 * (p.2.1 + p₀.2.1) := by
        have h0 : u₂.1 * (p.1.1 + p₀.1.1) + u₁.1 * (p.2.1 + p₀.2.1) = 0 := by
          calc _ = (u₂.1 * p.1.1 + u₁.1 * p.2.1) + (u₂.1 * p₀.1.1 + u₁.1 * p₀.2.1) := by ring
            _ = R + R := by rw [hpeq, hp₀eq]
            _ = 0 := add_self_polyK R
        exact add_eq_zero_iff_eq_polyK.mp h0
      apply mul_left_cancel₀ hgm.ne_zero
      calc g * (v₂ * (p.1.1 + p₀.1.1)) = (g * v₂) * (p.1.1 + p₀.1.1) := by ring
        _ = u₂.1 * (p.1.1 + p₀.1.1) := by rw [hv2]
        _ = u₁.1 * (p.2.1 + p₀.2.1) := hdiff
        _ = (g * v₁) * (p.2.1 + p₀.2.1) := by rw [hv1]
        _ = g * (v₁ * (p.2.1 + p₀.2.1)) := by ring
    have hdvd_v1 : ∀ p ∈ S, v₁ ∣ p.1.1 + p₀.1.1 := fun p hp =>
      hcop.dvd_of_dvd_mul_left ⟨p.2.1 + p₀.2.1, hdiff_v p hp⟩
    set T := (Finset.univ : Finset (Polynomial.degreeLT K (α - h + g.natDegree))).image Subtype.val
    have hT_card : T.card = qK K ^ (α - h + g.natDegree) := by
      rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
        card_degreeLTK (K := K)]
    rw [← hT_card]
    refine Finset.card_le_card_of_injOn (fun p => (p.1.1 + p₀.1.1) / v₁) ?_ ?_
    · intro p hp
      have hmul : v₁ * ((p.1.1 + p₀.1.1) / v₁) = p.1.1 + p₀.1.1 :=
        EuclideanDomain.mul_div_cancel' hv1_ne (hdvd_v1 p hp)
      have hmem_deg : (p.1.1 + p₀.1.1) / v₁ ∈ Polynomial.degreeLT K (α - h + g.natDegree) := by
        by_cases hq0 : (p.1.1 + p₀.1.1) / v₁ = 0
        · rw [hq0]; exact Submodule.zero_mem _
        · have hsum_ne : p.1.1 + p₀.1.1 ≠ 0 := by rw [← hmul]; exact mul_ne_zero hv1_ne hq0
          have hsum_mem : p.1.1 + p₀.1.1 ∈ Polynomial.degreeLT K α := Submodule.add_mem _ p.1.2 p₀.1.2
          have hsum_lt : (p.1.1 + p₀.1.1).natDegree < α := natDegree_lt_of_mem_degreeLTK hsum_mem hsum_ne
          have hdeg_mul := Polynomial.natDegree_mul hv1_ne hq0
          rw [hmul, hv1_deg] at hdeg_mul
          exact mem_degreeLTK_of_natDegree_lt (by omega)
      exact Finset.mem_image.mpr ⟨⟨_, hmem_deg⟩, Finset.mem_univ _, rfl⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      have ha1 : p₁.1.1 + p₀.1.1 = p₂.1.1 + p₀.1.1 := by
        rw [← EuclideanDomain.mul_div_cancel' hv1_ne (hdvd_v1 p₁ hp₁),
          ← EuclideanDomain.mul_div_cancel' hv1_ne (hdvd_v1 p₂ hp₂), heq]
      have hp1_eq : p₁.1 = p₂.1 := Subtype.ext (add_right_cancel ha1)
      have hp2_eq : p₁.2 = p₂.2 := by
        apply Subtype.ext
        have h1 := hdiff_v p₁ hp₁; have h2 := hdiff_v p₂ hp₂
        rw [hp1_eq] at h1
        have h3 : v₁ * (p₁.2.1 + p₀.2.1) = v₁ * (p₂.2.1 + p₀.2.1) := h1.symm.trans h2
        exact add_right_cancel (mul_left_cancel₀ hv1_ne h3)
      exact Prod.ext hp1_eq hp2_eq
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

omit [CharP K 2] in
/-- Count of monic degree-`h` polynomials divisible by a fixed monic `g` of degree `d ≤ h`. -/
theorem card_monicDegK_dvd_le {h d : ℕ} (hd : d ≤ h) (g : MonicDegK K d) :
    letI : Fintype (MonicDegK K h) := fintypeMonicDegK K h
    (Finset.univ.filter (fun u : MonicDegK K h => g.1 ∣ u.1)).card ≤ qK K ^ (h - d) := by
  let _ : Fintype (MonicDegK K h) := fintypeMonicDegK K h
  let _ : Fintype (MonicDegK K (h - d)) := fintypeMonicDegK K (h - d)
  set T := (Finset.univ : Finset (MonicDegK K (h - d))).image Subtype.val
  have hT : T.card = qK K ^ (h - d) := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ,
      card_monicDegK (K := K)]
  rw [← hT]
  refine Finset.card_le_card_of_injOn (fun u => u.1 / g.1) ?_ ?_
  · intro u hu
    have hdvd : g.1 ∣ u.1 := (Finset.mem_filter.mp hu).2
    have hmul : g.1 * (u.1 / g.1) = u.1 := EuclideanDomain.mul_div_cancel' g.2.1.ne_zero hdvd
    have hv_ne : u.1 / g.1 ≠ 0 := fun hz => u.2.1.ne_zero (by rw [← hmul, hz, mul_zero])
    have hv_mon : (u.1 / g.1).Monic := by
      unfold Polynomial.Monic
      have hlc := Polynomial.leadingCoeff_mul g.1 (u.1 / g.1)
      rw [hmul, u.2.1.leadingCoeff, g.2.1.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hv_deg : (u.1 / g.1).natDegree = h - d := by
      have hdm := Polynomial.natDegree_mul g.2.1.ne_zero hv_ne
      rw [hmul, g.2.2, u.2.2] at hdm; omega
    exact Finset.mem_image.mpr ⟨⟨u.1 / g.1, hv_mon, hv_deg⟩, Finset.mem_univ _, rfl⟩
  · intro u₁ hu₁ u₂ hu₂ heq
    dsimp only at heq
    apply Subtype.ext
    rw [← EuclideanDomain.mul_div_cancel' g.2.1.ne_zero (Finset.mem_filter.mp hu₁).2,
      ← EuclideanDomain.mul_div_cancel' g.2.1.ne_zero (Finset.mem_filter.mp hu₂).2, heq]

/-- **Polynomial dilation collision bound**: for irreducible monic `P ∈ K[X]` of degree `m`,
`h + α ≤ m`, `β ≤ m`, `h ≤ α`, and `d ≠ 0` in `E = AdjoinRoot P`, the squared multiplicity sum
of `(a, b, u) ↦ ((a + σ² b) u⁻¹, (b + σ d)³ / (d² u))` over `V_A × V_B* × U` satisfies
`M₂ ≤ 3 (h + 1) q^{α + β + h}`. -/
theorem dilation_collision_M2_le {P : K[X]} {m α β h : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = m) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hha : h + α ≤ m) (hβm : β ≤ m) (hhα : h ≤ α)
    (d : AdjoinRoot P) (hd : d ≠ 0) :
    letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
    letI : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
    letI : Fintype (MonicDegK K h) := fintypeMonicDegK K h
    let σ := sigmaRootK P
    let V_Bstar : Finset (Polynomial.degreeLT K β) :=
      Finset.univ.filter (fun b => AdjoinRoot.mk P b.1 + σ * d ≠ 0)
    let dom := (Finset.univ : Finset (Polynomial.degreeLT K α)) ×ˢ
      (V_Bstar ×ˢ (Finset.univ : Finset (MonicDegK K h)))
    let phiMap : Polynomial.degreeLT K α × Polynomial.degreeLT K β × MonicDegK K h →
        AdjoinRoot P × AdjoinRoot P :=
      fun p => ((AdjoinRoot.mk P p.1.1 + σ ^ 2 * AdjoinRoot.mk P p.2.1.1) * (AdjoinRoot.mk P p.2.2.1)⁻¹,
        ((AdjoinRoot.mk P p.2.1.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P p.2.2.1)⁻¹)
    (∑ z : AdjoinRoot P × AdjoinRoot P, (dom.filter (fun p => phiMap p = z)).card ^ 2) ≤
      3 * (h + 1) * qK K ^ (α + β + h) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  let _ : Fintype (MonicDegK K h) := fintypeMonicDegK K h
  dsimp only
  set σ := sigmaRootK P
  set V_Bstar : Finset (Polynomial.degreeLT K β) :=
    Finset.univ.filter (fun b => AdjoinRoot.mk P b.1 + σ * d ≠ 0)
  set dom := (Finset.univ : Finset (Polynomial.degreeLT K α)) ×ˢ
    (V_Bstar ×ˢ (Finset.univ : Finset (MonicDegK K h)))
  let phiMap : Polynomial.degreeLT K α × Polynomial.degreeLT K β × MonicDegK K h →
      AdjoinRoot P × AdjoinRoot P :=
    fun p => ((AdjoinRoot.mk P p.1.1 + σ ^ 2 * AdjoinRoot.mk P p.2.1.1) * (AdjoinRoot.mk P p.2.2.1)⁻¹,
      ((AdjoinRoot.mk P p.2.1.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P p.2.2.1)⁻¹)
  change (∑ z : AdjoinRoot P × AdjoinRoot P, (dom.filter (fun p => phiMap p = z)).card ^ 2) ≤ _
  have hsq_pairs : (∑ z : AdjoinRoot P × AdjoinRoot P, (dom.filter (fun p => phiMap p = z)).card ^ 2) =
      ((dom ×ˢ dom).filter (fun p => phiMap p.1 = phiMap p.2)).card := by
    convert sum_card_filter_sq_eq_card_pairs dom phiMap
  rw [hsq_pairs]
  -- Every `u : MonicDegK K h` has `AdjoinRoot.mk P u.1 ≠ 0` since `h < m` (wait: if `h = m`, impossible since `α = 0` gives `V_A = {0}`, check `h < m` or `h = m ∧ α = 0`).
  -- Actually `h + α ≤ m`: if `α = 0` then `h = 0` (by `hhα`), so `h < m` whenever `m ≥ 1`, and if `m = 0` impossible for irreducible `P`.
  have hm_pos : 1 ≤ m := by
    have hIrr : Irreducible P := Fact.out
    have hne : P.natDegree ≠ 0 := fun h0 => by
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc : P.coeff 0 = 1 := by
        have := hPm.leadingCoeff; rw [Polynomial.leadingCoeff, h0] at this; exact this
      rw [hc, map_one] at hC
      exact hIrr.not_isUnit (hC ▸ isUnit_one)
    omega
  have hh_lt_m : h < m := by omega
  have hmk_u_ne : ∀ u : MonicDegK K h, AdjoinRoot.mk P u.1 ≠ 0 := by
    intro u hz
    have hdvd : P ∣ u.1 := AdjoinRoot.mk_eq_zero.mp hz
    have hle := Polynomial.natDegree_le_of_dvd hdvd u.2.1.ne_zero
    rw [hPd, u.2.2] at hle; omega
  -- Helper: given fixed `(u₁, u₂, b₁, b₂)`, at most `q^{α - h + deg g}` pairs `(a₁, a₂)` satisfy equation (1).
  have hcount_a : ∀ (u₁ u₂ : MonicDegK K h) (g : K[X]) (hgm : g.Monic)
      (hg1 : g ∣ u₁.1) (hg2 : g ∣ u₂.1) (hcop : IsCoprime (u₁.1 / g) (u₂.1 / g))
      (b₁ b₂ : Polynomial.degreeLT K β),
      (Finset.univ.filter (fun pa : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
        (AdjoinRoot.mk P pa.1.1 + σ ^ 2 * AdjoinRoot.mk P b₁.1) * (AdjoinRoot.mk P u₁.1)⁻¹ =
        (AdjoinRoot.mk P pa.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * (AdjoinRoot.mk P u₂.1)⁻¹)).card ≤
      qK K ^ (α - h + g.natDegree) := by
    intro u₁ u₂ g hgm hg1 hg2 hcop b₁ b₂
    set Sa := Finset.univ.filter (fun pa : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
      (AdjoinRoot.mk P pa.1.1 + σ ^ 2 * AdjoinRoot.mk P b₁.1) * (AdjoinRoot.mk P u₁.1)⁻¹ =
      (AdjoinRoot.mk P pa.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * (AdjoinRoot.mk P u₂.1)⁻¹)
    by_cases hne : Sa.Nonempty
    · obtain ⟨pa₀, hpa₀⟩ := hne
      set R₀ : K[X] := u₂.1 * pa₀.1.1 + u₁.1 * pa₀.2.1
      have hsub : Sa ⊆ Finset.univ.filter (fun pa : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
          u₂.1 * pa.1.1 + u₁.1 * pa.2.1 = R₀) := by
        intro pa hpa
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        -- Both `pa` and `pa₀` give the same value of `AdjoinRoot.mk P (u₂ * a₁ + u₁ * a₂)`.
        have hcross : ∀ q : Polynomial.degreeLT K α × Polynomial.degreeLT K α, q ∈ Sa →
            AdjoinRoot.mk P (u₂.1 * q.1.1 + u₁.1 * q.2.1) =
              σ ^ 2 * (AdjoinRoot.mk P u₂.1 * AdjoinRoot.mk P b₁.1 +
                AdjoinRoot.mk P u₁.1 * AdjoinRoot.mk P b₂.1) := by
          intro q hq
          have heq := (Finset.mem_filter.mp hq).2
          have h1 : (AdjoinRoot.mk P q.1.1 + σ ^ 2 * AdjoinRoot.mk P b₁.1) * AdjoinRoot.mk P u₂.1 =
              (AdjoinRoot.mk P q.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * AdjoinRoot.mk P u₁.1 := by
            have := congrArg (· * (AdjoinRoot.mk P u₁.1 * AdjoinRoot.mk P u₂.1)) heq
            rw [mul_assoc, inv_mul_cancel_left₀ (hmk_u_ne u₁),
              show (AdjoinRoot.mk P q.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * (AdjoinRoot.mk P u₂.1)⁻¹ *
                (AdjoinRoot.mk P u₁.1 * AdjoinRoot.mk P u₂.1) =
                (AdjoinRoot.mk P q.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * AdjoinRoot.mk P u₁.1 *
                ((AdjoinRoot.mk P u₂.1)⁻¹ * AdjoinRoot.mk P u₂.1) by ring,
              inv_mul_cancel₀ (hmk_u_ne u₂), mul_one] at this
            exact this
          have h0 : AdjoinRoot.mk P (u₂.1 * q.1.1 + u₁.1 * q.2.1) +
              σ ^ 2 * (AdjoinRoot.mk P u₂.1 * AdjoinRoot.mk P b₁.1 +
                AdjoinRoot.mk P u₁.1 * AdjoinRoot.mk P b₂.1) = 0 := by
            simp only [map_add, map_mul]
            have hadd := add_eq_zero_iff_eq_K.mpr h1
            linear_combination hadd
          exact add_eq_zero_iff_eq_K.mp h0
        have hmk_eq : AdjoinRoot.mk P (u₂.1 * pa.1.1 + u₁.1 * pa.2.1) = AdjoinRoot.mk P R₀ :=
          (hcross pa hpa).trans (hcross pa₀ hpa₀).symm
        have hmem_deg : ∀ q : Polynomial.degreeLT K α × Polynomial.degreeLT K α,
            u₂.1 * q.1.1 + u₁.1 * q.2.1 ∈ Polynomial.degreeLT K m := by
          intro q
          refine Submodule.add_mem _ ?_ ?_
          · by_cases hq1 : q.1.1 = 0
            · rw [hq1, mul_zero]; exact Submodule.zero_mem _
            · refine mem_degreeLTK_of_natDegree_lt ?_
              rw [Polynomial.natDegree_mul u₂.2.1.ne_zero hq1, u₂.2.2]
              have := natDegree_lt_of_mem_degreeLTK q.1.2 hq1; omega
          · by_cases hq2 : q.2.1 = 0
            · rw [hq2, mul_zero]; exact Submodule.zero_mem _
            · refine mem_degreeLTK_of_natDegree_lt ?_
              rw [Polynomial.natDegree_mul u₁.2.1.ne_zero hq2, u₁.2.2]
              have := natDegree_lt_of_mem_degreeLTK q.2.2 hq2; omega
        have hsubeq := mk_injOn_degreeLTK (P := P) (d := m) (le_of_eq hPd.symm)
          ⟨u₂.1 * pa.1.1 + u₁.1 * pa.2.1, hmem_deg pa⟩ ⟨R₀, hmem_deg pa₀⟩ hmk_eq
        exact congrArg Subtype.val hsubeq
      exact (Finset.card_le_card hsub).trans (card_linear_poly_eq_le hhα u₁ u₂ g hgm hg1 hg2 hcop R₀)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _
  -- Helper: given fixed `(u₁, u₂, b₁)`, at most `3` choices of `b₂ ∈ V_Bstar` satisfy equation (2).
  have hcount_b2 : ∀ (u₁ u₂ : MonicDegK K h) (b₁ : Polynomial.degreeLT K β),
      (V_Bstar.filter (fun b₂ =>
        ((AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₁.1)⁻¹ =
        ((AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₂.1)⁻¹)).card ≤ 3 := by
    intro u₁ u₂ b₁
    set lam : AdjoinRoot P :=
      (AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 * (AdjoinRoot.mk P u₁.1)⁻¹ * AdjoinRoot.mk P u₂.1
    refine (Finset.card_le_card_of_injOn (fun b₂ : Polynomial.degreeLT K β => AdjoinRoot.mk P b₂.1 + σ * d)
      (t := Finset.univ.filter (fun y : AdjoinRoot P => y ^ 3 = lam)) ?_ ?_).trans
      (card_cube_eq_le_three lam)
    · intro b₂ hb₂
      have heq := (Finset.mem_filter.mp hb₂).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
      have h1 := congrArg (· * (d ^ 2 * AdjoinRoot.mk P u₂.1)) heq
      have hL : (AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2 * (AdjoinRoot.mk P u₁.1)⁻¹ *
          (d ^ 2 * AdjoinRoot.mk P u₂.1) = lam := by
        dsimp only [lam]; field_simp [hd2, hmk_u_ne u₁]
      have hR : (AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2 * (AdjoinRoot.mk P u₂.1)⁻¹ *
          (d ^ 2 * AdjoinRoot.mk P u₂.1) = (AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 := by
        field_simp [hd2, hmk_u_ne u₂]
      rw [hL, hR] at h1; exact h1.symm
    · intro b₂ _ b₂' _ heq
      exact mk_injOn_degreeLTK (P := P) (d := β) (hβm.trans_eq hPd.symm) b₂ b₂'
        (add_right_cancel heq)
  -- Reindex colliding pairs `((a₁, b₁, u₁), (a₂, b₂, u₂))` by `((u₁, u₂), b₁, b₂, (a₁, a₂))`.
  set Coll := (dom ×ˢ dom).filter (fun q => phiMap q.1 = phiMap q.2)
  have hfiber_u : Coll.card ≤
      ∑ u₁ : MonicDegK K h, ∑ u₂ : MonicDegK K h,
        ∑ b₁ ∈ V_Bstar,
          ∑ b₂ ∈ V_Bstar.filter (fun b₂ =>
            ((AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₁.1)⁻¹ =
            ((AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₂.1)⁻¹),
            (Finset.univ.filter (fun pa : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
              (AdjoinRoot.mk P pa.1.1 + σ ^ 2 * AdjoinRoot.mk P b₁.1) * (AdjoinRoot.mk P u₁.1)⁻¹ =
              (AdjoinRoot.mk P pa.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * (AdjoinRoot.mk P u₂.1)⁻¹)).card := by
    -- Express RHS as the cardinality of an explicit dependent sigma finset and inject `Coll` into it.
    let eq1 (u₁ u₂ : MonicDegK K h) (b₁ b₂ : Polynomial.degreeLT K β)
        (pa : Polynomial.degreeLT K α × Polynomial.degreeLT K α) : Prop :=
      (AdjoinRoot.mk P pa.1.1 + σ ^ 2 * AdjoinRoot.mk P b₁.1) * (AdjoinRoot.mk P u₁.1)⁻¹ =
      (AdjoinRoot.mk P pa.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * (AdjoinRoot.mk P u₂.1)⁻¹
    let eq2 (u₁ u₂ : MonicDegK K h) (b₁ b₂ : Polynomial.degreeLT K β) : Prop :=
      ((AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₁.1)⁻¹ =
      ((AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₂.1)⁻¹
    have hrhs : (∑ u₁ : MonicDegK K h, ∑ u₂ : MonicDegK K h,
          ∑ b₁ ∈ V_Bstar, ∑ b₂ ∈ V_Bstar.filter (eq2 u₁ u₂ b₁),
            (Finset.univ.filter (eq1 u₁ u₂ b₁ b₂)).card) =
        (((Finset.univ : Finset (MonicDegK K h × MonicDegK K h)) ×ˢ
          ((V_Bstar ×ˢ V_Bstar) ×ˢ
            (Finset.univ : Finset (Polynomial.degreeLT K α × Polynomial.degreeLT K α)))).filter
          (fun t => eq2 t.1.1 t.1.2 t.2.1.1 t.2.1.2 ∧
            eq1 t.1.1 t.1.2 t.2.1.1 t.2.1.2 t.2.2)).card := by
      rw [Finset.card_filter, Finset.sum_product, Fintype.sum_prod_type]
      simp_rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun u₁ _ => Finset.sum_congr rfl (fun u₂ _ =>
        Finset.sum_congr rfl (fun b₁ _ => ?_)))
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b₂ _ => ?_)
      by_cases h2 : eq2 u₁ u₂ b₁ b₂
      · rw [ite_eq_left h2, Finset.card_filter]
        refine Finset.sum_congr rfl (fun pa _ => by simp only [h2, true_and]; rfl)
      · rw [ite_eq_right h2]
        symm
        exact Finset.sum_eq_zero (fun pa _ => ite_eq_right (fun hp => h2 hp.1))
    rw [hrhs]
    refine Finset.card_le_card_of_injOn
      (fun q => ((q.1.2.2, q.2.2.2), ((q.1.2.1, q.2.2.1), (q.1.1, q.2.1)))) ?_ ?_
    · intro q hq
      have hdom := (Finset.mem_filter.mp hq).1
      have hphi := (Finset.mem_filter.mp hq).2
      have h1 := (Finset.mem_product.mp hdom).1
      have h2 := (Finset.mem_product.mp hdom).2
      have hb1 := (Finset.mem_product.mp (Finset.mem_product.mp h1).2).1
      have hb2 := (Finset.mem_product.mp (Finset.mem_product.mp h2).2).1
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _,
        Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hb1, hb2⟩, Finset.mem_univ _⟩⟩,
        congrArg Prod.snd hphi, congrArg Prod.fst hphi⟩
    · rintro ⟨⟨a₁, b₁, u₁⟩, ⟨a₂, b₂, u₂⟩⟩ _ ⟨⟨a₁', b₁', u₁'⟩, ⟨a₂', b₂', u₂'⟩⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
  -- Bound each `(u₁, u₂)` fibre via its monic gcd `g`, then group `(u₁, u₂)` by `g.natDegree` and `g`.
  have hper_u : ∀ u₁ u₂ : MonicDegK K h,
      (∑ b₁ ∈ V_Bstar,
        ∑ b₂ ∈ V_Bstar.filter (fun b₂ =>
          ((AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₁.1)⁻¹ =
          ((AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₂.1)⁻¹),
          (Finset.univ.filter (fun pa : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
            (AdjoinRoot.mk P pa.1.1 + σ ^ 2 * AdjoinRoot.mk P b₁.1) * (AdjoinRoot.mk P u₁.1)⁻¹ =
            (AdjoinRoot.mk P pa.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * (AdjoinRoot.mk P u₂.1)⁻¹)).card) ≤
      ∑ dg ∈ Finset.range (h + 1),
        letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
        ∑ g : MonicDegK K dg,
          if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0 := by
    intro u₁ u₂
    obtain ⟨g, hgm, hg1, hg2, hcop⟩ := exists_monic_gcd_coprime (u₂ := u₂.1) u₁.2.1.ne_zero
    have hgd : g.natDegree ≤ h := by
      have := Polynomial.natDegree_le_of_dvd hg1 u₁.2.1.ne_zero; rwa [u₁.2.2] at this
    have hstep1 :
        (∑ b₁ ∈ V_Bstar,
          ∑ b₂ ∈ V_Bstar.filter (fun b₂ =>
            ((AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₁.1)⁻¹ =
            ((AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₂.1)⁻¹),
            (Finset.univ.filter (fun pa : Polynomial.degreeLT K α × Polynomial.degreeLT K α =>
              (AdjoinRoot.mk P pa.1.1 + σ ^ 2 * AdjoinRoot.mk P b₁.1) * (AdjoinRoot.mk P u₁.1)⁻¹ =
              (AdjoinRoot.mk P pa.2.1 + σ ^ 2 * AdjoinRoot.mk P b₂.1) * (AdjoinRoot.mk P u₂.1)⁻¹)).card) ≤
        3 * qK K ^ β * qK K ^ (α - h + g.natDegree) := by
      calc _ ≤ ∑ b₁ ∈ V_Bstar,
              ∑ _b₂ ∈ V_Bstar.filter (fun b₂ =>
                ((AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₁.1)⁻¹ =
                ((AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₂.1)⁻¹),
                qK K ^ (α - h + g.natDegree) :=
            Finset.sum_le_sum (fun b₁ _ => Finset.sum_le_sum (fun b₂ _ =>
              hcount_a u₁ u₂ g hgm hg1 hg2 hcop b₁ b₂))
        _ = ∑ b₁ ∈ V_Bstar,
              (V_Bstar.filter (fun b₂ =>
                ((AdjoinRoot.mk P b₁.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₁.1)⁻¹ =
                ((AdjoinRoot.mk P b₂.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P u₂.1)⁻¹)).card *
                qK K ^ (α - h + g.natDegree) := by simp
        _ ≤ ∑ _b₁ ∈ V_Bstar, (3 * qK K ^ (α - h + g.natDegree)) :=
            Finset.sum_le_sum (fun b₁ _ => Nat.mul_le_mul_right _ (hcount_b2 u₁ u₂ b₁))
        _ = V_Bstar.card * (3 * qK K ^ (α - h + g.natDegree)) := by simp
        _ ≤ qK K ^ β * (3 * qK K ^ (α - h + g.natDegree)) := by
            refine Nat.mul_le_mul_right _ ?_
            calc V_Bstar.card ≤ (Finset.univ : Finset (Polynomial.degreeLT K β)).card :=
                  Finset.card_filter_le _ _
              _ = qK K ^ β := by rw [Finset.card_univ, card_degreeLTK (K := K)]
        _ = 3 * qK K ^ β * qK K ^ (α - h + g.natDegree) := by ring
    refine hstep1.trans ?_
    let _ : Fintype (MonicDegK K g.natDegree) := fintypeMonicDegK K g.natDegree
    have hmem_r : g.natDegree ∈ Finset.range (h + 1) := Finset.mem_range.mpr (by omega)
    have hterm_le : 3 * qK K ^ β * qK K ^ (α - h + g.natDegree) ≤
        ∑ g' : MonicDegK K g.natDegree,
          if g'.1 ∣ u₁.1 ∧ g'.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + g.natDegree) else 0 := by
      have hsingle := Finset.single_le_sum (f := fun g' : MonicDegK K g.natDegree =>
          if g'.1 ∣ u₁.1 ∧ g'.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + g.natDegree) else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨g, hgm, rfl⟩ : MonicDegK K g.natDegree))
      simpa [hg1, hg2] using hsingle
    exact hterm_le.trans (Finset.single_le_sum
      (f := fun dg =>
        letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
        ∑ g' : MonicDegK K dg,
          if g'.1 ∣ u₁.1 ∧ g'.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0)
      (fun _ _ => Nat.zero_le _) hmem_r)
  -- Swap sums over `(u₁, u₂)` inside `(dg, g)` and evaluate!
  calc Coll.card
      ≤ ∑ u₁ : MonicDegK K h, ∑ u₂ : MonicDegK K h,
          ∑ dg ∈ Finset.range (h + 1),
            letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
            ∑ g : MonicDegK K dg,
              if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0 :=
        hfiber_u.trans (Finset.sum_le_sum (fun u₁ _ => Finset.sum_le_sum (fun u₂ _ => hper_u u₁ u₂)))
    _ = ∑ dg ∈ Finset.range (h + 1),
          letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
          ∑ g : MonicDegK K dg,
            (Finset.univ.filter (fun u : MonicDegK K h => g.1 ∣ u.1)).card *
              (Finset.univ.filter (fun u : MonicDegK K h => g.1 ∣ u.1)).card *
              (3 * qK K ^ β * qK K ^ (α - h + dg)) := by
        calc (∑ u₁ : MonicDegK K h, ∑ u₂ : MonicDegK K h,
                ∑ dg ∈ Finset.range (h + 1),
                  letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
                  ∑ g : MonicDegK K dg,
                    if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0)
            = ∑ u₁ : MonicDegK K h, ∑ dg ∈ Finset.range (h + 1),
                letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
                ∑ u₂ : MonicDegK K h, ∑ g : MonicDegK K dg,
                  if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0 :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ dg ∈ Finset.range (h + 1),
                letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
                ∑ u₁ : MonicDegK K h, ∑ u₂ : MonicDegK K h, ∑ g : MonicDegK K dg,
                  if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0 :=
                Finset.sum_comm
          _ = ∑ dg ∈ Finset.range (h + 1),
                letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
                ∑ g : MonicDegK K dg,
                  (Finset.univ.filter (fun u : MonicDegK K h => g.1 ∣ u.1)).card *
                    (Finset.univ.filter (fun u : MonicDegK K h => g.1 ∣ u.1)).card *
                    (3 * qK K ^ β * qK K ^ (α - h + dg)) := by
                refine Finset.sum_congr rfl (fun dg _ => ?_)
                let _ : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
                calc (∑ u₁ : MonicDegK K h, ∑ u₂ : MonicDegK K h, ∑ g : MonicDegK K dg,
                        if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0)
                    = ∑ u₁ : MonicDegK K h, ∑ g : MonicDegK K dg, ∑ u₂ : MonicDegK K h,
                        if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0 :=
                      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
                  _ = ∑ g : MonicDegK K dg, ∑ u₁ : MonicDegK K h, ∑ u₂ : MonicDegK K h,
                        if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0 :=
                      Finset.sum_comm
                  _ = ∑ g : MonicDegK K dg,
                        (Finset.univ.filter (fun u : MonicDegK K h => g.1 ∣ u.1)).card *
                          (Finset.univ.filter (fun u : MonicDegK K h => g.1 ∣ u.1)).card *
                          (3 * qK K ^ β * qK K ^ (α - h + dg)) := by
                      refine Finset.sum_congr rfl (fun g _ => ?_)
                      have hinner : ∀ u₁ : MonicDegK K h,
                          (∑ u₂ : MonicDegK K h,
                            if g.1 ∣ u₁.1 ∧ g.1 ∣ u₂.1 then 3 * qK K ^ β * qK K ^ (α - h + dg) else 0) =
                          if g.1 ∣ u₁.1 then
                            (Finset.univ.filter (fun u₂ : MonicDegK K h => g.1 ∣ u₂.1)).card *
                              (3 * qK K ^ β * qK K ^ (α - h + dg))
                          else 0 := by
                        intro u₁
                        by_cases h1 : g.1 ∣ u₁.1
                        · simp [h1, Finset.sum_ite]
                        · simp [h1]
                      simp_rw [hinner, Finset.sum_ite, Finset.sum_const_zero, add_zero,
                        Finset.sum_const, smul_eq_mul, mul_assoc]
    _ ≤ ∑ dg ∈ Finset.range (h + 1),
          letI : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
          ∑ _g : MonicDegK K dg,
            (qK K ^ (h - dg) * qK K ^ (h - dg) * (3 * qK K ^ β * qK K ^ (α - h + dg))) := by
        refine Finset.sum_le_sum (fun dg hdg => ?_)
        have hdg_le : dg ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdg)
        let _ : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
        refine Finset.sum_le_sum (fun g _ => ?_)
        have hc := card_monicDegK_dvd_le hdg_le g
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hc hc)
    _ = ∑ dg ∈ Finset.range (h + 1), (3 * qK K ^ (α + β + h)) := by
        refine Finset.sum_congr rfl (fun dg hdg => ?_)
        have hdg_le : dg ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hdg)
        let _ : Fintype (MonicDegK K dg) := fintypeMonicDegK K dg
        rw [Finset.sum_const, Finset.card_univ, card_monicDegK (K := K), smul_eq_mul]
        have hexp : dg + (h - dg) + (h - dg) + β + (α - h + dg) = α + β + h := by omega
        calc qK K ^ dg * (qK K ^ (h - dg) * qK K ^ (h - dg) * (3 * qK K ^ β * qK K ^ (α - h + dg)))
            = 3 * (qK K ^ dg * qK K ^ (h - dg) * qK K ^ (h - dg) * qK K ^ β * qK K ^ (α - h + dg)) := by ring
          _ = 3 * qK K ^ (dg + (h - dg) + (h - dg) + β + (α - h + dg)) := by
              simp only [← pow_add]
          _ = 3 * qK K ^ (α + β + h) := by rw [hexp]
    _ = 3 * (h + 1) * qK K ^ (α + β + h) := by
        rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring

end DilationCollision

/-! ## §4. Main Local-Phase Weighted & Row-`L¹` Dilation-Collapse Theorems -/

section LocalPhasePowerSaving

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Local sign `χ_{M, P}(a, b)` at a simple prime factor `P ∥ M` (`0` at pole `a + σ² b = 0`,
else `signZ2 (localPhiSimpleK P M a b)`). -/
noncomputable def chiLocalAtPrimeK (M P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (a b : K[X]) : ℤ :=
  if AdjoinRoot.mk P a + (sigmaRootK P) ^ 2 * AdjoinRoot.mk P b = 0 then 0
  else Char2Chowla.Part1.signZ2 (localPhiSimpleK P M a b)

theorem abs_chiLocalAtPrimeK_le_one (M P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (a b : K[X]) :
    |chiLocalAtPrimeK M P a b| ≤ 1 := by
  unfold chiLocalAtPrimeK; split_ifs
  · simp
  · rw [abs_signZ2_K]

/-- Single-factor local sign `χ_P(a, b)` for `P ∥ P` (`0` at pole `a + σ² b = 0`, else
`signZ2 (localPhiSimpleK P P a b)`). -/
noncomputable def chiLocal1K (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (a b : K[X]) : ℤ :=
  chiLocalAtPrimeK P P a b

theorem abs_chiLocal1K_le_one (P : K[X]) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)] (a b : K[X]) :
    |chiLocal1K P a b| ≤ 1 :=
  abs_chiLocalAtPrimeK_le_one P P a b

/-- **Cofactor-Generalized Local-Phase Dilation-Collapse Theorem (8th-power form, off `b = σ d`)**:
For any monic irreducible `P ∈ K[X]` of degree `mP`, any `M ∈ K[X]` with `P ∥ M` (`P ∣ M` and
`¬ P^2 ∣ M`), any monic cofactor `R ∈ K[X]` of degree `r₀` with `¬ P ∣ R`, any box parameters
`(α, β, h)` with `h + α ≤ mP`, `β ≤ mP`, `h + r₀ ≤ α`, and any `R`-periodic bounded weight
`g : K[X] → K[X] → ℝ` (`|g a b| ≤ 1` and `g (a + R * k) b = g a b`), shifting `a ↦ a + u * R * w`
over `u ∈ MonicDegK K h` and `w ∈ degreeLT K (α - h - r₀)` yields
`|S*|⁸ ≤ 3 (h + 1) · (105 q^{2 mP + 3α + 7β + 3h + 4 r₀} + 7 q^{mP + 7α + 7β - h})`. -/
theorem thm_localPhiSimpleK_cofactor_nondeg_weighted_pow8 {M P R : K[X]} {mP r₀ α β h : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = mP) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hRm : R.Monic) (hRd : R.natDegree = r₀) (hPR : ¬ P ∣ R)
    (hha : h + α ≤ mP) (hβm : β ≤ mP) (hhr : h + r₀ ≤ α)
    (g : K[X] → K[X] → ℝ) (hg_le : ∀ a b, |g a b| ≤ 1)
    (hg_per : ∀ a b k, g (a + R * k) b = g a b) :
    letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
    letI : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
    let V_Bstar : Finset (Polynomial.degreeLT K β) :=
      Finset.univ.filter (fun b => AdjoinRoot.mk P b.1 + sigmaRootK P * dLocalK P M ≠ 0)
    |∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)| ^ 8 ≤
      (3 * (h + 1) : ℝ) *
        (105 * (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) +
          7 * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h)) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  let _ : Fintype (MonicDegK K h) := fintypeMonicDegK K h
  let _ : Fintype (Polynomial.degreeLT K (α - h - r₀)) := fintypeDegreeLTK K (α - h - r₀)
  dsimp only
  set σ := sigmaRootK P
  set d := dLocalK P M
  have hIrr : Irreducible P := Fact.out
  have hd_ne : d ≠ 0 := dLocalK_ne_zero hP1 hP2
  have hhα : h ≤ α := by omega
  have hm_pos : 1 ≤ mP := by
    have hne : P.natDegree ≠ 0 := fun h0 => by
      have hC : P = Polynomial.C (P.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero h0
      have hc : P.coeff 0 = 1 := by
        have := hPm.leadingCoeff; rw [Polynomial.leadingCoeff, h0] at this; exact this
      rw [hc, map_one] at hC
      exact hIrr.not_isUnit (hC ▸ isUnit_one)
    omega
  have hh_lt_m : h < mP := by omega
  have hmk_u_ne : ∀ u : MonicDegK K h, AdjoinRoot.mk P u.1 ≠ 0 := by
    intro u hz
    have hdvd : P ∣ u.1 := AdjoinRoot.mk_eq_zero.mp hz
    have hle := Polynomial.natDegree_le_of_dvd hdvd u.2.1.ne_zero
    rw [hPd, u.2.2] at hle; omega
  have hmk_R_ne : AdjoinRoot.mk P R ≠ 0 := fun hz => hPR (AdjoinRoot.mk_eq_zero.mp hz)
  set V_Bstar : Finset (Polynomial.degreeLT K β) :=
    Finset.univ.filter (fun b => AdjoinRoot.mk P b.1 + σ * d ≠ 0)
  set Sstar : ℝ :=
    ∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)
  -- Step 1: Exact polynomial dilation shift `a ↦ a + u * (R * w)` for `u ∈ M_h`, `w ∈ V_{α - h - r₀}`.
  have huRw_mem : ∀ (u : MonicDegK K h) (w : Polynomial.degreeLT K (α - h - r₀)),
      u.1 * (R * w.1) ∈ Polynomial.degreeLT K α := by
    intro u w
    by_cases hw0 : w.1 = 0
    · rw [hw0, mul_zero, mul_zero]; exact Submodule.zero_mem _
    · refine mem_degreeLTK_of_natDegree_lt ?_
      have hRw0 : R * w.1 ≠ 0 := mul_ne_zero hRm.ne_zero hw0
      rw [Polynomial.natDegree_mul u.2.1.ne_zero hRw0,
        Polynomial.natDegree_mul hRm.ne_zero hw0, u.2.2, hRd]
      have := natDegree_lt_of_mem_degreeLTK w.2 hw0; omega
  have hmk_Rw_inj : Function.Injective
      (fun w : Polynomial.degreeLT K (α - h - r₀) => AdjoinRoot.mk P (R * w.1)) := by
    intro w₁ w₂ heq
    simp only [map_mul] at heq
    have hmk_eq : AdjoinRoot.mk P w₁.1 = AdjoinRoot.mk P w₂.1 := mul_left_cancel₀ hmk_R_ne heq
    exact mk_injOn_degreeLTK (P := P) (d := α - h - r₀) (by omega) w₁ w₂ hmk_eq
  set W_E : Finset (AdjoinRoot P) :=
    (Finset.univ : Finset (Polynomial.degreeLT K (α - h - r₀))).image
      (fun w => AdjoinRoot.mk P (R * w.1))
  have hW_E_card : W_E.card = qK K ^ (α - h - r₀) := by
    rw [Finset.card_image_of_injective _ hmk_Rw_inj, Finset.card_univ, card_degreeLTK (K := K)]
  let T_rec : AdjoinRoot P × AdjoinRoot P → ℤ := fun z =>
    ∑ w ∈ W_E, if z.1 + w = 0 then (0 : ℤ)
      else Char2Chowla.Part1.signZ2 (trEF2 P (z.2 / (z.1 + w)))
  set dom := (Finset.univ : Finset (Polynomial.degreeLT K α)) ×ˢ
    (V_Bstar ×ˢ (Finset.univ : Finset (MonicDegK K h)))
  let phiMap : Polynomial.degreeLT K α × Polynomial.degreeLT K β × MonicDegK K h →
      AdjoinRoot P × AdjoinRoot P :=
    fun p => ((AdjoinRoot.mk P p.1.1 + σ ^ 2 * AdjoinRoot.mk P p.2.1.1) * (AdjoinRoot.mk P p.2.2.1)⁻¹,
      ((AdjoinRoot.mk P p.2.1.1 + σ * d) ^ 3 / d ^ 2) * (AdjoinRoot.mk P p.2.2.1)⁻¹)
  have hshift_id : ∀ (u : MonicDegK K h) (w : Polynomial.degreeLT K (α - h - r₀)),
      Sstar = ∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α,
        g a.1 b.1 * (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) := by
    intro u w
    dsimp only [Sstar]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    let uRw : Polynomial.degreeLT K α := ⟨u.1 * (R * w.1), huRw_mem u w⟩
    have hbij := (Equiv.sum_comp (Equiv.addRight uRw)
      (fun a : Polynomial.degreeLT K α =>
        g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ))).symm
    refine hbij.trans (Finset.sum_congr rfl (fun a _ => ?_))
    have hper : g (a.1 + u.1 * (R * w.1)) b.1 = g a.1 b.1 := by
      rw [show a.1 + u.1 * (R * w.1) = a.1 + R * (u.1 * w.1) by ring]
      exact hg_per a.1 b.1 (u.1 * w.1)
    exact congrArg (· * (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ)) hper
  have havg_eq : (qK K : ℝ) ^ (α - r₀) * Sstar =
      ∑ p ∈ dom, g p.1.1 p.2.1.1 * (T_rec (phiMap p) : ℝ) := by
    have hqα : (qK K : ℝ) ^ (α - r₀) = (qK K : ℝ) ^ h * (qK K : ℝ) ^ (α - h - r₀) := by
      rw [← pow_add, show h + (α - h - r₀) = α - r₀ by omega]
    have h1 : (qK K : ℝ) ^ (α - r₀) * Sstar =
        ∑ u : MonicDegK K h, ∑ w : Polynomial.degreeLT K (α - h - r₀),
          ∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α,
            g a.1 b.1 * (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) := by
      simp_rw [← hshift_id, Finset.sum_const, Finset.card_univ, card_degreeLTK (K := K),
        card_monicDegK (K := K), nsmul_eq_mul, Nat.cast_pow, hqα, mul_assoc]
    rw [h1]
    have h2 : (∑ u : MonicDegK K h, ∑ w : Polynomial.degreeLT K (α - h - r₀),
          ∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α,
            g a.1 b.1 * (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ)) =
        ∑ a : Polynomial.degreeLT K α, ∑ b ∈ V_Bstar, ∑ u : MonicDegK K h,
          g a.1 b.1 * ∑ w : Polynomial.degreeLT K (α - h - r₀),
            (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) := by
      calc (∑ u : MonicDegK K h, ∑ w : Polynomial.degreeLT K (α - h - r₀),
              ∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α,
                g a.1 b.1 * (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ))
          = ∑ u : MonicDegK K h, ∑ b ∈ V_Bstar, ∑ w : Polynomial.degreeLT K (α - h - r₀),
              ∑ a : Polynomial.degreeLT K α,
                g a.1 b.1 * (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ u : MonicDegK K h, ∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α,
              ∑ w : Polynomial.degreeLT K (α - h - r₀),
                g a.1 b.1 * (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
        _ = ∑ u : MonicDegK K h, ∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α,
              g a.1 b.1 * ∑ w : Polynomial.degreeLT K (α - h - r₀),
                (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ =>
              Finset.sum_congr rfl (fun _ _ => (Finset.mul_sum _ _ _).symm)))
        _ = ∑ u : MonicDegK K h, ∑ a : Polynomial.degreeLT K α, ∑ b ∈ V_Bstar,
              g a.1 b.1 * ∑ w : Polynomial.degreeLT K (α - h - r₀),
                (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ a : Polynomial.degreeLT K α, ∑ u : MonicDegK K h, ∑ b ∈ V_Bstar,
              g a.1 b.1 * ∑ w : Polynomial.degreeLT K (α - h - r₀),
                (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) :=
            Finset.sum_comm
        _ = ∑ a : Polynomial.degreeLT K α, ∑ b ∈ V_Bstar, ∑ u : MonicDegK K h,
              g a.1 b.1 * ∑ w : Polynomial.degreeLT K (α - h - r₀),
                (chiLocalAtPrimeK M P (a.1 + u.1 * (R * w.1)) b.1 : ℝ) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [h2]
    have hdom_sum : (∑ p ∈ dom, g p.1.1 p.2.1.1 * (T_rec (phiMap p) : ℝ)) =
        ∑ a : Polynomial.degreeLT K α, ∑ b ∈ V_Bstar, ∑ u : MonicDegK K h,
          g a.1 b.1 * (T_rec (phiMap (a, b, u)) : ℝ) := by
      dsimp only [dom]; rw [Finset.sum_product]
      refine Finset.sum_congr rfl (fun a _ => ?_); rw [Finset.sum_product]
    rw [hdom_sum]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ =>
      Finset.sum_congr rfl (fun u _ => congrArg (g a.1 b.1 * ·) ?_)))
    have hW_sum : (T_rec (phiMap (a, b, u)) : ℝ) =
        ∑ w : Polynomial.degreeLT K (α - h - r₀),
          ((if (phiMap (a, b, u)).1 + AdjoinRoot.mk P (R * w.1) = 0 then (0 : ℤ)
            else Char2Chowla.Part1.signZ2 (trEF2 P ((phiMap (a, b, u)).2 /
              ((phiMap (a, b, u)).1 + AdjoinRoot.mk P (R * w.1)))) : ℤ) : ℝ) := by
      dsimp only [T_rec, W_E]
      rw [Finset.sum_image (fun w₁ _ w₂ _ heq => hmk_Rw_inj heq)]
      push_cast; rfl
    rw [hW_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    congr 1
    have hu_ne := hmk_u_ne u
    have hden_eq : AdjoinRoot.mk P (a.1 + u.1 * (R * w.1)) + σ ^ 2 * AdjoinRoot.mk P b.1 =
        AdjoinRoot.mk P u.1 * ((phiMap (a, b, u)).1 + AdjoinRoot.mk P (R * w.1)) := by
      dsimp only [phiMap]; simp only [map_add, map_mul]
      field_simp [hu_ne]; ring
    unfold chiLocalAtPrimeK
    by_cases h0 : (phiMap (a, b, u)).1 + AdjoinRoot.mk P (R * w.1) = 0
    · have h0' : AdjoinRoot.mk P (a.1 + u.1 * (R * w.1)) + σ ^ 2 * AdjoinRoot.mk P b.1 = 0 := by
        rw [hden_eq, h0, mul_zero]
      rw [ite_eq_left h0', ite_eq_left h0]
    · have h0' : AdjoinRoot.mk P (a.1 + u.1 * (R * w.1)) + σ ^ 2 * AdjoinRoot.mk P b.1 ≠ 0 := by
        rw [hden_eq]; exact mul_ne_zero hu_ne h0
      rw [ite_eq_right h0', ite_eq_right h0]
      congr 1; unfold localPhiSimpleK; congr 1
      rw [hden_eq]
      dsimp only [phiMap, σ, d]
      field_simp [hu_ne, h0, hd_ne]
  -- Step 2: Group by `z = phiMap p ∈ E × E`, take absolute values, and apply 8th-moment CS!
  set ν : AdjoinRoot P × AdjoinRoot P → ℝ :=
    fun z => ((dom.filter (fun p => phiMap p = z)).card : ℝ)
  have habs_le : (qK K : ℝ) ^ (α - r₀) * |Sstar| ≤
      ∑ z : AdjoinRoot P × AdjoinRoot P, ν z * |(T_rec z : ℝ)| := by
    have hq_nn : (0 : ℝ) ≤ (qK K : ℝ) ^ (α - r₀) := by positivity
    rw [← abs_of_nonneg hq_nn, ← abs_mul, havg_eq]
    have hmaps : ∀ p ∈ dom, phiMap p ∈ (Finset.univ : Finset (AdjoinRoot P × AdjoinRoot P)) :=
      fun _ _ => Finset.mem_univ _
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun z _ => ?_))
    have hfib : (∑ p ∈ dom.filter (fun p => phiMap p = z),
          g p.1.1 p.2.1.1 * (T_rec (phiMap p) : ℝ)) =
        (∑ p ∈ dom.filter (fun p => phiMap p = z), g p.1.1 p.2.1.1) * (T_rec z : ℝ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
    rw [hfib, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc |∑ p ∈ dom.filter (fun p => phiMap p = z), g p.1.1 p.2.1.1|
        ≤ ∑ p ∈ dom.filter (fun p => phiMap p = z), |g p.1.1 p.2.1.1| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _p ∈ dom.filter (fun p => phiMap p = z), (1 : ℝ) :=
          Finset.sum_le_sum (fun p _ => hg_le p.1.1 p.2.1.1)
      _ = ν z := by simp [ν]
  have hM1 : (∑ z : AdjoinRoot P × AdjoinRoot P, ν z) ≤ (qK K : ℝ) ^ (α + β + h) := by
    have hcard_eq : (∑ z : AdjoinRoot P × AdjoinRoot P,
          (dom.filter (fun p => phiMap p = z)).card) = dom.card := by
      have hmaps : ∀ p ∈ dom, phiMap p ∈ (Finset.univ : Finset (AdjoinRoot P × AdjoinRoot P)) :=
        fun _ _ => Finset.mem_univ _
      simpa using (Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℕ)))
    have hdom_le : dom.card ≤ qK K ^ (α + β + h) := by
      dsimp only [dom]
      rw [Finset.card_product, Finset.card_product, Finset.card_univ, Finset.card_univ,
        card_degreeLTK (K := K), card_monicDegK (K := K)]
      have hvb : V_Bstar.card ≤ qK K ^ β :=
        (Finset.card_filter_le _ _).trans_eq (by rw [Finset.card_univ, card_degreeLTK (K := K)])
      calc qK K ^ α * (V_Bstar.card * qK K ^ h)
          ≤ qK K ^ α * (qK K ^ β * qK K ^ h) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hvb)
        _ = qK K ^ (α + β + h) := by simp only [pow_add]; ring
    have hcast : (∑ z : AdjoinRoot P × AdjoinRoot P, ν z) = (dom.card : ℝ) := by
      dsimp only [ν]; rw [← Nat.cast_sum, hcard_eq]
    rw [hcast]; exact_mod_cast hdom_le
  have hM2 : (∑ z : AdjoinRoot P × AdjoinRoot P, ν z ^ 2) ≤
      (3 * (h + 1) : ℝ) * (qK K : ℝ) ^ (α + β + h) := by
    have hnat := dilation_collision_M2_le hPm hPd hha hβm hhα d hd_ne
    have hcast : (∑ z : AdjoinRoot P × AdjoinRoot P, ν z ^ 2) =
        ((∑ z : AdjoinRoot P × AdjoinRoot P,
          (dom.filter (fun p => phiMap p = z)).card ^ 2 : ℕ) : ℝ) := by
      dsimp only [ν]; push_cast; rfl
    rw [hcast]
    exact_mod_cast hnat
  have hMT : (∑ z : AdjoinRoot P × AdjoinRoot P, |(T_rec z : ℝ)| ^ 8) ≤
      (qK K : ℝ) ^ mP *
        (105 * (qK K : ℝ) ^ mP * (qK K : ℝ) ^ (4 * (α - h - r₀)) +
          7 * (qK K : ℝ) ^ (8 * (α - h - r₀))) := by
    have hpow_abs : ∀ z : AdjoinRoot P × AdjoinRoot P, |(T_rec z : ℝ)| ^ 8 = (T_rec z : ℝ) ^ 8 := by
      intro z
      rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, pow_mul, sq_abs]
    simp_rw [hpow_abs]
    have hprod_sum : (∑ z : AdjoinRoot P × AdjoinRoot P, (T_rec z : ℝ) ^ 8) =
        ∑ ξ : AdjoinRoot P, ∑ ζ : AdjoinRoot P, (T_rec (ξ, ζ) : ℝ) ^ 8 := by
      exact Fintype.sum_prod_type _
    rw [hprod_sum]
    have hbound := sum_reciprocal_char_pow_eight_le (trEF2 P) (trEF2_ne_zero P hPm) W_E
    have hcardE : (Fintype.card (AdjoinRoot P) : ℝ) = (qK K : ℝ) ^ mP := by
      rw [card_adjoinRootK P, hPd]; push_cast; rfl
    have hcardW : (W_E.card : ℝ) = (qK K : ℝ) ^ (α - h - r₀) := by
      rw [hW_E_card]; push_cast; rfl
    refine hbound.trans_eq ?_
    rw [hcardE, hcardW, ← pow_mul, ← pow_mul, mul_comm (α - h - r₀) 4, mul_comm (α - h - r₀) 8]
  -- Step 3: Combine via `sum_mul_pow_eight_le` and cancel `q^{8 (α - r₀)}`!
  have h8 := sum_mul_pow_eight_le (Finset.univ : Finset (AdjoinRoot P × AdjoinRoot P))
    ν (fun z => |(T_rec z : ℝ)|) (fun z _ => by dsimp only [ν]; positivity)
  have hpow8 : ((qK K : ℝ) ^ (α - r₀) * |Sstar|) ^ 8 ≤
      (qK K : ℝ) ^ (8 * (α - r₀)) *
        ((3 * (h + 1) : ℝ) *
          (105 * (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) +
            7 * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h))) := by
    calc ((qK K : ℝ) ^ (α - r₀) * |Sstar|) ^ 8
        ≤ (∑ z : AdjoinRoot P × AdjoinRoot P, ν z * |(T_rec z : ℝ)|) ^ 8 :=
          pow_le_pow_left₀ (by positivity) habs_le 8
      _ ≤ (∑ z, ν z) ^ 6 * (∑ z, ν z ^ 2) * (∑ z, |(T_rec z : ℝ)| ^ 8) := h8
      _ ≤ ((qK K : ℝ) ^ (α + β + h)) ^ 6 *
            ((3 * (h + 1) : ℝ) * (qK K : ℝ) ^ (α + β + h)) *
            ((qK K : ℝ) ^ mP *
              (105 * (qK K : ℝ) ^ mP * (qK K : ℝ) ^ (4 * (α - h - r₀)) +
                7 * (qK K : ℝ) ^ (8 * (α - h - r₀)))) := by
          have h1 := pow_le_pow_left₀
            (Finset.sum_nonneg (fun z _ => by dsimp only [ν]; positivity)) hM1 6
          have h12 := mul_le_mul h1 hM2 (Finset.sum_nonneg (fun z _ => sq_nonneg _)) (by positivity)
          exact mul_le_mul h12 hMT (Finset.sum_nonneg (fun z _ => by positivity)) (by positivity)
      _ = (qK K : ℝ) ^ (8 * (α - r₀)) *
            ((3 * (h + 1) : ℝ) *
              (105 * (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) +
                7 * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h))) := by
          have he1 : 6 * (α + β + h) + (α + β + h) + mP + mP + 4 * (α - h - r₀) =
              8 * (α - r₀) + (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) := by omega
          have he2 : 6 * (α + β + h) + (α + β + h) + mP + 8 * (α - h - r₀) =
              8 * (α - r₀) + (mP + 7 * α + 7 * β - h) := by omega
          have hq6 : ((qK K : ℝ) ^ (α + β + h)) ^ 6 = (qK K : ℝ) ^ (6 * (α + β + h)) := by
            rw [← pow_mul, mul_comm]
          rw [hq6]
          have ht1 : (qK K : ℝ) ^ (6 * (α + β + h)) * (qK K : ℝ) ^ (α + β + h) *
              (qK K : ℝ) ^ mP * (qK K : ℝ) ^ mP * (qK K : ℝ) ^ (4 * (α - h - r₀)) =
              (qK K : ℝ) ^ (8 * (α - r₀)) *
                (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) := by
            simp only [← pow_add, he1]
          have ht2 : (qK K : ℝ) ^ (6 * (α + β + h)) * (qK K : ℝ) ^ (α + β + h) *
              (qK K : ℝ) ^ mP * (qK K : ℝ) ^ (8 * (α - h - r₀)) =
              (qK K : ℝ) ^ (8 * (α - r₀)) * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h) := by
            simp only [← pow_add, he2]
          linear_combination 105 * (3 * ((h : ℝ) + 1)) * ht1 + 7 * (3 * ((h : ℝ) + 1)) * ht2
  have hlhs : ((qK K : ℝ) ^ (α - r₀) * |Sstar|) ^ 8 = (qK K : ℝ) ^ (8 * (α - r₀)) * |Sstar| ^ 8 := by
    rw [mul_pow, ← pow_mul, mul_comm (α - r₀) 8]
  rw [hlhs] at hpow8
  have hq8_pos : (0 : ℝ) < (qK K : ℝ) ^ (8 * (α - r₀)) := pow_pos qK_cast_pos _
  exact le_of_mul_le_mul_left hpow8 hq8_pos

/-- **Full-box cofactor-generalized weighted bound on `V_A × V_B`** (including the at-most-one
degenerate row `b = σ d`): for any `R`-periodic bounded weight `g(a, b)`. -/
theorem thm_localPhiSimpleK_cofactor_weighted_bound {M P R : K[X]} {mP r₀ α β h : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = mP) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hP1 : P ∣ M) (hP2 : ¬ P ^ 2 ∣ M)
    (hRm : R.Monic) (hRd : R.natDegree = r₀) (hPR : ¬ P ∣ R)
    (hha : h + α ≤ mP) (hβm : β ≤ mP) (hhr : h + r₀ ≤ α)
    (g : K[X] → K[X] → ℝ) (hg_le : ∀ a b, |g a b| ≤ 1)
    (hg_per : ∀ a b k, g (a + R * k) b = g a b) :
    letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
    letI : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
    |∑ b : Polynomial.degreeLT K β, ∑ a : Polynomial.degreeLT K α,
        g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)| ≤
      (qK K : ℝ) ^ α +
        ((3 * (h + 1) : ℝ) *
          (105 * (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) +
            7 * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h))) ^ ((1 : ℝ) / 8) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  set σ := sigmaRootK P
  set d := dLocalK P M
  set V_Bstar : Finset (Polynomial.degreeLT K β) :=
    Finset.univ.filter (fun b => AdjoinRoot.mk P b.1 + σ * d ≠ 0)
  set V_Bbad : Finset (Polynomial.degreeLT K β) :=
    Finset.univ.filter (fun b => ¬ (AdjoinRoot.mk P b.1 + σ * d ≠ 0))
  have hsplit : (∑ b : Polynomial.degreeLT K β, ∑ a : Polynomial.degreeLT K α,
        g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)) =
      (∑ b ∈ V_Bbad, ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)) +
      (∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)) := by
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun b : Polynomial.degreeLT K β => AdjoinRoot.mk P b.1 + σ * d ≠ 0) _).symm
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · have hbad_card : V_Bbad.card ≤ 1 := by
      refine Finset.card_le_one.mpr (fun b₁ hb₁ b₂ hb₂ => ?_)
      have h1 : AdjoinRoot.mk P b₁.1 + σ * d = 0 := not_not.mp (Finset.mem_filter.mp hb₁).2
      have h2 : AdjoinRoot.mk P b₂.1 + σ * d = 0 := not_not.mp (Finset.mem_filter.mp hb₂).2
      exact mk_injOn_degreeLTK (P := P) (d := β) (hβm.trans_eq hPd.symm) b₁ b₂
        (add_right_cancel (h1.trans h2.symm))
    calc |∑ b ∈ V_Bbad, ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)|
        ≤ ∑ b ∈ V_Bbad, |∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _b ∈ V_Bbad, (qK K : ℝ) ^ α := by
          refine Finset.sum_le_sum (fun b _ => ?_)
          calc |∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)|
              ≤ ∑ a : Polynomial.degreeLT K α, |g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _a : Polynomial.degreeLT K α, (1 : ℝ) := by
                refine Finset.sum_le_sum (fun a _ => ?_)
                rw [abs_mul]
                have hc : |(chiLocalAtPrimeK M P a.1 b.1 : ℝ)| ≤ 1 := by
                  exact_mod_cast abs_chiLocalAtPrimeK_le_one M P a.1 b.1
                calc |g a.1 b.1| * |(chiLocalAtPrimeK M P a.1 b.1 : ℝ)|
                    ≤ 1 * 1 := mul_le_mul (hg_le a.1 b.1) hc (abs_nonneg _) zero_le_one
                  _ = 1 := one_mul 1
            _ = (qK K : ℝ) ^ α := by
                rw [Finset.sum_const, Finset.card_univ, card_degreeLTK (K := K)]; simp
      _ = (V_Bbad.card : ℝ) * (qK K : ℝ) ^ α := by simp
      _ ≤ 1 * (qK K : ℝ) ^ α :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hbad_card) (by positivity)
      _ = (qK K : ℝ) ^ α := one_mul _
  · have h8 := thm_localPhiSimpleK_cofactor_nondeg_weighted_pow8
      hPm hPd hP1 hP2 hRm hRd hPR hha hβm hhr g hg_le hg_per
    set X := |∑ b ∈ V_Bstar, ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK M P a.1 b.1 : ℝ)|
    have hX_nn : 0 ≤ X := abs_nonneg _
    have hr := Real.rpow_le_rpow (pow_nonneg hX_nn 8) h8 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
    have hl : (X ^ 8) ^ ((1 : ℝ) / 8) = X := by
      rw [← Real.rpow_natCast X 8, ← Real.rpow_mul hX_nn]
      norm_num
    rwa [hl] at hr

/-- **Core Local-Phase Dilation-Collapse Theorem (8th-power form, off the single row `b = σ d`)**:
For any monic irreducible `P ∈ K[X]` of degree `m`, any box dimensions `(α, β, h)` with
`h + α ≤ m`, `β ≤ m`, `h ≤ α`, and any bounded weight `βw : degreeLT K β → ℝ` (`|βw b| ≤ 1`),
the weighted sum off the at-most-one degenerate row `mk P b + σ d = 0` satisfies
`|S*|⁸ ≤ 3 (h + 1) · (105 q^{2m + 3α + 7β + 3h} + 7 q^{m + 7α + 7β - h})`. -/
theorem thm_localPhiSimpleK_nondeg_weighted_pow8 {P : K[X]} {m α β h : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = m) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hha : h + α ≤ m) (hβm : β ≤ m) (hhα : h ≤ α)
    (βw : Polynomial.degreeLT K β → ℝ) (hβw : ∀ b, |βw b| ≤ 1) :
    letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
    letI : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
    let V_Bstar : Finset (Polynomial.degreeLT K β) :=
      Finset.univ.filter (fun b => AdjoinRoot.mk P b.1 + sigmaRootK P * dLocalK P P ≠ 0)
    |∑ b ∈ V_Bstar, βw b * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)| ^ 8 ≤
      (3 * (h + 1) : ℝ) *
        (105 * (qK K : ℝ) ^ (2 * m + 3 * α + 7 * β + 3 * h) +
          7 * (qK K : ℝ) ^ (m + 7 * α + 7 * β - h)) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  have hIrr : Irreducible P := Fact.out
  have hP2 : ¬ P ^ 2 ∣ P := fun ⟨q, hq⟩ => by
    have h1 : P * 1 = P * (P * q) := by rw [mul_one, ← mul_assoc, ← sq]; exact hq
    exact hIrr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q, (mul_left_cancel₀ hIrr.ne_zero h1).symm⟩)
  have hP1nd : ¬ P ∣ (1 : K[X]) := fun hd => hIrr.not_isUnit (isUnit_of_dvd_one hd)
  let g : K[X] → K[X] → ℝ := fun _ b => if hb : b ∈ Polynomial.degreeLT K β then βw ⟨b, hb⟩ else 0
  have hg_le : ∀ a b, |g a b| ≤ 1 := fun _ b => by
    dsimp only [g]; split_ifs with hb
    · exact hβw ⟨b, hb⟩
    · simp
  have hg_per : ∀ a b k, g (a + 1 * k) b = g a b := fun _ _ _ => rfl
  have hres := thm_localPhiSimpleK_cofactor_nondeg_weighted_pow8
    (M := P) (P := P) (R := 1) (mP := m) (r₀ := 0) (α := α) (β := β) (h := h)
    hPm hPd (dvd_refl P) hP2 Polynomial.monic_one Polynomial.natDegree_one hP1nd
    hha hβm (by omega) g hg_le hg_per
  dsimp only at hres ⊢
  have hsum_eq : (∑ b ∈ Finset.univ.filter (fun b : Polynomial.degreeLT K β =>
        AdjoinRoot.mk P b.1 + sigmaRootK P * dLocalK P P ≠ 0),
        βw b * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)) =
      ∑ b ∈ Finset.univ.filter (fun b : Polynomial.degreeLT K β =>
        AdjoinRoot.mk P b.1 + sigmaRootK P * dLocalK P P ≠ 0),
        ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK P P a.1 b.1 : ℝ) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [g, dite_eq_left b.2, Subtype.coe_eta, chiLocal1K]
  rw [hsum_eq]
  simpa using hres

/-- **Full-box arbitrary `β`-weighted bound on `V_A × V_B`** (including the at-most-one degenerate row):
splits the sum into `|V_A|` (from `b = σ d`) plus the 8th-moment power-saving term. -/
theorem thm_localPhiSimpleK_weighted_bound {P : K[X]} {m α β h : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = m) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hha : h + α ≤ m) (hβm : β ≤ m) (hhα : h ≤ α)
    (βw : Polynomial.degreeLT K β → ℝ) (hβw : ∀ b, |βw b| ≤ 1) :
    letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
    letI : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
    |∑ b : Polynomial.degreeLT K β, βw b * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)| ≤
      (qK K : ℝ) ^ α +
        ((3 * (h + 1) : ℝ) *
          (105 * (qK K : ℝ) ^ (2 * m + 3 * α + 7 * β + 3 * h) +
            7 * (qK K : ℝ) ^ (m + 7 * α + 7 * β - h))) ^ ((1 : ℝ) / 8) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  have hIrr : Irreducible P := Fact.out
  have hP2 : ¬ P ^ 2 ∣ P := fun ⟨q, hq⟩ => by
    have h1 : P * 1 = P * (P * q) := by rw [mul_one, ← mul_assoc, ← sq]; exact hq
    exact hIrr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨q, (mul_left_cancel₀ hIrr.ne_zero h1).symm⟩)
  have hP1nd : ¬ P ∣ (1 : K[X]) := fun hd => hIrr.not_isUnit (isUnit_of_dvd_one hd)
  let g : K[X] → K[X] → ℝ := fun _ b => if hb : b ∈ Polynomial.degreeLT K β then βw ⟨b, hb⟩ else 0
  have hg_le : ∀ a b, |g a b| ≤ 1 := fun _ b => by
    dsimp only [g]; split_ifs with hb
    · exact hβw ⟨b, hb⟩
    · simp
  have hg_per : ∀ a b k, g (a + 1 * k) b = g a b := fun _ _ _ => rfl
  have hres := thm_localPhiSimpleK_cofactor_weighted_bound
    (M := P) (P := P) (R := 1) (mP := m) (r₀ := 0) (α := α) (β := β) (h := h)
    hPm hPd (dvd_refl P) hP2 Polynomial.monic_one Polynomial.natDegree_one hP1nd
    hha hβm (by omega) g hg_le hg_per
  have hsum_eq : (∑ b : Polynomial.degreeLT K β,
        βw b * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)) =
      ∑ b : Polynomial.degreeLT K β,
        ∑ a : Polynomial.degreeLT K α, g a.1 b.1 * (chiLocalAtPrimeK P P a.1 b.1 : ℝ) := by
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [g, dite_eq_left b.2, Subtype.coe_eta, chiLocal1K]
  rw [hsum_eq]
  simpa using hres

/-- **Row-`L¹` power-saving corollary**: breaks the `q^{1/2}` Pólya–Vinogradov threshold on average
over `b ∈ V_B` for the shifted inverse sum `∑_{a ∈ V_A} ψ((b+σd)³ / (d²(a+σ²b)))`. -/
theorem cor_localPhiSimpleK_row_L1_bound {P : K[X]} {m α β h : ℕ}
    (hPm : P.Monic) (hPd : P.natDegree = m) [Fact (Irreducible P)]
    [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (hha : h + α ≤ m) (hβm : β ≤ m) (hhα : h ≤ α) :
    letI : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
    letI : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
    (∑ b : Polynomial.degreeLT K β, |∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)|) ≤
      (qK K : ℝ) ^ α +
        ((3 * (h + 1) : ℝ) *
          (105 * (qK K : ℝ) ^ (2 * m + 3 * α + 7 * β + 3 * h) +
            7 * (qK K : ℝ) ^ (m + 7 * α + 7 * β - h))) ^ ((1 : ℝ) / 8) := by
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  let βw : Polynomial.degreeLT K β → ℝ := fun b =>
    if 0 ≤ ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ) then 1 else -1
  have hβw : ∀ b, |βw b| ≤ 1 := fun b => by dsimp only [βw]; split_ifs <;> norm_num
  have hsum_eq : (∑ b : Polynomial.degreeLT K β,
        |∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)|) =
      |∑ b : Polynomial.degreeLT K β,
        βw b * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)| := by
    have hpt : ∀ b : Polynomial.degreeLT K β,
        βw b * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ) =
        |∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)| := by
      intro b; dsimp only [βw]
      split_ifs with hnn
      · rw [one_mul, abs_of_nonneg hnn]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hnn)]
    simp_rw [hpt]
    rw [abs_of_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _))]
  rw [hsum_eq]
  exact thm_localPhiSimpleK_weighted_bound hPm hPd hha hβm hhα βw hβw

end LocalPhasePowerSaving

/-! ## §5. Pointwise Power Saving on Single Irreducible Fibres (`oddFibreSumK`) -/

section SingleIrredFibre

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

omit [Fintype K] [CharP K 2] in
/-- For a monic irreducible `P ∈ K[X]`, `irredSuppK P = {P}` and `multK P P = 1`. -/
theorem irredSuppK_of_monic_irreducible {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P) :
    irredSuppK P = {P} ∧ multK P P = 1 := by
  have hnf : UniqueFactorizationMonoid.normalizedFactors P = {P} := by
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hIrr, hPm.normalize_eq_self]
  constructor
  · unfold irredSuppK; rw [hnf]; simp
  · unfold multK; rw [hnf]; simp

omit [Fintype K] [CharP K 2] in
/-- For a monic irreducible `P ∈ K[X]`, `sqfullPartK P = 1` and `sqfreePartK P = P`. -/
theorem sqfull_sqfree_of_monic_irreducible {P : K[X]} (hPm : P.Monic) (hIrr : Irreducible P) :
    sqfullPartK P = 1 ∧ sqfreePartK P = P := by
  obtain ⟨hsupp, hmult⟩ := irredSuppK_of_monic_irreducible hPm hIrr
  constructor
  · unfold sqfullPartK; rw [hsupp]
    have hempty : ({P} : Finset K[X]).filter (fun Q => 2 ≤ multK P Q) = ∅ := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl; omega
    rw [hempty, Finset.prod_empty]
  · unfold sqfreePartK; rw [hsupp]
    have hall : ({P} : Finset K[X]).filter (fun Q => multK P Q = 1) = {P} := by
      ext Q; simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
      rintro rfl; exact hmult
    rw [hall, Finset.prod_singleton]

/-- On a single monic irreducible fibre `F₁ = P` of degree `m ≥ 1`, `muK (F₀² + X P²)` equals
`oddInfSignK K m * chiLocal1K P (split0K F₀) (split1K F₀)` for every `F₀` of degree `≤ m`. -/
theorem muK_single_irred_eq_oddInfSign_mul_chiLocal1K {m : ℕ} (hm : 1 ≤ m)
    {P : K[X]} (hPm : P.Monic) (hPd : P.natDegree = m) (hIrr : Irreducible P)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (a b : K[X]) (hdeg : (a ^ 2 + Polynomial.X * b ^ 2).natDegree ≤ m) :
    muK ((a ^ 2 + Polynomial.X * b ^ 2) ^ 2 + Polynomial.X * P ^ 2) =
      oddInfSignK K m * chiLocal1K P a b := by
  have hcrt := single_crt_split_of_sign_K (M := P) (u := 0) hPm (a, b) (oddInfSignK K m)
    (fun W hcop hW => by
      simp only [frobNormMapK, add_zero] at hcop hW ⊢
      exact muK_frob_single_odd hm hdeg hPm hPd hcop hW)
  simp only [frobNormMapK, add_zero] at hcrt
  rw [hcrt]
  obtain ⟨hsqfull, hsqfree⟩ := sqfull_sqfree_of_monic_irreducible hPm hIrr
  obtain ⟨hsupp, _⟩ := irredSuppK_of_monic_irreducible hPm hIrr
  -- Show `chiSingleHcanK P 0 (a, b) = 1`.
  have hH1 : chiSingleHcanK P 0 (a, b) = 1 := by
    unfold chiSingleHcanK; dsimp only
    rw [hsqfull, ite_eq_left (isCoprime_one_right)]
    have hphiH0 : phiHK P (frobNormMapK (a, b) + 0)
        (invHsqK 1 (frobNormMapK (a, b) + 0)) = 0 := by
      unfold phiHK; rw [hsupp]
      have hempty : ({P} : Finset K[X]).filter (fun Q => 2 ≤ multK P Q) = ∅ := by
        ext Q; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl
        have := (irredSuppK_of_monic_irreducible hPm hIrr).2; omega
      rw [hempty, Finset.sum_empty]
    rw [hphiH0, map_zero, Char2Chowla.Part1.signZ2_zero]
  rw [hH1, mul_one, hsqfree, hsupp, Finset.prod_singleton]
  congr 1
  unfold chiMultiPK
  rw [dite_eq_left hIrr]
  -- Unify the `Fact` / `CharP` / `Fintype` instances (both are subsingletons!).
  have haux :
      @chiMultiPKaux K _ _ _ P P {0} ⟨hIrr⟩ (charPAdjoinRootK P) (fintypeAdjoinRootK P) (a, b) =
        chiLocal1K P a b := by
    have h1 : (⟨hIrr⟩ : Fact (Irreducible P)) = ‹Fact (Irreducible P)› := Subsingleton.elim _ _
    have h2 : charPAdjoinRootK P = ‹CharP (AdjoinRoot P) 2› := Subsingleton.elim _ _
    have h3 : fintypeAdjoinRootK P = ‹Fintype (AdjoinRoot P)› := Subsingleton.elim _ _
    rw [h1, h2, h3]
    unfold chiMultiPKaux chiLocal1K chiLocalAtPrimeK poleSetK poleCoordK
    simp only [Finset.image_singleton, Finset.mem_singleton, Finset.sum_singleton]
    have hsp0 : split0K (0 : K[X]) = 0 := by
      have := frobenius_split_unique_K (F₀ := split0K (0 : K[X])) (F₁ := split1K (0 : K[X]))
        (G₀ := 0) (G₁ := 0) (by rw [← frobenius_split_exists_K]; ring)
      exact this.1
    have hsp1 : split1K (0 : K[X]) = 0 := by
      have := frobenius_split_unique_K (F₀ := split0K (0 : K[X])) (F₁ := split1K (0 : K[X]))
        (G₀ := 0) (G₁ := 0) (by rw [← frobenius_split_exists_K]; ring)
      exact this.2
    have heta0 : etaLocalK P 0 = 0 := by
      unfold etaLocalK; rw [hsp0, hsp1, map_zero, mul_zero, add_zero]
    rw [heta0, hsp0, hsp1, add_zero, add_zero]
  exact haux

/-- **Main Headline Theorem (Pointwise Power Saving on Every Single Irreducible Fibre over `K[X]`)**:
For **every** characteristic-2 finite field `K` (`q = |K| = 2^r`), **every** `m ≥ 4`, and
**every** monic irreducible polynomial `P ∈ K[X]` of degree `m`, the normalized 1-point odd-degree
Frobenius fibre sum satisfies
`|oddFibreSumK (fun _ : Fin 1 => 0) m P| / q^{m+1} ≤ q^{-⌊(m+1)/2⌋} + 3 · (m + 1)^{1/8} · q^{-h/8}`,
where `h = ⌊(m + 2) / 4⌋ ≥ (m - 1) / 4` (i.e. `O(m^{1/8} · q^{-m/32})` unconditionally, uniform in `q`). -/
theorem thm_single_irred_oddFibreSumK_power_saving {m : ℕ} (hm : 4 ≤ m)
    {P : K[X]} (hPm : P.Monic) (hPd : P.natDegree = m) (hIrr : Irreducible P) :
    (|oddFibreSumK (fun _ : Fin 1 => (0 : K[X])) m P| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      (qK K : ℝ) ^ (-(((m + 1) / 2 : ℕ) : ℤ)) +
        3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
          (qK K : ℝ) ^ (-((((m + 2) / 2) / 2 : ℕ) : ℝ) / 8) := by
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  set α := (m + 2) / 2
  set β := (m + 1) / 2
  set h := α / 2
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hha : h + α ≤ m := by dsimp only [α, h]; omega
  have hβm : β ≤ m := by dsimp only [β]; omega
  have hhα : h ≤ α := by dsimp only [h]; omega
  -- Rewrite `oddFibreSumK` via `splitPairK` bijection onto `degreeLT K α × degreeLT K β`.
  have hsum_eq : oddFibreSumK (fun _ : Fin 1 => (0 : K[X])) m P =
      oddInfSignK K m *
        ∑ b : Polynomial.degreeLT K β, ∑ a : Polynomial.degreeLT K α, chiLocal1K P a.1 b.1 := by
    unfold oddFibreSumK
    simp only [Fin.prod_univ_one, add_zero]
    have hbij : (∑ F₀ : Polynomial.degreeLT K (m + 1), muK (F₀.1 ^ 2 + Polynomial.X * P ^ 2)) =
        ∑ p : Polynomial.degreeLT K α × Polynomial.degreeLT K β,
          muK ((p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) ^ 2 + Polynomial.X * P ^ 2) := by
      refine Finset.sum_bij (fun F₀ _ =>
          let sp := splitPairK F₀.1
          have hmem := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase sp).mpr
            (by rw [hαβ, frobNormMapK_splitPairK]; exact F₀.2)
          have hpair := mem_subBoxK_iff.mp hmem
          (⟨sp.1, by simpa using hpair.1⟩, ⟨sp.2, by simpa using hpair.2⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro F₁ _ F₂ _ heq
        apply Subtype.ext
        have h1 : split0K F₁.1 = split0K F₂.1 := congrArg (fun p => p.1.1) heq
        have h2 : split1K F₁.1 = split1K F₂.1 := congrArg (fun p => p.2.1) heq
        rw [frobenius_split_exists_K F₁.1, frobenius_split_exists_K F₂.1, h1, h2]
      · rintro ⟨a, b⟩ _
        have hmem : a.1 ^ 2 + Polynomial.X * b.1 ^ 2 ∈ Polynomial.degreeLT K (m + 1) := by
          have hbox : (a.1, b.1) ∈ subBoxK α β 0 := mem_subBoxK_iff.mpr
            ⟨by simp [a.2], by simp [b.2]⟩
          have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase (a.1, b.1)).mp hbox
          rwa [hαβ] at hm'
        refine ⟨⟨a.1 ^ 2 + Polynomial.X * b.1 ^ 2, hmem⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp [splitPairK, split0K_frob, split1K_frob]
      · intro F₀ _
        simp only [splitPairK, ← frobenius_split_exists_K F₀.1]
    rw [hbij, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hdeg_le : (a.1 ^ 2 + Polynomial.X * b.1 ^ 2).natDegree ≤ m := by
      have hbox : (a.1, b.1) ∈ subBoxK α β 0 := mem_subBoxK_iff.mpr
        ⟨by simp [a.2], by simp [b.2]⟩
      have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase (a.1, b.1)).mp hbox
      rw [hαβ] at hm'
      dsimp only [frobNormMapK] at hm'
      by_cases h0 : a.1 ^ 2 + Polynomial.X * b.1 ^ 2 = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · have := natDegree_lt_of_mem_degreeLTK hm' h0; omega
    exact muK_single_irred_eq_oddInfSign_mul_chiLocal1K (by omega) hPm hPd hIrr a.1 b.1 hdeg_le
  have habs_eq : (|oddFibreSumK (fun _ : Fin 1 => (0 : K[X])) m P| : ℝ) =
      |∑ b : Polynomial.degreeLT K β, (1 : ℝ) * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)| := by
    rw [hsum_eq, ← Int.cast_abs, abs_mul, abs_oddInfSignK m, one_mul]
    simp only [one_mul]; push_cast; rfl
  rw [habs_eq]
  have hmain := thm_localPhiSimpleK_weighted_bound (P := P) (m := m) (α := α) (β := β) (h := h)
    hPm hPd hha hβm hhα (fun _ => (1 : ℝ)) (fun _ => by norm_num)
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  -- Compare both exponents inside the 8th root against `8 * (m + 1) - h`.
  have he1 : 2 * m + 3 * α + 7 * β + 3 * h ≤ 8 * (m + 1) - h := by dsimp only [α, β, h]; omega
  have he2 : m + 7 * α + 7 * β - h ≤ 8 * (m + 1) - h := by dsimp only [α, β, h]; omega
  have hbound_inner :
      (3 * (h + 1) : ℝ) *
        (105 * (qK K : ℝ) ^ (2 * m + 3 * α + 7 * β + 3 * h) +
          7 * (qK K : ℝ) ^ (m + 7 * α + 7 * β - h)) ≤
      (3 ^ 8 * ((m + 1 : ℕ) : ℝ)) * (qK K : ℝ) ^ (8 * (m + 1) - h) := by
    have hp1 : (qK K : ℝ) ^ (2 * m + 3 * α + 7 * β + 3 * h) ≤ (qK K : ℝ) ^ (8 * (m + 1) - h) :=
      pow_le_pow_right₀ hqge1 he1
    have hp2 : (qK K : ℝ) ^ (m + 7 * α + 7 * β - h) ≤ (qK K : ℝ) ^ (8 * (m + 1) - h) :=
      pow_le_pow_right₀ hqge1 he2
    have hcoeff : (3 * ((h : ℝ) + 1)) * (105 + 7) ≤ (3 ^ 8 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have hhm : (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp only [α, h]; omega : h ≤ m)
      push_cast; nlinarith
    calc _ ≤ (3 * ((h : ℝ) + 1)) *
            (105 * (qK K : ℝ) ^ (8 * (m + 1) - h) + 7 * (qK K : ℝ) ^ (8 * (m + 1) - h)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp1 (by norm_num))
            (mul_le_mul_of_nonneg_left hp2 (by norm_num))) (by positivity)
      _ = ((3 * ((h : ℝ) + 1)) * (105 + 7)) * (qK K : ℝ) ^ (8 * (m + 1) - h) := by ring
      _ ≤ (3 ^ 8 * ((m + 1 : ℕ) : ℝ)) * (qK K : ℝ) ^ (8 * (m + 1) - h) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hrpow_le :
      ((3 * (h + 1) : ℝ) *
        (105 * (qK K : ℝ) ^ (2 * m + 3 * α + 7 * β + 3 * h) +
          7 * (qK K : ℝ) ^ (m + 7 * α + 7 * β - h))) ^ ((1 : ℝ) / 8) ≤
      3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
        ((qK K : ℝ) ^ (m + 1) * (qK K : ℝ) ^ (-(h : ℝ) / 8)) := by
    have hr := Real.rpow_le_rpow (by positivity) hbound_inner (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
    refine hr.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have h3 : ((3 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = 3 := by
      rw [← Real.rpow_natCast (3 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num
    have hq_exp : ((qK K : ℝ) ^ (8 * (m + 1) - h)) ^ ((1 : ℝ) / 8) =
        (qK K : ℝ) ^ (m + 1) * (qK K : ℝ) ^ (-(h : ℝ) / 8) := by
      have hhle : h ≤ 8 * (m + 1) := by dsimp only [α, h]; omega
      rw [← Real.rpow_natCast (qK K : ℝ) (8 * (m + 1) - h),
        ← Real.rpow_mul hqpos.le, ← Real.rpow_natCast (qK K : ℝ) (m + 1),
        ← Real.rpow_add hqpos]
      congr 1
      rw [Nat.cast_sub hhle]; push_cast; ring
    rw [h3, hq_exp]
  rw [div_le_iff₀ (pow_pos hqpos (m + 1))]
  have h1st : (qK K : ℝ) ^ α = (qK K : ℝ) ^ (-(β : ℤ)) * (qK K : ℝ) ^ (m + 1) := by
    rw [zpow_neg, zpow_natCast, ← hαβ, pow_add]
    field_simp [hqpos.ne']
  calc |∑ b : Polynomial.degreeLT K β, (1 : ℝ) * ∑ a : Polynomial.degreeLT K α, (chiLocal1K P a.1 b.1 : ℝ)|
      ≤ (qK K : ℝ) ^ α +
          ((3 * (h + 1) : ℝ) *
            (105 * (qK K : ℝ) ^ (2 * m + 3 * α + 7 * β + 3 * h) +
              7 * (qK K : ℝ) ^ (m + 7 * α + 7 * β - h))) ^ ((1 : ℝ) / 8) := hmain
    _ ≤ (qK K : ℝ) ^ α +
          3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
            ((qK K : ℝ) ^ (m + 1) * (qK K : ℝ) ^ (-(h : ℝ) / 8)) :=
        add_le_add (le_refl _) hrpow_le
    _ = ((qK K : ℝ) ^ (-(β : ℤ)) +
          3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) * (qK K : ℝ) ^ (-(h : ℝ) / 8)) *
          (qK K : ℝ) ^ (m + 1) := by
        rw [h1st]; ring

/-- Concrete instantiation over `𝔽₂[X]` (`ZMod 2`, `q = 2`). -/
theorem cor_single_irred_oddFibreSum_ZMod2 {m : ℕ} (hm : 4 ≤ m)
    {P : (ZMod 2)[X]} (hPm : P.Monic) (hPd : P.natDegree = m) (hIrr : Irreducible P) :
    (|oddFibreSumK (K := ZMod 2) (fun _ : Fin 1 => (0 : (ZMod 2)[X])) m P| : ℝ) / (2 : ℝ) ^ (m + 1) ≤
      (2 : ℝ) ^ (-(((m + 1) / 2 : ℕ) : ℤ)) +
        3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
          (2 : ℝ) ^ (-((((m + 2) / 2) / 2 : ℕ) : ℝ) / 8) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by simp [qK, ZMod.card]
  simpa [hq2] using thm_single_irred_oddFibreSumK_power_saving (K := ZMod 2) hm hPm hPd hIrr

/-- Concrete instantiation over `GaloisField 2 r` (`q = 2^r`) for every `r ≥ 1`. -/
theorem cor_single_irred_oddFibreSum_GaloisField (r : ℕ) (hr : 1 ≤ r) {m : ℕ} (hm : 4 ≤ m)
    {P : (GaloisField 2 r)[X]} (hPm : P.Monic) (hPd : P.natDegree = m) (hIrr : Irreducible P) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    (|oddFibreSumK (K := GaloisField 2 r) (fun _ : Fin 1 => (0 : (GaloisField 2 r)[X])) m P| : ℝ) /
        ((2 : ℝ) ^ r) ^ (m + 1) ≤
      ((2 : ℝ) ^ r) ^ (-(((m + 1) / 2 : ℕ) : ℤ)) +
        3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
          ((2 : ℝ) ^ r) ^ (-((((m + 2) / 2) / 2 : ℕ) : ℝ) / 8) := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have hqr : (qK (GaloisField 2 r) : ℝ) = (2 : ℝ) ^ r := by
    rw [qK_GaloisField_eq r hr]; push_cast; rfl
  simpa [hqr] using
    thm_single_irred_oddFibreSumK_power_saving (K := GaloisField 2 r) hm hPm hPd hIrr

end SingleIrredFibre

/-! ## §6. Pointwise Power Saving on Every `> 1/2`-Rough Composite Fibre (`F₁ = P · R`, `deg P > m / 2`) -/

section RoughCompositeFibre

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

/-- Optimal 8th-moment saving numerator `S(m, r₀)` for a monic fibre `F₁ = P · R` of degree `m`
with irreducible divisor `P` of degree `m - r₀ > m / 2` (cofactor degree `r₀ = m - deg P`).
Satisfies `S(m, r₀) ≥ (m + 3 + r₀) / 4` for `3 r₀ ≤ m + 2` (peaking at `≈ m / 3` when
`deg P ≈ (2/3) m`, i.e. `q^{-m/24}` saving) and `S(m, r₀) = m + 3 - 2 r₀` for
`m + 2 < 3 r₀` (positive saving `q^{-(m + 3 - 2 r₀)/8}` all the way to `deg P > m / 2`). -/
def roughSavingExp (m r₀ : ℕ) : ℕ :=
  min ((m + 2 - 3 * r₀) / 4 + r₀ + 1) (m + 3 - 2 * r₀)

theorem roughSavingExp_ge_quarter {m r₀ : ℕ} (h : 3 * r₀ ≤ m + 2) :
    m + 3 + r₀ ≤ 4 * roughSavingExp m r₀ := by
  unfold roughSavingExp; omega

theorem roughSavingExp_eq_tail {m r₀ : ℕ} (h1 : m + 2 < 3 * r₀) (h2 : 2 * r₀ < m) :
    roughSavingExp m r₀ = m + 3 - 2 * r₀ := by
  unfold roughSavingExp; omega

theorem roughSavingExp_ge_two {m r₀ : ℕ} (hm : 4 ≤ m) (hrough : 2 * r₀ < m) :
    2 ≤ roughSavingExp m r₀ := by
  unfold roughSavingExp; omega

/-- Product of all non-`P` local CRT factors of `M` (squarefull part + all simple primes `Q ≠ P`). -/
noncomputable def roughCofactorWeightK (M P : K[X]) (a b : K[X]) : ℤ :=
  chiSingleHcanK M 0 (a, b) *
    ∏ Q ∈ (irredSuppK (sqfreePartK M)).erase P, chiMultiPK M {0} Q (a, b)

theorem abs_roughCofactorWeightK_le_one (M P a b : K[X]) :
    |roughCofactorWeightK M P a b| ≤ 1 := by
  unfold roughCofactorWeightK
  rw [abs_mul]
  have h1 : |chiSingleHcanK M 0 (a, b)| ≤ 1 := abs_chiSingleHcanK_le_one M 0 (a, b)
  have h2 : |∏ Q ∈ (irredSuppK (sqfreePartK M)).erase P, chiMultiPK M {0} Q (a, b)| ≤ 1 := by
    have hprod : ∀ S : Finset K[X], |∏ Q ∈ S, chiMultiPK M {0} Q (a, b)| ≤ 1 := by
      intro S; induction S using Finset.induction_on with
      | empty => simp
      | insert Q s hQ ih =>
        rw [Finset.prod_insert hQ, abs_mul]
        calc |chiMultiPK M {0} Q (a, b)| * |∏ Q' ∈ s, chiMultiPK M {0} Q' (a, b)|
            ≤ 1 * 1 := mul_le_mul (abs_chiMultiPK_le_one M {0} Q (a, b)) ih (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
    exact hprod _
  calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

omit [Fintype K] [CharP K 2] in
/-- When `P` is monic irreducible and `¬ P ∣ R`, the squarefull part of `P * R` divides `R`. -/
theorem sqfullPartK_dvd_cofactor {P R : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hRm : R.Monic) (hPR : ¬ P ∣ R) :
    sqfullPartK (P * R) ∣ R := by
  have hMmon : (P * R).Monic := hPm.mul hRm
  have hPrimeP : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hdvdM : sqfullPartK (P * R) ∣ P * R :=
    ⟨sqfreePartK (P * R), (monic_eq_sqfreePartK_mul_sqfullPartK hMmon).trans (mul_comm _ _)⟩
  have hcop : IsCoprime (sqfullPartK (P * R)) P := by
    refine (hIrr.coprime_iff_not_dvd.mpr ?_).symm
    intro hP_sqf
    unfold sqfullPartK at hP_sqf
    have hex : ∃ Q ∈ (irredSuppK (P * R)).filter (fun Q => 2 ≤ multK (P * R) Q),
        P ∣ Q ^ multK (P * R) Q := by
      have hgen : ∀ S : Finset K[X], P ∣ (∏ Q ∈ S, Q ^ multK (P * R) Q) →
          ∃ Q ∈ S, P ∣ Q ^ multK (P * R) Q := by
        intro S; induction S using Finset.induction_on with
        | empty => intro h; rw [Finset.prod_empty] at h; exact absurd (isUnit_of_dvd_one h) hPrimeP.not_isUnit
        | insert Q s hQ ih =>
          intro h; rw [Finset.prod_insert hQ] at h
          rcases hPrimeP.dvd_or_dvd h with h1 | h2
          · exact ⟨Q, Finset.mem_insert_self Q s, h1⟩
          · obtain ⟨Q', hQ's, hPQ'⟩ := ih h2; exact ⟨Q', Finset.mem_insert_of_mem hQ's, hPQ'⟩
      exact hgen _ hP_sqf
    obtain ⟨Q, hQmem, hPQpow⟩ := hex
    have hPQ : P ∣ Q := hPrimeP.dvd_of_dvd_pow hPQpow
    have hQsupp := (Finset.mem_filter.mp hQmem).1
    have hQmult := (Finset.mem_filter.mp hQmem).2
    have hQeq : P = Q :=
      monic_prime_dvd_prime_eq hPm (monic_of_mem_irredSuppK hQsupp) hPrimeP
        (prime_of_mem_irredSuppK hQsupp) hPQ
    have hP2 : P ^ 2 ∣ P * R :=
      (pow_dvd_iff_multK_le hPm hPrimeP hMmon.ne_zero 2).mpr (hQeq ▸ hQmult)
    obtain ⟨q, hq⟩ := hP2
    exact hPR ⟨q, mul_left_cancel₀ hPm.ne_zero (by rw [hq, sq, mul_assoc])⟩
  exact hcop.dvd_of_dvd_mul_left hdvdM

/-- For `M = P * R` with `P` monic irreducible and `¬ P ∣ R`, the cofactor weight
`roughCofactorWeightK (P * R) P a b` is strictly `R`-periodic in `a`. -/
theorem roughCofactorWeightK_periodic {P R : K[X]} (hPm : P.Monic) (hIrr : Irreducible P)
    (hRm : R.Monic) (hPR : ¬ P ∣ R) (a b k : K[X]) :
    roughCofactorWeightK (P * R) P (a + R * k) b = roughCofactorWeightK (P * R) P a b := by
  unfold roughCofactorWeightK
  have hsqf : sqfullPartK (P * R) ∣ R := sqfullPartK_dvd_cofactor hPm hIrr hRm hPR
  have hH : chiSingleHcanK (P * R) 0 (a + R * k, b) = chiSingleHcanK (P * R) 0 (a, b) := by
    have hpair : (a + R * k, b) = (a, b) + (R * k, (0 : K[X])) := by simp
    rw [hpair]
    exact chiSingleHcanK_periodic hsqf (a, b) (R * k, 0) (dvd_mul_right R k) (dvd_zero R)
  rw [hH]
  congr 1
  refine Finset.prod_congr rfl (fun Q hQ => ?_)
  have hQne : Q ≠ P := (Finset.mem_erase.mp hQ).1
  have hQsf : Q ∈ irredSuppK (sqfreePartK (P * R)) := (Finset.mem_erase.mp hQ).2
  have hQsupp : Q ∈ irredSuppK (P * R) := (mem_irredSuppK_sqfreePartK.mp hQsf).1
  have hQmon : Q.Monic := monic_of_mem_irredSuppK hQsupp
  have hQpr : Prime Q := prime_of_mem_irredSuppK hQsupp
  have hQM : Q ∣ P * R := (dvd_iff_multK_pos hQmon hQpr (hPm.mul hRm).ne_zero).mpr
    (multK_pos_of_mem_irredSuppK hQsupp)
  have hQR : Q ∣ R := by
    rcases hQpr.dvd_or_dvd hQM with hQP | hQR
    · exact absurd (monic_prime_dvd_prime_eq hQmon hPm hQpr
        (UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr) hQP) hQne
    · exact hQR
  rw [chiMultiPK_modByMonic (P * R) {0} hQmon (a + R * k, b),
    chiMultiPK_modByMonic (P * R) {0} hQmon (a, b)]
  have hmod : (a + R * k) %ₘ Q = a %ₘ Q := by
    rw [Polynomial.add_modByMonic,
      (Polynomial.modByMonic_eq_zero_iff_dvd hQmon).mpr (dvd_mul_of_dvd_left hQR k), add_zero]
  rw [hmod]

/-- Exact CRT factorization of `muK ((a² + X b²)² + X (P * R)²)` peeling off the simple prime `P ∥ P * R`
from the `R`-periodic cofactor weight `roughCofactorWeightK (P * R) P a b`. -/
theorem muK_rough_composite_factorization {m : ℕ} (hm : 1 ≤ m)
    {P R : K[X]} (hPm : P.Monic) (hIrr : Irreducible P) (hRm : R.Monic)
    (hPR : ¬ P ∣ R) (hMd : (P * R).natDegree = m)
    [Fact (Irreducible P)] [CharP (AdjoinRoot P) 2] [Fintype (AdjoinRoot P)]
    (a b : K[X]) (hdeg : (a ^ 2 + Polynomial.X * b ^ 2).natDegree ≤ m) :
    muK ((a ^ 2 + Polynomial.X * b ^ 2) ^ 2 + Polynomial.X * (P * R) ^ 2) =
      oddInfSignK K m * roughCofactorWeightK (P * R) P a b * chiLocalAtPrimeK (P * R) P a b := by
  have hMm : (P * R).Monic := hPm.mul hRm
  have hPrimeP : Prime P := UniqueFactorizationMonoid.irreducible_iff_prime.mp hIrr
  have hcrt := single_crt_split_of_sign_K (M := P * R) (u := 0) hMm (a, b) (oddInfSignK K m)
    (fun W hcop hW => by
      simp only [frobNormMapK, add_zero] at hcop hW ⊢
      exact muK_frob_single_odd hm hdeg hMm hMd hcop hW)
  simp only [frobNormMapK, add_zero] at hcrt
  rw [hcrt]
  have hPmemM : P ∈ irredSuppK (P * R) :=
    (mem_irredSuppK_iff hMm.ne_zero).mpr ⟨hPm, hIrr, dvd_mul_right P R⟩
  have hP2 : ¬ P ^ 2 ∣ P * R := fun ⟨q, hq⟩ =>
    hPR ⟨q, mul_left_cancel₀ hPm.ne_zero (by rw [hq, sq, mul_assoc])⟩
  have hmult1 : multK (P * R) P = 1 := by
    have hpos := multK_pos_of_mem_irredSuppK hPmemM
    have hnot2 : ¬ 2 ≤ multK (P * R) P := fun h2 =>
      hP2 ((pow_dvd_iff_multK_le hPm hPrimeP hMm.ne_zero 2).mpr h2)
    omega
  have hPmem : P ∈ irredSuppK (sqfreePartK (P * R)) :=
    mem_irredSuppK_sqfreePartK.mpr ⟨hPmemM, hmult1⟩
  rw [← Finset.mul_prod_erase (irredSuppK (sqfreePartK (P * R)))
    (fun Q => chiMultiPK (P * R) {0} Q (a, b)) hPmem]
  have hchiP : chiMultiPK (P * R) {0} P (a, b) = chiLocalAtPrimeK (P * R) P a b := by
    unfold chiMultiPK
    rw [dite_eq_left hIrr]
    have h1 : (⟨hIrr⟩ : Fact (Irreducible P)) = ‹Fact (Irreducible P)› := Subsingleton.elim _ _
    have h2 : charPAdjoinRootK P = ‹CharP (AdjoinRoot P) 2› := Subsingleton.elim _ _
    have h3 : fintypeAdjoinRootK P = ‹Fintype (AdjoinRoot P)› := Subsingleton.elim _ _
    change @chiMultiPKaux K _ _ _ P (P * R) {0} ⟨hIrr⟩ (charPAdjoinRootK P) (fintypeAdjoinRootK P) (a, b) = _
    rw [h1, h2, h3]
    unfold chiMultiPKaux chiLocalAtPrimeK poleSetK poleCoordK
    simp only [Finset.image_singleton, Finset.mem_singleton, Finset.sum_singleton]
    have hsp0 : split0K (0 : K[X]) = 0 :=
      (frobenius_split_unique_K (F₀ := split0K (0 : K[X])) (F₁ := split1K (0 : K[X]))
        (G₀ := 0) (G₁ := 0) (by rw [← frobenius_split_exists_K]; ring)).1
    have hsp1 : split1K (0 : K[X]) = 0 :=
      (frobenius_split_unique_K (F₀ := split0K (0 : K[X])) (F₁ := split1K (0 : K[X]))
        (G₀ := 0) (G₁ := 0) (by rw [← frobenius_split_exists_K]; ring)).2
    have heta0 : etaLocalK P 0 = 0 := by
      unfold etaLocalK; rw [hsp0, hsp1, map_zero, mul_zero, add_zero]
    rw [heta0, hsp0, hsp1, add_zero, add_zero]
  rw [hchiP]
  unfold roughCofactorWeightK
  ring

/-- **Rough-Composite Pointwise Power Saving (All of `> 1/2`-Rough Regime 1 over `K[X]`)**:
For **every** characteristic-2 finite field `K` (`q = |K| = 2^r`), **every** `m ≥ 4`, **every**
monic polynomial `F₁ ∈ K[X]` of degree `m`, and **every** monic irreducible divisor `P ∣ F₁` with
`P.natDegree > m / 2` (`m < 2 * P.natDegree`, allowing arbitrarily squarefull cofactors `F₁ / P`),
the normalized single Frobenius fibre sum satisfies
`|oddFibreSumK (fun _ : Fin 1 => 0) m F₁| / q^{m+1} ≤ q^{-⌊(m+1)/2⌋} + 3 · (m + 1)^{1/8} · q^{-roughSavingExp m (m - P.natDegree) / 8}`.
In particular, whenever `deg P ≥ (1/2 + ε) m`, this gives an explicit exponential saving
`O(m^{1/8} · q^{-min(m/32, ε m / 4)})` uniformly across every `K = 𝔽_{2^r}`. -/
theorem thm_rough_composite_oddFibreSumK_power_saving {m : ℕ} (hm : 4 ≤ m)
    {F₁ P : K[X]} (hFm : F₁.Monic) (hFd : F₁.natDegree = m)
    (hPm : P.Monic) (hIrr : Irreducible P) (hPF : P ∣ F₁) (hrough : m < 2 * P.natDegree) :
    (|oddFibreSumK (fun _ : Fin 1 => (0 : K[X])) m F₁| : ℝ) / (qK K : ℝ) ^ (m + 1) ≤
      (qK K : ℝ) ^ (-(((m + 1) / 2 : ℕ) : ℤ)) +
        3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
          (qK K : ℝ) ^ (-(roughSavingExp m (m - P.natDegree) : ℝ) / 8) := by
  obtain ⟨R, hFPR⟩ := hPF
  have hRne : R ≠ 0 := fun h0 => by rw [h0, mul_zero] at hFPR; exact hFm.ne_zero hFPR
  have hRm : R.Monic := by
    have hlc := hFm.leadingCoeff
    rw [hFPR, Polynomial.leadingCoeff_mul, hPm.leadingCoeff, one_mul] at hlc
    exact hlc
  have hdeg_add : P.natDegree + R.natDegree = m := by
    rw [← Polynomial.natDegree_mul hPm.ne_zero hRne, ← hFPR, hFd]
  set mP := P.natDegree
  set r₀ := m - mP
  have hRd : R.natDegree = r₀ := by omega
  have hPR : ¬ P ∣ R := fun hdvd => by
    have hle := Polynomial.natDegree_le_of_dvd hdvd hRne; omega
  have hP2 : ¬ P ^ 2 ∣ P * R := fun ⟨q, hq⟩ =>
    hPR ⟨q, mul_left_cancel₀ hPm.ne_zero (by rw [hq, sq, mul_assoc])⟩
  let _ : Fintype (Polynomial.degreeLT K (m + 1)) := fintypeDegreeLTK K (m + 1)
  let _ : Fact (Irreducible P) := ⟨hIrr⟩
  let _ : CharP (AdjoinRoot P) 2 := charPAdjoinRootK P
  let _ : Fintype (AdjoinRoot P) := fintypeAdjoinRootK P
  set α := (m + 2) / 2
  set β := (m + 1) / 2
  set h := (m + 2 - 3 * r₀) / 4
  set S := roughSavingExp m r₀
  let _ : Fintype (Polynomial.degreeLT K α) := fintypeDegreeLTK K α
  let _ : Fintype (Polynomial.degreeLT K β) := fintypeDegreeLTK K β
  have hαβ : α + β = m + 1 := by dsimp only [α, β]; omega
  have hcase : α = β ∨ α = β + 1 := by dsimp only [α, β]; omega
  have hha : h + α ≤ mP := by dsimp only [α, h, r₀, mP]; omega
  have hβm : β ≤ mP := by dsimp only [β, mP]; omega
  have hhr : h + r₀ ≤ α := by dsimp only [α, h, r₀, mP]; omega
  -- Rewrite `oddFibreSumK` via `splitPairK` and `muK_rough_composite_factorization`.
  have hsum_eq : oddFibreSumK (fun _ : Fin 1 => (0 : K[X])) m F₁ =
      oddInfSignK K m *
        ∑ b : Polynomial.degreeLT K β, ∑ a : Polynomial.degreeLT K α,
          roughCofactorWeightK (P * R) P a.1 b.1 * chiLocalAtPrimeK (P * R) P a.1 b.1 := by
    rw [hFPR]
    unfold oddFibreSumK
    simp only [Fin.prod_univ_one, add_zero]
    have hbij : (∑ F₀ : Polynomial.degreeLT K (m + 1),
          muK (F₀.1 ^ 2 + Polynomial.X * (P * R) ^ 2)) =
        ∑ p : Polynomial.degreeLT K α × Polynomial.degreeLT K β,
          muK ((p.1.1 ^ 2 + Polynomial.X * p.2.1 ^ 2) ^ 2 + Polynomial.X * (P * R) ^ 2) := by
      refine Finset.sum_bij (fun F₀ _ =>
          let sp := splitPairK F₀.1
          have hmem := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase sp).mpr
            (by rw [hαβ, frobNormMapK_splitPairK]; exact F₀.2)
          have hpair := mem_subBoxK_iff.mp hmem
          (⟨sp.1, by simpa using hpair.1⟩, ⟨sp.2, by simpa using hpair.2⟩))
        (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
      · intro F₁' _ F₂' _ heq
        apply Subtype.ext
        have h1 : split0K F₁'.1 = split0K F₂'.1 := congrArg (fun p => p.1.1) heq
        have h2 : split1K F₁'.1 = split1K F₂'.1 := congrArg (fun p => p.2.1) heq
        rw [frobenius_split_exists_K F₁'.1, frobenius_split_exists_K F₂'.1, h1, h2]
      · rintro ⟨a, b⟩ _
        have hmem : a.1 ^ 2 + Polynomial.X * b.1 ^ 2 ∈ Polynomial.degreeLT K (m + 1) := by
          have hbox : (a.1, b.1) ∈ subBoxK α β 0 := mem_subBoxK_iff.mpr
            ⟨by simp [a.2], by simp [b.2]⟩
          have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase (a.1, b.1)).mp hbox
          rwa [hαβ] at hm'
        refine ⟨⟨a.1 ^ 2 + Polynomial.X * b.1 ^ 2, hmem⟩, Finset.mem_univ _, ?_⟩
        ext <;> simp [splitPairK, split0K_frob, split1K_frob]
      · intro F₀ _
        simp only [splitPairK, ← frobenius_split_exists_K F₀.1]
    rw [hbij, Fintype.sum_prod_type_right, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hdeg_le : (a.1 ^ 2 + Polynomial.X * b.1 ^ 2).natDegree ≤ m := by
      have hbox : (a.1, b.1) ∈ subBoxK α β 0 := mem_subBoxK_iff.mpr
        ⟨by simp [a.2], by simp [b.2]⟩
      have hm' := (mem_subBoxK_zero_iff_frobNormMapK_mem hcase (a.1, b.1)).mp hbox
      rw [hαβ] at hm'
      dsimp only [frobNormMapK] at hm'
      by_cases h0 : a.1 ^ 2 + Polynomial.X * b.1 ^ 2 = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · have := natDegree_lt_of_mem_degreeLTK hm' h0; omega
    have hfac := muK_rough_composite_factorization (by omega) hPm hIrr hRm hPR
      (by rw [← hFPR, hFd]) a.1 b.1 hdeg_le
    rw [hfac, mul_assoc]
  let g : K[X] → K[X] → ℝ := fun a b => (roughCofactorWeightK (P * R) P a b : ℝ)
  have hg_le : ∀ a b, |g a b| ≤ 1 := fun a b => by
    dsimp only [g]; exact_mod_cast abs_roughCofactorWeightK_le_one (P * R) P a b
  have hg_per : ∀ a b k, g (a + R * k) b = g a b := fun a b k => by
    dsimp only [g]; exact_mod_cast roughCofactorWeightK_periodic hPm hIrr hRm hPR a b k
  have habs_eq : (|oddFibreSumK (fun _ : Fin 1 => (0 : K[X])) m F₁| : ℝ) =
      |∑ b : Polynomial.degreeLT K β, ∑ a : Polynomial.degreeLT K α,
        g a.1 b.1 * (chiLocalAtPrimeK (P * R) P a.1 b.1 : ℝ)| := by
    rw [hsum_eq, ← Int.cast_abs, abs_mul, abs_oddInfSignK m, one_mul]
    push_cast; rfl
  rw [habs_eq]
  have hmain := thm_localPhiSimpleK_cofactor_weighted_bound
    (M := P * R) (P := P) (R := R) (mP := mP) (r₀ := r₀) (α := α) (β := β) (h := h)
    hPm rfl (dvd_mul_right P R) hP2 hRm hRd hPR hha hβm hhr g hg_le hg_per
  have hqpos : (0 : ℝ) < (qK K : ℝ) := qK_cast_pos (K := K)
  have hqge1 : (1 : ℝ) ≤ (qK K : ℝ) := by linarith [qK_cast_ge_two (K := K)]
  have he1 : 2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀ ≤ 8 * (m + 1) - S := by
    dsimp only [S, roughSavingExp, α, β, h, r₀, mP]; omega
  have he2 : mP + 7 * α + 7 * β - h ≤ 8 * (m + 1) - S := by
    dsimp only [S, roughSavingExp, α, β, h, r₀, mP]; omega
  have hSle : S ≤ 8 * (m + 1) := by dsimp only [S, roughSavingExp]; omega
  have hbound_inner :
      (3 * (h + 1) : ℝ) *
        (105 * (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) +
          7 * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h)) ≤
      (3 ^ 8 * ((m + 1 : ℕ) : ℝ)) * (qK K : ℝ) ^ (8 * (m + 1) - S) := by
    have hp1 : (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) ≤
        (qK K : ℝ) ^ (8 * (m + 1) - S) := pow_le_pow_right₀ hqge1 he1
    have hp2 : (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h) ≤
        (qK K : ℝ) ^ (8 * (m + 1) - S) := pow_le_pow_right₀ hqge1 he2
    have hcoeff : (3 * ((h : ℝ) + 1)) * (105 + 7) ≤ (3 ^ 8 : ℝ) * ((m + 1 : ℕ) : ℝ) := by
      have hhm : (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by dsimp only [h]; omega : h ≤ m)
      push_cast; nlinarith
    calc _ ≤ (3 * ((h : ℝ) + 1)) *
            (105 * (qK K : ℝ) ^ (8 * (m + 1) - S) + 7 * (qK K : ℝ) ^ (8 * (m + 1) - S)) :=
          mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hp1 (by norm_num))
            (mul_le_mul_of_nonneg_left hp2 (by norm_num))) (by positivity)
      _ = ((3 * ((h : ℝ) + 1)) * (105 + 7)) * (qK K : ℝ) ^ (8 * (m + 1) - S) := by ring
      _ ≤ (3 ^ 8 * ((m + 1 : ℕ) : ℝ)) * (qK K : ℝ) ^ (8 * (m + 1) - S) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hrpow_le :
      ((3 * (h + 1) : ℝ) *
        (105 * (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) +
          7 * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h))) ^ ((1 : ℝ) / 8) ≤
      3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
        ((qK K : ℝ) ^ (m + 1) * (qK K : ℝ) ^ (-(S : ℝ) / 8)) := by
    have hr := Real.rpow_le_rpow (by positivity) hbound_inner (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 8)
    refine hr.trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity)]
    have h3 : ((3 : ℝ) ^ 8) ^ ((1 : ℝ) / 8) = 3 := by
      rw [← Real.rpow_natCast (3 : ℝ) 8, ← Real.rpow_mul (by norm_num)]; norm_num
    have hq_exp : ((qK K : ℝ) ^ (8 * (m + 1) - S)) ^ ((1 : ℝ) / 8) =
        (qK K : ℝ) ^ (m + 1) * (qK K : ℝ) ^ (-(S : ℝ) / 8) := by
      rw [← Real.rpow_natCast (qK K : ℝ) (8 * (m + 1) - S),
        ← Real.rpow_mul hqpos.le, ← Real.rpow_natCast (qK K : ℝ) (m + 1),
        ← Real.rpow_add hqpos]
      congr 1
      rw [Nat.cast_sub hSle]; push_cast; ring
    rw [h3, hq_exp]
  rw [div_le_iff₀ (pow_pos hqpos (m + 1))]
  have h1st : (qK K : ℝ) ^ α = (qK K : ℝ) ^ (-(β : ℤ)) * (qK K : ℝ) ^ (m + 1) := by
    rw [zpow_neg, zpow_natCast, ← hαβ, pow_add]
    field_simp [hqpos.ne']
  calc |∑ b : Polynomial.degreeLT K β, ∑ a : Polynomial.degreeLT K α,
          g a.1 b.1 * (chiLocalAtPrimeK (P * R) P a.1 b.1 : ℝ)|
      ≤ (qK K : ℝ) ^ α +
          ((3 * (h + 1) : ℝ) *
            (105 * (qK K : ℝ) ^ (2 * mP + 3 * α + 7 * β + 3 * h + 4 * r₀) +
              7 * (qK K : ℝ) ^ (mP + 7 * α + 7 * β - h))) ^ ((1 : ℝ) / 8) := hmain
    _ ≤ (qK K : ℝ) ^ α +
          3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
            ((qK K : ℝ) ^ (m + 1) * (qK K : ℝ) ^ (-(S : ℝ) / 8)) :=
        add_le_add (le_refl _) hrpow_le
    _ = ((qK K : ℝ) ^ (-(β : ℤ)) +
          3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) * (qK K : ℝ) ^ (-(S : ℝ) / 8)) *
          (qK K : ℝ) ^ (m + 1) := by
        rw [h1st]; ring

/-- Concrete rough-composite instantiation over `𝔽₂[X]` (`ZMod 2`, `q = 2`). -/
theorem cor_rough_composite_oddFibreSum_ZMod2 {m : ℕ} (hm : 4 ≤ m)
    {F₁ P : (ZMod 2)[X]} (hFm : F₁.Monic) (hFd : F₁.natDegree = m)
    (hPm : P.Monic) (hIrr : Irreducible P) (hPF : P ∣ F₁) (hrough : m < 2 * P.natDegree) :
    (|oddFibreSumK (K := ZMod 2) (fun _ : Fin 1 => (0 : (ZMod 2)[X])) m F₁| : ℝ) / (2 : ℝ) ^ (m + 1) ≤
      (2 : ℝ) ^ (-(((m + 1) / 2 : ℕ) : ℤ)) +
        3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
          (2 : ℝ) ^ (-(roughSavingExp m (m - P.natDegree) : ℝ) / 8) := by
  have hq2 : (qK (ZMod 2) : ℝ) = 2 := by simp [qK, ZMod.card]
  simpa [hq2] using
    thm_rough_composite_oddFibreSumK_power_saving (K := ZMod 2) hm hFm hFd hPm hIrr hPF hrough

/-- Concrete rough-composite instantiation over `GaloisField 2 r` (`q = 2^r`) for every `r ≥ 1`. -/
theorem cor_rough_composite_oddFibreSum_GaloisField (r : ℕ) (hr : 1 ≤ r) {m : ℕ} (hm : 4 ≤ m)
    {F₁ P : (GaloisField 2 r)[X]} (hFm : F₁.Monic) (hFd : F₁.natDegree = m)
    (hPm : P.Monic) (hIrr : Irreducible P) (hPF : P ∣ F₁) (hrough : m < 2 * P.natDegree) :
    letI : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
    (|oddFibreSumK (K := GaloisField 2 r) (fun _ : Fin 1 => (0 : (GaloisField 2 r)[X])) m F₁| : ℝ) /
        ((2 : ℝ) ^ r) ^ (m + 1) ≤
      ((2 : ℝ) ^ r) ^ (-(((m + 1) / 2 : ℕ) : ℤ)) +
        3 * ((m + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / 8) *
          ((2 : ℝ) ^ r) ^ (-(roughSavingExp m (m - P.natDegree) : ℝ) / 8) := by
  let _ : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have hqr : (qK (GaloisField 2 r) : ℝ) = (2 : ℝ) ^ r := by
    rw [qK_GaloisField_eq r hr]; push_cast; rfl
  simpa [hqr] using
    thm_rough_composite_oddFibreSumK_power_saving (K := GaloisField 2 r) hm hFm hFd hPm hIrr hPF hrough

end RoughCompositeFibre

end Char2Chowla.Part31
