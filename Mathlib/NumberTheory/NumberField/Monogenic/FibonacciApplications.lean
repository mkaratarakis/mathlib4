/-
Copyright (c) 2026 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
module

public import Mathlib.NumberTheory.NumberField.Monogenic.Fibonacci
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.NumberTheory.NumberField.CMField
public import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Tactic.ComputeDegree

/-!
# Applications: explicit power integral bases, the index of `ℤ[x]`, and sharpness

This file accompanies `Mathlib/NumberTheory/NumberField/Monogenic/Fibonacci.lean` and
formalises the "Applications and examples" section of the accompanying paper
(M. Karatarakis and S. Kaur, *Monogenity of the irreducible factors of `(k, t)`-Fibonacci
and `(k, t)`-Lucas polynomials*).  As there, `Fₙ = dickson 2 (-1) (n - 1)` and
`Lₙ = dickson 1 (-1) n`.

## Main results

* `Polynomial.monic_dickson`, `Polynomial.natDegree_dickson`: `dickson k a n` is monic of
  degree `n` for `n ≠ 0`.
* `Polynomial.conj_eq_neg_of_aeval_dickson_two_neg_one`: every complex root of `Fₙ` is purely
  imaginary.
* `IsPrimitiveRoot.two_mul_finrank_adjoin_add_int_mul_inv` and its corollaries
  `two_mul_natDegree_minpoly_sub_inv`, `two_mul_natDegree_minpoly_add_inv`: a proper subfield
  `ℚ(ζ + c ζ⁻¹)` of `ℚ(ζ)` has degree `φ(m) / 2`; in particular `ℚ(ζ - ζ⁻¹)` (for `4 ∣ m`,
  `m > 4`) and the maximal real subfield `ℚ(ζ + ζ⁻¹)` (for `m > 2`).
* `IsPrimitiveRoot.isTotallyComplex_adjoin_sub_inv`, `IsPrimitiveRoot.isCMField_adjoin_sub_inv`:
  for `4 ∣ m`, `m > 4`, the field `ℚ(ζ - ζ⁻¹)` is totally complex and CM.
* **Corollary 5.1** (`n` odd, `ζ` a primitive `n`-th root of unity, `i` a primitive fourth root
  of unity, `θ = i (ζ + ζ⁻¹)`): `IsPrimitiveRoot.aeval_dickson_two_neg_one_mul_add_inv` (`θ` is a
  root of `Fₙ`), `IsPrimitiveRoot.mem_adjoin_int_mul_add_inv` (`ℤ[θ]` is the ring of integers),
  `IsPrimitiveRoot.adjoin_mul_add_inv_eq` (`ℚ(θ) = ℚ(i, ζ + ζ⁻¹)`),
  `IsPrimitiveRoot.finrank_adjoin_mul_add_inv` (degree `φ(n)`),
  `IsPrimitiveRoot.minpoly_mul_add_inv_eq_dickson` and
  `Polynomial.irreducible_dickson_two_neg_one_prime` (`F_p` is the minimal polynomial of `θ_p`
  and is irreducible, the "if" part of Webb–Parberry).  The CM property is
  `isCMField_adjoin_sub_inv` with `m = 4 n`, since `θ = α - α⁻¹` for `α = i ζ`.  The closed
  formula for `disc(F_p)` is not formalised (no conductor-discriminant formula in Mathlib).
* **Corollary 5.3** (`α` a primitive `2 ^ (j + 2)`-th root of unity, `j ≥ 1`):
  `IsPrimitiveRoot.aeval_dickson_one_neg_one_sub_inv`, `IsPrimitiveRoot.minpoly_sub_inv_two_pow`,
  `Polynomial.irreducible_dickson_one_neg_one_two_pow` (`L_{2^j}` is the minimal polynomial of
  `α - α⁻¹`, hence irreducible), `IsPrimitiveRoot.mem_adjoin_int_sub_inv_two_pow` (ring of
  integers), `IsPrimitiveRoot.isCyclic_gal_adjoin_sub_inv` (the Galois group is cyclic), and
  CM by `isCMField_adjoin_sub_inv`.
* **Corollary 5.5**: `Polynomial.adjoin_intCast_mul_le`, `Polynomial.discr_intCast_mul_pow`,
  `Polynomial.eq_one_or_neg_one_of_mem_adjoin_intCast_mul`,
  `Polynomial.eq_one_or_neg_one_of_adjoin_eq_of_isRoot_fibonacci_sq`: `ℤ[c θ] ⊆ ℤ[θ]`, the
  discriminant of `1, cθ, …, (cθ)^(d-1)` is `c ^ (d (d - 1))` times that of `1, θ, …, θ^(d-1)`
  (so the index of `ℤ[c θ]` in `ℤ[θ]` is `|c| ^ (d (d - 1) / 2)`), and `θ ∈ ℤ[c θ]` forces
  `c = ±1` once `deg θ ≥ 2`; for a root `x` of `F_n^{(1, s²)}`, if `ℤ[x]` is the full ring of
  integers then `s = ±1`.  `Polynomial.discr_two_mul_pow_four` is the instance `d = 4`, `c = 2`
  of Example 5.6.
* **Examples 5.4 and 5.7**: `Polynomial.dickson_two_neg_one_five` (`F₆`),
  `Polynomial.dickson_two_neg_one_nine` (`F₁₀`), `Polynomial.dickson_one_neg_one_four` (`L₄`),
  `Polynomial.dickson_one_one_four` (`C₄`), `Polynomial.dickson_two_neg_four_four`
  (`F₅^{(1,4)}`); `Polynomial.not_mem_adjoin_int_of_sq_eq_neg_three` (`X² + 3` is not
  monogenic); `IsPrimitiveRoot.five_minpoly_sub_inv` and
  `IsPrimitiveRoot.five_not_mem_adjoin_int_sub_inv` (`X⁴ + 5X² + 5` is the minimal polynomial of
  `ζ₅ - ζ₅⁻¹`, which generates `ℚ(ζ₅)`, and `ζ₅ ∉ ℤ[ζ₅ - ζ₅⁻¹]`);
  `IsPrimitiveRoot.sq_sub_inv_sixteen`, `IsPrimitiveRoot.sq_add_inv_sixteen` (the roots of `L₄`
  and `C₄` are `√(-2 + √2)` and `√(2 + √2)`).  The non-monogenity of `ℚ(√-3, √5)` (Example 5.8)
  is not formalised.
* `Polynomial.monogenic_of_isRoot_chebyshev_T`: the first-kind Chebyshev case of
  Corollary 4.2, which was missing from `Fibonacci.lean`.
-/

@[expose] public section

noncomputable section

open Polynomial IntermediateField Module

namespace Polynomial

/-! ### Degree of Dickson polynomials -/

section Degree

variable {R : Type*} [CommRing R] (k : ℕ) (a : R)

theorem natDegree_dickson_le : ∀ n : ℕ, (dickson k a n).natDegree ≤ n
  | 0 => by
    rw [dickson_zero]
    exact (natDegree_sub_le _ _).trans (by simp)
  | 1 => by rw [dickson_one]; exact natDegree_X_le
  | n + 2 => by
    rw [dickson_add_two]
    refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
    · refine natDegree_mul_le.trans ?_
      have h1 := natDegree_dickson_le (n + 1)
      have h2 := natDegree_X_le (R := R)
      omega
    · refine (natDegree_C_mul_le _ _).trans ?_
      have := natDegree_dickson_le n
      omega

variable [Nontrivial R]

theorem monic_dickson_and_natDegree : ∀ n : ℕ, n ≠ 0 →
    (dickson k a n).Monic ∧ (dickson k a n).natDegree = n
  | 0, h => absurd rfl h
  | 1, _ => by rw [dickson_one]; exact ⟨monic_X, natDegree_X⟩
  | n + 2, _ => by
    obtain ⟨hm, hd⟩ := monic_dickson_and_natDegree (n + 1) n.succ_ne_zero
    have hX : (X * dickson k a (n + 1)).Monic := monic_X.mul hm
    have hXd : (X * dickson k a (n + 1)).natDegree = n + 2 := by
      rw [monic_X.natDegree_mul' hm.ne_zero, natDegree_X, hd]
      ring
    have hlt : (C a * dickson k a n).natDegree < (X * dickson k a (n + 1)).natDegree := by
      rw [hXd]
      exact (natDegree_C_mul_le _ _).trans_lt (by have := natDegree_dickson_le k a n; omega)
    refine ⟨?_, ?_⟩
    · rw [dickson_add_two]
      exact hX.sub_of_left (degree_lt_degree hlt)
    · rw [dickson_add_two, natDegree_sub_eq_left_of_natDegree_lt hlt, hXd]

/-- `dickson k a n` is monic for `n ≠ 0`. -/
theorem monic_dickson {n : ℕ} (hn : n ≠ 0) : (dickson k a n).Monic :=
  (monic_dickson_and_natDegree k a n hn).1

/-- `dickson k a n` has degree `n` for `n ≠ 0`. -/
theorem natDegree_dickson {n : ℕ} (hn : n ≠ 0) : (dickson k a n).natDegree = n :=
  (monic_dickson_and_natDegree k a n hn).2

end Degree

section ComplexRoots

open ComplexConjugate

/-- Every complex root of `dickson 2 (-1) n` is purely imaginary: it is `α - α⁻¹` for a root of
unity `α`, and `α⁻¹ = conj α`. -/
theorem conj_eq_neg_of_aeval_dickson_two_neg_one {x : ℂ} {n : ℕ}
    (hx : aeval x (dickson 2 (-1 : ℤ) n) = 0) : conj x = -x := by
  have hx' : (dickson 2 (-1 : ℂ) n).eval x = 0 := by
    rw [aeval_def, eval₂_eq_eval_map, map_dickson] at hx
    simpa using hx
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [dickson_zero] at hx'; norm_num at hx'
  obtain ⟨α, hα⟩ : ∃ α : ℂ, α ^ 2 - x * α + (-1 : ℂ) = 0 := by
    obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (C (1 : ℂ) * X ^ 2 + C (-x) * X + C (-1 : ℂ))
      (by rw [degree_quadratic one_ne_zero]; norm_num)
    refine ⟨α, ?_⟩
    simp only [IsRoot, eval_add, eval_mul, eval_pow, eval_C, eval_X] at hα
    linear_combination hα
  have hα0 : α ≠ 0 := char_ne_zero hα (by norm_num)
  have hβ : x - α = -α⁻¹ := by
    have h := char_prod hα
    field_simp
    linear_combination h
  have hB := dickson_two_eval (char_sum x α) (char_prod hα) n
  rw [hx', mul_zero, hβ] at hB
  have hαn : α ^ (n + 1) ≠ 0 := pow_ne_zero _ hα0
  have h1 : α ^ (n + 1) = (-1) ^ (n + 1) * (α ^ (n + 1))⁻¹ := by
    rw [← inv_pow, ← neg_pow]
    linear_combination -hB
  have h2 : (α ^ (n + 1)) ^ 2 = (-1) ^ (n + 1) := by
    rw [sq]
    nth_rewrite 1 [h1]
    exact inv_mul_cancel_right₀ hαn _
  have hpow : α ^ (4 * (n + 1)) = 1 := by
    rw [show 4 * (n + 1) = (n + 1) * 2 * 2 by ring, pow_mul, pow_mul, h2, ← pow_mul, mul_comm,
      pow_mul]
    simp
  have hnorm : ‖α‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hpow (by positivity)
  have hinv : α⁻¹ = conj α := Complex.inv_eq_conj hnorm
  have hxα : x = α - α⁻¹ := by
    have h := char_sum x α
    rw [hβ] at h
    rw [← h]; ring
  rw [hxα, map_sub, hinv, Complex.conj_conj]
  ring

end ComplexRoots

end Polynomial

/-! ### The degree of `ℚ(ζ + c ζ⁻¹)` -/

namespace IsPrimitiveRoot

section Cyclotomic

variable {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m] {ζ : K}
  [IsCyclotomicExtension {m} ℚ K] (hζ : IsPrimitiveRoot ζ m)

include hζ

/-- `ζ` is a root of `Y ^ 2 - u Y + c` for `u = ζ + c ζ⁻¹`, so `[ℚ(ζ) : ℚ(u)] ≤ 2`. -/
theorem finrank_adjoin_add_int_mul_inv_le_two (c : ℤ) :
    finrank ℚ⟮ζ + (c : K) * ζ⁻¹⟯ K ≤ 2 := by
  set F : IntermediateField ℚ K := ℚ⟮ζ + (c : K) * ζ⁻¹⟯ with hF
  have htop : F⟮ζ⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ IntermediateField.adjoin ℚ ({ζ} : Set K) := by
      rw [IntermediateField.adjoin_eq_top_of_algebra ℚ _
        (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ)]
      exact IntermediateField.mem_top
    have hle : IntermediateField.adjoin ℚ ({ζ} : Set K) ≤ (F⟮ζ⟯).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (show ζ ∈ (F⟮ζ⟯).restrictScalars ℚ from IntermediateField.mem_adjoin_simple_self F ζ))
    exact (show x ∈ (F⟮ζ⟯).restrictScalars ℚ from hle hx)
  have hintQ : IsIntegral ℚ ζ := (hζ.isIntegral (NeZero.pos m)).tower_top
  have hint : IsIntegral F ζ := hintQ.tower_top
  have hfin : finrank F K = (minpoly F ζ).natDegree := by
    rw [← IntermediateField.adjoin.finrank hint, htop, IntermediateField.finrank_top']
  rw [hfin]
  set u : F := ⟨ζ + (c : K) * ζ⁻¹, IntermediateField.mem_adjoin_simple_self ℚ _⟩ with hu
  have hroot : aeval ζ (C (1 : F) * X ^ 2 + C (-u) * X + C ((c : ℚ) : F)) = 0 := by
    simp only [map_add, map_mul, aeval_C, aeval_X, map_pow, map_neg, map_one]
    have hu' : (algebraMap F K) u = ζ + (c : K) * ζ⁻¹ := rfl
    have hc : (algebraMap F K) ((c : ℚ) : F) = (c : K) := by
      rw [IntermediateField.algebraMap_apply]; push_cast; rfl
    rw [hu', hc]
    linear_combination -(hζ.mul_add_int_mul_inv c)
  have hdeg : degree (C (1 : F) * X ^ 2 + C (-u) * X + C ((c : ℚ) : F)) = 2 :=
    degree_quadratic one_ne_zero
  have hp0 : C (1 : F) * X ^ 2 + C (-u) * X + C ((c : ℚ) : F) ≠ 0 := by
    intro h; rw [h, degree_zero] at hdeg; exact absurd hdeg (by decide)
  have h2 : degree (minpoly F ζ) ≤ 2 :=
    (minpoly.degree_le_of_ne_zero F ζ hp0 hroot).trans hdeg.le
  exact natDegree_le_of_degree_le h2

/-- **The degree of a proper subfield `ℚ(ζ + c ζ⁻¹)`**: it is `φ(m) / 2`. -/
theorem two_mul_finrank_adjoin_add_int_mul_inv (c : ℤ) (hne : ℚ⟮ζ + (c : K) * ζ⁻¹⟯ ≠ ⊤) :
    2 * finrank ℚ ℚ⟮ζ + (c : K) * ζ⁻¹⟯ = m.totient := by
  set F : IntermediateField ℚ K := ℚ⟮ζ + (c : K) * ζ⁻¹⟯ with hF
  have hK : finrank ℚ K = m.totient :=
    IsCyclotomicExtension.finrank (n := m) K (cyclotomic.irreducible_rat (NeZero.pos m))
  have htower : finrank ℚ F * finrank F K = finrank ℚ K := Module.finrank_mul_finrank ℚ F K
  have hle : finrank F K ≤ 2 := hζ.finrank_adjoin_add_int_mul_inv_le_two c
  have h1 : finrank F K ≠ 1 := fun h => hne (IntermediateField.finrank_eq_one_iff_eq_top.mp h)
  have h0 : finrank F K ≠ 0 := by
    intro h
    rw [h, mul_zero, hK] at htower
    have := Nat.totient_pos.mpr (NeZero.pos m)
    omega
  have h2 : finrank F K = 2 := by omega
  rw [h2, hK] at htower
  omega

/-- **The degree of `ℚ(ζ - ζ⁻¹)`.**  For `4 ∣ m` and `m > 4`, `[ℚ(ζ - ζ⁻¹) : ℚ] = φ(m) / 2`. -/
theorem two_mul_finrank_adjoin_sub_inv (h4 : 4 ∣ m) (hm : 4 < m) :
    2 * finrank ℚ ℚ⟮ζ - ζ⁻¹⟯ = m.totient := by
  have hcast : ζ + ((-1 : ℤ) : K) * ζ⁻¹ = ζ - ζ⁻¹ := by push_cast; ring
  have h := hζ.two_mul_finrank_adjoin_add_int_mul_inv (-1) (hζ.adjoin_sub_inv_ne_top h4 hm)
  rwa [hcast] at h

/-- **The degree of the maximal real subfield.**  For `m > 2`, `[ℚ(ζ + ζ⁻¹) : ℚ] = φ(m) / 2`. -/
theorem two_mul_finrank_adjoin_add_inv (hm : 2 < m) :
    2 * finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ = m.totient := by
  have hcast : ζ + ((1 : ℤ) : K) * ζ⁻¹ = ζ + ζ⁻¹ := by push_cast; ring
  have h := hζ.two_mul_finrank_adjoin_add_int_mul_inv 1 (hζ.adjoin_add_inv_ne_top hm)
  rwa [hcast] at h

/-- The minimal polynomial of `ζ - ζ⁻¹` over `ℚ` has degree `φ(m) / 2`. -/
theorem two_mul_natDegree_minpoly_sub_inv' (h4 : 4 ∣ m) (hm : 4 < m) :
    2 * (minpoly ℚ (ζ - ζ⁻¹)).natDegree = m.totient := by
  have hint : IsIntegral ℚ (ζ - ζ⁻¹) :=
    ((hζ.isIntegral (NeZero.pos m)).sub (hζ.inv.isIntegral (NeZero.pos m))).tower_top
  rw [← IntermediateField.adjoin.finrank hint]
  exact hζ.two_mul_finrank_adjoin_sub_inv h4 hm

/-- The minimal polynomial of `ζ + ζ⁻¹` over `ℚ` has degree `φ(m) / 2`. -/
theorem two_mul_natDegree_minpoly_add_inv' (hm : 2 < m) :
    2 * (minpoly ℚ (ζ + ζ⁻¹)).natDegree = m.totient := by
  have hint : IsIntegral ℚ (ζ + ζ⁻¹) :=
    ((hζ.isIntegral (NeZero.pos m)).add (hζ.inv.isIntegral (NeZero.pos m))).tower_top
  rw [← IntermediateField.adjoin.finrank hint]
  exact hζ.two_mul_finrank_adjoin_add_inv hm

/-- Any two primitive `m`-th roots of unity are conjugate under `Gal(K/ℚ)`. -/
theorem exists_algEquiv_apply_eq {β : K} (hβ : IsPrimitiveRoot β m) :
    ∃ σ : K ≃ₐ[ℚ] K, σ ζ = β := by
  have hirr := cyclotomic.irreducible_rat (n := m) (NeZero.pos m)
  have hmin : minpoly ℚ ζ = minpoly ℚ β := by
    rw [← hζ.minpoly_eq_cyclotomic_of_irreducible hirr,
      ← hβ.minpoly_eq_cyclotomic_of_irreducible hirr]
  have hgen : minpoly ℚ (hζ.powerBasis ℚ).gen = minpoly ℚ (hβ.powerBasis ℚ).gen := by
    rw [hζ.powerBasis_gen ℚ, hβ.powerBasis_gen ℚ, hmin]
  refine ⟨(hζ.powerBasis ℚ).equivOfMinpoly (hβ.powerBasis ℚ) hgen, ?_⟩
  have h := (hζ.powerBasis ℚ).equivOfMinpoly_gen (hβ.powerBasis ℚ) hgen
  rwa [hζ.powerBasis_gen ℚ, hβ.powerBasis_gen ℚ] at h

omit [CharZero K] [IsCyclotomicExtension {m} ℚ K] in
/-- For `m` even, `ζ ^ (m / 2) = -1`. -/
theorem pow_div_two_eq_neg_one (h2 : 2 ∣ m) : ζ ^ (m / 2) = -1 := by
  have hm0 := NeZero.pos m
  have hsq : ζ ^ (m / 2) * ζ ^ (m / 2) = 1 := by
    rw [← pow_add, ← two_mul, Nat.mul_div_cancel' h2]; exact hζ.pow_eq_one
  rcases mul_self_eq_one_iff.mp hsq with h | h
  · exact absurd h (hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  · exact h

omit [CharZero K] [IsCyclotomicExtension {m} ℚ K] in
/-- `ζ ^ a = ζ ^ b` if and only if `a ≡ b [MOD m]`. -/
theorem pow_eq_pow_iff_modEq' (a b : ℕ) : ζ ^ a = ζ ^ b ↔ a ≡ b [MOD m] := by
  have hz : ζ ≠ 0 := hζ.ne_zero'
  rw [Nat.modEq_iff_dvd, ← hζ.zpow_eq_one_iff_dvd, zpow_sub₀ hz, zpow_natCast, zpow_natCast,
    div_eq_one_iff_eq (pow_ne_zero _ hz)]
  exact eq_comm

omit [CharZero K] [IsCyclotomicExtension {m} ℚ K] in
/-- For `4 ∣ m`, `m > 4`, `ζ - ζ⁻¹` is a root of the Fibonacci polynomial `F_{m/2}`. -/
theorem aeval_dickson_two_neg_one_half_sub_inv (h4 : 4 ∣ m) (hm : 4 < m) :
    aeval (ζ - ζ⁻¹) (dickson 2 (-1 : ℤ) (m / 2 - 1)) = 0 := by
  have hz : ζ ≠ 0 := hζ.ne_zero'
  have hs : ζ + (-ζ⁻¹) = ζ - ζ⁻¹ := by ring
  have hp : ζ * (-ζ⁻¹) = (-1 : K) := by rw [mul_neg, mul_inv_cancel₀ hz]
  have hB := dickson_two_eval hs hp (m / 2 - 1)
  have hhalf : ζ ^ (m / 2) = -1 := hζ.pow_div_two_eq_neg_one (dvd_trans ⟨2, by norm_num⟩ h4)
  have heven : Even (m / 2) := by obtain ⟨k, hk⟩ := h4; exact ⟨k, by omega⟩
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m / 2), heven.neg_pow, inv_pow, hhalf] at hB
  norm_num at hB
  have hne : ζ + ζ⁻¹ ≠ 0 := by
    intro h
    have h2 : ζ ^ 2 = -1 := by
      have := congrArg (· * ζ) h
      simp only [add_mul, inv_mul_cancel₀ hz, zero_mul] at this
      linear_combination this
    have h4' : ζ ^ 4 = 1 := by rw [show 4 = 2 * 2 by norm_num, pow_mul, h2]; norm_num
    have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one 4 h4')
    omega
  rw [aeval_def, eval₂_eq_eval_map, map_dickson]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_one]
  rcases hB with h | h
  · exact absurd h hne
  · exact h

omit [IsCyclotomicExtension {m} ℚ K] in
/-- **`ℚ(ζ - ζ⁻¹)` is totally complex** for `4 ∣ m`, `m > 4`: every embedding into `ℂ` sends
`ζ - ζ⁻¹` to a purely imaginary nonzero number. -/
theorem isTotallyComplex_adjoin_sub_inv (h4 : 4 ∣ m) (hm : 4 < m) :
    NumberField.IsTotallyComplex ℚ⟮ζ - ζ⁻¹⟯ := by
  have hz : ζ ≠ 0 := hζ.ne_zero'
  refine ⟨fun w => ?_⟩
  rw [NumberField.InfinitePlace.isComplex_iff]
  intro hreal
  set η : ℚ⟮ζ - ζ⁻¹⟯ := AdjoinSimple.gen ℚ (ζ - ζ⁻¹) with hη
  have hη0 : η ≠ 0 := by
    intro h
    have h' := congrArg (algebraMap ℚ⟮ζ - ζ⁻¹⟯ K) h
    rw [hη, AdjoinSimple.algebraMap_gen, map_zero, sub_eq_zero] at h'
    have h2 : ζ ^ 2 = 1 := by
      rw [sq]; nth_rewrite 2 [h']; exact mul_inv_cancel₀ hz
    have := Nat.le_of_dvd (by norm_num) (hζ.dvd_of_pow_eq_one 2 h2)
    omega
  have hroot : aeval η (dickson 2 (-1 : ℤ) (m / 2 - 1)) = 0 := by
    apply (algebraMap ℚ⟮ζ - ζ⁻¹⟯ K).injective
    rw [← aeval_algebraMap_apply, hη, AdjoinSimple.algebraMap_gen, map_zero]
    exact hζ.aeval_dickson_two_neg_one_half_sub_inv h4 hm
  set φ := w.embedding with hφ
  have hφη : aeval (φ η) (dickson 2 (-1 : ℤ) (m / 2 - 1)) = 0 := by
    rw [show φ η = φ.toIntAlgHom η from rfl, aeval_algHom_apply, hroot, map_zero]
  have hconj := Polynomial.conj_eq_neg_of_aeval_dickson_two_neg_one hφη
  have h := congrArg (fun ψ : ℚ⟮ζ - ζ⁻¹⟯ →+* ℂ => ψ η)
    (NumberField.ComplexEmbedding.isReal_iff.mp hreal)
  simp only [NumberField.ComplexEmbedding.conjugate_coe_eq] at h
  rw [hconj] at h
  have h2 : (2 : ℂ) * φ η = 0 := by linear_combination -h
  have h3 : φ η = 0 := by simpa using h2
  exact hη0 (φ.injective (by rw [h3, map_zero]))

/-- **`ℚ(ζ - ζ⁻¹)` is a CM field** for `4 ∣ m`, `m > 4`: it is totally complex and abelian
over `ℚ`. -/
theorem isCMField_adjoin_sub_inv (h4 : 4 ∣ m) (hm : 4 < m) :
    NumberField.IsCMField ℚ⟮ζ - ζ⁻¹⟯ := by
  haveI : NumberField K := IsCyclotomicExtension.numberField {m} ℚ K
  haveI : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {m} ℚ K
  haveI : IsAbelianGalois ℚ ℚ⟮ζ - ζ⁻¹⟯ := IsAbelianGalois.tower_bot ℚ ℚ⟮ζ - ζ⁻¹⟯ K
  haveI := hζ.isTotallyComplex_adjoin_sub_inv h4 hm
  exact NumberField.IsCMField.of_isAbelianGalois ℚ⟮ζ - ζ⁻¹⟯

end Cyclotomic

section Ambient

variable {L : Type*} [Field L] [CharZero L] {m : ℕ} [NeZero m] {α : L}

omit [NeZero m] in
/-- The generator of `ℚ(α)` is a primitive root (the version in `RootOfUnity.lean` is private). -/
theorem gen_isPrimitiveRoot' (hα : IsPrimitiveRoot α m) :
    IsPrimitiveRoot (AdjoinSimple.gen ℚ α) m :=
  IsPrimitiveRoot.coe_submonoidClass_iff.mp hα

/-- **The degree of `ℚ(α - α⁻¹)`**, in an arbitrary ambient field: for `α` a primitive `m`-th
root of unity with `4 ∣ m` and `m > 4`, `2 · deg (minpoly ℚ (α - α⁻¹)) = φ(m)`. -/
theorem two_mul_natDegree_minpoly_sub_inv (hα : IsPrimitiveRoot α m) (h4 : 4 ∣ m) (hm : 4 < m) :
    2 * (minpoly ℚ (α - α⁻¹)).natDegree = m.totient := by
  have hcyc := hα.isCyclotomicExtension_adjoin_simple
  have hζ : IsPrimitiveRoot (AdjoinSimple.gen ℚ α) m := hα.gen_isPrimitiveRoot'
  have hval : (algebraMap ℚ⟮α⟯ L) (AdjoinSimple.gen ℚ α - (AdjoinSimple.gen ℚ α)⁻¹)
      = α - α⁻¹ := by
    rw [map_sub, map_inv₀, AdjoinSimple.algebraMap_gen]
  rw [← hval, minpoly.algebraMap_eq (algebraMap ℚ⟮α⟯ L).injective]
  exact hζ.two_mul_natDegree_minpoly_sub_inv' h4 hm

/-- **The degree of `ℚ(α + α⁻¹)`**, in an arbitrary ambient field: for `α` a primitive `m`-th
root of unity with `m > 2`, `2 · deg (minpoly ℚ (α + α⁻¹)) = φ(m)`. -/
theorem two_mul_natDegree_minpoly_add_inv (hα : IsPrimitiveRoot α m) (hm : 2 < m) :
    2 * (minpoly ℚ (α + α⁻¹)).natDegree = m.totient := by
  have hcyc := hα.isCyclotomicExtension_adjoin_simple
  have hζ : IsPrimitiveRoot (AdjoinSimple.gen ℚ α) m := hα.gen_isPrimitiveRoot'
  have hval : (algebraMap ℚ⟮α⟯ L) (AdjoinSimple.gen ℚ α + (AdjoinSimple.gen ℚ α)⁻¹)
      = α + α⁻¹ := by
    rw [map_add, map_inv₀, AdjoinSimple.algebraMap_gen]
  rw [← hval, minpoly.algebraMap_eq (algebraMap ℚ⟮α⟯ L).injective]
  exact hζ.two_mul_natDegree_minpoly_add_inv' hm

end Ambient

/-! ### The CM fields `ℚ(i (ζₙ + ζₙ⁻¹))`, `n` odd (Corollary 5.1) -/

section CMField

variable {L : Type*} [Field L] [CharZero L] {n : ℕ} {ζ i : L}

omit [CharZero L] in
theorem sq_eq_neg_one_of_four (hi : IsPrimitiveRoot i 4) : i ^ 2 = -1 := by
  have h4 : i ^ 2 * i ^ 2 = 1 := by
    rw [← pow_add]; exact hi.pow_eq_one
  rcases mul_self_eq_one_iff.mp h4 with h | h
  · exact absurd h (hi.pow_ne_one_of_pos_of_lt two_ne_zero (by norm_num))
  · exact h

omit [CharZero L] in
theorem inv_eq_neg_of_four (hi : IsPrimitiveRoot i 4) : i⁻¹ = -i :=
  inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, sq_eq_neg_one_of_four hi, neg_neg])

omit [Field L] [CharZero L] in
theorem _root_.Nat.coprime_four_of_odd {n : ℕ} (hn : Odd n) : Nat.Coprime 4 n := by
  have h2 : Nat.Coprime 2 n :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr
      (by rw [← even_iff_two_dvd]; exact Nat.not_even_iff_odd.mpr hn)
  simpa using h2.pow_left 2

omit [CharZero L] in
/-- `i ζ` is a primitive `4n`-th root of unity when `n` is odd. -/
theorem mul_four_isPrimitiveRoot (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n)
    (hn : Odd n) : IsPrimitiveRoot (i * ζ) (4 * n) := by
  have hco : Nat.Coprime (orderOf i) (orderOf ζ) := by
    rw [← hi.eq_orderOf, ← hζ.eq_orderOf]
    exact Nat.coprime_four_of_odd hn
  have h := (Commute.all i ζ).orderOf_mul_eq_mul_orderOf_of_coprime hco
  rw [← hi.eq_orderOf, ← hζ.eq_orderOf] at h
  rw [← h]
  exact IsPrimitiveRoot.orderOf (i * ζ)

theorem mul_sub_inv_eq (hi : IsPrimitiveRoot i 4) :
    i * ζ - (i * ζ)⁻¹ = i * (ζ + ζ⁻¹) := by
  rw [mul_inv, inv_eq_neg_of_four hi]; ring

/-- `θ = i (ζ + ζ⁻¹)` is a root of the Fibonacci polynomial `Fₙ = dickson 2 (-1) (n - 1)`,
for `n` odd, `n > 1`. -/
theorem aeval_dickson_two_neg_one_mul_add_inv (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n)
    (hn : Odd n) (hn1 : 1 < n) :
    aeval (i * (ζ + ζ⁻¹)) (dickson 2 (-1 : ℤ) (n - 1)) = 0 := by
  have hn0 : n ≠ 0 := by omega
  have hz : ζ ≠ 0 := hζ.ne_zero hn0
  have hi0 : i ≠ 0 := hi.ne_zero (by norm_num)
  have hα0 : i * ζ ≠ 0 := mul_ne_zero hi0 hz
  have hs : i * ζ + (-(i * ζ)⁻¹) = i * (ζ + ζ⁻¹) := by
    rw [← mul_sub_inv_eq hi]; ring
  have hp : i * ζ * (-(i * ζ)⁻¹) = (-1 : L) := by rw [mul_neg, mul_inv_cancel₀ hα0]
  have hi2n : (i ^ n) ^ 2 = -1 := by
    rw [← pow_mul, mul_comm, pow_mul, sq_eq_neg_one_of_four hi, hn.neg_one_pow]
  have hinv : (i ^ n)⁻¹ = -(i ^ n) :=
    inv_eq_of_mul_eq_one_right (by rw [mul_neg, ← sq, hi2n, neg_neg])
  have hαn : (i * ζ) ^ n = i ^ n := by rw [mul_pow, hζ.pow_eq_one, mul_one]
  have hβn : (-(i * ζ)⁻¹) ^ n = i ^ n := by
    rw [hn.neg_pow, inv_pow, hαn, hinv, neg_neg]
  have hB := dickson_two_eval hs hp (n - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n), hαn, hβn, sub_self] at hB
  have hαβ : i * ζ - (-(i * ζ)⁻¹) ≠ 0 := by
    intro h
    have h' : i * ζ + (i * ζ)⁻¹ = 0 := by rwa [sub_neg_eq_add] at h
    have h1 : (i * ζ) ^ 2 = -1 := by
      have := congrArg (· * (i * ζ)) h'
      simp only [add_mul, inv_mul_cancel₀ hα0, zero_mul] at this
      linear_combination this
    have h2 : ζ ^ 2 = 1 := by
      rw [mul_pow, sq_eq_neg_one_of_four hi] at h1
      linear_combination -h1
    exact hζ.pow_ne_one_of_pos_of_lt two_ne_zero (by have := Nat.odd_iff.mp hn; omega) h2
  rw [aeval_def, eval₂_eq_eval_map, map_dickson]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_one]
  exact (mul_eq_zero.mp hB).resolve_left hαβ

omit [CharZero L] in
/-- `θ = i (ζ + ζ⁻¹)` is an algebraic integer. -/
theorem isIntegral_mul_add_inv (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n) (hn0 : 0 < n) :
    IsIntegral ℤ (i * (ζ + ζ⁻¹)) :=
  (hi.isIntegral (by norm_num)).mul ((hζ.isIntegral hn0).add (hζ.inv.isIntegral hn0))

/-- **Corollary 5.1 (ring of integers).**  For `n` odd, `n > 1`, the ring of integers of
`ℚ(i (ζₙ + ζₙ⁻¹))` is `ℤ[i (ζₙ + ζₙ⁻¹)]`. -/
theorem mem_adjoin_int_mul_add_inv (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n)
    (hn : Odd n) (hn1 : 1 < n) {x : L} (hx : IsIntegral ℤ x) (hxmem : x ∈ ℚ⟮i * (ζ + ζ⁻¹)⟯) :
    x ∈ Algebra.adjoin ℤ ({i * (ζ + ζ⁻¹)} : Set L) := by
  have hα := mul_four_isPrimitiveRoot hi hζ hn
  haveI : NeZero (4 * n) := ⟨by omega⟩
  rw [← mul_sub_inv_eq hi] at hxmem ⊢
  exact hα.mem_adjoin_int_sub_inv (dvd_mul_right 4 n) (by omega) hx hxmem

/-- Corollary 5.1, packaged as in `Fibonacci.lean`. -/
theorem monogenic_mul_add_inv (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n)
    (hn : Odd n) (hn1 : 1 < n) :
    IsIntegral ℤ (i * (ζ + ζ⁻¹)) ∧ ∀ y ∈ ℚ⟮i * (ζ + ζ⁻¹)⟯, IsIntegral ℤ y →
      y ∈ Algebra.adjoin ℤ ({i * (ζ + ζ⁻¹)} : Set L) :=
  ⟨isIntegral_mul_add_inv hi hζ (by omega), fun _ hymem hy =>
    mem_adjoin_int_mul_add_inv hi hζ hn hn1 hy hymem⟩

/-- `[ℚ(i (ζₙ + ζₙ⁻¹)) : ℚ] = φ(4n) / 2 = φ(n)` for `n` odd, `n > 1`. -/
theorem two_mul_natDegree_minpoly_mul_add_inv (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n)
    (hn : Odd n) (hn1 : 1 < n) :
    2 * (minpoly ℚ (i * (ζ + ζ⁻¹))).natDegree = (4 * n).totient := by
  have hα := mul_four_isPrimitiveRoot hi hζ hn
  haveI : NeZero (4 * n) := ⟨by omega⟩
  rw [← mul_sub_inv_eq hi]
  exact hα.two_mul_natDegree_minpoly_sub_inv (dvd_mul_right 4 n) (by omega)

/-- `[ℚ(i (ζₙ + ζₙ⁻¹)) : ℚ] = φ(n)` for `n` odd, `n > 1`. -/
theorem finrank_adjoin_mul_add_inv (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n)
    (hn : Odd n) (hn1 : 1 < n) : finrank ℚ ℚ⟮i * (ζ + ζ⁻¹)⟯ = n.totient := by
  have hint : IsIntegral ℚ (i * (ζ + ζ⁻¹)) := (isIntegral_mul_add_inv hi hζ (by omega)).tower_top
  rw [IntermediateField.adjoin.finrank hint]
  have h := two_mul_natDegree_minpoly_mul_add_inv hi hζ hn hn1
  rw [Nat.totient_mul (Nat.coprime_four_of_odd hn), show Nat.totient 4 = 2 by decide] at h
  exact Nat.eq_of_mul_eq_mul_left two_pos h

/-- **Corollary 5.1 (the field).**  For `n` odd, `n > 1`, `ℚ(i (ζₙ + ζₙ⁻¹)) = ℚ(i, ζₙ + ζₙ⁻¹)`,
the compositum of `ℚ(i)` with the maximal real subfield of `ℚ(ζₙ)`. -/
theorem adjoin_mul_add_inv_eq (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ n)
    (hn : Odd n) (hn1 : 1 < n) : ℚ⟮i * (ζ + ζ⁻¹)⟯ = ℚ⟮i, ζ + ζ⁻¹⟯ := by
  have hn0 : 0 < n := by omega
  have hn2 : 2 < n := by have := Nat.odd_iff.mp hn; omega
  have hiint : IsIntegral ℚ i := (hi.isIntegral (by norm_num)).tower_top
  have hvint : IsIntegral ℚ (ζ + ζ⁻¹) :=
    ((hζ.isIntegral hn0).add (hζ.inv.isIntegral hn0)).tower_top
  haveI : FiniteDimensional ℚ ℚ⟮i⟯ := IntermediateField.adjoin.finiteDimensional hiint
  haveI : FiniteDimensional ℚ ℚ⟮ζ + ζ⁻¹⟯ := IntermediateField.adjoin.finiteDimensional hvint
  have hsup : ℚ⟮i, ζ + ζ⁻¹⟯ = ℚ⟮i⟯ ⊔ ℚ⟮ζ + ζ⁻¹⟯ := by
    rw [Set.insert_eq, IntermediateField.adjoin_union]
  have hle : ℚ⟮i * (ζ + ζ⁻¹)⟯ ≤ ℚ⟮i, ζ + ζ⁻¹⟯ := by
    rw [adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _))
      (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  have h1 : finrank ℚ ℚ⟮i⟯ ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hiint]
    have hroot : aeval i (X ^ 2 + C (1 : ℚ)) = 0 := by
      simp [sq_eq_neg_one_of_four hi]
    have hdeg : degree (X ^ 2 + C (1 : ℚ)) = 2 := degree_X_pow_add_C (by norm_num) 1
    have hp0 : (X ^ 2 + C (1 : ℚ)) ≠ 0 := by
      intro h; rw [h, degree_zero] at hdeg; exact absurd hdeg (by decide)
    exact natDegree_le_of_degree_le ((minpoly.degree_le_of_ne_zero ℚ i hp0 hroot).trans hdeg.le)
  haveI : NeZero n := ⟨by omega⟩
  have h2 : 2 * finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ = n.totient := by
    rw [IntermediateField.adjoin.finrank hvint]
    exact hζ.two_mul_natDegree_minpoly_add_inv hn2
  have hθ : finrank ℚ ℚ⟮i * (ζ + ζ⁻¹)⟯ = n.totient := finrank_adjoin_mul_add_inv hi hζ hn hn1
  haveI : FiniteDimensional ℚ ℚ⟮i, ζ + ζ⁻¹⟯ := by rw [hsup]; infer_instance
  refine IntermediateField.eq_of_le_of_finrank_le hle ?_
  rw [hθ, hsup]
  calc finrank ℚ ↥(ℚ⟮i⟯ ⊔ ℚ⟮ζ + ζ⁻¹⟯) ≤ finrank ℚ ℚ⟮i⟯ * finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ :=
        IntermediateField.finrank_sup_le _ _
    _ ≤ 2 * finrank ℚ ℚ⟮ζ + ζ⁻¹⟯ := Nat.mul_le_mul_right _ h1
    _ = n.totient := h2

/-- **Corollary 5.1 (prime case).**  For `p` an odd prime, `F_p = dickson 2 (-1) (p - 1)` is
the minimal polynomial of `i (ζ_p + ζ_p⁻¹)` over `ℚ`. -/
theorem minpoly_mul_add_inv_eq_dickson {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hi : IsPrimitiveRoot i 4) (hζ : IsPrimitiveRoot ζ p) :
    minpoly ℚ (i * (ζ + ζ⁻¹)) = (dickson 2 (-1 : ℤ) (p - 1)).map (algebraMap ℤ ℚ) := by
  have hodd : Odd p := hp.eq_two_or_odd'.resolve_left hp2
  have hp1 : 1 < p := hp.one_lt
  have hθ : IsIntegral ℤ (i * (ζ + ζ⁻¹)) := isIntegral_mul_add_inv hi hζ (by omega)
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]; exact Int.cast_injective
  have hdeg : (minpoly ℚ (i * (ζ + ζ⁻¹))).natDegree = p - 1 := by
    have h := two_mul_natDegree_minpoly_mul_add_inv hi hζ hodd hp1
    rw [Nat.totient_mul (Nat.coprime_four_of_odd hodd), Nat.totient_prime hp,
      show Nat.totient 4 = 2 by decide] at h
    omega
  have hmonic : ((dickson 2 (-1 : ℤ) (p - 1)).map (algebraMap ℤ ℚ)).Monic :=
    (monic_dickson 2 (-1) (by omega)).map _
  have hdeg' : ((dickson 2 (-1 : ℤ) (p - 1)).map (algebraMap ℤ ℚ)).natDegree = p - 1 := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_dickson 2 (-1) (by omega)]
  have hdvd : minpoly ℚ (i * (ζ + ζ⁻¹)) ∣ (dickson 2 (-1 : ℤ) (p - 1)).map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ _ (by
      rw [aeval_map_algebraMap]
      exact aeval_dickson_two_neg_one_mul_add_inv hi hζ hodd hp1)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ.tower_top) hmonic hdvd
    (by rw [hdeg, hdeg'])).symm

end CMField

/-! ### The Lucas polynomials `L_{2^j}` (Corollary 5.3) -/

section TwoPower

variable {L : Type*} [Field L] [CharZero L] {j : ℕ} {α : L}

omit [CharZero L] in
theorem pow_two_pow_succ_eq_neg_one (hα : IsPrimitiveRoot α (2 ^ (j + 2))) :
    α ^ 2 ^ (j + 1) = -1 := by
  have h1 : α ^ 2 ^ (j + 1) * α ^ 2 ^ (j + 1) = 1 := by
    rw [← pow_add, ← two_mul, ← pow_succ']; exact hα.pow_eq_one
  rcases mul_self_eq_one_iff.mp h1 with h | h
  · exact absurd h (hα.pow_ne_one_of_pos_of_lt (by positivity)
      (Nat.pow_lt_pow_right (by norm_num) (by omega)))
  · exact h

/-- `α - α⁻¹` is a root of the Lucas polynomial `L_{2^j} = dickson 1 (-1) (2 ^ j)`, `j ≥ 1`. -/
theorem aeval_dickson_one_neg_one_sub_inv (hj : j ≠ 0) (hα : IsPrimitiveRoot α (2 ^ (j + 2))) :
    aeval (α - α⁻¹) (dickson 1 (-1 : ℤ) (2 ^ j)) = 0 := by
  have hα0 : α ≠ 0 := hα.ne_zero (by positivity)
  have hs : α + (-α⁻¹) = α - α⁻¹ := by ring
  have hp : α * (-α⁻¹) = (-1 : L) := by rw [mul_neg, mul_inv_cancel₀ hα0]
  have hB := dickson_one_eval hs hp (2 ^ j)
  have heven : Even (2 ^ j) := Nat.even_pow.mpr ⟨even_two, hj⟩
  rw [aeval_def, eval₂_eq_eval_map, map_dickson]
  simp only [algebraMap_int_eq, eq_intCast, Int.cast_neg, Int.cast_one]
  rw [hB, heven.neg_pow, inv_pow]
  have h2 : α ^ 2 ^ j * α ^ 2 ^ j = -1 := by
    rw [← pow_add, ← two_mul, ← pow_succ']; exact pow_two_pow_succ_eq_neg_one hα
  have hne : α ^ 2 ^ j ≠ 0 := pow_ne_zero _ hα0
  field_simp
  linear_combination h2

/-- **Corollary 5.3 (ring of integers).**  `ℤ[α - α⁻¹]` is the ring of integers of
`ℚ(α - α⁻¹)` for `α` a primitive `2 ^ (j + 2)`-th root of unity, `j ≥ 1`. -/
theorem mem_adjoin_int_sub_inv_two_pow (hj : j ≠ 0) (hα : IsPrimitiveRoot α (2 ^ (j + 2)))
    {x : L} (hx : IsIntegral ℤ x) (hxmem : x ∈ ℚ⟮α - α⁻¹⟯) :
    x ∈ Algebra.adjoin ℤ ({α - α⁻¹} : Set L) := by
  haveI : NeZero (2 ^ (j + 2)) := ⟨by positivity⟩
  have hlt : 4 < 2 ^ (j + 2) :=
    calc 4 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  exact hα.mem_adjoin_int_sub_inv ⟨2 ^ j, by ring⟩ hlt hx hxmem

/-- `[ℚ(α - α⁻¹) : ℚ] = 2 ^ j` for `α` a primitive `2 ^ (j + 2)`-th root of unity, `j ≥ 1`. -/
theorem natDegree_minpoly_sub_inv_two_pow (hj : j ≠ 0) (hα : IsPrimitiveRoot α (2 ^ (j + 2))) :
    (minpoly ℚ (α - α⁻¹)).natDegree = 2 ^ j := by
  haveI : NeZero (2 ^ (j + 2)) := ⟨by positivity⟩
  have hlt : 4 < 2 ^ (j + 2) :=
    calc 4 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h := hα.two_mul_natDegree_minpoly_sub_inv ⟨2 ^ j, by ring⟩ hlt
  rw [Nat.totient_prime_pow Nat.prime_two (by omega)] at h
  have h' : 2 ^ (j + 2 - 1) * (2 - 1) = 2 * 2 ^ j := by
    rw [show j + 2 - 1 = j + 1 by omega, pow_succ]; ring
  exact Nat.eq_of_mul_eq_mul_left two_pos (h.trans h')

/-- **Corollary 5.3 (minimal polynomial).**  `L_{2^j} = dickson 1 (-1) (2 ^ j)` is the minimal
polynomial of `α - α⁻¹` over `ℚ`, for `α` a primitive `2 ^ (j + 2)`-th root of unity, `j ≥ 1`. -/
theorem minpoly_sub_inv_two_pow (hj : j ≠ 0) (hα : IsPrimitiveRoot α (2 ^ (j + 2))) :
    minpoly ℚ (α - α⁻¹) = (dickson 1 (-1 : ℤ) (2 ^ j)).map (algebraMap ℤ ℚ) := by
  have hpos : 0 < 2 ^ (j + 2) := by positivity
  have hθ : IsIntegral ℤ (α - α⁻¹) := (hα.isIntegral hpos).sub (hα.inv.isIntegral hpos)
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]; exact Int.cast_injective
  have hne : 2 ^ j ≠ 0 := by positivity
  have hmonic : ((dickson 1 (-1 : ℤ) (2 ^ j)).map (algebraMap ℤ ℚ)).Monic :=
    (monic_dickson 1 (-1) hne).map _
  have hdeg' : ((dickson 1 (-1 : ℤ) (2 ^ j)).map (algebraMap ℤ ℚ)).natDegree = 2 ^ j := by
    rw [natDegree_map_eq_of_injective hinj, natDegree_dickson 1 (-1) hne]
  have hdvd : minpoly ℚ (α - α⁻¹) ∣ (dickson 1 (-1 : ℤ) (2 ^ j)).map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ _ (by
      rw [aeval_map_algebraMap]
      exact aeval_dickson_one_neg_one_sub_inv hj hα)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hθ.tower_top) hmonic hdvd
    (by rw [natDegree_minpoly_sub_inv_two_pow hj hα, hdeg'])).symm

omit [CharZero L] in
/-- The root `η = α - α⁻¹` of `L₄` for a primitive `16`-th root of unity `α`:
`η ^ 2 = -2 + s` where `s = α ^ 2 + α⁻² ` satisfies `s ^ 2 = 2`.  So `ℚ(η) = ℚ(√(-2 + √2))`. -/
theorem sq_sub_inv_sixteen (hα : IsPrimitiveRoot α 16) :
    (α - α⁻¹) ^ 2 = -2 + (α ^ 2 + (α ^ 2)⁻¹) ∧ (α ^ 2 + (α ^ 2)⁻¹) ^ 2 = 2 := by
  have hα0 : α ≠ 0 := hα.ne_zero (by norm_num)
  have h8 : α ^ 8 = -1 := by
    have := pow_two_pow_succ_eq_neg_one (j := 2) (by simpa using hα)
    simpa using this
  constructor
  · field_simp; ring
  · field_simp; linear_combination h8

omit [CharZero L] in
/-- The real twin: `(α + α⁻¹) ^ 2 = 2 + s` with `s ^ 2 = 2`, and `α + α⁻¹` is a root of the
Dickson polynomial `C₄ = dickson 1 1 4`, i.e. `2 cos (π/8)` is a root of `C₄` and `cos (π/8)`
of `T₄`. -/
theorem sq_add_inv_sixteen (hα : IsPrimitiveRoot α 16) :
    (α + α⁻¹) ^ 2 = 2 + (α ^ 2 + (α ^ 2)⁻¹) ∧ aeval (α + α⁻¹) (dickson 1 (1 : ℤ) 4) = 0 := by
  have hα0 : α ≠ 0 := hα.ne_zero (by norm_num)
  have h8 : α ^ 8 = -1 := by
    have := pow_two_pow_succ_eq_neg_one (j := 2) (by simpa using hα)
    simpa using this
  constructor
  · field_simp; ring
  · have hB := dickson_one_eval (rfl : α + α⁻¹ = α + α⁻¹) (mul_inv_cancel₀ hα0) 4
    rw [aeval_def, eval₂_eq_eval_map, map_dickson]
    simp only [algebraMap_int_eq, eq_intCast, Int.cast_one]
    rw [hB, inv_pow]
    field_simp
    linear_combination h8

end TwoPower

/-! ### The Galois group of `ℚ(ζ - ζ⁻¹)` for `m = 2 ^ (j + 2)` is cyclic (Corollary 5.3) -/

section Cyclic

/-- If `x - x⁻¹ = y - y⁻¹` then `x = y` or `x = -y⁻¹`. -/
theorem _root_.eq_or_eq_neg_inv_of_sub_inv_eq {K : Type*} [Field K] {x y : K} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x - x⁻¹ = y - y⁻¹) : x = y ∨ x = -y⁻¹ := by
  have hx' := mul_inv_cancel₀ hx
  have hy' := mul_inv_cancel₀ hy
  have h0 : (x - y) * (x * y + 1) = 0 := by
    linear_combination (x * y) * h + y * hx' - x * hy'
  rcases mul_eq_zero.mp h0 with h1 | h1
  · left; linear_combination h1
  · right
    have h2 : x * y = -1 := by linear_combination h1
    field_simp
    linear_combination h2

variable {K : Type*} [Field K] [CharZero K] {j : ℕ} {ζ : K}
  [IsCyclotomicExtension {2 ^ (j + 2)} ℚ K] (hζ : IsPrimitiveRoot ζ (2 ^ (j + 2)))

include hζ

/-- **Corollary 5.3 (Galois group).**  For `α` a primitive `2 ^ (j + 2)`-th root of unity,
`j ≥ 1`, the field `ℚ(α - α⁻¹)` is a cyclic extension of `ℚ` (of degree `2 ^ j`).  The Galois
group is generated by the restriction of `ζ ↦ ζ ^ 5`, whose order is computed from
`ZMod.orderOf_five`. -/
theorem isCyclic_gal_adjoin_sub_inv (hj : j ≠ 0) :
    IsCyclic (ℚ⟮ζ - ζ⁻¹⟯ ≃ₐ[ℚ] ℚ⟮ζ - ζ⁻¹⟯) := by
  haveI : NeZero (2 ^ (j + 2)) := ⟨by positivity⟩
  have hm4 : 4 ∣ 2 ^ (j + 2) := ⟨2 ^ j, by ring⟩
  have hm : 4 < 2 ^ (j + 2) :=
    calc 4 < 2 ^ 3 := by norm_num
      _ ≤ 2 ^ (j + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  haveI : NumberField K := IsCyclotomicExtension.numberField {2 ^ (j + 2)} ℚ K
  haveI : IsAbelianGalois ℚ K := IsCyclotomicExtension.isAbelianGalois {2 ^ (j + 2)} ℚ K
  have hz : ζ ≠ 0 := hζ.ne_zero'
  set E : IntermediateField ℚ K := ℚ⟮ζ - ζ⁻¹⟯ with hE
  haveI : IsAbelianGalois ℚ E := IsAbelianGalois.tower_bot ℚ E K
  haveI : IsGalois ℚ E := inferInstance
  haveI : Normal ℚ E := inferInstance
  have hu : ζ - ζ⁻¹ ∈ E := IntermediateField.mem_adjoin_simple_self ℚ _
  have hadj : Algebra.adjoin ℚ ({ζ} : Set K) = ⊤ :=
    IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
  -- the automorphism `σ : ζ ↦ ζ ^ 5`
  have h5 : Nat.Coprime 5 (2 ^ (j + 2)) := Nat.Coprime.pow_right _ (by norm_num)
  obtain ⟨σ, hσ⟩ := hζ.exists_algEquiv_apply_eq (hζ.pow_of_coprime 5 h5)
  have hσk : ∀ k : ℕ, (σ ^ k) ζ = ζ ^ (5 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, AlgEquiv.mul_apply, hσ, map_pow, ih, ← pow_mul, ← pow_succ]
  -- `-ζ⁻¹ = ζ ^ (2 ^ (j + 1) - 1)`
  have hhalf : ζ ^ (2 ^ (j + 1)) = -1 := by
    have := hζ.pow_div_two_eq_neg_one (dvd_trans ⟨2, by norm_num⟩ hm4)
    rwa [show 2 ^ (j + 2) / 2 = 2 ^ (j + 1) by rw [pow_succ, Nat.mul_div_cancel _ two_pos]] at this
  have hneg : -ζ⁻¹ = ζ ^ (2 ^ (j + 1) - 1) := by
    have h : ζ ^ (2 ^ (j + 1) - 1) * ζ = -ζ⁻¹ * ζ := by
      rw [pow_sub_one_mul (by positivity) ζ, hhalf, neg_mul, inv_mul_cancel₀ hz]
    exact (mul_right_cancel₀ hz h).symm
  -- `5 ^ k ≡ 1 [MOD 2 ^ (j + 2)] ↔ 2 ^ j ∣ k`
  have hmod : ∀ k : ℕ, 2 ^ j ∣ k ↔ 5 ^ k ≡ 1 [MOD 2 ^ (j + 2)] := by
    intro k
    rw [← ZMod.orderOf_five j, orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_eq_natCast_iff]
    simp
  set g : E ≃ₐ[ℚ] E := AlgEquiv.restrictNormalHom E σ with hg
  have key : ∀ k : ℕ, g ^ k = 1 ↔ 2 ^ j ∣ k := by
    intro k
    have hres : g ^ k = AlgEquiv.restrictNormal (σ ^ k) E := by rw [hg, ← map_pow]; rfl
    have hiff : g ^ k = 1 ↔ ∀ x ∈ E, (σ ^ k) x = x := by
      rw [hres]; exact AlgEquiv.restrictNormal_eq_one_iff E (σ ^ k)
    rw [hiff]
    constructor
    · intro h
      have hfix := h (ζ - ζ⁻¹) hu
      rw [map_sub, map_inv₀, hσk] at hfix
      rcases eq_or_eq_neg_inv_of_sub_inv_eq (pow_ne_zero _ hz) hz hfix with h1 | h1
      · have h1' : ζ ^ (5 ^ k) = ζ ^ 1 := by rwa [pow_one]
        rw [hζ.pow_eq_pow_iff_modEq'] at h1'
        exact (hmod k).mpr h1'
      · rw [hneg, hζ.pow_eq_pow_iff_modEq'] at h1
        have h1' : 5 ^ k % 4 = (2 ^ (j + 1) - 1) % 4 := Nat.ModEq.of_dvd hm4 h1
        have ha : 5 ^ k % 4 = 1 := by rw [Nat.pow_mod]; norm_num
        have hb : (2 ^ (j + 1) - 1) % 4 = 3 := by
          obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
          have : 2 ^ (j' + 1 + 1) = 4 * 2 ^ j' := by ring
          omega
        omega
    · intro hk
      have h1 : 5 ^ k ≡ 1 [MOD 2 ^ (j + 2)] := (hmod k).mp hk
      have hfixζ : (σ ^ k) ζ = ζ := by
        rw [hσk]
        have : ζ ^ (5 ^ k) = ζ ^ 1 := by
          rw [hζ.pow_eq_pow_iff_modEq']; exact h1
        rwa [pow_one] at this
      have hid : (σ ^ k).toAlgHom = AlgHom.id ℚ K :=
        AlgHom.ext_of_adjoin_eq_top hadj (by rintro x rfl; simpa using hfixζ)
      intro x _
      have := congrArg (fun f : K →ₐ[ℚ] K => f x) hid
      simpa using this
  have hcard : Nat.card (E ≃ₐ[ℚ] E) = 2 ^ j := by
    rw [IsGalois.card_aut_eq_finrank]
    have h := hζ.two_mul_finrank_adjoin_sub_inv hm4 hm
    rw [Nat.totient_prime_pow Nat.prime_two (by omega)] at h
    have h' : 2 ^ (j + 2 - 1) * (2 - 1) = 2 * 2 ^ j := by
      rw [show j + 2 - 1 = j + 1 by omega, pow_succ]; ring
    exact Nat.eq_of_mul_eq_mul_left two_pos (h.trans h')
  have horder : orderOf g = 2 ^ j := by
    rw [orderOf_eq_iff (by positivity)]
    refine ⟨(key _).mpr dvd_rfl, fun l hl hl0 h => ?_⟩
    exact absurd (Nat.le_of_dvd hl0 ((key l).mp h)) (not_le.mpr hl)
  exact isCyclic_of_orderOf_eq_card g (horder.trans hcard.symm)

end Cyclic

/-! ### The factor `X ^ 4 + 5 X ^ 2 + 5` of `F₁₀` (Example 5.7) -/

section Five

variable {L : Type*} [Field L] [CharZero L] {ζ : L} (hζ : IsPrimitiveRoot ζ 5)

include hζ

omit [CharZero L] in
theorem five_inv_eq : ζ⁻¹ = ζ ^ 4 :=
  inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hζ.pow_eq_one)

omit [CharZero L] in
theorem five_sum : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
  have h5 := hζ.pow_eq_one
  have h1 : ζ - 1 ≠ 0 := sub_ne_zero.mpr (hζ.ne_one (by norm_num))
  have : (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) = 0 := by linear_combination h5
  exact (mul_eq_zero.mp this).resolve_left h1

omit [CharZero L] in
/-- `ζ₅ = (-u ^ 2 + u - 3) / 2` where `u = ζ₅ - ζ₅⁻¹`. -/
theorem five_two_mul_eq : 2 * ζ = -(ζ - ζ⁻¹) ^ 2 + (ζ - ζ⁻¹) - 3 := by
  rw [hζ.five_inv_eq]
  linear_combination (ζ ^ 3 - 2) * hζ.pow_eq_one + hζ.five_sum

omit [CharZero L] in
/-- `ζ₅ - ζ₅⁻¹` is a root of `X ^ 4 + 5 X ^ 2 + 5`. -/
theorem five_aeval_sub_inv : aeval (ζ - ζ⁻¹) (X ^ 4 + 5 * X ^ 2 + 5 : ℤ[X]) = 0 := by
  simp only [map_add, map_mul, map_pow, aeval_X, map_ofNat]
  rw [hζ.five_inv_eq]
  linear_combination (ζ ^ 11 - 4 * ζ ^ 8 + ζ ^ 6 + 6 * ζ ^ 5 + ζ ^ 3 - 4 * ζ ^ 2 + ζ - 4) *
    hζ.pow_eq_one + hζ.five_sum

/-- `ζ₅ - ζ₅⁻¹` generates the whole field `ℚ(ζ₅)`: the hypothesis of Lemma 2.4 fails. -/
theorem five_adjoin_sub_inv_eq : ℚ⟮ζ - ζ⁻¹⟯ = ℚ⟮ζ⟯ := by
  refine le_antisymm (adjoin_simple_le_iff.mpr (sub_mem (mem_adjoin_simple_self ℚ ζ)
    (inv_mem (mem_adjoin_simple_self ℚ ζ)))) (adjoin_simple_le_iff.mpr ?_)
  have h := hζ.five_two_mul_eq
  have hζ' : ζ = (2 : ℚ)⁻¹ • (-(ζ - ζ⁻¹) ^ 2 + (ζ - ζ⁻¹) - 3) := by
    rw [← h, Rat.smul_def, Rat.cast_inv, Rat.cast_ofNat, inv_mul_cancel_left₀ two_ne_zero]
  have hmem : (2 : ℚ)⁻¹ • (-(ζ - ζ⁻¹) ^ 2 + (ζ - ζ⁻¹) - 3) ∈ ℚ⟮ζ - ζ⁻¹⟯ := by
    refine SMulMemClass.smul_mem _ (sub_mem (add_mem (neg_mem
      (pow_mem (mem_adjoin_simple_self ℚ _) 2)) (mem_adjoin_simple_self ℚ _)) ?_)
    simp
  rwa [← hζ'] at hmem

theorem five_finrank_adjoin : finrank ℚ ℚ⟮ζ⟯ = 4 := by
  haveI := hζ.isCyclotomicExtension_adjoin_simple
  rw [IsCyclotomicExtension.finrank (n := 5) ℚ⟮ζ⟯ (cyclotomic.irreducible_rat (by norm_num)),
    Nat.totient_prime Nat.prime_five]

theorem five_natDegree_minpoly_sub_inv : (minpoly ℚ (ζ - ζ⁻¹)).natDegree = 4 := by
  have hint : IsIntegral ℚ (ζ - ζ⁻¹) :=
    ((hζ.isIntegral (by norm_num)).sub (hζ.inv.isIntegral (by norm_num))).tower_top
  rw [← IntermediateField.adjoin.finrank hint, hζ.five_adjoin_sub_inv_eq, hζ.five_finrank_adjoin]

/-- `X ^ 4 + 5 X ^ 2 + 5` is the minimal polynomial of `ζ₅ - ζ₅⁻¹`. -/
theorem five_minpoly_sub_inv :
    minpoly ℚ (ζ - ζ⁻¹) = (X ^ 4 + 5 * X ^ 2 + 5 : ℤ[X]).map (algebraMap ℤ ℚ) := by
  have hu : IsIntegral ℤ (ζ - ζ⁻¹) :=
    (hζ.isIntegral (by norm_num)).sub (hζ.inv.isIntegral (by norm_num))
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]; exact Int.cast_injective
  have hmon : (X ^ 4 + 5 * X ^ 2 + 5 : ℤ[X]).Monic := by monicity!
  have hdeg : (X ^ 4 + 5 * X ^ 2 + 5 : ℤ[X]).natDegree = 4 := by compute_degree!
  have hdvd : minpoly ℚ (ζ - ζ⁻¹) ∣ (X ^ 4 + 5 * X ^ 2 + 5 : ℤ[X]).map (algebraMap ℤ ℚ) :=
    minpoly.dvd ℚ _ (by rw [aeval_map_algebraMap]; exact hζ.five_aeval_sub_inv)
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hu.tower_top) (hmon.map _) hdvd
    (by rw [natDegree_map_eq_of_injective hinj, hdeg, hζ.five_natDegree_minpoly_sub_inv])).symm

/-- **`X ^ 4 + 5 X ^ 2 + 5` is not monogenic**: `ζ₅` is an algebraic integer of `ℚ(ζ₅ - ζ₅⁻¹)`
which does not lie in `ℤ[ζ₅ - ζ₅⁻¹]` (indeed `ζ₅ = (-u ^ 2 + u - 3) / 2`). -/
theorem five_not_mem_adjoin_int_sub_inv : ζ ∉ Algebra.adjoin ℤ ({ζ - ζ⁻¹} : Set L) := by
  intro hmem
  have hu : IsIntegral ℤ (ζ - ζ⁻¹) :=
    (hζ.isIntegral (by norm_num)).sub (hζ.inv.isIntegral (by norm_num))
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]; exact Int.cast_injective
  have hdeg : (minpoly ℤ (ζ - ζ⁻¹)).natDegree = 4 := by
    rw [← natDegree_map_eq_of_injective hinj,
      ← minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hu,
      hζ.five_natDegree_minpoly_sub_inv]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨q, hq⟩ := hmem
  replace hq : aeval (ζ - ζ⁻¹) q = ζ := hq
  set r := q %ₘ minpoly ℤ (ζ - ζ⁻¹) with hr
  have hrv : aeval (ζ - ζ⁻¹) r = ζ := by
    rw [hr, aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _), hq]
  have hrd : r.natDegree < 4 :=
    hdeg ▸ natDegree_modByMonic_lt q (minpoly.monic hu)
      (by intro h; rw [h, natDegree_one] at hdeg; omega)
  have hs_val : aeval (ζ - ζ⁻¹) (C (2 : ℤ) * r + X ^ 2 - X + C 3) = 0 := by
    simp only [map_add, map_sub, map_mul, map_pow, aeval_X, eq_intCast, map_intCast, hrv]
    push_cast
    linear_combination hζ.five_two_mul_eq
  have hs_deg : (C (2 : ℤ) * r + X ^ 2 - X + C 3).natDegree < 4 := by
    have h1 : (C (2 : ℤ) * r).natDegree ≤ 3 := (natDegree_C_mul_le _ _).trans (by omega)
    have h2 : (C (2 : ℤ) * r + X ^ 2).natDegree ≤ 3 :=
      (natDegree_add_le _ _).trans (max_le h1 (by rw [natDegree_X_pow]; norm_num))
    have h3 : (C (2 : ℤ) * r + X ^ 2 - X).natDegree ≤ 3 :=
      (natDegree_sub_le _ _).trans (max_le h2 (by rw [natDegree_X]; norm_num))
    have h4 : (C (2 : ℤ) * r + X ^ 2 - X + C 3).natDegree ≤ 3 :=
      (natDegree_add_le _ _).trans (max_le h3 (by rw [natDegree_C]; norm_num))
    omega
  have hs0 : (C (2 : ℤ) * r + X ^ 2 - X + C 3) = 0 := by
    by_contra hne
    have hmap : (C (2 : ℤ) * r + X ^ 2 - X + C 3).map (algebraMap ℤ ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).mpr hne
    have h := minpoly.degree_le_of_ne_zero ℚ (ζ - ζ⁻¹) hmap
      (by rw [aeval_map_algebraMap]; exact hs_val)
    have h2 := natDegree_le_natDegree h
    rw [natDegree_map_eq_of_injective hinj, hζ.five_natDegree_minpoly_sub_inv] at h2
    omega
  have hcoeff := congrArg (fun f => f.coeff 1) hs0
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_one, coeff_C, coeff_zero]
    at hcoeff
  norm_num at hcoeff
  omega

end Five

end IsPrimitiveRoot

namespace Polynomial

/-! ### Irreducibility of `F_p` and `L_{2^j}` -/

section Irreducible

open Complex in
/-- **Webb–Parberry (the "if" direction).**  For `p` an odd prime, the Fibonacci polynomial
`F_p = dickson 2 (-1) (p - 1)` is irreducible over `ℤ`. -/
theorem irreducible_dickson_two_neg_one_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Irreducible (dickson 2 (-1 : ℤ) (p - 1)) := by
  have hi := isPrimitiveRoot_exp 4 (by norm_num)
  have hζ := isPrimitiveRoot_exp p hp.ne_zero
  have hθ := IsPrimitiveRoot.isIntegral_mul_add_inv hi hζ hp.pos
  have hp1 : p - 1 ≠ 0 := by have := hp.one_lt; omega
  have hmon : (dickson 2 (-1 : ℤ) (p - 1)).Monic := monic_dickson 2 (-1) hp1
  rw [hmon.irreducible_iff_irreducible_map_fraction_map (K := ℚ),
    ← IsPrimitiveRoot.minpoly_mul_add_inv_eq_dickson hp hp2 hi hζ]
  exact minpoly.irreducible hθ.tower_top

open Complex in
/-- For `j ≥ 1`, the Lucas polynomial `L_{2^j} = dickson 1 (-1) (2 ^ j)` is irreducible
over `ℤ`. -/
theorem irreducible_dickson_one_neg_one_two_pow {j : ℕ} (hj : j ≠ 0) :
    Irreducible (dickson 1 (-1 : ℤ) (2 ^ j)) := by
  have hα := isPrimitiveRoot_exp (2 ^ (j + 2)) (by positivity)
  have hpos : 0 < 2 ^ (j + 2) := by positivity
  have hθ := (hα.isIntegral hpos).sub (hα.inv.isIntegral hpos)
  rw [(monic_dickson 1 (-1) (by positivity)).irreducible_iff_irreducible_map_fraction_map (K := ℚ),
    ← IsPrimitiveRoot.minpoly_sub_inv_two_pow hj hα]
  exact minpoly.irreducible hθ.tower_top

end Irreducible

/-! ### The index of `ℤ[x]` (Corollary 5.5) -/

section Index

variable {L : Type*} [Field L] [CharZero L] {θ : L} {c : ℤ}

omit [CharZero L] in
/-- `ℤ[c θ] ⊆ ℤ[θ]`. -/
theorem adjoin_intCast_mul_le (c : ℤ) (θ : L) :
    Algebra.adjoin ℤ ({(c : L) * θ} : Set L) ≤ Algebra.adjoin ℤ ({θ} : Set L) :=
  Algebra.adjoin_le (Set.singleton_subset_iff.mpr
    (Subalgebra.mul_mem _ (Subalgebra.intCast_mem _ c)
      (Algebra.subset_adjoin (Set.mem_singleton θ))))

omit [CharZero L] in
/-- The discriminant of `1, cθ, …, (cθ)^(d-1)` is `c ^ (d (d - 1))` times the discriminant of
`1, θ, …, θ^(d-1)`.  (The index `[ℤ[θ] : ℤ[c θ]] = |c| ^ (d (d - 1) / 2)` is the square root.) -/
theorem discr_intCast_mul_pow (c : ℤ) (θ : L) (d : ℕ) :
    Algebra.discr ℤ (fun i : Fin d => ((c : L) * θ) ^ (i : ℕ)) =
      c ^ (d * (d - 1)) * Algebra.discr ℤ (fun i : Fin d => θ ^ (i : ℕ)) := by
  have hb : (fun i : Fin d => ((c : L) * θ) ^ (i : ℕ)) =
      Matrix.vecMul (fun i : Fin d => θ ^ (i : ℕ))
        ((Matrix.diagonal fun i : Fin d => c ^ (i : ℕ)).map (algebraMap ℤ L)) := by
    ext j
    rw [Matrix.diagonal_map (map_zero _), Matrix.vecMul_diagonal, mul_pow, map_pow,
      algebraMap_int_eq, eq_intCast, mul_comm]
  have hsum : (∑ i : Fin d, (i : ℕ)) * 2 = d * (d - 1) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => i) d]
    exact Finset.sum_range_id_mul_two d
  rw [hb, Algebra.discr_of_matrix_vecMul, Matrix.det_diagonal, Finset.prod_pow_eq_pow_sum,
    ← pow_mul, hsum]

/-- **Corollary 5.5 (the generator is forced).**  If `θ` is an algebraic integer of degree at
least `2` and `θ ∈ ℤ[c θ]`, then `c = ±1`.  Equivalently, for `|c| > 1` the order `ℤ[c θ]` is
strictly smaller than `ℤ[θ]`. -/
theorem eq_one_or_neg_one_of_mem_adjoin_intCast_mul (hθ : IsIntegral ℤ θ)
    (hd : 2 ≤ (minpoly ℚ θ).natDegree)
    (hmem : θ ∈ Algebra.adjoin ℤ ({(c : L) * θ} : Set L)) : c = 1 ∨ c = -1 := by
  have hinj : Function.Injective (algebraMap ℤ ℚ) := by
    rw [algebraMap_int_eq]; exact Int.cast_injective
  -- `c ≠ 0`, since otherwise `θ ∈ ℤ` would have degree `1`
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [Int.cast_zero, zero_mul, Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    replace hp : aeval (0 : L) p = θ := hp
    have hθ' : θ = algebraMap ℚ L ((p.coeff 0 : ℤ) : ℚ) := by
      rw [← hp, aeval_def, eval₂_at_zero]; simp
    rw [hθ', minpoly.eq_X_sub_C, natDegree_X_sub_C] at hd
    omega
  have hy : IsIntegral ℤ ((c : L) * θ) := by
    have : IsIntegral ℤ (c : L) := by simpa using isIntegral_algebraMap (R := ℤ) (A := L) (x := c)
    exact this.mul hθ
  -- the minimal polynomial of `c θ` over `ℤ` has the same degree as that of `θ`
  have hy_deg : (minpoly ℤ ((c : L) * θ)).natDegree = (minpoly ℚ θ).natDegree := by
    have h1 : (c : L) * θ = c • θ := (zsmul_eq_mul θ c).symm
    rw [h1, IsIntegrallyClosed.minpoly_smul hc0 hθ, natDegree_scaleRoots,
      minpoly.isIntegrallyClosed_eq_field_fractions' (K := ℚ) hθ,
      natDegree_map_eq_of_injective hinj]
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨p, hp⟩ := hmem
  replace hp : aeval ((c : L) * θ) p = θ := hp
  set q := minpoly ℤ ((c : L) * θ) with hq
  have hqm : q.Monic := minpoly.monic hy
  have hq1 : q ≠ 1 := by intro h; rw [h, natDegree_one] at hy_deg; omega
  set r := p %ₘ q with hr
  have hr_val : aeval ((c : L) * θ) r = θ := by
    rw [hr, aeval_modByMonic_eq_self_of_root (minpoly.aeval ℤ _), hp]
  have hr_deg : r.natDegree < (minpoly ℚ θ).natDegree :=
    hy_deg ▸ natDegree_modByMonic_lt p hqm hq1
  have hs_val : aeval θ (r.comp (C c * X) - X) = 0 := by
    rw [map_sub, aeval_comp, map_mul, aeval_C, aeval_X, algebraMap_int_eq, eq_intCast, hr_val,
      sub_self]
  have hs_deg : (r.comp (C c * X) - X).natDegree < (minpoly ℚ θ).natDegree := by
    refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · refine natDegree_comp_le.trans_lt ?_
      rw [natDegree_C_mul_X c hc0, mul_one]
      exact hr_deg
    · rw [natDegree_X]; omega
  have hs0 : r.comp (C c * X) - X = 0 := by
    by_contra hne
    have hmap : (r.comp (C c * X) - X).map (algebraMap ℤ ℚ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff hinj).mpr hne
    have h := minpoly.degree_le_of_ne_zero ℚ θ hmap (by rw [aeval_map_algebraMap]; exact hs_val)
    have h2 := natDegree_le_natDegree h
    rw [natDegree_map_eq_of_injective hinj] at h2
    omega
  have hcoeff := congrArg (fun f => f.coeff 1) hs0
  simp only [coeff_sub, comp_C_mul_X_coeff, coeff_X_one, coeff_zero, pow_one] at hcoeff
  exact Int.eq_one_or_neg_one_of_mul_eq_one (v := r.coeff 1) (by linear_combination hcoeff)

/-- **Corollary 5.5 for `F_n^{(1, s²)}`.**  Let `F` be the `(1, s ^ 2)`-Fibonacci polynomials,
`n` odd, and `x` a root of `F n` generating a field of degree at least `2`.  If `ℤ[x]` is the
full ring of integers of `ℚ(x)`, then `s = ±1`.  (Theorem 1.2 says the ring of integers is
`ℤ[x / s]`; so for `|s| > 1` the root `x` itself is never a generator.) -/
theorem eq_one_or_neg_one_of_adjoin_eq_of_isRoot_fibonacci_sq [IsAlgClosed L] {s : ℤ} (hs : s ≠ 0)
    {F : ℕ → ℤ[X]} (h0 : F 0 = 0) (h1 : F 1 = 1)
    (hrec : ∀ j, F (j + 2) = X * F (j + 1) + C (s ^ 2) * F j) {n : ℕ} (hn : Odd n) {x : L}
    (hx : aeval x (F n) = 0) (hd : 2 ≤ finrank ℚ ℚ⟮x⟯)
    (H : ∀ y ∈ ℚ⟮x⟯, IsIntegral ℤ y → y ∈ Algebra.adjoin ℤ ({x} : Set L)) :
    s = 1 ∨ s = -1 := by
  have hrec' : ∀ j, F (j + 2) = C (1 : ℤ) * X * F (j + 1) + C (s ^ 2) * F j := by
    intro j; rw [hrec j, map_one, one_mul]
  obtain ⟨hθint, -⟩ :=
    monogenic_of_isRoot_fibonacci_sq (L := L) (k := 1) hs h0 h1 hrec' hn hx
  simp only [Int.cast_one, one_mul] at hθint
  have hsL : (s : L) ≠ 0 := by exact_mod_cast hs
  have hsmem : (s : L) ∈ ℚ⟮x⟯ := by simp
  have hθmem : x / s ∈ ℚ⟮x⟯ := div_mem (mem_adjoin_simple_self ℚ x) hsmem
  have hxθ : x = (s : L) * (x / s) := (mul_div_cancel₀ x hsL).symm
  have hmem : x / s ∈ Algebra.adjoin ℤ ({(s : L) * (x / s)} : Set L) := by
    rw [← hxθ]; exact H _ hθmem hθint
  have hxmem : x ∈ ℚ⟮x / (s : L)⟯ := by
    have hsmem' : (s : L) ∈ ℚ⟮x / (s : L)⟯ := by simp
    have h := mul_mem hsmem' (mem_adjoin_simple_self ℚ (x / (s : L)))
    rwa [← hxθ] at h
  have hadj : ℚ⟮x / (s : L)⟯ = ℚ⟮x⟯ :=
    le_antisymm (adjoin_simple_le_iff.mpr hθmem) (adjoin_simple_le_iff.mpr hxmem)
  have hd' : 2 ≤ (minpoly ℚ (x / s)).natDegree := by
    rw [← IntermediateField.adjoin.finrank hθint.tower_top, hadj]; exact hd
  exact eq_one_or_neg_one_of_mem_adjoin_intCast_mul hθint hd' hmem

end Index

/-! ### Sharpness of the parity hypothesis (Example 5.7) -/

section Example

/-- `F₆ = X (X² + 1)(X² + 3)`. -/
theorem dickson_two_neg_one_five : dickson 2 (-1 : ℤ) 5 = X * (X ^ 2 + 1) * (X ^ 2 + 3) := by
  simp only [dickson_add_two, dickson_one, dickson_zero, map_neg, map_one]
  norm_num
  ring

/-- `F₁₀ = X (X⁴ + 3X² + 1)(X⁴ + 5X² + 5)`. -/
theorem dickson_two_neg_one_nine :
    dickson 2 (-1 : ℤ) 9 = X * (X ^ 4 + 3 * X ^ 2 + 1) * (X ^ 4 + 5 * X ^ 2 + 5) := by
  simp only [dickson_add_two, dickson_one, dickson_zero, map_neg, map_one]
  norm_num
  ring

/-- `L₄ = X⁴ + 4X² + 2`. -/
theorem dickson_one_neg_one_four : dickson 1 (-1 : ℤ) 4 = X ^ 4 + 4 * X ^ 2 + 2 := by
  simp only [dickson_add_two, dickson_one, dickson_zero, map_neg, map_one]
  norm_num
  ring

/-- `C₄ = X⁴ - 4X² + 2`, so that `2 T₄(X) = C₄(2X)` reads `T₄ = 8X⁴ - 8X² + 1`. -/
theorem dickson_one_one_four : dickson 1 (1 : ℤ) 4 = X ^ 4 - 4 * X ^ 2 + 2 := by
  simp only [dickson_add_two, dickson_one, dickson_zero, map_one]
  norm_num
  ring

/-- `F₅^{(1, 4)} = X⁴ + 12X² + 16`. -/
theorem dickson_two_neg_four_four : dickson 2 (-4 : ℤ) 4 = X ^ 4 + 12 * X ^ 2 + 16 := by
  simp only [dickson_add_two, dickson_one, dickson_zero, map_neg, map_ofNat]
  norm_num
  ring

/-- Example 5.6: for a quartic `θ`, the discriminant of the powers of `2 θ` is `64 ^ 2 = 4096`
times that of the powers of `θ`; so `ℤ[2 θ]` has index `64` in `ℤ[θ]`. -/
theorem discr_two_mul_pow_four {L : Type*} [Field L] [CharZero L] (θ : L) :
    Algebra.discr ℤ (fun i : Fin 4 => (((2 : ℤ) : L) * θ) ^ (i : ℕ)) =
      4096 * Algebra.discr ℤ (fun i : Fin 4 => θ ^ (i : ℕ)) := by
  rw [discr_intCast_mul_pow]; norm_num

variable {L : Type*} [Field L] [CharZero L]

/-- `X² + 3` is not a monogenic polynomial: if `x² = -3` then `(1 + x) / 2` is an algebraic
integer of `ℚ(x)` which does not lie in `ℤ[x]`. -/
theorem not_mem_adjoin_int_of_sq_eq_neg_three {x : L} (hx : x ^ 2 = -3) :
    IsIntegral ℤ ((1 + x) / 2) ∧ (1 + x) / 2 ∈ ℚ⟮x⟯ ∧
      (1 + x) / 2 ∉ Algebra.adjoin ℤ ({x} : Set L) := by
  refine ⟨⟨X ^ 2 - X + 1, by monicity!, ?_⟩, ?_, ?_⟩
  · simp only [eval₂_add, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one]
    field_simp
    linear_combination hx
  · have h2 : (2 : L) ∈ ℚ⟮x⟯ := by simp
    exact div_mem (add_mem (one_mem _) (mem_adjoin_simple_self ℚ x)) h2
  · intro hmem
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
    obtain ⟨p, hp⟩ := hmem
    replace hp : aeval x p = (1 + x) / 2 := hp
    have hmon : (X ^ 2 + 3 : ℤ[X]).Monic := by monicity!
    have hdeg : (X ^ 2 + 3 : ℤ[X]).natDegree = 2 := by compute_degree!
    have hroot : aeval x (X ^ 2 + 3 : ℤ[X]) = 0 := by
      simp only [map_add, map_pow, aeval_X, map_ofNat]
      rw [hx]; ring
    set r := p %ₘ (X ^ 2 + 3) with hr
    have hrv : aeval x r = (1 + x) / 2 := by
      rw [hr, aeval_modByMonic_eq_self_of_root hroot, hp]
    have hrd : r.natDegree ≤ 1 := by
      have h : r.natDegree < (X ^ 2 + 3 : ℤ[X]).natDegree :=
        natDegree_modByMonic_lt p hmon (by intro h; rw [h, natDegree_one] at hdeg; omega)
      rw [hdeg] at h
      omega
    rw [eq_X_add_C_of_natDegree_le_one hrd] at hrv
    simp only [map_add, map_mul, aeval_X, eq_intCast, map_intCast] at hrv
    set a := r.coeff 0 with ha
    set b := r.coeff 1 with hb
    have key : ((2 * b - 1 : ℤ) : L) * x = ((1 - 2 * a : ℤ) : L) := by
      push_cast; linear_combination 2 * hrv
    have hodd : (2 * b - 1 : ℤ) ≠ 0 := by omega
    have hne : ((2 * b - 1 : ℤ) : L) ≠ 0 := by exact_mod_cast hodd
    have hxq : x = (((1 - 2 * a : ℤ) : ℚ) / ((2 * b - 1 : ℤ) : ℚ) : ℚ) := by
      have hxq' : x = ((1 - 2 * a : ℤ) : L) / ((2 * b - 1 : ℤ) : L) := by
        rw [eq_div_iff hne, mul_comm]; exact key
      rw [hxq', Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast]
    have hsq : (((1 - 2 * a : ℤ) : ℚ) / ((2 * b - 1 : ℤ) : ℚ)) ^ 2 = (-3 : ℚ) := by
      have h := hx
      rw [hxq] at h
      exact_mod_cast h
    nlinarith [sq_nonneg (((1 - 2 * a : ℤ) : ℚ) / ((2 * b - 1 : ℤ) : ℚ))]

end Example

/-! ### Chebyshev polynomials of the first kind (the missing case of Corollary 4.2) -/

section ChebyshevT

variable {L : Type*} [Field L] [CharZero L] [IsAlgClosed L] {n : ℕ} {x : L}

/-- Every irreducible factor of the Chebyshev polynomial `T n` of the first kind (`n ≠ 0`) is
monogenic: `2 x` generates the ring of integers of `ℚ(x)`.  This is the case `k = 2` of the
main theorem, via `2 T n (X) = (dickson 1 1 n) (2 X)`. -/
theorem monogenic_of_isRoot_chebyshev_T (hn0 : n ≠ 0) (hx : aeval x (Chebyshev.T ℤ n) = 0) :
    IsIntegral ℤ ((2 : L) * x) ∧ ∀ y ∈ ℚ⟮(2 : L) * x⟯, IsIntegral ℤ y →
      y ∈ Algebra.adjoin ℤ ({(2 : L) * x} : Set L) := by
  apply monogenic_of_isRoot_dickson_one_one hn0
  have hQ : aeval x (Chebyshev.T ℚ n) = 0 := by
    rwa [← Polynomial.Chebyshev.map_T (Int.castRingHom ℚ), ← algebraMap_int_eq,
      aeval_map_algebraMap]
  rw [chebyshev_T_eq_dickson_one_one (R := ℚ) n, map_mul, aeval_C, aeval_comp, map_mul,
    map_ofNat, aeval_X] at hQ
  have h2 : algebraMap ℚ L (⅟2) ≠ 0 := by simp
  have h := (mul_eq_zero.mp hQ).resolve_left h2
  rw [← aeval_map_algebraMap (A := ℚ) ((2 : L) * x) (dickson 1 (1 : ℤ) n), map_dickson, map_one]
  exact h

end ChebyshevT

end Polynomial

end

end
