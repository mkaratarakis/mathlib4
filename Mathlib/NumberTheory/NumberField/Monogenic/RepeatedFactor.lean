/-
Copyright (c) 2026 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
module

public import Mathlib.NumberTheory.NumberField.Monogenic.DoubleFactor

/-!
# Non-maximality at a repeated factor of arbitrary degree

Let `K` be a number field, `θ : 𝓞 K` with minimal polynomial `f` over `ℤ`, and `p` a
rational prime.  `Mathlib/NumberTheory/NumberField/Monogenic/DoubleRoot.lean` shows that
`p ∣ [𝓞 K : ℤ[θ]]` as soon as `p ^ 2 ∣ f(r)` and `p ∣ f'(r)` for some `r ∈ ℤ`, that is, as
soon as `X - r` is a repeated factor of `f` modulo `p` at which `f` vanishes to order two
`p`-adically.

This file removes the restriction that the repeated factor be linear.  Let `φ ∈ ℤ[X]` be
monic, irreducible modulo `p` and a repeated factor of `f` modulo `p`, and let

  `f = a₀ + a₁ φ + φ ^ 2 * G`,   `deg a₀ < deg φ`,  `deg a₁ < deg φ`,

be the beginning of the `φ`-adic expansion of `f`.  Then `p ∣ a₁` automatically, and if
`p ^ 2 ∣ a₀` then `p ∣ [𝓞 K : ℤ[θ]]`, so `ℤ[θ]` is not maximal.

For `φ = X - C r` one has `a₀ = f(r)` and `a₁ = f'(r)`, and the statement is
`RingOfIntegers.dvd_exponent_of_sq_dvd_eval`: the rational integer `r` has been replaced by
a root of `φ`, which is what makes the criterion available when `f` modulo `p` has no
repeated *linear* factor.

## Main results

* `RingOfIntegers.dvd_exponent_of_sq_dvd_coeff_zero`: the criterion.
* `RingOfIntegers.dvd_exponent_of_sq_dvd_eval'`: the linear case `φ = X - C r`, which is
  the double-root criterion `RingOfIntegers.dvd_exponent_of_sq_dvd_eval` again.

`RingOfIntegers.dvd_exponent_of_minpoly_eq_quartic` of
`Mathlib/NumberTheory/NumberField/Monogenic/DoubleFactor.lean` is a worked instance:
`X ^ 4 + 2 X ^ 3 + 5 X ^ 2 + 4 X + 7` is not monogenic, the repeated factor being
`X ^ 2 + X + 1` modulo `2`.
-/

@[expose] public section

noncomputable section

open Polynomial NumberField Ideal

namespace RingOfIntegers

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {p : ℕ} [hp : Fact p.Prime]

/-- **Non-maximality at a repeated factor.**  Let `f` be the minimal polynomial of `θ`, let
`p` be a prime, and let `φ ∈ ℤ[X]` be monic with `φ` irreducible modulo `p` and `φ ^ m`
dividing `f` modulo `p` for some `m ≥ 2` — that is, `φ` is a repeated irreducible factor of
`f` modulo `p`.  Write the beginning of the `φ`-adic expansion of `f`,
`f = A + B * φ + φ ^ 2 * G` with `deg A, deg B < deg φ`.  If `p ^ 2 ∣ A`, then `p` divides
the exponent of `θ`, so `ℤ[θ] ≠ 𝓞 K`.

The multiplicity is used only through `m ≥ 2`; no hypothesis relating `p` to `m` is needed
for this direction (one is needed for the converse, which is
`RingOfIntegers.not_dvd_exponent_of_multiple_factor`).  For `φ = X - C r` this is
`RingOfIntegers.dvd_exponent_of_sq_dvd_eval`. -/
theorem dvd_exponent_of_sq_dvd_coeff_zero {m : ℕ} (hm : 2 ≤ m) {φ A B G : ℤ[X]}
    (hφ : φ.Monic) (hirr : Irreducible (φ.map (Int.castRingHom (ZMod p))))
    (hmult : φ.map (Int.castRingHom (ZMod p)) ^ m ∣
      (minpoly ℤ θ).map (Int.castRingHom (ZMod p)))
    (hexp : minpoly ℤ θ = A + B * φ + φ ^ 2 * G)
    (hAdeg : A.degree < φ.degree) (hBdeg : B.degree < φ.degree)
    (hA : C (p : ℤ) ^ 2 ∣ A) :
    p ∣ exponent θ := by
  have hfm : (minpoly ℤ θ).Monic := minpoly.monic θ.isIntegral
  have hφmap : (φ.map (Int.castRingHom (ZMod p))).Monic := hφ.map _
  have hdmap : (φ.map (Int.castRingHom (ZMod p))).natDegree = φ.natDegree :=
    hφ.natDegree_map _
  have hdpos : 0 < φ.natDegree := hdmap ▸ hirr.natDegree_pos
  -- multiplicity at least two
  have hsq : φ.map (Int.castRingHom (ZMod p)) ^ 2 ∣
      (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) := (pow_dvd_pow _ hm).trans hmult
  -- degrees of `A` and `B` after reduction
  have hAnat : A.natDegree < φ.natDegree := by
    by_cases h : A = 0
    · simpa [h] using hdpos
    · exact natDegree_lt_natDegree h hAdeg
  have hBnat : B.natDegree < φ.natDegree := by
    by_cases h : B = 0
    · simpa [h] using hdpos
    · exact natDegree_lt_natDegree h hBdeg
  -- `A + B φ` vanishes modulo `p`
  have hqdvd : φ.map (Int.castRingHom (ZMod p)) ^ 2 ∣
      (A + B * φ).map (Int.castRingHom (ZMod p)) := by
    have hfe : (minpoly ℤ θ).map (Int.castRingHom (ZMod p)) =
        (A + B * φ).map (Int.castRingHom (ZMod p)) +
          φ.map (Int.castRingHom (ZMod p)) ^ 2 * G.map (Int.castRingHom (ZMod p)) := by
      rw [hexp]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow]
    have := dvd_sub hsq (Dvd.intro _ rfl : φ.map (Int.castRingHom (ZMod p)) ^ 2 ∣
      φ.map (Int.castRingHom (ZMod p)) ^ 2 * G.map (Int.castRingHom (ZMod p)))
    rwa [hfe, add_sub_cancel_right] at this
  have hqzero : (A + B * φ).map (Int.castRingHom (ZMod p)) = 0 := by
    by_contra hq
    have hle := Polynomial.natDegree_le_of_dvd hqdvd hq
    rw [natDegree_pow, hdmap] at hle
    have h1 : ((A + B * φ).map (Int.castRingHom (ZMod p))).natDegree ≤ (A + B * φ).natDegree :=
      natDegree_map_le
    have h2 : (A + B * φ).natDegree ≤ max A.natDegree (B * φ).natDegree := natDegree_add_le _ _
    have h3 : (B * φ).natDegree ≤ B.natDegree + φ.natDegree := natDegree_mul_le
    omega
  -- hence `p ∣ B`
  have hBzero : B.map (Int.castRingHom (ZMod p)) = 0 := by
    by_contra hB
    rw [Polynomial.map_add, Polynomial.map_mul] at hqzero
    have heq : B.map (Int.castRingHom (ZMod p)) * φ.map (Int.castRingHom (ZMod p)) =
        -(A.map (Int.castRingHom (ZMod p))) := by linear_combination hqzero
    have hlhs : (B.map (Int.castRingHom (ZMod p)) *
        φ.map (Int.castRingHom (ZMod p))).natDegree =
        (B.map (Int.castRingHom (ZMod p))).natDegree + φ.natDegree := by
      rw [← hdmap]
      exact natDegree_mul hB hφmap.ne_zero
    have hrhs : (-(A.map (Int.castRingHom (ZMod p)))).natDegree ≤ A.natDegree := by
      rw [natDegree_neg]; exact natDegree_map_le
    rw [heq] at hlhs
    omega
  obtain ⟨k, hk⟩ := map_intCast_eq_zero_iff.mp hBzero
  obtain ⟨t, ht⟩ := hA
  -- the decomposition in the shape of the obstruction lemma
  have hfeq : minpoly ℤ θ = φ ^ 2 * G + C (p : ℤ) * (k * φ) + C (p : ℤ) ^ 2 * t := by
    rw [hexp, hk, ht]; ring
  -- `φ ^ 2 * G` is monic of the degree of `f`, so `G` and `φ * G` are monic
  have hdltf : (A + B * φ).degree < (minpoly ℤ θ).degree := by
    have h2d : 2 * φ.natDegree ≤ (minpoly ℤ θ).natDegree := by
      have := Polynomial.natDegree_le_of_dvd hsq (hfm.map _).ne_zero
      rw [natDegree_pow, hdmap, hfm.natDegree_map] at this
      omega
    have hq : (A + B * φ).natDegree < (minpoly ℤ θ).natDegree := by
      have h2 : (A + B * φ).natDegree ≤ max A.natDegree (B * φ).natDegree := natDegree_add_le _ _
      have h3 : (B * φ).natDegree ≤ B.natDegree + φ.natDegree := natDegree_mul_le
      omega
    by_cases h : A + B * φ = 0
    · rw [h, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (by simpa using hfm.ne_zero)
    · exact degree_lt_degree hq
  have heqW : φ ^ 2 * G = minpoly ℤ θ + -(A + B * φ) := by rw [hexp]; ring
  have hsqGm : (φ ^ 2 * G).Monic := by
    rw [heqW]; exact hfm.add_of_left (by rwa [degree_neg])
  have hGm : G.Monic := (hφ.pow 2).of_mul_monic_left hsqGm
  have hWm : (φ * G).Monic := hφ.mul hGm
  have hdegW : (φ ^ 2 * G).natDegree = (minpoly ℤ θ).natDegree := by
    have : (φ ^ 2 * G).degree = (minpoly ℤ θ).degree := by
      rw [heqW]; exact degree_add_eq_left_of_degree_lt (by rwa [degree_neg])
    rw [natDegree, natDegree, this]
  have hsplit : (φ ^ 2 * G).natDegree = φ.natDegree + (φ * G).natDegree := by
    rw [show φ ^ 2 * G = φ * (φ * G) by ring, hφ.natDegree_mul hWm]
  refine dvd_exponent_of_sq_factor (h := φ) (g := G) (k := k) (t := t) hWm ?_ hfeq
  omega

variable {r : ℤ}

/-- **The linear case is the double-root criterion.**  Taking the repeated factor to be
`φ = X - C r`, the `φ`-adic expansion of `f` is its order-two Taylor expansion at `r`, with
`A = C f(r)` and `B = C f'(r)`; the hypothesis `p ^ 2 ∣ A` is `p ^ 2 ∣ f(r)` and the
hypothesis that `φ` be a repeated factor modulo `p` is `p ∣ f(r)` together with
`p ∣ f'(r)`.  So `RingOfIntegers.dvd_exponent_of_sq_dvd_coeff_zero` contains
`RingOfIntegers.dvd_exponent_of_sq_dvd_eval`, which this re-proves from it. -/
theorem dvd_exponent_of_sq_dvd_eval' (h₀ : (p : ℤ) ^ 2 ∣ (minpoly ℤ θ).eval r)
    (h₁ : (p : ℤ) ∣ (derivative (minpoly ℤ θ)).eval r) :
    p ∣ exponent θ := by
  obtain ⟨g, hg, -, -, -⟩ := exists_eq_C_eval_add_X_sub_C_sq_mul (minpoly ℤ θ) r
  have hmapφ : (X - C r).map (Int.castRingHom (ZMod p)) = X - C ((r : ZMod p)) := by
    simp [Polynomial.map_sub]
  have hf0 : ((((minpoly ℤ θ).eval r : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (dvd_trans (dvd_pow_self _ two_ne_zero) h₀)
  have hf1 : ((((derivative (minpoly ℤ θ)).eval r : ℤ)) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h₁
  refine dvd_exponent_of_sq_dvd_coeff_zero (m := 2) le_rfl (φ := X - C r)
    (A := C ((minpoly ℤ θ).eval r)) (B := C ((derivative (minpoly ℤ θ)).eval r)) (G := g)
    (monic_X_sub_C r) ?_ ?_ hg ?_ ?_ ?_
  · rw [hmapφ]; exact irreducible_X_sub_C _
  · refine ⟨g.map (Int.castRingHom (ZMod p)), ?_⟩
    conv_lhs => rw [hg]
    rw [Polynomial.map_add, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_C,
      show (Int.castRingHom (ZMod p)) ((minpoly ℤ θ).eval r) = 0 from hf0,
      show (Int.castRingHom (ZMod p)) ((derivative (minpoly ℤ θ)).eval r) = 0 from hf1]
    simp
  · refine lt_of_le_of_lt degree_C_le ?_
    rw [degree_X_sub_C]
    norm_num
  · refine lt_of_le_of_lt degree_C_le ?_
    rw [degree_X_sub_C]
    norm_num
  · obtain ⟨c, hc⟩ := h₀
    exact ⟨C c, by rw [hc]; simp⟩

end RingOfIntegers
