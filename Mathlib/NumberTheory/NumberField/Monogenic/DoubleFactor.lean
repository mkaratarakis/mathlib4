/-
Copyright (c) 2026 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
module

public import Mathlib.NumberTheory.NumberField.Monogenic.DoubleRoot
public import Mathlib.NumberTheory.NumberField.Monogenic.Pure

/-!
# Maximality at a double factor

Let `K` be a number field, `θ : 𝓞 K` with minimal polynomial `f` over `ℤ`, and `p` an odd
rational prime.  `Mathlib/NumberTheory/NumberField/Monogenic/DoubleRoot.lean` treats a
double *root* `r` of `f` modulo `p`.  This file replaces `X - r` by an arbitrary monic
`φ ∈ ℤ[X]` occurring to multiplicity two in `f` modulo `p`, that is, a decomposition

  `f = p A + p B φ + φ ^ 2 G`.

The argument is the one of `DoubleRoot.lean` run at `π = φ(θ)` instead of `π = θ - r`:
the relation `π ^ 2 G(θ) = -p (A(θ) + B(θ) π)` forces `v 𝔪 (p) = 2 v 𝔪 (π)` at an
offending maximal ideal, and the conductor-different identity then contradicts an exact
computation of `v 𝔪 (f'(θ))`.

Three features distinguish the resulting criterion from the double-root one.

* The hypothesis corresponding to `p ∤ f''(r)` becomes `G(θ) ∉ 𝔪`, that is, `φ` occurs to
  multiplicity exactly two.  This is a statement about `f mod p`, not about `f''`.
* `φ` may be nonlinear, so repeated factors that are irreducible of higher degree are
  covered.
* `φ` may occur to any multiplicity `m ≥ 2`, the hypothesis `p ≠ 2` becoming `p ∤ m`.
* The condition corresponding to hypothesis (iii) of
  `RingOfIntegers.not_dvd_exponent_of_sq_not_dvd_eval` is only that *some* such `φ` is
  available at each offending ideal; when the hypotheses are supplied for every repeated
  factor, nothing further is needed.  Several repeated factors are therefore allowed.

The necessity half is `RingOfIntegers.dvd_exponent_of_sq_factor` of
`Mathlib/NumberTheory/NumberField/Monogenic/Pure.lean`, which applies verbatim (and at
every prime, `p = 2` included) once `φ` divides `A` modulo `p`.

The hypotheses of the criterion are conditions on the maximal ideals of `𝓞 K`.  The last
part of the file removes them in favour of conditions in `𝔽 p [X]`: a Bézout certificate
over `ℤ` is produced from a greatest common divisor or a coprimality statement modulo `p`
(`RingOfIntegers.exists_bezout_of_gcd_eq`, `RingOfIntegers.exists_bezout_of_isCoprime`),
so that the criterion can be applied to a polynomial by computing `gcd (f, f')` modulo `p`
and nothing else.

## Main results

* `RingOfIntegers.notMem_of_bezout`: a Bézout certificate `u φ + v q ≡ 1 (mod p)` shows
  `q(θ) ∉ 𝔪` for every maximal ideal `𝔪` containing `p` and `φ(θ)`.  This is how the
  hypotheses below are checked in practice: all four are coprimality statements in
  `𝔽 p [X]`.
* `RingOfIntegers.not_dvd_exponent_of_exists_double_factor`: the criterion when several
  repeated factors occur, the factor being allowed to vary with the maximal ideal.
* `RingOfIntegers.not_dvd_exponent_of_multiple_factor`,
  `RingOfIntegers.not_dvd_exponent_of_exists_multiple_factor` and
  `RingOfIntegers.not_dvd_exponent_of_multiple_factors_of_gcd`: the same at a factor of
  arbitrary multiplicity `m ≥ 2`, the hypothesis being `p ∤ m` rather than `p ≠ 2`.
* `RingOfIntegers.exists_bezout_of_isCoprime` and `RingOfIntegers.exists_bezout_of_gcd_eq`:
  the passage from `𝔽 p [X]` to a Bézout identity over `ℤ`.
* `RingOfIntegers.not_dvd_exponent_of_double_factor_of_gcd` and
  `RingOfIntegers.not_dvd_exponent_of_double_factors_of_gcd`: the criterion with every
  hypothesis a statement about `gcd (f, f')` and coprimality in `𝔽 p [X]`.
* `RingOfIntegers.dvd_exponent_of_minpoly_eq_quartic`: `X ^ 4 + 2 X ^ 3 + 5 X ^ 2 + 4 X + 7`
  is not monogenic, although its reduction modulo `2` has no root in `𝔽 2`, so that the
  double-root criterion is unusable for it at every prime and every `r ∈ ℤ`.
* `RingOfIntegers.not_dvd_exponent_of_double_factor`: the criterion.
* `RingOfIntegers.aeval_mem_of_bezout`: a Bézout certificate `u f + v f' ≡ φ (mod p)`
  locates the repeated factor, generalising hypothesis (iii).
* `RingOfIntegers.not_dvd_exponent_of_double_factor_of_bezout`: the criterion with all
  four hypotheses supplied by polynomial identities over `ℤ`.
-/

@[expose] public section

noncomputable section

open Polynomial NumberField Ideal

namespace RingOfIntegers

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {p : ℕ} [hp : Fact p.Prime]

omit hp in
/-- The `𝔪`-adic multiplicity of a nonzero principal ideal is finite.  (Same statement as
the private lemma of `DoubleRoot.lean`.) -/
private theorem exists_emultiplicity_span_eq {𝔪 : Ideal (𝓞 K)} (h𝔪 : Prime 𝔪)
    {x : 𝓞 K} (hx : x ≠ 0) : ∃ k : ℕ, emultiplicity 𝔪 (Ideal.span {x}) = k :=
  have hfin : FiniteMultiplicity 𝔪 (Ideal.span {x}) :=
    FiniteMultiplicity.of_prime_left h𝔪 (by
      rw [Ne, Submodule.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact hx)
  ⟨multiplicity 𝔪 _, hfin.emultiplicity_eq_multiplicity⟩

omit hp [NumberField K] in
/-- **Coprimality certificate.**  If `u φ + v q - 1 = p w` in `ℤ[X]`, then `q(θ)` lies
outside every maximal ideal `𝔪` of `𝓞 K` containing `p` and `φ(θ)`.  Over `𝔽 p` the
hypothesis says exactly that `φ` and `q` are coprime. -/
theorem notMem_of_bezout {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪.IsMaximal) (hpmem : (p : 𝓞 K) ∈ 𝔪)
    {φ q u v w : ℤ[X]} (hφmem : aeval θ φ ∈ 𝔪)
    (hbez : u * φ + v * q - 1 = C (p : ℤ) * w) :
    aeval θ q ∉ 𝔪 := by
  intro hq
  have h := congrArg (aeval θ) hbez
  simp only [map_add, map_sub, map_mul, map_one, map_natCast] at h
  have hone : (1 : 𝓞 K) =
      aeval θ u * aeval θ φ + aeval θ v * aeval θ q - (p : 𝓞 K) * aeval θ w := by
    linear_combination -h
  refine h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr ?_)
  rw [hone]
  exact sub_mem (add_mem (Ideal.mul_mem_left _ _ hφmem) (Ideal.mul_mem_left _ _ hq))
    (Ideal.mul_mem_right _ _ hpmem)

/-- The core of the criterion: at one maximal ideal `𝔪` containing `p` and the conductor of
`θ`, the conditions on `φ`, `A`, `G` and `φ'` are contradictory, for a factor `φ` occurring
to any multiplicity `m ≥ 2` with `p ∤ m`.  The relation `π ^ m G(θ) = -p σ` forces
`v 𝔪 (p) = m v 𝔪 (π)`, and the term `m π ^ (m-1) φ'(θ) G(θ)` of `f'(θ)` then has valuation
exactly `(m-1) v 𝔪 (π)`, below the `v 𝔪 (p)` demanded by the conductor-different identity.

It is stated separately from the criterion so that *different* repeated factors, of
different multiplicities, may be used at different ideals. -/
private theorem absurd_of_multiple_factor_at (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {m : ℕ} (hm : 2 ≤ m) (hpm : ¬ p ∣ m) {φ A B G : ℤ[X]}
    (hfeq : minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ m * G)
    {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪.IsMaximal) (hcond : conductor ℤ θ ≤ 𝔪)
    (hpmem : (p : 𝓞 K) ∈ 𝔪) (hπmem : aeval θ φ ∈ 𝔪) (hAm : aeval θ A ∉ 𝔪)
    (hSm : aeval θ G ∉ 𝔪) (hdm : aeval θ (derivative φ) ∉ 𝔪) :
    False := by
  set f : ℤ[X] := minpoly ℤ θ with hfdef
  set π : 𝓞 K := aeval θ φ with hπ
  set S : 𝓞 K := aeval θ G with hS
  set σ : 𝓞 K := aeval θ A + aeval θ B * π with hσ
  -- the fundamental relation `π ^ m S = - p σ`
  have hrel : π ^ m * S = -((p : 𝓞 K) * σ) := by
    have h0 : aeval θ f = 0 := by rw [hfdef]; exact minpoly.aeval ℤ θ
    have h := congrArg (aeval θ) hfeq
    rw [h0] at h
    simp only [map_add, map_mul, map_pow, map_natCast] at h
    rw [hπ, hS, hσ]
    linear_combination -h
  have hσm : σ ∉ 𝔪 := by
    intro h
    exact hAm (by
      have : aeval θ A = σ - aeval θ B * π := by rw [hσ]; ring
      rw [this]
      exact sub_mem h (Ideal.mul_mem_left _ _ hπmem))
  have hpne : (p : 𝓞 K) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hπne : π ≠ 0 := by
    intro h
    refine hσm ?_
    have h1 : (p : 𝓞 K) * σ = 0 := by
      have h2 : -((p : 𝓞 K) * σ) = 0 := by
        rw [← hrel, h, zero_pow (by omega : m ≠ 0), zero_mul]
      linear_combination -h2
    rcases mul_eq_zero.mp h1 with h3 | h3
    · exact absurd h3 hpne
    · rw [h3]; exact Submodule.zero_mem _
  have h𝔪bot : 𝔪 ≠ ⊥ := by
    intro h
    rw [h, Ideal.mem_bot] at hpmem
    exact hp.out.ne_zero (by exact_mod_cast hpmem)
  have h𝔪prime : Prime 𝔪 := Ideal.prime_of_isPrime h𝔪bot h𝔪.isPrime
  -- exact multiplicities: `e = m w`
  have hspan : Ideal.span {π} ^ m * Ideal.span {S} =
      Ideal.span {(p : 𝓞 K)} * Ideal.span {σ} := by
    rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton,
      Ideal.span_singleton_mul_span_singleton, hrel, Ideal.span_singleton_neg]
  obtain ⟨w, hw⟩ := exists_emultiplicity_span_eq h𝔪prime hπne
  obtain ⟨e, he⟩ := exists_emultiplicity_span_eq h𝔪prime hpne
  have hmulS : emultiplicity 𝔪 (Ideal.span {S}) = 0 :=
    emultiplicity_eq_zero.mpr (fun h => hSm (Ideal.dvd_span_singleton.mp h))
  have hmulσ : emultiplicity 𝔪 (Ideal.span {σ}) = 0 :=
    emultiplicity_eq_zero.mpr (fun h => hσm (Ideal.dvd_span_singleton.mp h))
  have hemw : e = m * w := by
    have h1 := congrArg (emultiplicity 𝔪) hspan
    rw [emultiplicity_mul h𝔪prime, emultiplicity_mul h𝔪prime, emultiplicity_pow h𝔪prime,
      hw, he, hmulS, hmulσ, add_zero, add_zero] at h1
    exact_mod_cast h1.symm
  have hw1 : 1 ≤ w := by
    have h1 : 𝔪 ^ 1 ∣ Ideal.span {π} := by
      rw [pow_one]; exact Ideal.dvd_span_singleton.mpr hπmem
    have := pow_dvd_iff_le_emultiplicity.mp h1
    rw [hw] at this
    exact_mod_cast this
  have hmul : m * w = (m - 1) * w + w := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    ring
  have hppow : (p : 𝓞 K) ∈ 𝔪 ^ ((m - 1) * w + 1) := by
    have h1 : 𝔪 ^ e ∣ Ideal.span {(p : 𝓞 K)} :=
      pow_dvd_of_le_emultiplicity (le_of_eq he.symm)
    exact Ideal.pow_le_pow_right (by omega) (Ideal.dvd_span_singleton.mp h1)
  have hπpow : π ^ m ∈ 𝔪 ^ ((m - 1) * w + 1) := by
    have h1 : 𝔪 ^ w ∣ Ideal.span {π} := pow_dvd_of_le_emultiplicity (le_of_eq hw.symm)
    have h2 : (𝔪 ^ w) ^ m ∣ Ideal.span {π} ^ m := pow_dvd_pow_of_dvd h1 m
    rw [← pow_mul, Ideal.span_singleton_pow] at h2
    have hwm : w * m = (m - 1) * w + w := by rw [mul_comm]; exact hmul
    exact Ideal.pow_le_pow_right (by omega) (Ideal.dvd_span_singleton.mp h2)
  -- `m` is a unit modulo `𝔪`, since `p ∤ m`
  have hmout : ((m : ℕ) : 𝓞 K) ∉ 𝔪 := by
    intro h
    have hd : (p : ℤ) ∣ (m : ℤ) := by
      rw [← intCast_mem_iff_dvd h𝔪 hpmem]
      simpa using h
    exact hpm (by exact_mod_cast hd)
  -- the derivative, expanded along the decomposition
  have hderiv : aeval θ (derivative f) =
      (p : 𝓞 K) * (aeval θ (derivative A) + (aeval θ (derivative B) * π +
        aeval θ B * aeval θ (derivative φ))) +
      (((m : ℕ) : 𝓞 K) * π ^ (m - 1) * aeval θ (derivative φ) * S +
        π ^ m * aeval θ (derivative G)) := by
    have hd : derivative f = C (p : ℤ) * derivative A +
        (C (p : ℤ) * (derivative B * φ + B * derivative φ)) +
        (C ((m : ℕ) : ℤ) * φ ^ (m - 1) * derivative φ * G + φ ^ m * derivative G) := by
      rw [hfeq]
      simp only [derivative_add, derivative_mul, derivative_C, derivative_pow, zero_mul,
        zero_add]
      ring
    rw [hd]
    simp only [map_add, map_mul, map_pow, map_natCast]
    rw [hπ, hS]
    ring
  -- `f'(θ) ∉ 𝔪 ^ ((m-1) w + 1)`: the term `m π ^ (m-1) φ'(θ) G(θ)` has valuation `(m-1) w`
  have hkey : ¬ 𝔪 ^ ((m - 1) * w + 1) ∣
      Ideal.span {((m : ℕ) : 𝓞 K) * π ^ (m - 1) * aeval θ (derivative φ) * S} := by
    intro hdvd
    have hm' : ¬𝔪 ∣ Ideal.span {((m : ℕ) : 𝓞 K)} :=
      fun h => hmout (Ideal.dvd_span_singleton.mp h)
    have hd' : ¬𝔪 ∣ Ideal.span {aeval θ (derivative φ)} :=
      fun h => hdm (Ideal.dvd_span_singleton.mp h)
    have hS' : ¬𝔪 ∣ Ideal.span {S} := fun h => hSm (Ideal.dvd_span_singleton.mp h)
    rw [show ((m : ℕ) : 𝓞 K) * π ^ (m - 1) * aeval θ (derivative φ) * S =
      ((m : ℕ) : 𝓞 K) * (π ^ (m - 1) * (aeval θ (derivative φ) * S)) by ring,
      ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton,
      ← Ideal.span_singleton_mul_span_singleton] at hdvd
    have h3 : 𝔪 ^ ((m - 1) * w + 1) ∣ Ideal.span {π ^ (m - 1)} *
        (Ideal.span {aeval θ (derivative φ)} * Ideal.span {S}) :=
      h𝔪prime.pow_dvd_of_dvd_mul_left _ hm' hdvd
    have h4 : 𝔪 ^ ((m - 1) * w + 1) ∣ Ideal.span {π ^ (m - 1)} :=
      h𝔪prime.pow_dvd_of_dvd_mul_right _
        (fun h => (h𝔪prime.dvd_mul.mp h).elim hd' hS') h3
    have h5 := pow_dvd_iff_le_emultiplicity.mp h4
    rw [← Ideal.span_singleton_pow, emultiplicity_pow h𝔪prime, hw] at h5
    exact absurd (by exact_mod_cast h5 : (m - 1) * w + 1 ≤ (m - 1) * w) (by omega)
  have hf'not : aeval θ (derivative f) ∉ 𝔪 ^ ((m - 1) * w + 1) := by
    intro hmem
    apply hkey
    rw [Ideal.dvd_span_singleton]
    have heq : ((m : ℕ) : 𝓞 K) * π ^ (m - 1) * aeval θ (derivative φ) * S =
        aeval θ (derivative f) -
        ((p : 𝓞 K) * (aeval θ (derivative A) + (aeval θ (derivative B) * π +
          aeval θ B * aeval θ (derivative φ))) + π ^ m * aeval θ (derivative G)) := by
      rw [hderiv]; ring
    rw [heq]
    exact sub_mem hmem (add_mem (Ideal.mul_mem_right _ _ hppow)
      (Ideal.mul_mem_right _ _ hπpow))
  -- the conductor-different identity forces the opposite
  have hcondmul := conductor_mul_differentIdeal ℤ ℚ K θ hθ
  have h𝔡 : 𝔪 ^ (e - 1) ∣ differentIdeal ℤ (𝓞 K) := by
    refine pow_sub_one_dvd_differentIdeal ℤ (p := Ideal.span {(p : ℤ)}) 𝔪 e ?_ ?_
    · rw [Ne, Ideal.span_singleton_eq_bot]
      exact_mod_cast hp.out.ne_zero
    · rw [Ideal.map_span]
      have h5 : (algebraMap ℤ (𝓞 K)) '' {((p : ℕ) : ℤ)} = {((p : ℕ) : 𝓞 K)} := by simp
      rw [h5]
      exact pow_dvd_of_le_emultiplicity (le_of_eq he.symm)
  have hcm : 𝔪 ∣ conductor ℤ θ := Ideal.dvd_iff_le.mpr hcond
  have hfinal : 𝔪 ^ e ∣ Ideal.span {aeval θ (derivative f)} := by
    have h1 : 𝔪 ^ (1 + (e - 1)) ∣ conductor ℤ θ * differentIdeal ℤ (𝓞 K) := by
      rw [pow_add, pow_one]
      exact mul_dvd_mul hcm h𝔡
    rw [hcondmul, show 1 + (e - 1) = e by omega] at h1
    exact h1
  exact hf'not (Ideal.pow_le_pow_right (by omega) (Ideal.dvd_span_singleton.mp hfinal))

/-- **Maximality at a double factor.**  Let `f` be the minimal polynomial of `θ` and let `p`
be an odd rational prime.  Suppose `f = p A + p B φ + φ ^ 2 G` with `φ` monic of degree less
than `deg f`, and that at every maximal ideal `𝔪` containing `p` and the conductor of `θ`:

* `φ(θ) ∈ 𝔪` (the residue of `θ` is a root of `φ` modulo `p`);
* `A(θ) ∉ 𝔪` (the criterion: `φ` does not divide `A` modulo `p`);
* `G(θ) ∉ 𝔪` (`φ` occurs to multiplicity exactly two);
* `φ'(θ) ∉ 𝔪` (`φ` is separable modulo `p`, automatic for irreducible `φ`).

Then `p` does not divide the exponent of `θ`, i.e. `ℤ[θ]` is `p`-maximal.

Taking `φ = X - C r` recovers `RingOfIntegers.not_dvd_exponent_of_sq_not_dvd_eval`. -/
theorem not_dvd_exponent_of_double_factor (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hodd : p ≠ 2) {φ A B G : ℤ[X]}
    (hfeq : minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ 2 * G)
    (hφmem : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ φ ∈ 𝔪)
    (hAout : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ A ∉ 𝔪)
    (hGout : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ G ∉ 𝔪)
    (hφ'out : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ (derivative φ) ∉ 𝔪) :
    ¬p ∣ exponent θ := by
  rw [not_dvd_exponent_iff_conductor_sup_span_eq_top]
  by_contra hsup
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hsup
  have hcond : conductor ℤ θ ≤ 𝔪 := le_trans le_sup_left hle
  have hpmem : (p : 𝓞 K) ∈ 𝔪 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hpm : ¬p ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  exact absurd_of_multiple_factor_at hθ le_rfl hpm hfeq h𝔪 hcond hpmem
    (hφmem 𝔪 h𝔪 hcond hpmem) (hAout 𝔪 h𝔪 hcond hpmem) (hGout 𝔪 h𝔪 hcond hpmem)
    (hφ'out 𝔪 h𝔪 hcond hpmem)

/-- **Maximality at several double factors.**  The criterion in the form needed when `f`
has more than one repeated factor modulo `p`: it is enough that at each maximal ideal `𝔪`
containing `p` and the conductor *some* double factor `φ` be available, and the factor may
vary with `𝔪`.  For a single `φ` this is
`RingOfIntegers.not_dvd_exponent_of_double_factor`. -/
theorem not_dvd_exponent_of_exists_double_factor (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hodd : p ≠ 2)
    (H : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      ∃ φ A B G : ℤ[X], minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ 2 * G ∧
        aeval θ φ ∈ 𝔪 ∧ aeval θ A ∉ 𝔪 ∧ aeval θ G ∉ 𝔪 ∧ aeval θ (derivative φ) ∉ 𝔪) :
    ¬p ∣ exponent θ := by
  rw [not_dvd_exponent_iff_conductor_sup_span_eq_top]
  by_contra hsup
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hsup
  have hcond : conductor ℤ θ ≤ 𝔪 := le_trans le_sup_left hle
  have hpmem : (p : 𝓞 K) ∈ 𝔪 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨φ, A, B, G, hfeq, h1, h2, h3, h4⟩ := H 𝔪 h𝔪 hcond hpmem
  have hpm : ¬p ∣ 2 := fun h => hodd ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp h)
  exact absurd_of_multiple_factor_at hθ le_rfl hpm hfeq h𝔪 hcond hpmem h1 h2 h3 h4


omit hp in
/-- **Locating the repeated factor.**  If `u f + v f' ≡ φ (mod p)` in `ℤ[X]`, then
`φ(θ)` lies in every maximal ideal containing `p` and the conductor of `θ`.  Over `𝔽 p`
the hypothesis says that `φ` is a multiple of `gcd (f, f')`, which is how the repeated
factors are found in practice; for `φ = X - C r` this is the Bézout form of hypothesis
(iii) of `RingOfIntegers.not_dvd_exponent_of_sq_not_dvd_eval`. -/
theorem aeval_mem_of_bezout (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) {φ u v w : ℤ[X]}
    (hbez : u * minpoly ℤ θ + v * derivative (minpoly ℤ θ) - φ = C (p : ℤ) * w)
    {𝔪 : Ideal (𝓞 K)} (hcond : conductor ℤ θ ≤ 𝔪) (hpmem : (p : 𝓞 K) ∈ 𝔪) :
    aeval θ φ ∈ 𝔪 := by
  have h := congrArg (aeval θ) hbez
  simp only [map_add, map_sub, map_mul, map_natCast, minpoly.aeval, mul_zero, zero_add] at h
  have hf' : aeval θ (derivative (minpoly ℤ θ)) ∈ 𝔪 :=
    hcond (aeval_derivative_minpoly_mem_conductor hθ)
  have heq : aeval θ φ =
      aeval θ v * aeval θ (derivative (minpoly ℤ θ)) - (p : 𝓞 K) * aeval θ w := by
    linear_combination -h
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hf') (Ideal.mul_mem_right _ _ hpmem)

/-- **The double-factor criterion, in checkable form.**  All four hypotheses of
`RingOfIntegers.not_dvd_exponent_of_double_factor` are supplied by polynomial identities
over `ℤ`: one locating the repeated factor `φ`, and three coprimality certificates saying
that `φ` is coprime modulo `p` to `A` (the criterion), to `G` (multiplicity exactly two)
and to `φ'` (separability). -/
theorem not_dvd_exponent_of_double_factor_of_bezout (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hodd : p ≠ 2) {φ A B G : ℤ[X]}
    (hfeq : minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ 2 * G)
    (hloc : ∃ u v w : ℤ[X],
      u * minpoly ℤ θ + v * derivative (minpoly ℤ θ) - φ = C (p : ℤ) * w)
    (hA : ∃ u v w : ℤ[X], u * φ + v * A - 1 = C (p : ℤ) * w)
    (hG : ∃ u v w : ℤ[X], u * φ + v * G - 1 = C (p : ℤ) * w)
    (hd : ∃ u v w : ℤ[X], u * φ + v * derivative φ - 1 = C (p : ℤ) * w) :
    ¬p ∣ exponent θ := by
  obtain ⟨u₀, v₀, w₀, hloc⟩ := hloc
  obtain ⟨u₁, v₁, w₁, hA⟩ := hA
  obtain ⟨u₂, v₂, w₂, hG⟩ := hG
  obtain ⟨u₃, v₃, w₃, hd⟩ := hd
  have hmem : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ φ ∈ 𝔪 := fun _ _ hcond hpmem => aeval_mem_of_bezout hθ hloc hcond hpmem
  exact not_dvd_exponent_of_double_factor hθ hodd hfeq hmem
    (fun 𝔪 h𝔪 hcond hpmem =>
      notMem_of_bezout h𝔪 hpmem (hmem 𝔪 h𝔪 hcond hpmem) hA)
    (fun 𝔪 h𝔪 hcond hpmem =>
      notMem_of_bezout h𝔪 hpmem (hmem 𝔪 h𝔪 hcond hpmem) hG)
    (fun 𝔪 h𝔪 hcond hpmem =>
      notMem_of_bezout h𝔪 hpmem (hmem 𝔪 h𝔪 hcond hpmem) hd)

/-- A polynomial over `ℤ` reduces to `0` modulo `p` exactly when `p` divides it
coefficientwise, that is, when it is `p` times a polynomial over `ℤ`.  This is the kernel
of `ℤ[X] → 𝔽 p [X]`, and it is what turns an identity in `𝔽 p [X]` into one over `ℤ`. -/
theorem map_intCast_eq_zero_iff {q : ℤ[X]} :
    q.map (Int.castRingHom (ZMod p)) = 0 ↔ ∃ w : ℤ[X], q = C (p : ℤ) * w := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · intro h
    obtain ⟨w, hw⟩ : C (p : ℤ) ∣ q := by
      rw [Polynomial.C_dvd_iff_dvd_coeff]
      intro i
      have hi := congrArg (fun r : (ZMod p)[X] => r.coeff i) h
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero, Int.coe_castRingHom] at hi
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (q.coeff i) p).mp hi
    exact ⟨w, hw⟩
  · rintro ⟨w, rfl⟩
    simp [Polynomial.map_mul]

/-- **From coprimality modulo `p` to a Bézout certificate.**  If `φ` and `q` are coprime in
`𝔽 p [X]`, then `u φ + v q - 1 = p w` for some `u, v, w ∈ ℤ[X]`, which is the hypothesis of
`RingOfIntegers.notMem_of_bezout`. -/
theorem exists_bezout_of_isCoprime {φ q : ℤ[X]}
    (h : IsCoprime (φ.map (Int.castRingHom (ZMod p))) (q.map (Int.castRingHom (ZMod p)))) :
    ∃ u v w : ℤ[X], u * φ + v * q - 1 = C (p : ℤ) * w := by
  have hsurj : Function.Surjective ⇑(Int.castRingHom (ZMod p)) := ZMod.intCast_surjective
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨u, hu⟩ := Polynomial.map_surjective _ hsurj a
  obtain ⟨v, hv⟩ := Polynomial.map_surjective _ hsurj b
  obtain ⟨w, hw⟩ := map_intCast_eq_zero_iff.mp
    (show (u * φ + v * q - 1).map (Int.castRingHom (ZMod p)) = 0 by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        Polynomial.map_one, hu, hv, hab, sub_self])
  exact ⟨u, v, w, hw⟩

/-- **From a greatest common divisor modulo `p` to a Bézout certificate.**  If
`gcd (f, f') = φ` in `𝔽 p [X]`, then `u f + v f' - φ = p w` for some `u, v, w ∈ ℤ[X]`, which
is the hypothesis of `RingOfIntegers.aeval_mem_of_bezout`.  This is how the repeated factor
is located in practice: one Euclidean algorithm in `𝔽 p [X]`. -/
theorem exists_bezout_of_gcd_eq {f φ : ℤ[X]}
    (h : EuclideanDomain.gcd (f.map (Int.castRingHom (ZMod p)))
          ((derivative f).map (Int.castRingHom (ZMod p))) = φ.map (Int.castRingHom (ZMod p))) :
    ∃ u v w : ℤ[X], u * f + v * derivative f - φ = C (p : ℤ) * w := by
  have hsurj : Function.Surjective ⇑(Int.castRingHom (ZMod p)) := ZMod.intCast_surjective
  set fbar := f.map (Int.castRingHom (ZMod p)) with hfbar
  set fbar' := (derivative f).map (Int.castRingHom (ZMod p)) with hfbar'
  obtain ⟨u, hu⟩ := Polynomial.map_surjective _ hsurj (EuclideanDomain.gcdA fbar fbar')
  obtain ⟨v, hv⟩ := Polynomial.map_surjective _ hsurj (EuclideanDomain.gcdB fbar fbar')
  obtain ⟨w, hw⟩ := map_intCast_eq_zero_iff.mp
    (show (u * f + v * derivative f - φ).map (Int.castRingHom (ZMod p)) = 0 by
      rw [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul,
        hu, hv, ← hfbar, ← hfbar', ← h, EuclideanDomain.gcd_eq_gcd_ab]
      ring)
  exact ⟨u, v, w, hw⟩


/-- **The double-factor criterion as a computation in `𝔽 p [X]`.**  Let `p` be odd and
suppose `f = p A + p B φ + φ ^ 2 G`.  If `φ` is the greatest common divisor of `f` and `f'`
modulo `p`, and is coprime modulo `p` to `A`, to `G` and to `φ'`, then `ℤ[θ]` is
`p`-maximal.  Every hypothesis is a statement about polynomials over `𝔽 p`; no maximal
ideal of `𝓞 K` appears.

For `φ = X - C r` of degree one this is the `gcd` form of the double-root criterion: `φ`
coprime to `A` is `p ^ 2 ∤ f(r)`, and `φ` coprime to `G` is `p ∤ f''(r)`. -/
theorem not_dvd_exponent_of_double_factor_of_gcd (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hodd : p ≠ 2) {φ A B G : ℤ[X]}
    (hfeq : minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ 2 * G)
    (hgcd : EuclideanDomain.gcd ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))
        ((derivative (minpoly ℤ θ)).map (Int.castRingHom (ZMod p)))
      = φ.map (Int.castRingHom (ZMod p)))
    (hA : IsCoprime (φ.map (Int.castRingHom (ZMod p))) (A.map (Int.castRingHom (ZMod p))))
    (hG : IsCoprime (φ.map (Int.castRingHom (ZMod p))) (G.map (Int.castRingHom (ZMod p))))
    (hd : IsCoprime (φ.map (Int.castRingHom (ZMod p)))
      ((derivative φ).map (Int.castRingHom (ZMod p)))) :
    ¬p ∣ exponent θ :=
  not_dvd_exponent_of_double_factor_of_bezout hθ hodd hfeq
    (exists_bezout_of_gcd_eq hgcd) (exists_bezout_of_isCoprime hA)
    (exists_bezout_of_isCoprime hG) (exists_bezout_of_isCoprime hd)


omit [NumberField K] in
/-- A maximal ideal containing `φ₁(θ) ⋯ φ_s(θ)` contains one of the `φ_i(θ)`. -/
private theorem exists_mem_of_aeval_prod_mem {𝔪 : Ideal (𝓞 K)} (h𝔪 : 𝔪.IsMaximal) :
    ∀ l : List ℤ[X], aeval θ l.prod ∈ 𝔪 → ∃ φ ∈ l, aeval θ φ ∈ 𝔪 := by
  intro l
  induction l with
  | nil =>
    intro h
    simp only [List.prod_nil, map_one] at h
    exact absurd ((Ideal.eq_top_iff_one _).mpr h) h𝔪.ne_top
  | cons a t ih =>
    intro h
    rw [List.prod_cons, map_mul] at h
    rcases h𝔪.isPrime.mem_or_mem h with h1 | h2
    · exact ⟨a, by simp, h1⟩
    · obtain ⟨φ, hφ, hm⟩ := ih h2
      exact ⟨φ, by simp [hφ], hm⟩

/-- **Several repeated factors, as a computation in `𝔽 p [X]`.**  Let `p` be odd and let
`Φ = [φ₁, …, φ_s]` be monic lifts of the repeated irreducible factors of `f` modulo `p`,
so that their product is the greatest common divisor of `f` and `f'` modulo `p`.  If each
`φ_i` admits a decomposition `f = p A_i + p B_i φ_i + φ_i ^ 2 G_i` in which `φ_i` is
coprime modulo `p` to `A_i`, to `G_i` and to `φ_i'`, then `ℤ[θ]` is `p`-maximal.

This is the criterion in the form in which it is used: one Euclidean algorithm produces
`gcd (f, f')`, its irreducible factors are the `φ_i`, and the coprimality of `φ_i` with
`G_i` says that `φ_i` occurs in `f` to multiplicity exactly two. -/
theorem not_dvd_exponent_of_double_factors_of_gcd (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hodd : p ≠ 2) {Φ : List ℤ[X]}
    (hgcd : EuclideanDomain.gcd ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))
        ((derivative (minpoly ℤ θ)).map (Int.castRingHom (ZMod p)))
      = Φ.prod.map (Int.castRingHom (ZMod p)))
    (hΦ : ∀ φ ∈ Φ, ∃ A B G : ℤ[X],
      minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ 2 * G ∧
        IsCoprime (φ.map (Int.castRingHom (ZMod p))) (A.map (Int.castRingHom (ZMod p))) ∧
        IsCoprime (φ.map (Int.castRingHom (ZMod p))) (G.map (Int.castRingHom (ZMod p))) ∧
        IsCoprime (φ.map (Int.castRingHom (ZMod p)))
          ((derivative φ).map (Int.castRingHom (ZMod p)))) :
    ¬p ∣ exponent θ := by
  obtain ⟨u, v, w, hbez⟩ := exists_bezout_of_gcd_eq hgcd
  refine not_dvd_exponent_of_exists_double_factor hθ hodd (fun 𝔪 h𝔪 hcond hpmem => ?_)
  obtain ⟨φ, hφΦ, hφmem⟩ :=
    exists_mem_of_aeval_prod_mem h𝔪 Φ (aeval_mem_of_bezout hθ hbez hcond hpmem)
  obtain ⟨A, B, G, hfeq, hA, hG, hd⟩ := hΦ φ hφΦ
  obtain ⟨u₁, v₁, w₁, hA'⟩ := exists_bezout_of_isCoprime hA
  obtain ⟨u₂, v₂, w₂, hG'⟩ := exists_bezout_of_isCoprime hG
  obtain ⟨u₃, v₃, w₃, hd'⟩ := exists_bezout_of_isCoprime hd
  exact ⟨φ, A, B, G, hfeq, hφmem, notMem_of_bezout h𝔪 hpmem hφmem hA',
    notMem_of_bezout h𝔪 hpmem hφmem hG', notMem_of_bezout h𝔪 hpmem hφmem hd'⟩

/-- `X ^ 4 + 2 X ^ 3 + 5 X ^ 2 + 4 X + 7` is not monogenic: `2` divides the index.

The point of the example is that the double-*root* criterion
`RingOfIntegers.dvd_exponent_of_sq_dvd_eval` cannot see this, at any prime and at any
`r ∈ ℤ`.  The discriminant is `2 ^ 4 * 3 ^ 2 * 97`, so only `2` and `3` can divide the
index; modulo `2` the reduction is `(X ^ 2 + X + 1) ^ 2` and modulo `3` it is
`(X ^ 2 + X + 2) ^ 2`, and neither repeated factor has a root in the prime field.  The
repeated factor being of degree two, the double-*factor* lemma applies: with
`φ = X ^ 2 + X + 1` one has `f = φ ^ 2 + 2 φ + 4`, that is, `g = k = t = 1` in
`RingOfIntegers.dvd_exponent_of_sq_factor`. -/
theorem dvd_exponent_of_minpoly_eq_quartic
    (hθ : minpoly ℤ θ = X ^ 4 + C 2 * X ^ 3 + C 5 * X ^ 2 + C 4 * X + C 7) :
    2 ∣ exponent θ := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine dvd_exponent_of_sq_factor (h := X ^ 2 + X + 1) (g := 1) (k := 1) (t := 1) ?_ ?_ ?_
  · rw [mul_one]; monicity!
  · rw [hθ, mul_one]
    have h1 : (X ^ 2 + X + 1 : ℤ[X]).natDegree = 2 := by compute_degree!
    have h2 : (X ^ 4 + C 2 * X ^ 3 + C 5 * X ^ 2 + C 4 * X + C 7 : ℤ[X]).natDegree = 4 := by
      compute_degree!
    rw [h1, h2]; norm_num
  · rw [hθ]; simp only [Nat.cast_ofNat, map_ofNat]; ring

/-- **Maximality at a factor of multiplicity `m`.**  Let `f` be the minimal polynomial of
`θ`, let `m ≥ 2` and let `p` be a prime not dividing `m`.  Suppose
`f = p A + p B φ + φ ^ m * G` with `φ` monic, and that at every maximal ideal `𝔪`
containing `p` and the conductor of `θ`: `φ(θ) ∈ 𝔪`, `A(θ) ∉ 𝔪` (the criterion),
`G(θ) ∉ 𝔪` (`φ` occurs to multiplicity exactly `m`) and `φ'(θ) ∉ 𝔪`.  Then `ℤ[θ]` is
`p`-maximal.

`RingOfIntegers.not_dvd_exponent_of_double_factor` is the case `m = 2`, where `p ∤ m` reads
`p ≠ 2`.  The hypothesis `p ∤ m` is what the proof needs: it makes
`m π ^ (m-1) φ'(θ) G(θ)` the term of least valuation in `f'(θ)`. -/
theorem not_dvd_exponent_of_multiple_factor (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {m : ℕ} (hm : 2 ≤ m) (hpm : ¬ p ∣ m) {φ A B G : ℤ[X]}
    (hfeq : minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ m * G)
    (hφmem : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ φ ∈ 𝔪)
    (hAout : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ A ∉ 𝔪)
    (hGout : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ G ∉ 𝔪)
    (hφ'out : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      aeval θ (derivative φ) ∉ 𝔪) :
    ¬p ∣ exponent θ := by
  rw [not_dvd_exponent_iff_conductor_sup_span_eq_top]
  by_contra hsup
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hsup
  have hcond : conductor ℤ θ ≤ 𝔪 := le_trans le_sup_left hle
  have hpmem : (p : 𝓞 K) ∈ 𝔪 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  exact absurd_of_multiple_factor_at hθ hm hpm hfeq h𝔪 hcond hpmem
    (hφmem 𝔪 h𝔪 hcond hpmem) (hAout 𝔪 h𝔪 hcond hpmem) (hGout 𝔪 h𝔪 hcond hpmem)
    (hφ'out 𝔪 h𝔪 hcond hpmem)

/-- **Several repeated factors, of several multiplicities.**  It is enough that at each
maximal ideal `𝔪` containing `p` and the conductor *some* factor `φ`, of some multiplicity
`m ≥ 2` with `p ∤ m`, be available; both may vary with `𝔪`. -/
theorem not_dvd_exponent_of_exists_multiple_factor (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (H : ∀ 𝔪 : Ideal (𝓞 K), 𝔪.IsMaximal → conductor ℤ θ ≤ 𝔪 → (p : 𝓞 K) ∈ 𝔪 →
      ∃ (m : ℕ) (φ A B G : ℤ[X]), 2 ≤ m ∧ ¬ p ∣ m ∧
        minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ m * G ∧
        aeval θ φ ∈ 𝔪 ∧ aeval θ A ∉ 𝔪 ∧ aeval θ G ∉ 𝔪 ∧ aeval θ (derivative φ) ∉ 𝔪) :
    ¬p ∣ exponent θ := by
  rw [not_dvd_exponent_iff_conductor_sup_span_eq_top]
  by_contra hsup
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hsup
  have hcond : conductor ℤ θ ≤ 𝔪 := le_trans le_sup_left hle
  have hpmem : (p : 𝓞 K) ∈ 𝔪 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  obtain ⟨m, φ, A, B, G, hm, hpm, hfeq, h1, h2, h3, h4⟩ := H 𝔪 h𝔪 hcond hpmem
  exact absurd_of_multiple_factor_at hθ hm hpm hfeq h𝔪 hcond hpmem h1 h2 h3 h4

/-- **The criterion in `𝔽 p [X]`, at arbitrary multiplicities.**  Let `Φ` be a list of monic
lifts whose product is `gcd (f, f')` modulo `p` — each repeated factor `φ_i` repeated
`m_i - 1` times — and suppose each `φ ∈ Φ` carries a decomposition
`f = p A + p B φ + φ ^ m * G` with `2 ≤ m`, `p ∤ m`, and `φ` coprime modulo `p` to `A`, to
`G` and to `φ'`.  Then `ℤ[θ]` is `p`-maximal.  Every hypothesis is a computation in
`𝔽 p [X]`. -/
theorem not_dvd_exponent_of_multiple_factors_of_gcd (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    {Φ : List ℤ[X]}
    (hgcd : EuclideanDomain.gcd ((minpoly ℤ θ).map (Int.castRingHom (ZMod p)))
        ((derivative (minpoly ℤ θ)).map (Int.castRingHom (ZMod p)))
      = Φ.prod.map (Int.castRingHom (ZMod p)))
    (hΦ : ∀ φ ∈ Φ, ∃ (m : ℕ) (A B G : ℤ[X]), 2 ≤ m ∧ ¬ p ∣ m ∧
      minpoly ℤ θ = C (p : ℤ) * A + C (p : ℤ) * B * φ + φ ^ m * G ∧
        IsCoprime (φ.map (Int.castRingHom (ZMod p))) (A.map (Int.castRingHom (ZMod p))) ∧
        IsCoprime (φ.map (Int.castRingHom (ZMod p))) (G.map (Int.castRingHom (ZMod p))) ∧
        IsCoprime (φ.map (Int.castRingHom (ZMod p)))
          ((derivative φ).map (Int.castRingHom (ZMod p)))) :
    ¬p ∣ exponent θ := by
  obtain ⟨u, v, w, hbez⟩ := exists_bezout_of_gcd_eq hgcd
  refine not_dvd_exponent_of_exists_multiple_factor hθ (fun 𝔪 h𝔪 hcond hpmem => ?_)
  obtain ⟨φ, hφΦ, hφmem⟩ :=
    exists_mem_of_aeval_prod_mem h𝔪 Φ (aeval_mem_of_bezout hθ hbez hcond hpmem)
  obtain ⟨m, A, B, G, hm, hpm, hfeq, hA, hG, hd⟩ := hΦ φ hφΦ
  obtain ⟨u₁, v₁, w₁, hA'⟩ := exists_bezout_of_isCoprime hA
  obtain ⟨u₂, v₂, w₂, hG'⟩ := exists_bezout_of_isCoprime hG
  obtain ⟨u₃, v₃, w₃, hd'⟩ := exists_bezout_of_isCoprime hd
  exact ⟨m, φ, A, B, G, hm, hpm, hfeq, hφmem, notMem_of_bezout h𝔪 hpmem hφmem hA',
    notMem_of_bezout h𝔪 hpmem hφmem hG', notMem_of_bezout h𝔪 hpmem hφmem hd'⟩

end RingOfIntegers
