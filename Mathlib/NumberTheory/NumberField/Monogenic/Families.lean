/-
Copyright (c) 2026 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
module

public import Mathlib.NumberTheory.NumberField.Monogenic.DoubleRoot

/-!
# A Bézout form of the double-root criterion, and infinite families

Let `K` be a number field, `θ : 𝓞 K` with minimal polynomial `f` over `ℤ`, and `p` a
rational prime.  Hypothesis (iii) of the sufficiency criterion
`RingOfIntegers.not_dvd_exponent_of_sq_not_dvd_eval` is a condition on the maximal ideals
of `𝓞 K`.  This file shows that it follows from a single Bézout identity in `𝔽 p [X]`,
which makes the criterion checkable by inspection, and applies the resulting statements to
three explicit families of polynomials.

## Main results

* `RingOfIntegers.sub_mem_of_bezout`: if `u f + v f' ≡ X - r (mod p)` for some
  `u, v ∈ ℤ[X]`, then `θ - r` lies in every maximal ideal containing `p` and the conductor
  of `θ`; that is, hypothesis (iii) holds.  This is the case
  `gcd (f mod p, f' mod p) = X - r`.
* `RingOfIntegers.not_dvd_exponent_of_bezout_one`: if `u f + v f' ≡ 1 (mod p)` (that is,
  `f mod p` is separable), then `ℤ[θ]` is `p`-maximal.
* `RingOfIntegers.dvd_exponent_iff_of_bezout`: the two-sided criterion: under the Bézout
  identity for `X - r`, together with `p ∣ f'(r)` and `p ∤ f''(r)`,
  `p ∣ [𝓞 K : ℤ[θ]] ↔ p ^ 2 ∣ f(r)`.
* `NumberField.Families.dvd_exponent_of_minpoly_eq_eisenstein`: the family
  `X ^ n + q k X ^ m + p ^ 2 q` (`2 ≤ m < n`) is never monogenic, `p` dividing the index.
* `NumberField.Families.dvd_exponent_of_minpoly_eq_quadrinomial`: the family
  `X ^ n + a X ^ 2 + 2 B X + c` with `B ^ 2 = a c` is never monogenic at a prime `p` with
  `p ∣ c` and `p ∤ a`.
* `NumberField.Families.dvd_exponent_of_minpoly_eq_shifted`: the family
  `X ^ n + (p s - n r ^ (n - 1)) X + ((n - 1) r ^ n - p s r + p ^ 2 t)`, whose obstruction
  sits at `r` and is invisible in the coefficients, is never monogenic.
* `NumberField.Families.Trinomial.dvd_exponent_iff`: for a trinomial `X ^ n + a X + b` and
  a prime `p` with `p ∤ n (n - 1) a`, an explicit Bézout certificate is available, and
  `p ∣ [𝓞 K : ℤ[θ]] ↔ p ^ 2 ∣ f(r)` at the explicit point `r`.
-/

@[expose] public section

noncomputable section

open Polynomial NumberField Ideal

namespace RingOfIntegers

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {p : ℕ} [hp : Fact p.Prime] {r : ℤ}

omit hp in
/-- **The Bézout form of hypothesis (iii).**  If `u f + v f' - (X - r) = p w` in `ℤ[X]`,
where `f` is the minimal polynomial of `θ`, then `θ - r` belongs to every maximal ideal
`𝔪` of `𝓞 K` containing `p` and the conductor of `θ`.

This is the situation `gcd (f mod p, f' mod p) = X - r` in `𝔽 p [X]`: the residue of `θ`
in `𝓞 K / 𝔪` is a common root of `f` and `f'` modulo `p`, hence equals the residue of
`r`. -/
theorem sub_mem_of_bezout (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) {u v w : ℤ[X]}
    (hbez : u * minpoly ℤ θ + v * derivative (minpoly ℤ θ) - (X - C r) = C (p : ℤ) * w)
    {𝔪 : Ideal (𝓞 K)} (hcond : conductor ℤ θ ≤ 𝔪) (hpmem : (p : 𝓞 K) ∈ 𝔪) :
    θ - (r : 𝓞 K) ∈ 𝔪 := by
  have h := congrArg (aeval θ) hbez
  simp only [map_add, map_sub, map_mul, aeval_X, eq_intCast, map_intCast, map_natCast,
    minpoly.aeval, mul_zero, zero_add] at h
  have hf' : aeval θ (derivative (minpoly ℤ θ)) ∈ 𝔪 :=
    hcond (aeval_derivative_minpoly_mem_conductor hθ)
  have heq : θ - (r : 𝓞 K) =
      aeval θ v * aeval θ (derivative (minpoly ℤ θ)) - (p : 𝓞 K) * aeval θ w := by
    linear_combination -h
  rw [heq]
  exact sub_mem (Ideal.mul_mem_left _ _ hf') (Ideal.mul_mem_right _ _ hpmem)

/-- **Separable reduction implies `p`-maximality.**  If `u f + v f' - 1 = p w` in `ℤ[X]`
(that is, `gcd (f mod p, f' mod p) = 1`), then `p` does not divide the exponent of `θ`. -/
theorem not_dvd_exponent_of_bezout_one (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) {u v w : ℤ[X]}
    (hbez : u * minpoly ℤ θ + v * derivative (minpoly ℤ θ) - 1 = C (p : ℤ) * w) :
    ¬p ∣ exponent θ := by
  rw [not_dvd_exponent_iff_conductor_sup_span_eq_top]
  by_contra hsup
  obtain ⟨𝔪, h𝔪, hle⟩ := Ideal.exists_le_maximal _ hsup
  have hcond : conductor ℤ θ ≤ 𝔪 := le_trans le_sup_left hle
  have hpmem : (p : 𝓞 K) ∈ 𝔪 := hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))
  have hf' : aeval θ (derivative (minpoly ℤ θ)) ∈ 𝔪 :=
    hcond (aeval_derivative_minpoly_mem_conductor hθ)
  have h := congrArg (aeval θ) hbez
  simp only [map_add, map_sub, map_mul, map_one, map_natCast, minpoly.aeval, mul_zero,
    zero_add] at h
  have hone : (1 : 𝓞 K) =
      aeval θ v * aeval θ (derivative (minpoly ℤ θ)) - (p : 𝓞 K) * aeval θ w := by
    linear_combination -h
  exact h𝔪.ne_top ((Ideal.eq_top_iff_one _).mpr
    (hone ▸ sub_mem (Ideal.mul_mem_left _ _ hf') (Ideal.mul_mem_right _ _ hpmem)))

/-- **The two-sided criterion at a tame double root.**  Suppose `u f + v f' ≡ X - r`
modulo `p`, that `r` is a root of `f'` modulo `p`, and that `p ∤ f''(r)`.  Then
`p` divides the index `[𝓞 K : ℤ[θ]]` if and only if `p ^ 2 ∣ f(r)`.

Together with `not_dvd_exponent_of_bezout_one` this decides `p`-maximality from one
computation of `gcd (f mod p, f' mod p)` and one evaluation of `f`. -/
theorem dvd_exponent_iff_of_bezout (hθ : Algebra.adjoin ℚ {(θ : K)} = ⊤) {u v w : ℤ[X]}
    (hbez : u * minpoly ℤ θ + v * derivative (minpoly ℤ θ) - (X - C r) = C (p : ℤ) * w)
    (hdeg : 2 ≤ (minpoly ℤ θ).natDegree)
    (h₁ : (p : ℤ) ∣ (derivative (minpoly ℤ θ)).eval r)
    (h'' : ¬(p : ℤ) ∣ (derivative (derivative (minpoly ℤ θ))).eval r) :
    p ∣ exponent θ ↔ (p : ℤ) ^ 2 ∣ (minpoly ℤ θ).eval r := by
  refine ⟨fun h => by_contra fun h₂ => ?_, fun h₀ => dvd_exponent_of_sq_dvd_eval hdeg h₀ h₁⟩
  exact not_dvd_exponent_of_sq_not_dvd_eval hθ h₂ h''
    (fun _ _ hcond hpmem => sub_mem_of_bezout hθ hbez hcond hpmem) h

end RingOfIntegers

namespace NumberField.Families

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K} {p : ℕ} [hp : Fact p.Prime]

/-! ### Degree bookkeeping -/

private theorem natDegree_X_pow_add {n : ℕ} {q : ℤ[X]} (hq : q.degree < (n : WithBot ℕ)) :
    (X ^ n + q : ℤ[X]).natDegree = n :=
  Polynomial.natDegree_eq_of_degree_eq_some (by
    rw [Polynomial.degree_add_eq_left_of_degree_lt (by rwa [Polynomial.degree_X_pow]),
      Polynomial.degree_X_pow])

/-! ### Family 1: an obstruction in the constant term

`X ^ n + q k X ^ m + p ^ 2 q` with `2 ≤ m < n` and `q ≠ p` prime is Eisenstein at `q`, and
`0` is a double root modulo `p` with `p ^ 2 ∣ f(0)`. -/

/-- **Family 1.**  If the minimal polynomial of `θ` is `X ^ n + c X ^ m + d` with
`2 ≤ m < n`, `p ^ 2 ∣ d`, then `p` divides the index `[𝓞 K : ℤ[θ]]`; in particular
`ℤ[θ] ≠ 𝓞 K`.  (The linear coefficient vanishes, so the condition `p ∣ f'(0)` is
automatic.) -/
theorem dvd_exponent_of_minpoly_eq_eisenstein {n m : ℕ} {c d : ℤ} (hm : 2 ≤ m) (hmn : m < n)
    (hd : (p : ℤ) ^ 2 ∣ d)
    (hθ : minpoly ℤ θ = X ^ n + (C c * X ^ m + C d)) :
    p ∣ RingOfIntegers.exponent θ := by
  have hn : 3 ≤ n := by omega
  have htail : (C c * X ^ m + C d : ℤ[X]).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le m c) (by exact_mod_cast hmn)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < n by omega))
  refine RingOfIntegers.dvd_exponent_of_sq_dvd_eval (r := 0) ?_ ?_ ?_
  · rw [hθ, natDegree_X_pow_add htail]; omega
  · rw [hθ]
    simpa [zero_pow (show n ≠ 0 by omega), zero_pow (show m ≠ 0 by omega)] using hd
  · rw [hθ]
    simp [derivative_add, derivative_X_pow,
      zero_pow (show n - 1 ≠ 0 by omega), zero_pow (show m - 1 ≠ 0 by omega)]

/-! ### The quadrinomial family `X ^ n + a X ^ 2 + 2 B X + c` with `B ^ 2 = a c`

Here the repeated root at `0` is forced by the relation `B ^ 2 = a c` together with
`p ∣ c` and `p ∤ a`, with no congruence condition on the parameters. -/

/-- **The quadrinomial family.**  Let `f = X ^ n + a X ^ 2 + 2 B X + c` with `B ^ 2 = a c`
be the minimal polynomial of `θ`, and let `p` be a prime with `p ∣ c` and `p ∤ a`.  Then
`p` divides the index `[𝓞 K : ℤ[θ]]`; in particular `ℤ[θ] ≠ 𝓞 K`. -/
theorem dvd_exponent_of_minpoly_eq_quadrinomial {n : ℕ} {a B c : ℤ} (hn : 3 ≤ n)
    (hB : B ^ 2 = a * c) (hpc : (p : ℤ) ∣ c) (hpa : ¬(p : ℤ) ∣ a)
    (hθ : minpoly ℤ θ = X ^ n + (C a * X ^ 2 + C (2 * B) * X + C c)) :
    p ∣ RingOfIntegers.exponent θ := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hpB : (p : ℤ) ∣ B := hpp.dvd_of_dvd_pow (n := 2) (by rw [hB]; exact hpc.mul_left a)
  have hpc2 : (p : ℤ) ^ 2 ∣ c := by
    have h1 : (p : ℤ) ^ 2 ∣ a * c := by rw [← hB]; exact pow_dvd_pow_of_dvd hpB 2
    exact ((hpp.coprime_iff_not_dvd.mpr hpa).pow_left).dvd_of_dvd_mul_left h1
  have htail : (C a * X ^ 2 + C (2 * B) * X + C c : ℤ[X]).degree < (n : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_pow_le 2 a)
          (by exact_mod_cast (show 2 < n by omega))
      · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (2 * B))
          (by exact_mod_cast (show 1 < n by omega))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < n by omega))
  refine RingOfIntegers.dvd_exponent_of_sq_dvd_eval (r := 0) ?_ ?_ ?_
  · rw [hθ, natDegree_X_pow_add htail]; omega
  · rw [hθ]
    simpa [zero_pow (show n ≠ 0 by omega)] using hpc2
  · rw [hθ]
    simpa [derivative_add, derivative_C_mul, derivative_X_pow,
      zero_pow (show n - 1 ≠ 0 by omega)] using hpB.mul_left 2

/-- `X ^ 5 + X ^ 2 + 6 X + 9` is not monogenic: `3` divides the index.  Here `B ^ 2 = a c`
with `a = 1`, `B = 3`, `c = 9`, and the verification is `f(0) = 9`, `f'(0) = 6`. -/
theorem example_quadrinomial
    (hθ : minpoly ℤ θ = X ^ 5 + (C 1 * X ^ 2 + C (2 * 3) * X + C 9)) :
    3 ∣ RingOfIntegers.exponent θ := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact dvd_exponent_of_minpoly_eq_quadrinomial (by norm_num) (by norm_num) (by norm_num)
    (by decide) hθ

/-! ### Family 2: an obstruction invisible in the coefficients

For `r, s, t ∈ ℤ` the polynomial
`X ^ (j + 2) + (p s - (j + 2) r ^ (j + 1)) X + ((j + 1) r ^ (j + 2) - p s r + p ^ 2 t)`
satisfies `f(r) = p ^ 2 t` and `f'(r) = p s`, while no coefficient need be divisible
by `p ^ 2`. -/

/-- **Family 2.** -/
theorem dvd_exponent_of_minpoly_eq_shifted {j : ℕ} {r s t : ℤ}
    (hθ : minpoly ℤ θ = X ^ (j + 2) +
      (C ((p : ℤ) * s - ((j : ℤ) + 2) * r ^ (j + 1)) * X +
        C (((j : ℤ) + 1) * r ^ (j + 2) - (p : ℤ) * s * r + (p : ℤ) ^ 2 * t))) :
    p ∣ RingOfIntegers.exponent θ := by
  set a : ℤ := (p : ℤ) * s - ((j : ℤ) + 2) * r ^ (j + 1) with ha
  set b : ℤ := ((j : ℤ) + 1) * r ^ (j + 2) - (p : ℤ) * s * r + (p : ℤ) ^ 2 * t with hb
  have htail : (C a * X + C b : ℤ[X]).degree < ((j + 2 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a)
        (by exact_mod_cast (show 1 < j + 2 by omega))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < j + 2 by omega))
  refine RingOfIntegers.dvd_exponent_of_sq_dvd_eval (r := r) ?_ ?_ ?_
  · rw [hθ, natDegree_X_pow_add htail]; omega
  · rw [hθ]
    refine ⟨t, ?_⟩
    simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, ha, hb]
    ring
  · rw [hθ]
    refine ⟨s, ?_⟩
    simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C,
      mul_one, add_zero, eval_add, eval_mul, eval_pow, eval_C, eval_X, ha]
    push_cast
    ring

/-! ### Family 3: trinomials `X ^ n + a X + b`, in both directions -/

namespace Trinomial

/-- The collapse identity for a trinomial: `(n) f - X f' = a (n - 1) X + n b`, with
`n = i + 2`.  It is the analogue, for `X ^ n + a X + b`, of the identity used for
`X ^ n + A (B X + 1) ^ m`. -/
theorem key_identity {i : ℕ} {a b : ℤ} :
    C ((i : ℤ) + 2) * (X ^ (i + 2) + (C a * X + C b)) -
        X * derivative (X ^ (i + 2) + (C a * X + C b) : ℤ[X]) =
      C (a * ((i : ℤ) + 1)) * X + C (((i : ℤ) + 2) * b) := by
  simp only [derivative_X_pow, derivative_C_mul, derivative_X, derivative_C,
    map_one, mul_one, add_zero, map_mul, map_add, map_ofNat, map_natCast]
  push_cast
  ring

omit hp in
/-- **The explicit Bézout certificate for a trinomial.**  If `z` is an inverse of
`a (n - 1)` modulo `p` (witnessed by `a (i + 1) z - 1 = p c`), then, with
`r = - z (i + 2) b`,
`u f + v f' - (X - r) = p w` for the explicit `u = z (i + 2)`, `v = - z X`,
`w = c X`. -/
theorem bezout_identity {i : ℕ} {a b z c : ℤ} (hz : a * ((i : ℤ) + 1) * z - 1 = (p : ℤ) * c) :
    C (z * ((i : ℤ) + 2)) * (X ^ (i + 2) + (C a * X + C b)) +
        (-(C z * X)) * derivative (X ^ (i + 2) + (C a * X + C b) : ℤ[X]) -
          (X - C (-(z * ((i : ℤ) + 2) * b))) = C (p : ℤ) * (C c * X) := by
  have hzC : C (a * ((i : ℤ) + 1) * z - 1) = C ((p : ℤ) * c) := by rw [hz]
  simp only [map_sub, map_mul, map_add, map_one, map_natCast] at hzC
  simp only [derivative_X_pow, derivative_C_mul, derivative_X, derivative_C,
    mul_one, add_zero, map_mul, map_add, map_neg, map_natCast, map_ofNat]
  push_cast
  linear_combination (X : ℤ[X]) * hzC

/-- The second derivative of a trinomial `X ^ (i + 2) + a X + b`. -/
private theorem derivative_derivative_eq {i : ℕ} {a b : ℤ} :
    derivative (derivative (X ^ (i + 2) + (C a * X + C b) : ℤ[X])) =
      C (((i : ℤ) + 2) * ((i : ℤ) + 1)) * X ^ i := by
  have h1 : derivative (X ^ (i + 2) + (C a * X + C b) : ℤ[X])
      = C ((i : ℤ) + 2) * X ^ (i + 1) + C a := by
    simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C,
      mul_one, add_zero]
    push_cast
    ring
  have h2 : ((i : ℤ) + 2) * (((i + 1 : ℕ) : ℤ)) = ((i : ℤ) + 2) * ((i : ℤ) + 1) := by
    push_cast
    ring
  rw [h1, derivative_add, derivative_C, add_zero, derivative_C_mul, derivative_X_pow,
    Nat.add_sub_cancel, ← mul_assoc, ← C_mul, h2]

/-- The discriminant-like constant of the trinomial `f = X ^ n + a X + b` with `n = i + 2`:
`Δ = n ^ n b ^ (n - 1) + (-1) ^ (n - 1) (n - 1) ^ (n - 1) a ^ n`.  It equals
`± disc f`, but no discriminant computation is used below. -/
def Delta (i : ℕ) (a b : ℤ) : ℤ :=
  ((i : ℤ) + 2) ^ (i + 2) * b ^ (i + 1) + (-1) ^ (i + 1) * ((i : ℤ) + 1) ^ (i + 1) * a ^ (i + 2)

omit hp in
private theorem neg_pow_identity {i : ℕ} {a b : ℤ} :
    (-(((i : ℤ) + 2) * b)) ^ (i + 2) +
        a * (a * ((i : ℤ) + 1)) ^ (i + 1) * (-(((i : ℤ) + 2) * b)) +
        b * (a * ((i : ℤ) + 1)) ^ (i + 2) =
      (-1) ^ (i + 2) * b * Delta i a b := by
  have hone : ((-1 : ℤ)) ^ (i * 2) = 1 := by
    rw [mul_comm, pow_mul]; norm_num
  rw [Delta, neg_pow, mul_pow ((i : ℤ) + 2) b, mul_pow a ((i : ℤ) + 1),
    mul_pow a ((i : ℤ) + 1)]
  linear_combination (b * ((i : ℤ) + 1) ^ (i + 1) * a ^ (i + 2)) * hone

omit hp in
/-- **The fundamental congruence for trinomials.**  If `N ∣ a (n - 1) r + n b`, then
`(a (n - 1)) ^ n f(r) ≡ (-1) ^ n b Δ` modulo `N`.  This is the analogue, for
`X ^ n + a X + b`, of the congruence used for `X ^ n + A (B X + 1) ^ m`, and it replaces
every discriminant computation. -/
theorem modEq_delta {i : ℕ} {a b r N : ℤ}
    (hN : N ∣ a * ((i : ℤ) + 1) * r + ((i : ℤ) + 2) * b) :
    (a * ((i : ℤ) + 1)) ^ (i + 2) * ((X ^ (i + 2) + (C a * X + C b) : ℤ[X]).eval r) ≡
      (-1) ^ (i + 2) * b * Delta i a b [ZMOD N] := by
  have heval : (X ^ (i + 2) + (C a * X + C b) : ℤ[X]).eval r = r ^ (i + 2) + a * r + b := by
    simp [add_assoc]
  rw [heval, ← neg_pow_identity (i := i) (a := a) (b := b)]
  obtain ⟨z, hz⟩ : ∃ z : ℤ, z = a * ((i : ℤ) + 1) := ⟨_, rfl⟩
  rw [← hz] at hN ⊢
  have hzr : z * r ≡ -(((i : ℤ) + 2) * b) [ZMOD N] := by
    rw [Int.modEq_iff_dvd]
    have h1 : -(((i : ℤ) + 2) * b) - z * r = -(z * r + ((i : ℤ) + 2) * b) := by ring
    rw [h1]
    exact dvd_neg.mpr hN
  have hexp : z ^ (i + 2) * (r ^ (i + 2) + a * r + b) =
      (z * r) ^ (i + 2) + a * z ^ (i + 1) * (z * r) + b * z ^ (i + 2) := by
    rw [mul_pow]; ring
  rw [hexp]
  exact ((hzr.pow (i + 2)).add ((hzr.mul_left (a * z ^ (i + 1))))).add_right _

omit hp in
/-- Transfer of divisibility through the fundamental congruence: under the hypotheses of
`modEq_delta` with `N = p ^ 2`, and with `p ∤ a (n - 1)` and `p ∤ b`, the condition
`p ^ 2 ∣ f(r)` is equivalent to `p ^ 2 ∣ Δ`. -/
theorem sq_dvd_eval_iff_sq_dvd_delta {i : ℕ} {a b r N : ℤ}
    (hN : N ∣ a * ((i : ℤ) + 1) * r + ((i : ℤ) + 2) * b)
    (hcopz : IsCoprime N ((a * ((i : ℤ) + 1)) ^ (i + 2))) (hcopb : IsCoprime N b) :
    N ∣ (X ^ (i + 2) + (C a * X + C b) : ℤ[X]).eval r ↔ N ∣ Delta i a b := by
  have hkey := modEq_delta (a := a) (b := b) (r := r) (N := N) hN
  have hd : N ∣ (-1) ^ (i + 2) * b * Delta i a b -
      (a * ((i : ℤ) + 1)) ^ (i + 2) * ((X ^ (i + 2) + (C a * X + C b) : ℤ[X]).eval r) := hkey.dvd
  have hunit : ∀ x : ℤ, (N ∣ (-1 : ℤ) ^ (i + 2) * b * x ↔ N ∣ b * x) := fun x => by
    rcases Int.isUnit_iff.mp ((isUnit_one.neg).pow (i + 2)) with h | h <;> rw [h] <;>
      simp [dvd_neg]
  constructor
  · intro h
    have h2 := dvd_add hd (h.mul_left ((a * ((i : ℤ) + 1)) ^ (i + 2)))
    rw [sub_add_cancel, hunit] at h2
    exact hcopb.dvd_of_dvd_mul_left h2
  · intro h
    have h1 : N ∣ (-1 : ℤ) ^ (i + 2) * b * Delta i a b := by
      rw [hunit]; exact h.mul_left b
    have h2 : N ∣ (a * ((i : ℤ) + 1)) ^ (i + 2) *
        ((X ^ (i + 2) + (C a * X + C b) : ℤ[X]).eval r) := by
      have h3 := dvd_sub h1 hd
      simpa using h3
    exact hcopz.dvd_of_dvd_mul_left h2

/-- **The trinomial criterion.**  Let `f = X ^ n + a X + b` (`n = i + 2`) be the minimal
polynomial of `θ`, let `p` be a prime, let `z` be an inverse of `a (n - 1)` modulo `p`,
and put `r = - z n b`.  If `p ∣ f'(r)` and `p ∤ n (n - 1) r ^ (n - 2)`, then
`p ∣ [𝓞 K : ℤ[θ]] ↔ p ^ 2 ∣ f(r)`. -/
theorem dvd_exponent_iff {i : ℕ} {a b z c : ℤ}
    (hθ : minpoly ℤ θ = X ^ (i + 2) + (C a * X + C b))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hz : a * ((i : ℤ) + 1) * z - 1 = (p : ℤ) * c)
    (h₁ : (p : ℤ) ∣ (derivative (minpoly ℤ θ)).eval (-(z * ((i : ℤ) + 2) * b)))
    (h'' : ¬(p : ℤ) ∣ ((i : ℤ) + 2) * ((i : ℤ) + 1) * (-(z * ((i : ℤ) + 2) * b)) ^ i) :
    p ∣ RingOfIntegers.exponent θ ↔
      (p : ℤ) ^ 2 ∣ (minpoly ℤ θ).eval (-(z * ((i : ℤ) + 2) * b)) := by
  have htail : (C a * X + C b : ℤ[X]).degree < ((i + 2 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le a)
        (by exact_mod_cast (show 1 < i + 2 by omega))
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by exact_mod_cast (show 0 < i + 2 by omega))
  refine RingOfIntegers.dvd_exponent_iff_of_bezout hgen (u := C (z * ((i : ℤ) + 2)))
    (v := -(C z * X)) (w := C c * X) ?_ ?_ h₁ ?_
  · rw [hθ]; exact bezout_identity hz
  · rw [hθ, natDegree_X_pow_add htail]; omega
  · rw [hθ, derivative_derivative_eq]
    simpa using h''

/-- **The trinomial criterion in closed form.**  Let `f = X ^ n + a X + b` (`n = i + 2`) be
the minimal polynomial of `θ`, let `p` be a prime with `p ∤ a (n - 1)` and `p ∤ b`, and let
`z` be an inverse of `a (n - 1)` modulo `p ^ 2`.  Put `r = - z n b`.  If `p ∣ f'(r)` and
`p ∤ n (n - 1) r ^ (n - 2)`, then
`p ∣ [𝓞 K : ℤ[θ]] ↔ p ^ 2 ∣ Δ`, where
`Δ = n ^ n b ^ (n - 1) + (-1) ^ (n - 1) (n - 1) ^ (n - 1) a ^ n`. -/
theorem dvd_exponent_iff_sq_dvd_delta {i : ℕ} {a b z c : ℤ}
    (hθ : minpoly ℤ θ = X ^ (i + 2) + (C a * X + C b))
    (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤)
    (hz : a * ((i : ℤ) + 1) * z - 1 = (p : ℤ) ^ 2 * c)
    (hpz : ¬(p : ℤ) ∣ a * ((i : ℤ) + 1)) (hpb : ¬(p : ℤ) ∣ b)
    (h₁ : (p : ℤ) ∣ (derivative (minpoly ℤ θ)).eval (-(z * ((i : ℤ) + 2) * b)))
    (h'' : ¬(p : ℤ) ∣ ((i : ℤ) + 2) * ((i : ℤ) + 1) * (-(z * ((i : ℤ) + 2) * b)) ^ i) :
    p ∣ RingOfIntegers.exponent θ ↔ (p : ℤ) ^ 2 ∣ Delta i a b := by
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
  have hzp : a * ((i : ℤ) + 1) * z - 1 = (p : ℤ) * ((p : ℤ) * c) := by
    rw [hz]; ring
  have hrr : (p : ℤ) ^ 2 ∣
      a * ((i : ℤ) + 1) * (-(z * ((i : ℤ) + 2) * b)) + ((i : ℤ) + 2) * b := by
    refine ⟨-(((i : ℤ) + 2) * b * c), ?_⟩
    linear_combination (-(((i : ℤ) + 2) * b)) * hz
  rw [dvd_exponent_iff hθ hgen hzp h₁ h'', hθ,
    sq_dvd_eval_iff_sq_dvd_delta hrr ((hpp.coprime_iff_not_dvd.mpr hpz).pow)
      ((hpp.coprime_iff_not_dvd.mpr hpb).pow_left)]

end Trinomial

/-! ### Worked examples -/

/-- `X ^ 5 + 2 X ^ 2 + 18` is not monogenic: `3` divides the index. -/
theorem example_quintic (hθ : minpoly ℤ θ = X ^ 5 + (C 2 * X ^ 2 + C 18)) :
    3 ∣ RingOfIntegers.exponent θ := by
  haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact dvd_exponent_of_minpoly_eq_eisenstein (m := 2) (n := 5) le_rfl (by norm_num)
    (by norm_num) hθ

/-- `X ^ 6 + 10 X ^ 3 + 20` is not monogenic: `2` divides the index.  The necessity
criterion, unlike the sufficiency criterion, is available at `p = 2`. -/
theorem example_sextic (hθ : minpoly ℤ θ = X ^ 6 + (C 10 * X ^ 3 + C 20)) :
    2 ∣ RingOfIntegers.exponent θ := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact dvd_exponent_of_minpoly_eq_eisenstein (m := 3) (n := 6) (by norm_num) (by norm_num)
    (by norm_num) hθ

/-- `X ^ 3 + 2 X + 22` is not monogenic: `5` divides the index, although no coefficient
is divisible by `25`.  The obstruction sits at `r = 1`, where `f(1) = 25` and
`f'(1) = 5`. -/
theorem example_cubic (hθ : minpoly ℤ θ = X ^ 3 + (C 2 * X + C 22)) :
    5 ∣ RingOfIntegers.exponent θ := by
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  have htail : (C 2 * X + C 22 : ℤ[X]).degree < ((3 : ℕ) : WithBot ℕ) := by
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt (Polynomial.degree_C_mul_X_le (2 : ℤ)) (by decide)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (by decide)
  refine RingOfIntegers.dvd_exponent_of_sq_dvd_eval (r := 1) ?_ ?_ ?_
  · rw [hθ, natDegree_X_pow_add htail]; norm_num
  · rw [hθ]; norm_num
  · rw [hθ]
    simp only [derivative_add, derivative_X_pow, derivative_C_mul, derivative_X, derivative_C,
      mul_one, add_zero, eval_add, eval_mul, eval_pow, eval_C, eval_X]
    norm_num

end NumberField.Families
