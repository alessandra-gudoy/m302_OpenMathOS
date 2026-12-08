/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Mathlib

/-! **Exercise 6.1.4a** — the Laplace transform of `f(t) = t`.

The Laplace transform of `f : ℝ → ℝ` is

  `𝓛{f}(s) = F(s) = ∫₀^∞ e^{-st} f(t) dt`,

which we write as the set integral `laplace f s = ∫ t in Ioi 0, exp (-(s * t)) * f t`.
For `f t = t` it is `F(s) = 1 / s ^ 2`, for every `s > 0` (`exercise6_1_4a`).

The computation is the substitution `u = s * t`, which turns the transform of `t ^ n` into
Euler's integral for the Gamma function, `∫₀^∞ u^n e^{-u} du = n!`.  For `n = 1` Mathlib's

  `integral_rpow_mul_exp_neg_mul_Ioi : ∫ t in Ioi 0, t ^ (a - 1) * exp (-(r * t))
      = (1 / r) ^ a * Gamma a`  (`0 < a`, `0 < r`)

with `a = 2` and `r = s` computes the integral outright, and `Real.Gamma_two`, the identity
`Gamma 2 = 1`, finishes it.
-/

open MeasureTheory Set Real

noncomputable section

/-- The Laplace transform `𝓛{f}(s) = ∫₀^∞ e^{-st} f(t) dt` of `f : ℝ → ℝ`, for real `s`. -/
def laplace (f : ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in Ioi 0, exp (-(s * t)) * f t

/-- Euler's integral converges for the exponent `2`: `t ↦ e^{-t} * t` is integrable on `Ioi 0`. -/
theorem integrableOn_exp_neg_mul_self : IntegrableOn (fun t : ℝ => exp (-t) * t) (Ioi 0) := by
  refine IntegrableOn.congr_fun (GammaIntegral_convergent (s := 2) (by norm_num))
    (fun t _ => ?_) measurableSet_Ioi
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]

/-- The Laplace transform of `f(t) = t` converges for `s > 0`: `t ↦ e^{-st} * t` is integrable
on `Ioi 0`.  This is Euler's integral after the substitution `u = s * t`. -/
theorem integrableOn_exp_neg_mul_self' (s : ℝ) (hs : 0 < s) :
    IntegrableOn (fun t : ℝ => exp (-(s * t)) * t) (Ioi 0) := by
  have h : IntegrableOn (fun t : ℝ => exp (-(s * t)) * (s * t)) (Ioi 0) :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ => exp (-u) * u) 0 hs).mpr
      (by simpa using integrableOn_exp_neg_mul_self)
  refine IntegrableOn.congr_fun (h.const_mul (1 / s)) (fun t _ => ?_) measurableSet_Ioi
  field_simp

/-- Euler's integral at the exponent `2`: for `s > 0`,
`∫₀^∞ t e^{-st} dt = (1 / s) ^ 2 * Gamma 2`. -/
theorem integral_exp_neg_mul_self (s : ℝ) (hs : 0 < s) :
    ∫ t in Ioi 0, exp (-(s * t)) * t = (1 / s) ^ (2 : ℝ) * Gamma 2 := by
  rw [← integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := s) (by norm_num) hs]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
  rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one, mul_comm]

/-- **Exercise 6.1.4a**: the Laplace transform of `f(t) = t` is `F(s) = 1 / s ^ 2`,
for every `s > 0`. -/
theorem exercise6_1_4a (s : ℝ) (hs : 0 < s) : laplace (fun t => t) s = 1 / s ^ 2 := by
  rw [laplace, integral_exp_neg_mul_self s hs, rpow_two, Real.Gamma_two, mul_one, one_div_pow]
