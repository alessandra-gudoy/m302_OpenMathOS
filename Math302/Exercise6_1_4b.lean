/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Math302.Exercise6_1_4a

/-! **Exercise 6.1.4b** — the Laplace transform of `f(t) = t ^ 2`.

With `laplace` as in `Math302.Exercise6_1_4a`,

  `laplace f s = ∫ t in Ioi 0, exp (-(s * t)) * f t`,

the Laplace transform of `f t = t ^ 2` is `F(s) = 2 / s ^ 3` for every `s > 0`
(`exercise6_1_4b`).

Mathlib's `integral_rpow_mul_exp_neg_mul_Ioi` with `a = 3` and `r = s` computes the
integral outright, and `Real.Gamma_nat_eq_factorial` gives `Gamma 3 = 2! = 2`.
-/

open MeasureTheory Set Real

/-- **Exercise 6.1.4b**: the Laplace transform of `f(t) = t ^ 2` is `F(s) = 2 / s ^ 3`,
for every `s > 0`. -/
theorem exercise6_1_4b (s : ℝ) (hs : 0 < s) :
    laplace (fun t => t ^ 2) s = 2 / s ^ 3 := by
  have h : ∫ t in Ioi 0, exp (-(s * t)) * t ^ 2
      = (1 / s) ^ ((3 : ℕ) : ℝ) * Gamma ((3 : ℕ) : ℝ) := by
    rw [← integral_rpow_mul_exp_neg_mul_Ioi (a := ((3 : ℕ) : ℝ)) (r := s) (by norm_num) hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show ((3 : ℕ) : ℝ) - 1 = (2 : ℝ) by norm_num, rpow_two, mul_comm]
  rw [laplace, h, rpow_natCast]
  have hG : Gamma ((3 : ℕ) : ℝ) = 2 := by simp
  rw [hG, one_div_pow]
  ring
