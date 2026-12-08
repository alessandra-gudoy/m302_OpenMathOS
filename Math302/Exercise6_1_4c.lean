/-
Copyright (c) 2026 Bjørn Kjos-Hanssen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Kjos-Hanssen
-/
import Math302.Exercise6_1_4a

/-! **Exercise 6.1.4c** — the Laplace transform of `f(t) = t ^ n`.

With `laplace` as in `Math302.Exercise6_1_4a`,

  `laplace f s = ∫ t in Ioi 0, exp (-(s * t)) * f t`,

the Laplace transform of `f t = t ^ n` is `F(s) = n ! / s ^ (n + 1)` for every `s > 0`
and every `n : ℕ` (`exercise6_1_4c`).

Mathlib's `integral_rpow_mul_exp_neg_mul_Ioi` with `a = n + 1` and `r = s` turns the
transform into Euler's integral for the Gamma function, and
`Real.Gamma_nat_eq_factorial` gives `Gamma (n + 1) = n!`.
-/

open MeasureTheory Set Real
open scoped Nat

/-- **Exercise 6.1.4c**: the Laplace transform of `f(t) = t ^ n` is `F(s) = n ! / s ^ (n + 1)`,
for every `s > 0` and `n : ℕ`. -/
theorem exercise6_1_4c (s : ℝ) (hs : 0 < s) (n : ℕ) :
    laplace (fun t => t ^ n) s = n ! / s ^ (n + 1) := by
  have h : ∫ t in Ioi 0, exp (-(s * t)) * t ^ n
      = (1 / s) ^ ((n : ℝ) + 1) * Gamma ((n : ℝ) + 1) := by
    rw [← integral_rpow_mul_exp_neg_mul_Ioi (a := (n : ℝ) + 1) (r := s) (by positivity) hs]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
    rw [show (n : ℝ) + 1 - 1 = (n : ℝ) by ring, rpow_natCast, mul_comm]
  rw [laplace, h]
  rw [show (n : ℝ) + 1 = ((n + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
  have hG : Gamma ((n + 1 : ℕ) : ℝ) = n ! := by simpa using Real.Gamma_nat_eq_factorial n
  rw [hG, one_div_pow]
  ring
