/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Physlib.Thermodynamics.Temperature.Basic

/-!
# Maxwell speeds and translational equipartition

## Overview

Assume the classical canonical velocity weight `exp (-a ‖v‖²)` against a translation-invariant
volume, where `a = m / (2 k_B T)`. Radial integration gives the speed distribution. We evaluate
its normalisation and second moment by gamma integrals, without assuming a value of the variance.
The model describes nonrelativistic free motion in the rest frame of the gas.

## Key results

* `speed_average` converts the canonical average of any integrable speed observable to one dimension.
* `mean_square_speed` gives `d / (2a)` in every positive dimension.
* `equipartition` gives mean kinetic energy `d k_B T / 2` with Physlib's temperature and units.
-/

@[expose] public section

noncomputable section
namespace PhyslibStatisticalMechanics.Maxwell

open Real Set MeasureTheory MeasureTheory.Measure Module

/-- Radial partition integral for a velocity space of dimension `d`. -/
def radialZ (d : ℕ) (a : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), v ^ (d - 1) * exp (-a * v ^ 2)

/-- Maxwell speed density with respect to `dv` on the positive half-line. -/
def speedDensity (d : ℕ) (a v : ℝ) : ℝ :=
  (v ^ (d - 1) * exp (-a * v ^ 2)) / radialZ d a

variable {d : ℕ} {a : ℝ}

/-- The radial Jacobian contributes the power `d - 1`. -/
theorem radialZ_eq (hd : 0 < d) (ha : 0 < a) :
    radialZ d a = a ^ (-(d : ℝ) / 2) * (1 / 2) * Gamma ((d : ℝ) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := ((d - 1 : ℕ) : ℝ))
    (by norm_num) (by have := Nat.cast_nonneg (α := ℝ) (d - 1); linarith) ha
  have he : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by
    rw [Nat.cast_sub hd, Nat.cast_one, sub_add_cancel]
  simp only [he, rpow_natCast, rpow_two] at h
  exact h

/-- The partition integral is finite and strictly positive. A failed integral in Lean
would be zero. -/
theorem radialZ_pos (hd : 0 < d) (ha : 0 < a) : 0 < radialZ d a := by
  rw [radialZ_eq hd ha]
  exact mul_pos (by positivity) (Gamma_pos_of_pos (by positivity))

/-- Non-negative weights on the support of the speed law. -/
theorem speedDensity_nonneg (hd : 0 < d) (ha : 0 < a) {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ speedDensity d a v :=
  div_nonneg (mul_nonneg (pow_nonneg hv _) (exp_pos _).le) (radialZ_pos hd ha).le

/-- The total probability of a positive speed is one. -/
theorem speedDensity_integral (hd : 0 < d) (ha : 0 < a) :
    ∫ v in Ioi (0 : ℝ), speedDensity d a v = 1 := by
  unfold speedDensity
  rw [integral_div]
  exact div_self (radialZ_pos hd ha).ne'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

omit [Nontrivial E] [BorelSpace E] in
private theorem unitBall_pos : 0 < μ.real (Metric.ball 0 1) :=
  ENNReal.toReal_pos (Metric.measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne

/-- The canonical velocity weight has a finite positive integral. -/
theorem velocity_partition_pos (ha : 0 < a) :
    0 < ∫ v : E, exp (-a * ‖v‖ ^ 2) ∂μ := by
  rw [integral_fun_norm_addHaar μ (fun r => exp (-a * r ^ 2))]
  simp only [nsmul_eq_mul, smul_eq_mul]
  exact mul_pos (Nat.cast_pos.mpr finrank_pos)
    (mul_pos (unitBall_pos μ) (radialZ_pos finrank_pos ha))

/-- Radial reduction from the unnormalised canonical weight. For positive `a` and an integrable
observable this is an equality of averages. In general it holds for the totalised Bochner
integrals, which take the value zero in the nonintegrable case. -/
theorem speed_average (a : ℝ) (f : ℝ → ℝ) :
    (∫ v : E, f ‖v‖ * exp (-a * ‖v‖ ^ 2) ∂μ) / (∫ v : E, exp (-a * ‖v‖ ^ 2) ∂μ) =
      ∫ r in Ioi (0 : ℝ), f r * speedDensity (finrank ℝ E) a r := by
  have hd : 0 < finrank ℝ E := finrank_pos
  have hm := unitBall_pos μ
  rw [integral_fun_norm_addHaar μ (fun r => f r * exp (-a * r ^ 2)),
      integral_fun_norm_addHaar μ (fun r => exp (-a * r ^ 2))]
  simp only [nsmul_eq_mul, smul_eq_mul, speedDensity, ← mul_div_assoc]
  rw [integral_div, mul_div_mul_left _ _ (Nat.cast_pos.mpr hd : (0 : ℝ) < _).ne',
    mul_div_mul_left _ _ hm.ne']
  unfold radialZ
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi (fun r _ => ?_)
  ring

/-- The square of the speed has mean `d / (2a)`. -/
theorem mean_square_speed (hd : 0 < d) (ha : 0 < a) :
    (∫ v in Ioi (0 : ℝ), v ^ 2 * speedDensity d a v) = d / (2 * a) := by
  have h : (∫ v in Ioi (0 : ℝ), v ^ 2 * speedDensity d a v) =
      radialZ (d + 2) a / radialZ d a := by
    unfold speedDensity radialZ
    simp only [← mul_div_assoc, ← mul_assoc, ← pow_add, show 2 + (d - 1) = d + 2 - 1 by omega]
    rw [integral_div]
  have hg := Gamma_pos_of_pos (show 0 < (d : ℝ) / 2 by positivity)
  have hp : 0 < a ^ (-(d : ℝ) / 2) := by positivity
  rw [h, radialZ_eq (by omega) ha, radialZ_eq hd ha, Nat.cast_add, Nat.cast_ofNat,
    show -((d : ℝ) + 2) / 2 = -(d : ℝ) / 2 - 1 by ring,
    show ((d : ℝ) + 2) / 2 = (d : ℝ) / 2 + 1 by ring,
    rpow_sub_one ha.ne', Gamma_add_one (by positivity)]
  field_simp

/-- At positive mass and absolute temperature the mean total kinetic energy is
`d k_B T / 2`. In Euclidean space this corresponds to `k_B T / 2` per Cartesian
component by symmetry. The integral here is for the total energy. -/
theorem equipartition (hd : 0 < d) (kB : BoltzmannConstant) (T : Temperature) (hT : 0 < T.val)
    {m : ℝ} (hm : 0 < m) :
    (∫ v in Ioi (0 : ℝ), (m / 2 * v ^ 2) * speedDensity d (m / (2 * kB * T.val)) v) =
      d * (kB : ℝ) * T.val / 2 := by
  have hk := kB.val_pos
  have ht : 0 < (T.val : ℝ) := by exact_mod_cast hT
  simp only [mul_assoc]
  rw [integral_const_mul, mean_square_speed hd (by positivity)]
  field_simp

/-- Equipartition expressed directly as a ratio of integrals over velocity space.
The kinetic energy is quadratic in the norm and the reference volume is Haar measure. -/
theorem velocity_equipartition (kB : BoltzmannConstant) (T : Temperature) (hT : 0 < T.val)
    {m : ℝ} (hm : 0 < m) :
    let a := m / (2 * kB * T.val)
    (∫ v : E, (m / 2 * ‖v‖ ^ 2) * exp (-a * ‖v‖ ^ 2) ∂μ) /
      (∫ v : E, exp (-a * ‖v‖ ^ 2) ∂μ) =
        finrank ℝ E * (kB : ℝ) * T.val / 2 := by
  dsimp
  rw [speed_average μ _ (fun r => m / 2 * r ^ 2)]
  exact equipartition finrank_pos kB T hT hm

end PhyslibStatisticalMechanics.Maxwell
