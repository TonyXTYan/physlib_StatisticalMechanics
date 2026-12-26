/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination

/-!
# Van der Waals isotherms and coexistence

Work per particle in units with Boltzmann constant one. Take the equation
of state as input, with positive attraction a and excluded volume b. Only
volumes above b have physical meaning. The Helmholtz energy omits any term
depending solely on temperature, which cancels in the isothermal comparison.

We solve the critical inflection conditions and prove Maxwell's equal-area
criterion by integrating the pressure. Coexistence here means equal pressure
and equal chemical potential on two mechanically stable branches.
-/

@[expose] public section
noncomputable section
namespace PhyslibStatisticalMechanics.VanDerWaals

open Real Set

/-- Pressure as a function of volume per particle. -/
def pressure (a b T v : ℝ) := T / (v - b) - a / v^2

/-- Volume derivative along an isotherm. Negative slope means local stability. -/
def slope (a b T v : ℝ) := -T / (v - b)^2 + 2*a / v^3

/-- Second volume derivative. -/
def curvature (a b T v : ℝ) := 2*T / (v - b)^3 - 6*a / v^4

variable {a b T v l g : ℝ}

/-- Differentiate the equation of state at fixed temperature. -/
theorem pressure_deriv (a T : ℝ) (hb : 0 < b) (hv : b < v) :
    HasDerivAt (pressure a b T) (slope a b T v) v := by
  have hp := hb.trans hv
  have hd := sub_pos.mpr hv
  have h := hasDerivAt_id' v
  refine ((HasDerivAt.div (hasDerivAt_const v T) (h.sub_const b) hd.ne').sub
    (HasDerivAt.div (hasDerivAt_const v a) (h.pow 2) (pow_ne_zero _ hp.ne'))).congr_deriv ?_
  simp [slope]
  field_simp
  ring

/-- Differentiate the isothermal slope. -/
theorem slope_deriv (a T : ℝ) (hb : 0 < b) (hv : b < v) :
    HasDerivAt (slope a b T) (curvature a b T v) v := by
  have hp := hb.trans hv
  have hd := sub_pos.mpr hv
  have h := hasDerivAt_id' v
  refine ((HasDerivAt.div (hasDerivAt_const v (-T)) ((h.sub_const b).pow 2)
    (pow_ne_zero _ hd.ne')).add
    (HasDerivAt.div (hasDerivAt_const v (2*a)) (h.pow 3) (pow_ne_zero _ hp.ne'))).congr_deriv ?_
  simp [curvature]
  field_simp
  ring

/-- The unique solution of the stationary inflection conditions has
v = 3b and T = 8a/(27b). -/
theorem critical_iff (ha : 0 < a) (hb : 0 < b) (hv : b < v) :
    slope a b T v = 0 ∧ curvature a b T v = 0 ↔
    v = 3*b ∧ T = 8*a/(27*b) := by
  have hp := hb.trans hv
  have hd := sub_pos.mpr hv
  unfold slope curvature
  constructor
  · rintro ⟨h,k⟩
    have h' : T*v^3 = 2*a*(v-b)^2 := by field_simp at h; linarith
    have k' : T*v^4 = 3*a*(v-b)^3 := by field_simp at k; linarith
    have e : a * (v-b)^2 * (v-3*b) = 0 := by
      linear_combination v * h' - k'
    have ev := sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (by positivity))
    refine ⟨ev, ?_⟩
    rw [ev] at h'
    field_simp
    apply mul_right_cancel₀ (show b^2 ≠ 0 by positivity)
    linarith
  · rintro ⟨rfl, rfl⟩
    rw [show 3*b-b = 2*b by ring]
    constructor <;> field_simp <;> ring

/-- Critical pressure. -/
theorem critical_pressure (a : ℝ) (hb : 0 < b) :
    pressure a b (8*a/(27*b)) (3*b) = a/(27*b^2) := by
  rw [pressure, show 3*b-b = 2*b by ring]
  field_simp
  ring

/-- For a > 0 the critical isotherm crosses its horizontal tangent with a cubic zero.
The factor multiplying the pressure difference is strictly positive for v > b > 0. -/
theorem critical_crossing (a : ℝ) (hb : 0 < b) (hv : b < v) :
    (pressure a b (8*a/(27*b)) v - a/(27*b^2)) * (27*b^2*v^2*(v-b)) =
      -a * (v-3*b)^3 := by
  have hp := hb.trans hv
  have hd := sub_pos.mpr hv
  unfold pressure
  field_simp
  ring

/-- The volume-dependent part of Helmholtz energy. -/
def free (a b T v : ℝ) := -T * log (v-b) - a/v

/-- At an equilibrium volume at external pressure p, this is the chemical
potential up to the omitted temperature term. -/
def potential (a b T p v : ℝ) := free a b T v + p*v

/-- The pressure excess is the derivative of minus the potential. -/
theorem potential_deriv (a T p : ℝ) (hb : 0 < b) (hv : b < v) :
    HasDerivAt (fun x => -potential a b T p x) (pressure a b T v - p) v := by
  have hp := hb.trans hv
  have hd := sub_pos.mpr hv
  have h := hasDerivAt_id' v
  refine ((((h.sub_const b).log hd.ne').const_mul (-T) |>.sub
    ((hasDerivAt_const v a).div h hp.ne') |>.add (h.const_mul p)).neg).congr_deriv ?_
  simp [pressure]
  field_simp
  ring

/-- Equal signed areas above and below p are equivalent to equal endpoint
potentials. For two roots of the isobar these are the two Gibbs energies. -/
theorem maxwell_iff (a T p : ℝ) (hb : 0 < b) (hl : b < l) (hg : l < g) :
    (∫ v in l..g, pressure a b T v - p) = 0 ↔
    potential a b T p l = potential a b T p g := by
  have ok : ∀ v ∈ uIcc l g, b < v := by
    rw [uIcc_of_le hg.le]
    exact fun _ h => hl.trans_le h.1
  have hc : ContinuousOn (fun x => pressure a b T x - p) (uIcc l g) :=
    fun v h => ((pressure_deriv a T hb (ok v h)).sub_const p).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x h => potential_deriv a T p hb (ok x h)) hc.intervalIntegrable]
  exact by constructor <;> intro <;> linarith

/-- A pair of mechanically stable phases at the same pressure and temperature.
The last condition is Maxwell's signed area. -/
def Coexist (a b T p l g : ℝ) : Prop :=
  b < l ∧ l < g ∧ pressure a b T l = p ∧ pressure a b T g = p ∧
  slope a b T l < 0 ∧ slope a b T g < 0 ∧
  (∫ v in l..g, pressure a b T v - p) = 0

/-- An explicit subcritical pair with free volumes 1 and 2. Choose the
attraction to clear the endpoint pressure denominators. Equal areas then
reduce to a linear equation in the excluded volume involving log 2. -/
theorem coexistence_example :
    ∃ a b T p l g, 0 < a ∧ 0 < b ∧ 0 < T ∧ T < 8*a/(27*b) ∧ 0 < p ∧
      Coexist a b T p l g := by
  let b := (6 * log 2 - 4) / (3 - 4 * log 2)
  have hd : 0 < 3 - 4 * log 2 := by linarith [log_two_lt_d9]
  have lo : 0.69 < b := (lt_div_iff₀ hd).mpr (by linarith [log_two_gt_d9])
  have hi : b < 0.70 := (div_lt_iff₀ hd).mpr (by linarith [log_two_lt_d9])
  have hb : 0 < b := by linarith
  have bal : b * (3 - 4 * log 2) = 6 * log 2 - 4 := div_mul_cancel₀ _ hd.ne'
  let a := (b+1)^2 * (b+2)^2
  let T := 4*b + 6
  let p := 2 - b^2
  have hl : b < b+1 := by linarith
  have hg : b+1 < b+2 := by linarith
  refine ⟨a, b, T, p, b+1, b+2, by unfold a; positivity, hb, by unfold T; positivity,
    ?_, ?_, hl, hg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    unfold T a
    have h : 0 < b - 0.69 := by linarith
    have e : 8 * ((b+1)^2 * (b+2)^2) - (4*b+6)*(27*b) =
        8*(b-0.69)^4 + 1752/25*(b-0.69)^3 + 73883/625*(b-0.69)^2 +
        235959/31250*(b-0.69) + 26717521/12500000 := by ring
    rw [← sub_pos, e]
    positivity
  · unfold p
    nlinarith
  · rw [pressure, show b+1-b = 1 by ring]
    unfold T a p
    field_simp
    ring
  · rw [pressure, show b+2-b = 2 by ring]
    unfold T a p
    field_simp
    ring
  · rw [slope, show b+1-b = 1 by ring]
    unfold T a
    field_simp
    nlinarith
  · rw [slope, show b+2-b = 2 by ring]
    unfold T a
    field_simp
    nlinarith
  · rw [maxwell_iff a T p hb hl hg, potential, potential, free, free,
      show b+1-b = 1 by ring, show b+2-b = 2 by ring, log_one]
    unfold a T p
    field_simp
    linarith

end PhyslibStatisticalMechanics.VanDerWaals
