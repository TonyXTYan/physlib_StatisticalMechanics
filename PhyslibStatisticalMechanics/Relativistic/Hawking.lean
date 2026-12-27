/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Fields.Rindler

/-!
# Euclidean regularity and the Schwarzschild equilibrium temperature

Use G = c = ℏ = k_B = 1. Take the Schwarzschild metric for M > 0, with
static Killing time normalised at infinity, areal radius r and f = 1 − 2M/r.
In the Euclidean radial plane the metric is f dt² + dr²/f. Identify the
imaginary time period with inverse temperature and impose the smooth-origin
condition that circumference divided by proper radius tends to 2π.
We calculate that limit **using the radial metric integral**, and prove
that the condition selects exactly T = 1/(8πM).

The local temperature uses a regular equilibrium bath and the Tolman law.
The proper acceleration divided by 2π is a different calculation. It gives
the flat-space acceleration scale and approaches the local temperature
near the horizon. These statements do not derive particle creation in a
collapsing spacetime or an escaping flux at infinity.
-/

namespace PhyslibStatisticalMechanics.Hawking

open Real Set Filter Tolman
open scoped Topology

noncomputable section

variable {M r ρ T : ℝ}

/-- The Schwarzschild metric function outside the horizon. -/
def metric (M r : ℝ) := 1 - 2*M/r

/-- Surface gravity with Killing time normalised at infinity. -/
def surfaceGravity (M : ℝ) := 1/(4*M)

/-- Equilibrium temperature in that same time coordinate. -/
def temperature (M : ℝ) := 1/(8*π*M)

/-- A Schwarzschild hole of positive mass has positive equilibrium temperature. -/
theorem positive (hm : 0 < M) : 0 < temperature M := by unfold temperature; positivity

private lemma metric_deriv (M : ℝ) (hr : 0 < r) : HasDerivAt (metric M) (2*M/r^2) r := by
  have h := ((hasDerivAt_const r (2*M)).fun_div (hasDerivAt_id' r) hr.ne').const_sub 1
  exact h.congr_deriv (by ring)

/-- The horizon is a simple zero and its outward derivative is twice
the surface gravity. -/
theorem horizon (hm : 0 < M) :
    metric M (2*M) = 0 ∧ HasDerivAt (metric M) (2 * surfaceGravity M) (2*M) ∧
    0 < surfaceGravity M := by
  refine ⟨by rw [metric, div_self (by positivity), sub_self], ?_,
    by unfold surfaceGravity; positivity⟩
  exact (metric_deriv M (by positivity)).congr_deriv (by unfold surfaceGravity; field_simp; norm_num)

/-- The radial change of coordinates that removes the coordinate singularity
from the radial metric coefficient. The true proper radius differs from ρ. -/
def radius (M ρ : ℝ) : ℝ := 2*M + ρ^2/(8*M)

/-- Proper distance per unit ρ on a ray of constant Euclidean time. -/
def stretch (M ρ : ℝ) : ℝ := √(1 + (ρ/(4*M))^2)

/-- A point with positive ρ lies outside the horizon and has this exact lapse. -/
theorem radial_clock (hm : 0 < M) (hρ : 0 < ρ) :
    2*M < radius M ρ ∧
    clockRate M (radius M ρ) = ρ * surfaceGravity M / stretch M ρ := by
  refine ⟨lt_add_of_pos_right _ (by positivity), ?_⟩
  have e : 1-2*M/radius M ρ = (ρ/(4*M))^2/(1+(ρ/(4*M))^2) := by
    unfold radius
    field_simp
    ring
  rw [clockRate, e, sqrt_div (by positivity), sqrt_sq (by positivity), stretch,
    surfaceGravity, ← mul_div_assoc, mul_one]

/-- Pulling back dr²/f gives the square of the regular radial coefficient. -/
theorem radial_metric (hm : 0 < M) (hρ : 0 < ρ) :
    deriv (radius M) ρ ^ 2 / metric M (radius M ρ) = stretch M ρ ^ 2 := by
  have h := (((hasDerivAt_id' ρ).fun_pow 2).div_const (8*M)).const_add (2*M)
  have h' := radial_clock hm hρ
  have hp := (clockRate_pos hm.le h'.1)
  have hsq : metric M (radius M ρ) = (ρ * surfaceGravity M / stretch M ρ)^2 := by
    rw [← h'.2, clockRate, sq_sqrt (sqrt_pos.mp hp).le]
    rfl
  have hs : 0 < stretch M ρ := by unfold stretch; positivity
  unfold radius at hsq ⊢
  rw [h.deriv, hsq]
  norm_num [surfaceGravity]
  field_simp
  norm_num

/-- Proper radius integrated from the tip of the Euclidean section. -/
def distance (M ρ : ℝ) := ∫ x in (0 : ℝ)..ρ, stretch M x

/-- The chosen radial coordinate agrees with proper distance to first order. -/
theorem distance_limit (M : ℝ) :
    Tendsto (fun ρ => distance M ρ / ρ) (𝓝[>] 0) (𝓝 1) := by
  have h : Continuous (stretch M) := by unfold stretch; fun_prop
  have d : HasDerivAt (distance M) (stretch M 0) 0 :=
    intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
      h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt
  simpa [div_eq_mul_inv, smul_eq_mul, mul_comm, distance, stretch] using d.tendsto_slope_zero_right

/-- The limiting circumference-to-radius ratio is period times surface gravity. -/
theorem cone_limit (hm : 0 < M) (P : ℝ) :
    Tendsto (fun ρ => P * clockRate M (radius M ρ) / distance M ρ)
      (𝓝[>] 0) (𝓝 (P * surfaceGravity M)) := by
  have hs : Tendsto (stretch M) (𝓝[>] 0) (𝓝 1) := by
    have h : Continuous (stretch M) := by unfold stretch; fun_prop
    simpa [stretch] using (h.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
  have h := ((tendsto_const_nhds (x := P * surfaceGravity M)).div hs one_ne_zero).div
    (distance_limit M) one_ne_zero
  rw [div_one, div_one] at h
  refine h.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun ρ hρ => ?_)
  have hρ' : 0 < ρ := hρ
  simp only [Pi.div_apply, (radial_clock hm hρ').2, div_div_eq_mul_div]
  ring

/-- Euclidean regularity with period 1/T fixes a unique positive
temperature. Both the geometric condition and the temperature are explicit. -/
theorem regular_iff (hm : 0 < M) (ht : 0 < T) :
    Tendsto (fun ρ => (1/T) * clockRate M (radius M ρ) / distance M ρ)
      (𝓝[>] 0) (𝓝 (2*π)) ↔ T = temperature M := by
  have h := cone_limit hm (1/T)
  refine ⟨fun h' => ?_, fun h' => ?_⟩
  · have e := tendsto_nhds_unique h h'
    unfold surfaceGravity at e
    unfold temperature
    field_simp at e ⊢
    linarith
  · rw [show 2*π = 1/T * surfaceGravity M by
      rw [h', temperature, surfaceGravity]; field_simp; norm_num]
    exact h

/-- The same temperature is the Rindler reference value at the surface
gravity of the horizon. -/
theorem reference (M : ℝ) : temperature M = Rindler.reference (surfaceGravity M) := by
  rw [temperature, Rindler.reference, surfaceGravity, div_div]
  ring

/-- Tolman temperature of a static equilibrium bath outside the horizon. -/
def localTemperature (M r : ℝ) : ℝ := temperature M / clockRate M r

/-- Proper acceleration of a supported observer at areal radius r. -/
def acceleration (M r : ℝ) : ℝ := M / (r^2 * clockRate M r)

/-- The proper radial derivative of log N equals dN/dr because dℓ = dr/N.
Both expressions give the same acceleration. -/
theorem clock_deriv (hm : 0 < M) (hr : 2*M < r) :
    HasDerivAt (clockRate M) (acceleration M r) r ∧
    clockRate M r * deriv (fun s => log (clockRate M s)) r = acceleration M r := by
  have hp := clockRate_pos hm.le hr
  have hr' := lt_trans (by positivity : 0 < 2*M) hr
  have h : HasDerivAt (clockRate M) (acceleration M r) r := by
    have hn : 0 < metric M r := sqrt_pos.mp hp
    apply ((metric_deriv M hr').sqrt hn.ne').congr_deriv
    change 2*M/r^2 / (2 * clockRate M r) = acceleration M r
    unfold acceleration
    field_simp
  exact ⟨h, by rw [(h.log hp.ne').deriv]; field_simp⟩

/-- Both the supported clock and the mode energy are redshifted by N.
The same mode has the same Bose occupation in the local and Killing
descriptions. We assume zero chemical potential and no greybody filtering. -/
theorem occupation (hm : 0 < M) (hr : 2*M < r) {E : ℝ} (he : 0 < E) :
    clockRate M r * localTemperature M r = temperature M ∧
    QuantumModes.bose ((E / clockRate M r) / localTemperature M r) =
      QuantumModes.bose (E / temperature M) ∧
    0 < QuantumModes.bose (E / temperature M) := by
  have hn := clockRate_pos hm.le hr
  unfold localTemperature
  refine ⟨by field_simp, congrArg _ (div_div_div_cancel_right₀ hn.ne' _ _), ?_⟩
  exact one_div_pos.mpr (sub_pos.mpr (one_lt_exp_iff.mpr (div_pos he (positive hm))))

/-- At finite exterior radius the flat-space acceleration scale is strictly
below the local Tolman temperature. Their ratio is (2M/r)². -/
theorem acceleration_ratio (hm : 0 < M) (hr : 2*M < r) :
    Rindler.temperature (acceleration M r) / localTemperature M r = (2*M/r)^2 ∧
    Rindler.temperature (acceleration M r) < localTemperature M r := by
  have hn := clockRate_pos hm.le hr
  have hr' := lt_trans (by positivity : 0 < 2*M) hr
  have ht : 0 < localTemperature M r := div_pos (positive hm) hn
  have h : Rindler.temperature (acceleration M r) / localTemperature M r = (2*M/r)^2 := by
    unfold Rindler.temperature acceleration localTemperature temperature
    field_simp
    norm_num
  refine ⟨h,(div_lt_one ht).mp ?_⟩
  rw [h]
  exact pow_lt_one₀ (by positivity) ((div_lt_one hr').mpr hr) (by decide)

/-- Approaching the horizon, the acceleration scale becomes asymptotically
equal to the local temperature. Both quantities individually diverge. -/
theorem near_horizon (hm : 0 < M) :
    Tendsto (fun r => Rindler.temperature (acceleration M r) / localTemperature M r)
      (𝓝[>] (2*M)) (𝓝 1) := by
  have hp : 0 < 2*M := by positivity
  have h : ContinuousAt (fun r => (2*M/r)^2) (2*M) := by fun_prop (disch := positivity)
  have hc := h.continuousWithinAt (s := Ioi (2*M)) |>.tendsto
  rw [div_self hp.ne', one_pow] at hc
  exact hc.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ hr =>
    (acceleration_ratio hm hr).1.symm)

private lemma clock_limit (hm : 0 < M) :
    Tendsto (clockRate M) (𝓝[>] (2*M)) (𝓝[>] 0) := by
  have h : ContinuousAt (clockRate M) (2*M) :=
    (horizon hm).2.1.continuousAt.sqrt
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono
    (fun _ hr => clockRate_pos hm.le hr)⟩
  have hc := h.continuousWithinAt (s := Ioi (2*M)) |>.tendsto
  rw [show clockRate M (2*M) = 0 from by
    change √(metric M (2*M)) = 0; rw [(horizon hm).1, sqrt_zero]] at hc
  exact hc

/-- The divergence of the local temperature occurs only as a limit of
supported clocks. There is no static observer on the horizon. -/
theorem diverges (hm : 0 < M) :
    Tendsto (localTemperature M) (𝓝[>] (2*M)) atTop := by
  unfold localTemperature
  simp only [div_eq_mul_inv]
  exact (tendsto_inv_nhdsGT_zero.comp (clock_limit hm)).const_mul_atTop (positive hm)

/-- Even the absolute difference of the two divergent temperatures tends
to zero at the horizon. -/
theorem difference_limit (hm : 0 < M) :
    Tendsto (fun r => localTemperature M r - Rindler.temperature (acceleration M r))
      (𝓝[>] (2*M)) (𝓝 0) := by
  have h : ContinuousAt (fun r => temperature M * clockRate M r * (1 + 2*M/r)) (2*M) := by
    have hc : ContinuousAt (clockRate M) (2*M) := (horizon hm).2.1.continuousAt.sqrt
    fun_prop (disch := positivity)
  have hc := h.continuousWithinAt (s := Ioi (2*M)) |>.tendsto
  rw [show clockRate M (2*M) = 0 from by
    change √(metric M (2*M)) = 0; rw [(horizon hm).1, sqrt_zero], mul_zero, zero_mul] at hc
  refine hc.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr => ?_)
  have hr' : 2*M < r := hr
  have hp := clockRate_pos hm.le hr'
  have ht : 0 < localTemperature M r := div_pos (positive hm) hp
  have e := (div_eq_iff ht.ne').mp (acceleration_ratio hm hr').1
  rw [e, ← one_sub_mul, show 1-(2*M/r)^2 = (1-2*M/r)*(1+2*M/r) by ring, localTemperature]
  have hsq : clockRate M r ^ 2 = 1-2*M/r := sq_sqrt (sqrt_pos.mp hp).le
  rw [← hsq]
  field_simp

/-- The redshifted acceleration of a supported observer tends to the
surface gravity as the radius decreases to 2M. -/
theorem surface_limit (hm : 0 < M) :
    Tendsto (fun r => clockRate M r * acceleration M r)
      (𝓝[>] (2*M)) (𝓝 (surfaceGravity M)) := by
  have h : ContinuousAt (fun r : ℝ => M / r^2) (2*M) := by fun_prop (disch := positivity)
  have hc := h.continuousWithinAt (s := Ioi (2*M)) |>.tendsto
  rw [show M / (2*M)^2 = surfaceGravity M by unfold surfaceGravity; field_simp; norm_num] at hc
  refine hc.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun r hr => ?_)
  have hp := clockRate_pos hm.le hr
  unfold acceleration
  rw [div_mul_eq_div_div, mul_div_cancel₀ _ hp.ne']

end

end PhyslibStatisticalMechanics.Hawking
