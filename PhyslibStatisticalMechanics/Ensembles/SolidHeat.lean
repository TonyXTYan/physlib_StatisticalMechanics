/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Radiation

/-!
# Einstein and Debye heat capacities

At fixed volume we treat the vibrational modes as independent oscillators of
temperature-independent frequency. Divide the heat capacity per atom by k_B.
An oscillator has energy gap k_B θ, so its dimensionless gap x is θ/T.

In the Einstein model all three modes per atom have the same θ. The Debye
continuum instead takes the reduced density 9u² du for frequencies u in (0,1)
in units of the cut-off. Both give three modes per atom. We sum single-mode
heat capacities as the model definition. No interchange of a derivative with
an integral or lattice derivation of the density of states is assumed.
-/

namespace PhyslibStatisticalMechanics.SolidHeat

open MeasureTheory Real Filter Set QuantumModes
open scoped Topology
noncomputable section

/-- Single oscillator heat capacity in units of k_B at dimensionless gap x > 0. -/
def modeCapacity (x : ℝ) := x^2 * (exp x / (exp x - 1)^2)

/-- This same capacity is obtained from the Bose occupation variance. -/
theorem capacity_fluctuation {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => boseLaw x n * (n - bose x)^2 * x^2) (modeCapacity x) := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  convert (bose_variance hx).mul_right (x^2) using 1
  rw [modeCapacity, bose]
  field_simp
  ring

variable {θ T : ℝ}

/-- Differentiate the oscillator mean energy divided by k_B, omitting any
constant ground energy. The gap and the temperature are positive. -/
theorem capacity_derivative (hθ : 0 < θ) (hT : 0 < T) :
    HasDerivAt (fun t => θ * bose (θ/t)) (modeCapacity (θ/T)) T := by
  have he := sub_pos.mpr (one_lt_exp_iff.mpr (div_pos hθ hT))
  have h := (hasDerivAt_const T θ).div (hasDerivAt_id' T) hT.ne'
  refine (((hasDerivAt_const T (1 : ℝ)).div (h.exp.sub_const 1) he.ne').const_mul θ).congr_deriv ?_
  simp only [modeCapacity, Pi.div_apply]
  field_simp
  ring

/-- The classical limit gives one unit of heat capacity per mode. -/
theorem mode_classical : Tendsto modeCapacity (𝓝[>] 0) (𝓝 1) := by
  have hh : Tendsto (fun x : ℝ => exp x) (𝓝[>] 0) (𝓝 1) := by
    simpa [ContinuousWithinAt] using (continuous_exp.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  have h := (tendsto_rayleighJeans.pow 2).mul hh
  rw [one_pow, one_mul] at h
  apply h.congr
  intro x
  simp only [modeCapacity, bose, div_eq_mul_inv, ← inv_pow]
  ring

/-- Leading low-temperature asymptotic for the Einstein mode. -/
theorem mode_frozen_ratio :
    Tendsto (fun x => modeCapacity x / (x^2 * exp (-x))) atTop (𝓝 1) := by
  have h : Tendsto (fun x => 1 - exp (-x)) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_exp_neg_atTop_nhds_zero
  apply (show Tendsto (fun x => ((1 - exp (-x))^2)⁻¹) atTop (𝓝 1) by
    simpa using (h.pow 2).inv₀ (by norm_num)).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  rw [modeCapacity, exp_neg, show 1 - (exp x)⁻¹ = (exp x-1)/exp x by field_simp]
  field_simp

/-- The Einstein heat capacity per atom divided by k_B. -/
def einstein (θ T : ℝ) := 3 * modeCapacity (θ/T)

private theorem gap_high (hθ : 0 < θ) :
    Tendsto (fun t : ℝ => θ/t) atTop (𝓝[>] 0) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨tendsto_const_nhds.div_atTop tendsto_id, (eventually_gt_atTop 0).mono
    fun _ ht => div_pos hθ ht⟩

private theorem gap_low (hθ : 0 < θ) :
    Tendsto (fun t : ℝ => θ/t) (𝓝[>] 0) atTop := by
  simpa [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hθ

/-- Dulong–Petit limit at high temperature in the Einstein model. -/
theorem einstein_classical (hθ : 0 < θ) : Tendsto (einstein θ) atTop (𝓝 3) := by
  unfold einstein
  simpa [Function.comp_def] using (mode_classical.comp (gap_high hθ)).const_mul 3

/-- Einstein heat capacity vanishes at zero temperature. -/
theorem einstein_low (hθ : 0 < θ) : Tendsto (einstein θ) (𝓝[>] 0) (𝓝 0) := by
  have h := mode_frozen_ratio.mul (tendsto_pow_mul_exp_neg_atTop_nhds_zero 2)
  have hz : Tendsto modeCapacity atTop (𝓝 0) := by
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_mul_cancel₀ _ (by positivity)
  unfold einstein
  simpa [Function.comp_def] using (hz.comp (gap_low hθ)).const_mul 3

/-- Weight for the Debye integral after rescaling the frequency by k_B T/h. -/
def density (x : ℝ) := x^2 * modeCapacity x

/-- The complete Debye integral is 4π⁴/15, evaluated by positive terms. -/
theorem debye_integral : (∫ x in Ioi 0, density x) = 4*π^4/15 := by
  let f (x : ℝ) := exp x / (exp x-1)^2
  have e : density = fun x => x^(1+3 : ℕ) * f x := by
    funext x
    unfold density modeCapacity f
    ring
  have hs (x : ℝ) (hx : 0 < x) : HasSum
      (fun n : ℕ => (n+1 : ℝ)^1 * exp (-((n+1)*x))) (f x) := by
    have r : ‖exp (-x)‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), exp_lt_one_iff]; exact neg_lt_zero.mpr hx
    have h₀ : HasSum (fun n : ℕ => (n : ℝ) * exp (-x)^n) (exp (-x) / (1-exp (-x))^2) :=
      hasSum_coe_mul_geometric_of_norm_lt_one r
    have h := (hasSum_nat_add_iff' (f := fun n : ℕ => (n : ℝ) * exp (-x)^n) 1).mpr h₀
    convert h using 1
    · funext n
      rw [pow_one, ← exp_nat_mul]
      push_cast
      rw [mul_neg]
    · simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero, exp_neg, f]
      rw [show 1 - (exp x)⁻¹ = (exp x-1)/exp x by field_simp]
      have he := sub_pos.mpr (one_lt_exp_iff.mpr hx)
      field_simp
  rw [e, Radiation.integral_series 1 f hs]
  norm_num [Nat.factorial]
  ring

private theorem integrable : IntegrableOn density (Ioi 0) := by
  by_contra h
  have hi := debye_integral
  rw [integral_undef h] at hi
  exact (show 0 < 4*π^4/15 by positivity).ne hi

/-- Per atom in units of k_B. Here θ is the Debye temperature and the
upper limit θ/T is the maximum mode energy divided by k_B T. -/
def debye (θ T : ℝ) := 9 * (T/θ)^3 * ∫ x in (0 : ℝ)..θ/T, density x

/-- The assumed quadratic density of states counts three modes per atom. -/
theorem mode_count : (∫ u : ℝ in (0 : ℝ)..1, 9*u^2) = 3 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  norm_num

/-- Integrating the oscillator capacities over fractional frequency u gives
the Debye expression with the dimensionless cut-off θ/T. -/
theorem debye_modes (hθ : 0 < θ) (hT : 0 < T) :
    (∫ u : ℝ in (0 : ℝ)..1, 9*u^2 * modeCapacity (θ*u/T)) = debye θ T := by
  have e : (fun u : ℝ => 9*u^2 * modeCapacity (θ*u/T)) =
      fun u => (9*(T/θ)^2) * density (θ/T*u) := by
    funext u
    rw [density, show θ*u/T = θ/T*u by ring]
    field_simp
  rw [e, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left density (div_pos hθ hT).ne',
    mul_zero, mul_one, smul_eq_mul, debye]
  field_simp

/-- Exact cubic low-temperature law in the Debye model. -/
theorem debye_low (hθ : 0 < θ) :
    Tendsto (fun t => debye θ t / (t/θ)^3) (𝓝[>] 0) (𝓝 (12*π^4/5)) := by
  have h := (intervalIntegral_tendsto_integral_Ioi 0 integrable (gap_low hθ)).const_mul 9
  rw [debye_integral, show 9*(4*π^4/15) = 12*π^4/5 by ring] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  change 0 < t at ht
  rw [debye]
  field_simp


private theorem scaled_quadratic (hθ : 0 < θ) (hT : 0 < T) (b : ℝ) :
    9 * (T/θ)^3 * (∫ x : ℝ in (0 : ℝ)..θ/T, x^2*b) = 3*b := by
  rw [intervalIntegral.integral_mul_const, integral_pow]
  norm_num
  field_simp
  ring

/-- Dulong–Petit limit at high temperature in the Debye continuum. -/
theorem debye_classical (hθ : 0 < θ) : Tendsto (debye θ) atTop (𝓝 3) := by
  have bound {a b : ℝ} (ha : a < 1) (hb : 1 < b) :
      ∀ᶠ t in atTop, 3*a ≤ debye θ t ∧ debye θ t ≤ 3*b := by
    obtain ⟨δ, hδ, hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (mode_classical (Ioo_mem_nhds ha hb))
    filter_upwards [(gap_high hθ) (Ioo_mem_nhdsGT hδ), eventually_gt_atTop (0 : ℝ)]
      with t ht hp
    have hu : 0 < θ/t := div_pos hθ hp
    have hi : IntervalIntegrable density volume 0 (θ/t) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hu.le).mpr
        (integrable.mono_set (fun _ h => h.1))
    have hq (c : ℝ) : IntervalIntegrable (fun x : ℝ => x^2*c) volume 0 (θ/t) :=
      (by fun_prop : Continuous (fun x : ℝ => x^2*c)).intervalIntegrable _ _
    rw [← scaled_quadratic hθ hp a, ← scaled_quadratic hθ hp b, debye]
    constructor
    · refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on_of_le_Ioo hu.le (hq a) hi ?_) (by positivity)
      intro x hx
      exact mul_le_mul_of_nonneg_left (hd (show x ∈ Ioo 0 δ from ⟨hx.1, hx.2.trans ht.2⟩)).1.le
        (sq_nonneg _)
    · refine mul_le_mul_of_nonneg_left
        (intervalIntegral.integral_mono_on_of_le_Ioo hu.le hi (hq b) ?_) (by positivity)
      intro x hx
      exact mul_le_mul_of_nonneg_left (hd (show x ∈ Ioo 0 δ from ⟨hx.1, hx.2.trans ht.2⟩)).2.le
        (sq_nonneg _)
  rw [tendsto_order]
  constructor
  · intro y hy
    filter_upwards [bound (a := (y+3)/6) (b := 2) (by linarith) (by norm_num)] with t ht
    linarith [ht.1]
  · intro y hy
    filter_upwards [bound (a := 0) (b := (y+3)/6) (by norm_num) (by linarith)] with t ht
    linarith [ht.2]

end
end PhyslibStatisticalMechanics.SolidHeat
