/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.QuantumModes
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The three-dimensional ideal Fermi gas

Assume non-interacting fermions with dispersion E = p²/(2m), degeneracy g
and a continuum of momentum states with g/h³ states per unit spatial and
momentum volume. Here h is Planck's constant. The angular integral in
three dimensions contributes 4π. Surface and finite-size corrections to
this continuum approximation are outside the model.

We derive the density of states, the Fermi energy at number density n and
the pressure from the volume derivative of the ground-state energy. For
the low-temperature limit we keep the chemical potential fixed and let
β = 1/(k_B T) tend to infinity. The limit holds inside the number and
energy integrals, even on their unbounded energy domain.
-/

namespace PhyslibStatisticalMechanics.FermiGas
noncomputable section
open Real Filter MeasureTheory Set QuantumModes
open scoped Topology

/-- Coefficient A in the number of states per unit volume below E, A E^(3/2).
The degeneracy g includes spin and h denotes Planck's constant. -/
def coefficient (g m h : ℝ) : ℝ := 4 * π * g / (3 * h^3) * (2*m) ^ (3/2 : ℝ)

/-- Integrated density of states up to energy E, per unit volume. -/
def count (A E : ℝ) : ℝ := A * E ^ (3/2 : ℝ)

/-- States per unit volume per unit energy. -/
def density (A E : ℝ) : ℝ := (3/2) * A * √E

/-- Fermi energy at number density n in the continuum model. -/
def fermiEnergy (A n : ℝ) : ℝ := (n / A) ^ (2/3 : ℝ)

variable {g m h A n E N V : ℝ}

/-- The density-of-states coefficient is positive for positive degeneracy, mass and Planck constant. -/
theorem coefficient_pos (hg : 0 < g) (hm : 0 < m) (hh : 0 < h) :
    0 < coefficient g m h := by
  unfold coefficient
  positivity

/-- Integrating the spherical momentum shells gives the cumulative count.
The momentum cut-off √(2mE) corresponds to nonrelativistic dispersion. -/
theorem count_eq_momentum_integral (hm : 0 < m) (hE : 0 ≤ E) (g h : ℝ) :
    count (coefficient g m h) E =
      ∫ p in (0 : ℝ)..√(2*m*E), (4 * π * g / h^3) * p^2 := by
  rw [intervalIntegral.integral_const_mul, integral_pow]
  have root : √(2*m*E) ^ 3 = (2*m) ^ (3/2 : ℝ) * E ^ (3/2 : ℝ) := by
    rw [sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity),
      mul_rpow (by positivity) hE]
    norm_num
  norm_num [root, count, coefficient]
  ring

/-- The square-root law follows by differentiating the count. This includes
the band edge, using the indicated real-power extension there. -/
theorem count_deriv (A : ℝ) (_hE : 0 ≤ E) : HasDerivAt (count A) (density A E) E := by
  refine ((Real.hasDerivAt_rpow_const (x := E) (p := 3/2) (Or.inr (by norm_num))).const_mul
    A).congr_deriv ?_
  rw [density, sqrt_eq_rpow, show (3/2:ℝ) - 1 = 1/2 by norm_num]
  ring

/-- Filling the states through the Fermi energy gives exactly n particles
per volume, including the empty case. -/
theorem count_fermiEnergy (hA : 0 < A) (hn : 0 ≤ n) : count A (fermiEnergy A n) = n := by
  rw [count, fermiEnergy, ← rpow_mul (by positivity), show (2/3:ℝ)*(3/2) = 1 by norm_num,
    rpow_one]
  field_simp

/-- At non-negative energies the density fixes the Fermi energy uniquely. -/
theorem fermiEnergy_count (hA : 0 < A) (hE : 0 ≤ E) : fermiEnergy A (count A E) = E := by
  rw [fermiEnergy, count, mul_div_cancel_left₀ _ hA.ne', ← rpow_mul hE,
    show (3/2:ℝ)*(2/3) = 1 by norm_num, rpow_one]

private theorem energy_factor (A : ℝ) :
    (fun x : ℝ => x * density A x) =ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun x => (3/2) * A * x ^ (3/2 : ℝ)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := mem_Ioi.mp hx
  rw [density, sqrt_eq_rpow, show (3/2:ℝ) = 1/2 + 1 by norm_num,
    rpow_add_one hx'.ne']
  ring

/-- The ground-state energy per volume is three fifths of the Fermi
energy times the number density. -/
theorem energy_density (hA : 0 < A) (hn : 0 ≤ n) :
    (∫ E in (0 : ℝ)..fermiEnergy A n, E * density A E) = 3/5 * n * fermiEnergy A n := by
  have hp : 0 ≤ fermiEnergy A n := by unfold fermiEnergy; positivity
  rw [intervalIntegral.integral_of_le hp]
  have he : (fun x : ℝ => x * density A x) =ᵐ[volume.restrict (Ioc 0 (fermiEnergy A n))]
      (fun x => 3/2*A * x ^ (3/2 : ℝ)) :=
    ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (energy_factor A)
  rw [integral_congr_ae he, ← intervalIntegral.integral_of_le hp,
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num)),
    zero_rpow (by norm_num), rpow_add_of_nonneg hp (by norm_num) (by norm_num)]
  have eq := count_fermiEnergy hA hn
  unfold count at eq
  rw [rpow_one]
  linear_combination (3/5 * fermiEnergy A n) * eq

/-- Degeneracy pressure from −∂U/∂V at fixed particle number N, with
U = 3N E_F/5. In particular P = 2U/(3V) even at zero temperature. -/
theorem degeneracy_pressure (hA : 0 < A) (hN : 0 < N) (hV : 0 < V) :
    -deriv (fun v => 3/5 * N * fermiEnergy A (N/v)) V =
      2/5 * (N/V) * fermiEnergy A (N/V) := by
  have d := ((((hasDerivAt_const V N).div (hasDerivAt_id' V) hV.ne').div_const A).rpow_const
    (p := 2/3) (Or.inl (by dsimp; positivity))).const_mul (3/5 * N)
  simp only [Pi.div_apply] at d
  unfold fermiEnergy
  rw [d.deriv, rpow_sub_one (by positivity)]
  field_simp
  ring

variable {μ s β : ℝ}

/-- Low-temperature limit of a single orbital. An orbital at the fixed
chemical potential remains half occupied. -/
theorem occupation_limit (μ E : ℝ) :
    Tendsto (fun β : ℝ => fermi (β * (E-μ))) atTop
      (𝓝 (if E < μ then 1 else if E = μ then 1/2 else 0)) := by
  rcases lt_trichotomy E μ with h|h|h
  · have ht : Tendsto (fun β : ℝ => exp (β * (E-μ))) atTop (𝓝 0) := by
      simpa [Function.comp_def, ← mul_neg] using
        tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (sub_pos.mpr h))
    simpa [fermi, h, Pi.div_def] using (tendsto_const_nhds (x := (1:ℝ))).div (ht.add_const 1) (by norm_num)
  · subst E
    simp [fermi, show (1:ℝ) + 1 = 2 by norm_num]
  · have ht : Tendsto (fun β : ℝ => exp (β * (E-μ))) atTop atTop :=
      tendsto_exp_atTop.comp (tendsto_id.atTop_mul_const (sub_pos.mpr h))
    simp only [ite_eq_right h.not_gt, ite_eq_right h.ne']
    unfold fermi
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_const_nhds.div_atTop ht)
    · intro x
      positivity
    · intro x
      exact one_div_le_one_div_of_le (exp_pos _) (by linarith)

/-- The energy moment integrand, without the density-of-states coefficient. -/
def weight (s μ β x : ℝ) : ℝ := x ^ s * fermi (β * (x-μ))

private theorem measurable_weight (s μ β : ℝ) :
    AEStronglyMeasurable (weight s μ β) (volume.restrict (Ioi 0)) := by
  unfold weight fermi
  exact Measurable.aestronglyMeasurable (by fun_prop)

private theorem integrable_bound (hs : -1 < s) (μ : ℝ) (hβ : 0 < β) :
    Integrable (fun x : ℝ => exp (β*μ) * (x^s * exp (-β*x))) (volume.restrict (Ioi 0)) := by
  apply Integrable.const_mul
  simpa [IntegrableOn] using integrableOn_rpow_mul_exp_neg_mul_rpow hs zero_lt_one hβ

private theorem weight_bound (s : ℝ) (μ : ℝ) (hβ : 0 < β) {b : ℝ} (hb : β ≤ b) :
    ∀ᵐ x ∂volume.restrict (Ioi (0:ℝ)),
      ‖weight s μ b x‖ ≤ exp (β*μ) * (x^s * exp (-β*x)) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx' := mem_Ioi.mp hx
  have hd : 0 < exp (b * (x - μ)) + 1 := by positivity
  rw [weight, fermi, Real.norm_eq_abs, abs_of_pos (by positivity), mul_left_comm (exp _),
    ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total μ x with h|h
  · refine (one_div_le_one_div_of_le (exp_pos _) (le_add_of_nonneg_right zero_le_one)).trans ?_
    rw [one_div, ← exp_neg, exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr h)]
  · rw [div_le_iff₀ hd]
    have ht : 1 ≤ exp (β*μ + -β*x) := one_le_exp_iff.mpr (by nlinarith)
    nlinarith [exp_pos (b * (x-μ))]

/-- Every indicated moment converges at positive temperature, even if μ
is positive and a Boltzmann approximation would fail near the band edge. -/
theorem weight_integrable (hs : -1 < s) (μ : ℝ) (hβ : 0 < β) :
    IntegrableOn (weight s μ β) (Ioi 0) :=
  (integrable_bound hs μ hβ).mono' (measurable_weight s μ β) (weight_bound s μ hβ le_rfl)

/-- The continuum Fermi integral becomes a sharp cut-off at positive
chemical potential in the zero-temperature limit. -/
theorem moment_limit (hs : -1 < s) (hμ : 0 < μ) :
    Tendsto (fun β => ∫ x in Ioi (0:ℝ), weight s μ β x) atTop
      (𝓝 (μ ^ (s+1) / (s+1))) := by
  have he : (∫ x in Ioi (0:ℝ), (Iic μ).indicator (fun t => t ^ s) x) =
      μ ^ (s+1) / (s+1) := by
    rw [setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic, ← intervalIntegral.integral_of_le hμ.le,
      integral_rpow (Or.inl hs), zero_rpow (by linarith), sub_zero]
  rw [← he]
  refine tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall (measurable_weight s μ))
    ((eventually_ge_atTop 1).mono fun β hβ => weight_bound s μ zero_lt_one hβ)
    (integrable_bound hs μ zero_lt_one) ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne μ)] with x hx
  rcases lt_or_gt_of_ne hx with h|h
  · simpa [weight, indicator_of_mem (mem_Iic.mpr h.le), h] using
      (occupation_limit μ x).const_mul (x^s)
  · simpa [weight, indicator_of_notMem (notMem_Iic.mpr h), h.not_gt, hx] using
      (occupation_limit μ x).const_mul (x^s)

/-- The low-temperature particle density at fixed chemical potential is
the integrated density of states at μ. -/
theorem number_limit (A : ℝ) (hμ : 0 < μ) :
    Tendsto (fun β : ℝ => ∫ E in Ioi (0:ℝ), density A E * fermi (β * (E - μ)))
      atTop (𝓝 (count A μ)) := by
  have h := (moment_limit (s := 1/2) (by norm_num) hμ).const_mul (3/2 * A)
  have he (β : ℝ) : (∫ E in Ioi (0:ℝ), density A E * fermi (β * (E-μ))) =
      3/2 * A * ∫ E in Ioi (0:ℝ), weight (1/2) μ β E := by
    simp only [density, weight, sqrt_eq_rpow, ← integral_const_mul, mul_assoc]
  simp_rw [he]
  rw [show count A μ = 3/2 * A * (μ ^ ((1:ℝ)/2+1) / (1/2+1)) by
    rw [count, show (1:ℝ)/2+1 = 3/2 by norm_num]; ring]
  exact h

/-- The energy density converges to that of the filled Fermi sphere at μ. -/
theorem energy_limit (A : ℝ) (hμ : 0 < μ) :
    Tendsto (fun β : ℝ => ∫ E in Ioi (0:ℝ), E * density A E * fermi (β * (E - μ)))
      atTop (𝓝 (3/5 * count A μ * μ)) := by
  have h := (moment_limit (s := 3/2) (by norm_num) hμ).const_mul (3/2 * A)
  have he (β : ℝ) : (∫ E in Ioi (0:ℝ), E * density A E * fermi (β * (E-μ))) =
      3/2 * A * ∫ E in Ioi (0:ℝ), weight (3/2) μ β E := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [energy_factor A] with x hx
    rw [hx, weight, mul_assoc]
  simp_rw [he]
  rw [show 3/5 * count A μ * μ = 3/2 * A * (μ ^ ((3:ℝ)/2+1) / (3/2+1)) by
    rw [count, rpow_add_one hμ.ne']; ring]
  exact h

end
end PhyslibStatisticalMechanics.FermiGas
