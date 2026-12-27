/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Fields.Detector
import PhyslibStatisticalMechanics.Relativistic.Equilibrium
import PhyslibStatisticalMechanics.Quantum.MasterEquation

/-!
# Rindler clocks and the Unruh thermometer

On the right wedge X > |T| use positive proper distance ρ and coordinate
time t, with arbitrary positive boost scale κ. Then T = ρ sinh(κt),
X = ρ cosh(κt). We compute the metric and proper acceleration. Use
ℏ = k_B = c = 1.

For the Minkowski vacuum and detector model specified in `Detector`,
the temperature inferred by detailed balance is unique for any positive
gap and nonzero coupling. All static Rindler probes then share a single
redshifted temperature, as in the Tolman law. The rate equation for a
weakly coupled two-level probe is an additional Markov assumption.
These are statements about this response and correlation function.
The calculation covers the scalar two-point function along this orbit.
-/

namespace PhyslibStatisticalMechanics.Rindler

open Real Set Filter Quantum Quantum.DetailedBalance
open scoped Topology

noncomputable section

variable {κ ρ a g T Δ : ℝ}

/-- Proper time per coordinate time for a static probe. -/
def lapse (κ ρ : ℝ) := κ*ρ

/-- Proper acceleration magnitude on the static orbit ρ > 0. -/
def acceleration (ρ : ℝ) := 1/ρ

/-- Minkowski time coordinate. -/
def time (κ ρ t : ℝ) := ρ * sinh (κ*t)

/-- Minkowski longitudinal coordinate. -/
def position (κ ρ t : ℝ) := ρ * cosh (κ*t)

/-- The pullback metric on any differentiable path in wedge coordinates.
In particular, a static clock measures proper time κρ dt. -/
theorem metric (κ : ℝ) {r t : ℝ → ℝ} {s u v : ℝ} (hr : HasDerivAt r u s) (ht : HasDerivAt t v s) :
    deriv (fun l => position κ (r l) (t l)) s ^ 2 -
    deriv (fun l => time κ (r l) (t l)) s ^ 2 =
    u^2 - (lapse κ (r s) * v)^2 := by
  have h := ht.const_mul κ
  unfold position time lapse
  rw [(hr.fun_mul h.cosh).deriv, (hr.fun_mul h.sinh).deriv]
  linear_combination (u^2 - (κ*r s*v)^2) * cosh_sq_sub_sinh_sq (κ*t s)

/-- The fixed-ρ worldline stays in the right wedge and is exactly the
orbit of `Vacuum.pullback` in proper time. -/
theorem orbit (κ t : ℝ) (hρ : 0 < ρ) :
    |time κ ρ t| < position κ ρ t ∧
    time κ ρ t = Vacuum.time (acceleration ρ) (lapse κ ρ*t) ∧
    position κ ρ t = Vacuum.position (acceleration ρ) (lapse κ ρ*t) := by
  unfold time position Vacuum.time Vacuum.position lapse acceleration
  rw [show 1/ρ*(κ*ρ*t) = κ*t by field_simp]
  refine ⟨?_, by field_simp, by field_simp⟩
  rw [abs_mul, abs_of_pos hρ]
  apply mul_lt_mul_of_pos_left _ hρ
  rw [abs_lt]
  have hl := sinh_lt_cosh (-(κ*t))
  rw [sinh_neg, cosh_neg] at hl
  exact ⟨by linarith, sinh_lt_cosh _⟩

/-- The unit timelike velocity and spacelike four-acceleration along
the proper-time orbit, with acceleration magnitude a. -/
theorem proper_acceleration (ha : 0 < a) (τ : ℝ) :
    deriv (Vacuum.position a) τ ^ 2 - deriv (Vacuum.time a) τ ^ 2 = -1 ∧
    deriv (deriv (Vacuum.position a)) τ ^ 2 - deriv (deriv (Vacuum.time a)) τ ^ 2 = a^2 := by
  have dx : deriv (Vacuum.position a) = fun t => sinh (a*t) := by
    funext t
    exact ((((hasDerivAt_id' t).const_mul a).cosh.div_const a).congr_deriv
      (show sinh (a*t) * (a*1) / a = sinh (a*t) by field_simp)).deriv
  have dt : deriv (Vacuum.time a) = fun t => cosh (a*t) := by
    funext t
    exact ((((hasDerivAt_id' t).const_mul a).sinh.div_const a).congr_deriv
      (show cosh (a*t) * (a*1) / a = cosh (a*t) by field_simp)).deriv
  rw [dx, dt]
  have h := (hasDerivAt_id' τ).const_mul a
  rw [h.sinh.deriv, h.cosh.deriv]
  exact ⟨by linarith [cosh_sq_sub_sinh_sq (a*τ)],
    by linear_combination a^2 * cosh_sq_sub_sinh_sq (a*τ)⟩

/-- Temperature in local proper time for acceleration a. -/
def temperature (a : ℝ) : ℝ := a/(2*π)

/-- Temperature in the reference time t. -/
def reference (κ : ℝ) : ℝ := κ/(2*π)

/-- The boost scale rescales the reference temperature but leaves the
proper temperature equal to 1/(2πρ). -/
theorem tolman (κ : ℝ) (hρ : 0 < ρ) :
    temperature (acceleration ρ) = 1/(2*π*ρ) ∧
    lapse κ ρ * temperature (acceleration ρ) = reference κ := by
  unfold temperature acceleration lapse reference
  constructor <;> field_simp

/-- The KMS reflection of the accelerated two-point kernel in boost time.
Boundary values are taken from the interior as in `Vacuum`. -/
theorem boost_reflection (hκ : 0 < κ) (z : ℂ) :
    Vacuum.kernel (κ*(-z - ↑(1/reference κ)*Complex.I)) = Vacuum.kernel (κ*z) := by
  have hn : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
  rw [show (κ : ℂ)*(-z - ↑(1/reference κ)*Complex.I) =
      -(κ*z) - 2*π*Complex.I by
        unfold reference
        push_cast
        field_simp, Vacuum.reflection]

/-- A positive-gap thermometer selects a unique temperature from the
actual upward and downward rates. This is the Unruh temperature for the
stationary vacuum response evaluated by `Detector.fourier_limit`. -/
theorem temperature_iff (ha : 0 < a) (hΔ : 0 < Δ) (hg : g ≠ 0) (hT : 0 < T) :
    Detector.rate g a (-Δ) = exp (Δ/T) * Detector.rate g a Δ ↔ T = temperature a := by
  have h := (Detector.positive hg ha hΔ).1
  rw [Detector.detailed_balance g ha, mul_left_inj' h.ne', exp_injective.eq_iff, temperature,
    div_eq_div_iff ha.ne' hT.ne', eq_div_iff (by positivity : 2*π ≠ 0)]
  constructor
  · intro he
    apply mul_right_cancel₀ hΔ.ne'
    linarith
  · intro he
    linear_combination Δ*he

/-- Total population relaxation rate of the probe. -/
def total (g a Δ : ℝ) := Detector.rate g a Δ + Detector.rate g a (-Δ)

/-- The spectral rates realise precisely the pair used in the thermal
master equation, including when the gap vanishes. -/
theorem rates (g Δ : ℝ) (ha : 0 < a) :
    Detector.rate g a Δ = upRate (1/temperature a) Δ (total g a Δ) ∧
    Detector.rate g a (-Δ) = downRate (1/temperature a) Δ (total g a Δ) := by
  apply (rates_iff _ _ _ _ _).mp
  refine ⟨rfl, ?_⟩
  rw [Detector.detailed_balance g ha, ← mul_assoc, ← exp_add,
    show -(1/temperature a)*Δ + 2*π*Δ/a = 0 by unfold temperature; field_simp; ring,
    exp_zero, one_mul]

/-- A detector at nonzero coupling relaxes at a strictly positive rate. -/
theorem total_pos (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ) : 0 < total g a Δ := by
  rcases hΔ.eq_or_lt with h | h
  · rw [← h]
    simp only [total, neg_zero, Detector.rate, Detector.response, ite_true]
    positivity
  exact add_pos (Detector.positive hg ha h).1 (Detector.positive hg ha h).2

/-- The steady excited population is the same one obtained by the
supported thermometers in the static gravitational calculation. -/
theorem population (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ) :
    Detector.rate g a Δ / total g a Δ = Tolman.excited Δ (temperature a) := by
  rw [(rates g Δ ha).1, upRate, Tolman.excited, QuantumModes.fermi_probability,
    one_div, inv_mul_eq_div, mul_comm, mul_div_cancel_right₀ _ (total_pos ha hg hΔ).ne']

/-- A thermometer defined directly by the two regulated Minkowski Fourier
integrals has one possible positive reading. Neither the Planck factor nor
a spectral detailed balance hypothesis is needed as an input. -/
theorem fourier_temperature_iff (ha : 0 < a) (hΔ : 0 < Δ) (hT : 0 < T) :
    (∃ u d : ℝ,
      Tendsto (Detector.regulated a Δ) (𝓝[>] 0) (𝓝 ↑u) ∧
      Tendsto (Detector.regulated a (-Δ)) (𝓝[>] 0) (𝓝 ↑d) ∧
      d = exp (Δ/T) * u) ↔ T = temperature a := by
  have h := temperature_iff ha hΔ one_ne_zero hT
  simp only [Detector.rate, one_pow, one_mul] at h
  refine ⟨?_, fun t => ⟨_, _, Detector.fourier_limit ha Δ, Detector.fourier_limit ha (-Δ), h.mpr t⟩⟩
  rintro ⟨u,d,hu,hd,e⟩
  have eu := Complex.ofReal_injective (tendsto_nhds_unique hu (Detector.fourier_limit ha Δ))
  have ed := Complex.ofReal_injective (tendsto_nhds_unique hd (Detector.fourier_limit ha (-Δ)))
  exact h.mp (by rwa [← eu, ← ed])

/-- Excited population after a proper time t in the Markov model. -/
def evolved (g a Δ p t : ℝ) :=
  let Γ := total g a Δ
  let q := Detector.rate g a Δ / Γ
  q + exp (-Γ*t) * (p-q)

/-- The population formula agrees with the diagonal part of the thermal
qubit channel, without assuming a particular initial coherence. -/
theorem master_population (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ) (p : ℝ) :
    evolved g a Δ p = MasterEquation.excited (1/temperature a) Δ (total g a Δ) p := by
  funext t
  simp only [evolved, population ha hg hΔ, Tolman.excited, QuantumModes.fermi_probability,
    MasterEquation.excited, Thermalisation.population, one_div, inv_mul_eq_div]

/-- The population satisfies the rate equation for the spectral rates,
including the coincident gap. -/
theorem rate_equation (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ) (p t : ℝ) :
    HasDerivAt (evolved g a Δ p)
      (Detector.rate g a Δ * (1 - evolved g a Δ p t) -
        Detector.rate g a (-Δ) * evolved g a Δ p t) t := by
  rw [master_population ha hg hΔ, (rates g Δ ha).1, (rates g Δ ha).2]
  exact MasterEquation.excited_deriv _ _ _ _ _

/-- Assume the qubit generator with separate raising and lowering jumps.
It damps coherence even at Δ = 0. The population rates alone do not imply
this choice at degeneracy: a single Hermitian σₓ jump would preserve the
real part of the coherence.
For physical density matrices the input additionally satisfies
0 ≤ p ≤ 1 and |z|² ≤ p(1−p). The convergence itself is algebraic. -/
theorem relaxes (ha : 0 < a) (hg : g ≠ 0) (hΔ : 0 ≤ Δ) (p : ℝ) (z : ℂ) :
    Tendsto (MasterEquation.solution (1/temperature a) Δ (total g a Δ) p z) atTop
      (𝓝 (Thermalisation.state (Tolman.excited Δ (temperature a)) 0)) := by
  simpa only [Tolman.excited, QuantumModes.fermi_probability, one_div, inv_mul_eq_div] using
    MasterEquation.relaxes (1/temperature a) Δ p z (total_pos ha hg hΔ)

/-- In the inertial limit a positive gap loses its upward transitions.
Only the exponential decay from the initial excited population remains. -/
theorem inertial (hg : g ≠ 0) (hΔ : 0 < Δ) (p t : ℝ) :
    Tendsto (fun a => evolved g a Δ p t) (𝓝[>] 0)
      (𝓝 (p * exp (-(g^2*Δ/(2*π))*t))) := by
  have up := Detector.inertial_up g hΔ
  have rate := up.add (Detector.inertial_down g hΔ)
  rw [zero_add] at rate
  have q := up.div rate (by positivity)
  rw [zero_div] at q
  have hc := (continuous_exp.tendsto _).comp (rate.neg.mul_const t)
  have ans := q.add (hc.mul ((tendsto_const_nhds (x := p)).sub q))
  simpa only [sub_zero, zero_add, mul_comm p, evolved, total, Pi.div_apply, Function.comp_apply]
    using ans

end

end PhyslibStatisticalMechanics.Rindler
