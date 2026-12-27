/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.AreaLaw
import PhyslibStatisticalMechanics.Ensembles.Radiation

/-!
# A quasi-static evaporation model with a positive cut-off

Use Planck units. The model prescribes an outward luminosity α/M² at
infinity with constant α > 0, and no incoming energy. This is a distinct
physical assumption from the static equilibrium calculation. It uses the
instantaneous Schwarzschild temperature but describes mass loss.

The analytic solution is unique while the mass is positive. Stop at a
specified mass m strictly between zero and the initial mass. All endpoint
powers are evaluated from that positive-mass solution. There is no prediction
of complete evaporation or of physics below the cut-off.

For the ideal photon example assume a perfect blackbody of horizon area
radiating at the temperature at infinity. This deliberately omits greybody
factors, species thresholds and the variation of the emission coefficient.
-/

namespace PhyslibStatisticalMechanics.Evaporation

open Real Set Filter Hawking AreaLaw
open scoped Topology Interval

noncomputable section

variable {M m α t f : ℝ}

/-- Prescribed outward luminosity at mass M. -/
def power (α M : ℝ) : ℝ := α / M^2

/-- Time to fall from initial mass M to a positive cut-off m < M. -/
def lifetime (M m α : ℝ) : ℝ := (M^3 - m^3) / (3*α)

/-- Explicit positive-mass solution, used only while the radicand is positive. -/
def massAt (M α t : ℝ) : ℝ := (M^3 - 3*α*t)^((3 : ℝ)⁻¹)

/-- The photon-only blackbody coefficient. -/
def photonCoefficient : ℝ := 1/(15360*π)

/-- The Planck spectrum integrated over ordinary frequency and outward
angles gives the stated luminosity. Here ℏ = 1, so h = 2π. -/
theorem blackbody (hM : 0 < M) :
    area M * ((∫ u : ℝ in (0 : ℝ)..1, 1*u/2) *
      (∫ ν in Ioi 0, Radiation.spectrum 1 (2*π) 1 (temperature M) ν)) =
      power photonCoefficient M := by
  rw [Radiation.stefan_boltzmann zero_lt_one (by positivity) zero_lt_one (positive hM),
    area, temperature, power, photonCoefficient]
  field_simp
  norm_num

/-- Reaching a strictly smaller positive cut-off takes positive time for α > 0. -/
theorem lifetime_pos (hm : 0 < m) (hlt : m < M) (ha : 0 < α) : 0 < lifetime M m α :=
  div_pos (sub_pos.mpr (pow_lt_pow_left₀ hlt hm.le (by decide))) (by positivity)

/-- No pole occurs on the allowed closed interval, including at the cut-off. -/
theorem safe (hm : 0 < m) (ha : 0 < α) (ht : t ≤ lifetime M m α) :
    0 < M^3 - 3*α*t := by
  have h := (le_div_iff₀ (by positivity : 0 < 3*α)).mp ht
  linarith [pow_pos hm 3]

/-- Cubing the solution gives a linear function of time. -/
theorem cubic (h : 0 < M^3 - 3*α*t) :
    0 < massAt M α t ∧ massAt M α t ^ 3 = M^3 - 3*α*t :=
  ⟨rpow_pos_of_pos h _,
    by simpa [massAt] using rpow_inv_natCast_pow (n := 3) h.le (by decide)⟩

/-- The explicit solution satisfies energy balance with the prescribed
outward power. At the cut-off this derivative supplies the left derivative. -/
theorem solves (h : 0 < M^3 - 3*α*t) :
    HasDerivAt (massAt M α) (-power α (massAt M α t)) t := by
  have d := (((hasDerivAt_id' t).const_mul (3*α)).const_sub (M^3)).rpow_const
    (p := (3 : ℝ)⁻¹) (Or.inl h.ne')
  have hp := (cubic h).1
  apply d.congr_deriv
  rw [rpow_sub_one h.ne', power]
  change -(3*α*1) * (3:ℝ)⁻¹ * (massAt M α t / (M^3 - 3*α*t)) = _
  rw [← (cubic h).2]
  field_simp

/-- Start at the specified mass and reach the specified cut-off exactly. -/
theorem endpoints (hm : 0 < m) (hlt : m < M) (ha : 0 < α) :
    massAt M α 0 = M ∧ massAt M α (lifetime M m α) = m := by
  have hM := hm.trans hlt
  have e : M^3 - 3*α*lifetime M m α = m^3 := by unfold lifetime; field_simp; ring
  constructor
  · simpa [massAt] using pow_rpow_inv_natCast (n := 3) hM.le (by decide)
  · rw [massAt, e]
    simpa using pow_rpow_inv_natCast (n := 3) hm.le (by decide)

/-- Along any positive solution, M(t)³ + 3αt is constant. Only continuity
is required at the final instant. -/
theorem invariant {x : ℝ → ℝ} (ht : 0 ≤ t) (hc : ContinuousOn x (Icc 0 t))
    (hp : ∀ s ∈ Ico (0 : ℝ) t, 0 < x s)
    (d : ∀ s ∈ Ico (0 : ℝ) t, HasDerivAt x (-power α (x s)) s) :
    x t ^ 3 = x 0 ^ 3 - 3*α*t := by
  let F (s : ℝ) := x s ^ 3 + 3*α*s
  have hF : ContinuousOn F (Icc 0 t) := by unfold F; fun_prop
  have hd (s) (hs : s ∈ Ico (0 : ℝ) t) : HasDerivAt F 0 s := by
    have hn := hp s hs
    apply (((d s hs).fun_pow 3).fun_add ((hasDerivAt_id' s).const_mul (3*α))).congr_deriv
    norm_num [power]
    field_simp
    ring
  have h := constant_of_has_deriv_right_zero hF
    (fun s hs => (hd s hs).hasDerivWithinAt) t ⟨ht,le_rfl⟩
  simpa [F, eq_sub_iff_add_eq] using h

/-- The mass at the end of any interval is unique. -/
theorem unique {x : ℝ → ℝ} (ht : 0 ≤ t) (hc : ContinuousOn x (Icc 0 t))
    (hp : ∀ s ∈ Icc (0 : ℝ) t, 0 < x s)
    (d : ∀ s ∈ Ico (0 : ℝ) t, HasDerivAt x (-power α (x s)) s) :
    x t = massAt (x 0) α t := by
  have he := invariant ht hc (fun s hs => hp s (mem_Icc_of_Ico hs)) d
  have h : 0 < x 0 ^ 3 - 3*α*t := he ▸ pow_pos (hp t ⟨ht,le_rfl⟩) 3
  exact (pow_left_inj₀ (hp t ⟨ht,le_rfl⟩).le (cubic h).1.le (by decide : 3 ≠ 0)).mp
    (he.trans (cubic h).2.symm)

/-- Mass strictly decreases on the entire allowed interval, so the cut-off
is reached for the first time at the stated lifetime. -/
theorem decreasing (hm : 0 < m) (ha : 0 < α) :
    StrictAntiOn (massAt M α) (Icc 0 (lifetime M m α)) := by
  intro s hs t ht hst
  have h₁ := cubic (safe hm ha hs.2)
  have h₂ := cubic (safe hm ha ht.2)
  rw [← pow_lt_pow_iff_left₀ h₂.1.le h₁.1.le (by decide : 3 ≠ 0), h₁.2, h₂.2]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left hst (by positivity)) _

/-- Temperature and luminosity both increase as the mass decreases. -/
theorem heating (hm : 0 < m) (ha : 0 < α) {s : ℝ}
    (hs : s ∈ Icc 0 (lifetime M m α)) (ht : t ∈ Icc 0 (lifetime M m α)) (hst : s < t) :
    temperature (massAt M α s) < temperature (massAt M α t) ∧
    power α (massAt M α s) < power α (massAt M α t) := by
  have h := decreasing hm ha hs ht hst
  have hp := (cubic (safe hm ha ht.2)).1
  exact ⟨colder hp h, div_lt_div_of_pos_left ha (by positivity)
    (pow_lt_pow_left₀ h hp.le (by decide))⟩

/-- At any time fraction in [0,1] the cube of the mass interpolates
linearly. The remaining lifetime has the complementary fraction. -/
theorem fraction (hm : 0 < m) (hlt : m < M) (ha : 0 < α) (hf : f ∈ Icc (0 : ℝ) 1) :
    let τ := lifetime M m α
    let x := massAt M α (f*τ)
    x = ((1-f)*M^3 + f*m^3)^((3 : ℝ)⁻¹) ∧ lifetime x m α = (1-f)*τ := by
  have h := (cubic (safe hm ha
    (mul_le_of_le_one_left (lifetime_pos hm hlt ha).le hf.2))).2
  have e : M^3 - 3*α*(f*lifetime M m α) = (1-f)*M^3 + f*m^3 := by
    unfold lifetime
    field_simp
    ring
  exact ⟨by rw [massAt, e], by rw [lifetime, h, e, lifetime]; ring⟩

/-- The total energy radiated to infinity equals the loss of mass. -/
theorem emitted (hm : 0 < m) (hlt : m < M) (ha : 0 < α)
    (ht : t ∈ Icc 0 (lifetime M m α)) :
    (∫ s in (0 : ℝ)..t, power α (massAt M α s)) = M - massAt M α t := by
  have h (s : ℝ) (hs : s ∈ [[0,t]]) : 0 < M^3 - 3*α*s := by
    rw [uIcc_of_le ht.1] at hs
    exact safe hm ha (hs.2.trans ht.2)
  have c : ContinuousOn (fun s => power α (massAt M α s)) [[0,t]] := by
    have hc : ContinuousOn (massAt M α) [[0,t]] :=
      fun s hs => (solves (h s hs)).continuousAt.continuousWithinAt
    unfold power
    simp only [sq]
    exact continuousOn_const.div (hc.mul hc)
      (fun s hs => mul_ne_zero (cubic (h s hs)).1.ne' (cubic (h s hs)).1.ne')
  have d (s : ℝ) (hs : s ∈ [[0,t]]) :
      HasDerivAt (fun s => -massAt M α s) (power α (massAt M α s)) s := by
    simpa using! (solves (h s hs)).neg
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt d c.intervalIntegrable, (endpoints hm hlt ha).1]
  ring

/-- The horizon loses entropy at a rate equal to minus the outward power
divided by the instantaneous temperature. -/
theorem entropy_rate (h : 0 < M^3 - 3*α*t) :
    HasDerivAt (fun s => AreaLaw.entropy (massAt M α s))
      (-(power α (massAt M α t) / temperature (massAt M α t))) t := by
  apply ((first_law (cubic h).1).comp t (solves h)).congr_deriv
  ring

/-- For ideal photon emission, assume the outgoing entropy current is
4P/(3T) with no incoming flux or correlations. The net coarse-grained
entropy then increases at P/(3T). This is not a statement about the
fine-grained entropy of the complete quantum state. -/
theorem net_entropy {S : ℝ → ℝ} (ha : 0 < α) (h : 0 < M^3 - 3*α*t)
    (d : HasDerivAt S (4 * power α (massAt M α t) /
      (3 * temperature (massAt M α t))) t) :
    let σ := power α (massAt M α t) / (3 * temperature (massAt M α t))
    HasDerivAt (fun s => AreaLaw.entropy (massAt M α s) + S s) σ t ∧ 0 < σ := by
  have hp := (cubic h).1
  have ht := positive hp
  refine ⟨((entropy_rate h).fun_add d).congr_deriv (by ring), ?_⟩
  unfold power
  positivity

end

end PhyslibStatisticalMechanics.Evaporation
