/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.Hawking

/-!
# Schwarzschild entropy and the area law

For the static, uncharged, non-rotating family use Planck units, mass M > 0
and energy M. Combine the temperature selected by Euclidean regularity
with dS = dM/T. The area law solves this differential equation, and any
other differentiable solution differs by a constant. Taking S = A/4 fixes
that constant. This does not count microscopic states.

A separate merger bound assumes initially well-separated holes and a
Schwarzschild remnant, with no extra energy supplied and negligible binding
energy at the initial separation. The classical area inequality is an
**input** to the bound. The geometry of a merger is not modelled.
-/

namespace PhyslibStatisticalMechanics.AreaLaw

open Real Set Filter Hawking
open scoped Topology

noncomputable section

variable {M N m E : ℝ}

/-- Horizon area, using the areal radius 2M. -/
def area (M : ℝ) := 4*π*(2*M)^2

/-- Entropy in units of the Boltzmann constant, with additive constant zero. -/
def entropy (M : ℝ) := area M / 4

/-- Energy along the equilibrium family as a function of temperature T > 0. -/
def mass (T : ℝ) := 1/(8*π*T)

/-- Heat capacity dM/dT evaluated at mass M. -/
def capacity (M : ℝ) := -8*π*M^2

/-- In Planck units one quarter of the Schwarzschild area equals 4πM². -/
theorem entropy_eq (M : ℝ) : entropy M = 4*π*M^2 := by rw [entropy, area]; ring

/-- The area variation multiplied by surface gravity gives the mass
variation after division by 8π. -/
theorem area_deriv (hm : 0 < M) : HasDerivAt area (8*π/surfaceGravity M) M := by
  have h := ((((hasDerivAt_id' M).const_mul 2).fun_pow 2).const_mul (4*π))
  apply h.congr_deriv
  norm_num [surfaceGravity]
  field_simp
  ring

/-- The first law dM = T dS follows for S = A/4 and the regular temperature. -/
theorem first_law (hm : 0 < M) : HasDerivAt entropy (1/temperature M) M := by
  exact ((area_deriv hm).div_const 4).congr_deriv
    (by rw [surfaceGravity, temperature]; field_simp)

/-- Conversely, the first law along the positive mass family determines the
entropy up to an additive constant, with no assumed power law for S. -/
theorem unique_up_to_constant {S : ℝ → ℝ}
    (d : ∀ m > 0, HasDerivAt S (1/temperature m) m) :
    ∃ C : ℝ, ∀ m > 0, S m = area m / 4 + C := by
  obtain ⟨C,hC⟩ := (isOpen_Ioi (a := (0 : ℝ))).exists_eq_add_of_deriv_eq
    isPreconnected_Ioi (f := S) (g := entropy)
    (fun _ hx => (d _ hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (first_law hx).differentiableAt.differentiableWithinAt)
    (fun _ hx => (d _ hx).deriv.trans (first_law hx).deriv.symm)
  exact ⟨C,fun _ hx => hC hx⟩

/-- In a change of positive masses the entropy difference is fixed even
if the additive entropy constant has not been chosen. -/
theorem change {S : ℝ → ℝ} (d : ∀ m > 0, HasDerivAt S (1/temperature m) m)
    (hm : 0 < M) {δ : ℝ} (hf : 0 < M + δ) :
    S (M+δ) - S M = 4*π*δ*(2*M+δ) := by
  obtain ⟨C,hC⟩ := unique_up_to_constant d
  rw [hC _ hf, hC _ hm, area, area]
  ring

/-- Finite mass changes differ from the linear approximation δ/T by
a positive quadratic term, for both accretion and evaporation. -/
theorem remainder (hm : 0 < M) {δ : ℝ} (hf : 0 < M + δ) (hd : δ ≠ 0) :
    entropy (M+δ) - entropy M - δ/temperature M = 4*π*δ^2 ∧
    δ/temperature M < entropy (M+δ) - entropy M := by
  have h : entropy (M+δ) - entropy M - δ/temperature M = 4*π*δ^2 := by
    rw [change (S := entropy) (fun _ h => first_law h) hm hf, temperature]
    field_simp
    ring
  exact ⟨h, sub_pos.mp (h.symm ▸ (by positivity : 0 < 4*π*δ^2))⟩

/-- The Schwarzschild Smarr relation. -/
theorem smarr (hm : 0 < M) : 2 * temperature M * entropy M = M := by
  rw [entropy_eq, temperature]
  field_simp
  norm_num

/-- The temperature determines the unique positive mass and the heat
capacity is strictly negative along this family. -/
theorem heat_capacity (hm : 0 < M) :
    mass (temperature M) = M ∧ HasDerivAt mass (capacity M) (temperature M) ∧
    capacity M = -2 * entropy M ∧ capacity M < 0 := by
  have ht := positive hm
  have h := (hasDerivAt_const (temperature M) (1 : ℝ)).fun_div
    ((hasDerivAt_id' (temperature M)).const_mul (8*π)) (by positivity)
  refine ⟨by unfold mass temperature; field_simp, h.congr_deriv ?_, ?_, ?_⟩
  · unfold temperature capacity
    field_simp
    ring
  · rw [entropy_eq, capacity]
    ring
  · unfold capacity
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) pi_pos) (by positivity)

/-- Higher mass means lower temperature at infinity. -/
theorem colder (hm : 0 < M) (hmn : M < N) : temperature N < temperature M :=
  one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul_of_pos_left hmn (by positivity))

/-- For two holes with fixed total mass, equal mass sharing minimises
their summed entropy. Moving a small amount of mass from the cooler to
the hotter member is thus thermodynamically disfavoured. -/
theorem equal_mass_minimum (M N : ℝ) :
    entropy M + entropy N - 2*entropy ((M+N)/2) = 2*π*(M-N)^2 := by
  simp only [entropy_eq]
  ring

/-- The area inequality is equivalent to this square-root lower bound on
the remnant mass. -/
theorem merger_iff (hf : 0 ≤ m) :
    area M + area N ≤ area m ↔ √(M^2+N^2) ≤ m := by
  rw [sqrt_le_iff, and_iff_right hf,
    show area M + area N = 16*π*(M^2+N^2) by unfold area; ring,
    show area m = 16*π*m^2 by unfold area; ring]
  exact mul_le_mul_iff_right₀ (by positivity)

/-- The radiated fraction cannot exceed 1 − 1/√2. The first bound
retains the actual mass ratio and is stronger for unequal holes. -/
theorem radiated_bound (hm : 0 < M) (hn : 0 < N) (hf : 0 ≤ M+N-E)
    (harea : area M + area N ≤ area (M+N-E)) :
    E/(M+N) ≤ 1 - √(M^2+N^2)/(M+N) ∧
    1 - √(M^2+N^2)/(M+N) ≤ 1 - 1/√2 := by
  have hs := add_pos hm hn
  have h := (merger_iff hf).mp harea
  constructor
  · field_simp
    linarith
  rw [sub_le_sub_iff_left, div_le_div_iff₀ (by positivity) hs, one_mul,
    mul_comm, ← sqrt_mul (by positivity), le_sqrt' hs]
  nlinarith [sq_nonneg (M-N)]

end

end PhyslibStatisticalMechanics.AreaLaw
