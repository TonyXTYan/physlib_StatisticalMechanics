/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Fourier conduction on an insulated network

Use a finite thermal network with temperature-independent heat capacities.
A symmetric edge conductance includes the conductivity and the contact geometry.
The constitutive law is linear and local. A sum over all ordered pairs visits
each edge twice. The two time-derivative theorems are pointwise consequences
of the semidiscrete heat equation, without assuming a global solution.
-/

@[expose] public section

namespace PhyslibStatisticalMechanics.HeatConduction
noncomputable section

variable {V : Type*} [Fintype V]

/-- Net incoming thermal power at a vertex by Fourier's law. -/
def power (G : V → V → ℝ) (T : V → ℝ) (i : V) : ℝ :=
  ∑ j, G i j * (T j - T i)

/-- Summation by parts on the network. -/
theorem weak_form {G : V → V → ℝ} (sym : ∀ i j, G i j = G j i) (T f : V → ℝ) :
    ∑ i, f i * power G T i =
      (∑ i, ∑ j, G i j * (f i - f j) * (T j - T i)) / 2 := by
  let B (i j : V) := f i * (G i j * (T j - T i))
  have h (i j : V) : G i j * (f i - f j) * (T j - T i) = B i j + B j i := by
    unfold B
    rw [sym j i]
    ring
  simp only [h, Finset.sum_add_distrib]
  rw [show (∑ i, ∑ j, B j i) = ∑ i, ∑ j, B i j from Finset.sum_comm]
  simp only [power, Finset.mul_sum, B]
  ring

/-- Net power vanishes in the absence of external sources. -/
theorem conservative {G : V → V → ℝ} (sym : ∀ i j, G i j = G j i) (T : V → ℝ) :
    ∑ i, power G T i = 0 := by
  simpa using weak_form sym T (fun _ => 1)

/-- The entropy production rate expressed using local heat inflows. -/
def production (G : V → V → ℝ) (T : V → ℝ) : ℝ := ∑ i, power G T i / T i

/-- Each conducting edge produces entropy in proportion to the squared temperature gap. -/
theorem production_eq {G : V → V → ℝ} (sym : ∀ i j, G i j = G j i)
    {T : V → ℝ} (ht : ∀ i, 0 < T i) :
    production G T = (∑ i, ∑ j, G i j * (T j - T i)^2 / (T i * T j)) / 2 := by
  simp only [production, div_eq_inv_mul (power G T _) (T _)]
  rw [weak_form sym T (fun i => (T i)⁻¹)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hi := ht i
  have hj := ht j
  field_simp

/-- Non-negative conductances and positive temperatures give non-negative production. -/
theorem production_nonneg {G : V → V → ℝ} (sym : ∀ i j, G i j = G j i)
    (hg : ∀ i j, 0 ≤ G i j) {T : V → ℝ} (ht : ∀ i, 0 < T i) :
    0 ≤ production G T := by
  rw [production_eq sym ht]
  exact div_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    div_nonneg (mul_nonneg (hg i j) (sq_nonneg _)) (mul_pos (ht i) (ht j)).le) (by norm_num)

/-- Equilibrium requires equal temperatures on conducting edges. Isolated
components need not have a common temperature. -/
theorem production_zero_iff {G : V → V → ℝ} (sym : ∀ i j, G i j = G j i)
    (hg : ∀ i j, 0 ≤ G i j) {T : V → ℝ} (ht : ∀ i, 0 < T i) :
    production G T = 0 ↔ ∀ i j, 0 < G i j → T i = T j := by
  have term (i j : V) : 0 ≤ G i j * (T j - T i)^2 / (T i * T j) :=
    div_nonneg (mul_nonneg (hg i j) (sq_nonneg _)) (mul_pos (ht i) (ht j)).le
  rw [production_eq sym ht, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun i _ => Finset.sum_nonneg fun j _ => term i j)]
  constructor
  · intro h i j hij
    have htij := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => term i k)).mp
      (h i (Finset.mem_univ _)) j (Finset.mem_univ _)
    by_contra hne
    exact (div_pos (mul_pos hij (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm hne))))
      (mul_pos (ht i) (ht j))).ne' htij
  · intro h i _
    refine Finset.sum_eq_zero fun j _ => ?_
    rcases (hg i j).eq_or_lt with he | hp
    · simp [← he]
    · simp [h i j hp]

variable {G : V → V → ℝ} {C : V → ℝ} {T : ℝ → V → ℝ} {t : ℝ}

/-- The semidiscrete heat equation with fixed positive heat capacities
preserves total energy at every instant where the equation holds. -/
theorem energy_deriv (sym : ∀ i j, G i j = G j i) (hc : ∀ i, 0 < C i)
    (ode : ∀ i, HasDerivAt (fun s => T s i) (power G (T t) i / C i) t) :
    HasDerivAt (fun s => ∑ i, C i * T s i) 0 t := by
  rw [← conservative sym (T t)]
  refine HasDerivAt.fun_sum fun i _ => ((ode i).const_mul (C i)).congr_deriv ?_
  field_simp [(hc i).ne']

/-- Differentiating the entropy relative to unit reference temperature
gives the network production rate. -/
theorem entropy_deriv (hc : ∀ i, 0 < C i) (ht : ∀ i, 0 < T t i)
    (ode : ∀ i, HasDerivAt (fun s => T s i) (power G (T t) i / C i) t) :
    HasDerivAt (fun s => ∑ i, C i * Real.log (T s i)) (production G (T t)) t := by
  refine HasDerivAt.fun_sum fun i _ =>
    (((ode i).log (ht i).ne').const_mul (C i)).congr_deriv ?_
  field_simp [(hc i).ne', (ht i).ne']

/-- Forward Euler for one time step. -/
def step (G : V → V → ℝ) (C T : V → ℝ) (dt : ℝ) (i : V) :=
  T i + dt / C i * power G T i

/-- Euler steps conserve the capacity-weighted sum even without a step
size restriction. For temperatures this is the total thermal energy. -/
theorem step_energy (sym : ∀ i j, G i j = G j i) (hc : ∀ i, 0 < C i)
    (T : V → ℝ) (dt : ℝ) :
    ∑ i, C i * step G C T dt i = ∑ i, C i * T i := by
  have eq (i : V) : C i * step G C T dt i = C i * T i + dt * power G T i := by
    unfold step
    field_simp [(hc i).ne']
  simp_rw [eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, conservative sym]
  ring

private theorem affine (G : V → V → ℝ) (C T : V → ℝ) (dt a b : ℝ) (i : V) :
    step G C (fun j => a * T j + b) dt i = a * step G C T dt i + b := by
  have eq (j : V) : G i j * ((a * T j + b) - (a * T i + b)) =
      a * (G i j * (T j - T i)) := by ring
  simp only [step, power, eq, ← Finset.mul_sum]
  ring

/-- Euler steps preserve order under the local time step restriction. -/
theorem step_mono {T U : V → ℝ} {dt : ℝ}
    (hg : ∀ i j, 0 ≤ G i j) (hc : ∀ i, 0 < C i) (hd : 0 ≤ dt)
    (cfl : ∀ i, dt * ∑ j, G i j ≤ C i) (h : ∀ j, T j ≤ U j) (i : V) :
    step G C T dt i ≤ step G C U dt i := by
  have hw := div_nonneg hd (hc i).le
  have hw' : dt / C i * (∑ j, G i j) ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (hc i), one_mul]
    exact cfl i
  have eq (f : V → ℝ) : step G C f dt i =
      (1 - dt / C i * ∑ j, G i j) * f i + dt / C i * ∑ j, G i j * f j := by
    simp only [step, power, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [eq, eq]
  exact add_le_add (mul_le_mul_of_nonneg_left (h i) (sub_nonneg.mpr hw'))
    (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (h j) (hg i j)) hw)

/-- If the step exchanges at most the local heat capacity, every new
temperature stays between the old bounds. -/
theorem step_bounds {T : V → ℝ} {dt a b : ℝ}
    (hg : ∀ i j, 0 ≤ G i j) (hc : ∀ i, 0 < C i) (hd : 0 ≤ dt)
    (cfl : ∀ i, dt * ∑ j, G i j ≤ C i) (bounds : ∀ i, a ≤ T i ∧ T i ≤ b) (i : V) :
    a ≤ step G C T dt i ∧ step G C T dt i ≤ b := by
  have low := step_mono (T := fun _ => a) hg hc hd cfl (fun j => (bounds j).1) i
  have high := step_mono (U := fun _ => b) hg hc hd cfl (fun j => (bounds j).2) i
  simpa only [step, power, sub_self, mul_zero, Finset.sum_const_zero, add_zero]
    using And.intro low high

/-- A stable Euler step starting from positive temperatures leaves every
temperature positive and cannot decrease total entropy. -/
theorem step_entropy {T : V → ℝ} {dt : ℝ} (sym : ∀ i j, G i j = G j i)
    (hg : ∀ i j, 0 ≤ G i j) (hc : ∀ i, 0 < C i) (hd : 0 ≤ dt)
    (cfl : ∀ i, dt * ∑ j, G i j ≤ C i) (ht : ∀ i, 0 < T i) :
    (∀ i, 0 < step G C T dt i) ∧
    ∑ i, C i * Real.log (T i) ≤ ∑ i, C i * Real.log (step G C T dt i) := by
  have hp (i : V) : 0 < step G C T dt i := by
    obtain ⟨k, _, hk⟩ := Finset.exists_min_image Finset.univ T ⟨i, Finset.mem_univ i⟩
    have bound := step_mono (T := fun _ => T k) hg hc hd cfl
      (fun j => hk j (Finset.mem_univ j)) i
    simp only [step, power, sub_self, mul_zero, Finset.sum_const_zero, add_zero] at bound
    exact (ht k).trans_le bound
  refine ⟨hp, ?_⟩
  rw [← step_energy sym hc (fun i => Real.log (T i)) dt]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hc i).le
  let u := step G C T dt i
  have hu : 0 < u := hp i
  have tangent (j : V) : Real.log (T j) ≤ u⁻¹ * T j + (Real.log u - 1) := by
    have h := Real.log_le_sub_one_of_pos (div_pos (ht j) hu)
    rw [Real.log_div (ht j).ne' hu.ne', div_eq_inv_mul] at h
    linarith
  have h := step_mono hg hc hd cfl tangent i
  rw [affine, show step G C T dt i = u from rfl, inv_mul_cancel₀ hu.ne'] at h
  change _ ≤ Real.log u
  linarith

end
end PhyslibStatisticalMechanics.HeatConduction
