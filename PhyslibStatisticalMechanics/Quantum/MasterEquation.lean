/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.DetailedBalance
import PhyslibStatisticalMechanics.Quantum.Thermalisation

/-!
# The thermal qubit master equation

We solve the time-independent Gorini–Kossakowski–Sudarshan–Lindblad
equation with raising and lowering jumps, fixed level separation ω and
thermal rate ratio exp(−βω). Γ is the sum of the rates. We take ℏ = 1
and write the ground state first. The ground–excited coherence therefore
rotates with phase +ωt in the Schrödinger picture.

The generator is an input, with no extra pure dephasing term. The solution
is unique, composes in time and, for Γ,t ≥ 0, is realised by the four
Kraus operators of generalised amplitude damping followed by free rotation.
For Γ > 0 even initially coherent states tend to the Gibbs state.
-/

namespace PhyslibStatisticalMechanics.Quantum.MasterEquation

open Thermalisation QuantumModes DetailedBalance Matrix Filter Topology
open scoped ComplexOrder
noncomputable section

variable {β ω Γ t p : ℝ} {z : ℂ}

/-- Dissipator of one jump operator. -/
def dissipator (L ρ : Qubit) : Qubit :=
  L * ρ * Lᴴ - (2⁻¹ : ℂ) • (Lᴴ * L * ρ + ρ * (Lᴴ * L))

/-- The lowering jump. Its adjoint excites the system. -/
def lower : Qubit := !![0, 1; 0, 0]

/-- The thermal master equation generator, including the Hamiltonian commutator. -/
def generator (β ω Γ : ℝ) (ρ : Qubit) : Qubit :=
  let H : Qubit := !![0, 0; 0, ω]
  (-Complex.I) • (H * ρ - ρ * H) + (downRate β ω Γ : ℂ) • dissipator lower ρ +
    (upRate β ω Γ : ℂ) • dissipator lowerᴴ ρ

/-- Complex growth rate of the upper off-diagonal entry. -/
def exponent (ω Γ : ℝ) : ℂ := Complex.I * ω - Γ / 2

/-- The two transition rates add in the decoherence rate and enter with
opposite signs in the population current. -/
theorem generator_state (β ω Γ p : ℝ) (z : ℂ) :
    generator β ω Γ (state p z) =
      !![-(current β ω Γ p : ℂ), exponent ω Γ * z;
        exponent (-ω) Γ * star z, (current β ω Γ p : ℂ)] := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [generator, dissipator, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    simp [lower, state, exponent, current, up, down, upRate, downRate] <;> ring

/-- Explicit population in the excited level. -/
def excited (β ω Γ p t : ℝ) : ℝ :=
  population (fermi (β * ω)) (Real.exp (-Γ * t)) p

/-- The complete complex coherence, including its phase. -/
def coherence (ω Γ : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  Complex.exp (exponent ω Γ * t) * z

/-- Density matrix at time t for input state (p,z). -/
def solution (β ω Γ p : ℝ) (z : ℂ) (t : ℝ) : Qubit :=
  state (excited β ω Γ p t) (coherence ω Γ z t)

/-- At zero time the solution recovers the initial population and coherence. -/
theorem initial (β ω Γ p : ℝ) (z : ℂ) : solution β ω Γ p z 0 = state p z := by
  simp [solution, excited, population, coherence]

/-- The same evolution can be restarted at any intermediate time. -/
theorem compose (β ω Γ p : ℝ) (z : ℂ) (s t : ℝ) :
    solution β ω Γ p z (s+t) =
      solution β ω Γ (excited β ω Γ p s) (coherence ω Γ z s) t := by
  simp only [solution, excited, population, coherence, Complex.ofReal_add, mul_add,
    Real.exp_add, Complex.exp_add]
  congr 1 <;> ring

/-- Population dynamics implement the net jump current. -/
theorem excited_deriv (β ω Γ p t : ℝ) :
    HasDerivAt (excited β ω Γ p) (current β ω Γ (excited β ω Γ p t)) t := by
  have h := (((hasDerivAt_id' t).const_mul (-Γ)).exp.mul_const
    (p - fermi (β * ω))).const_add (fermi (β * ω))
  rw [current_eq]
  convert h using 1
  · rfl
  unfold excited population
  ring

/-- The coherence obeys a linear equation at half the population damping rate. -/
theorem coherence_deriv (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
    HasDerivAt (coherence ω Γ z) (exponent ω Γ * coherence ω Γ z t) t := by
  have h := (((hasDerivAt_id' t).ofReal_comp.const_mul (exponent ω Γ)).cexp).mul_const z
  convert h using 1
  · rfl
  simp [coherence]
  ring

/-- The conjugate coherence rotates with the opposite signed frequency. -/
theorem conjugate (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
    star (coherence ω Γ z t) = coherence (-ω) Γ (star z) t := by
  simp [coherence, exponent, ← Complex.exp_conj, map_ofNat]

/-- **Master equation.** Every entry has the derivative prescribed by
the Hamiltonian and jump operators. -/
theorem solves (β ω Γ p : ℝ) (z : ℂ) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s => solution β ω Γ p z s i j)
      (generator β ω Γ (solution β ω Γ p z t) i j) t := by
  simp only [solution, generator_state]
  fin_cases i <;> fin_cases j <;> simp [state, conjugate]
  · exact (excited_deriv β ω Γ p t).ofReal_comp.const_sub 1
  · exact coherence_deriv ω Γ z t
  · exact coherence_deriv (-ω) Γ (star z) t
  · exact (excited_deriv β ω Γ p t).ofReal_comp

private theorem unique_exp (a : ℂ) {x : ℝ → ℂ} (ht : 0 ≤ t)
    (dx : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivAt x (a * x s) s) :
    x t = Complex.exp (a * t) * x 0 := by
  let f (s : ℝ) := Complex.exp (-a * s) * x s
  have df (s) (hs : s ∈ Set.Icc (0 : ℝ) t) : HasDerivAt f 0 s := by
    have h := (((hasDerivAt_id' s).ofReal_comp.const_mul (-a)).cexp).mul (dx s hs)
    convert h using 1
    simp
    ring
  have he := constant_of_has_deriv_right_zero
    (show ContinuousOn f (Set.Icc 0 t) from fun s hs => (df s hs).continuousAt.continuousWithinAt)
    (fun s hs => (df s (Set.mem_Icc_of_Ico hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  simpa [f, neg_mul, Complex.exp_neg, inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)] using he

/-- Uniqueness on each finite time interval. Any differentiable path of
trace-one Hermitian matrices in population and coherence coordinates solving
the matrix equation has the same endpoint. -/
theorem unique {P : ℝ → ℝ} {Z : ℝ → ℂ} (ht : 0 ≤ t)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ i j : Fin 2,
      HasDerivAt (fun r => state (P r) (Z r) i j) (generator β ω Γ (state (P s) (Z s)) i j) s) :
    state (P t) (Z t) = solution β ω Γ (P 0) (Z 0) t := by
  have hz : Z t = coherence ω Γ (Z 0) t := by
    apply unique_exp _ ht
    intro s hs
    specialize h s hs 0 1
    rw [generator_state] at h
    exact h
  have hp : ((P t - fermi (β * ω) : ℝ) : ℂ) =
      Complex.exp (-(Γ : ℂ) * t) * ((P 0 - fermi (β * ω) : ℝ) : ℂ) := by
    apply unique_exp (x := fun s => ((P s - fermi (β * ω) : ℝ) : ℂ)) _ ht
    intro s hs
    have d : HasDerivAt (fun r => (P r : ℂ)) (current β ω Γ (P s) : ℂ) s := by
      specialize h s hs 1 1
      rw [generator_state] at h
      exact h
    simp only [Complex.ofReal_sub]
    convert d.sub_const (fermi (β * ω) : ℂ) using 1
    rw [current_eq]
    push_cast
    ring
  have ep : P t = excited β ω Γ (P 0) t := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sub] at hp
    unfold excited population
    push_cast
    rw [sub_eq_iff_eq_add.mp hp]
    push_cast
    ring
  rw [solution, ep, hz]

/-- Free rotation, with a physically irrelevant global phase chosen so
that the excited basis vector is unchanged. -/
def rotation (ω t : ℝ) : Qubit := !![KMS.phase ω t, 0; 0, 1]

private theorem phase_one (ω t : ℝ) :
    (starRingEnd ℂ) (KMS.phase ω t) * KMS.phase ω t = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, KMS.norm_phase]
  simp

/-- Free rotation preserves the inner product. -/
theorem unitary (ω t : ℝ) : (rotation ω t)ᴴ * rotation ω t = 1 := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rotation, Matrix.mul_apply, Fin.sum_univ_two, phase_one]

/-- Free evolution multiplies the coherence by a phase and preserves both populations. -/
theorem rotate_state (ω t p : ℝ) (z : ℂ) :
    rotation ω t * state p z * (rotation ω t)ᴴ = state p (KMS.phase ω t * z) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
    simp [rotation, state, star_mul]
  rw [mul_comm _ ((starRingEnd ℂ) _), ← mul_assoc, phase_one, one_mul]

/-- A Kraus representation in the Schrödinger picture. -/
def operators (β ω Γ t : ℝ) (i : Fin 4) : Qubit :=
  rotation ω t * kraus (fermi (β * ω)) (Real.exp (-Γ*t)) i

private theorem fraction (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    Real.exp (-Γ*t) ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr hΓ) ht)⟩

/-- Completeness for every non-negative duration and total rate. -/
theorem complete (β ω : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    IsKrausChannel (operators β ω Γ t) := by
  have h := channel (Set.Ioo_subset_Icc_self (thermal_interior (β * ω))) (fraction hΓ ht)
  unfold IsKrausChannel at *
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
  rw [operators, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (rotation ω t)ᴴ,
    unitary, Matrix.one_mul]

/-- The coherence amplitude decays by the square root of the population relaxation factor. -/
theorem coherence_eq (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
    coherence ω Γ z t = KMS.phase ω t * ((Real.sqrt (Real.exp (-Γ * t)) : ℂ) * z) := by
  rw [coherence, KMS.phase, ← Real.exp_half, Complex.ofReal_exp, ← mul_assoc, ← Complex.exp_add]
  unfold exponent
  push_cast
  congr 2
  ring

/-- The differential equation and the finite-time Kraus map give the same
answer, including at zero time and for initial coherences. -/
theorem kraus_solution (β ω p : ℝ) (z : ℂ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    krausApply (operators β ω Γ t) (state p z) = solution β ω Γ p z t := by
  have h : krausApply (operators β ω Γ t) (state p z) = rotation ω t *
      step (fermi (β * ω)) (Real.exp (-Γ*t)) (state p z) * (rotation ω t)ᴴ := by
    simp only [operators, step, krausApply, Matrix.conjTranspose_mul, Finset.mul_sum,
      Finset.sum_mul, Matrix.mul_assoc]
  rw [h, update (Set.Ioo_subset_Icc_self (thermal_interior _)) (fraction hΓ ht),
    rotate_state, solution, coherence_eq]
  rfl

/-- The Bloch ball is forward invariant. Equality in the input coherence bound
is allowed. -/
theorem physical (β ω : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hz : Complex.normSq z ≤ p * (1-p)) :
    (solution β ω Γ p z t).PosSemidef ∧ (solution β ω Γ p z t).trace = 1 := by
  refine ⟨?_, state_trace _ _⟩
  rw [← kraus_solution β ω p z hΓ ht]
  exact krausApply.posSemidef _ ((state_posSemidef_iff p z).mpr ⟨hp, hz⟩)

/-- A diagonal Gibbs input is fixed. -/
theorem fixed (β ω Γ t : ℝ) :
    solution β ω Γ (fermi (β * ω)) 0 t = state (fermi (β * ω)) 0 := by
  simp [solution, excited, population, coherence]

/-- The magnitude decays at half the population relaxation rate. -/
theorem coherence_norm (ω Γ : ℝ) (z : ℂ) (t : ℝ) :
    ‖coherence ω Γ z t‖ = Real.exp (-(Γ/2) * t) * ‖z‖ := by
  simp [coherence, Complex.norm_exp, exponent, Complex.mul_re]

/-- Both levels are populated after any strictly positive time, even from
a pure energy eigenstate. -/
theorem interior (β ω : ℝ) (hΓ : 0 < Γ) (ht : 0 < t) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    excited β ω Γ p t ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos (-Γ * t)
  have h' := sub_pos.mpr (Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hΓ) ht))
  have q := thermal_interior (β * ω)
  unfold excited population
  exact ⟨by nlinarith [mul_pos h' q.1, mul_nonneg h.le hp.1],
    by nlinarith [mul_pos h' (sub_pos.mpr q.2), mul_nonneg h.le (sub_nonneg.mpr hp.2)]⟩

/-- For diagonal input away from equilibrium, system plus bath entropy
increases strictly at every finite forward time. The entropy is continuous
at a pure input even when its derivative there diverges. -/
theorem second_law (β ω : ℝ) (hΓ : 0 < Γ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hne : p ≠ fermi (β * ω)) :
    StrictMonoOn (fun t => DetailedBalance.entropy (excited β ω Γ p t) -
      β * ω * excited β ω Γ p t) (Set.Ici 0) := by
  apply strictMonoOn_of_hasDerivWithinAt_pos (f' := fun t =>
    production β ω Γ (excited β ω Γ p t)) (convex_Ici _)
  · have hs : DetailedBalance.entropy = fun r => Real.negMulLog r + Real.negMulLog (1-r) := by
      funext r
      simp [DetailedBalance.entropy, Real.negMulLog_def, sub_eq_add_neg]
    rw [hs]
    unfold excited population
    fun_prop
  · intro s hs
    rw [interior_Ici] at hs
    exact (entropy_rate hΓ (interior β ω hΓ hs hp) (excited_deriv β ω Γ p s)).hasDerivWithinAt
  · intro s hs
    rw [interior_Ici] at hs
    apply (production_positive_iff β ω hΓ (interior β ω hΓ hs hp)).mpr
    simp [excited, population, Real.exp_ne_zero, sub_eq_zero, hne]

/-- Long-time relaxation to Gibbs equilibrium, including the decay of both
real components of the coherence. -/
theorem relaxes (β ω p : ℝ) (z : ℂ) (hΓ : 0 < Γ) :
    Tendsto (solution β ω Γ p z) atTop (𝓝 (state (fermi (β * ω)) 0)) := by
  have small {a : ℝ} (ha : 0 < a) : Tendsto (fun t : ℝ => Real.exp (-a*t)) atTop (𝓝 0) := by
    simpa [Function.comp_def, neg_mul] using
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop ha)
  have hp : Tendsto (excited β ω Γ p) atTop (𝓝 (fermi (β * ω))) := by
    change Tendsto (fun t => excited β ω Γ p t) _ _
    simpa [excited, population, Function.comp_def] using
      ((small hΓ).mul_const (p - fermi (β*ω))).const_add (fermi (β*ω))
  have hz : Tendsto (coherence ω Γ z) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp_rw [coherence_norm]
    simpa using (small (half_pos hΓ)).mul_const ‖z‖
  have h : Continuous fun x : ℝ × ℂ => state x.1 x.2 := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;> simp [state] <;> fun_prop
  have lim := (h.tendsto (fermi (β * ω), 0)).comp (hp.prodMk_nhds hz)
  exact lim

end
end PhyslibStatisticalMechanics.Quantum.MasterEquation
