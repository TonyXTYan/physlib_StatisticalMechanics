/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibAlpha.QuantumMechanics.StinespringDilation
public import Mathlib.Tactic.FinCases

/-!
# A qubit in contact with a heat bath

The generalised amplitude damping channel has an equilibrium excited population q
and retains a fraction t of the initial population difference from equilibrium.
It retains a fraction √t of each complex coherence, in the energy basis in an
interaction picture. Both q and t are in the closed unit interval. Taking
q = 1/(1 + exp x) for reduced gap x gives the two-level Gibbs state.
For positive level spacing, q > 1/2 describes population inversion.
The excited population is the second diagonal entry. The upper off-diagonal
coherence z obeys |z|² ≤ p(1 − p) precisely when the input is positive.

The model assumes repeated identical contacts without memory. The four Kraus
operators specify the full quantum dynamics.
Their completeness gives trace preservation and their form ensures positivity.
Strict relaxation requires t < 1. At t = 1 the channel fixes every state.
-/

@[expose] public section

namespace PhyslibStatisticalMechanics.Quantum.Thermalisation

open Matrix Real Filter Topology
open scoped ComplexOrder

noncomputable section

/-- Matrices in the energy basis, ground state first. -/
abbrev Qubit := Matrix (Fin 2) (Fin 2) ℂ

/-- Kraus operators for decay and excitation, including the no-jump branches. -/
def kraus (q t : ℝ) : Fin 4 → Qubit :=
  ![ (√(1-q) : ℂ) • !![1, 0; 0, (√t : ℂ)],
     (√(1-q) : ℂ) • !![0, (√(1-t) : ℂ); 0, 0],
     (√q : ℂ) • !![(√t : ℂ), 0; 0, 1],
     (√q : ℂ) • !![0, 0; (√(1-t) : ℂ), 0] ]

/-- One contact acts on the entire matrix, including any initial coherence. -/
def step (q t : ℝ) (ρ : Qubit) : Qubit := krausApply (kraus q t) ρ

/-- A trace-one Hermitian qubit with excited population p and coherence z.
Positivity of the initial state is needed for a physical interpretation. -/
def state (p : ℝ) (z : ℂ) : Qubit :=
  !![1 - (p : ℂ), z; star z, (p : ℂ)]

/-- Excited population after one contact. -/
def population (q t p : ℝ) : ℝ := q + t * (p - q)

variable {q t : ℝ}

private theorem root_sq {a : ℝ} (ha : 0 ≤ a) : (√a : ℂ) ^ 2 = a := by
  rw [← Complex.ofReal_pow, sq_sqrt ha]

/-- Completeness of the four Kraus operators. -/
theorem channel (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    IsKrausChannel (kraus q t) := by
  unfold IsKrausChannel
  rw [Fin.sum_univ_four]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [kraus, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;>
    simp [root_sq hq.1, root_sq ht.1, root_sq (sub_nonneg.mpr hq.2),
      root_sq (sub_nonneg.mpr ht.2)] <;> ring

/-- The Kraus representation preserves positivity even for non-diagonal inputs. -/
theorem positive (q t : ℝ) {ρ : Qubit} (h : ρ.PosSemidef) :
    (step q t ρ).PosSemidef :=
  krausApply.posSemidef (kraus q t) h

/-- Every contact preserves trace for arbitrary input matrices. -/
theorem trace (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) (ρ : Qubit) :
    (step q t ρ).trace = ρ.trace := by
  have h := channel hq ht
  unfold IsKrausChannel at h
  rw [step, krausApply, Matrix.trace_sum]
  simp_rw [fun i => trace_mul_cycle (kraus q t i) ρ (kraus q t i)ᴴ]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, h, one_mul]

/-- The channel moves the population towards q and damps each coherence by √t. -/
theorem update (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (p : ℝ) (z : ℂ) :
    step q t (state p z) = state (population q t p) ((√t : ℂ) * z) := by
  unfold step krausApply
  rw [Fin.sum_univ_four]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    simp [kraus, population, state] <;>
    ring_nf <;>
    simp [root_sq hq.1, root_sq ht.1, root_sq (sub_nonneg.mpr hq.2),
      root_sq (sub_nonneg.mpr ht.2)] <;> ring

/-- Any Hermitian qubit of unit trace has the form used in the update rule. -/
theorem normal_form {ρ : Qubit} (herm : ρ.IsHermitian) (tr : ρ.trace = 1) :
    ρ = state (ρ 1 1).re (ρ 0 1) := by
  have e : ((ρ 1 1).re : ℂ) = ρ 1 1 := Complex.conj_eq_iff_re.mp (herm.apply 1 1)
  rw [Matrix.trace_fin_two] at tr
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [state, e, herm.apply 1 0]
  exact eq_sub_of_add_eq tr

/-- Every state in these coordinates has unit trace, even before imposing
the population and coherence bounds. -/
theorem state_trace (p : ℝ) (z : ℂ) : (state p z).trace = 1 := by
  rw [Matrix.trace_fin_two]
  simp [state]

/-- The determinant measures the remaining allowance for coherence. -/
theorem state_det (p : ℝ) (z : ℂ) :
    (state p z).det = ((p * (1 - p) - Complex.normSq z : ℝ) : ℂ) := by
  simp [state, Matrix.det_fin_two, Complex.mul_conj]
  ring

/-- The population and coherence inequalities characterise physical qubit
states exactly, including pure states at either pole of the Bloch sphere. -/
theorem state_posSemidef_iff (p : ℝ) (z : ℂ) :
    (state p z).PosSemidef ↔ p ∈ Set.Icc (0 : ℝ) 1 ∧ Complex.normSq z ≤ p * (1 - p) := by
  have det : 0 ≤ (state p z).det ↔ Complex.normSq z ≤ p * (1 - p) := by
    rw [state_det, Complex.nonneg_iff]
    simp
  constructor
  · intro h
    refine ⟨⟨?_, ?_⟩, det.mp h.det_nonneg⟩
    · simpa [state, Complex.nonneg_iff] using h.diag_nonneg (i := 1)
    · simpa [state, Complex.le_def] using h.diag_nonneg (i := 0)
  · rintro ⟨_, hz⟩
    -- The trace-one Cayley–Hamilton identity gives a sum of positive matrices.
    have eq : state p z = state p z * (state p z)ᴴ + (state p z).det • (1 : Qubit) := by
      apply Matrix.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Fin.sum_univ_two, Matrix.det_fin_two] <;>
        simp [state] <;> ring
    rw [eq]
    exact (posSemidef_self_mul_conjTranspose _).add (PosSemidef.one.smul (det.mpr hz))

/-- One contact maps the Bloch ball into itself. The coherence bound
applies to the propagated population, including both endpoint contacts. -/
theorem preserves_bounds (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p : ℝ} {z : ℂ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hz : Complex.normSq z ≤ p * (1 - p)) :
    population q t p ∈ Set.Icc (0 : ℝ) 1 ∧
      t * Complex.normSq z ≤ population q t p * (1 - population q t p) := by
  have h := positive q t ((state_posSemidef_iff p z).mpr ⟨hp, hz⟩)
  rw [update hq ht, state_posSemidef_iff, map_mul, Complex.normSq_ofReal, ← sq,
    sq_sqrt ht.1] at h
  exact h

/-- The equilibrium state is a density matrix. -/
theorem equilibrium (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (state q 0).PosSemidef ∧ (state q 0).trace = 1 := by
  refine ⟨(state_posSemidef_iff q 0).mpr ⟨hq, ?_⟩, state_trace q 0⟩
  rw [map_zero]
  exact mul_nonneg hq.1 (sub_nonneg.mpr hq.2)

/-- At equilibrium the two opposite population flows are equal. -/
theorem detailed_balance (q t : ℝ) :
    (1 - q) * population q t 0 = q * (1 - population q t 1) := by
  unfold population
  ring

/-- The diagonal equilibrium state is fixed for every contact time. -/
theorem stationary (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    step q t (state q 0) = state q 0 := by
  rw [update hq ht]
  simp [population]

/-- Exact n-step state, with population and coherence relaxing at distinct rates. -/
theorem iterate (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (p : ℝ) (z : ℂ) (n : ℕ) :
    (step q t)^[n] (state p z) =
      state (population q (t ^ n) p) ((√t : ℂ) ^ n * z) := by
  induction n with
  | zero => simp [population]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, update hq ht]
    unfold population
    congr 1 <;> ring

private theorem state_continuous :
    Continuous fun x : ℝ × ℂ => state x.1 x.2 := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> simp [state] <;> fun_prop

/-- A strict contact converges to the target from every initial density matrix,
including ones with non-zero coherence. -/
theorem relaxes (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    {ρ : Qubit} (psd : ρ.PosSemidef) (tr : ρ.trace = 1) :
    Tendsto (fun n : ℕ => (step q t)^[n] ρ) atTop (𝓝 (state q 0)) := by
  rw [normal_form psd.isHermitian tr]
  simp_rw [iterate hq ⟨ht.1, ht.2.le⟩]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one ht.1 ht.2
  have hp : Tendsto (fun n : ℕ => population q (t ^ n) (ρ 1 1).re) atTop (𝓝 q) := by
    simpa [population] using (hpow.mul_const ((ρ 1 1).re - q)).const_add q
  have hs := tendsto_pow_atTop_nhds_zero_of_lt_one (sqrt_nonneg t)
    (show √t < 1 by simpa using sqrt_lt_sqrt ht.1 ht.2)
  have hz : Tendsto (fun n : ℕ => (√t : ℂ) ^ n * ρ 0 1) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.continuousAt.tendsto.comp
      hs).mul_const (ρ 0 1)
  exact state_continuous.continuousAt.tendsto.comp (hp.prodMk_nhds hz)

/-- A strict contact has just one stationary density matrix. -/
theorem fixed_iff (hq : q ∈ Set.Icc (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    {ρ : Qubit} (psd : ρ.PosSemidef) (tr : ρ.trace = 1) :
    step q t ρ = ρ ↔ ρ = state q 0 := by
  constructor
  · intro fixed
    have lim := relaxes hq ht psd tr
    simp_rw [Function.iterate_fixed fixed] at lim
    exact tendsto_nhds_unique tendsto_const_nhds lim
  · rintro rfl
    exact stationary hq ⟨ht.1, ht.2.le⟩

/-- At t = 1 every density matrix is stationary, regardless of q. -/
theorem no_contact (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {ρ : Qubit} (psd : ρ.PosSemidef) (tr : ρ.trace = 1) :
    step q 1 ρ = ρ := by
  rw [normal_form psd.isHermitian tr, update hq ⟨zero_le_one, le_rfl⟩]
  simp [population]

end

end PhyslibStatisticalMechanics.Quantum.Thermalisation
