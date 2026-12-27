/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.KMS

/-!
# Detailed balance in spectra and in a two-level rate equation

With ℏ = 1 a transition i → j of frequency ω = Eⱼ − Eᵢ has phase exp(iωt)
in ⟨A† A(t)⟩. The line weight includes every transition with this signed
frequency, including transitions within degenerate eigenspaces. Reversing
the operator as well as the frequency multiplies the weight by exp(−βω).

For a two-level system coupled to a thermal reservoir we assume Markovian
transition rates with this ratio and prescribed positive sum Γ. We derive
the Gibbs occupation and prove that the net current times the log flow ratio
equals the sum of the system and bath entropy rates in units of k_B. The
population entropy is that of a state diagonal in energy. The bath receives
the energy lost by the system, with the gap held fixed. Both occupations must
be strictly positive for the logarithmic formula.
-/

namespace PhyslibStatisticalMechanics.Quantum.DetailedBalance

open KMS QuantumModes Matrix
noncomputable section

section Lines

variable {d : Type*} [Fintype d]

/-- The set of distinct signed energy gaps. -/
def gaps (E : d → ℝ) : Finset ℝ :=
  Finset.univ.image (fun ij : d × d => E ij.2 - E ij.1)

/-- The frequency of every ordered transition belongs to the set of signed gaps. -/
theorem mem_gaps (E : d → ℝ) (i j : d) : E j - E i ∈ gaps E :=
  Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩

/-- Weight in the unsymmetrised spectrum. No overall Fourier factor 2π is included. -/
def line (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (ω : ℝ) : ℝ :=
  ∑ i, ∑ j, if E j - E i = ω then weight E β i * Complex.normSq (A j i) else 0

/-- Summing non-negative transition weights gives non-negative spectral weight. -/
theorem line_nonneg (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (ω : ℝ) :
    0 ≤ line E β A ω := by
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split
  · exact mul_nonneg (weight_pos E β i).le (Complex.normSq_nonneg _)
  · exact le_rfl

/-- Detailed balance for an arbitrary transition operator, without
assuming non-zero matrix entries or a simple spectrum. -/
theorem reverse_line (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (ω : ℝ) :
    line E β Aᴴ (-ω) = Real.exp (-β * ω) * line E β A ω := by
  unfold line
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum, Matrix.conjTranspose_apply, Complex.star_def, Complex.normSq_conj]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [show E i - E j = -(E j - E i) by ring, neg_inj]
  split
  next h =>
    subst ω
    rw [← weight_shift E β i j]
    ring
  next => simp

/-- For a Hermitian observable one compares two lines of the same spectrum. -/
theorem balance (E : d → ℝ) (β : ℝ) {A : Matrix d d ℂ} (hA : A.IsHermitian) (ω : ℝ) :
    line E β A (-ω) = Real.exp (-β * ω) * line E β A ω := by
  simpa only [hA.eq] using reverse_line E β A ω

/-- The lines reconstruct the full two-point function at complex time. -/
theorem synthesise [DecidableEq d] (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (z : ℂ) :
    correlation E β Aᴴ A z = ∑ ω ∈ gaps E, (line E β A ω : ℂ) * phase ω z := by
  rw [expansion]
  simp only [line, Complex.ofReal_sum, Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [apply_ite Complex.ofReal, Complex.ofReal_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
    mem_gaps, ite_true, Matrix.conjTranspose_apply, Complex.star_def, Complex.ofReal_mul,
    ← Complex.mul_conj]
  ring

/-- The sum rule gives the equilibrium mean squared amplitude at equal time. -/
theorem total [DecidableEq d] (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) :
    ((∑ ω ∈ gaps E, line E β A ω : ℝ) : ℂ) = (density E β * (Aᴴ * A)).trace := by
  simpa [correlation, evolve_zero, phase, Complex.ofReal_sum] using (synthesise E β A 0).symm

/-- For a two-level flip, merging coincident lines at zero gap gives unit
weight rather than a pair of separately countable frequencies. -/
theorem flip_lines (β ω ν : ℝ) :
    line (twoLevels ω) β KMS.flip ν =
      (if ω = ν then 1 - fermi (β * ω) else 0) + (if -ω = ν then fermi (β * ω) else 0) := by
  simp only [line, Fin.sum_univ_two, ground, excited]
  simp [twoLevels, KMS.flip, add_comm]

/-- At degeneracy the two flip transitions contribute to one line of total weight one. -/
theorem flip_zero (β : ℝ) : line (twoLevels 0) β KMS.flip 0 = 1 := by
  simp [flip_lines]

end Lines

section Rates

variable {β ω Γ p : ℝ}

/-- Neither Gibbs population vanishes at a finite reduced gap. -/
theorem thermal_interior (x : ℝ) : fermi x ∈ Set.Ioo (0 : ℝ) 1 := by
  have h := Real.exp_pos x
  rw [fermi]
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- Excitation rate per ground-state system. -/
def upRate (β ω Γ : ℝ) : ℝ := Γ * fermi (β * ω)

/-- De-excitation rate per excited system. -/
def downRate (β ω Γ : ℝ) : ℝ := Γ * (1 - fermi (β * ω))

/-- Specifying detailed balance and the total rate determines both rates.
This includes the equal-rate case at zero gap. -/
theorem rates_iff (β ω Γ u v : ℝ) :
    u + v = Γ ∧ u = Real.exp (-β * ω) * v ↔
      u = upRate β ω Γ ∧ v = downRate β ω Γ := by
  have h := Real.exp_pos (β * ω)
  rw [neg_mul, Real.exp_neg]
  constructor
  · rintro ⟨hs, he⟩
    subst Γ u
    unfold upRate downRate fermi
    constructor <;> field_simp <;> ring
  · rintro ⟨rfl, rfl⟩
    unfold upRate downRate fermi
    constructor <;> field_simp <;> ring

/-- The two thermal rates sum to Γ and satisfy the Boltzmann relation. -/
theorem rates (β ω Γ : ℝ) :
    upRate β ω Γ + downRate β ω Γ = Γ ∧
    upRate β ω Γ = Real.exp (-β * ω) * downRate β ω Γ :=
  (rates_iff β ω Γ _ _).mpr ⟨rfl, rfl⟩

/-- If both rates sample the same Hermitian bath spectrum with a common
coupling factor, they obey detailed balance even when both vanish.
This assumes the sampling rule. The weak-coupling limit, spectral
continuum and Markov approximation are separate inputs. -/
theorem rates_from_lines {d : Type*} [Fintype d] (E : d → ℝ) (β ω c : ℝ)
    {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    let u := c * line E β A (-ω)
    let v := c * line E β A ω
    u = upRate β ω (u+v) ∧ v = downRate β ω (u+v) := by
  dsimp only
  apply (rates_iff β ω _ _ _).mp
  refine ⟨rfl, ?_⟩
  rw [balance E β hA ω]
  ring

/-- Upward probability flow at excited fraction p. -/
def up (β ω Γ p : ℝ) : ℝ := upRate β ω Γ * (1-p)

/-- Downward probability flow at excited fraction p. -/
def down (β ω Γ p : ℝ) : ℝ := downRate β ω Γ * p

/-- Signed probability flow into the excited state. -/
def current (β ω Γ p : ℝ) : ℝ := up β ω Γ p - down β ω Γ p

/-- Both directed fluxes are positive at an interior population with positive total rate. -/
theorem flow_pos (β ω : ℝ) (hΓ : 0 < Γ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < up β ω Γ p ∧ 0 < down β ω Γ p :=
  ⟨mul_pos (mul_pos hΓ (thermal_interior _).1) (sub_pos.mpr hp.2),
    mul_pos (mul_pos hΓ (sub_pos.mpr (thermal_interior _).2)) hp.1⟩

/-- The rate equation is linear relaxation towards the Gibbs population. -/
theorem current_eq (β ω Γ p : ℝ) :
    current β ω Γ p = Γ * (fermi (β * ω) - p) := by
  unfold current up down upRate downRate
  ring

/-- Equal flows select precisely the thermal population obtained from the KMS state. -/
theorem balanced_iff (β ω p : ℝ) (hΓ : 0 < Γ) :
    up β ω Γ p = down β ω Γ p ↔ p = weight (twoLevels ω) β 1 := by
  rw [← sub_eq_zero, ← current, current_eq, mul_eq_zero, excited, sub_eq_zero]
  simp [hΓ.ne', eq_comm]

/-- Total entropy production in units of k_B per unit time. Only the interior
of the probability interval gives finite logarithms at positive total rate. -/
def production (β ω Γ p : ℝ) : ℝ :=
  current β ω Γ p * Real.log (up β ω Γ p / down β ω Γ p)

/-- The affinity splits into the population contribution and the entropy
change of the bath per excitation. -/
theorem affinity (β ω : ℝ) (hΓ : 0 < Γ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    Real.log (up β ω Γ p / down β ω Γ p) = Real.log (1-p) - Real.log p - β * ω := by
  have v := (mul_pos hΓ (sub_pos.mpr (thermal_interior (β * ω)).2)).ne'
  have hd : downRate β ω Γ ≠ 0 := v
  have h : up β ω Γ p / down β ω Γ p = Real.exp (-β * ω) * ((1-p)/p) := by
    rw [up, down, (rates β ω Γ).2]
    field_simp
  rw [h, Real.log_mul (Real.exp_pos _).ne' (div_pos (sub_pos.mpr hp.2) hp.1).ne',
    Real.log_exp, Real.log_div (sub_pos.mpr hp.2).ne' hp.1.ne']
  ring

/-- The second law, with strict positivity away from equilibrium. -/
theorem production_positive_iff (β ω : ℝ) (hΓ : 0 < Γ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 < production β ω Γ p ↔ p ≠ fermi (β * ω) := by
  rw [← excited, ne_eq, ← not_congr (balanced_iff β ω p hΓ)]
  obtain ⟨hu, hv⟩ := flow_pos β ω hΓ hp
  unfold production current
  refine ⟨fun h e => by rw [e, sub_self, zero_mul] at h; exact lt_irrefl _ h, fun h => ?_⟩
  rcases lt_or_gt_of_ne h with e | e
  · exact mul_pos_of_neg_of_neg (sub_neg.mpr e)
      (Real.log_neg (div_pos hu hv) ((div_lt_one hv).mpr e))
  · exact mul_pos (sub_pos.mpr e) (Real.log_pos ((one_lt_div hv).mpr e))

/-- Flux and log flux ratio have the same sign at an interior population. -/
theorem production_nonneg (β ω : ℝ) (hΓ : 0 < Γ) (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ production β ω Γ p := by
  by_cases h : p = fermi (β * ω)
  · simp [production, current_eq, h]
  · exact ((production_positive_iff β ω hΓ hp).mpr h).le

/-- Population entropy of the two levels in units of k_B. -/
def entropy (p : ℝ) : ℝ := -p * Real.log p - (1-p) * Real.log (1-p)

/-- For any differentiable trajectory obeying the rate equation at this
instant, the derivative of system plus reservoir entropy is the flow formula.
Since U = ω p, reservoir entropy differs from −β ω p by a constant. -/
theorem entropy_rate {f : ℝ → ℝ} {t : ℝ} (hΓ : 0 < Γ) (hp : f t ∈ Set.Ioo (0 : ℝ) 1)
    (hf : HasDerivAt f (current β ω Γ (f t)) t) :
    HasDerivAt (fun s => entropy (f s) - β * ω * f s) (production β ω Γ (f t)) t := by
  have hq := hf.const_sub 1
  have h0 := hp.1.ne'
  have h1 := (sub_pos.mpr hp.2).ne'
  have h := (((hf.neg).mul (hf.log h0)).fun_sub (hq.mul (hq.log h1))).fun_sub
    (hf.const_mul (β * ω))
  rw [production, affinity β ω hΓ hp]
  convert h using 1
  · rfl
  dsimp
  field_simp
  ring

end Rates
end
end PhyslibStatisticalMechanics.Quantum.DetailedBalance
