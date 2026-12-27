/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics
import Mathlib.Tactic.FinCases

/-!
# Examples for the statistical mechanics library

Run with `lake env lean scripts/CheckExamples.lean` after building the library.
These examples exercise the hypotheses of the results on concrete systems.
-/

open PhyslibStatisticalMechanics Filter Topology Real

noncomputable section

-- Three modes sharing two quanta give six equally likely states.
example : entropy (Einstein.uniform 2 2) = log 6 := by
  rw [Einstein.entropy_uniform, Einstein.multiplicity_eq]
  norm_num [Nat.choose]

-- The bulk bodies have one and two units of mode density.
example : ∃! u : ℝ, u ∈ Set.Ioo 0 3 ∧ Einstein.InEquilibrium 1 u 2 (3 - u) :=
  Einstein.existsUnique_equilibrium (by norm_num) (by norm_num) (by norm_num)

-- The two-state system has energies 0 and 1. With l + 1 bath modes and l
-- total quanta the excited state has limiting probability one third.
example : Tendsto (fun l => Einstein.marginal Fin.val l l (1 : Fin 2)) atTop (𝓝 (1/3)) := by
  have h := Einstein.marginal_limit Fin.val (n := 1) (q := 1) (by decide) (by decide) (1 : Fin 2)
  norm_num [Einstein.beta, gibbs, partitionSum, tsum_fintype, Fin.sum_univ_two, exp_neg] at h
  norm_num [exp_log (show 0 < (2 : ℝ) by norm_num)] at h
  exact h

private def level (i : Fin 2) : ℝ := i.val

example : ∃! β, 0 < β ∧ FiniteGibbs.meanEnergy level β = 1/4 := by
  have gap : ∃ i j, level i ≠ level j := ⟨0, 1, by norm_num [level]⟩
  apply (FiniteGibbs.existsUnique_pos_meanEnergy_iff level gap _).mpr
  exact ⟨⟨0, by norm_num [level]⟩, by norm_num [Fin.sum_univ_two, level]⟩

example : StrictMono (GrandCanonical.meanNumber level Fin.val 1) :=
  GrandCanonical.strictMono_meanNumber _ ⟨0, 1, by decide⟩ zero_lt_one

-- Infinitely many particle counts. The weights are proportional to exp (-n).
open GrandCanonical in
example : trialPotential Nat.cast id 1 0 (probability Nat.cast id 1 0) =
    potential Nat.cast id 1 0 := by
  have hZ : Summable (fun n : ℕ => exp (-exponent Nat.cast id 1 0 n)) := by
    simpa only [exponent, zero_mul, sub_zero, one_mul] using summable_exp_neg_nat
  have h : Summable (fun n : ℕ => probability Nat.cast id 1 0 n * n) := by
    have a := (summable_pow_mul_exp_neg_nat_mul 1 (r := 1) zero_lt_one).div_const
      (partitionSum (exponent Nat.cast id 1 0))
    refine a.congr (fun n => ?_)
    simp only [probability, gibbs, exponent, zero_mul, sub_zero, one_mul, pow_one, neg_one_mul]
    ring
  exact trialPotential_probability zero_lt_one hZ h h

-- Maxwell speeds in three dimensions with m / (2 k_B T) = 1.
example : (∫ v in Set.Ioi (0 : ℝ), v ^ 2 * Maxwell.speedDensity 3 1 v) = 3/2 := by
  rw [Maxwell.mean_square_speed (by decide) zero_lt_one]
  norm_num

-- Uniform Metropolis proposals relax to the two-level Gibbs law.
example : Tendsto (fun n : ℕ =>
    (Transition.uniform.metropolis (gibbs level) (gibbs_pos Summable.of_finite)).step^[n]
      (gibbs (fun _ : Fin 2 => 0))) atTop (𝓝 (gibbs level)) :=
  Transition.tendsto_uniform_metropolis level (isProb_gibbs Summable.of_finite)

-- Fixing the first two sites to 10 has probability 2/6 at half filling.
example : BinarySites.wordProbability 4 2 1 1 = 1/3 := by
  rw [BinarySites.wordProbability_eq (by decide) (by decide)]
  norm_num [Nat.descFactorial]

example : ¬ DifferentiableAt ℝ (fun h : ℝ => |h|) 0 :=
  TwoPhase.first_order_transition TwoPhase.pressure_limit

-- A ring with clockwise, anticlockwise and stay probabilities 1/2, 1/4, 1/4.
-- Its uniform law is stationary even though the current is nonzero.
private def walk : Transition (Fin 3) where
  prob i j := if j = i + 1 then 1/2 else 1/4
  row i := by
    constructor
    · intro j
      split <;> norm_num
    · convert hasSum_fintype (fun j : Fin 3 => if j = i + 1 then (1 : ℝ)/2 else 1/4) using 1
      fin_cases i <;> norm_num [Fin.sum_univ_succ]

private def uniform (_ : Fin 3) : ℝ := 1/3

example : 0 < meanProduction (walk.jumpLaw uniform) (walk.reverseLaw (walk.step uniform)) := by
  have law : IsProb uniform := by
    constructor
    · intro i
      norm_num [uniform]
    · convert hasSum_fintype uniform using 1
      norm_num [uniform, Fin.sum_univ_succ]
  have steady : walk.step uniform = uniform := by
    funext i
    fin_cases i <;> norm_num [Transition.step, uniform, walk, Fin.sum_univ_succ]
  have support : ∀ ij, walk.jumpLaw uniform ij = 0 ↔ walk.reverseLaw uniform ij = 0 := by
    intro ij
    simp only [Transition.jumpLaw, Transition.reverseLaw, Function.comp_apply, uniform, walk]
    split_ifs <;> norm_num
  apply (walk.production_pos_iff_not_detailedBalance law steady support).mpr
  intro balance
  have h := balance 0 1
  norm_num [walk, uniform] at h

-- Raising only the excited level dissipates work.
example : log (partitionSum (fun _ : Fin 2 => 0)) - log (partitionSum level) <
    ∑ i : Fin 2, gibbs (fun _ => 0) i * (level i - 0) :=
  quench_work_gt _ _ ⟨0, 1, by norm_num [level]⟩

end

noncomputable section

-- A one-site periodic chain counts its self-bond exactly once.
example (J : ℝ) : Ising.ringPartition 0 1 J 0 = 2 * exp J := by
  rw [Ising.ringPartition_zero_field]
  simp
  ring

example (μ : ℝ) :
    GrandCanonical.meanNumber (LatticeGas.energy id (finRotate 3) 2) LatticeGas.number 1 μ =
      3 / 2 ↔ μ = -2 := by
  have h := LatticeGas.meanNumber_half_iff (LatticeGas.regular_ring 2) zero_lt_one 2 μ
  norm_num at h
  exact h

-- Single-site Metropolis and heat bath from the same uniform initial law.
private def ringEnergy := Ising.hamiltonian id (finRotate 3) 2 1
private def flat := fun _ : Fin 3 → Bool => (0 : ℝ)

example :
    Tendsto (fun n : ℕ =>
      (Transition.heatBath (gibbs ringEnergy) (gibbs_pos Summable.of_finite)).step^[n] (gibbs flat))
      atTop (𝓝 (gibbs ringEnergy)) :=
  Transition.tendsto_heatBath_gibbs ringEnergy (isProb_gibbs Summable.of_finite)

example :
    let L := Transition.heatBath (fun _ : Fin 3 → Bool => 1) (fun _ => zero_lt_one)
    Tendsto (fun n : ℕ =>
      (L.metropolis (gibbs ringEnergy) (gibbs_pos (hasSum_fintype _).summable)).step^[n] (gibbs flat))
        atTop (𝓝 (gibbs ringEnergy)) :=
  Transition.tendsto_site_metropolis_gibbs ringEnergy (isProb_gibbs (hasSum_fintype _).summable)

-- The mean thermal energy of one mode at unit temperature.
example : (Photon.mode 0 2).meanEnergy 1 ⟨1⟩ =
    2 / (exp (((Temperature.mk 1).β 1 : ℝ) * 2) - 1) := by
  rw [Photon.meanEnergy_eq 1 0 (by exact zero_lt_one) (by norm_num), zero_add]

example : Tendsto (fun n : ℕ => PhyslibStatisticalMechanics.IdealGas.entropy 1 n 1 1 (n * 3) 4 / n)
    atTop (𝓝 (PhyslibStatisticalMechanics.IdealGas.sackurTetrode 1 1 1 3 4)) :=
  PhyslibStatisticalMechanics.IdealGas.entropy_per_particle_limit 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

-- Only the typical shells are kept for this word with two ones and one zero.
example : Tendsto (fun n => BinarySites.typicalWord (1/8) (1/2) (1/4) n 2 1)
    atTop (𝓝 (3 / 64)) := by
  have h := BinarySites.tendsto_typicalWord (l := 1/8) (u := 1/2) (p := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2 1
  norm_num at h
  exact h

example : 0 < -(-1 : ℝ) ∧ (1 : ℝ) / 1 ≤ 1 / (2-1) := by
  simpa using SecondLaw.refrigerator (Tc := 1) (Th := 2) (W := -1) (Qh := -2) (Qc := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : VanDerWaals.slope 27 1 8 3 = 0 ∧ VanDerWaals.curvature 27 1 8 3 = 0 := by
  rw [VanDerWaals.critical_iff (by norm_num) (by norm_num) (by norm_num)]
  norm_num

open Potentials

example : IsMinOn (transform (fun x => x^2) 2) Set.univ 1 := by
  rw [minimum_iff]
  intro z _
  nlinarith [sq_nonneg (z - 1)]

example {z : ℝ × ℝ} :
    second (-first (fun x => x.1 * x.2)) z = first (-second (fun x => x.1 * x.2)) z :=
  maxwell_helmholtz (by fun_prop)

example : HasDerivAt (fun u : ℝ => gibbsEnergy (u^2 / 2) u u 1 1) (-3) 3 := by
  have hx := hasDerivAt_id' (3 : ℝ)
  have h1 := hasDerivAt_const (3 : ℝ) (1 : ℝ)
  have hu : HasDerivAt (fun x : ℝ => x^2 / 2) (3 * 1 - 1 * 0) 3 :=
    ((hx.pow 2).div_const 2).congr_deriv (by norm_num)
  exact (differentials hx h1 hx h1 hu).2.2.congr_deriv (by norm_num)

-- A two-level Otto cycle with efficiency 1/2 and Carnot limit 2/3.
open SecondLaw FiniteGibbs

example :
    let E := fun i : Bool => if i then (1 : ℝ) else 0
    let H := fun i => 2 * E i
    let p := gibbs (fun i => E i / 1)
    let q := (thermalise H 3).step p
    let p' := (thermalise E 1).step q
    let Q := mean q H - mean p H
    let W := Q + (mean p' E - mean q E)
    p' = p ∧ 0 < Q ∧ 0 < W ∧ W / Q = 1 / 2 ∧ W / Q < 2 / 3 := by
  intro E H p q p' Q W
  rw [show (1 : ℝ) / 2 = 1 - 1 / 2 by norm_num, show (2 : ℝ) / 3 = 1 - 1 / 3 by norm_num]
  exact otto (r := 2) (Th := 3) (Tc := 1) E ⟨true, false, by simp [E]⟩
    (by norm_num) (by norm_num) (by norm_num)

-- At cost log 2 the Bose variance is two and the Fermi mean is a third.
open QuantumModes

example : HasSum (fun n : ℕ => boseLaw (log 2) n * (n - bose (log 2)) ^ 2) 2 := by
  have h := bose_variance (log_pos (show (1 : ℝ) < 2 by norm_num))
  norm_num [bose, exp_log] at h ⊢
  exact h

example : HasSum (fun b : Bool => fermiLaw (log 2) b * b.toNat) (1 / 3 : ℝ) := by
  have h := fermi_mean (log 2)
  norm_num [fermi, exp_log] at h
  exact h

-- Choose a = 27 and b = 1 so that the critical temperature is eight.
example : ∃ p l g, 0 < p ∧ VanDerWaals.Coexist 27 1 7 p l g := by
  rw [VanDerWaals.coexistence_iff_subcritical (by norm_num) (by norm_num) (by norm_num)]
  norm_num

example : ¬ ∃ p l g, 0 < p ∧ VanDerWaals.Coexist 27 1 8 p l g := by
  rw [VanDerWaals.coexistence_iff_subcritical (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- A ferromagnetic triangle at zero field has zero equilibrium mean spin.
example : mean (gibbs (fun σ => 1 * Ising.hamiltonian id (finRotate 3) 2 0 σ))
    Ising.magnetisation = 0 :=
  Ising.mean_zero_field id (finRotate 3) 1 2

-- A fair spin recorded four times without an update. All lags have unit
-- covariance, so averaging leaves the variance at one.
example :
    let q := fun _ : Bool => (1 : ℝ)/2
    let X := fun _ : ℕ => Ising.spin
    variance q (Sampling.average X 4) = 1 := by
  intro q X
  have law : IsProb q := by
    constructor
    · intro b
      norm_num [q]
    · convert hasSum_fintype q using 1
      norm_num [q, Fintype.sum_bool]
  rw [Sampling.variance_average law X (fun _ => 1) (by decide) (by
    intro i j _ _
    norm_num [covariance, mean, q, X, Ising.spin, Fintype.sum_bool])]
  norm_num [Finset.sum_range_succ]

-- Two thermal cells at temperatures three and one, unit conductance.
example : HeatConduction.production (fun _ _ : Bool => 1)
    (fun i => if i then 3 else 1) = 4/3 := by
  rw [HeatConduction.production_eq (fun _ _ => rfl) (by intro i; cases i <;> norm_num)]
  norm_num [Fintype.sum_bool]

-- Twenty unbiased steps of length three at half a time unit each.
example : Diffusion.walk (1/2) 3 (fun y => (y-7)^2) 20 7 = 180 := by
  rw [Diffusion.mean_square_displacement 3 (show (0 : ℝ) < 1/2 by norm_num)]
  norm_num [Diffusion.coefficient]

example : HasDerivAt (Diffusion.velocity 3 (1/2) 6) (3/2) 0 := by
  convert Diffusion.einstein 3 (show (0 : ℝ) < 1/2 by norm_num)
    (show (0 : ℝ) < 6 by norm_num) using 1
  norm_num [Diffusion.coefficient]

-- Mean distance between collisions for a three-dimensional gas with
-- number density two and cross section one half.
example : KineticTheory.meanSpeed 3 1 /
    KineticTheory.rate 2 (1/2) (KineticTheory.meanSpeed 3 (1/2)) = 1/√2 := by
  rw [KineticTheory.moving_path (by decide) (by norm_num) (by norm_num) (by norm_num)]
  ring

-- At half the Weiss temperature three solutions appear, two polarised.
example : ∃ a ∈ Set.Ioo (0 : ℝ) 1,
    ∀ m, Magnetism.weiss 2 m = m ↔ m = -a ∨ m = 0 ∨ m = a :=
  Magnetism.ordered (by norm_num)

-- Above criticality a reduced coupling of 1/2 doubles the response.
example : ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ᶠ h in 𝓝 0, f h = tanh (h + 1/2 * f h)) ∧
    HasDerivAt f 2 0 := by
  simpa only [show (1:ℝ) / (1-1/2) = 2 by norm_num] using
    Magnetism.curie_weiss (k := 1/2) (by norm_num)

-- Units chosen so that the density coefficient and the number density
-- are one. The Fermi energy is one and pressure is two fifths.
example : -deriv (fun v => 3/5 * 1 * FermiGas.fermiEnergy 1 (1/v)) 1 = 2/5 := by
  rw [FermiGas.degeneracy_pressure (by norm_num) (by norm_num) (by norm_num)]
  norm_num [FermiGas.fermiEnergy]

-- The same gas at fixed chemical potential one approaches energy density 3/5.
example : Tendsto (fun β : ℝ => ∫ E in Set.Ioi (0:ℝ),
    E * FermiGas.density 1 E * QuantumModes.fermi (β * (E - 1))) atTop (𝓝 (3/5)) := by
  simpa [FermiGas.count] using FermiGas.energy_limit 1 zero_lt_one

-- In units k = h = c = 1 the exitance at T = 2 is 32π⁵/15.
example :
    (∫ μ : ℝ in (0 : ℝ)..1, 1 * μ / 2) *
      (∫ ν in Set.Ioi 0, Radiation.spectrum 1 1 1 2 ν) = 32*π^5/15 := by
  rw [Radiation.stefan_boltzmann zero_lt_one zero_lt_one zero_lt_one (by norm_num)]
  ring

-- The heat capacity in units of k_B at unit temperature for a gap k_B log 2.
example : HasDerivAt (fun t => log 2 * QuantumModes.bose (log 2/t)) (2 * (log 2)^2) 1 := by
  refine (SolidHeat.capacity_derivative (log_pos (by norm_num : (1 : ℝ) < 2)) zero_lt_one).congr_deriv ?_
  norm_num [SolidHeat.modeCapacity, exp_log]
  ring

-- Unit Debye temperature gives this coefficient of T³ per atom in k_B units.
example : Tendsto (fun t => SolidHeat.debye 1 t / t^3) (𝓝[>] 0) (𝓝 (12*π^4/5)) := by
  simpa using SolidHeat.debye_low zero_lt_one

-- Isomerisation A ⇌ B with equal standard potentials. Starting at
-- equal concentrations, any feasible nonzero transfer raises the Helmholtz free energy.
example :
    let ν : Bool → ℤ := fun i => if i then 1 else -1
    let a : Bool → ℝ := fun _ => 1
    let u : Bool → ℝ := fun _ => 0
    ∀ ξ : ℝ, -1 < ξ → ξ < 1 → ξ ≠ 0 →
      Chemical.free 1 1 u a < Chemical.free 1 1 u (Chemical.advance ν a ξ) := by
  intro ν a u ξ hlo hhi hn
  apply Chemical.strict_minimum ν u zero_lt_one zero_lt_one (fun _ => zero_lt_one)
  · simp [Chemical.quotient, Chemical.equilibriumConstant, Chemical.change, u]
  · intro i
    cases i <;> simp [Chemical.advance, ν] <;> linarith
  · intro he
    apply hn
    simpa [Chemical.advance, a, ν, eq_comm] using congrFun he true

-- Doubling temperature from one to two when ΔH/R = 2 adds one to log K.
example (s : ℝ) :
    log (Chemical.equilibriumConstant 1 2 (2 - 2*s) /
      Chemical.equilibriumConstant 1 1 (2 - 1*s)) = 1 := by
  rw [Chemical.ratio_law (by norm_num) (by norm_num) (by norm_num)]
  norm_num

section
open MonteCarlo

private def fairSpin : Bool → ℝ := fun _ => 1/2

private theorem fair_mass : IsProb fairSpin := by
  constructor
  · intro i
    norm_num [fairSpin]
  · convert hasSum_fintype fairSpin using 1
    norm_num [fairSpin, Fintype.sum_bool]

-- A stationary chain that redraws a fair spin at every step. For two
-- readings the error bound at threshold one is exactly one half.
example :
    let Y : ℕ → Bool × Bool → Bool := fun i s => if i = 0 then s.1 else s.2
    (∑ ω, if 1 ≤ |Sampling.average (fun i => Ising.spin ∘ Y i) 2 ω|
            then (1 : ℝ)/4 else 0) ≤ 1/2 := by
  intro Y
  let K : Transition Bool := ⟨fun _ => fairSpin, fun _ => fair_mass⟩
  let q : Bool × Bool → ℝ := fun _ => 1/4
  have hq : IsProb q := by
    constructor
    · intro i
      norm_num [q]
    · convert hasSum_fintype q using 1
      norm_num [q, Fintype.sum_prod_type, Fintype.sum_bool]
  have hs : K.step fairSpin = fairSpin := by
    funext i
    norm_num [K, fairSpin, Transition.step, Fintype.sum_bool]
  have hf : mean fairSpin Ising.spin = 0 := by
    norm_num [fairSpin, Ising.spin, mean, Fintype.sum_bool]
  have law : StationaryPairs K fairSpin q Y 2 := by
    intro i j hij hj g
    have h : (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 1) := by omega
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
      simp only [forecast_block] <;>
      norm_num [mean, Fintype.sum_prod_type, Fintype.sum_bool,
        forecast, q, fairSpin, K, Y] <;> ring
  have b := stationary_error fair_mass hs zero_lt_one le_rfl
    (fun i j => (one_mul _).le) hf hq (by decide) law zero_lt_one
  norm_num [moment, Fintype.sum_bool, fairSpin, Ising.spin, q] at b
  exact b

end

namespace QuantumCases
open PhyslibStatisticalMechanics.Quantum

-- Columns are the +y and −y eigenstates with a common phase.
private def z : ℂ := ⟨1 / 2, 1 / 2⟩
private def w : ℂ := ⟨-1 / 2, 1 / 2⟩
private def spin : 𝐔[Fin 2] :=
  ⟨Matrix.of (fun i j => if i = 0 then z else if j = 0 then w else -w), by
    constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [z, w, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two, Complex.ext_iff]⟩

private theorem spinConjugate (p : Fin 2 → ℝ) :
    ((HermitianMat.diagonal ℂ p).conj spin.val).mat =
      !![((p 0 : ℂ) + ↑(p 1))/2, (↑(p 1) - ↑(p 0))*Complex.I/2;
        (↑(p 0) - ↑(p 1))*Complex.I/2, ((p 0 : ℂ) + ↑(p 1))/2] := by
  rw [HermitianMat.conj_apply_mat, HermitianMat.diagonal_mat]
  ext i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> norm_num [spin, z, w, Complex.ext_iff] <;> ring

private def energies : Fin 2 → ℝ := ![0, log 3]
private def ham : HermitianMat (Fin 2) ℂ :=
  (HermitianMat.diagonal ℂ energies).conj spin.val

-- At θ = 1, H = log(3)(1 − σᵧ)/2 has a genuinely complex off-diagonal.
example : ham.mat 0 1 = ((log 3 : ℝ) : ℂ) * Complex.I / 2 ∧
    partition ham 1 = 4/3 := by
  constructor
  · rw [ham, spinConjugate]
    simp [energies]
  · rw [ham, partition_basis]
    norm_num [energies, partitionSum, tsum_fintype, Fin.sum_univ_two, exp_neg,
      exp_log (by norm_num : 0 < (3 : ℝ))]

example : (gibbsState ham 1).m = !![1/2, -Complex.I/4; Complex.I/4, 1/2] ∧
    ((gibbsState ham 1).purity : ℝ) = 5/8 := by
  rw [ham, gibbsState_basis]
  constructor
  · change ((HermitianMat.diagonal ℂ (gibbs (fun i => energies i / 1))).conj spin.val).mat = _
    rw [spinConjugate]
    norm_num [energies, gibbs, partitionSum, tsum_fintype, Fin.sum_univ_two, exp_neg,
      exp_log (by norm_num : 0 < (3 : ℝ))]
    ring_nf
    trivial
  · rw [purity_mixture]
    norm_num [energies, gibbs, partitionSum, tsum_fintype, Fin.sum_univ_two, exp_neg,
      exp_log (by norm_num : 0 < (3 : ℝ))]

-- Measuring this pure z state in the y basis generates ln(2) of entropy.
example : Sᵥₙ (dephase spin (MState.pure (Ket.basis 0))) = log 2 := by
  rw [dephase, entropy_mixture]
  have hp : populations spin (MState.pure (Ket.basis 0)) = fun _ => 1/2 := by
    funext i
    change ((((MState.pure (Ket.basis 0)).M.conj (star spin.val))).mat i i).re = _
    rw [HermitianMat.conj_apply_mat, ← Matrix.star_eq_conjTranspose, star_star]
    fin_cases i <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, MState.pure_apply, Ket.basis,
        Ket.apply, spin, z, w]
  rw [hp]
  norm_num [entropy, tsum_fintype, negMulLog, Fin.sum_univ_two, log_div]
  ring

-- The pure joint state has two identical thermal marginals and is entangled.
example : (thermofield ham 1).IsEntangled ∧
    (MState.pure (thermofield ham 1)).traceLeft = gibbsState ham 1 ∧
    (MState.pure (thermofield ham 1)).traceRight = gibbsState ham 1 :=
  ⟨thermofield_entangled _ _, (thermal_marginals _ _).2, (thermal_marginals _ _).1⟩

-- Equal redshifted thermal energies despite unequal local temperatures.
-- No cyclic unitary, even an entangling one, can extract work from this product.
example (U : 𝐔[Fin 2 × Fin 2]) :
    let ρ := gibbsState ham 3 ⊗ᴹ gibbsState ham 2
    QuantumBath.energy (1/2) (3/4) ham ham ρ ≤
      QuantumBath.energy (1/2) (3/4) ham ham (ρ.uConj U) :=
  QuantumBath.passive ham ham (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) U

end QuantumCases

section QuantumProcesses
open PhyslibStatisticalMechanics.Quantum Matrix
open scoped ComplexOrder

-- A coherent input to the thermal channel is a valid density matrix.
open Thermalisation in
example : (state (3/4) (Complex.I / 4)).PosSemidef := by
  norm_num [state_posSemidef_iff, Complex.normSq_apply]

-- The excited population halves its distance to equilibrium. The coherence
-- retains a fraction 1/√2.
open Thermalisation in
example : step (1/4) (1/2) (state (3/4) (Complex.I / 4)) =
    state (1/2) ((√(1/2) : ℂ) * (Complex.I / 4)) := by
  rw [update (by norm_num) (by norm_num)]
  norm_num [population]

private def hadamardDrive : unitaryGroup (Fin 2) ℂ :=
  Quantum.TPM.flipDrive (1/2) (by norm_num)

-- Jarzynski's equality for two different spectra and a nontrivial basis rotation.
open Quantum.TPM in
example : ∑ ij, forward hadamardDrive ![0, log 3] ij *
    exp (-work ![0, log 3] ![0, log 2] ij) = 9/8 := by
  rw [jarzynski]
  norm_num [partitionSum, tsum_fintype, Fin.sum_univ_two, exp_neg,
    exp_log (show 0 < (3 : ℝ) by norm_num), exp_log (show 0 < (2 : ℝ) by norm_num)]

private def qubitEngine (a : ℝ) (ha : a ∈ Set.Ico (0 : ℝ) 1) : Quantum.Otto.Cycle where
  hotGap := 2
  coldGap := 1
  hotBath := 2/log 2
  coldBath := 1/log 3
  retainHot := a
  retainCold := a
  gap_pos := by norm_num
  gap_lt := by norm_num
  bath_pos := by positivity
  bath_lt := by
    have h := log_pos (show (1 : ℝ) < 2 by norm_num)
    have h' := log_lt_log (show (0 : ℝ) < 2 by norm_num) (show (2 : ℝ) < 3 by norm_num)
    rw [div_lt_div_iff₀ (h.trans h') h]
    linarith
  hot_contact := ha
  cold_contact := ha

-- Full contact and population-preserving work strokes.
open Quantum.Otto in
example : let c := qubitEngine 0 (by norm_num)
          hotHeat c = 1/6 ∧ coldHeat c = -1/12 ∧ workOut c = 1/12 := by
  norm_num [qubitEngine, first_law, hotHeat, coldHeat, middle, Thermalisation.population,
    start, hot, cold, QuantumModes.fermi, div_div_eq_mul_div,
    exp_log (show 0 < (3 : ℝ) by norm_num), exp_log (show 0 < (2 : ℝ) by norm_num)]

-- Each partial contact retains half the previous deviation. Periodic work
-- falls to a third of the fully thermalised value.
open Quantum.Otto in
example : workOut (qubitEngine (1/2) (by norm_num)) = 1/36 := by
  rw [work_eq]
  norm_num [qubitEngine, fraction, hot, cold, QuantumModes.fermi, div_div_eq_mul_div,
    exp_log (show 0 < (3 : ℝ) by norm_num), exp_log (show 0 < (2 : ℝ) by norm_num)]

-- A SWAP with a thermal qubit leaves error 1/4 and strictly exceeds
-- the Landauer lower bound for that imperfect reset.
open Quantum.Erasure in
example : let E := fun b : Bool => b.toNat * log 3
          bit swap E true = 1/4 ∧ log 2 - binEntropy (1/4) < heat swap E := by
  intro E
  have h : bit swap E true = 1/4 := by
    rw [swap_readout]
    change QuantumModes.fermiLaw (log 3) true = _
    rw [QuantumModes.fermi_probability]
    norm_num [QuantumModes.fermi, exp_log (show 0 < (3 : ℝ) by norm_num)]
  exact ⟨h, h ▸ landauer_strict swap E (by rw [h]; norm_num)⟩

end QuantumProcesses

section QubitWitnesses

open PhyslibStatisticalMechanics.Quantum Matrix Real
open scoped ComplexOrder

-- A pure coherent state saturates the bound. Increasing the coherence
-- at fixed population takes the matrix outside the Bloch ball.
open Thermalisation in
example : (state (1/2) (Complex.I / 2)).PosSemidef ∧
    ¬ (state (1/2) (3*Complex.I / 5)).PosSemidef := by
  norm_num [state_posSemidef_iff, Complex.normSq_apply]

-- The forward and reverse Gibbs preparations differ. Both experiments
-- use the same path ordering 00, 01, 10, 11 here.
open TPM in
example :
    let V := flipDrive (1/2) (by norm_num)
    let p := forward V ![0, log 3]
    let q := backward V ![0, log 2]
    (p (0,0), p (0,1), p (1,0), p (1,1)) = (3/8, 3/8, 1/8, 1/8) ∧
    (q (0,0), q (0,1), q (1,0), q (1,1)) = (1/3, 1/6, 1/3, 1/6) := by
  intro V
  obtain ⟨a,b,c,d⟩ := two_level_paths V (log 3)
  obtain ⟨e,f,g,h⟩ := two_level_reverse V (log 2)
  have t : (transition V).prob 0 1 = 1/2 := flip_realised _ _
  dsimp only
  norm_num [a,b,c,d,e,f,g,h,t, exp_neg,
    exp_log (show 0 < (3 : ℝ) by norm_num), exp_log (show 0 < (2 : ℝ) by norm_num)]

-- A zero initial gap gives equal final populations regardless of the drive.
open TPM in
example (V : unitaryGroup (Fin 2) ℂ) :
    ∑ ij, forward V (fun _ => 0) ij * work (fun _ => 0) ![0, 2] ij = 1 := by
  have h := degenerate_initial V ![0, 2] 0 (fun w => w)
  norm_num [Fin.sum_univ_two] at h
  exact h

end QubitWitnesses

namespace CyclicDrive
open Real Matrix PhyslibStatisticalMechanics PhyslibStatisticalMechanics.Quantum.TPM

-- Cycle 0 → 1 → 2 → 0. A reverse drive cannot replay the forward transitions.
private def cycleDrive : unitaryGroup (Fin 3) ℂ := by
  let V : Matrix (Fin 3) (Fin 3) ℂ := !![0,0,1; 1,0,0; 0,1,0]
  refine ⟨V, mem_unitaryGroup_iff.mpr ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [V, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.star_apply, Matrix.one_apply]

example :
    forward cycleDrive ![0,log 2,log 3] (0,1) = 6/11 ∧
    backward cycleDrive ![0,log 4,log 5] (0,1) = 5/29 ∧
    forward cycleDrive ![0,log 4,log 5] (1,0) = 0 := by
  norm_num [forward,backward, Transition.jumpLaw, Transition.reverseLaw,
    adjoint, transition, cycleDrive, gibbs, partitionSum, tsum_fintype, Fin.sum_univ_succ, exp_neg,
    Matrix.star_apply, exp_log (by norm_num : (0:ℝ)<2), exp_log (by norm_num : (0:ℝ)<3),
    exp_log (by norm_num : (0:ℝ)<4), exp_log (by norm_num : (0:ℝ)<5)]
end CyclicDrive

section ContactLimits

-- With the hot contact disabled, all initial populations but the cold
-- equilibrium fail to be periodic.
open Quantum.Otto Quantum.Thermalisation in
example (x : ℝ) :
    population (1/4) (1-3/4) (population (1/3) 1 x) = x ↔ x = 1/4 := by
  have h := (reset_orbit (a := 0) (b := 3/4) (u := 1/3) (v := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.1 x
  norm_num [afterCold] at h ⊢
  exact h

-- Swapping a pure memory with a thermal qubit of gap log 3 consumes
-- uncertainty in the bath. Heat to the bath is negative.
open Quantum.Erasure in
example : -binEntropy (1/4) ≤ -(log 3)/4 := by
  let m : Bool → ℝ := fun b => if b then 0 else 1
  have hm : IsProb m := by
    refine ⟨fun b => by cases b <;> norm_num [m], ?_⟩
    simpa [Fintype.sum_bool, m] using hasSum_fintype m
  let E := fun b : Bool => b.toNat * log 3
  have h := landauer_biased E swap hm
  have g : gibbs E true = 1/4 := by
    change QuantumModes.fermiLaw (log 3) true = _
    rw [QuantumModes.fermi_probability]
    norm_num [QuantumModes.fermi, exp_log (show 0 < (3 : ℝ) by norm_num)]
  dsimp only at h
  rw [(swap_transfer E hm).1, (swap_transfer E hm).2, Fintype.sum_bool, g] at h
  norm_num [E, m] at h
  linarith

end ContactLimits

section RelativisticRadiation

-- Supported probes with the same gap report different occupations.
-- The reversible device exchanges +3 and −2 J locally. They cancel at infinity.
example : Tolman.excited (900*log 2) 450 = 1/5 ∧ Tolman.excited (900*log 2) 300 = 1/9 ∧
    Tolman.clockRate 1 3*3 + Tolman.clockRate 1 8*(-2) = 0 := by
  exact ⟨Tolman.probe_readings.1, Tolman.probe_readings.2,
    by simpa using (Tolman.supported_pair (M := 1) zero_lt_one).2.2⟩

-- Mixing reservoirs at unequal temperature with the same zero chemical potential.
example : IsLocalMax (Klein.totalEntropy (Klein.mixing 1) (Klein.mixing 1)
    (2/3) 1 (3 + 1*exp (-(1/3))) (2 + 1*exp (-(1/2))) (exp (-(1/3))) (exp (-(1/2)))) 0 := by
  apply Klein.mixing_maximum (by norm_num) zero_lt_one (by norm_num) (by norm_num)
    (exp_pos _) (exp_pos _) (by norm_num)
  norm_num [log_exp]

section
open Klein

-- Both temperature and a nonzero chemical potential vary in the ratio 3/2.
example :
    let S := mixing 1
    let n := exp (2/3)
    let m := exp (1/2)
    let A : ℝ := 2/3
    IsLocalMax (totalEntropy S S A 1 (3+n) (2+m) n m) 0 ∧
      1 + 3 * log n = 3 ∧ 1 + 2 * log m = 2 := by
  dsimp
  refine ⟨?_, by norm_num, by norm_num⟩
  simpa using mixing_maximum (ε:=1) (A:=2/3) (B:=1) (T:=3) (T':=2)
    (by norm_num) zero_lt_one (by norm_num) (by norm_num) (exp_pos (2/3)) (exp_pos (1/2))
    (by norm_num) (by norm_num [log_exp])

end

-- Frequency and temperature both decrease by a factor 2/3 along the ray.
example {k h c : ℝ} (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) :
    RadiativeTransfer.AlongRay (2/3) (RadiativeTransfer.planck k h c 450)
      (RadiativeTransfer.planck k h c 300) := by
  rw [RadiativeTransfer.planck_iff hk hh hc (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- A threefold expansion dilutes number by 27 and energy by 81.
example {k h c : ℝ} (hk : 0 < k) (hh : 0 < h) (hc : 0 < c) :
    CosmicRadiation.number k h c 1 = CosmicRadiation.number k h c 3 / 27 ∧
    CosmicRadiation.energy k h c 1 = CosmicRadiation.energy k h c 3 / 81 ∧
    27 * CosmicRadiation.entropyDensity k h c 1 = CosmicRadiation.entropyDensity k h c 3 := by
  have hs := CosmicRadiation.expansion hk hh hc (T := 3) (a := 3) (by norm_num) (by norm_num)
  norm_num at hs
  exact hs

end RelativisticRadiation

namespace MatterCases

-- At k_B T = mc² the rest-frame partition integral retaining the rest energy is K₂(1).
example :
    (∫ u in Set.Ioi (0:ℝ), u^2 * exp (-Juttner.lorentz u)) = Juttner.besselK2 1 ∧
    Juttner.pressure 1 = 1 ∧ Juttner.mean 1 Juttner.speed = 4 / Juttner.scaledZ 1 := by
  refine ⟨?_, Juttner.pressure_eq_one (by norm_num), ?_⟩
  · simpa using Juttner.unscaled_integral (z := 1) (by norm_num)
  · norm_num [Juttner.mean_speed (z := 1) (by norm_num)]

-- The classical cold and hot first moments approach 3/2 and 3 respectively.
example : Tendsto (Juttner.scaledMoment 1) atTop (𝓝 (3/2)) ∧
    Tendsto (Juttner.scaledMoment 1) (𝓝[>] 0) (𝓝 3) := by
  constructor
  · simpa [Juttner.gammaMoment] using Juttner.cold_moment 1
  · simpa [Juttner.gammaMoment] using Juttner.hot_moment 1

-- Two particles with B = 12, θ = 1 and R = 2 lie on the virial sequence.
example : Virial.virialRadius 2 12 1 = 2 ∧ Virial.residual 2 1 12 2 = 0 ∧
    Virial.energy 2 1 12 2 = -3 ∧
    HasDerivAt (fun t => Virial.energy 2 t 12 (Virial.virialRadius 2 12 t)) (-3) 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · norm_num [Virial.virialRadius]
  · norm_num [Virial.residual, Virial.kinetic, Virial.potential]
  · norm_num [Virial.energy, Virial.kinetic, Virial.potential]
  · simpa [Virial.capacity] using Virial.equilibrium_deriv
      (n := 2) (B := 12) (θ := 1) (by norm_num) (by norm_num) (by norm_num)

-- At C = 5/9 the central pressure is one third of the energy density.
example : Stellar.central (5/9) = 1/3 ∧ Stellar.pressure (5/9) 1 = 0 ∧
    Stellar.enclosed (5/9) 2 1 = 5/72 ∧
    Stellar.TOVAt (Stellar.enclosed (5/9) 2) (Stellar.physicalPressure (5/9) 2)
      (Stellar.density (5/9) 2) 1 := by
  refine ⟨?_, (Stellar.surface_values _).2.1, ?_, ?_⟩
  · rw [Stellar.central, Stellar.surface, show (1:ℝ) - 5/9 = (2/3)^2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  · norm_num [Stellar.enclosed, Stellar.massFraction]
  · simpa using Stellar.interior_tov (C := 5/9) (R := 2) (x := 1/2)
      (by norm_num) (by norm_num) (by norm_num)

-- A separate cold Fermi gas with p_F = 3 and m = 4 has μ = 5 and dP/de = 3/25.
example :
    Stellar.ColdFermi.energy 1 4 3 + Stellar.ColdFermi.pressure 1 4 3 = 45 ∧
    deriv (Stellar.ColdFermi.pressure 1 4) 3 / deriv (Stellar.ColdFermi.energy 1 4) 3 = 3/25 := by
  constructor
  · rw [Stellar.ColdFermi.enthalpy 1 3 (by norm_num), Stellar.ColdFermi.chemical,
      show (4:ℝ)^2 + 3^2 = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [Stellar.ColdFermi.number]
  · rw [(Stellar.ColdFermi.sound_speed (A := 1) (m := 4) (p := 3)
      (by norm_num) (by norm_num) (by norm_num)).1]
    norm_num

end MatterCases

namespace PairCases
open PhyslibStatisticalMechanics.Quantum

private def asymmetric : Ket (Fin 2 × Fin 2) := Ket.basis (0, 1)

-- The product |0⟩⊗|1⟩ distinguishes which subsystem is discarded.
example : (MState.pure asymmetric).traceRight.m 0 0 = 1 ∧
    (MState.pure asymmetric).traceLeft.m 0 0 = 0 := by
  rw [(marginal_products _).1, (marginal_products _).2]
  norm_num [coefficients, Matrix.mul_apply, Fin.sum_univ_two, asymmetric, Ket.basis, Ket.apply]

private def weights : Fin 2 → ℝ := ![3/4, 1/4]
private theorem weights_prob : IsProb weights where
  nonneg i := by fin_cases i <;> norm_num [weights]
  hasSum := by
    have h := hasSum_fintype weights
    norm_num [Fin.sum_univ_two, weights] at h
    exact h

-- The Schmidt amplitudes √3/2 and 1/2 give two identical thermal mixtures.
example :
    let ψ := pair 1 1 weights weights_prob
    Sᵥₙ (MState.pure ψ) = 0 ∧
    populations 1 (MState.pure ψ).traceRight = weights ∧
    populations 1 (MState.pure ψ).traceLeft = weights ∧
    ((MState.pure ψ).traceRight.purity : ℝ) = 5/8 := by
  dsimp only
  rw [Sᵥₙ_of_pure_zero, pair_traceRight, pair_traceLeft, populations_mixture, purity_mixture]
  norm_num [Fin.sum_univ_two, weights]

-- Orthogonal support gives divergent relative entropy, even for normalised states.
example : qRelativeEnt (MState.pure (Ket.basis (0 : Fin 2)))
    (MState.pure (Ket.basis (1 : Fin 2))) = ⊤ := by
  rw [qRelativeEnt_eq_top_iff]
  intro h
  let x : EuclideanSpace ℂ (Fin 2) := !₂[1, 0]
  have hx : x ∈ (MState.pure (Ket.basis (1 : Fin 2))).M.ker := by
    rw [HermitianMat.mem_ker_iff_mulVec_zero]
    change (MState.pure (Ket.basis (1 : Fin 2))).m.mulVec x = 0
    ext i
    fin_cases i <;>
      norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, MState.pure_apply, Ket.basis,
        Ket.apply, x]
  have hy := h hx
  rw [HermitianMat.mem_ker_iff_mulVec_zero] at hy
  change (MState.pure (Ket.basis (0 : Fin 2))).m.mulVec x = 0 at hy
  have he := congrFun hy 0
  norm_num [Matrix.mulVec, dotProduct, Fin.sum_univ_two, MState.pure_apply, Ket.basis,
    Ket.apply, x] at he

end PairCases

namespace LocalHydrostatics

open Stellar Stellar.ColdFermi Real

-- At r = 1 choose m(r)=1/4, N(r)=1/2 and p_F(r)=3, with rest mass 4.
-- These affine profiles match the equations only to first order at r=1.
private def g := Stellar.gravity 1 (1/4) (ColdFermi.pressure 1 4 3)
private def mass (r : ℝ) := 1/4 + (r-1)*(4*π*ColdFermi.energy 1 4 3)
private def rate (r : ℝ) := 1/2 + (r-1)*(g/2)
private def cutoff (r : ℝ) := 3 + (r-1)*(-25*g/3)
private theorem hmass : mass 1 = 1/4 := by simp [mass]
private theorem hrate : rate 1 = 1/2 := by simp [rate]
private theorem hcut : cutoff 1 = 3 := by simp [cutoff]
private theorem hchem : chemical 4 3 = 5 := by
  rw [chemical, show (4:ℝ)^2 + 3^2 = 5^2 by norm_num, Real.sqrt_sq (by norm_num)]
private theorem dm : HasDerivAt mass (4*π*ColdFermi.energy 1 4 3) 1 := by
  simpa only [one_mul] using! ((((hasDerivAt_id' (1:ℝ)).sub_const 1).mul_const
    (4*π*ColdFermi.energy 1 4 3)).const_add (1/4))
private theorem dn : HasDerivAt rate (g/2) 1 := by
  simpa only [one_mul] using! ((((hasDerivAt_id' (1:ℝ)).sub_const 1).mul_const (g/2)).const_add (1/2))
private theorem dp : HasDerivAt cutoff (-25*g/3) 1 := by
  simpa only [one_mul] using! ((((hasDerivAt_id' (1:ℝ)).sub_const 1).mul_const (-25*g/3)).const_add 3)

example :
    TOVAt mass (fun t => ColdFermi.pressure 1 4 (cutoff t)) (ColdFermi.energy 1 4 (cutoff 1)) 1 := by
  apply (hydrostatic_iff (M := mass) (N := rate) (p := cutoff) (r := 1)
    (A := 1) (m := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hmass]) (by norm_num [hcut]) (by norm_num [hrate])
    (by simpa [hcut] using dm) dp (by simpa [g, hmass,hcut,hrate,one_div,div_eq_mul_inv,mul_comm] using dn)).mpr
  apply (dn.mul ((chemical_deriv (show (0:ℝ) < 4 by norm_num) (cutoff 1)).comp 1 dp)).congr_deriv
  simp only [Function.comp_apply, hcut,hchem,hrate]
  ring

-- The same lapse and enclosed mass are incompatible with a constant cutoff.
example :
    ¬ TOVAt mass (fun _ => ColdFermi.pressure 1 4 3) (ColdFermi.energy 1 4 3) 1 := by
  intro h
  have bad := (hydrostatic_iff (M := mass) (N := rate) (p := fun _ => 3) (r := 1)
    (A := 1) (m := 4) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [hmass]) (by norm_num) (by norm_num [hrate])
    (by simpa using dm) (hasDerivAt_const _ _)
    (by simpa [g, hmass,hrate,one_div,div_eq_mul_inv,mul_comm] using dn)).mp h
  have eq := bad.unique (dn.mul_const (chemical 4 3))
  rw [hchem] at eq
  have hP := (pressure_bounds (show (0:ℝ) < 1 by norm_num) (show (0:ℝ) < 4 by norm_num)
    (show (0:ℝ) ≤ 3 by norm_num)).1
  have hg : 0 < g := by
    unfold g gravity
    norm_num
    positivity
  linarith
end LocalHydrostatics

namespace ThermalFields

open Quantum
open scoped ComplexOrder

-- At the midpoint of the KMS strip the two transition terms each contribute 2/5.
example : KMS.correlation (KMS.twoLevels 1) (2*log 2) KMS.flip KMS.flip
    (Complex.I * (log 2 : ℝ)) = 4/5 := by
  rw [KMS.qubit, KMS.phase_imag, KMS.phase_imag, QuantumModes.fermi, two_mul, mul_one,
      exp_add, neg_mul_neg, mul_one, exp_neg, exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num [Complex.exp_log]

-- Population 1/2, rates 1 and 2. The net downward flux is 1/2.
open DetailedBalance in
example : DetailedBalance.production (log 2) 1 3 (1/2) = log 2 / 2 := by
  norm_num [DetailedBalance.production, DetailedBalance.current, up, down, upRate, downRate, QuantumModes.fermi,
    exp_log, log_div]
  ring

-- A cold start, one half-life, equilibrium population 1/3.
example : MasterEquation.excited (log 2) 1 1 0 (log 2) = 1/6 := by
  norm_num [MasterEquation.excited, Thermalisation.population, QuantumModes.fermi,
    exp_log, exp_neg]

-- Positivity holds even for a pure initial superposition with imaginary coherence.
example (t : ℝ) (ht : 0 ≤ t) :
    (MasterEquation.solution 1 2 3 (1/2) (Complex.I/2) t).PosSemidef := by
  exact (MasterEquation.physical 1 2 (by norm_num : (0:ℝ) ≤ 3) ht
    (by norm_num : (1/2 : ℝ) ∈ Set.Icc (0:ℝ) 1)
    (by norm_num [Complex.normSq_div] : Complex.normSq (Complex.I/2) ≤
      (1/2 : ℝ) * (1-1/2))).1

-- The oscillator noise has a finite static value.
open FluctuationDissipation in
example : Tendsto (noise (spectrum 1 2 (1/2))) (𝓝[≠] 0) (𝓝 (1/16)) := by
  have h := (spectrum_zero (β := 1) (Ω := 2) (by norm_num) (by norm_num) (1/2)).2
  norm_num at h ⊢
  exact h

-- This boost halves the photon energy and dpₓ, preserving dpₓ/E.
open MassShell in
example : HasDerivAt (longitudinal 0 (log 2)) (1/2) 1 := by
  have h := jacobian (a := 0) (by norm_num) (log 2) 1 (by norm_num [energy])
  rw [energy_boost (by norm_num)] at h
  norm_num [energy, cosh_eq, sinh_eq, exp_neg, exp_log] at h
  exact h

-- Contraction of a massless isotropic stress tensor after an arbitrary boost.
open StressEnergy MassShell in
example (y : ℝ) :
    Matrix.trace ((minkowskiMatrix * perfect 3 1 (velocity y))^2) = 12 := by
  rw [perfect_contraction 3 1 (velocity_unit y)]
  norm_num

-- Opposite pairs start with products 4 and 2. H decreases strictly for all finite times.
open CollisionEntropy CollisionEntropy.FourBeam in
example : StrictAntiOn (fun t => H (evolve ![1,4,1,2] 1 t)) (Set.Ici 0) := by
  apply H_strict _ zero_lt_one
  · norm_num [imbalance, forward, reverse, channel]
  · intro i
    fin_cases i <;> norm_num

-- The Fermi occupation is one half at μ = E. Its derivative in μ is β/4 there.
open QuantumGas in
example : HasDerivAt (fun μ => occupation .fermion (2*(4-μ))) (1/2) 4 := by
  have h := chemical_response (β := 2) (E := 4) (μ := 4) (valid_fermion _)
  norm_num [QuantumGas.variance, QuantumGas.factor, QuantumGas.sign, QuantumGas.occupation] at h
  exact h

-- A single oscillator with βω = log 2 has mean occupation one.
example : Propagator.boson (log 2) 1 0 = 3/2 := by
  rw [Propagator.equal_time]
  norm_num [QuantumModes.bose, exp_log]

-- The complete integer-frequency reconstruction gives the same value.
example : HasSum (fun n : ℤ => 1 / (log 2 * (Matsubara.bosonic (log 2) n ^ 2 + 1)))
    (3/2) := by
  have h := Matsubara.boson_sum (log_pos (by norm_num : (1:ℝ) < 2)) zero_lt_one
  norm_num [QuantumModes.bose, exp_log] at h ⊢
  exact h

-- For the same dimensionless gap the fermion occupation is 1/3.
example : HasSum (fun n : ℤ => 1 / (log 2 * (Matsubara.fermionic (log 2) n ^ 2 + 1)))
    (1/6) := by
  have h := Matsubara.fermion_sum (log_pos (by norm_num : (1:ℝ) < 2)) 1
  norm_num [QuantumModes.fermi, exp_log] at h ⊢
  exact h

example : PhotonGas.energyVariance 2 = 128*π^2/15 := by
  have ht : (0 : ℝ) < 2 := by norm_num
  rw [PhotonGas.fluctuation ht, PhotonGas.capacity_eq ht, PhotonGas.energy_eq ht]
  ring

private theorem acc : 0 < 2*π := by positivity

-- At a = 2π the finite part of the vacuum correlation is 1/12.
example : Tendsto (fun s => Vacuum.sample (2*π) s - Vacuum.twoPoint s 0)
    (𝓝[≠] 0) (𝓝 (1/12)) := by
  convert Vacuum.coincidence_limit acc using 2
  field_simp
  ring

-- Evaluate the regulated Fourier integral at gap log 2.
example : Tendsto (Detector.regulated (2*π) (log 2)) (𝓝[>] 0)
    (𝓝 ((log 2 / (2*π) : ℝ) : ℂ)) := by
  have h := Detector.fourier_limit acc (log 2)
  rw [Detector.response, ite_eq_right (log_pos (by norm_num : (1:ℝ) < 2)).ne',
      mul_div_cancel_left₀ _ acc.ne', exp_log (by norm_num : (0:ℝ) < 2)] at h
  norm_num at h ⊢
  exact h

-- A bosonic field gives a two-level detector a stationary population of 1/3.
example : Detector.rate 1 (2*π) (log 2) / Rindler.total 1 (2*π) (log 2) = 1/3 := by
  rw [Rindler.population acc one_ne_zero (log_pos (by norm_num : (1:ℝ) < 2)).le,
      Tolman.excited, QuantumModes.fermi_probability, Rindler.temperature, div_self acc.ne']
  norm_num [QuantumModes.fermi, exp_log]

-- At radius 4M the acceleration temperature accounts for a quarter of the
-- equilibrium temperature. Their ratio only approaches one at the horizon.
example : Rindler.temperature (Hawking.acceleration 1 4) / Hawking.localTemperature 1 4 = 1/4 := by
  rw [(Hawking.acceleration_ratio (by norm_num) (by norm_num)).1]
  norm_num

-- Integrating the first law between positive masses removes the additive constant.
example (S : ℝ → ℝ) (d : ∀ m > 0, HasDerivAt S (1/Hawking.temperature m) m) :
    S 1 - S 2 = -12*π := by
  have h := AreaLaw.change d (show (0:ℝ) < 2 by norm_num) (δ := -1) (by norm_num)
  norm_num at h
  rw [h]
  ring

-- Stop at mass one. No zero-mass endpoint is used.
example : Evaporation.massAt 2 (1/3) 7 = 1 := by
  have h := (Evaporation.endpoints (m := 1) (M := 2) (α := 1/3)
    (by norm_num) (by norm_num) (by norm_num)).2
  norm_num [Evaporation.lifetime] at h
  exact h

end ThermalFields

namespace ThermalWitnesses
open Quantum Set MeasureTheory
open scoped ComplexOrder

-- The unnormalised KMS test alone does not force positivity.
example {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (E : d → ℝ) (β : ℝ) :
    KMS.IsKMS E β (-KMS.density E β) ∧ ¬ (-KMS.density E β).PosSemidef := by
  constructor
  · intro A B
    rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_neg]
    exact congrArg Neg.neg (KMS.isKMS_density E β A B)
  intro h
  obtain ⟨i⟩ := ‹Nonempty d›
  have hd := h.diag_nonneg (i := i)
  simp only [Matrix.neg_apply, KMS.density, Matrix.diagonal_apply_eq,
    neg_nonneg] at hd
  exact (KMS.weight_pos E β i).not_ge hd.1

-- Fixed-temperature occupation is strictly below one.
example (z : ℝ) : QuantumGas.occupation .fermion z < 1 := by
  rw [QuantumGas.occupation_fermion]
  exact (DetailedBalance.thermal_interior _).2

-- At any permitted nonzero power one can satisfy the assumed outgoing entropy rate.
open Evaporation in
example {M α t : ℝ} (h : 0 < M^3 - 3*α*t) :
    HasDerivAt (fun u => (4/3) * (AreaLaw.entropy M - AreaLaw.entropy (massAt M α u)))
      (4 * power α (massAt M α t) / (3 * Hawking.temperature (massAt M α t))) t := by
  refine (((entropy_rate h).const_sub (AreaLaw.entropy M)).const_mul (4/3)).congr_deriv ?_
  ring

-- A genuinely dissipative instantaneous quantum collision on four distinct beams.
section Channel
open CollisionEntropy QuantumGas
private def C (_ : Unit) := FourBeam.channel
private def w (_ : Unit) : ℝ := 1
private def f : Fin 4 → ℝ := ![1/2,1/2,1/4,1/4]
private def path (s : Species) (t : ℝ) (i : Fin 4) := f i + t * net C (quantumRates s C w f) i

example (s : Species) :
    SolvesQuantum s C w (path s) 0 ∧
    (∀ i, Interior s (path s 0 i)) ∧
    0 < quantumProduction s C w (path s 0) ∧
    HasDerivAt (fun t => ∑ i, modeEntropy s (path s t i))
      (quantumProduction s C w (path s 0)) 0 := by
  have h0 : path s 0 = f := by funext i; simp [path]
  have h : SolvesQuantum s C w (path s) 0 := by
    intro i
    rw [h0]
    simpa only [one_mul, path] using (((hasDerivAt_id' (0:ℝ)).mul_const
       (net C (quantumRates s C w f) i)).const_add (f i))
  have hi : ∀ i, Interior s (path s 0 i) := by
    intro i
    rw [h0]
    cases s <;> fin_cases i <;> norm_num [f, Interior, factor, sign]
  refine ⟨h, hi, ?_, (quantum_H (fun _ => zero_le_one) h hi).1⟩
  rw [h0]
  simp only [quantumProduction, Fintype.sum_unique, w, one_mul]
  have hp : 0 < loss s (C ()) f ∧ loss s (C ()) f < gain s (C ()) f := by
    cases s <;> norm_num [loss, gain, C, f, FourBeam.channel, forward, reverse, factor, sign]
  exact mul_pos (sub_pos.mpr hp.2) (sub_pos.mpr (log_lt_log hp.1 hp.2))
end Channel

end ThermalWitnesses

end
