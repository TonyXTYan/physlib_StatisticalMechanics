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

end
