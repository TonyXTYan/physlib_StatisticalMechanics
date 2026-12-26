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
