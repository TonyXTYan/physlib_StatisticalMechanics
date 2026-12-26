/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.MaximumEntropy

/-!
# Finite Markov chains and relaxation to Gibbs equilibrium

## Overview

A row of a transition matrix gives the probabilities of the next state. Detailed balance
makes a distribution stationary. To prove convergence from arbitrary initial conditions,
we also require a common part in all the rows (Doeblin's condition). Removing this part
bounds the distance between evolved laws by a geometric sequence.

For Metropolis sampling we construct the transition matrix, including the probability
of staying after a rejection. A symmetric proposal gives detailed balance. An explicit
positive lower bound on every proposal probability suffices for convergence. This last
assumption excludes many local proposals, which need a separate multi-step argument.

The probabilities here are the real weights of `IsProb`. The convergence results concern the
limit of the law under exact transition probabilities as the number of steps grows.
-/

namespace PhyslibStatisticalMechanics

open Filter Topology

variable {S : Type*} [Fintype S]

/-- The sum of the masses of a finite probability distribution is one. -/
theorem IsProb.sum_eq_one {p : S → ℝ} (hp : IsProb p) : ∑ i, p i = 1 :=
  (hasSum_fintype p).unique hp.hasSum

/-- A time-homogeneous transition matrix. Each row is a probability law. -/
structure Transition (S : Type*) where
  prob : S → S → ℝ
  row : ∀ i, IsProb (prob i)

namespace Transition

variable (K : Transition S) {p q r : S → ℝ} {ε : ℝ}

/-- The distribution after one step, with the initial distribution a row vector. -/
noncomputable def step (p : S → ℝ) (j : S) : ℝ := ∑ i, p i * K.prob i j

/-- A step preserves non-negativity and normalisation. -/
theorem isProb_step (hp : IsProb p) : IsProb (K.step p) where
  nonneg j := Finset.sum_nonneg fun i _ => mul_nonneg (hp.nonneg i) ((K.row i).nonneg j)
  hasSum := by
    have h : ∑ j, K.step p j = 1 := by
      unfold step
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun i => (K.row i).sum_eq_one, mul_one]
      exact hp.sum_eq_one
    simpa only [h] using hasSum_fintype (K.step p)

/-- Equal probability flows along each ordered pair and its reverse. -/
def DetailedBalance (p : S → ℝ) : Prop :=
  ∀ i j, p i * K.prob i j = p j * K.prob j i

/-- Summing the balanced currents into a state recovers its original probability. -/
theorem stationary_of_detailedBalance (h : K.DetailedBalance p) : K.step p = p := by
  funext j
  unfold step
  simp_rw [fun i => h i j]
  rw [← Finset.mul_sum, (K.row j).sum_eq_one, mul_one]

/-- The L¹ distance between two distributions, twice their total variation distance. -/
noncomputable def distance (p q : S → ℝ) : ℝ := ∑ i, |p i - q i|

/-- A common lower bound `ε r` gives a factor of `1 - ε` in the L¹ bound.
For `ε > 0` this is a contraction. The shared mass cancels because both initial
laws have equal total mass. -/
theorem distance_step_le (hp : IsProb p) (hq : IsProb q) (hr : IsProb r)
    (common : ∀ i j, ε * r j ≤ K.prob i j) :
    distance (K.step p) (K.step q) ≤ (1 - ε) * distance p q := by
  have cancel (j : S) :
      K.step p j - K.step q j = ∑ i, (p i - q i) * (K.prob i j - ε * r j) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rw [Finset.sum_sub_distrib, hp.sum_eq_one, hq.sum_eq_one, sub_self, zero_mul, sub_zero]
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    rfl
  unfold distance
  calc
    _ ≤ ∑ j, ∑ i, |p i - q i| * (K.prob i j - ε * r j) := by
      apply Finset.sum_le_sum
      intro j _
      rw [cancel]
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      apply Finset.sum_congr rfl
      intro i _
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (common i j))]
    _ = _ := by
      rw [Finset.sum_comm, mul_comm, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, (K.row i).sum_eq_one,
        ← Finset.mul_sum, hr.sum_eq_one, mul_one]

/-- Distance bound after `n` steps. It gives geometric relaxation to a stationary
law `q` when the shared proportion `ε` is strictly positive. -/
theorem distance_iterate_le (hp : IsProb p) (hq : IsProb q) (fixed : K.step q = q)
    (hr : IsProb r) (hε : ε ≤ 1) (common : ∀ i j, ε * r j ≤ K.prob i j) (n : ℕ) :
    distance (K.step^[n] p) q ≤ (1 - ε)^n * distance p q := by
  have mass (m : ℕ) : IsProb (K.step^[m] p) := by
    induction m with
    | zero => exact hp
    | succ k ih => rw [Function.iterate_succ_apply']; exact K.isProb_step ih
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_assoc]
    have h := K.distance_step_le (mass k) hq hr common
    rw [fixed] at h
    exact h.trans (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hε))

/-- Doeblin's condition with `ε > 0` gives convergence of the whole probability
vector to the stationary law, from any initial law. -/
theorem tendsto_stationary (hp : IsProb p) (hq : IsProb q) (fixed : K.step q = q)
    (hr : IsProb r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (common : ∀ i j, ε * r j ≤ K.prob i j) :
    Tendsto (fun n : ℕ => K.step^[n] p) atTop (𝓝 q) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hε.2)
    (sub_lt_self (1 : ℝ) hε.1)
  have hlim := h0.mul_const (distance p q)
  rw [zero_mul] at hlim
  refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hlim
  rw [Real.dist_eq]
  exact le_trans (Finset.single_le_sum (f := fun j => |(K.step^[n] p) j - q j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i))
    (K.distance_iterate_le hp hq fixed hr hε.2 common n)

/-- Two stationary distributions agree if all rows share a positive common part. -/
theorem stationary_unique (hp : IsProb p) (hq : IsProb q)
    (hp' : K.step p = p) (hq' : K.step q = q)
    (hr : IsProb r) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (common : ∀ i j, ε * r j ≤ K.prob i j) :
    p = q := by
  have h := K.tendsto_stationary hp hq hq' hr hε common
  simp_rw [Function.iterate_fixed hp'] at h
  exact tendsto_nhds_unique tendsto_const_nhds h

/-! ## Metropolis sampling -/

/-- For a proposal matrix `K` and positive target weights `p`, the joint probability of
proposing and accepting a move from `i` to `j`. The acceptance probability is
`min (p i) (p j) / p i`, equivalently `min 1 (p j / p i)`. -/
noncomputable def accepted (p : S → ℝ) (i j : S) : ℝ :=
  K.prob i j * (min (p i) (p j) / p i)

private theorem rejection_nonneg (hp : ∀ i, 0 < p i) (i : S) :
    0 ≤ 1 - ∑ j, K.accepted p i j := by
  apply sub_nonneg.mpr
  refine le_trans ?_ (K.row i).sum_eq_one.le
  exact Finset.sum_le_sum fun j _ =>
    mul_le_of_le_one_right ((K.row i).nonneg j) ((div_le_one (hp i)).2 (min_le_left _ _))

variable [DecidableEq S]

/-- Add the rejection probability to the diagonal. For the usual Metropolis algorithm
the proposal `K` is symmetric, as assumed in `metropolis_detailedBalance`. -/
noncomputable def metropolis (p : S → ℝ) (hp : ∀ i, 0 < p i) : Transition S where
  prob i j := K.accepted p i j + if i = j then 1 - ∑ k, K.accepted p i k else 0
  row i := by
    constructor
    · intro j
      apply add_nonneg
      · exact mul_nonneg ((K.row i).nonneg j)
          (div_nonneg (le_min (hp i).le (hp j).le) (hp i).le)
      · exact ite_nonneg (K.rejection_nonneg hp i) le_rfl
    · convert hasSum_fintype _ using 1
      rw [Finset.sum_add_distrib, Fintype.sum_ite_eq]
      ring

/-- Symmetric proposals give detailed balance even when the target is unnormalised. -/
theorem metropolis_detailedBalance (hp : ∀ i, 0 < p i)
    (symm : ∀ i j, K.prob i j = K.prob j i) :
    (K.metropolis p hp).DetailedBalance p := by
  intro i j
  by_cases h : i = j
  · subst j; rfl
  · simp only [metropolis, accepted, h, Ne.symm h, ite_false, add_zero,
      symm i j, min_comm (p i) (p j)]
    have hi := (hp i).ne'
    have hj := (hp j).ne'
    field_simp

/-- A lower bound `ε` on all proposal probabilities gives a common part `ε p` in
the accepted transition probabilities for normalised positive weights. -/
theorem metropolis_common (hp : ∀ i, 0 < p i) (mass : IsProb p)
    (bound : ∀ i j, ε ≤ K.prob i j) (i j : S) :
    ε * p j ≤ (K.metropolis p hp).prob i j := by
  have h : p j ≤ min (p i) (p j) / p i := by
    rw [le_div_iff₀ (hp i)]
    exact le_min (mul_le_of_le_one_left (hp i).le (mass.le_one j))
      (mul_le_of_le_one_right (hp j).le (mass.le_one i))
  calc
    _ ≤ K.prob i j * p j := mul_le_mul_of_nonneg_right (bound i j) (hp j).le
    _ ≤ K.accepted p i j := mul_le_mul_of_nonneg_left h ((K.row i).nonneg j)
    _ ≤ _ := le_add_of_nonneg_right (ite_nonneg (K.rejection_nonneg hp i) le_rfl)

/-- With symmetric, everywhere positive proposals the Metropolis chain converges
to the Gibbs law from every initial distribution. Here `X` is the dimensionless
cost, e.g. the energy divided by `k_B T`. -/
theorem tendsto_metropolis_gibbs [Nonempty S] (X : S → ℝ) (hq : IsProb q)
    (symm : ∀ i j, K.prob i j = K.prob j i) (pos : ∀ i j, 0 < K.prob i j) :
    Tendsto (fun n : ℕ =>
      (K.metropolis (gibbs X) (gibbs_pos (hasSum_fintype _).summable)).step^[n] q)
      atTop (𝓝 (gibbs X)) := by
  have hp := gibbs_pos (X := X) (hasSum_fintype _).summable
  have mass := isProb_gibbs (X := X) (hasSum_fintype _).summable
  obtain ⟨⟨a,b⟩, _, h⟩ := Finset.exists_min_image Finset.univ
    (fun v : S × S => K.prob v.1 v.2) Finset.univ_nonempty
  exact (K.metropolis _ hp).tendsto_stationary hq mass
    ((K.metropolis _ hp).stationary_of_detailedBalance (K.metropolis_detailedBalance hp symm))
    mass ⟨pos a b, (K.row a).le_one b⟩
    (K.metropolis_common hp mass fun i j => h (i,j) (Finset.mem_univ _))

/-- Propose a new state uniformly, independently of the current state. A constant
zero cost gives equal probabilities on every finite nonempty state space. -/
noncomputable def uniform [Nonempty S] : Transition S where
  prob _ := gibbs (fun _ => 0)
  row _ := isProb_gibbs (hasSum_fintype _).summable

/-- Uniform proposals realise the hypotheses of `tendsto_metropolis_gibbs`
for any finite nonempty state space and any real costs. -/
theorem tendsto_uniform_metropolis [Nonempty S] (X : S → ℝ) (hq : IsProb q) :
    Tendsto (fun n : ℕ =>
      (uniform.metropolis (gibbs X) (gibbs_pos (hasSum_fintype _).summable)).step^[n] q)
      atTop (𝓝 (gibbs X)) :=
  uniform.tendsto_metropolis_gibbs X hq (fun _ _ => rfl)
    (fun _ j => gibbs_pos (X := fun _ => 0) (hasSum_fintype _).summable j)

end Transition

end PhyslibStatisticalMechanics
