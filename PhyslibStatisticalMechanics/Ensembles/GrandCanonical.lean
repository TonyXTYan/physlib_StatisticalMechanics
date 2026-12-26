/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Response

/-!
# Exchanging particles with a reservoir

A state `s` has energy `E s` and particle count `N s`. The inverse temperature
is `β = 1/(k_B T)`, the chemical potential is `μ`, and the entropy in this file
is dimensionless. The partition sum `Ξ` uses all the states, including the
distinct states with the same particle count.

At positive inverse temperature and finite `Ξ`, the grand potential `-log Ξ / β`
bounds `⟨E⟩ - μ ⟨N⟩ - S/β` from below for distributions with both means finite.
Only the Gibbs distribution can reach it. Attainment by this distribution
requires finite means for it too. These statements allow infinitely many states.

In the finite case, differentiating the potential in `μ` gives minus the mean
particle count. Its susceptibility is `β Var(N)`. If particle numbers differ
between two states then increasing `μ` strictly increases the mean count.
-/

namespace PhyslibStatisticalMechanics.GrandCanonical

open Real FiniteGibbs

noncomputable section

variable {S : Type*}

/-- The reduced energy `β(E - μN)`. -/
def exponent (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) (s : S) : ℝ :=
  β * (E s - μ * N s)

/-- Grand canonical weights with the same chemical potential for all states. -/
def probability (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) : S → ℝ :=
  gibbs (exponent E N β μ)

/-- The grand potential `Ω = -log Ξ / β`. -/
def potential (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) : ℝ :=
  -log (partitionSum (exponent E N β μ)) / β

/-- The grand potential functional for trial weights `q`. -/
def trialPotential (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) (q : S → ℝ) : ℝ :=
  (∑' s, q s * E s) - μ * (∑' s, q s * (N s : ℝ)) - entropy q / β

variable {E : S → ℝ} {N : S → ℕ} {β μ : ℝ} {q : S → ℝ}

private theorem hasSum_exponent (β μ : ℝ) (hE : Summable fun s => q s * E s)
    (hN : Summable fun s => q s * (N s : ℝ)) :
    HasSum (fun s => q s * exponent E N β μ s)
      (β * ((∑' s, q s * E s) - μ * ∑' s, q s * (N s : ℝ))) := by
  convert (hE.hasSum.sub (hN.hasSum.mul_left μ)).mul_left β using 1
  funext s
  unfold exponent
  ring

private theorem potential_gap (hβ : 0 < β) (μ : ℝ) (hE : Summable fun s => q s * E s)
    (hN : Summable fun s => q s * (N s : ℝ)) :
    trialPotential E N β μ q - potential E N β μ =
      ((∑' s, q s * exponent E N β μ s) +
        log (partitionSum (exponent E N β μ)) - entropy q) / β := by
  rw [trialPotential, potential, (hasSum_exponent β μ hE hN).tsum_eq]
  field_simp
  ring

private theorem hasDerivAt_exponent (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) (s : S) :
    HasDerivAt (fun m => exponent E N β m s) (-(β * N s)) μ := by
  simpa [exponent] using
    (((hasDerivAt_id' μ).mul_const (N s : ℝ)).const_sub (E s)).const_mul β

variable [Nonempty S]

/-- Normalisation requires a finite grand partition sum. -/
theorem isProb_probability (hZ : Summable fun s => exp (-exponent E N β μ s)) :
    IsProb (probability E N β μ) :=
  isProb_gibbs hZ

/-- **Grand potential variational bound.** The trial distribution need not have the
same mean energy or particle number as the equilibrium distribution. -/
theorem potential_le_trialPotential (hβ : 0 < β)
    (hZ : Summable fun s => exp (-exponent E N β μ s)) (hq : IsProb q)
    (hE : Summable fun s => q s * E s) (hN : Summable fun s => q s * (N s : ℝ)) :
    potential E N β μ ≤ trialPotential E N β μ q := by
  rw [← sub_nonneg, potential_gap hβ μ hE hN]
  exact div_nonneg (sub_nonneg.mpr
    (entropy_le_mean_add_log hZ hq (hasSum_exponent β μ hE hN).summable)) hβ.le

/-- **Equality and uniqueness.** Among distributions with finite mean energy and
particle number, attaining the grand potential is equivalent to being grand canonical. -/
theorem trialPotential_eq_iff (hβ : 0 < β)
    (hZ : Summable fun s => exp (-exponent E N β μ s)) (hq : IsProb q)
    (hE : Summable fun s => q s * E s) (hN : Summable fun s => q s * (N s : ℝ)) :
    trialPotential E N β μ q = potential E N β μ ↔ q = probability E N β μ := by
  have hX := (hasSum_exponent β μ hE hN).summable
  rw [← sub_eq_zero, potential_gap hβ μ hE hN, div_eq_zero_iff, or_iff_left hβ.ne',
    sub_eq_zero]
  constructor
  · exact fun h => eq_gibbs_of_mean_add_log_le hZ hq hX h.le
  · rintro rfl
    exact (entropy_gibbs hZ hX).symm

/-- The equilibrium distribution attains the bound whenever its two means are finite. -/
theorem trialPotential_probability (hβ : 0 < β)
    (hZ : Summable fun s => exp (-exponent E N β μ s))
    (hE : Summable fun s => probability E N β μ s * E s)
    (hN : Summable fun s => probability E N β μ s * (N s : ℝ)) :
    trialPotential E N β μ (probability E N β μ) = potential E N β μ :=
  (trialPotential_eq_iff hβ hZ (isProb_probability hZ) hE hN).mpr rfl

variable [Fintype S]

/-- The equilibrium mean number of particles on a finite state space. -/
def meanNumber (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) : ℝ :=
  mean (probability E N β μ) (fun s => N s)

/-- At fixed inverse temperature `∂Ω/∂μ = -⟨N⟩`. -/
theorem hasDerivAt_potential (E : S → ℝ) (N : S → ℕ) (hβ : 0 < β) (μ : ℝ) :
    HasDerivAt (potential E N β) (-meanNumber E N β μ) μ := by
  have h := hasDerivAt_log_partitionSum (X := exponent E N β)
    (B := fun s => β * N s) (hasDerivAt_exponent E N β μ)
  refine (h.neg.div_const β).congr_deriv ?_
  unfold meanNumber probability mean
  rw [div_eq_iff hβ.ne', neg_mul, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Chemical response of any observable that does not itself depend on `μ`. -/
theorem hasDerivAt_mean_observable (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) (A : S → ℝ) :
    HasDerivAt (fun m => mean (probability E N β m) A)
      (β * covariance (probability E N β μ) A (fun s => N s)) μ := by
  rw [← covariance_mul]
  exact hasDerivAt_mean (X := exponent E N β) (B := fun s => β * N s)
    (hasDerivAt_exponent E N β μ) A

/-- **Particle number fluctuations.** At fixed `β`, `∂⟨N⟩/∂μ = β Var(N)`. -/
theorem hasDerivAt_meanNumber (E : S → ℝ) (N : S → ℕ) (β μ : ℝ) :
    HasDerivAt (meanNumber E N β)
      (β * variance (probability E N β μ) (fun s => N s)) μ :=
  hasDerivAt_mean_observable E N β μ (fun s => N s)

/-- Increasing the chemical potential cannot decrease the mean count at positive temperature. -/
theorem monotone_meanNumber (E : S → ℝ) (N : S → ℕ) (hβ : 0 < β) :
    Monotone (meanNumber E N β) := by
  apply monotone_of_hasDerivAt_nonneg (hasDerivAt_meanNumber E N β)
  intro μ
  exact mul_nonneg hβ.le (variance_nonneg (isProb_probability (hasSum_fintype _).summable) _)

/-- If the count can change and temperature is positive, the mean count determines
the chemical potential uniquely whenever it is attained. -/
theorem strictMono_meanNumber (E : S → ℝ) (hN : ∃ i j, N i ≠ N j) (hβ : 0 < β) :
    StrictMono (meanNumber E N β) := by
  apply strictMono_of_hasDerivAt_pos (hasDerivAt_meanNumber E N β)
  intro μ
  refine mul_pos hβ (variance_pos (exponent E N β μ) (fun s => N s) ?_)
  obtain ⟨i, j, hij⟩ := hN
  exact ⟨i, j, by exact_mod_cast hij⟩

end

end PhyslibStatisticalMechanics.GrandCanonical
