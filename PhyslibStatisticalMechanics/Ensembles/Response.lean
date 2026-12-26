/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.MaximumEntropy

/-!
# Equilibrium fluctuations and response to a field

For a finite set of states, let the reduced energy of state `s` at field `t` be `X t s`.
If its field derivative at the point of interest is `-B s`, then the derivative
of the log partition sum is the Gibbs mean of `B`. The derivative of the mean of
any fixed observable `A` is its covariance with `B`. This is a static response
between equilibrium distributions. The observable and set of states are held fixed.

For a linear coupling the second derivative of the log partition sum is the
variance of the coupled observable. It is strictly positive whenever two states
give different values, even if some energies are degenerate.

For the energy itself the covariance identity makes its mean strictly decreasing
in inverse temperature for any nonconstant spectrum. An entropy bound and the
intermediate value theorem then give the exact range at positive inverse temperature.
For a related result with unrestricted real inverse temperatures see Yuktha Vemula
and Cassandra Yang, [BoltzmannEntropy, MaxEntConverse](https://github.com/cmu-21-321/project-boltzmann-distribution/blob/main/BoltzmannEntropy/MaxEntConverse.lean).
Here the bound by `log |S|` avoids a limit of the Gibbs probabilities.
-/

namespace PhyslibStatisticalMechanics.FiniteGibbs

open Real

noncomputable section

variable {S : Type*} [Fintype S]

/-- The mean of `A` under weights `q`. -/
def mean (q A : S → ℝ) : ℝ := ∑ s, q s * A s

/-- Covariance of two observables for a normalised distribution. -/
def covariance (q A B : S → ℝ) : ℝ :=
  mean q (fun s => A s * B s) - mean q A * mean q B

/-- Variance of an observable for a normalised distribution. -/
def variance (q A : S → ℝ) : ℝ := covariance q A A

/-- Static cross responses are reciprocal for fields coupled linearly to `A` and `B`. -/
theorem covariance_comm (q A B : S → ℝ) : covariance q A B = covariance q B A := by
  unfold covariance
  rw [mul_comm (mean q A), show (fun s => A s * B s) = fun s => B s * A s from
    funext fun s => mul_comm _ _]

/-- Scaling the coupled observable scales the covariance by the same factor. -/
theorem covariance_mul (q A B : S → ℝ) (c : ℝ) :
    covariance q A (fun s => c * B s) = c * covariance q A B := by
  unfold covariance mean
  rw [mul_sub, mul_left_comm c (∑ s, q s * A s), Finset.mul_sum _ _ c, Finset.mul_sum _ _ c]
  simp only [mul_left_comm]

/-- The mean square fluctuation agrees with the difference of moments. -/
theorem variance_eq_sum {q : S → ℝ} (hq : IsProb q) (A : S → ℝ) :
    variance q A = ∑ s, q s * (A s - mean q A)^2 := by
  have hsum : ∑ s, q s = 1 := by simpa [tsum_fintype] using hq.hasSum.tsum_eq
  have he (s : S) : q s * (A s - mean q A)^2 =
      q s * (A s * A s) - 2 * (q s * A s) * mean q A + q s * (mean q A)^2 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.mul_sum, hsum]
  unfold variance covariance mean
  ring

/-- Variances are nonnegative, including for a constant observable. -/
theorem variance_nonneg {q : S → ℝ} (hq : IsProb q) (A : S → ℝ) :
    0 ≤ variance q A := by
  rw [variance_eq_sum hq]
  exact Finset.sum_nonneg fun s _ => mul_nonneg (hq.nonneg s) (sq_nonneg _)

variable [Nonempty S]

/-- Every finite Gibbs weight is strictly positive. Thus any two distinct values suffice
for a strictly positive variance. -/
theorem variance_pos (X A : S → ℝ) (h : ∃ i j, A i ≠ A j) :
    0 < variance (gibbs X) A := by
  have hZ : Summable fun s => exp (-X s) := (hasSum_fintype _).summable
  obtain ⟨i, j, hij⟩ := h
  have hw : ∃ s, A s ≠ mean (gibbs X) A := by
    by_cases hi : A i = mean (gibbs X) A
    · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
    · exact ⟨i, hi⟩
  obtain ⟨s, hs⟩ := hw
  rw [variance_eq_sum (isProb_gibbs hZ)]
  exact lt_of_lt_of_le (mul_pos (gibbs_pos hZ s) (sq_pos_of_ne_zero (sub_ne_zero.mpr hs)))
    (Finset.single_le_sum (f := fun i => gibbs X i * (A i - mean (gibbs X) A)^2)
      (fun i _ => mul_nonneg (gibbs_pos hZ i).le (sq_nonneg _)) (Finset.mem_univ s))

variable {X : ℝ → S → ℝ} {B : S → ℝ} {t : ℝ}

/-- If `∂X/∂t = -B`, then `∂Z/∂t = Z ⟨B⟩`. -/
theorem hasDerivAt_partitionSum
    (hX : ∀ s, HasDerivAt (fun u => X u s) (-B s) t) :
    HasDerivAt (fun u => partitionSum (X u))
      (partitionSum (X t) * mean (gibbs (X t)) B) t := by
  have hZ := (partitionSum_pos (X := X t) ((hasSum_fintype _).summable)).ne'
  have h : HasDerivAt (fun u => ∑ s, exp (-X u s))
      (∑ s, exp (-X t s) * B s) t :=
    HasDerivAt.fun_sum fun s _ => by simpa using (hX s).neg.exp
  have hn : partitionSum (X t) * mean (gibbs (X t)) B =
      ∑ s, exp (-X t s) * B s := by
    rw [mean, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [gibbs]
    field_simp
  rw [hn]
  simpa only [partitionSum, tsum_fintype] using h

/-- The first derivative of `log Z` gives the mean coupled observable. -/
theorem hasDerivAt_log_partitionSum
    (hX : ∀ s, HasDerivAt (fun u => X u s) (-B s) t) :
    HasDerivAt (fun u => log (partitionSum (X u))) (mean (gibbs (X t)) B) t := by
  have hZ := (partitionSum_pos (X := X t) ((hasSum_fintype _).summable)).ne'
  simpa only [mul_div_cancel_left₀ _ hZ] using (hasDerivAt_partitionSum hX).log hZ

/-- A state's probability changes in proportion to its deviation from the mean of `B`. -/
theorem hasDerivAt_gibbs (hX : ∀ s, HasDerivAt (fun u => X u s) (-B s) t) (s : S) :
    HasDerivAt (fun u => gibbs (X u) s)
      (gibbs (X t) s * (B s - mean (gibbs (X t)) B)) t := by
  have hZ := (partitionSum_pos (X := X t) ((hasSum_fintype _).summable)).ne'
  have hw : HasDerivAt (fun u => exp (-X u s)) (exp (-X t s) * B s) t := by
    simpa using (hX s).neg.exp
  refine (hw.fun_div (hasDerivAt_partitionSum hX) hZ).congr_deriv ?_
  rw [gibbs]
  field_simp

/-- **Equilibrium response.** For a field-independent observable `A`,
`∂⟨A⟩/∂t = Cov(A,B)` where `B = -∂X/∂t`. -/
theorem hasDerivAt_mean (hX : ∀ s, HasDerivAt (fun u => X u s) (-B s) t) (A : S → ℝ) :
    HasDerivAt (fun u => mean (gibbs (X u)) A) (covariance (gibbs (X t)) A B) t := by
  have h : HasDerivAt (fun u => mean (gibbs (X u)) A)
      (∑ s, gibbs (X t) s * (B s - mean (gibbs (X t)) B) * A s) t :=
    HasDerivAt.fun_sum fun s _ => (hasDerivAt_gibbs hX s).mul_const (A s)
  convert h using 1
  unfold covariance mean
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by ring

/-- A field with fixed coupling has `∂² log Z / ∂t² = Var(B)`. -/
theorem hasDerivAt_deriv_log_partitionSum
    (hX : ∀ t s, HasDerivAt (fun u => X u s) (-B s) t) (t : ℝ) :
    HasDerivAt (deriv (fun u => log (partitionSum (X u)))) (variance (gibbs (X t)) B) t := by
  rw [show deriv (fun u => log (partitionSum (X u))) =
      fun u => mean (gibbs (X u)) B from
    funext fun u => (hasDerivAt_log_partitionSum (hX u)).deriv]
  exact hasDerivAt_mean (hX t) B

/-- Mean energy of a finite Gibbs law at real inverse temperature `β`. -/
def meanEnergy (E : S → ℝ) (β : ℝ) : ℝ := mean (gibbs (fun s => β * E s)) E

/-- The canonical specialisation of the covariance rule on the entire real line. -/
theorem hasDerivAt_meanEnergy (E : S → ℝ) (β : ℝ) :
    HasDerivAt (meanEnergy E) (-variance (gibbs (fun s => β * E s)) E) β := by
  have h : ∀ s, HasDerivAt (fun b : ℝ => b * E s) (-(-1 * E s)) β := by
    intro s
    simpa using (hasDerivAt_id' β).mul_const (E s)
  have hd := hasDerivAt_mean (X := fun b s => b * E s) (B := fun s => -1 * E s) h E
  rw [covariance_mul, neg_one_mul] at hd
  exact hd

/-- A nonconstant finite spectrum makes the Gibbs mean energy strictly decreasing in `β`. -/
theorem strictAnti_meanEnergy (E : S → ℝ) (hne : ∃ i j, E i ≠ E j) :
    StrictAnti (meanEnergy E) :=
  strictAnti_of_hasDerivAt_neg (hasDerivAt_meanEnergy E)
    fun _ => neg_neg_of_pos (variance_pos _ _ hne)

omit [Nonempty S] in
/-- At zero inverse temperature all microstates are equally likely. -/
theorem meanEnergy_zero (E : S → ℝ) :
    meanEnergy E 0 = (∑ s, E s) / Fintype.card S := by
  simp [meanEnergy, mean, gibbs, partitionSum, tsum_fintype, div_eq_mul_inv, ← Finset.sum_mul,
    mul_comm]

/-- Taking `i` to be a ground state bounds the mean energy excess by
`log |S| / β` at positive `β`. The undivided inequality holds for every real `β`. -/
theorem meanEnergy_gap (E : S → ℝ) (β : ℝ) (i : S) :
    β * (meanEnergy E β - E i) ≤ log (Fintype.card S) := by
  let X := fun s => β * E s
  have hZ : Summable fun s => exp (-X s) := (hasSum_fintype _).summable
  have upper : entropy (gibbs X) ≤ log (Fintype.card S) := by
    have h := entropy_le_mean_add_log (X := fun _ => 0) (hasSum_fintype _).summable
      (isProb_gibbs hZ) (hasSum_fintype _).summable
    simpa [partitionSum, tsum_fintype] using h
  have lower : -X i ≤ log (partitionSum X) := by
    rw [← log_exp (-X i)]
    exact log_le_log (exp_pos _) (le_hasSum hZ.hasSum i fun _ _ => (exp_pos _).le)
  have hmean : (∑' s, gibbs X s * X s) = β * meanEnergy E β := by
    rw [tsum_fintype, meanEnergy, mean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => mul_left_comm _ _ _
  rw [entropy_gibbs hZ (hasSum_fintype _).summable, hmean] at upper
  change -(β * E i) ≤ _ at lower
  linarith

/-- **Which energies are attained at positive temperature?** On a nonconstant
finite spectrum, a unique positive inverse temperature gives the target mean
exactly when it lies strictly between the ground energy and the uniform mean. -/
theorem existsUnique_pos_meanEnergy_iff (E : S → ℝ) (hne : ∃ i j, E i ≠ E j) (U : ℝ) :
    (∃! β, 0 < β ∧ meanEnergy E β = U) ↔
      (∃ i, E i < U) ∧ U < (∑ s, E s) / Fintype.card S := by
  rw [← meanEnergy_zero]
  have anti := strictAnti_meanEnergy E hne
  constructor
  · rintro ⟨β, ⟨hβ, rfl⟩, _⟩
    refine ⟨?_, anti hβ⟩
    by_contra! h
    have lt := anti (show β < β + 1 by linarith)
    let q := gibbs (fun s => (β + 1) * E s)
    have hq : IsProb q := isProb_gibbs (hasSum_fintype _).summable
    have hsum : ∑ s, q s = 1 := by simpa [tsum_fintype] using hq.hasSum.tsum_eq
    exact lt.not_ge (calc
      meanEnergy E β = ∑ s, q s * meanEnergy E β := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ meanEnergy E (β + 1) :=
        Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (h s) (hq.nonneg s))
  · rintro ⟨⟨i, hi⟩, hu⟩
    obtain ⟨b, hb⟩ := exists_gt (max 0 (log (Fintype.card S) / (U - E i)))
    obtain ⟨hb0, hbu⟩ := max_lt_iff.mp hb
    have hbU : meanEnergy E b < U := by
      have h := lt_of_le_of_lt (meanEnergy_gap E b i)
        ((div_lt_iff₀ (sub_pos.mpr hi)).mp hbu)
      exact (sub_lt_sub_iff_right (E i)).mp ((mul_lt_mul_iff_right₀ hb0).mp h)
    have hc : Continuous (meanEnergy E) :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_meanEnergy E x).continuousAt
    obtain ⟨β, hβ, he⟩ := intermediate_value_Icc' hb0.le hc.continuousOn
      (show U ∈ Set.Icc (meanEnergy E b) (meanEnergy E 0) from ⟨hbU.le, hu.le⟩)
    refine ⟨β, ⟨hβ.1.lt_of_ne ?_, he⟩, fun y hy => anti.injective (hy.2.trans he.symm)⟩
    rintro rfl
    exact hu.ne he.symm

end

end PhyslibStatisticalMechanics.FiniteGibbs
