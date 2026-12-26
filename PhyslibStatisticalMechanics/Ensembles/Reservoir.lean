/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Thermodynamics.Contact
import PhyslibStatisticalMechanics.Ensembles.Canonical

/-!
# The canonical distribution from a growing oscillator reservoir

A fixed, finite system has microstates `i` with energies `E i` in nonnegative integer
quanta. Couple it to `n * l + 1` Einstein modes with the same quantum. Assume additive
energies and equal weights on the joint shell of `q * l` quanta.

A system state occurs once for each compatible reservoir occupation vector. The
ratios of these counts to the count for a reservoir with all the energy converge
to the Boltzmann factors as `l` grows. Normalising gives exactly the canonical
distribution in the limit, with the temperature calculated from the bath entropy.
Neither an exponential density of states nor a Taylor approximation is needed.
No rate of convergence or dynamics of reaching the uniform law is asserted.
-/

namespace PhyslibStatisticalMechanics.Einstein

open Filter Topology Real

noncomputable section

/-- The reservoir occupations compatible with a system energy of `e` quanta.
Inaccessible energies have no states, even though natural subtraction truncates. -/
def compatible (n q e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  if e ≤ q then shell n (q - e) else ∅

/-- The number of compatible reservoir states relative to the count at zero
system energy. This normalisation does not require a zero-energy system state. -/
def relativeCount (n q e : ℕ) : ℝ :=
  ((compatible n q e).card : ℝ) / multiplicity n q

/-- A state of zero energy leaves the full reservoir shell accessible. -/
theorem relativeCount_zero (n q : ℕ) : relativeCount n q 0 = 1 := by
  have h : (0 : ℝ) < multiplicity n q := by exact_mod_cast multiplicity_pos n q
  rw [relativeCount, compatible, ite_eq_left (Nat.zero_le q), Nat.sub_zero]
  exact div_self h.ne'

/-- Each extra quantum taken from the reservoir gives this factor in the count. -/
theorem relativeCount_succ (n : ℕ) {e q : ℕ} (he : e < q) :
    relativeCount n q (e + 1) =
      relativeCount n q e * ((q - e : ℕ) : ℝ) / ((n : ℝ) + ↑(q - e)) := by
  have hr := multiplicity_succ n (q - (e + 1))
  rw [Nat.add_assoc, show q - (e + 1) + 1 = q - e by omega] at hr
  have h : ((n : ℝ) + ↑(q - e)) * ↑(multiplicity n (q - (e + 1))) =
      ↑(multiplicity n (q - e)) * (↑(q - e) : ℝ) := by exact_mod_cast hr
  have hp : (0 : ℝ) < multiplicity n q := by exact_mod_cast multiplicity_pos n q
  have hd : (0 : ℝ) < ((q - e : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt he
  rw [relativeCount, relativeCount, compatible, compatible, ite_eq_left (Nat.succ_le_of_lt he), ite_eq_left he.le]
  change (multiplicity n (q - (e + 1)) : ℝ) / _ = (multiplicity n (q - e) : ℝ) / _ * _ / _
  field_simp
  simpa [mul_comm] using h

/-- The relative number of reservoir states converges to a Boltzmann factor.
The energy `e` transferred to the system stays fixed while the bath grows. -/
theorem relativeCount_limit {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (e : ℕ) :
    Tendsto (fun l => relativeCount (n*l) (q*l) e)
      atTop (𝓝 (exp (-(beta n q * e)))) := by
  have he : exp (-(beta n q * e)) = ((q : ℝ) / (n + (q : ℝ))) ^ e := by
    rw [mul_comm, ← mul_neg, exp_nat_mul, exp_neg, beta, exp_log (by positivity), inv_div]
  rw [he]
  clear he
  induction e with
  | zero => simp [relativeCount_zero]
  | succ e ih =>
    rw [pow_succ]
    have hd : (n : ℝ) + q ≠ 0 := by positivity
    have hs := tendsto_add_mul_div_add_mul_atTop_nhds (-(e : ℝ)) (-e) q hd
    refine (ih.mul hs).congr' ?_
    filter_upwards [eventually_gt_atTop e] with l hl
    have h : e < q*l := hl.trans_le (Nat.le_mul_of_pos_left _ hq)
    rw [relativeCount_succ _ h, Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_mul,
      mul_div_assoc, add_mul, neg_add_eq_sub, neg_add_eq_sub, add_sub_assoc]

variable {S : Type} [Fintype S]

/-- The finite set of joint microstates on the energy shell. -/
def jointShell (E : S → ℕ) (n q : ℕ) : Finset (Σ _ : S, Fin (n + 1) →₀ ℕ) :=
  Finset.univ.sigma fun i => compatible n q (E i)

/-- Joint membership is exactly conservation of energy. -/
theorem mem_jointShell (E : S → ℕ) (n q : ℕ) (i : S) (v : Fin (n + 1) →₀ ℕ) :
    (⟨i, v⟩ : Σ _ : S, Fin (n + 1) →₀ ℕ) ∈ jointShell E n q ↔ E i + ∑ j, v j = q := by
  by_cases h : E i ≤ q
  · simp [jointShell, compatible, h, shell, Finset.mem_finsuppAntidiag]
    change (∑ j, v j) = q - E i ↔ _
    omega
  · simp [jointShell, compatible, h]
    omega

/-- Probability of `i` under the uniform joint law. When the joint shell is empty
the formula returns zero for every state. -/
def marginal (E : S → ℕ) (n q : ℕ) (i : S) : ℝ := by
  classical
  exact ((jointShell E n q).filter fun p => p.1 = i).card / ((jointShell E n q).card : ℝ)

/-- Each state is weighted by the number of compatible reservoir occupations. -/
theorem marginal_eq (E : S → ℕ) (n q : ℕ) (i : S) :
    marginal E n q i = relativeCount n q (E i) / ∑ j, relativeCount n q (E j) := by
  classical
  have hp : (0 : ℝ) < multiplicity n q := by exact_mod_cast multiplicity_pos n q
  have hf : ((jointShell E n q).filter fun p => p.1 = i).card = (compatible n q (E i)).card := by
    rw [jointShell, Finset.filter_sigma, Finset.card_sigma]
    simp [Finset.filter_const, apply_ite Finset.card]
  unfold marginal
  rw [hf, jointShell, Finset.card_sigma, Nat.cast_sum]
  simp only [relativeCount, ← Finset.sum_div]
  exact (div_div_div_cancel_right₀ hp.ne' _ _).symm

/-- The marginal is a probability law whenever some state is accessible. -/
theorem isProb_marginal (E : S → ℕ) (n q : ℕ) (accessible : ∃ i, E i ≤ q) :
    IsProb (marginal E n q) where
  nonneg i := by unfold marginal; positivity
  hasSum := by
    obtain ⟨i, hi⟩ := accessible
    have hp : (0 : ℝ) < multiplicity n q := by exact_mod_cast multiplicity_pos n q
    have hp' : (0 : ℝ) < multiplicity n (q - E i) :=
      by exact_mod_cast multiplicity_pos n (q - E i)
    have hs : 0 < ∑ j, relativeCount n q (E j) := by
      apply Finset.sum_pos' (fun j _ => by unfold relativeCount; positivity)
      refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [relativeCount, compatible, ite_eq_left hi]
      exact div_pos hp' hp
    have h := hasSum_fintype (marginal E n q)
    simp only [marginal_eq, ← Finset.sum_div, div_self hs.ne'] at h
    exact h

/-- Any nonempty small system yields a well-defined law once the bath is large enough. -/
theorem eventually_isProb_marginal [Nonempty S] (E : S → ℕ) (n : ℕ) {q : ℕ} (hq : 0 < q) :
    ∀ᶠ l in atTop, IsProb (marginal E (n*l) (q*l)) := by
  obtain ⟨i⟩ : Nonempty S := inferInstance
  filter_upwards [eventually_ge_atTop (E i)] with l hl
  exact isProb_marginal E _ _ ⟨i, hl.trans (Nat.le_mul_of_pos_left l hq)⟩

/-- The microcanonical marginal of a fixed finite system converges pointwise to
the canonical distribution as the mode count and total energy grow together. -/
theorem marginal_limit (E : S → ℕ) {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (i : S) :
    Tendsto (fun l => marginal E (n*l) (q*l) i) atTop
      (𝓝 (gibbs (fun j => beta n q * E j) i)) := by
  have : Nonempty S := ⟨i⟩
  have hp : 0 < partitionSum (fun j => beta n q * E j) := partitionSum_pos Summable.of_finite
  have hz : Tendsto (fun l => ∑ j, relativeCount (n*l) (q*l) (E j))
      atTop (𝓝 (partitionSum (fun j => beta n q * E j))) := by
    rw [partitionSum, tsum_fintype]
    exact tendsto_finsetSum _ fun j _ => relativeCount_limit hn hq (E j)
  simp only [marginal_eq, gibbs]
  exact (relativeCount_limit hn hq (E i)).div hz hp.ne'

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- A finite system with `E` measured in quanta, counted once per state. -/
def smallSystem (E : S → ℕ) : CanonicalEnsemble S where
  energy i := (E i : ℝ)
  dof := 0
  energy_measurable := measurable_of_countable _
  μ := MeasureTheory.Measure.count

/-- The same limit in Physlib, at the temperature computed from the derivative
of the oscillator reservoir's bulk entropy. -/
theorem marginal_limit_canonical (kB : BoltzmannConstant) (E : S → ℕ)
    {n q : ℕ} (hn : 0 < n) (hq : 0 < q) (i : S) :
    Tendsto (fun l => marginal E (n*l) (q*l) i) atTop
      (𝓝 ((smallSystem E).probability kB (temperature kB n q) i)) := by
  have hd : IsDiscrete (smallSystem E) := ⟨rfl, rfl⟩
  have he : boltzmannExponent kB (smallSystem E) (temperature kB n q) =
      fun j => beta n q * E j := by
    funext j
    rw [boltzmannExponent, temperature_beta kB (by positivity) (by positivity)]
    rfl
  rw [hd.probability_eq_gibbs, he]
  exact marginal_limit E hn hq i

end

end PhyslibStatisticalMechanics.Einstein
