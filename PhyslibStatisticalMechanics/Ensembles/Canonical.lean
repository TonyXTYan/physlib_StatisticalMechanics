/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
import PhyslibStatisticalMechanics.Ensembles.MaximumEntropy

/-!
# Physlib's canonical ensemble has the largest entropy at its mean energy

## Overview

Physlib defines a canonical ensemble on any measure space of states, with integrals over the states, and
works out the sums for finitely many states. Here the states can be counted, finitely or infinitely many,
and each counts once (`IsDiscrete`). The levels of an oscillator or of a trap are of this kind.

With `X = βE` its probabilities are the Gibbs weights `e^{-X}/Z` of
`PhyslibStatisticalMechanics.Ensembles.MaximumEntropy`, and its thermodynamic entropy is `k_B` times
their entropy. So the canonical ensemble has the largest entropy of all distributions with at most its
mean energy, and no other distribution reaches it.

## Key results

* `IsDiscrete`, `IsDiscrete.of_isFinite` : each state counts once; Physlib's finite ensembles do so.
* `IsDiscrete.probability_eq_gibbs`, `IsDiscrete.mathematicalPartitionFunction_eq` : the weights and `Z`.
* `IsDiscrete.meanEnergy_eq` : the mean energy as a sum over states.
* `IsDiscrete.thermodynamicEntropy_eq` : `S = -k_B ∑ p log p`, for infinitely many states too.
* `IsDiscrete.entropy_le`, `IsDiscrete.eq_probability_of_entropy_ge` : the maximum, and that it is reached
  only once.
-/

namespace PhyslibStatisticalMechanics

open MeasureTheory Real

variable {ι : Type} [MeasurableSpace ι]

/-- The states of the ensemble are counted one by one, with no factor of `h` for degrees of freedom. -/
structure IsDiscrete (𝓒 : CanonicalEnsemble ι) : Prop where
  μ_eq_count : 𝓒.μ = Measure.count
  dof_eq_zero : 𝓒.dof = 0

/-- Physlib's ensembles with finitely many states are of this kind. -/
theorem IsDiscrete.of_isFinite [Fintype ι] [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι)
    [h : 𝓒.IsFinite] : IsDiscrete 𝓒 :=
  ⟨h.μ_eq_count, h.dof_eq_zero⟩

/-- `βE`, the energy of a state in units of `k_B T`. -/
noncomputable def boltzmannExponent (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι)
    (T : Temperature) (i : ι) : ℝ := T.β kB * 𝓒.energy i

namespace IsDiscrete

variable [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant}
  {𝓒 : CanonicalEnsemble ι} {T : Temperature}

private theorem integral_count_eq (f : ι → ℝ) : ∫ i, f i ∂Measure.count = ∑' i, f i := by
  by_cases h : Integrable f Measure.count
  · rw [integral_countable h]
    simp [measureReal_def]
  · rw [integral_undef h, tsum_eq_zero_of_not_summable fun h1 => h (integrable_count_iff.2 h1.norm)]

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem exp_eq (i : ι) :
    exp (-(T.β kB : ℝ) * 𝓒.energy i) = exp (-boltzmannExponent kB 𝓒 T i) := by
  rw [boltzmannExponent, neg_mul]

/-- **Physlib's partition function** is the sum over states `∑ e^{-βE}`. If the sum is infinite both are
zero by convention. -/
theorem mathematicalPartitionFunction_eq (h : IsDiscrete 𝓒) (kB : BoltzmannConstant)
    (T : Temperature) :
    𝓒.mathematicalPartitionFunction kB T = partitionSum (boltzmannExponent kB 𝓒 T) := by
  rw [CanonicalEnsemble.mathematicalPartitionFunction_eq_integral, h.μ_eq_count, integral_count_eq]
  simp only [exp_eq, partitionSum]

/-- The same for the partition function with its factor of `h`, which is one here. -/
theorem partitionFunction_eq (h : IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
    𝓒.partitionFunction kB T = partitionSum (boltzmannExponent kB 𝓒 T) := by
  rw [𝓒.partitionFunction_dof_zero kB T h.dof_eq_zero, h.mathematicalPartitionFunction_eq]

/-- **Physlib's probabilities** are the Gibbs weights of `βE`. -/
theorem probability_eq_gibbs (h : IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
    𝓒.probability kB T = gibbs (boltzmannExponent kB 𝓒 T) := by
  funext i
  rw [CanonicalEnsemble.probability, h.mathematicalPartitionFunction_eq, exp_eq, gibbs]

/-- Averages over the ensemble are sums over its states. -/
theorem integral_μProd_eq (h : IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature)
    (f : ι → ℝ) : ∫ i, f i ∂𝓒.μProd kB T = ∑' i, 𝓒.probability kB T i * f i := by
  have hZ : ((𝓒.μBolt kB T Set.univ)⁻¹).toReal = (𝓒.mathematicalPartitionFunction kB T)⁻¹ := by
    rw [ENNReal.toReal_inv]; rfl
  rw [CanonicalEnsemble.μProd, integral_smul_measure, hZ,
    CanonicalEnsemble.integral_bolt_eq_integral_mul_exp, h.μ_eq_count, integral_count_eq,
    smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr fun i => ?_
  rw [CanonicalEnsemble.probability]
  ring

/-- **The mean energy** as a sum over states. -/
theorem meanEnergy_eq (h : IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
    𝓒.meanEnergy kB T = ∑' i, 𝓒.probability kB T i * 𝓒.energy i :=
  h.integral_μProd_eq kB T 𝓒.energy

/-- **The thermodynamic entropy** is `-k_B ∑ p log p`, for infinitely many states too. -/
theorem thermodynamicEntropy_eq (h : IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
    𝓒.thermodynamicEntropy kB T = kB * entropy (𝓒.probability kB T) := by
  rw [CanonicalEnsemble.thermodynamicEntropy_def, h.integral_μProd_eq, entropy, neg_mul, ← mul_neg,
    ← tsum_neg]
  congr 1
  refine tsum_congr fun i => ?_
  rw [𝓒.physicalProbability_dof_zero kB T h.dof_eq_zero, negMulLog, neg_mul]

/-- The probabilities add up to one, if the sum over states is finite. -/
theorem isProb_probability [Nonempty ι] (h : IsDiscrete 𝓒)
    (hZ : Summable fun i => exp (-boltzmannExponent kB 𝓒 T i)) : IsProb (𝓒.probability kB T) := by
  rw [h.probability_eq_gibbs]
  exact isProb_gibbs hZ

omit [Countable ι] [MeasurableSingletonClass ι] in
private theorem mul_exponent (q : ι → ℝ) (i : ι) :
    q i * boltzmannExponent kB 𝓒 T i = T.β kB * (q i * 𝓒.energy i) := by
  rw [boltzmannExponent]; ring

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- `β⟨E⟩` is the mean of `βE`. -/
theorem tsum_mul_boltzmannExponent (q : ι → ℝ) :
    ∑' i, q i * boltzmannExponent kB 𝓒 T i = T.β kB * ∑' i, q i * 𝓒.energy i := by
  simp only [mul_exponent, tsum_mul_left]

omit [Countable ι] [MeasurableSingletonClass ι] in
/-- `βE` has a finite mean if `E` has one. -/
theorem summable_mul_boltzmannExponent {q : ι → ℝ} (hq : Summable fun i => q i * 𝓒.energy i) :
    Summable fun i => q i * boltzmannExponent kB 𝓒 T i := by
  simp only [mul_exponent]
  exact hq.mul_left _

/-- **The canonical ensemble has the largest entropy** of all distributions with at most its mean
energy. The sum over states and the mean energies are taken to be finite. -/
theorem entropy_le [Nonempty ι] (h : IsDiscrete 𝓒)
    (hZ : Summable fun i => exp (-boltzmannExponent kB 𝓒 T i))
    (hE : Summable fun i => 𝓒.probability kB T i * 𝓒.energy i) {q : ι → ℝ} (hq : IsProb q)
    (hqE : Summable fun i => q i * 𝓒.energy i)
    (hm : ∑' i, q i * 𝓒.energy i ≤ 𝓒.meanEnergy kB T) :
    kB * entropy q ≤ 𝓒.thermodynamicEntropy kB T := by
  rw [h.meanEnergy_eq] at hm
  rw [h.thermodynamicEntropy_eq]
  rw [h.probability_eq_gibbs] at hE hm ⊢
  refine mul_le_mul_of_nonneg_left (entropy_le_gibbs hZ (summable_mul_boltzmannExponent hE) hq
    (summable_mul_boltzmannExponent hqE) ?_) kB.val_nonneg
  rw [tsum_mul_boltzmannExponent, tsum_mul_boltzmannExponent]
  exact mul_le_mul_of_nonneg_left hm (T.β kB).2

/-- **No other distribution** with at most this mean energy has as much entropy. -/
theorem eq_probability_of_entropy_ge [Nonempty ι] (h : IsDiscrete 𝓒)
    (hZ : Summable fun i => exp (-boltzmannExponent kB 𝓒 T i))
    (hE : Summable fun i => 𝓒.probability kB T i * 𝓒.energy i) {q : ι → ℝ} (hq : IsProb q)
    (hqE : Summable fun i => q i * 𝓒.energy i)
    (hm : ∑' i, q i * 𝓒.energy i ≤ 𝓒.meanEnergy kB T)
    (hS : 𝓒.thermodynamicEntropy kB T ≤ kB * entropy q) : q = 𝓒.probability kB T := by
  rw [h.meanEnergy_eq] at hm
  rw [h.thermodynamicEntropy_eq] at hS
  rw [h.probability_eq_gibbs] at hE hm hS ⊢
  refine eq_gibbs_of_entropy_ge hZ (summable_mul_boltzmannExponent hE) hq
    (summable_mul_boltzmannExponent hqE) ?_ (le_of_mul_le_mul_left hS kB.val_pos)
  rw [tsum_mul_boltzmannExponent, tsum_mul_boltzmannExponent]
  exact mul_le_mul_of_nonneg_left hm (T.β kB).2

end IsDiscrete

end PhyslibStatisticalMechanics
