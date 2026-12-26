/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Canonical

/-!
# In contact with a heat bath the free energy is lowest in equilibrium

## Overview

A system that exchanges heat with a bath at a temperature `T > 0` can have any mean energy. For a
distribution `q` over its states let `F(q) = ⟨E⟩_q - T S(q)` with `S(q) = -k_B ∑ q log q`. The Helmholtz
free energy `-k_B T log Z` of the canonical ensemble is the smallest value of `F(q)` over all `q` with a
finite mean energy, and only the canonical ensemble reaches it. Nothing is asked of the mean energy
beyond that it is finite, unlike in the statement about the largest entropy.

This is a statement about distributions. That a system in contact with a bath goes to the lowest free
energy is not proved here.

## Key results

* `freeEnergy` : `⟨E⟩_q - T S(q)`.
* `IsDiscrete.freeEnergy_probability` : for the canonical ensemble it is Physlib's Helmholtz free energy.
* `IsDiscrete.helmholtzFreeEnergy_le` : no distribution has a lower one.
* `IsDiscrete.eq_probability_of_freeEnergy_le` : no other distribution has as low a one.
-/

namespace PhyslibStatisticalMechanics

open Real

/-- The free energy `⟨E⟩_q - T S(q)` of a distribution `q` over states with energies `E`. -/
noncomputable def freeEnergy {S : Type*} (kB : BoltzmannConstant) (T : Temperature) (E q : S → ℝ) : ℝ :=
  ∑' s, q s * E s - T.val * (kB * entropy q)

namespace IsDiscrete

variable {ι : Type} [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι]
  {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι} {T : Temperature}

/-- `k_B T β = 1`. -/
private theorem kB_mul_T_mul_β (hT : 0 < T.val) : (kB : ℝ) * T.val * T.β kB = 1 := by
  have h1 : (T.val : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  rw [mul_right_comm, CanonicalEnsemble.kB_mul_beta kB T hT, one_div, inv_mul_cancel₀ h1]

/-- `F(q) - F = k_B T (β⟨E⟩_q + log Z - S(q)/k_B)`. -/
private theorem freeEnergy_sub (h : IsDiscrete 𝓒) (hT : 0 < T.val) (q : ι → ℝ) :
    freeEnergy kB T 𝓒.energy q - 𝓒.helmholtzFreeEnergy kB T =
      kB * T.val * (∑' i, q i * boltzmannExponent kB 𝓒 T i +
        log (partitionSum (boltzmannExponent kB 𝓒 T)) - entropy q) := by
  rw [freeEnergy, CanonicalEnsemble.helmholtzFreeEnergy_def, h.partitionFunction_eq,
    tsum_mul_boltzmannExponent]
  linear_combination -(∑' i, q i * 𝓒.energy i) * kB_mul_T_mul_β (kB := kB) hT

private theorem kB_mul_T_pos (hT : 0 < T.val) : 0 < (kB : ℝ) * T.val :=
  mul_pos kB.val_pos (by exact_mod_cast hT)

/-- For the canonical ensemble `⟨E⟩ - TS` is Physlib's Helmholtz free energy `-k_B T log Z`. -/
theorem freeEnergy_probability [Nonempty ι] (h : IsDiscrete 𝓒) (hT : 0 < T.val)
    (hZ : Summable fun i => exp (-boltzmannExponent kB 𝓒 T i))
    (hE : Summable fun i => 𝓒.probability kB T i * 𝓒.energy i) :
    freeEnergy kB T 𝓒.energy (𝓒.probability kB T) = 𝓒.helmholtzFreeEnergy kB T := by
  rw [← sub_eq_zero, h.freeEnergy_sub hT]
  rw [h.probability_eq_gibbs] at hE ⊢
  rw [entropy_gibbs hZ (summable_mul_boltzmannExponent hE), sub_self, mul_zero]

/-- **The canonical ensemble has the lowest free energy** at a given temperature. -/
theorem helmholtzFreeEnergy_le [Nonempty ι] (h : IsDiscrete 𝓒) (hT : 0 < T.val)
    (hZ : Summable fun i => exp (-boltzmannExponent kB 𝓒 T i)) {q : ι → ℝ} (hq : IsProb q)
    (hqE : Summable fun i => q i * 𝓒.energy i) :
    𝓒.helmholtzFreeEnergy kB T ≤ freeEnergy kB T 𝓒.energy q := by
  rw [← sub_nonneg, h.freeEnergy_sub hT]
  exact mul_nonneg (kB_mul_T_pos hT).le
    (sub_nonneg.2 (entropy_le_mean_add_log hZ hq (summable_mul_boltzmannExponent hqE)))

/-- **No other distribution** has as low a free energy. -/
theorem eq_probability_of_freeEnergy_le [Nonempty ι] (h : IsDiscrete 𝓒) (hT : 0 < T.val)
    (hZ : Summable fun i => exp (-boltzmannExponent kB 𝓒 T i)) {q : ι → ℝ} (hq : IsProb q)
    (hqE : Summable fun i => q i * 𝓒.energy i)
    (hF : freeEnergy kB T 𝓒.energy q ≤ 𝓒.helmholtzFreeEnergy kB T) :
    q = 𝓒.probability kB T := by
  rw [h.probability_eq_gibbs]
  refine eq_gibbs_of_mean_add_log_le hZ hq (summable_mul_boltzmannExponent hqE) ?_
  rw [← sub_nonpos, h.freeEnergy_sub hT] at hF
  exact sub_nonpos.1 (nonpos_of_mul_nonpos_right hF (kB_mul_T_pos hT))

end IsDiscrete

end PhyslibStatisticalMechanics
