# In contact with a heat bath the free energy is lowest in equilibrium

Module `PhyslibStatisticalMechanics.Thermodynamics.FreeEnergy`, source [`PhyslibStatisticalMechanics/Thermodynamics/FreeEnergy.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/FreeEnergy.lean).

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

### `PhyslibStatisticalMechanics.freeEnergy`

The free energy `⟨E⟩_q - T S(q)` of a distribution `q` over states with energies `E`.

```lean
def PhyslibStatisticalMechanics.freeEnergy.{u_1} {S : Type u_1} (kB : BoltzmannConstant)
  (T : Temperature) (E q : S → ℝ) : ℝ
```

Definition:

```lean
noncomputable def freeEnergy {S : Type*} (kB : BoltzmannConstant) (T : Temperature) (E q : S → ℝ) : ℝ :=
  ∑' s, q s * E s - T.val * (kB * entropy q)
```

### `PhyslibStatisticalMechanics.IsDiscrete.freeEnergy_probability`

For the canonical ensemble `⟨E⟩ - TS` is Physlib's Helmholtz free energy `-k_B T log Z`.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.freeEnergy_probability {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι}
  {T : Temperature} [Nonempty ι] (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (hT : 0 < T.val)
  (hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i))
  (hE : Summable fun i => CanonicalEnsemble.probability kB 𝓒 T i * 𝓒.energy i) :
  PhyslibStatisticalMechanics.freeEnergy kB T 𝓒.energy (CanonicalEnsemble.probability kB 𝓒 T) =
    CanonicalEnsemble.helmholtzFreeEnergy kB 𝓒 T
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `[Nonempty ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`
- `hT : 0 < T.val`
- `hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i)`
- `hE : Summable fun i => CanonicalEnsemble.probability kB 𝓒 T i * 𝓒.energy i`

### `PhyslibStatisticalMechanics.IsDiscrete.helmholtzFreeEnergy_le`

**The canonical ensemble has the lowest free energy** at a given temperature.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.helmholtzFreeEnergy_le {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι}
  {T : Temperature} [Nonempty ι] (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (hT : 0 < T.val)
  (hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i))
  {q : ι → ℝ} (hq : PhyslibStatisticalMechanics.IsProb q)
  (hqE : Summable fun i => q i * 𝓒.energy i) :
  CanonicalEnsemble.helmholtzFreeEnergy kB 𝓒 T ≤
    PhyslibStatisticalMechanics.freeEnergy kB T 𝓒.energy q
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `[Nonempty ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`
- `hT : 0 < T.val`
- `hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqE : Summable fun i => q i * 𝓒.energy i`

### `PhyslibStatisticalMechanics.IsDiscrete.eq_probability_of_freeEnergy_le`

**No other distribution** has as low a free energy.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.eq_probability_of_freeEnergy_le {ι : Type}
  [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant}
  {𝓒 : CanonicalEnsemble ι} {T : Temperature} [Nonempty ι]
  (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (hT : 0 < T.val)
  (hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i))
  {q : ι → ℝ} (hq : PhyslibStatisticalMechanics.IsProb q) (hqE : Summable fun i => q i * 𝓒.energy i)
  (hF :
    PhyslibStatisticalMechanics.freeEnergy kB T 𝓒.energy q ≤
      CanonicalEnsemble.helmholtzFreeEnergy kB 𝓒 T) :
  q = CanonicalEnsemble.probability kB 𝓒 T
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `[Nonempty ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`
- `hT : 0 < T.val`
- `hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i)`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqE : Summable fun i => q i * 𝓒.energy i`
- `hF : PhyslibStatisticalMechanics.freeEnergy kB T 𝓒.energy q ≤ CanonicalEnsemble.helmholtzFreeEnergy kB 𝓒 T`
