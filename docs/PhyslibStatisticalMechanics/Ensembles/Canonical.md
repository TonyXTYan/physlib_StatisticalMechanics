# Physlib's canonical ensemble has the largest entropy at its mean energy

Module `PhyslibStatisticalMechanics.Ensembles.Canonical`, source [`PhyslibStatisticalMechanics/Ensembles/Canonical.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Canonical.lean).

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

### `PhyslibStatisticalMechanics.IsDiscrete`

The states of the ensemble are counted one by one, with no factor of `h` for degrees of freedom.

```lean
structure PhyslibStatisticalMechanics.IsDiscrete {ι : Type} [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι) :
  Prop
```

Definition:

```lean
structure IsDiscrete (𝓒 : CanonicalEnsemble ι) : Prop where
  μ_eq_count : 𝓒.μ = Measure.count
  dof_eq_zero : 𝓒.dof = 0
```

### `PhyslibStatisticalMechanics.IsDiscrete.of_isFinite`

Physlib's ensembles with finitely many states are of this kind.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.of_isFinite {ι : Type} [MeasurableSpace ι] [Fintype ι]
  [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι) [h : 𝓒.IsFinite] :
  PhyslibStatisticalMechanics.IsDiscrete 𝓒
```

Hypotheses:

- `[MeasurableSingletonClass ι]`
- `[𝓒.IsFinite]`

### `PhyslibStatisticalMechanics.boltzmannExponent`

`βE`, the energy of a state in units of `k_B T`.

```lean
def PhyslibStatisticalMechanics.boltzmannExponent {ι : Type} [MeasurableSpace ι]
  (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι) (T : Temperature) (i : ι) : ℝ
```

Definition:

```lean
noncomputable def boltzmannExponent (kB : BoltzmannConstant) (𝓒 : CanonicalEnsemble ι)
    (T : Temperature) (i : ι) : ℝ := T.β kB * 𝓒.energy i
```

### `PhyslibStatisticalMechanics.IsDiscrete.mathematicalPartitionFunction_eq`

**Physlib's partition function** is the sum over states `∑ e^{-βE}`. If the sum is infinite both are
zero by convention.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.mathematicalPartitionFunction_eq {ι : Type}
  [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] {𝓒 : CanonicalEnsemble ι}
  (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
  CanonicalEnsemble.mathematicalPartitionFunction kB 𝓒 T =
    PhyslibStatisticalMechanics.partitionSum (PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T)
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`

### `PhyslibStatisticalMechanics.IsDiscrete.partitionFunction_eq`

The same for the partition function with its factor of `h`, which is one here.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.partitionFunction_eq {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {𝓒 : CanonicalEnsemble ι}
  (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
  CanonicalEnsemble.partitionFunction kB 𝓒 T =
    PhyslibStatisticalMechanics.partitionSum (PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T)
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`

### `PhyslibStatisticalMechanics.IsDiscrete.probability_eq_gibbs`

**Physlib's probabilities** are the Gibbs weights of `βE`.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.probability_eq_gibbs {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {𝓒 : CanonicalEnsemble ι}
  (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
  CanonicalEnsemble.probability kB 𝓒 T =
    PhyslibStatisticalMechanics.gibbs (PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T)
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`

### `PhyslibStatisticalMechanics.IsDiscrete.integral_μProd_eq`

Averages over the ensemble are sums over its states.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.integral_μProd_eq {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {𝓒 : CanonicalEnsemble ι}
  (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature)
  (f : ι → ℝ) :
  ∫ (i : ι), f i ∂CanonicalEnsemble.μProd kB 𝓒 T =
    ∑' (i : ι), CanonicalEnsemble.probability kB 𝓒 T i * f i
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`

### `PhyslibStatisticalMechanics.IsDiscrete.meanEnergy_eq`

**The mean energy** as a sum over states.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.meanEnergy_eq {ι : Type} [MeasurableSpace ι] [Countable ι]
  [MeasurableSingletonClass ι] {𝓒 : CanonicalEnsemble ι}
  (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
  CanonicalEnsemble.meanEnergy kB 𝓒 T =
    ∑' (i : ι), CanonicalEnsemble.probability kB 𝓒 T i * 𝓒.energy i
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`

### `PhyslibStatisticalMechanics.IsDiscrete.thermodynamicEntropy_eq`

**The thermodynamic entropy** is `-k_B ∑ p log p`, for infinitely many states too.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.thermodynamicEntropy_eq {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {𝓒 : CanonicalEnsemble ι}
  (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒) (kB : BoltzmannConstant) (T : Temperature) :
  CanonicalEnsemble.thermodynamicEntropy kB 𝓒 T =
    kB.val * PhyslibStatisticalMechanics.entropy (CanonicalEnsemble.probability kB 𝓒 T)
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`

### `PhyslibStatisticalMechanics.IsDiscrete.isProb_probability`

The probabilities add up to one, if the sum over states is finite.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.isProb_probability {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι}
  {T : Temperature} [Nonempty ι] (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒)
  (hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i)) :
  PhyslibStatisticalMechanics.IsProb (CanonicalEnsemble.probability kB 𝓒 T)
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `[Nonempty ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`
- `hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i)`

### `PhyslibStatisticalMechanics.IsDiscrete.tsum_mul_boltzmannExponent`

`β⟨E⟩` is the mean of `βE`.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.tsum_mul_boltzmannExponent {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι}
  {T : Temperature} (q : ι → ℝ) :
  ∑' (i : ι), q i * PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i =
    ↑(Temperature.β kB T) * ∑' (i : ι), q i * 𝓒.energy i
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`

### `PhyslibStatisticalMechanics.IsDiscrete.summable_mul_boltzmannExponent`

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.summable_mul_boltzmannExponent {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι}
  {T : Temperature} {q : ι → ℝ} (hq : Summable fun i => q i * 𝓒.energy i) :
  Summable fun i => q i * PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `hq : Summable fun i => q i * 𝓒.energy i`

### `PhyslibStatisticalMechanics.IsDiscrete.entropy_le`

**The canonical ensemble has the largest entropy** of all distributions with at most its mean
energy. The sum over states and the mean energies are taken to be finite.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.entropy_le {ι : Type} [MeasurableSpace ι] [Countable ι]
  [MeasurableSingletonClass ι] {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι} {T : Temperature}
  [Nonempty ι] (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒)
  (hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i))
  (hE : Summable fun i => CanonicalEnsemble.probability kB 𝓒 T i * 𝓒.energy i) {q : ι → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (hqE : Summable fun i => q i * 𝓒.energy i)
  (hm : ∑' (i : ι), q i * 𝓒.energy i ≤ CanonicalEnsemble.meanEnergy kB 𝓒 T) :
  kB.val * PhyslibStatisticalMechanics.entropy q ≤ CanonicalEnsemble.thermodynamicEntropy kB 𝓒 T
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `[Nonempty ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`
- `hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i)`
- `hE : Summable fun i => CanonicalEnsemble.probability kB 𝓒 T i * 𝓒.energy i`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqE : Summable fun i => q i * 𝓒.energy i`
- `hm : ∑' (i : ι), q i * 𝓒.energy i ≤ CanonicalEnsemble.meanEnergy kB 𝓒 T`

### `PhyslibStatisticalMechanics.IsDiscrete.eq_probability_of_entropy_ge`

**No other distribution** with at most this mean energy has as much entropy.

```lean
theorem PhyslibStatisticalMechanics.IsDiscrete.eq_probability_of_entropy_ge {ι : Type} [MeasurableSpace ι]
  [Countable ι] [MeasurableSingletonClass ι] {kB : BoltzmannConstant} {𝓒 : CanonicalEnsemble ι}
  {T : Temperature} [Nonempty ι] (h : PhyslibStatisticalMechanics.IsDiscrete 𝓒)
  (hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i))
  (hE : Summable fun i => CanonicalEnsemble.probability kB 𝓒 T i * 𝓒.energy i) {q : ι → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q) (hqE : Summable fun i => q i * 𝓒.energy i)
  (hm : ∑' (i : ι), q i * 𝓒.energy i ≤ CanonicalEnsemble.meanEnergy kB 𝓒 T)
  (hS :
    CanonicalEnsemble.thermodynamicEntropy kB 𝓒 T ≤
      kB.val * PhyslibStatisticalMechanics.entropy q) :
  q = CanonicalEnsemble.probability kB 𝓒 T
```

Hypotheses:

- `[Countable ι]`
- `[MeasurableSingletonClass ι]`
- `[Nonempty ι]`
- `h : PhyslibStatisticalMechanics.IsDiscrete 𝓒`
- `hZ : Summable fun i => Real.exp (-PhyslibStatisticalMechanics.boltzmannExponent kB 𝓒 T i)`
- `hE : Summable fun i => CanonicalEnsemble.probability kB 𝓒 T i * 𝓒.energy i`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqE : Summable fun i => q i * 𝓒.energy i`
- `hm : ∑' (i : ι), q i * 𝓒.energy i ≤ CanonicalEnsemble.meanEnergy kB 𝓒 T`
- `hS : CanonicalEnsemble.thermodynamicEntropy kB 𝓒 T ≤ kB.val * PhyslibStatisticalMechanics.entropy q`
