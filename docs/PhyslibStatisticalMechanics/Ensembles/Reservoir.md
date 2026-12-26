# The canonical distribution from a growing oscillator reservoir

Module `PhyslibStatisticalMechanics.Ensembles.Reservoir`, source [`PhyslibStatisticalMechanics/Ensembles/Reservoir.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Reservoir.lean).

A fixed, finite system has microstates `i` with energies `E i` in nonnegative integer
quanta. Couple it to `n * l + 1` Einstein modes with the same quantum. Assume additive
energies and equal weights on the joint shell of `q * l` quanta.

A system state occurs once for each compatible reservoir occupation vector. The
ratios of these counts to the count for a reservoir with all the energy converge
to the Boltzmann factors as `l` grows. Normalising gives exactly the canonical
distribution in the limit, with the temperature calculated from the bath entropy.
Neither an exponential density of states nor a Taylor approximation is needed.
No rate of convergence or dynamics of reaching the uniform law is asserted.

### `PhyslibStatisticalMechanics.Einstein.compatible`

The reservoir occupations compatible with a system energy of `e` quanta.
Inaccessible energies have no states, even though natural subtraction truncates.

```lean
def PhyslibStatisticalMechanics.Einstein.compatible (n q e : ℕ) : Finset (Fin (n + 1) →₀ ℕ)
```

Definition:

```lean
def compatible (n q e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  if e ≤ q then shell n (q - e) else ∅
```

### `PhyslibStatisticalMechanics.Einstein.relativeCount`

The number of compatible reservoir states relative to the count at zero
system energy. This normalisation does not require a zero-energy system state.

```lean
def PhyslibStatisticalMechanics.Einstein.relativeCount (n q e : ℕ) : ℝ
```

Definition:

```lean
def relativeCount (n q e : ℕ) : ℝ :=
  ((compatible n q e).card : ℝ) / multiplicity n q
```

### `PhyslibStatisticalMechanics.Einstein.relativeCount_zero`

A state of zero energy leaves the full reservoir shell accessible.

```lean
theorem PhyslibStatisticalMechanics.Einstein.relativeCount_zero (n q : ℕ) :
  PhyslibStatisticalMechanics.Einstein.relativeCount n q 0 = 1
```

### `PhyslibStatisticalMechanics.Einstein.relativeCount_succ`

Each extra quantum taken from the reservoir gives this factor in the count.

```lean
theorem PhyslibStatisticalMechanics.Einstein.relativeCount_succ (n : ℕ) {e q : ℕ} (he : e < q) :
  PhyslibStatisticalMechanics.Einstein.relativeCount n q (e + 1) =
    PhyslibStatisticalMechanics.Einstein.relativeCount n q e * ↑(q - e) / (↑n + ↑(q - e))
```

Hypotheses:

- `he : e < q`

### `PhyslibStatisticalMechanics.Einstein.relativeCount_limit`

The relative number of reservoir states converges to a Boltzmann factor.
The energy `e` transferred to the system stays fixed while the bath grows.

```lean
theorem PhyslibStatisticalMechanics.Einstein.relativeCount_limit {n q : ℕ} (hn : 0 < n) (hq : 0 < q)
  (e : ℕ) :
  Filter.Tendsto (fun l => PhyslibStatisticalMechanics.Einstein.relativeCount (n * l) (q * l) e)
    Filter.atTop (nhds (Real.exp (-(PhyslibStatisticalMechanics.Einstein.beta ↑n ↑q * ↑e))))
```

Hypotheses:

- `hn : 0 < n`
- `hq : 0 < q`

### `PhyslibStatisticalMechanics.Einstein.jointShell`

The finite set of joint microstates on the energy shell.

```lean
def PhyslibStatisticalMechanics.Einstein.jointShell {S : Type} [Fintype S] (E : S → ℕ) (n q : ℕ) :
  Finset ((_ : S) × (Fin (n + 1) →₀ ℕ))
```

Definition:

```lean
def jointShell (E : S → ℕ) (n q : ℕ) : Finset (Σ _ : S, Fin (n + 1) →₀ ℕ) :=
  Finset.univ.sigma fun i => compatible n q (E i)
```

### `PhyslibStatisticalMechanics.Einstein.mem_jointShell`

Joint membership is exactly conservation of energy.

```lean
theorem PhyslibStatisticalMechanics.Einstein.mem_jointShell {S : Type} [Fintype S] (E : S → ℕ) (n q : ℕ)
  (i : S) (v : Fin (n + 1) →₀ ℕ) :
  ⟨i, v⟩ ∈ PhyslibStatisticalMechanics.Einstein.jointShell E n q ↔ E i + ∑ j, v j = q
```

### `PhyslibStatisticalMechanics.Einstein.marginal`

Probability of `i` under the uniform joint law. When the joint shell is empty
the formula returns zero for every state.

```lean
def PhyslibStatisticalMechanics.Einstein.marginal {S : Type} [Fintype S] (E : S → ℕ) (n q : ℕ) (i : S) :
  ℝ
```

Definition:

```lean
def marginal (E : S → ℕ) (n q : ℕ) (i : S) : ℝ := by
  classical
  exact ((jointShell E n q).filter fun p => p.1 = i).card / ((jointShell E n q).card : ℝ)
```

### `PhyslibStatisticalMechanics.Einstein.marginal_eq`

Each state is weighted by the number of compatible reservoir occupations.

```lean
theorem PhyslibStatisticalMechanics.Einstein.marginal_eq {S : Type} [Fintype S] (E : S → ℕ) (n q : ℕ)
  (i : S) :
  PhyslibStatisticalMechanics.Einstein.marginal E n q i =
    PhyslibStatisticalMechanics.Einstein.relativeCount n q (E i) /
      ∑ j, PhyslibStatisticalMechanics.Einstein.relativeCount n q (E j)
```

### `PhyslibStatisticalMechanics.Einstein.isProb_marginal`

The marginal is a probability law whenever some state is accessible.

```lean
theorem PhyslibStatisticalMechanics.Einstein.isProb_marginal {S : Type} [Fintype S] (E : S → ℕ) (n q : ℕ)
  (accessible : ∃ i, E i ≤ q) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Einstein.marginal E n q)
```

Hypotheses:

- `accessible : ∃ i, E i ≤ q`

### `PhyslibStatisticalMechanics.Einstein.eventually_isProb_marginal`

Any nonempty small system yields a well-defined law once the bath is large enough.

```lean
theorem PhyslibStatisticalMechanics.Einstein.eventually_isProb_marginal {S : Type} [Fintype S] [Nonempty S]
  (E : S → ℕ) (n : ℕ) {q : ℕ} (hq : 0 < q) :
  ∀ᶠ (l : ℕ) in Filter.atTop,
    PhyslibStatisticalMechanics.IsProb
      (PhyslibStatisticalMechanics.Einstein.marginal E (n * l) (q * l))
```

Hypotheses:

- `[Nonempty S]`
- `hq : 0 < q`

### `PhyslibStatisticalMechanics.Einstein.marginal_limit`

The microcanonical marginal of a fixed finite system converges pointwise to
the canonical distribution as the mode count and total energy grow together.

```lean
theorem PhyslibStatisticalMechanics.Einstein.marginal_limit {S : Type} [Fintype S] (E : S → ℕ) {n q : ℕ}
  (hn : 0 < n) (hq : 0 < q) (i : S) :
  Filter.Tendsto (fun l => PhyslibStatisticalMechanics.Einstein.marginal E (n * l) (q * l) i)
    Filter.atTop
    (nhds
      (PhyslibStatisticalMechanics.gibbs
        (fun j => PhyslibStatisticalMechanics.Einstein.beta ↑n ↑q * ↑(E j)) i))
```

Hypotheses:

- `hn : 0 < n`
- `hq : 0 < q`

### `PhyslibStatisticalMechanics.Einstein.smallSystem`

A finite system with `E` measured in quanta, counted once per state.

```lean
def PhyslibStatisticalMechanics.Einstein.smallSystem {S : Type} [Fintype S] [MeasurableSpace S]
  [MeasurableSingletonClass S] (E : S → ℕ) : CanonicalEnsemble S
```

Definition:

```lean
def smallSystem (E : S → ℕ) : CanonicalEnsemble S where
  energy i := (E i : ℝ)
  dof := 0
  energy_measurable := measurable_of_countable _
  μ := MeasureTheory.Measure.count
```

### `PhyslibStatisticalMechanics.Einstein.marginal_limit_canonical`

The same limit in Physlib, at the temperature computed from the derivative
of the oscillator reservoir's bulk entropy.

```lean
theorem PhyslibStatisticalMechanics.Einstein.marginal_limit_canonical {S : Type} [Fintype S]
  [MeasurableSpace S] [MeasurableSingletonClass S] (kB : BoltzmannConstant) (E : S → ℕ) {n q : ℕ}
  (hn : 0 < n) (hq : 0 < q) (i : S) :
  Filter.Tendsto (fun l => PhyslibStatisticalMechanics.Einstein.marginal E (n * l) (q * l) i)
    Filter.atTop
    (nhds
      (CanonicalEnsemble.probability kB (PhyslibStatisticalMechanics.Einstein.smallSystem E)
        (PhyslibStatisticalMechanics.Einstein.temperature kB ↑n ↑q) i))
```

Hypotheses:

- `[MeasurableSingletonClass S]`
- `hn : 0 < n`
- `hq : 0 < q`
