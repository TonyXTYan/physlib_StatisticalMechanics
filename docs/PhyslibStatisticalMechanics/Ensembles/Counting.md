# Counting states of an Einstein solid

Module `PhyslibStatisticalMechanics.Ensembles.Counting`, source [`PhyslibStatisticalMechanics/Ensembles/Counting.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Counting.lean).

The modes are distinguishable and share a common energy quantum. We measure energies
in quanta above the ground state, entropies in units of the Boltzmann constant.
For `n + 1` modes with `q` quanta, stars and bars gives `(n + q).choose q` states.
The offset by one makes the discrete entropy slope particularly simple.

Assume equal probabilities on this shell. Its entropy is the logarithm of its size.
Scaling to `n * L + 1` modes and `q * L` quanta, Stirling's formula gives the limit
of entropy divided by `L`. No continuity in the energy of a finite solid is assumed.

### `PhyslibStatisticalMechanics.Einstein.shell`

Occupation numbers for `n + 1` modes, with total excitation `q`.

```lean
def PhyslibStatisticalMechanics.Einstein.shell (n q : ℕ) : Finset (Fin (n + 1) →₀ ℕ)
```

Definition:

```lean
def shell (n q : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  Finset.univ.finsuppAntidiag q
```

### `PhyslibStatisticalMechanics.Einstein.multiplicity`

Number of microstates in the shell.

```lean
def PhyslibStatisticalMechanics.Einstein.multiplicity (n q : ℕ) : ℕ
```

Definition:

```lean
def multiplicity (n q : ℕ) : ℕ := (shell n q).card
```

### `PhyslibStatisticalMechanics.Einstein.multiplicity_eq`

Stars and bars for the oscillator occupations.

```lean
theorem PhyslibStatisticalMechanics.Einstein.multiplicity_eq (n q : ℕ) :
  PhyslibStatisticalMechanics.Einstein.multiplicity n q = (n + q).choose q
```

### `PhyslibStatisticalMechanics.Einstein.multiplicity_pos`

Every shell has a state, including the shell with zero excitations.

```lean
theorem PhyslibStatisticalMechanics.Einstein.multiplicity_pos (n q : ℕ) :
  0 < PhyslibStatisticalMechanics.Einstein.multiplicity n q
```

### `PhyslibStatisticalMechanics.Einstein.multiplicity_succ`

The shell gains states according to this exact recurrence.

```lean
theorem PhyslibStatisticalMechanics.Einstein.multiplicity_succ (n q : ℕ) :
  (n + q + 1) * PhyslibStatisticalMechanics.Einstein.multiplicity n q =
    PhyslibStatisticalMechanics.Einstein.multiplicity n (q + 1) * (q + 1)
```

### `PhyslibStatisticalMechanics.Einstein.uniform`

The microcanonical postulate assigns equal probability to each microstate.

```lean
def PhyslibStatisticalMechanics.Einstein.uniform (n q : ℕ) :
  ↥(PhyslibStatisticalMechanics.Einstein.shell n q) → ℝ
```

Definition:

```lean
def uniform (n q : ℕ) : ↥(shell n q) → ℝ := gibbs (fun _ => 0)
```

### `PhyslibStatisticalMechanics.Einstein.uniform_apply`

There is one share of the total probability per occupation vector.

```lean
theorem PhyslibStatisticalMechanics.Einstein.uniform_apply (n q : ℕ)
  (s : ↥(PhyslibStatisticalMechanics.Einstein.shell n q)) :
  PhyslibStatisticalMechanics.Einstein.uniform n q s =
    1 / ↑(PhyslibStatisticalMechanics.Einstein.multiplicity n q)
```

### `PhyslibStatisticalMechanics.Einstein.isProb_uniform`

Equal weights on an oscillator shell form a probability law.

```lean
theorem PhyslibStatisticalMechanics.Einstein.isProb_uniform (n q : ℕ) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.Einstein.uniform n q)
```

### `PhyslibStatisticalMechanics.Einstein.entropy_uniform`

Boltzmann's shell entropy formula, in units of the Boltzmann constant.

```lean
theorem PhyslibStatisticalMechanics.Einstein.entropy_uniform (n q : ℕ) :
  PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.Einstein.uniform n q) =
    Real.log ↑(PhyslibStatisticalMechanics.Einstein.multiplicity n q)
```

### `PhyslibStatisticalMechanics.Einstein.beta`

Inverse temperature in reciprocal quantum units, for positive mode and energy densities.

```lean
def PhyslibStatisticalMechanics.Einstein.beta (n u : ℝ) : ℝ
```

Definition:

```lean
def beta (n u : ℝ) : ℝ := log ((n + u) / u)
```

### `PhyslibStatisticalMechanics.Einstein.entropy_difference`

Removing one quantum from the solid costs exactly this much entropy.

```lean
theorem PhyslibStatisticalMechanics.Einstein.entropy_difference (n q : ℕ) :
  PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.Einstein.uniform n (q + 1)) -
      PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.Einstein.uniform n q) =
    PhyslibStatisticalMechanics.Einstein.beta (↑n) (↑q + 1)
```

### `PhyslibStatisticalMechanics.Einstein.bulkEntropy`

Smooth entropy per unit of scaling, in units of the Boltzmann constant.

```lean
def PhyslibStatisticalMechanics.Einstein.bulkEntropy (n u : ℝ) : ℝ
```

Definition:

```lean
def bulkEntropy (n u : ℝ) : ℝ :=
  (n + u) * log (n + u) - n * log n - u * log u
```

### `PhyslibStatisticalMechanics.Einstein.factorial_limit`

Stirling asymptotics for the logarithm of `(a * l)!` per unit of scaling.

```lean
theorem PhyslibStatisticalMechanics.Einstein.factorial_limit {a : ℕ} (ha : 0 < a) :
  Filter.Tendsto (fun l => Real.log ↑(a * l).factorial / ↑l - ↑a * (Real.log ↑l - 1)) Filter.atTop
    (nhds (↑a * Real.log ↑a))
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.Einstein.entropy_limit`

Entropy per unit of scaling converges to `bulkEntropy` for fixed positive
`n` and `q`. The state has `n * l + 1` modes and `q * l` quanta.

```lean
theorem PhyslibStatisticalMechanics.Einstein.entropy_limit {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
  Filter.Tendsto
    (fun l =>
      PhyslibStatisticalMechanics.entropy
          (PhyslibStatisticalMechanics.Einstein.uniform (n * l) (q * l)) /
        ↑l)
    Filter.atTop (nhds (PhyslibStatisticalMechanics.Einstein.bulkEntropy ↑n ↑q))
```

Hypotheses:

- `hn : 0 < n`
- `hq : 0 < q`
