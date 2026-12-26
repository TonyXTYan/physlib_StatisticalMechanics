# One quantum oscillator and Planck's law

Module `PhyslibStatisticalMechanics.Ensembles.Photon`, source [`PhyslibStatisticalMechanics/Ensembles/Photon.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Photon.lean).

Take a single non-degenerate ladder of states `n : ℕ` with energy `E₀ + n ε`.
The spectrum and the canonical postulate are physical inputs. The geometric
series and its first moment give the partition function, probabilities and
mean energy of a Physlib canonical ensemble. The zero-point energy shifts
the mean energy but leaves the occupation probabilities unchanged.

For photons set `ε = h ν` and subtract the vacuum energy. The last result
uses the usual continuum mode density per volume and ordinary frequency,
including two polarisations. Counting cavity modes is a separate assumption.

### `PhyslibStatisticalMechanics.Photon.mode`

A single oscillator of gap `ε` and ground-state energy `E₀`, counted once
at each occupation number. The harmonic oscillator has `E₀ = ε/2`.

```lean
def PhyslibStatisticalMechanics.Photon.mode (E₀ ε : ℝ) : CanonicalEnsemble ℕ
```

Definition:

```lean
def mode (E₀ ε : ℝ) : CanonicalEnsemble ℕ where
  energy n := E₀ + n * ε
  dof := 0
  energy_measurable := measurable_of_countable _
  μ := Measure.count
```

### `PhyslibStatisticalMechanics.Photon.discrete`

The occupation numbers carry counting measure.

```lean
theorem PhyslibStatisticalMechanics.Photon.discrete (E₀ ε : ℝ) :
  PhyslibStatisticalMechanics.IsDiscrete (PhyslibStatisticalMechanics.Photon.mode E₀ ε)
```

### `PhyslibStatisticalMechanics.Photon.hasSum_weights`

Convergence and value of the canonical sum, including the ground-state factor.

```lean
theorem PhyslibStatisticalMechanics.Photon.hasSum_weights (kB : BoltzmannConstant) {T : Temperature}
  (E₀ : ℝ) {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) :
  HasSum
    (fun n =>
      Real.exp
        (-PhyslibStatisticalMechanics.boltzmannExponent kB
            (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T n))
    (Real.exp (-↑(Temperature.β kB T) * E₀) / (1 - Real.exp (-↑(Temperature.β kB T) * ε)))
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`

### `PhyslibStatisticalMechanics.Photon.partition_eq`

The oscillator partition function as a closed geometric sum.

```lean
theorem PhyslibStatisticalMechanics.Photon.partition_eq (kB : BoltzmannConstant) {T : Temperature} (E₀ : ℝ)
  {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) :
  CanonicalEnsemble.partitionFunction kB (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T =
    Real.exp (-↑(Temperature.β kB T) * E₀) / (1 - Real.exp (-↑(Temperature.β kB T) * ε))
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`

### `PhyslibStatisticalMechanics.Photon.isProb`

Positive temperature and gap suffice for normalisation of the infinite ladder.

```lean
theorem PhyslibStatisticalMechanics.Photon.isProb (kB : BoltzmannConstant) {T : Temperature} (E₀ : ℝ)
  {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) :
  PhyslibStatisticalMechanics.IsProb
    (CanonicalEnsemble.probability kB (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T)
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`

### `PhyslibStatisticalMechanics.Photon.probability_eq`

The geometric occupation law is independent of the ground-state energy.

```lean
theorem PhyslibStatisticalMechanics.Photon.probability_eq (kB : BoltzmannConstant) {T : Temperature}
  (E₀ : ℝ) {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) (n : ℕ) :
  CanonicalEnsemble.probability kB (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T n =
    (1 - Real.exp (-↑(Temperature.β kB T) * ε)) * Real.exp (-↑(Temperature.β kB T) * ε) ^ n
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`

### `PhyslibStatisticalMechanics.Photon.hasSum_occupation`

Planck occupation number. The first moment series converges, even with
arbitrarily large occupation numbers allowed.

```lean
theorem PhyslibStatisticalMechanics.Photon.hasSum_occupation (kB : BoltzmannConstant) {T : Temperature}
  (E₀ : ℝ) {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) :
  HasSum
    (fun n =>
      CanonicalEnsemble.probability kB (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T n * ↑n)
    (1 / (Real.exp (↑(Temperature.β kB T) * ε) - 1))
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`

### `PhyslibStatisticalMechanics.Photon.hasSum_energy`

The energy series converges to the ground energy plus the thermal contribution.

```lean
theorem PhyslibStatisticalMechanics.Photon.hasSum_energy (kB : BoltzmannConstant) {T : Temperature} (E₀ : ℝ)
  {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) :
  HasSum
    (fun n =>
      CanonicalEnsemble.probability kB (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T n *
        (PhyslibStatisticalMechanics.Photon.mode E₀ ε).energy n)
    (E₀ + ε / (Real.exp (↑(Temperature.β kB T) * ε) - 1))
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`

### `PhyslibStatisticalMechanics.Photon.freeEnergy_minimum`

The oscillator equilibrium is the unique free energy minimiser among
all trial laws with finite mean energy. The geometric series discharges both
summability requirements for the equilibrium distribution.

```lean
theorem PhyslibStatisticalMechanics.Photon.freeEnergy_minimum (kB : BoltzmannConstant) {T : Temperature}
  (E₀ : ℝ) {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) {q : ℕ → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q)
  (hqE : Summable fun n => q n * (PhyslibStatisticalMechanics.Photon.mode E₀ ε).energy n) :
  have F :=
    PhyslibStatisticalMechanics.freeEnergy kB T
      (PhyslibStatisticalMechanics.Photon.mode E₀ ε).energy;
  have p := CanonicalEnsemble.probability kB (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T;
  F p ≤ F q ∧ (F q = F p ↔ q = p)
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hqE : Summable fun n => q n * (PhyslibStatisticalMechanics.Photon.mode E₀ ε).energy n`

### `PhyslibStatisticalMechanics.Photon.meanEnergy_eq`

The mean energy includes the chosen ground-state energy.

```lean
theorem PhyslibStatisticalMechanics.Photon.meanEnergy_eq (kB : BoltzmannConstant) {T : Temperature} (E₀ : ℝ)
  {ε : ℝ} (hT : 0 < T.val) (hε : 0 < ε) :
  CanonicalEnsemble.meanEnergy kB (PhyslibStatisticalMechanics.Photon.mode E₀ ε) T =
    E₀ + ε / (Real.exp (↑(Temperature.β kB T) * ε) - 1)
```

Hypotheses:

- `hT : 0 < T.val`
- `hε : 0 < ε`

### `PhyslibStatisticalMechanics.Photon.planck`

Planck's mean thermal energy in a single photon mode of ordinary frequency
`ν`. Energies are measured from the vacuum.

```lean
theorem PhyslibStatisticalMechanics.Photon.planck (kB : BoltzmannConstant) {T : Temperature}
  (hT : 0 < T.val) {h ν : ℝ} (hh : 0 < h) (hν : 0 < ν) :
  CanonicalEnsemble.meanEnergy kB (PhyslibStatisticalMechanics.Photon.mode 0 (h * ν)) T =
    h * ν / (Real.exp (h * ν / (kB.val * T.toReal)) - 1)
```

Hypotheses:

- `hT : 0 < T.val`
- `hh : 0 < h`
- `hν : 0 < ν`

### `PhyslibStatisticalMechanics.Photon.planck_spectrum`

Planck's spectral energy density per unit ordinary frequency, assuming
the free-space mode density `8πν²/c³` for two polarisations.

```lean
theorem PhyslibStatisticalMechanics.Photon.planck_spectrum (kB : BoltzmannConstant) {T : Temperature}
  (hT : 0 < T.val) {h ν c : ℝ} (hh : 0 < h) (hν : 0 < ν) (hc : 0 < c) :
  8 * Real.pi * ν ^ 2 / c ^ 3 *
      CanonicalEnsemble.meanEnergy kB (PhyslibStatisticalMechanics.Photon.mode 0 (h * ν)) T =
    8 * Real.pi * h * ν ^ 3 / c ^ 3 / (Real.exp (h * ν / (kB.val * T.toReal)) - 1)
```

Hypotheses:

- `hT : 0 < T.val`
- `hh : 0 < h`
- `hν : 0 < ν`
- `hc : 0 < c`
