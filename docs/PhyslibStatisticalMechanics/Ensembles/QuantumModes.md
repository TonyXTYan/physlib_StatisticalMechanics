# One orbital in a particle reservoir

Module `PhyslibStatisticalMechanics.Ensembles.QuantumModes`, source [`PhyslibStatisticalMechanics/Ensembles/QuantumModes.lean`](../../../PhyslibStatisticalMechanics/Ensembles/QuantumModes.lean).

For a non-degenerate orbital of energy `ε`, the cost of one particle is
`x = β(ε - μ)` in thermal units. The physical inputs are additive energies and
the allowed occupations, all natural numbers for bosons and zero or one for
fermions. The grand canonical postulate gives the two distributions. For
positive temperature the Bose sum converges exactly when `μ < ε`. There is
no such restriction on fermions. The variance sums below are centred on
the proved means and include all allowed occupations.

### `PhyslibStatisticalMechanics.QuantumModes.grand_eq`

Grand canonical weights for additive energies depend only on the
occupation and reduced one-particle cost.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.grand_eq.{u_1} {S : Type u_1} (N : S → ℕ) (β ε μ : ℝ) :
  PhyslibStatisticalMechanics.GrandCanonical.probability (fun s => ↑(N s) * ε) N β μ =
    PhyslibStatisticalMechanics.gibbs fun s => ↑(N s) * (β * (ε - μ))
```

### `PhyslibStatisticalMechanics.QuantumModes.boseLaw`

Gibbs weights of an unrestricted mode, physically meaningful for `x > 0`.

```lean
def PhyslibStatisticalMechanics.QuantumModes.boseLaw (x : ℝ) : ℕ → ℝ
```

Definition:

```lean
def boseLaw (x : ℝ) : ℕ → ℝ := gibbs (fun n => n * x)
```

### `PhyslibStatisticalMechanics.QuantumModes.fermiLaw`

Gibbs weights of a Pauli-limited mode. The occupied state is `true`.

```lean
def PhyslibStatisticalMechanics.QuantumModes.fermiLaw (x : ℝ) : Bool → ℝ
```

Definition:

```lean
def fermiLaw (x : ℝ) : Bool → ℝ := gibbs (fun b => b.toNat * x)
```

### `PhyslibStatisticalMechanics.QuantumModes.bose`

Bose–Einstein mean occupation for `x > 0`.

```lean
def PhyslibStatisticalMechanics.QuantumModes.bose (x : ℝ) : ℝ
```

Definition:

```lean
def bose (x : ℝ) : ℝ := 1 / (exp x - 1)
```

### `PhyslibStatisticalMechanics.QuantumModes.fermi`

Fermi–Dirac mean occupation.

```lean
def PhyslibStatisticalMechanics.QuantumModes.fermi (x : ℝ) : ℝ
```

Definition:

```lean
def fermi (x : ℝ) : ℝ := 1 / (exp x + 1)
```

### `PhyslibStatisticalMechanics.QuantumModes.bose_summable_iff`

The unrestricted partition sum converges exactly at positive cost.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.bose_summable_iff (x : ℝ) :
  (Summable fun n => Real.exp (-(↑n * x))) ↔ 0 < x
```

### `PhyslibStatisticalMechanics.QuantumModes.bose_grand_summable_iff`

With positive inverse temperature, the chemical potential must lie
strictly below the orbital energy for the Bose sum to converge.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.bose_grand_summable_iff {β : ℝ} (hβ : 0 < β) (ε μ : ℝ) :
  (Summable fun n =>
      Real.exp (-PhyslibStatisticalMechanics.GrandCanonical.exponent (fun j => ↑j * ε) id β μ n)) ↔
    μ < ε
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.QuantumModes.bose_isProb`

The geometric law is normalised.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.bose_isProb {x : ℝ} (hx : 0 < x) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.QuantumModes.boseLaw x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibStatisticalMechanics.QuantumModes.bose_probability`

The probability of precisely `n` bosons in one orbital.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.bose_probability {x : ℝ} (hx : 0 < x) (n : ℕ) :
  PhyslibStatisticalMechanics.QuantumModes.boseLaw x n = (1 - Real.exp (-x)) * Real.exp (-x) ^ n
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibStatisticalMechanics.QuantumModes.bose_mean`

The grand canonical Bose mean, including convergence of the first moment.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.bose_mean {x : ℝ} (hx : 0 < x) :
  HasSum (fun n => PhyslibStatisticalMechanics.QuantumModes.boseLaw x n * ↑n)
    (PhyslibStatisticalMechanics.QuantumModes.bose x)
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibStatisticalMechanics.QuantumModes.bose_variance`

Bose fluctuations exceed the Poisson variance by the square of the mean.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.bose_variance {x : ℝ} (hx : 0 < x) :
  HasSum
    (fun n =>
      PhyslibStatisticalMechanics.QuantumModes.boseLaw x n *
        (↑n - PhyslibStatisticalMechanics.QuantumModes.bose x) ^ 2)
    (PhyslibStatisticalMechanics.QuantumModes.bose x *
      (1 + PhyslibStatisticalMechanics.QuantumModes.bose x))
```

Hypotheses:

- `hx : 0 < x`

### `PhyslibStatisticalMechanics.QuantumModes.fermi_isProb`

The two allowed Fermi occupations exhaust the probability.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.fermi_isProb (x : ℝ) :
  PhyslibStatisticalMechanics.IsProb (PhyslibStatisticalMechanics.QuantumModes.fermiLaw x)
```

### `PhyslibStatisticalMechanics.QuantumModes.fermi_probability`

The probability of finding a fermion is the Fermi–Dirac function.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.fermi_probability (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumModes.fermiLaw x true =
    PhyslibStatisticalMechanics.QuantumModes.fermi x
```

### `PhyslibStatisticalMechanics.QuantumModes.fermi_mean`

The Fermi mean is the probability of the occupied state.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.fermi_mean (x : ℝ) :
  HasSum (fun b => PhyslibStatisticalMechanics.QuantumModes.fermiLaw x b * ↑b.toNat)
    (PhyslibStatisticalMechanics.QuantumModes.fermi x)
```

### `PhyslibStatisticalMechanics.QuantumModes.fermi_variance`

Fermi fluctuations fall short of the Poisson variance by the square of the mean.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.fermi_variance (x : ℝ) :
  HasSum
    (fun b =>
      PhyslibStatisticalMechanics.QuantumModes.fermiLaw x b *
        (↑b.toNat - PhyslibStatisticalMechanics.QuantumModes.fermi x) ^ 2)
    (PhyslibStatisticalMechanics.QuantumModes.fermi x *
      (1 - PhyslibStatisticalMechanics.QuantumModes.fermi x))
```

### `PhyslibStatisticalMechanics.QuantumModes.tendsto_bose_dilute`

Classical dilute limit of the Bose mean relative to the Boltzmann weight.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.tendsto_bose_dilute :
  Filter.Tendsto (fun x => PhyslibStatisticalMechanics.QuantumModes.bose x / Real.exp (-x))
    Filter.atTop (nhds 1)
```

### `PhyslibStatisticalMechanics.QuantumModes.tendsto_fermi_dilute`

Classical dilute limit of the Fermi mean relative to the Boltzmann weight.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.tendsto_fermi_dilute :
  Filter.Tendsto (fun x => PhyslibStatisticalMechanics.QuantumModes.fermi x / Real.exp (-x))
    Filter.atTop (nhds 1)
```

### `PhyslibStatisticalMechanics.QuantumModes.photon_energy`

Photons have zero chemical potential. With vacuum energy removed,
the mean energy of a mode is its photon energy times the Bose mean.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.photon_energy (kB : BoltzmannConstant) {T : Temperature}
  (hT : 0 < T.val) {h ν : ℝ} (hh : 0 < h) (hν : 0 < ν) :
  CanonicalEnsemble.meanEnergy kB (PhyslibStatisticalMechanics.Photon.mode 0 (h * ν)) T =
    h * ν * PhyslibStatisticalMechanics.QuantumModes.bose (h * ν / (kB.val * T.toReal))
```

Hypotheses:

- `hT : 0 < T.val`
- `hh : 0 < h`
- `hν : 0 < ν`

### `PhyslibStatisticalMechanics.QuantumModes.tendsto_rayleighJeans`

Rayleigh–Jeans limit. The thermal energy per photon mode, expressed
in units of `k_B T`, tends to one as `h ν / (k_B T)` falls to zero.

```lean
theorem PhyslibStatisticalMechanics.QuantumModes.tendsto_rayleighJeans :
  Filter.Tendsto (fun x => x * PhyslibStatisticalMechanics.QuantumModes.bose x)
    (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)
```
