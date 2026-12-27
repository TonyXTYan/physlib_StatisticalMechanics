# A single radiation mode in the discrete Gibbs ensemble

Module `PhyslibStatisticalMechanics.Ensembles.PhotonMode`, source [`PhyslibStatisticalMechanics/Ensembles/PhotonMode.lean`](../../../PhyslibStatisticalMechanics/Ensembles/PhotonMode.lean).

Physlib models one mode of ordinary frequency ν by a quantised oscillator.
Its states are occupation numbers n = 0, 1, …, counted once each. The energy
is measured from the vacuum, with spacing hν = ℏω for angular frequency ω = 2πν.

Physlib's two convergent series give normalisation and finite mean energy.
Identifying the oscillator with the zero-ground-energy ladder lets us apply
the free energy principle for that ladder. The relation to spectral radiance uses Physlib's
existing blackbody formula. No density of modes or continuum limit is derived here.

### `PhyslibStatisticalMechanics.PhotonMode.gap`

Energy of one photon at ordinary frequency ν.

```lean
def PhyslibStatisticalMechanics.PhotonMode.gap (ν : Frequency) : ℝ
```

Definition:

```lean
noncomputable def gap (ν : Frequency) : ℝ := (h : ℝ) * (ν.val : ℝ)
```

### `PhyslibStatisticalMechanics.PhotonMode.gap_eq_hbar_mul`

Change from ordinary to angular frequency.

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.gap_eq_hbar_mul (ν : Frequency) :
  PhyslibStatisticalMechanics.PhotonMode.gap ν = ↑Constants.ℏ * (2 * Real.pi * ↑ν.val)
```

### `PhyslibStatisticalMechanics.PhotonMode.oscillator_eq_mode`

Physlib's quantised oscillator is the ladder with its vacuum energy subtracted.

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.oscillator_eq_mode (ε : ℝ) :
  BlackBody.quantizedOscillator ε = PhyslibStatisticalMechanics.Photon.mode 0 ε
```

### `PhyslibStatisticalMechanics.PhotonMode.discrete`

Occupation numbers carry counting measure, with no continuous degrees of freedom.

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.discrete (ν : Frequency) :
  PhyslibStatisticalMechanics.IsDiscrete
    (BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν))
```

### `PhyslibStatisticalMechanics.PhotonMode.hasSum_weights`

At positive frequency and temperature the partition sum converges to
1/(1 − exp(−βhν)).

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.hasSum_weights (kB : BoltzmannConstant) {ν : Frequency}
  {T : Temperature} (hν : 0 < ν.val) (hT : 0 < T.val) :
  HasSum
    (fun n =>
      Real.exp
        (-PhyslibStatisticalMechanics.boltzmannExponent kB
            (BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν)) T n))
    (1 - Real.exp (-(↑(Temperature.β kB T) * PhyslibStatisticalMechanics.PhotonMode.gap ν)))⁻¹
```

Hypotheses:

- `hν : 0 < ν.val`
- `hT : 0 < T.val`

### `PhyslibStatisticalMechanics.PhotonMode.partitionFunction_eq`

Physlib's mode partition function is the geometric sum.

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.partitionFunction_eq (kB : BoltzmannConstant) {ν : Frequency}
  {T : Temperature} (hν : 0 < ν.val) (hT : 0 < T.val) :
  CanonicalEnsemble.partitionFunction kB
      (BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν)) T =
    (1 - Real.exp (-(↑(Temperature.β kB T) * PhyslibStatisticalMechanics.PhotonMode.gap ν)))⁻¹
```

Hypotheses:

- `hν : 0 < ν.val`
- `hT : 0 < T.val`

### `PhyslibStatisticalMechanics.PhotonMode.admissible`

The Gibbs weights are normalised and have finite mean energy. In particular
the class of competitors in the free energy theorem is inhabited.

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.admissible (kB : BoltzmannConstant) {ν : Frequency}
  {T : Temperature} (hν : 0 < ν.val) (hT : 0 < T.val) :
  have C := BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν);
  PhyslibStatisticalMechanics.IsProb (CanonicalEnsemble.probability kB C T) ∧
    Summable fun n => CanonicalEnsemble.probability kB C T n * C.energy n
```

Hypotheses:

- `hν : 0 < ν.val`
- `hT : 0 < T.val`

### `PhyslibStatisticalMechanics.PhotonMode.minimum`

The mode's Gibbs law minimises free energy at positive ν and T, uniquely
among distributions on occupation numbers with finite mean energy.

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.minimum (kB : BoltzmannConstant) {ν : Frequency}
  {T : Temperature} (hν : 0 < ν.val) (hT : 0 < T.val) {q : ℕ → ℝ}
  (hq : PhyslibStatisticalMechanics.IsProb q)
  (hE :
    Summable fun n =>
      q n *
        (BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν)).energy n) :
  have C := BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν);
  have F := PhyslibStatisticalMechanics.freeEnergy kB T C.energy;
  F (CanonicalEnsemble.probability kB C T) ≤ F q ∧
    (F q = F (CanonicalEnsemble.probability kB C T) ↔ q = CanonicalEnsemble.probability kB C T)
```

Hypotheses:

- `hν : 0 < ν.val`
- `hT : 0 < T.val`
- `hq : PhyslibStatisticalMechanics.IsProb q`
- `hE : Summable fun n => q n * (BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν)).energy n`

### `PhyslibStatisticalMechanics.PhotonMode.spectralRadiance_eq_sum`

Physlib's Planck radiance equals 2ν²/c² times the mean energy of the
free energy minimiser, written as a sum over occupation numbers.

```lean
theorem PhyslibStatisticalMechanics.PhotonMode.spectralRadiance_eq_sum (kB : BoltzmannConstant)
  {ν : Frequency} (B : BlackBody) (c : SpeedOfLight) (hν : 0 < ν.val) (hT : 0 < B.T.val) :
  have C := BlackBody.quantizedOscillator (PhyslibStatisticalMechanics.PhotonMode.gap ν);
  B.spectralRadiance c kB ν =
    2 * ↑ν.val ^ 2 / c.val ^ 2 * ∑' (n : ℕ), CanonicalEnsemble.probability kB C B.T n * C.energy n
```

Hypotheses:

- `hν : 0 < ν.val`
- `hT : 0 < B.T.val`
