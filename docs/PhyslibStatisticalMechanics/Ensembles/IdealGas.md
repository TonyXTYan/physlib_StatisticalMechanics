# Classical monatomic ideal gas

Module `PhyslibStatisticalMechanics.Ensembles.IdealGas`, source [`PhyslibStatisticalMechanics/Ensembles/IdealGas.lean`](../../../PhyslibStatisticalMechanics/Ensembles/IdealGas.lean).

Physlib evaluates the phase-space integral for labelled particles of unit mass in
a cube. Using inverse temperature `1/(m k_B T)` in that integral gives the weight
for kinetic energy `p²/(2m)`. We assume classical indistinguishability (divide by
`N!`) and a phase-space cell of volume `h³` per particle. The resulting
dimensionless partition function fixes the additive constant in the entropy.

Pressure and entropy are defined by derivatives of the Helmholtz free energy.
Stirling's formula gives the Sackur–Tetrode entropy per particle in the limit
of fixed positive volume per particle and fixed positive temperature.

### `PhyslibStatisticalMechanics.IdealGas.partition`

The canonical phase-space integral with the Gibbs and cell-volume factors.

```lean
def PhyslibStatisticalMechanics.IdealGas.partition (kB : BoltzmannConstant) (N : ℕ) (m h V T : ℝ) : ℝ
```

Definition:

```lean
def partition (m h V T : ℝ) : ℝ :=
  _root_.IdealGas.partitionZ (N, V) (1 / (m * kB * T)) /
    ((N.factorial : ℝ) * h ^ (3 * N))
```

### `PhyslibStatisticalMechanics.IdealGas.partition_eq`

The dimensionless partition function in terms of mass, volume and temperature.

```lean
theorem PhyslibStatisticalMechanics.IdealGas.partition_eq (kB : BoltzmannConstant) (N : ℕ) {m V T : ℝ}
  (hm : 0 < m) (hV : 0 < V) (hT : 0 < T) (h : ℝ) :
  PhyslibStatisticalMechanics.IdealGas.partition kB N m h V T =
    V ^ N * (2 * Real.pi * m * kB.val * T) ^ (3 * ↑N / 2) / (↑N.factorial * h ^ (3 * N))
```

Hypotheses:

- `hm : 0 < m`
- `hV : 0 < V`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.IdealGas.partition_pos`

The phase-space integral is finite and the partition function is positive.

```lean
theorem PhyslibStatisticalMechanics.IdealGas.partition_pos (kB : BoltzmannConstant) (N : ℕ) {m h V T : ℝ}
  (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
  0 < PhyslibStatisticalMechanics.IdealGas.partition kB N m h V T
```

Hypotheses:

- `hm : 0 < m`
- `hh : 0 < h`
- `hV : 0 < V`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.IdealGas.log_partition`

Separating the temperature and volume dependence of the log partition function.

```lean
theorem PhyslibStatisticalMechanics.IdealGas.log_partition (kB : BoltzmannConstant) (N : ℕ) {m h V T : ℝ}
  (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
  Real.log (PhyslibStatisticalMechanics.IdealGas.partition kB N m h V T) =
    ↑N *
        (Real.log V + 3 / 2 * (Real.log (2 * Real.pi * m * kB.val) + Real.log T) - 3 * Real.log h) -
      Real.log ↑N.factorial
```

Hypotheses:

- `hm : 0 < m`
- `hh : 0 < h`
- `hV : 0 < V`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.IdealGas.freeEnergy`

Helmholtz free energy from the dimensionless partition function.

```lean
def PhyslibStatisticalMechanics.IdealGas.freeEnergy (kB : BoltzmannConstant) (N : ℕ) (m h V T : ℝ) : ℝ
```

Definition:

```lean
def freeEnergy (m h V T : ℝ) : ℝ := -↑kB * T * log (partition kB N m h V T)
```

### `PhyslibStatisticalMechanics.IdealGas.pressure`

Pressure at fixed temperature and particle number.

```lean
def PhyslibStatisticalMechanics.IdealGas.pressure (kB : BoltzmannConstant) (N : ℕ) (m h V T : ℝ) : ℝ
```

Definition:

```lean
def pressure (m h V T : ℝ) : ℝ := -deriv (fun v => freeEnergy kB N m h v T) V
```

### `PhyslibStatisticalMechanics.IdealGas.entropy`

Entropy at fixed volume and particle number.

```lean
def PhyslibStatisticalMechanics.IdealGas.entropy (kB : BoltzmannConstant) (N : ℕ) (m h V T : ℝ) : ℝ
```

Definition:

```lean
def entropy (m h V T : ℝ) : ℝ := -deriv (freeEnergy kB N m h V) T
```

### `PhyslibStatisticalMechanics.IdealGas.pressure_mul_volume`

The ideal gas law from the volume derivative, with the Gibbs factor included.

```lean
theorem PhyslibStatisticalMechanics.IdealGas.pressure_mul_volume (kB : BoltzmannConstant) (N : ℕ)
  {m h V T : ℝ} (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
  PhyslibStatisticalMechanics.IdealGas.pressure kB N m h V T * V = ↑N * kB.val * T
```

Hypotheses:

- `hm : 0 < m`
- `hh : 0 < h`
- `hV : 0 < V`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.IdealGas.entropy_eq`

The exact entropy retains `log(N!)` at every finite particle number.

```lean
theorem PhyslibStatisticalMechanics.IdealGas.entropy_eq (kB : BoltzmannConstant) (N : ℕ) {m h V T : ℝ}
  (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
  PhyslibStatisticalMechanics.IdealGas.entropy kB N m h V T =
    kB.val * (Real.log (PhyslibStatisticalMechanics.IdealGas.partition kB N m h V T) + 3 * ↑N / 2)
```

Hypotheses:

- `hm : 0 < m`
- `hh : 0 < h`
- `hV : 0 < V`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.IdealGas.internalEnergy_eq`

Internal energy reconstructed as `F + TS` is the equipartition value.

```lean
theorem PhyslibStatisticalMechanics.IdealGas.internalEnergy_eq (kB : BoltzmannConstant) (N : ℕ)
  {m h V T : ℝ} (hm : 0 < m) (hh : 0 < h) (hV : 0 < V) (hT : 0 < T) :
  PhyslibStatisticalMechanics.IdealGas.freeEnergy kB N m h V T +
      T * PhyslibStatisticalMechanics.IdealGas.entropy kB N m h V T =
    3 * ↑N * kB.val * T / 2
```

Hypotheses:

- `hm : 0 < m`
- `hh : 0 < h`
- `hV : 0 < V`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.IdealGas.sackurTetrode`

Sackur–Tetrode entropy per particle at specific volume `v`.
The dimensionless argument is `v / λ³` for thermal wavelength `λ = h / √(2πmk_BT)`.

```lean
def PhyslibStatisticalMechanics.IdealGas.sackurTetrode (kB : BoltzmannConstant) (m h v T : ℝ) : ℝ
```

Definition:

```lean
def sackurTetrode (m h v T : ℝ) : ℝ :=
  (kB : ℝ) * (log (v * (2 * π * m * kB * T) ^ (3 / 2 : ℝ) / h ^ 3) + 5 / 2)
```

### `PhyslibStatisticalMechanics.IdealGas.entropy_per_particle_limit`

Thermodynamic limit at fixed specific volume and temperature. The additional
unit in the constant `5/2` comes from the factorial in the partition function.

```lean
theorem PhyslibStatisticalMechanics.IdealGas.entropy_per_particle_limit (kB : BoltzmannConstant)
  {m h T v : ℝ} (hm : 0 < m) (hh : 0 < h) (hv : 0 < v) (hT : 0 < T) :
  Filter.Tendsto (fun n => PhyslibStatisticalMechanics.IdealGas.entropy kB n m h (↑n * v) T / ↑n)
    Filter.atTop (nhds (PhyslibStatisticalMechanics.IdealGas.sackurTetrode kB m h v T))
```

Hypotheses:

- `hm : 0 < m`
- `hh : 0 < h`
- `hv : 0 < v`
- `hT : 0 < T`
