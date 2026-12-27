# Tolman–Ehrenfest equilibrium and quantum thermometers

Module `PhyslibStatisticalMechanics.Relativistic.Equilibrium`, source [`PhyslibStatisticalMechanics/Relativistic/Equilibrium.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Equilibrium.lean).

In a prescribed static field let A and B be the positive ratios of local proper
time to a common Killing time. An energy U measured locally contributes A U to
the conserved energy at the reference clock. This redshift law is an input.
Compare two supported reservoirs at fixed volumes, particle numbers and geometry,
neglecting interaction energy. Each has a positive energy domain and dS/dU = 1/T.

At an interior entropy maximum A T = B T', even for unequal local temperatures.
Strict concavity gives the converse and uniqueness when a maximum exists. A
thermometer with a fixed local gap measures a different population at each
temperature. A cyclic device exchanging heat with this equilibrium bath cannot
deliver positive work at the reference clock.

### `PhyslibStatisticalMechanics.Tolman.InEquilibrium`

Entropy maximum over positive local energies at fixed redshifted energy.
The compared split is (U,V), and each body's entropy uses local units.

```lean
def PhyslibStatisticalMechanics.Tolman.InEquilibrium (S R : ℝ → ℝ) (A B U V : ℝ) : Prop
```

Definition:

```lean
def InEquilibrium (S R : ℝ → ℝ) (A B U V : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → A*u+B*v = A*U+B*V →
    S u + R v ≤ S U + R V
```

### `PhyslibStatisticalMechanics.Tolman.transfer_deriv`

Transfer x units of conserved energy from the first reservoir to the second.
The entropy slope compares the reciprocals of redshifted temperatures.

```lean
theorem PhyslibStatisticalMechanics.Tolman.transfer_deriv {S R : ℝ → ℝ} {U V T T' : ℝ} (A B : ℝ)
  (dS : HasDerivAt S (1 / T) U) (dR : HasDerivAt R (1 / T') V) :
  HasDerivAt (fun x => S (U - x / A) + R (V + x / B)) (1 / (B * T') - 1 / (A * T)) 0
```

Hypotheses:

- `dS : HasDerivAt S (1 / T) U`
- `dR : HasDerivAt R (1 / T') V`

### `PhyslibStatisticalMechanics.Tolman.transfer_gain_iff`

The transfer from A to B initially gains entropy exactly when A's
redshifted temperature is higher. This determines the favourable direction
without postulating a rate of heat transport.

```lean
theorem PhyslibStatisticalMechanics.Tolman.transfer_gain_iff {S R : ℝ → ℝ} {A B U V T T' : ℝ} (hA : 0 < A)
  (hB : 0 < B) (hT : 0 < T) (hT' : 0 < T') (dS : HasDerivAt S (1 / T) U)
  (dR : HasDerivAt R (1 / T') V) :
  0 < deriv (fun x => S (U - x / A) + R (V + x / B)) 0 ↔ B * T' < A * T
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `dS : HasDerivAt S (1 / T) U`
- `dR : HasDerivAt R (1 / T') V`

### `PhyslibStatisticalMechanics.Tolman.tolman`

For two supported reservoirs exchanging energy, stationarity forces
equality of the two redshifted temperatures.

```lean
theorem PhyslibStatisticalMechanics.Tolman.tolman {S R : ℝ → ℝ} {A B U V T T' : ℝ} (hA : 0 < A) (hB : 0 < B)
  (hU : 0 < U) (hV : 0 < V) (dS : HasDerivAt S (1 / T) U) (dR : HasDerivAt R (1 / T') V)
  (he : PhyslibStatisticalMechanics.Tolman.InEquilibrium S R A B U V) : A * T = B * T'
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hU : 0 < U`
- `hV : 0 < V`
- `dS : HasDerivAt S (1 / T) U`
- `dR : HasDerivAt R (1 / T') V`
- `he : PhyslibStatisticalMechanics.Tolman.InEquilibrium S R A B U V`

### `PhyslibStatisticalMechanics.Tolman.strict_maximum`

Under strict concavity and Tolman equilibrium every distinct positive
split with the same redshifted energy has strictly lower entropy.

```lean
theorem PhyslibStatisticalMechanics.Tolman.strict_maximum {S R : ℝ → ℝ} {A B U V T T' : ℝ} (hA : 0 < A)
  (hB : 0 < B) (hU : 0 < U) (hV : 0 < V) (hT : 0 < T) (hT' : 0 < T')
  (cS : StrictConcaveOn ℝ (Set.Ioi 0) S) (cR : StrictConcaveOn ℝ (Set.Ioi 0) R)
  (dS : HasDerivAt S (1 / T) U) (dR : HasDerivAt R (1 / T') V) (ht : A * T = B * T') {u v : ℝ}
  (hu : 0 < u) (hv : 0 < v) (budget : A * u + B * v = A * U + B * V) (hne : u ≠ U) :
  S u + R v < S U + R V
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hU : 0 < U`
- `hV : 0 < V`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `cS : StrictConcaveOn ℝ (Set.Ioi 0) S`
- `cR : StrictConcaveOn ℝ (Set.Ioi 0) R`
- `dS : HasDerivAt S (1 / T) U`
- `dR : HasDerivAt R (1 / T') V`
- `ht : A * T = B * T'`
- `hu : 0 < u`
- `hv : 0 < v`
- `budget : A * u + B * v = A * U + B * V`
- `hne : u ≠ U`

### `PhyslibStatisticalMechanics.Tolman.equilibrium_iff`

At positive energies and temperatures, strict concavity makes the
Tolman relation necessary and sufficient for entropy maximisation.

```lean
theorem PhyslibStatisticalMechanics.Tolman.equilibrium_iff {S R : ℝ → ℝ} {A B U V T T' : ℝ} (hA : 0 < A)
  (hB : 0 < B) (hU : 0 < U) (hV : 0 < V) (hT : 0 < T) (hT' : 0 < T')
  (cS : StrictConcaveOn ℝ (Set.Ioi 0) S) (cR : StrictConcaveOn ℝ (Set.Ioi 0) R)
  (dS : HasDerivAt S (1 / T) U) (dR : HasDerivAt R (1 / T') V) :
  PhyslibStatisticalMechanics.Tolman.InEquilibrium S R A B U V ↔ A * T = B * T'
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hU : 0 < U`
- `hV : 0 < V`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `cS : StrictConcaveOn ℝ (Set.Ioi 0) S`
- `cR : StrictConcaveOn ℝ (Set.Ioi 0) R`
- `dS : HasDerivAt S (1 / T) U`
- `dR : HasDerivAt R (1 / T') V`

### `PhyslibStatisticalMechanics.Tolman.log_reservoirs`

Two unit-heat-capacity reservoirs, each with U = T and S = log U in
fixed units, share any positive redshifted budget equally at equilibrium.

```lean
theorem PhyslibStatisticalMechanics.Tolman.log_reservoirs {A B : ℝ} (hA : 0 < A) (hB : 0 < B) {E : ℝ}
  (hE : 0 < E) :
  ∃! p,
    0 < p.1 ∧
      0 < p.2 ∧
        A * p.1 + B * p.2 = E ∧
          PhyslibStatisticalMechanics.Tolman.InEquilibrium Real.log Real.log A B p.1 p.2
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hE : 0 < E`

### `PhyslibStatisticalMechanics.Tolman.work_nonpos`

For each heat contact the local entropy bound uses local heat Q (positive
into the working body) and the reservoir's local T. Under the cyclic entropy
balance and the first law in conserved energy, the device delivers no positive
work to the reference clock.

```lean
theorem PhyslibStatisticalMechanics.Tolman.work_nonpos.{u_1} {I : Type u_1} [Fintype I] (N T Q ΔS : I → ℝ)
  {T₀ W : ℝ} (hT₀ : 0 < T₀) (hT : ∀ (i : I), 0 < T i) (eq : ∀ (i : I), N i * T i = T₀)
  (bound : ∀ (i : I), Q i / T i ≤ ΔS i) (cycle : ∑ i, ΔS i = 0) (energy : W = ∑ i, N i * Q i) :
  W ≤ 0
```

Hypotheses:

- `hT₀ : 0 < T₀`
- `hT : ∀ (i : I), 0 < T i`
- `eq : ∀ (i : I), N i * T i = T₀`
- `bound : ∀ (i : I), Q i / T i ≤ ΔS i`
- `cycle : ∑ i, ΔS i = 0`
- `energy : W = ∑ i, N i * Q i`

### `PhyslibStatisticalMechanics.Tolman.clockRate`

Ratio dτ/dt for a supported observer in the Schwarzschild exterior,
with G = c = 1 and time normalised at infinity.

```lean
def PhyslibStatisticalMechanics.Tolman.clockRate (M r : ℝ) : ℝ
```

Definition:

```lean
def clockRate (M r : ℝ) : ℝ := √(1 - 2*M/r)
```

### `PhyslibStatisticalMechanics.Tolman.clockRate_pos`

A static exterior observer has strictly positive clock rate.

```lean
theorem PhyslibStatisticalMechanics.Tolman.clockRate_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r) :
  0 < PhyslibStatisticalMechanics.Tolman.clockRate M r
```

Hypotheses:

- `hM : 0 ≤ M`
- `hr : 2 * M < r`

### `PhyslibStatisticalMechanics.Tolman.clockRate_strictMono`

For positive mass a supported clock at larger radius runs faster.

```lean
theorem PhyslibStatisticalMechanics.Tolman.clockRate_strictMono {M : ℝ} (hM : 0 < M) :
  StrictMonoOn (PhyslibStatisticalMechanics.Tolman.clockRate M) (Set.Ioi (2 * M))
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibStatisticalMechanics.Tolman.excited`

Local Gibbs population of the upper level of a non-degenerate pair.
The gap d is given in temperature units, Δ/k_B.

```lean
def PhyslibStatisticalMechanics.Tolman.excited (d T : ℝ) : ℝ
```

Definition:

```lean
def excited (d T : ℝ) : ℝ := QuantumModes.fermiLaw (d/T) true
```

### `PhyslibStatisticalMechanics.Tolman.log_odds`

The logarithmic excitation odds record the local Boltzmann exponent.

```lean
theorem PhyslibStatisticalMechanics.Tolman.log_odds (d T : ℝ) :
  Real.log
      (PhyslibStatisticalMechanics.Tolman.excited d T /
        (1 - PhyslibStatisticalMechanics.Tolman.excited d T)) =
    -(d / T)
```

### `PhyslibStatisticalMechanics.Tolman.excited_eq_iff`

At Tolman equilibrium two probes have equal readings exactly when
their redshifted gaps agree.

```lean
theorem PhyslibStatisticalMechanics.Tolman.excited_eq_iff {A B T T' : ℝ} (hA : 0 < A) (hB : 0 < B)
  (hT' : 0 < T') (ht : A * T = B * T') (d e : ℝ) :
  PhyslibStatisticalMechanics.Tolman.excited d T = PhyslibStatisticalMechanics.Tolman.excited e T' ↔
    A * d = B * e
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hT' : 0 < T'`
- `ht : A * T = B * T'`

### `PhyslibStatisticalMechanics.Tolman.inner_hotter`

For identical probes with positive gap the lower Schwarzschild observer
measures the higher local temperature and excitation probability.

```lean
theorem PhyslibStatisticalMechanics.Tolman.inner_hotter {T T' M r s d : ℝ} (hM : 0 < M) (hr : 2 * M < r)
  (hrs : r < s) (hd : 0 < d) (hT' : 0 < T')
  (ht :
    PhyslibStatisticalMechanics.Tolman.clockRate M r * T =
      PhyslibStatisticalMechanics.Tolman.clockRate M s * T') :
  T' < T ∧
    PhyslibStatisticalMechanics.Tolman.excited d T' < PhyslibStatisticalMechanics.Tolman.excited d T
```

Hypotheses:

- `hM : 0 < M`
- `hr : 2 * M < r`
- `hrs : r < s`
- `hd : 0 < d`
- `hT' : 0 < T'`
- `ht : PhyslibStatisticalMechanics.Tolman.clockRate M r * T = PhyslibStatisticalMechanics.Tolman.clockRate M s * T'`

### `PhyslibStatisticalMechanics.Tolman.supported_pair`

For a Schwarzschild bath with T∞ = 150√3 K, supported probes at
r = 3M and r = 8M have local temperatures 450 and 300 K. Signed heats
of +3 and −2 J into a reversible device give zero work at infinity.

```lean
theorem PhyslibStatisticalMechanics.Tolman.supported_pair {M : ℝ} (hM : 0 < M) :
  PhyslibStatisticalMechanics.Tolman.clockRate M (3 * M) * 450 = 150 * √3 ∧
    PhyslibStatisticalMechanics.Tolman.clockRate M (8 * M) * 300 = 150 * √3 ∧
      PhyslibStatisticalMechanics.Tolman.clockRate M (3 * M) * 3 +
          PhyslibStatisticalMechanics.Tolman.clockRate M (8 * M) * -2 =
        0
```

Hypotheses:

- `hM : 0 < M`

### `PhyslibStatisticalMechanics.Tolman.probe_readings`

Readings of the supported pair with equal local gap Δ/k_B = 900 log 2 K.

```lean
theorem PhyslibStatisticalMechanics.Tolman.probe_readings :
  PhyslibStatisticalMechanics.Tolman.excited (900 * Real.log 2) 450 = 1 / 5 ∧
    PhyslibStatisticalMechanics.Tolman.excited (900 * Real.log 2) 300 = 1 / 9
```
