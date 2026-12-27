# Detailed balance in spectra and in a two-level rate equation

Module `PhyslibStatisticalMechanics.Quantum.DetailedBalance`, source [`PhyslibStatisticalMechanics/Quantum/DetailedBalance.lean`](../../../PhyslibStatisticalMechanics/Quantum/DetailedBalance.lean).

With ℏ = 1 a transition i → j of frequency ω = Eⱼ − Eᵢ has phase exp(iωt)
in ⟨A† A(t)⟩. The line weight includes every transition with this signed
frequency, including transitions within degenerate eigenspaces. Reversing
the operator as well as the frequency multiplies the weight by exp(−βω).

For a two-level system coupled to a thermal reservoir we assume Markovian
transition rates with this ratio and prescribed positive sum Γ. We derive
the Gibbs occupation and prove that the net current times the log flow ratio
equals the sum of the system and bath entropy rates in units of k_B. The
population entropy is that of a state diagonal in energy. The bath receives
the energy lost by the system, with the gap held fixed. Both occupations must
be strictly positive for the logarithmic formula.

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.gaps`

The set of distinct signed energy gaps.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.gaps.{u_1} {d : Type u_1} [Fintype d]
  (E : d → ℝ) : Finset ℝ
```

Definition:

```lean
def gaps (E : d → ℝ) : Finset ℝ :=
  Finset.univ.image (fun ij : d × d => E ij.2 - E ij.1)
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.mem_gaps`

The frequency of every ordered transition belongs to the set of signed gaps.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.mem_gaps.{u_1} {d : Type u_1} [Fintype d]
  (E : d → ℝ) (i j : d) : E j - E i ∈ PhyslibStatisticalMechanics.Quantum.DetailedBalance.gaps E
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.line`

Weight in the unsymmetrised spectrum. No overall Fourier factor 2π is included.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.line.{u_1} {d : Type u_1} [Fintype d]
  (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (ω : ℝ) : ℝ
```

Definition:

```lean
def line (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (ω : ℝ) : ℝ :=
  ∑ i, ∑ j, if E j - E i = ω then weight E β i * Complex.normSq (A j i) else 0
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.line_nonneg`

Summing non-negative transition weights gives non-negative spectral weight.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.line_nonneg.{u_1} {d : Type u_1} [Fintype d]
  (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (ω : ℝ) :
  0 ≤ PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A ω
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.reverse_line`

Detailed balance for an arbitrary transition operator, without
assuming non-zero matrix entries or a simple spectrum.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.reverse_line.{u_1} {d : Type u_1} [Fintype d]
  (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (ω : ℝ) :
  PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A.conjTranspose (-ω) =
    Real.exp (-β * ω) * PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A ω
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.balance`

For a Hermitian observable one compares two lines of the same spectrum.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.balance.{u_1} {d : Type u_1} [Fintype d]
  (E : d → ℝ) (β : ℝ) {A : Matrix d d ℂ} (hA : A.IsHermitian) (ω : ℝ) :
  PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A (-ω) =
    Real.exp (-β * ω) * PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A ω
```

Hypotheses:

- `hA : A.IsHermitian`

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.synthesise`

The lines reconstruct the full two-point function at complex time.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.synthesise.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) (z : ℂ) :
  PhyslibStatisticalMechanics.Quantum.KMS.correlation E β A.conjTranspose A z =
    ∑ ω ∈ PhyslibStatisticalMechanics.Quantum.DetailedBalance.gaps E,
      ↑(PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A ω) *
        PhyslibStatisticalMechanics.Quantum.KMS.phase ω z
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.total`

The sum rule gives the equilibrium mean squared amplitude at equal time.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.total.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (E : d → ℝ) (β : ℝ) (A : Matrix d d ℂ) :
  ↑(∑ ω ∈ PhyslibStatisticalMechanics.Quantum.DetailedBalance.gaps E,
        PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A ω) =
    (PhyslibStatisticalMechanics.Quantum.KMS.density E β * (A.conjTranspose * A)).trace
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.flip_lines`

For a two-level flip, merging coincident lines at zero gap gives unit
weight rather than a pair of separately countable frequencies.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.flip_lines (β ω ν : ℝ) :
  PhyslibStatisticalMechanics.Quantum.DetailedBalance.line
      (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels ω) β
      PhyslibStatisticalMechanics.Quantum.KMS.flip ν =
    (if ω = ν then 1 - PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω) else 0) +
      if -ω = ν then PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω) else 0
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.flip_zero`

At degeneracy the two flip transitions contribute to one line of total weight one.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.flip_zero (β : ℝ) :
  PhyslibStatisticalMechanics.Quantum.DetailedBalance.line
      (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels 0) β
      PhyslibStatisticalMechanics.Quantum.KMS.flip 0 =
    1
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.thermal_interior`

Neither Gibbs population vanishes at a finite reduced gap.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.thermal_interior (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumModes.fermi x ∈ Set.Ioo 0 1
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.upRate`

Excitation rate per ground-state system.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.upRate (β ω Γ : ℝ) : ℝ
```

Definition:

```lean
def upRate (β ω Γ : ℝ) : ℝ := Γ * fermi (β * ω)
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.downRate`

De-excitation rate per excited system.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.downRate (β ω Γ : ℝ) : ℝ
```

Definition:

```lean
def downRate (β ω Γ : ℝ) : ℝ := Γ * (1 - fermi (β * ω))
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.rates_iff`

Specifying detailed balance and the total rate determines both rates.
This includes the equal-rate case at zero gap.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.rates_iff (β ω Γ u v : ℝ) :
  u + v = Γ ∧ u = Real.exp (-β * ω) * v ↔
    u = PhyslibStatisticalMechanics.Quantum.DetailedBalance.upRate β ω Γ ∧
      v = PhyslibStatisticalMechanics.Quantum.DetailedBalance.downRate β ω Γ
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.rates`

The two thermal rates sum to Γ and satisfy the Boltzmann relation.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.rates (β ω Γ : ℝ) :
  PhyslibStatisticalMechanics.Quantum.DetailedBalance.upRate β ω Γ +
        PhyslibStatisticalMechanics.Quantum.DetailedBalance.downRate β ω Γ =
      Γ ∧
    PhyslibStatisticalMechanics.Quantum.DetailedBalance.upRate β ω Γ =
      Real.exp (-β * ω) * PhyslibStatisticalMechanics.Quantum.DetailedBalance.downRate β ω Γ
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.rates_from_lines`

If both rates sample the same Hermitian bath spectrum with a common
coupling factor, they obey detailed balance even when both vanish.
This assumes the sampling rule. The weak-coupling limit, spectral
continuum and Markov approximation are separate inputs.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.rates_from_lines.{u_1} {d : Type u_1}
  [Fintype d] (E : d → ℝ) (β ω c : ℝ) {A : Matrix d d ℂ} (hA : A.IsHermitian) :
  have u := c * PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A (-ω);
  have v := c * PhyslibStatisticalMechanics.Quantum.DetailedBalance.line E β A ω;
  u = PhyslibStatisticalMechanics.Quantum.DetailedBalance.upRate β ω (u + v) ∧
    v = PhyslibStatisticalMechanics.Quantum.DetailedBalance.downRate β ω (u + v)
```

Hypotheses:

- `hA : A.IsHermitian`

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.up`

Upward probability flow at excited fraction p.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.up (β ω Γ p : ℝ) : ℝ
```

Definition:

```lean
def up (β ω Γ p : ℝ) : ℝ := upRate β ω Γ * (1-p)
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.down`

Downward probability flow at excited fraction p.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.down (β ω Γ p : ℝ) : ℝ
```

Definition:

```lean
def down (β ω Γ p : ℝ) : ℝ := downRate β ω Γ * p
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.current`

Signed probability flow into the excited state.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.current (β ω Γ p : ℝ) : ℝ
```

Definition:

```lean
def current (β ω Γ p : ℝ) : ℝ := up β ω Γ p - down β ω Γ p
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.flow_pos`

Both directed fluxes are positive at an interior population with positive total rate.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.flow_pos {Γ p : ℝ} (β ω : ℝ) (hΓ : 0 < Γ)
  (hp : p ∈ Set.Ioo 0 1) :
  0 < PhyslibStatisticalMechanics.Quantum.DetailedBalance.up β ω Γ p ∧
    0 < PhyslibStatisticalMechanics.Quantum.DetailedBalance.down β ω Γ p
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : p ∈ Set.Ioo 0 1`

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.current_eq`

The rate equation is linear relaxation towards the Gibbs population.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.current_eq (β ω Γ p : ℝ) :
  PhyslibStatisticalMechanics.Quantum.DetailedBalance.current β ω Γ p =
    Γ * (PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω) - p)
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.balanced_iff`

Equal flows select precisely the thermal population obtained from the KMS state.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.balanced_iff {Γ : ℝ} (β ω p : ℝ) (hΓ : 0 < Γ) :
  PhyslibStatisticalMechanics.Quantum.DetailedBalance.up β ω Γ p =
      PhyslibStatisticalMechanics.Quantum.DetailedBalance.down β ω Γ p ↔
    p =
      PhyslibStatisticalMechanics.Quantum.KMS.weight
        (PhyslibStatisticalMechanics.Quantum.KMS.twoLevels ω) β 1
```

Hypotheses:

- `hΓ : 0 < Γ`

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.production`

Total entropy production in units of k_B per unit time. Only the interior
of the probability interval gives finite logarithms at positive total rate.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.production (β ω Γ p : ℝ) : ℝ
```

Definition:

```lean
def production (β ω Γ p : ℝ) : ℝ :=
  current β ω Γ p * Real.log (up β ω Γ p / down β ω Γ p)
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.affinity`

The affinity splits into the population contribution and the entropy
change of the bath per excitation.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.affinity {Γ p : ℝ} (β ω : ℝ) (hΓ : 0 < Γ)
  (hp : p ∈ Set.Ioo 0 1) :
  Real.log
      (PhyslibStatisticalMechanics.Quantum.DetailedBalance.up β ω Γ p /
        PhyslibStatisticalMechanics.Quantum.DetailedBalance.down β ω Γ p) =
    Real.log (1 - p) - Real.log p - β * ω
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : p ∈ Set.Ioo 0 1`

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.production_positive_iff`

The second law, with strict positivity away from equilibrium.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.production_positive_iff {Γ p : ℝ} (β ω : ℝ)
  (hΓ : 0 < Γ) (hp : p ∈ Set.Ioo 0 1) :
  0 < PhyslibStatisticalMechanics.Quantum.DetailedBalance.production β ω Γ p ↔
    p ≠ PhyslibStatisticalMechanics.QuantumModes.fermi (β * ω)
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : p ∈ Set.Ioo 0 1`

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.production_nonneg`

Flux and log flux ratio have the same sign at an interior population.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.production_nonneg {Γ p : ℝ} (β ω : ℝ)
  (hΓ : 0 < Γ) (hp : p ∈ Set.Ioo 0 1) :
  0 ≤ PhyslibStatisticalMechanics.Quantum.DetailedBalance.production β ω Γ p
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : p ∈ Set.Ioo 0 1`

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.entropy`

Population entropy of the two levels in units of k_B.

```lean
def PhyslibStatisticalMechanics.Quantum.DetailedBalance.entropy (p : ℝ) : ℝ
```

Definition:

```lean
def entropy (p : ℝ) : ℝ := -p * Real.log p - (1-p) * Real.log (1-p)
```

### `PhyslibStatisticalMechanics.Quantum.DetailedBalance.entropy_rate`

For any differentiable trajectory obeying the rate equation at this
instant, the derivative of system plus reservoir entropy is the flow formula.
Since U = ω p, reservoir entropy differs from −β ω p by a constant.

```lean
theorem PhyslibStatisticalMechanics.Quantum.DetailedBalance.entropy_rate {β ω Γ : ℝ} {f : ℝ → ℝ} {t : ℝ}
  (hΓ : 0 < Γ) (hp : f t ∈ Set.Ioo 0 1)
  (hf : HasDerivAt f (PhyslibStatisticalMechanics.Quantum.DetailedBalance.current β ω Γ (f t)) t) :
  HasDerivAt
    (fun s => PhyslibStatisticalMechanics.Quantum.DetailedBalance.entropy (f s) - β * ω * f s)
    (PhyslibStatisticalMechanics.Quantum.DetailedBalance.production β ω Γ (f t)) t
```

Hypotheses:

- `hΓ : 0 < Γ`
- `hp : f t ∈ Set.Ioo 0 1`
- `hf : HasDerivAt f (PhyslibStatisticalMechanics.Quantum.DetailedBalance.current β ω Γ (f t)) t`
