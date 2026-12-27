# Diffusive equilibrium in a static gravitational field

Module `PhyslibStatisticalMechanics.Relativistic.Klein`, source [`PhyslibStatisticalMechanics/Relativistic/Klein.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Klein.lean).

Two supported reservoirs of a neutral conserved species exchange redshifted
energy and particle number. The particle counts are continuous thermodynamic
variables. Energy and chemical potential include rest energy. We assume fixed
local volumes, negligible interactions between reservoirs, prescribed positive
clock rates, no external electromagnetic field and no backreaction.

The thermodynamic input is the entropy differential dS = (dU − μ dn)/T.
The two independent transfers give two separate stationarity conditions.
An interior entropy maximum requires constant redshifted temperature and
chemical potential. These conditions suffice if the total entropy is concave
on the admissible transfers.

### `PhyslibStatisticalMechanics.Klein.EntropyDifferential`

The local fundamental relation at fixed volume, expressed in all
directions (x,y) in the energy and particle number plane.

```lean
def PhyslibStatisticalMechanics.Klein.EntropyDifferential (S : ℝ → ℝ → ℝ) (U n T μ : ℝ) : Prop
```

Definition:

```lean
def EntropyDifferential (S : ℝ → ℝ → ℝ) (U n T μ : ℝ) : Prop :=
  ∀ x y : ℝ, HasDerivAt (fun t => S (U+t*x) (n+t*y)) ((x-μ*y)/T) 0
```

### `PhyslibStatisticalMechanics.Klein.totalEntropy`

The first component of p is conserved energy and the second is particle
number transferred from the first body to the second. The budgets are
A U + B V and n + m.

```lean
def PhyslibStatisticalMechanics.Klein.totalEntropy (S R : ℝ → ℝ → ℝ) (A B U V n m : ℝ) (p : ℝ × ℝ) : ℝ
```

Definition:

```lean
def totalEntropy (S R : ℝ → ℝ → ℝ) (A B U V n m : ℝ) (p : ℝ × ℝ) : ℝ :=
  S (U-p.1/A) (n-p.2) + R (V+p.1/B) (m+p.2)
```

### `PhyslibStatisticalMechanics.Klein.transfer_deriv`

The change of entropy per unit transfer in direction p. Redshift acts
on energy and leaves the conserved particle count unchanged.

```lean
theorem PhyslibStatisticalMechanics.Klein.transfer_deriv {S R : ℝ → ℝ → ℝ} {U V n m T T' μ μ' : ℝ} (A B : ℝ)
  (dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ)
  (dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ') (p : ℝ × ℝ) :
  HasDerivAt (fun t => PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m (t • p))
    (p.1 * (1 / (B * T') - 1 / (A * T)) + p.2 * (μ / T - μ' / T')) 0
```

Hypotheses:

- `dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ`
- `dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ'`

### `PhyslibStatisticalMechanics.Klein.stationary`

At an interior local maximum, independent exchange of energy and of
particles equalises both N T and μ/T between the reservoirs.

```lean
theorem PhyslibStatisticalMechanics.Klein.stationary {S R : ℝ → ℝ → ℝ} {A B U V n m T T' μ μ' : ℝ}
  (dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ)
  (dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ')
  (hm : IsLocalMax (PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m) 0) :
  A * T = B * T' ∧ μ / T = μ' / T'
```

Hypotheses:

- `dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ`
- `dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ'`
- `hm : IsLocalMax (PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m) 0`

### `PhyslibStatisticalMechanics.Klein.tolman_klein`

The Tolman–Klein conditions follow even at an interior local maximum,
without a concavity assumption on the equation of state.

```lean
theorem PhyslibStatisticalMechanics.Klein.tolman_klein {S R : ℝ → ℝ → ℝ} {A B U V n m T T' μ μ' : ℝ}
  (hA : 0 < A) (hT : 0 < T) (hT' : 0 < T')
  (dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ)
  (dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ')
  (hm : IsLocalMax (PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m) 0) :
  A * T = B * T' ∧ A * μ = B * μ'
```

Hypotheses:

- `hA : 0 < A`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ`
- `dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ'`
- `hm : IsLocalMax (PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m) 0`

### `PhyslibStatisticalMechanics.Klein.equilibrium_iff`

For concave total entropy the redshifted pair of conditions is
equivalent to a global maximum. The admissible set may couple energy and
particle number, for instance by a rest-energy constraint.

```lean
theorem PhyslibStatisticalMechanics.Klein.equilibrium_iff {S R : ℝ → ℝ → ℝ} {A B U V n m T T' μ μ' : ℝ}
  (hA : 0 < A) (hT : 0 < T) (hT' : 0 < T')
  (dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ)
  (dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ') {Ω : Set (ℝ × ℝ)}
  (hΩ : Ω ∈ nhds 0)
  (hc : ConcaveOn ℝ Ω (PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m)) :
  IsMaxOn (PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m) Ω 0 ↔
    A * T = B * T' ∧ A * μ = B * μ'
```

Hypotheses:

- `hA : 0 < A`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `dS : PhyslibStatisticalMechanics.Klein.EntropyDifferential S U n T μ`
- `dR : PhyslibStatisticalMechanics.Klein.EntropyDifferential R V m T' μ'`
- `hΩ : Ω ∈ nhds 0`
- `hc : ConcaveOn ℝ Ω (PhyslibStatisticalMechanics.Klein.totalEntropy S R A B U V n m)`

### `PhyslibStatisticalMechanics.Klein.grand_probability`

The reduced cost β(E − μN) of every microstate is unchanged on
converting local energies, temperature and chemical potential to a common
clock rate. This is an algebraic identity. Interpreting the weights as
probabilities requires a nonempty state space and a finite partition sum,
with k and T positive.

```lean
theorem PhyslibStatisticalMechanics.Klein.grand_probability.{u_1} {A : ℝ} {ι : Type u_1} (E : ι → ℝ)
  (N : ι → ℕ) (hA : 0 < A) (k T μ : ℝ) :
  PhyslibStatisticalMechanics.GrandCanonical.probability (fun i => A * E i) N (1 / (k * (A * T)))
      (A * μ) =
    PhyslibStatisticalMechanics.GrandCanonical.probability E N (1 / (k * T)) μ
```

Hypotheses:

- `hA : 0 < A`

### `PhyslibStatisticalMechanics.Klein.fermi_occupation`

When the local clock rate is A, the same redshift of temperature,
chemical potential and energy leaves the Fermi occupation unchanged.
This includes negative, zero and positive reduced costs.

```lean
theorem PhyslibStatisticalMechanics.Klein.fermi_occupation {A : ℝ} (hA : 0 < A) (k T E μ : ℝ) :
  PhyslibStatisticalMechanics.QuantumModes.fermi ((A * E - A * μ) / (k * (A * T))) =
    PhyslibStatisticalMechanics.QuantumModes.fermi ((E - μ) / (k * T))
```

Hypotheses:

- `hA : 0 < A`

### `PhyslibStatisticalMechanics.Klein.log_fermi`

A form of the log occupation with all exponential arguments non-positive.
The correction log(1 + exp(−|x|)) stays bounded even deep in the dilute tail.

```lean
theorem PhyslibStatisticalMechanics.Klein.log_fermi (x : ℝ) :
  Real.log (PhyslibStatisticalMechanics.QuantumModes.fermi x) =
    -max x 0 - Real.log (1 + Real.exp (-|x|))
```

## A reservoir with a particle rest-energy cost

In units k_B = 1 a substrate of unit heat capacity has thermal energy U − ε n.
The particles contribute a fixed local energy ε each and ideal mixing entropy
n(1 − log n), with n measured relative to a fixed reference amount.

### `PhyslibStatisticalMechanics.Klein.mixing`

Entropy for the substrate and its neutral particles, for n > 0 and U > ε n.

```lean
def PhyslibStatisticalMechanics.Klein.mixing (ε U n : ℝ) : ℝ
```

Definition:

```lean
def mixing (ε U n : ℝ) : ℝ := log (U-ε*n) + n + negMulLog n
```

### `PhyslibStatisticalMechanics.Klein.mixing_differential`

The substrate temperature is T = U − ε n. The chemical potential
ε + T log n includes the fixed energy cost of one particle.

```lean
theorem PhyslibStatisticalMechanics.Klein.mixing_differential {n T : ℝ} (ε : ℝ) (hT : 0 < T) (hn : 0 < n) :
  PhyslibStatisticalMechanics.Klein.EntropyDifferential (PhyslibStatisticalMechanics.Klein.mixing ε)
    (T + ε * n) n T (ε + T * Real.log n)
```

Hypotheses:

- `hT : 0 < T`
- `hn : 0 < n`

### `PhyslibStatisticalMechanics.Klein.mixing_abundance`

In diffusive equilibrium a common positive redshifted temperature θ
and reference chemical potential η set the particle abundance at lapse A.
For ε > 0 a smaller lapse then corresponds to greater abundance.

```lean
theorem PhyslibStatisticalMechanics.Klein.mixing_abundance {A n T ε θ η : ℝ} (hA : 0 < A) (hT : 0 < T)
  (hn : 0 < n) (ht : A * T = θ) (hp : A * (ε + T * Real.log n) = η) : n = Real.exp ((η - A * ε) / θ)
```

Hypotheses:

- `hA : 0 < A`
- `hT : 0 < T`
- `hn : 0 < n`
- `ht : A * T = θ`
- `hp : A * (ε + T * Real.log n) = η`

### `PhyslibStatisticalMechanics.Klein.mixing_maximum`

The Tolman–Klein conditions really yield a local entropy maximum for
this model, including the variation of the thermal energy with particle
number. Positivity is preserved throughout a neighbourhood of zero transfer.

```lean
theorem PhyslibStatisticalMechanics.Klein.mixing_maximum {A B n m T T' ε : ℝ} (hA : 0 < A) (hB : 0 < B)
  (hT : 0 < T) (hT' : 0 < T') (hn : 0 < n) (hm : 0 < m) (ht : A * T = B * T')
  (hp : A * (ε + T * Real.log n) = B * (ε + T' * Real.log m)) :
  IsLocalMax
    (PhyslibStatisticalMechanics.Klein.totalEntropy (PhyslibStatisticalMechanics.Klein.mixing ε)
      (PhyslibStatisticalMechanics.Klein.mixing ε) A B (T + ε * n) (T' + ε * m) n m)
    0
```

Hypotheses:

- `hA : 0 < A`
- `hB : 0 < B`
- `hT : 0 < T`
- `hT' : 0 < T'`
- `hn : 0 < n`
- `hm : 0 < m`
- `ht : A * T = B * T'`
- `hp : A * (ε + T * Real.log n) = B * (ε + T' * Real.log m)`
