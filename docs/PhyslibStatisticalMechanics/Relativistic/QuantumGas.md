# Relativistic ideal quantum gases

Module `PhyslibStatisticalMechanics.Relativistic.QuantumGas`, source [`PhyslibStatisticalMechanics/Relativistic/QuantumGas.lean`](../../../PhyslibStatisticalMechanics/Relativistic/QuantumGas.lean).

Use k_B = ℏ = c = 1, one internal state and positive temperature. The
chemical potential includes rest energy. The grand canonical mean at
energy p·u supplies the distribution. For bosons require μ below the
mode energy. For fermions no such restriction is needed.

The final-state factors are 1+n for bosons and 1−n for fermions. They
give both the single-mode variance and the gain and loss rates of the
quantum Boltzmann equation. We assume factorisation of incoming and
outgoing occupation factors in that equation, and count a reversible
channel once. The entropy production proof is for finite sets of cells.

Use the factorised Uehling–Uhlenbeck rates for distinct microscopic
modes or coarse-grained cells. A forbidden microscopic channel, such as
two fermions in the same incoming mode, must have zero coefficient.
For repeated labels the polynomial is an algebraic extension. It may
differ from the microscopic matrix element, including the multiplicities
for bosons.

### `PhyslibStatisticalMechanics.QuantumGas.Species`

The two statistics conventions.

```lean
inductive PhyslibStatisticalMechanics.QuantumGas.Species : Type
```

Definition:

```lean
inductive Species where
  | boson
  | fermion
```

### `PhyslibStatisticalMechanics.QuantumGas.sign`

Sign in the final-state occupation factor.

```lean
def PhyslibStatisticalMechanics.QuantumGas.sign : PhyslibStatisticalMechanics.QuantumGas.Species → ℝ
```

Definition:

```lean
def sign : Species → ℝ
  | .boson => 1
  | .fermion => -1
```

### `PhyslibStatisticalMechanics.QuantumGas.sign_sq`

The sign is its own reciprocal.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.sign_sq
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) :
  PhyslibStatisticalMechanics.QuantumGas.sign s ^ 2 = 1
```

### `PhyslibStatisticalMechanics.QuantumGas.Valid`

Cost x = (E−μ)/T lies in the domain of the grand canonical law.

```lean
def PhyslibStatisticalMechanics.QuantumGas.Valid (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (x : ℝ) : Prop
```

Definition:

```lean
def Valid (s : Species) (x : ℝ) : Prop := 0 < exp x - sign s
```

### `PhyslibStatisticalMechanics.QuantumGas.valid_boson`

Bose modes require a strictly positive excitation cost.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.valid_boson (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumGas.Valid PhyslibStatisticalMechanics.QuantumGas.Species.boson
      x ↔
    0 < x
```

### `PhyslibStatisticalMechanics.QuantumGas.valid_fermion`

Fermi modes also admit negative and zero excitation costs.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.valid_fermion (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumGas.Valid
    PhyslibStatisticalMechanics.QuantumGas.Species.fermion x
```

### `PhyslibStatisticalMechanics.QuantumGas.occupation`

Occupation per internal state.

```lean
def PhyslibStatisticalMechanics.QuantumGas.occupation
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) (x : ℝ) : ℝ
```

Definition:

```lean
def occupation (s : Species) (x : ℝ) := (exp x - sign s)⁻¹
```

### `PhyslibStatisticalMechanics.QuantumGas.occupation_boson`

The mean occupation of the unrestricted mode.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.occupation_boson (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumGas.occupation
      PhyslibStatisticalMechanics.QuantumGas.Species.boson x =
    PhyslibStatisticalMechanics.QuantumModes.bose x
```

### `PhyslibStatisticalMechanics.QuantumGas.occupation_fermion`

The mean occupation of the binary mode.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.occupation_fermion (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumGas.occupation
      PhyslibStatisticalMechanics.QuantumGas.Species.fermion x =
    PhyslibStatisticalMechanics.QuantumModes.fermi x
```

### `PhyslibStatisticalMechanics.QuantumGas.factor`

Bose enhancement or Pauli blocking.

```lean
def PhyslibStatisticalMechanics.QuantumGas.factor (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (n : ℝ) : ℝ
```

Definition:

```lean
def factor (s : Species) (n : ℝ) := 1 + sign s * n
```

### `PhyslibStatisticalMechanics.QuantumGas.Interior`

Interior of the physically allowed occupation interval.

```lean
def PhyslibStatisticalMechanics.QuantumGas.Interior (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (n : ℝ) : Prop
```

Definition:

```lean
def Interior (s : Species) (n : ℝ) : Prop := 0 < n ∧ 0 < factor s n
```

### `PhyslibStatisticalMechanics.QuantumGas.variance`

Fluctuation of the occupation at cost x.

```lean
def PhyslibStatisticalMechanics.QuantumGas.variance (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (x : ℝ) : ℝ
```

Definition:

```lean
def variance (s : Species) (x : ℝ) := occupation s x * factor s (occupation s x)
```

### `PhyslibStatisticalMechanics.QuantumGas.modeEntropy`

The entropy of one mode, in nats.

```lean
def PhyslibStatisticalMechanics.QuantumGas.modeEntropy
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) (n : ℝ) : ℝ
```

Definition:

```lean
def modeEntropy (s : Species) (n : ℝ) :=
  sign s * (factor s n * log (factor s n)) - n * log n
```

### `PhyslibStatisticalMechanics.QuantumGas.logPartition`

The logarithm of the one-mode grand partition sum at cost x.

```lean
def PhyslibStatisticalMechanics.QuantumGas.logPartition
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) (x : ℝ) : ℝ
```

Definition:

```lean
def logPartition (s : Species) (x : ℝ) := sign s * log (factor s (occupation s x))
```

### `PhyslibStatisticalMechanics.QuantumGas.affinity`

Entropy gradient of a mode.

```lean
def PhyslibStatisticalMechanics.QuantumGas.affinity (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (n : ℝ) : ℝ
```

Definition:

```lean
def affinity (s : Species) (n : ℝ) := log (factor s n) - log n
```

### `PhyslibStatisticalMechanics.QuantumGas.factor_eq`

Ratio of the final-state factor to the mean occupation.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.factor_eq
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {x : ℝ}
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s x) :
  PhyslibStatisticalMechanics.QuantumGas.factor s
      (PhyslibStatisticalMechanics.QuantumGas.occupation s x) =
    Real.exp x * PhyslibStatisticalMechanics.QuantumGas.occupation s x
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s x`

### `PhyslibStatisticalMechanics.QuantumGas.admissible`

Valid thermal modes have strictly positive initial and final factors.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.admissible
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {x : ℝ}
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s x) :
  PhyslibStatisticalMechanics.QuantumGas.Interior s
    (PhyslibStatisticalMechanics.QuantumGas.occupation s x)
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s x`

### `PhyslibStatisticalMechanics.QuantumGas.affinity_eq`

On a thermal mode the entropy gradient is its dimensionless cost.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.affinity_eq
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {x : ℝ}
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s x) :
  PhyslibStatisticalMechanics.QuantumGas.affinity s
      (PhyslibStatisticalMechanics.QuantumGas.occupation s x) =
    x
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s x`

### `PhyslibStatisticalMechanics.QuantumGas.bose_fluctuation`

Variance from the unrestricted geometric distribution.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.bose_fluctuation {x : ℝ} (h : 0 < x) :
  HasSum
    (fun n =>
      PhyslibStatisticalMechanics.QuantumModes.boseLaw x n *
        (↑n -
            PhyslibStatisticalMechanics.QuantumGas.occupation
              PhyslibStatisticalMechanics.QuantumGas.Species.boson x) ^
          2)
    (PhyslibStatisticalMechanics.QuantumGas.variance
      PhyslibStatisticalMechanics.QuantumGas.Species.boson x)
```

Hypotheses:

- `h : 0 < x`

### `PhyslibStatisticalMechanics.QuantumGas.fermi_fluctuation`

Variance from the Pauli-limited occupation law.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.fermi_fluctuation (x : ℝ) :
  HasSum
    (fun b =>
      PhyslibStatisticalMechanics.QuantumModes.fermiLaw x b *
        (↑b.toNat -
            PhyslibStatisticalMechanics.QuantumGas.occupation
              PhyslibStatisticalMechanics.QuantumGas.Species.fermion x) ^
          2)
    (PhyslibStatisticalMechanics.QuantumGas.variance
      PhyslibStatisticalMechanics.QuantumGas.Species.fermion x)
```

### `PhyslibStatisticalMechanics.QuantumGas.response`

Static response to the dimensionless cost is minus the variance.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.response {s : PhyslibStatisticalMechanics.QuantumGas.Species}
  {x : ℝ} (h : PhyslibStatisticalMechanics.QuantumGas.Valid s x) :
  HasDerivAt (PhyslibStatisticalMechanics.QuantumGas.occupation s)
    (-PhyslibStatisticalMechanics.QuantumGas.variance s x) x
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s x`

### `PhyslibStatisticalMechanics.QuantumGas.chemical_response`

The sign is the same for the two statistics: raising the chemical
potential increases the mean occupation.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.chemical_response
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {β μ E : ℝ}
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (E - μ))) :
  HasDerivAt (fun a => PhyslibStatisticalMechanics.QuantumGas.occupation s (β * (E - a)))
    (β * PhyslibStatisticalMechanics.QuantumGas.variance s (β * (E - μ))) μ
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (E - μ))`

### `PhyslibStatisticalMechanics.QuantumGas.entropy_gradient`

The entropy gradient governs the change along a differentiable path.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.entropy_gradient
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {f : ℝ → ℝ} {t v : ℝ} (hd : HasDerivAt f v t)
  (h : PhyslibStatisticalMechanics.QuantumGas.Interior s (f t)) :
  HasDerivAt (fun r => PhyslibStatisticalMechanics.QuantumGas.modeEntropy s (f r))
    (PhyslibStatisticalMechanics.QuantumGas.affinity s (f t) * v) t
```

Hypotheses:

- `hd : HasDerivAt f v t`
- `h : PhyslibStatisticalMechanics.QuantumGas.Interior s (f t)`

### `PhyslibStatisticalMechanics.QuantumGas.mode_euler`

Grand canonical entropy relation for one mode.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.mode_euler
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {x : ℝ}
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s x) :
  PhyslibStatisticalMechanics.QuantumGas.modeEntropy s
      (PhyslibStatisticalMechanics.QuantumGas.occupation s x) =
    x * PhyslibStatisticalMechanics.QuantumGas.occupation s x +
      PhyslibStatisticalMechanics.QuantumGas.logPartition s x
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s x`

### `PhyslibStatisticalMechanics.QuantumGas.bose_entropy`

For Bose particles the entropy equals that of the full geometric law.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.bose_entropy {x : ℝ} (h : 0 < x) :
  PhyslibStatisticalMechanics.QuantumGas.modeEntropy
      PhyslibStatisticalMechanics.QuantumGas.Species.boson
      (PhyslibStatisticalMechanics.QuantumGas.occupation
        PhyslibStatisticalMechanics.QuantumGas.Species.boson x) =
    PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.QuantumModes.boseLaw x)
```

Hypotheses:

- `h : 0 < x`

### `PhyslibStatisticalMechanics.QuantumGas.fermi_entropy`

For fermions the entropy equals that of the binary occupation law.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.fermi_entropy (x : ℝ) :
  PhyslibStatisticalMechanics.QuantumGas.modeEntropy
      PhyslibStatisticalMechanics.QuantumGas.Species.fermion
      (PhyslibStatisticalMechanics.QuantumGas.occupation
        PhyslibStatisticalMechanics.QuantumGas.Species.fermion x) =
    PhyslibStatisticalMechanics.entropy (PhyslibStatisticalMechanics.QuantumModes.fermiLaw x)
```

### `PhyslibStatisticalMechanics.QuantumGas.logPartition_derivative`

Cost derivative of log Z, hence the mean number.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.logPartition_derivative
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {x : ℝ}
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s x) :
  HasDerivAt (PhyslibStatisticalMechanics.QuantumGas.logPartition s)
    (-PhyslibStatisticalMechanics.QuantumGas.occupation s x) x
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s x`

### `PhyslibStatisticalMechanics.QuantumGas.equilibrium`

Occupation in terms of a four-momentum and fluid four-velocity.

```lean
def PhyslibStatisticalMechanics.QuantumGas.equilibrium
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) (β μ : ℝ)
  (u p : PhyslibStatisticalMechanics.MassShell.Four) : ℝ
```

Definition:

```lean
def equilibrium (s : Species) (β μ : ℝ) (u p : Four) :=
  occupation s (β * (pair u p - μ))
```

### `PhyslibStatisticalMechanics.QuantumGas.scalar`

The quantum equilibrium is a scalar under Lorentz transformations.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.scalar (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (β μ : ℝ) (u p : PhyslibStatisticalMechanics.MassShell.Four) (Λ : ↑(LorentzGroup 3)) :
  PhyslibStatisticalMechanics.QuantumGas.equilibrium s β μ ((↑Λ).mulVec u) ((↑Λ).mulVec p) =
    PhyslibStatisticalMechanics.QuantumGas.equilibrium s β μ u p
```

### `PhyslibStatisticalMechanics.QuantumGas.on_shell`

The global domain μ < m suffices even for a moving Bose
gas. For fermions the potential is unrestricted.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.on_shell {s : PhyslibStatisticalMechanics.QuantumGas.Species}
  {m μ β : ℝ} (hβ : 0 < β) (hμ : s = PhyslibStatisticalMechanics.QuantumGas.Species.boson → μ < m)
  (y : ℝ) (q : PhyslibStatisticalMechanics.MassShell.Spatial) :
  PhyslibStatisticalMechanics.QuantumGas.Interior s
    (PhyslibStatisticalMechanics.QuantumGas.equilibrium s β μ
      (PhyslibStatisticalMechanics.MassShell.velocity y)
      (PhyslibStatisticalMechanics.MassShell.point m q))
```

Hypotheses:

- `hβ : 0 < β`
- `hμ : s = PhyslibStatisticalMechanics.QuantumGas.Species.boson → μ < m`

## Quantum collision channels

### `PhyslibStatisticalMechanics.QuantumGas.gain`

Forward product multiplied by the enhancement or blocking of the
two outgoing modes.

```lean
def PhyslibStatisticalMechanics.QuantumGas.gain.{u_1} {ι : Type u_1}
  (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (f : ι → ℝ) : ℝ
```

Definition:

```lean
def gain (s : Species) (r : Channel ι) (f : ι → ℝ) :=
  forward r f * reverse r (fun i => factor s (f i))
```

### `PhyslibStatisticalMechanics.QuantumGas.loss`

Reverse product, with the roles of input and output interchanged.

```lean
def PhyslibStatisticalMechanics.QuantumGas.loss.{u_1} {ι : Type u_1}
  (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (f : ι → ℝ) : ℝ
```

Definition:

```lean
def loss (s : Species) (r : Channel ι) (f : ι → ℝ) :=
  reverse r f * forward r (fun i => factor s (f i))
```

### `PhyslibStatisticalMechanics.QuantumGas.affinity_jump`

Thermodynamic driving force for any collision in the interior.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.affinity_jump.{u_1}
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {ι : Type u_1}
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) {f : ι → ℝ}
  (h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Interior s (f i)) :
  (PhyslibStatisticalMechanics.CollisionEntropy.jump r fun i =>
      PhyslibStatisticalMechanics.QuantumGas.affinity s (f i)) =
    Real.log (PhyslibStatisticalMechanics.QuantumGas.gain s r f) -
      Real.log (PhyslibStatisticalMechanics.QuantumGas.loss s r f)
```

Hypotheses:

- `h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Interior s (f i)`

### `PhyslibStatisticalMechanics.QuantumGas.quantum_balance`

Four-momentum conservation implies the cancellation of the two
collision products, including the quantum factors.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.quantum_balance.{u_1}
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {ι : Type u_1}
  {r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι}
  {p : ι → PhyslibStatisticalMechanics.MassShell.Four}
  (hc : PhyslibStatisticalMechanics.CollisionEntropy.Conserves r p) {β μ : ℝ}
  {u : PhyslibStatisticalMechanics.MassShell.Four}
  (h :
    ∀ (i : ι),
      PhyslibStatisticalMechanics.QuantumGas.Valid s
        (β * (PhyslibStatisticalMechanics.MassShell.pair u (p i) - μ))) :
  (PhyslibStatisticalMechanics.QuantumGas.gain s r fun i =>
      PhyslibStatisticalMechanics.QuantumGas.equilibrium s β μ u (p i)) =
    PhyslibStatisticalMechanics.QuantumGas.loss s r fun i =>
      PhyslibStatisticalMechanics.QuantumGas.equilibrium s β μ u (p i)
```

Hypotheses:

- `hc : PhyslibStatisticalMechanics.CollisionEntropy.Conserves r p`
- `h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (PhyslibStatisticalMechanics.MassShell.pair u (p i) - μ))`

### `PhyslibStatisticalMechanics.QuantumGas.quantumRates`

Net forward rate in the Uehling–Uhlenbeck model.

```lean
def PhyslibStatisticalMechanics.QuantumGas.quantumRates.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (w : κ → ℝ) (f : ι → ℝ) (k : κ) :
  ℝ
```

Definition:

```lean
def quantumRates (s : Species) (C : κ → Channel ι) (w : κ → ℝ) (f : ι → ℝ) (k : κ) :=
  w k * (gain s (C k) f - loss s (C k) f)
```

### `PhyslibStatisticalMechanics.QuantumGas.SolvesQuantum`

Differential equation at time t, with one coefficient per reversible pair.

```lean
def PhyslibStatisticalMechanics.QuantumGas.SolvesQuantum.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [Fintype κ] (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (w : κ → ℝ) (f : ℝ → ι → ℝ)
  (t : ℝ) : Prop
```

Definition:

```lean
def SolvesQuantum [DecidableEq ι] [Fintype κ] (s : Species) (C : κ → Channel ι)
    (w : κ → ℝ) (f : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun u => f u i) (net C (quantumRates s C w (f t)) i) t
```

### `PhyslibStatisticalMechanics.QuantumGas.quantumProduction`

Entropy production for quantum collision channels.

```lean
def PhyslibStatisticalMechanics.QuantumGas.quantumProduction.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype κ] (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (w : κ → ℝ) (f : ι → ℝ) : ℝ
```

Definition:

```lean
def quantumProduction [Fintype κ] (s : Species) (C : κ → Channel ι)
    (w : κ → ℝ) (f : ι → ℝ) :=
  ∑ k, w k * dissipation (gain s (C k) f) (loss s (C k) f)
```

### `PhyslibStatisticalMechanics.QuantumGas.quantum_stationary`

The finite network has a stationary relativistic quantum equilibrium.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.quantum_stationary.{u_1, u_2}
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {ι : Type u_1} {κ : Type u_2} [DecidableEq ι]
  [Fintype κ] {C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι}
  {p : ι → PhyslibStatisticalMechanics.MassShell.Four}
  (hc : ∀ (k : κ), PhyslibStatisticalMechanics.CollisionEntropy.Conserves (C k) p) {β μ : ℝ}
  {u : PhyslibStatisticalMechanics.MassShell.Four}
  (h :
    ∀ (i : ι),
      PhyslibStatisticalMechanics.QuantumGas.Valid s
        (β * (PhyslibStatisticalMechanics.MassShell.pair u (p i) - μ)))
  (w : κ → ℝ) (t : ℝ) :
  PhyslibStatisticalMechanics.QuantumGas.SolvesQuantum s C w
    (fun x i => PhyslibStatisticalMechanics.QuantumGas.equilibrium s β μ u (p i)) t
```

Hypotheses:

- `hc : ∀ (k : κ), PhyslibStatisticalMechanics.CollisionEntropy.Conserves (C k) p`
- `h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (PhyslibStatisticalMechanics.MassShell.pair u (p i) - μ))`

### `PhyslibStatisticalMechanics.QuantumGas.quantum_nonneg`

Quantum production is non-negative at every interior state.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.quantum_nonneg.{u_1, u_2}
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {ι : Type u_1} {κ : Type u_2} [Fintype κ]
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) {w : κ → ℝ}
  (hw : ∀ (k : κ), 0 ≤ w k) {f : ι → ℝ}
  (h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Interior s (f i)) :
  0 ≤ PhyslibStatisticalMechanics.QuantumGas.quantumProduction s C w f
```

Hypotheses:

- `hw : ∀ (k : κ), 0 ≤ w k`
- `h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Interior s (f i)`

### `PhyslibStatisticalMechanics.QuantumGas.quantum_H`

The quantum H-theorem. Along any interior solution the time derivative
of the sum of the mode entropies is exactly the non-negative production.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.quantum_H.{u_1, u_2}
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {ι : Type u_1} {κ : Type u_2} [Fintype ι]
  [DecidableEq ι] [Fintype κ] {C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι}
  {w : κ → ℝ} (hw : ∀ (k : κ), 0 ≤ w k) {F : ℝ → ι → ℝ} {t : ℝ}
  (hd : PhyslibStatisticalMechanics.QuantumGas.SolvesQuantum s C w F t)
  (h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Interior s (F t i)) :
  HasDerivAt (fun r => ∑ i, PhyslibStatisticalMechanics.QuantumGas.modeEntropy s (F r i))
      (PhyslibStatisticalMechanics.QuantumGas.quantumProduction s C w (F t)) t ∧
    0 ≤ PhyslibStatisticalMechanics.QuantumGas.quantumProduction s C w (F t)
```

Hypotheses:

- `hw : ∀ (k : κ), 0 ≤ w k`
- `hd : PhyslibStatisticalMechanics.QuantumGas.SolvesQuantum s C w F t`
- `h : ∀ (i : ι), PhyslibStatisticalMechanics.QuantumGas.Interior s (F t i)`

## Radial densities and pressure

Assume isotropy in the fluid frame and the free-particle continuum count
4πp² dp/(2π)³ per unit volume. Number, energy, pressure and entropy
below are densities per unit momentum magnitude. The kinetic pressure
is one third of the momentum times the group velocity per particle.
We derive its equality after integration to the pressure obtained from
the grand partition function.

### `PhyslibStatisticalMechanics.QuantumGas.cost`

Radial dimensionless energy, with rest energy included.

```lean
def PhyslibStatisticalMechanics.QuantumGas.cost (β μ m p : ℝ) : ℝ
```

Definition:

```lean
def cost (β μ m p : ℝ) := β * (energy (m^2) p - μ)
```

### `PhyslibStatisticalMechanics.QuantumGas.number`

Particle number per volume and momentum interval.

```lean
def PhyslibStatisticalMechanics.QuantumGas.number (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (β μ m p : ℝ) : ℝ
```

Definition:

```lean
def number (s : Species) (β μ m p : ℝ) :=
  p^2 / (2*π^2) * occupation s (cost β μ m p)
```

### `PhyslibStatisticalMechanics.QuantumGas.energyDensity`

Energy per volume and momentum interval.

```lean
def PhyslibStatisticalMechanics.QuantumGas.energyDensity
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) (β μ m p : ℝ) : ℝ
```

Definition:

```lean
def energyDensity (s : Species) (β μ m p : ℝ) :=
  energy (m^2) p * number s β μ m p
```

### `PhyslibStatisticalMechanics.QuantumGas.pressure`

Isotropic momentum flux per momentum interval.

```lean
def PhyslibStatisticalMechanics.QuantumGas.pressure (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (β μ m p : ℝ) : ℝ
```

Definition:

```lean
def pressure (s : Species) (β μ m p : ℝ) :=
  p^2 / (3 * energy (m^2) p) * number s β μ m p
```

### `PhyslibStatisticalMechanics.QuantumGas.entropyDensity`

Entropy per volume and momentum interval.

```lean
def PhyslibStatisticalMechanics.QuantumGas.entropyDensity
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) (β μ m p : ℝ) : ℝ
```

Definition:

```lean
def entropyDensity (s : Species) (β μ m p : ℝ) :=
  p^2 / (2*π^2) * modeEntropy s (occupation s (cost β μ m p))
```

### `PhyslibStatisticalMechanics.QuantumGas.grand`

Log partition sum per volume and momentum interval.

```lean
def PhyslibStatisticalMechanics.QuantumGas.grand (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (β μ m p : ℝ) : ℝ
```

Definition:

```lean
def grand (s : Species) (β μ m p : ℝ) :=
  p^2 / (2*π^2) * logPartition s (cost β μ m p)
```

### `PhyslibStatisticalMechanics.QuantumGas.surface`

Boundary term from radial integration by parts.

```lean
def PhyslibStatisticalMechanics.QuantumGas.surface (s : PhyslibStatisticalMechanics.QuantumGas.Species)
  (β μ m p : ℝ) : ℝ
```

Definition:

```lean
def surface (s : Species) (β μ m p : ℝ) :=
  p^3 / (6*π^2) * logPartition s (cost β μ m p)
```

### `PhyslibStatisticalMechanics.QuantumGas.radial_valid`

The normal phase. For m ≥ 0 the condition on the ground mode is
precisely μ < m for bosons, and automatically holds for fermions.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.radial_valid
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {β μ m : ℝ} (hβ : 0 < β)
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))) (p : ℝ) :
  PhyslibStatisticalMechanics.QuantumGas.Valid s
    (PhyslibStatisticalMechanics.QuantumGas.cost β μ m p)
```

Hypotheses:

- `hβ : 0 < β`
- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))`

### `PhyslibStatisticalMechanics.QuantumGas.spectral_euler`

Local Euler relation. The log partition term replaces βP only
after integrating over momentum.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.spectral_euler
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {β μ m p : ℝ}
  (h :
    PhyslibStatisticalMechanics.QuantumGas.Valid s
      (PhyslibStatisticalMechanics.QuantumGas.cost β μ m p)) :
  PhyslibStatisticalMechanics.QuantumGas.entropyDensity s β μ m p =
    β *
        (PhyslibStatisticalMechanics.QuantumGas.energyDensity s β μ m p -
          μ * PhyslibStatisticalMechanics.QuantumGas.number s β μ m p) +
      PhyslibStatisticalMechanics.QuantumGas.grand s β μ m p
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s (PhyslibStatisticalMechanics.QuantumGas.cost β μ m p)`

### `PhyslibStatisticalMechanics.QuantumGas.spectral_trace`

Pointwise trace relation. The mass term is the only source of trace.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.spectral_trace {p : ℝ}
  (s : PhyslibStatisticalMechanics.QuantumGas.Species) (β μ m : ℝ) (hp : 0 < p) :
  PhyslibStatisticalMechanics.QuantumGas.energyDensity s β μ m p -
      3 * PhyslibStatisticalMechanics.QuantumGas.pressure s β μ m p =
    m ^ 2 / PhyslibStatisticalMechanics.MassShell.energy (m ^ 2) p *
      PhyslibStatisticalMechanics.QuantumGas.number s β μ m p
```

Hypotheses:

- `hp : 0 < p`

### `PhyslibStatisticalMechanics.QuantumGas.surface_derivative`

The derivative of the boundary term relates the two pressure densities.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.surface_derivative
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {β μ m p : ℝ}
  (h :
    PhyslibStatisticalMechanics.QuantumGas.Valid s
      (PhyslibStatisticalMechanics.QuantumGas.cost β μ m p))
  (hp : 0 < p) :
  HasDerivAt (PhyslibStatisticalMechanics.QuantumGas.surface s β μ m)
    (PhyslibStatisticalMechanics.QuantumGas.grand s β μ m p -
      β * PhyslibStatisticalMechanics.QuantumGas.pressure s β μ m p)
    p
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s (PhyslibStatisticalMechanics.QuantumGas.cost β μ m p)`
- `hp : 0 < p`

### `PhyslibStatisticalMechanics.QuantumGas.finite_densities`

All radial integrals needed for the equation of state converge in
the normal phase. These bounds work also at zero mass for μ < 0.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.finite_densities
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {β μ m : ℝ} (hβ : 0 < β)
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))) :
  MeasureTheory.IntegrableOn (PhyslibStatisticalMechanics.QuantumGas.number s β μ m) (Set.Ioi 0)
      MeasureTheory.volume ∧
    MeasureTheory.IntegrableOn (PhyslibStatisticalMechanics.QuantumGas.energyDensity s β μ m)
        (Set.Ioi 0) MeasureTheory.volume ∧
      MeasureTheory.IntegrableOn (PhyslibStatisticalMechanics.QuantumGas.pressure s β μ m)
          (Set.Ioi 0) MeasureTheory.volume ∧
        MeasureTheory.IntegrableOn (PhyslibStatisticalMechanics.QuantumGas.grand s β μ m)
          (Set.Ioi 0) MeasureTheory.volume
```

Hypotheses:

- `hβ : 0 < β`
- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))`

### `PhyslibStatisticalMechanics.QuantumGas.grand_pressure`

The kinetic pressure equals T times the log partition sum per
volume. The proof controls the endpoints and convergence of both
integrals, without a cut-off.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.grand_pressure
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {β μ m : ℝ} (hβ : 0 < β)
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))) :
  ∫ (p : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.QuantumGas.grand s β μ m p =
    β * ∫ (p : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.QuantumGas.pressure s β μ m p
```

Hypotheses:

- `hβ : 0 < β`
- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))`

### `PhyslibStatisticalMechanics.QuantumGas.gas_euler`

The integrated relativistic Euler relation s = β(ε + P − μn)
for one free quantum species.

```lean
theorem PhyslibStatisticalMechanics.QuantumGas.gas_euler
  {s : PhyslibStatisticalMechanics.QuantumGas.Species} {β μ m : ℝ} (hβ : 0 < β)
  (h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))) :
  ∫ (p : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.QuantumGas.entropyDensity s β μ m p =
    β *
      (((∫ (p : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.QuantumGas.energyDensity s β μ m p) +
          ∫ (p : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.QuantumGas.pressure s β μ m p) -
        μ * ∫ (p : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.QuantumGas.number s β μ m p)
```

Hypotheses:

- `hβ : 0 < β`
- `h : PhyslibStatisticalMechanics.QuantumGas.Valid s (β * (m - μ))`
