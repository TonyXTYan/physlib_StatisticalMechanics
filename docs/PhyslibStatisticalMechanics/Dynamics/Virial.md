# Newtonian gravity and negative heat capacity

Module `PhyslibStatisticalMechanics.Dynamics.Virial`, source [`PhyslibStatisticalMechanics/Dynamics/Virial.lean`](../../../PhyslibStatisticalMechanics/Dynamics/Virial.lean).

For a finite Newtonian system, assume a collision-free trajectory with the
net force on each particle given solely by pairwise inverse-square attraction.
Pairing the ordered forces shows that the force virial is the gravitational
potential energy. Physlib supplies the instantaneous virial identity. Integration
gives a boundary term that vanishes on a full period and tends to zero in the
average when the scalar virial stays bounded.

The thermodynamic model uses the averaged relation 2K + U = 0, three classical
translational degrees of freedom per particle, and a homologous family with
U = −B/R and fixed B > 0. Thermal energy is θ = k_B T. No external potential,
wall pressure, changes of particle count or claims about stability are included.

### `PhyslibStatisticalMechanics.Virial.force`

Gravitational force of q on p, excluding self-interaction.

```lean
def PhyslibStatisticalMechanics.Virial.force {d : ℕ} (G : ℝ)
  (S : ClassicalMechanics.PointParticle.NewtonianSystem d) (t : ℝ) (p q : S.Particle) : S.Vector
```

Definition:

```lean
def force (t : ℝ) (p q : S.Particle) : S.Vector :=
  if p = q then 0 else
    (-(G * p.mass.val * q.mass.val) / ‖p.pos t - q.pos t‖^3) • (p.pos t - q.pos t)
```

### `PhyslibStatisticalMechanics.Virial.pairEnergy`

Potential of the pair, counted once.

```lean
def PhyslibStatisticalMechanics.Virial.pairEnergy {d : ℕ} (G : ℝ)
  (S : ClassicalMechanics.PointParticle.NewtonianSystem d) (t : ℝ) (p q : S.Particle) : ℝ
```

Definition:

```lean
def pairEnergy (t : ℝ) (p q : S.Particle) : ℝ :=
  if p = q then 0 else -(G * p.mass.val * q.mass.val) / ‖p.pos t - q.pos t‖
```

### `PhyslibStatisticalMechanics.Virial.gravitationalEnergy`

Gravitational potential energy with the factor 1/2 removing double counting.

```lean
def PhyslibStatisticalMechanics.Virial.gravitationalEnergy {d : ℕ} (G : ℝ)
  (S : ClassicalMechanics.PointParticle.NewtonianSystem d) (t : ℝ) : ℝ
```

Definition:

```lean
def gravitationalEnergy (t : ℝ) := (∑ p : S.Particle, ∑ q : S.Particle, pairEnergy G S t p q) / 2
```

### `PhyslibStatisticalMechanics.Virial.IsGravitating`

All particles are separated and Newtonian gravitation is the entire net
force. The algebraic identities work for any G, with positive G for gravity.

```lean
def PhyslibStatisticalMechanics.Virial.IsGravitating {d : ℕ} (G : ℝ)
  (S : ClassicalMechanics.PointParticle.NewtonianSystem d) : Prop
```

Definition:

```lean
def IsGravitating : Prop :=
  ∀ t : ℝ, (∀ p q : S.Particle, p ≠ q → p.pos t ≠ q.pos t) ∧
    ∀ p : S.Particle, netForce p S.internalForces S.externalForces t =
      ∑ q : S.Particle, force G S t p q
```

### `PhyslibStatisticalMechanics.Virial.pair_virial`

The force virial of a pair equals its gravitational potential energy.

```lean
theorem PhyslibStatisticalMechanics.Virial.pair_virial {d : ℕ} {G : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S) (t : ℝ) (p q : S.Particle) :
  inner ℝ (p.pos t) (PhyslibStatisticalMechanics.Virial.force G S t p q) +
      inner ℝ (q.pos t) (PhyslibStatisticalMechanics.Virial.force G S t q p) =
    PhyslibStatisticalMechanics.Virial.pairEnergy G S t p q
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`

### `PhyslibStatisticalMechanics.Virial.forceVirial_eq`

The virial due to all net forces contains a single copy of every pair energy.

```lean
theorem PhyslibStatisticalMechanics.Virial.forceVirial_eq {d : ℕ} {G : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S) (t : ℝ) :
  S.forceVirial t = PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S t
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`

### `PhyslibStatisticalMechanics.Virial.virial_deriv`

The instantaneous derivative contains the virial residual.

```lean
theorem PhyslibStatisticalMechanics.Virial.virial_deriv {d : ℕ} {G : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S) (t : ℝ) :
  HasDerivAt S.virial
    (2 * S.kineticEnergy t + PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S t) t
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`

### `PhyslibStatisticalMechanics.Virial.average`

Average of an observable over the time from 0 to T, for T positive.

```lean
def PhyslibStatisticalMechanics.Virial.average (f : ℝ → ℝ) (T : ℝ) : ℝ
```

Definition:

```lean
def average (f : ℝ → ℝ) (T : ℝ) := (∫ t in 0..T, f t) / T
```

### `PhyslibStatisticalMechanics.Virial.average_balance`

Exact finite-time identity retaining the endpoint contribution.

```lean
theorem PhyslibStatisticalMechanics.Virial.average_balance {d : ℕ} {G : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S) (T : ℝ) :
  2 * PhyslibStatisticalMechanics.Virial.average S.kineticEnergy T +
      PhyslibStatisticalMechanics.Virial.average
        (PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S) T =
    (S.virial T - S.virial 0) / T
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`

### `PhyslibStatisticalMechanics.Virial.period_balance`

A period of the virial, or simply matching endpoint values, suffices
for exact balance of the time-averaged energies.

```lean
theorem PhyslibStatisticalMechanics.Virial.period_balance {d : ℕ} {G : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S) {T : ℝ} (_hT : 0 < T)
  (hperiod : S.virial T = S.virial 0) :
  2 * PhyslibStatisticalMechanics.Virial.average S.kineticEnergy T +
      PhyslibStatisticalMechanics.Virial.average
        (PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S) T =
    0
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`
- `_hT : 0 < T`
- `hperiod : S.virial T = S.virial 0`

### `PhyslibStatisticalMechanics.Virial.average_limit`

A bounded scalar virial suffices for the long-time averaged residual to
vanish. The energy averages need not converge separately.

```lean
theorem PhyslibStatisticalMechanics.Virial.average_limit {d : ℕ} {G : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S) {B : ℝ}
  (hb : ∀ (t : ℝ), 0 ≤ t → |S.virial t| ≤ B) :
  Filter.Tendsto
    (fun T =>
      2 * PhyslibStatisticalMechanics.Virial.average S.kineticEnergy T +
        PhyslibStatisticalMechanics.Virial.average
          (PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S) T)
    Filter.atTop (nhds 0)
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`
- `hb : ∀ (t : ℝ), 0 ≤ t → |S.virial t| ≤ B`

### `PhyslibStatisticalMechanics.Virial.limiting_balance`

If both averages exist, their limits obey 2K + U = 0.

```lean
theorem PhyslibStatisticalMechanics.Virial.limiting_balance {d : ℕ} {G : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S) {B K U : ℝ}
  (hb : ∀ (t : ℝ), 0 ≤ t → |S.virial t| ≤ B)
  (hK :
    Filter.Tendsto (PhyslibStatisticalMechanics.Virial.average S.kineticEnergy) Filter.atTop
      (nhds K))
  (hU :
    Filter.Tendsto
      (PhyslibStatisticalMechanics.Virial.average
        (PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S))
      Filter.atTop (nhds U)) :
  2 * K + U = 0
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`
- `hb : ∀ (t : ℝ), 0 ≤ t → |S.virial t| ≤ B`
- `hK : Filter.Tendsto (PhyslibStatisticalMechanics.Virial.average S.kineticEnergy) Filter.atTop (nhds K)`
- `hU : Filter.Tendsto (PhyslibStatisticalMechanics.Virial.average (PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S)) Filter.atTop (nhds U)`

## Homologous equilibrium sequence

### `PhyslibStatisticalMechanics.Virial.kinetic`

Translational kinetic energy of n classical particles, θ = k_B T.

```lean
def PhyslibStatisticalMechanics.Virial.kinetic (n θ : ℝ) : ℝ
```

Definition:

```lean
def kinetic (n θ : ℝ) := 3 * n * θ / 2
```

### `PhyslibStatisticalMechanics.Virial.potential`

Inverse-radius potential with fixed binding coefficient B.

```lean
def PhyslibStatisticalMechanics.Virial.potential (B R : ℝ) : ℝ
```

Definition:

```lean
def potential (B R : ℝ) := -B / R
```

### `PhyslibStatisticalMechanics.Virial.energy`

Total kinetic and potential energy.

```lean
def PhyslibStatisticalMechanics.Virial.energy (n θ B R : ℝ) : ℝ
```

Definition:

```lean
def energy (n θ B R : ℝ) := kinetic n θ + potential B R
```

### `PhyslibStatisticalMechanics.Virial.residual`

Virial residual of a supplied state, which may be away from equilibrium.

```lean
def PhyslibStatisticalMechanics.Virial.residual (n θ B R : ℝ) : ℝ
```

Definition:

```lean
def residual (n θ B R : ℝ) := 2 * kinetic n θ + potential B R
```

### `PhyslibStatisticalMechanics.Virial.virialTheta`

Equilibrium thermal energy at radius R.

```lean
def PhyslibStatisticalMechanics.Virial.virialTheta (n B R : ℝ) : ℝ
```

Definition:

```lean
def virialTheta (n B R : ℝ) := B / (3*n*R)
```

### `PhyslibStatisticalMechanics.Virial.virialRadius`

Equilibrium radius at thermal energy θ.

```lean
def PhyslibStatisticalMechanics.Virial.virialRadius (n B θ : ℝ) : ℝ
```

Definition:

```lean
def virialRadius (n B θ : ℝ) := B / (3*n*θ)
```

### `PhyslibStatisticalMechanics.Virial.virialEnergy`

Equilibrium total energy at radius R.

```lean
def PhyslibStatisticalMechanics.Virial.virialEnergy (B R : ℝ) : ℝ
```

Definition:

```lean
def virialEnergy (B R : ℝ) := -B / (2*R)
```

### `PhyslibStatisticalMechanics.Virial.capacity`

Thermal slope dE/dθ at fixed n and B along the equilibrium sequence.

```lean
def PhyslibStatisticalMechanics.Virial.capacity (n : ℝ) : ℝ
```

Definition:

```lean
def capacity (n : ℝ) := -(3*n/2)
```

### `PhyslibStatisticalMechanics.Virial.residual_of_averages`

The assumed limiting kinetic and potential energies put a bounded
self-gravitating system on the equilibrium sequence.

```lean
theorem PhyslibStatisticalMechanics.Virial.residual_of_averages {n θ B R : ℝ} {d : ℕ} {G b : ℝ}
  {S : ClassicalMechanics.PointParticle.NewtonianSystem d}
  (h : PhyslibStatisticalMechanics.Virial.IsGravitating G S)
  (hb : ∀ (t : ℝ), 0 ≤ t → |S.virial t| ≤ b)
  (hK :
    Filter.Tendsto (PhyslibStatisticalMechanics.Virial.average S.kineticEnergy) Filter.atTop
      (nhds (PhyslibStatisticalMechanics.Virial.kinetic n θ)))
  (hU :
    Filter.Tendsto
      (PhyslibStatisticalMechanics.Virial.average
        (PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S))
      Filter.atTop (nhds (PhyslibStatisticalMechanics.Virial.potential B R))) :
  PhyslibStatisticalMechanics.Virial.residual n θ B R = 0
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.IsGravitating G S`
- `hb : ∀ (t : ℝ), 0 ≤ t → |S.virial t| ≤ b`
- `hK : Filter.Tendsto (PhyslibStatisticalMechanics.Virial.average S.kineticEnergy) Filter.atTop (nhds (PhyslibStatisticalMechanics.Virial.kinetic n θ))`
- `hU : Filter.Tendsto (PhyslibStatisticalMechanics.Virial.average (PhyslibStatisticalMechanics.Virial.gravitationalEnergy G S)) Filter.atTop (nhds (PhyslibStatisticalMechanics.Virial.potential B R))`

### `PhyslibStatisticalMechanics.Virial.parameters_pos`

Positive inputs give physical radii and temperatures.

```lean
theorem PhyslibStatisticalMechanics.Virial.parameters_pos {n θ B R : ℝ} (hn : 0 < n) (hθ : 0 < θ)
  (hB : 0 < B) (hR : 0 < R) :
  0 < PhyslibStatisticalMechanics.Virial.virialTheta n B R ∧
    0 < PhyslibStatisticalMechanics.Virial.virialRadius n B θ
```

Hypotheses:

- `hn : 0 < n`
- `hθ : 0 < θ`
- `hB : 0 < B`
- `hR : 0 < R`

### `PhyslibStatisticalMechanics.Virial.residual_iff_theta`

Binding energy fixes the equilibrium temperature uniquely at a given radius.

```lean
theorem PhyslibStatisticalMechanics.Virial.residual_iff_theta {n θ B R : ℝ} (hn : 0 < n) (hR : 0 < R) :
  PhyslibStatisticalMechanics.Virial.residual n θ B R = 0 ↔
    θ = PhyslibStatisticalMechanics.Virial.virialTheta n B R
```

Hypotheses:

- `hn : 0 < n`
- `hR : 0 < R`

### `PhyslibStatisticalMechanics.Virial.residual_iff_radius`

Conversely the thermal energy fixes the equilibrium radius uniquely.

```lean
theorem PhyslibStatisticalMechanics.Virial.residual_iff_radius {n θ B R : ℝ} (hn : 0 < n) (hθ : 0 < θ)
  (hR : 0 < R) :
  PhyslibStatisticalMechanics.Virial.residual n θ B R = 0 ↔
    R = PhyslibStatisticalMechanics.Virial.virialRadius n B θ
```

Hypotheses:

- `hn : 0 < n`
- `hθ : 0 < θ`
- `hR : 0 < R`

### `PhyslibStatisticalMechanics.Virial.energy_at_balance`

The energy of an isolated virialised system equals minus its kinetic energy
and half its potential energy.

```lean
theorem PhyslibStatisticalMechanics.Virial.energy_at_balance {n θ B R : ℝ}
  (h : PhyslibStatisticalMechanics.Virial.residual n θ B R = 0) :
  PhyslibStatisticalMechanics.Virial.energy n θ B R =
      -PhyslibStatisticalMechanics.Virial.kinetic n θ ∧
    PhyslibStatisticalMechanics.Virial.energy n θ B R =
      PhyslibStatisticalMechanics.Virial.virialEnergy B R
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.Virial.residual n θ B R = 0`

### `PhyslibStatisticalMechanics.Virial.equilibrium`

An explicit parameterisation of the equilibrium sequence by positive θ.

```lean
theorem PhyslibStatisticalMechanics.Virial.equilibrium {n θ B : ℝ} (hn : 0 < n) (hB : 0 < B) (hθ : 0 < θ) :
  PhyslibStatisticalMechanics.Virial.residual n θ B
      (PhyslibStatisticalMechanics.Virial.virialRadius n B θ) =
    0
```

Hypotheses:

- `hn : 0 < n`
- `hB : 0 < B`
- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.Virial.equilibrium_deriv`

Heat capacity along the isolated equilibrium sequence in units of k_B.
The radius varies with θ while particle number and binding coefficient are fixed.

```lean
theorem PhyslibStatisticalMechanics.Virial.equilibrium_deriv {n θ B : ℝ} (hn : 0 < n) (hB : 0 < B)
  (hθ : 0 < θ) :
  HasDerivAt
    (fun t =>
      PhyslibStatisticalMechanics.Virial.energy n t B
        (PhyslibStatisticalMechanics.Virial.virialRadius n B t))
    (PhyslibStatisticalMechanics.Virial.capacity n) θ
```

Hypotheses:

- `hn : 0 < n`
- `hB : 0 < B`
- `hθ : 0 < θ`

### `PhyslibStatisticalMechanics.Virial.negative_heat_capacity`

Restoring physical temperature multiplies the thermal slope by k_B.

```lean
theorem PhyslibStatisticalMechanics.Virial.negative_heat_capacity {n B k T : ℝ} (hn : 0 < n) (hB : 0 < B)
  (hk : 0 < k) (hT : 0 < T) :
  HasDerivAt
      (fun t =>
        PhyslibStatisticalMechanics.Virial.energy n (k * t) B
          (PhyslibStatisticalMechanics.Virial.virialRadius n B (k * t)))
      (-(3 * n * k / 2)) T ∧
    -(3 * n * k / 2) < 0
```

Hypotheses:

- `hn : 0 < n`
- `hB : 0 < B`
- `hk : 0 < k`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.Virial.hotter_smaller`

Along the sequence the hotter configuration is smaller and has less energy.

```lean
theorem PhyslibStatisticalMechanics.Virial.hotter_smaller {n θ B θ' : ℝ} (hn : 0 < n) (hB : 0 < B)
  (hθ : 0 < θ) (hh : θ < θ') :
  PhyslibStatisticalMechanics.Virial.virialRadius n B θ' <
      PhyslibStatisticalMechanics.Virial.virialRadius n B θ ∧
    PhyslibStatisticalMechanics.Virial.energy n θ' B
        (PhyslibStatisticalMechanics.Virial.virialRadius n B θ') <
      PhyslibStatisticalMechanics.Virial.energy n θ B
        (PhyslibStatisticalMechanics.Virial.virialRadius n B θ)
```

Hypotheses:

- `hn : 0 < n`
- `hB : 0 < B`
- `hθ : 0 < θ`
- `hh : θ < θ'`
