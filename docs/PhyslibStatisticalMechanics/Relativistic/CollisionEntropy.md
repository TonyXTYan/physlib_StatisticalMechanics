# The relativistic Boltzmann H-theorem on a finite velocity set

Module `PhyslibStatisticalMechanics.Relativistic.CollisionEntropy`, source [`PhyslibStatisticalMechanics/Relativistic/CollisionEntropy.lean`](../../../PhyslibStatisticalMechanics/Relativistic/CollisionEntropy.lean).

A homogeneous gas has equally weighted momentum cells. Each channel
describes a reversible binary collision, listed once, with the same
non-negative rate coefficient in each direction. The classical collision
model uses products of incoming occupations (molecular chaos). Relativistic
kinematics enters through conservation of the entire four-momentum, with
rest energy included.

The sign and equality case of entropy production hold for an arbitrary
finite network. Monotonicity assumes a differentiable solution with
strictly positive occupations. For one elastic centre-of-momentum
channel we construct such a solution and obtain the exact relaxation
rate. This does not take a continuum limit or prove that all equilibria
of a sparse network are thermal.

### `PhyslibStatisticalMechanics.CollisionEntropy.Channel`

Forward direction: a,b → c,d. Reverse direction: c,d → a,b.

```lean
structure PhyslibStatisticalMechanics.CollisionEntropy.Channel.{u_1} (ι : Type u_1) : Type u_1
```

Definition:

```lean
structure Channel (ι : Type*) where
  a : ι
  b : ι
  c : ι
  d : ι
```

### `PhyslibStatisticalMechanics.CollisionEntropy.jump`

Change in the total one-particle observable in one forward event.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.jump.{u_1} {ι : Type u_1}
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (g : ι → ℝ) : ℝ
```

Definition:

```lean
def jump (r : Channel ι) (g : ι → ℝ) := g r.c + g r.d - (g r.a + g r.b)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.Conserves`

The on-shell collision constraint on the four-vectors. Requiring
individual momenta to lie on the future shell is separate.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.Conserves.{u_1} {ι : Type u_1}
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι)
  (p : ι → PhyslibStatisticalMechanics.MassShell.Four) : Prop
```

Definition:

```lean
def Conserves (r : Channel ι) (p : ι → Four) : Prop :=
  p r.a + p r.b = p r.c + p r.d
```

### `PhyslibStatisticalMechanics.CollisionEntropy.conserves_transform`

Conservation survives a common Lorentz transformation.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.conserves_transform.{u_1} {ι : Type u_1}
  {r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι}
  {p : ι → PhyslibStatisticalMechanics.MassShell.Four}
  (h : PhyslibStatisticalMechanics.CollisionEntropy.Conserves r p) (Λ : ↑(LorentzGroup 3)) :
  PhyslibStatisticalMechanics.CollisionEntropy.Conserves r fun i => (↑Λ).mulVec (p i)
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.CollisionEntropy.Conserves r p`

### `PhyslibStatisticalMechanics.CollisionEntropy.forward`

Forward pair product.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.forward.{u_1} {ι : Type u_1}
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (f : ι → ℝ) : ℝ
```

Definition:

```lean
def forward (r : Channel ι) (f : ι → ℝ) := f r.a * f r.b
```

### `PhyslibStatisticalMechanics.CollisionEntropy.reverse`

Reverse pair product.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.reverse.{u_1} {ι : Type u_1}
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (f : ι → ℝ) : ℝ
```

Definition:

```lean
def reverse (r : Channel ι) (f : ι → ℝ) := f r.c * f r.d
```

### `PhyslibStatisticalMechanics.CollisionEntropy.imbalance`

Departure from balance before multiplying by the rate coefficient.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.imbalance.{u_1} {ι : Type u_1}
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (f : ι → ℝ) : ℝ
```

Definition:

```lean
def imbalance (r : Channel ι) (f : ι → ℝ) := forward r f - reverse r f
```

### `PhyslibStatisticalMechanics.CollisionEntropy.detailed_balance`

The Maxwell–Jüttner occupation is balanced on each conserving
channel, in every frame.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.detailed_balance.{u_1} {ι : Type u_1}
  {r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι}
  {p : ι → PhyslibStatisticalMechanics.MassShell.Four}
  (h : PhyslibStatisticalMechanics.CollisionEntropy.Conserves r p) (β μ : ℝ)
  (u : PhyslibStatisticalMechanics.MassShell.Four) :
  (PhyslibStatisticalMechanics.CollisionEntropy.imbalance r fun i =>
      PhyslibStatisticalMechanics.MassShell.distribution β μ u (p i)) =
    0
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.CollisionEntropy.Conserves r p`

### `PhyslibStatisticalMechanics.CollisionEntropy.dissipation`

The sign of entropy production in one channel depends only on
its forward and reverse rates.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.dissipation (a b : ℝ) : ℝ
```

Definition:

```lean
def dissipation (a b : ℝ) := (a - b) * (log a - log b)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.dissipation_nonneg`

Non-negative production for positive forward and reverse rates.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.dissipation_nonneg {a b : ℝ} (ha : 0 < a)
  (hb : 0 < b) : 0 ≤ PhyslibStatisticalMechanics.CollisionEntropy.dissipation a b
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`

### `PhyslibStatisticalMechanics.CollisionEntropy.dissipation_zero_iff`

Production stops precisely at detailed balance.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.dissipation_zero_iff {a b : ℝ} (ha : 0 < a)
  (hb : 0 < b) : PhyslibStatisticalMechanics.CollisionEntropy.dissipation a b = 0 ↔ a = b
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`

### `PhyslibStatisticalMechanics.CollisionEntropy.change`

Each entry counts outgoing copies minus incoming copies of a cell.
This convention also handles collisions involving repeated indices.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.change.{u_1} {ι : Type u_1} [DecidableEq ι]
  (r : PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (i : ι) : ℝ
```

Definition:

```lean
def change [DecidableEq ι] (r : Channel ι) (i : ι) : ℝ :=
  jump r (fun j => if i = j then 1 else 0)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.net`

Gain minus loss for specified signed forward rates.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.net.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [Fintype κ] (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι)
  (rates : κ → ℝ) (i : ι) : ℝ
```

Definition:

```lean
def net [DecidableEq ι] [Fintype κ] (C : κ → Channel ι) (rates : κ → ℝ) (i : ι) :=
  ∑ k, rates k * change (C k) i
```

### `PhyslibStatisticalMechanics.CollisionEntropy.weak_form`

Weak form: summing changes cell by cell is the same as summing
the jumps of the observable over collision channels.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.weak_form.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ]
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (rates : κ → ℝ) (g : ι → ℝ) :
  ∑ i, g i * PhyslibStatisticalMechanics.CollisionEntropy.net C rates i =
    ∑ k, rates k * PhyslibStatisticalMechanics.CollisionEntropy.jump (C k) g
```

### `PhyslibStatisticalMechanics.CollisionEntropy.number_conservation`

Each event preserves the particle count.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.number_conservation.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ]
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (rates : κ → ℝ) :
  ∑ i, PhyslibStatisticalMechanics.CollisionEntropy.net C rates i = 0
```

### `PhyslibStatisticalMechanics.CollisionEntropy.four_conservation`

Conservation of energy and each momentum component for a network
of conserving collisions, independently of the occupation law.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.four_conservation.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι}
  {p : ι → PhyslibStatisticalMechanics.MassShell.Four}
  (hc : ∀ (k : κ), PhyslibStatisticalMechanics.CollisionEntropy.Conserves (C k) p) (rates : κ → ℝ)
  (j : PhyslibStatisticalMechanics.MassShell.Coord) :
  ∑ i, p i j * PhyslibStatisticalMechanics.CollisionEntropy.net C rates i = 0
```

Hypotheses:

- `hc : ∀ (k : κ), PhyslibStatisticalMechanics.CollisionEntropy.Conserves (C k) p`

### `PhyslibStatisticalMechanics.CollisionEntropy.rates`

Reversible classical collision rates.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.rates.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (w : κ → ℝ) (f : ι → ℝ) (k : κ) :
  ℝ
```

Definition:

```lean
def rates (C : κ → Channel ι) (w : κ → ℝ) (f : ι → ℝ) (k : κ) :=
  w k * imbalance (C k) f
```

### `PhyslibStatisticalMechanics.CollisionEntropy.H`

Boltzmann H, up to the particle count. With k_B = 1, entropy is −H.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.H.{u_1} {ι : Type u_1} [Fintype ι] (f : ι → ℝ) : ℝ
```

Definition:

```lean
def H (f : ι → ℝ) := ∑ i, (f i * log (f i) - f i)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.production`

Entropy production summed once per reversible channel.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.production.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype κ] (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (w : κ → ℝ)
  (f : ι → ℝ) : ℝ
```

Definition:

```lean
def production (C : κ → Channel ι) (w : κ → ℝ) (f : ι → ℝ) :=
  ∑ k, w k * dissipation (forward (C k) f) (reverse (C k) f)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.Solves`

Differential form of the finite Boltzmann equation at one time.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.Solves.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [Fintype κ] (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι)
  (w : κ → ℝ) (f : ℝ → ι → ℝ) (t : ℝ) : Prop
```

Definition:

```lean
def Solves (C : κ → Channel ι) (w : κ → ℝ) (f : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun s => f s i) (net C (rates C w (f t)) i) t
```

### `PhyslibStatisticalMechanics.CollisionEntropy.stationary`

The equilibrium distribution solves the full network equation.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.stationary.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [DecidableEq ι] [Fintype κ] {C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι}
  {p : ι → PhyslibStatisticalMechanics.MassShell.Four}
  (hc : ∀ (k : κ), PhyslibStatisticalMechanics.CollisionEntropy.Conserves (C k) p) (w : κ → ℝ)
  (β μ : ℝ) (u : PhyslibStatisticalMechanics.MassShell.Four) (t : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.Solves C w
    (fun x i => PhyslibStatisticalMechanics.MassShell.distribution β μ u (p i)) t
```

Hypotheses:

- `hc : ∀ (k : κ), PhyslibStatisticalMechanics.CollisionEntropy.Conserves (C k) p`

### `PhyslibStatisticalMechanics.CollisionEntropy.production_nonneg`

Non-negative total production, including inactive channels.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.production_nonneg.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype κ] {w : κ → ℝ} {f : ι → ℝ}
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (hw : ∀ (k : κ), 0 ≤ w k)
  (hf : ∀ (i : ι), 0 < f i) : 0 ≤ PhyslibStatisticalMechanics.CollisionEntropy.production C w f
```

Hypotheses:

- `hw : ∀ (k : κ), 0 ≤ w k`
- `hf : ∀ (i : ι), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.production_zero_iff`

With positive coefficients, zero production is equivalent to
detailed balance on every channel.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.production_zero_iff.{u_1, u_2} {ι : Type u_1}
  {κ : Type u_2} [Fintype κ] {w : κ → ℝ} {f : ι → ℝ}
  (C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι) (hw : ∀ (k : κ), 0 < w k)
  (hf : ∀ (i : ι), 0 < f i) :
  PhyslibStatisticalMechanics.CollisionEntropy.production C w f = 0 ↔
    ∀ (k : κ), PhyslibStatisticalMechanics.CollisionEntropy.imbalance (C k) f = 0
```

Hypotheses:

- `hw : ∀ (k : κ), 0 < w k`
- `hf : ∀ (i : ι), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.H_derivative`

The exact instantaneous derivative along any positive solution.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.H_derivative.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ]
  {C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι} {w : κ → ℝ} {F : ℝ → ι → ℝ}
  {t : ℝ} (hs : PhyslibStatisticalMechanics.CollisionEntropy.Solves C w F t)
  (hp : ∀ (i : ι), 0 < F t i) :
  HasDerivAt (fun s => PhyslibStatisticalMechanics.CollisionEntropy.H (F s))
    (-PhyslibStatisticalMechanics.CollisionEntropy.production C w (F t)) t
```

Hypotheses:

- `hs : PhyslibStatisticalMechanics.CollisionEntropy.Solves C w F t`
- `hp : ∀ (i : ι), 0 < F t i`

### `PhyslibStatisticalMechanics.CollisionEntropy.H_antitone`

H never increases on an interval supporting a positive solution.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.H_antitone.{u_1, u_2} {ι : Type u_1} {κ : Type u_2}
  [Fintype ι] [DecidableEq ι] [Fintype κ]
  {C : κ → PhyslibStatisticalMechanics.CollisionEntropy.Channel ι} {w : κ → ℝ} {F : ℝ → ι → ℝ}
  {D : Set ℝ} (hd : Convex ℝ D) (hw : ∀ (k : κ), 0 ≤ w k)
  (hs : ∀ t ∈ D, PhyslibStatisticalMechanics.CollisionEntropy.Solves C w F t)
  (hp : ∀ t ∈ D, ∀ (i : ι), 0 < F t i) :
  AntitoneOn (fun t => PhyslibStatisticalMechanics.CollisionEntropy.H (F t)) D
```

Hypotheses:

- `hd : Convex ℝ D`
- `hw : ∀ (k : κ), 0 ≤ w k`
- `hs : ∀ t ∈ D, PhyslibStatisticalMechanics.CollisionEntropy.Solves C w F t`
- `hp : ∀ t ∈ D, ∀ (i : ι), 0 < F t i`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel`

Four momentum cells at equal angular weight. The centre-of-momentum
collision turns the pair along the x-axis into the pair along the y-axis.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel :
  PhyslibStatisticalMechanics.CollisionEntropy.Channel (Fin 4)
```

Definition:

```lean
def channel : Channel (Fin 4) := ⟨0, 1, 2, 3⟩
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.beams`

The momentum magnitude p is common to all four beams.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.beams (m p : ℝ) :
  Fin 4 → PhyslibStatisticalMechanics.MassShell.Four
```

Definition:

```lean
def beams (m p : ℝ) : Fin 4 → Four :=
  let E := energy (m^2) p
  ![components E p 0 0, components E (-p) 0 0, components E 0 p 0, components E 0 (-p) 0]
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.on_shell`

The four cells have positive energy and the same rest mass.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.on_shell (m : ℝ) {p : ℝ} (hp : 0 < p)
  (i : Fin 4) :
  PhyslibStatisticalMechanics.MassShell.pair
        (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.beams m p i)
        (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.beams m p i) =
      m ^ 2 ∧
    0 <
      PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.beams m p i
        PhyslibStatisticalMechanics.MassShell.time
```

Hypotheses:

- `hp : 0 < p`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.elastic`

The channel conserves energy and momentum, also after any common
Lorentz transformation by `conserves_transform`.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.elastic (m p : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.Conserves
    PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel
    (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.beams m p)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State`

Occupations in the order +x, −x, +y, −y.

```lean
abbrev PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State : Type
```

Definition:

```lean
abbrev State := Fin 4 → ℝ
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.shift`

A net amount u of scattering from the first pair into the second.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.shift
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (u : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State
```

Definition:

```lean
def shift (f : State) (u : ℝ) : State :=
  ![f 0 - u, f 1 - u, f 2 + u, f 3 + u]
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count`

The number of particles, in the same cell units as f.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) : ℝ
```

Definition:

```lean
def count (f : State) := f 0 + f 1 + f 2 + f 3
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.transfer`

The signed transferred amount at time t.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.transfer
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (w t : ℝ) : ℝ
```

Definition:

```lean
def transfer (f : State) (w t : ℝ) :=
  imbalance channel f / count f * (1 - exp (-(w * count f * t)))
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve`

Time evolution of a single reverse pair of reactions.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (w t : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State
```

Definition:

```lean
def evolve (f : State) (w t : ℝ) := shift f (transfer f w t)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint`

Endpoint of the relaxation curve for strictly positive rates.

```lean
def PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) :
  PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State
```

Definition:

```lean
def endpoint (f : State) := shift f (imbalance channel f / count f)
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count_pos`

A non-empty positive beam population has positive total count.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count_pos
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} (hf : ∀ (i : Fin 4), 0 < f i) :
  0 < PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count f
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count_shift`

A finite transfer preserves particle count.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count_shift
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (u : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count
      (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.shift f u) =
    PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count f
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.momentum_shift`

A finite transfer preserves the full four-momentum.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.momentum_shift
  {p : Fin 4 → PhyslibStatisticalMechanics.MassShell.Four}
  (h :
    PhyslibStatisticalMechanics.CollisionEntropy.Conserves
      PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel p)
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (u : ℝ)
  (j : PhyslibStatisticalMechanics.MassShell.Coord) :
  ∑ i, p i j * PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.shift f u i = ∑ i, p i j * f i
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.CollisionEntropy.Conserves PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel p`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.imbalance_shift`

The quadratic terms cancel, so the imbalance is affine in u.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.imbalance_shift
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (u : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.imbalance
      PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel
      (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.shift f u) =
    PhyslibStatisticalMechanics.CollisionEntropy.imbalance
        PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel f -
      PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count f * u
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint_balance`

The endpoint is a detailed balance state.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint_balance
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} (hf : ∀ (i : Fin 4), 0 < f i) :
  PhyslibStatisticalMechanics.CollisionEntropy.imbalance
      PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel
      (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint f) =
    0
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint_pos`

All four final populations are positive.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint_pos
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} (hf : ∀ (i : Fin 4), 0 < f i)
  (i : Fin 4) : 0 < PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint f i
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.interpolate`

At non-negative times the solution is between the initial and
balanced states, with exponentially decaying initial contribution.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.interpolate
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (w t : ℝ) (i : Fin 4) :
  PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w t i =
    Real.exp (-(w * PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count f * t)) * f i +
      (1 - Real.exp (-(w * PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count f * t))) *
        PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint f i
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve_pos`

This is a strictly positive solution for every non-negative time.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve_pos
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} {t w : ℝ}
  (hf : ∀ (i : Fin 4), 0 < f i) (hw : 0 ≤ w) (ht : 0 ≤ t) (i : Fin 4) :
  0 < PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w t i
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`
- `hw : 0 ≤ w`
- `ht : 0 ≤ t`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.initial`

At t = 0 no particles have been transferred.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.initial
  (f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State) (w : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w 0 = f
```

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.exact_decay`

The rate of approach to equilibrium is w times the conserved count.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.exact_decay
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} (hf : ∀ (i : Fin 4), 0 < f i)
  (w t : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.imbalance
      PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel
      (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w t) =
    PhyslibStatisticalMechanics.CollisionEntropy.imbalance
        PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel f *
      Real.exp (-(w * PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.count f * t))
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.solves`

Exact solution of the network equation with one elastic channel.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.solves
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} (hf : ∀ (i : Fin 4), 0 < f i)
  (w t : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.Solves
    (fun x => PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel) (fun x => w)
    (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w) t
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.production_eq`

The production displayed for the four incident populations.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.production_eq
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} (hf : ∀ (i : Fin 4), 0 < f i)
  (w : ℝ) :
  PhyslibStatisticalMechanics.CollisionEntropy.production
      (fun x => PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel) (fun x => w) f =
    w * (f 0 * f 1 - f 2 * f 3) * Real.log (f 0 * f 1 / (f 2 * f 3))
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.H_decreases`

H is non-increasing on the entire physical time domain.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.H_decreases
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} {w : ℝ}
  (hf : ∀ (i : Fin 4), 0 < f i) (hw : 0 ≤ w) :
  AntitoneOn
    (fun t =>
      PhyslibStatisticalMechanics.CollisionEntropy.H
        (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w t))
    (Set.Ici 0)
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`
- `hw : 0 ≤ w`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.H_strict`

Away from detailed balance, H falls strictly at all finite times.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.H_strict
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} {w : ℝ}
  (hf : ∀ (i : Fin 4), 0 < f i) (hw : 0 < w)
  (h :
    PhyslibStatisticalMechanics.CollisionEntropy.imbalance
        PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel f ≠
      0) :
  StrictAntiOn
    (fun t =>
      PhyslibStatisticalMechanics.CollisionEntropy.H
        (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w t))
    (Set.Ici 0)
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`
- `hw : 0 < w`
- `h : PhyslibStatisticalMechanics.CollisionEntropy.imbalance PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.channel f ≠ 0`

### `PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.tendsto_endpoint`

The solution tends to its balanced endpoint as t tends to infinity.

```lean
theorem PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.tendsto_endpoint
  {f : PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.State} {w : ℝ}
  (hf : ∀ (i : Fin 4), 0 < f i) (hw : 0 < w) :
  Filter.Tendsto (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.evolve f w) Filter.atTop
    (nhds (PhyslibStatisticalMechanics.CollisionEntropy.FourBeam.endpoint f))
```

Hypotheses:

- `hf : ∀ (i : Fin 4), 0 < f i`
- `hw : 0 < w`
