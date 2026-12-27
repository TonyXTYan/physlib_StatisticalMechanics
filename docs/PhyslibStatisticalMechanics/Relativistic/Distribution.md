# Equilibrium on the future mass shell

Module `PhyslibStatisticalMechanics.Relativistic.Distribution`, source [`PhyslibStatisticalMechanics/Relativistic/Distribution.lean`](../../../PhyslibStatisticalMechanics/Relativistic/Distribution.lean).

Take c = k_B = 1 and metric signature (+,−,−,−). Temperature and chemical
potential are local rest-frame quantities. A passive boost of rapidity b
changes the fluid rapidity y to y−b. The occupation is a scalar, whereas
a coordinate momentum cell changes volume by E′/E.

We use Physlib's Lorentz group for the scalar statement and its boost
along the first axis for the change of variables. The integral theorem
uses Lebesgue measure on three-momentum and assumes integrability in the
two charts. It includes massless particles. The line through zero
transverse momentum, on which the massless energy has a cusp at zero,
is a null set. No factors of 2, spin or 2π are put into the measure.

### `PhyslibStatisticalMechanics.MassShell.Coord`

One time coordinate and three space coordinates in Physlib's order.

```lean
abbrev PhyslibStatisticalMechanics.MassShell.Coord : Type
```

Definition:

```lean
abbrev Coord := Fin 1 ⊕ Fin 3
```

### `PhyslibStatisticalMechanics.MassShell.Four`

Contravariant components.

```lean
abbrev PhyslibStatisticalMechanics.MassShell.Four : Type
```

Definition:

```lean
abbrev Four := Coord → ℝ
```

### `PhyslibStatisticalMechanics.MassShell.time`

Time index.

```lean
abbrev PhyslibStatisticalMechanics.MassShell.time : PhyslibStatisticalMechanics.MassShell.Coord
```

Definition:

```lean
abbrev time : Coord := Sum.inl 0
```

### `PhyslibStatisticalMechanics.MassShell.axis`

First spatial index.

```lean
abbrev PhyslibStatisticalMechanics.MassShell.axis : PhyslibStatisticalMechanics.MassShell.Coord
```

Definition:

```lean
abbrev axis : Coord := Sum.inr 0
```

### `PhyslibStatisticalMechanics.MassShell.pair`

The Minkowski inner product. For a unit future fluid velocity u,
pair u p is the particle energy in the fluid rest frame.

```lean
def PhyslibStatisticalMechanics.MassShell.pair (u p : PhyslibStatisticalMechanics.MassShell.Four) : ℝ
```

Definition:

```lean
def pair (u p : Four) := u ⬝ᵥ minkowskiMatrix *ᵥ p
```

### `PhyslibStatisticalMechanics.MassShell.pair_transform`

All Lorentz transformations preserve the energy measured by a
comoving observer when observer and momentum are transformed together.

```lean
theorem PhyslibStatisticalMechanics.MassShell.pair_transform (Λ : ↑(LorentzGroup 3))
  (u p : PhyslibStatisticalMechanics.MassShell.Four) :
  PhyslibStatisticalMechanics.MassShell.pair ((↑Λ).mulVec u) ((↑Λ).mulVec p) =
    PhyslibStatisticalMechanics.MassShell.pair u p
```

### `PhyslibStatisticalMechanics.MassShell.pair_add`

The contraction is linear in the particle momentum.

```lean
theorem PhyslibStatisticalMechanics.MassShell.pair_add
  (u p q : PhyslibStatisticalMechanics.MassShell.Four) :
  PhyslibStatisticalMechanics.MassShell.pair u (p + q) =
    PhyslibStatisticalMechanics.MassShell.pair u p + PhyslibStatisticalMechanics.MassShell.pair u q
```

### `PhyslibStatisticalMechanics.MassShell.distribution`

Classical occupation at proper inverse temperature β, including rest
energy in μ. It is a phase-space density, not a probability per d³p.

```lean
def PhyslibStatisticalMechanics.MassShell.distribution (β μ : ℝ)
  (u p : PhyslibStatisticalMechanics.MassShell.Four) : ℝ
```

Definition:

```lean
def distribution (β μ : ℝ) (u p : Four) := exp (β * (μ - pair u p))
```

### `PhyslibStatisticalMechanics.MassShell.scalar`

The gas occupation is unchanged under a change of frame.

```lean
theorem PhyslibStatisticalMechanics.MassShell.scalar (Λ : ↑(LorentzGroup 3)) (β μ : ℝ)
  (u p : PhyslibStatisticalMechanics.MassShell.Four) :
  PhyslibStatisticalMechanics.MassShell.distribution β μ ((↑Λ).mulVec u) ((↑Λ).mulVec p) =
    PhyslibStatisticalMechanics.MassShell.distribution β μ u p
```

### `PhyslibStatisticalMechanics.MassShell.components`

Four components displayed as (energy, longitudinal, transverse pair).

```lean
def PhyslibStatisticalMechanics.MassShell.components (E x y z : ℝ) :
  PhyslibStatisticalMechanics.MassShell.Four
```

Definition:

```lean
def components (E x y z : ℝ) : Four := Sum.elim (fun _ => E) ![x, y, z]
```

### `PhyslibStatisticalMechanics.MassShell.pair_components`

Component form of the mass-shell quadratic expression.

```lean
theorem PhyslibStatisticalMechanics.MassShell.pair_components (E x y z E' x' y' z' : ℝ) :
  PhyslibStatisticalMechanics.MassShell.pair
      (PhyslibStatisticalMechanics.MassShell.components E x y z)
      (PhyslibStatisticalMechanics.MassShell.components E' x' y' z') =
    E * E' - x * x' - y * y' - z * z'
```

### `PhyslibStatisticalMechanics.MassShell.boost`

A passive boost along the first axis, parametrised by rapidity.

```lean
def PhyslibStatisticalMechanics.MassShell.boost (b : ℝ) : ↑(LorentzGroup 3)
```

Definition:

```lean
def boost (b : ℝ) : LorentzGroup 3 :=
  LorentzGroup.boost 0 (tanh b) (abs_lt.mpr ⟨neg_one_lt_tanh b, tanh_lt_one b⟩)
```

### `PhyslibStatisticalMechanics.MassShell.boost_components`

The explicit transformation of energy and momentum from the matrix action.

```lean
theorem PhyslibStatisticalMechanics.MassShell.boost_components (b E x y z : ℝ) :
  (↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec
      (PhyslibStatisticalMechanics.MassShell.components E x y z) =
    PhyslibStatisticalMechanics.MassShell.components (Real.cosh b * E - Real.sinh b * x)
      (Real.cosh b * x - Real.sinh b * E) y z
```

### `PhyslibStatisticalMechanics.MassShell.velocity`

Unit four-velocity at rapidity y in the laboratory.

```lean
def PhyslibStatisticalMechanics.MassShell.velocity (y : ℝ) : PhyslibStatisticalMechanics.MassShell.Four
```

Definition:

```lean
def velocity (y : ℝ) := components (cosh y) (sinh y) 0 0
```

### `PhyslibStatisticalMechanics.MassShell.velocity_unit`

The velocity has unit timelike norm.

```lean
theorem PhyslibStatisticalMechanics.MassShell.velocity_unit (y : ℝ) :
  PhyslibStatisticalMechanics.MassShell.pair (PhyslibStatisticalMechanics.MassShell.velocity y)
      (PhyslibStatisticalMechanics.MassShell.velocity y) =
    1
```

### `PhyslibStatisticalMechanics.MassShell.boost_velocity`

Fluid rapidities subtract under the same passive boost as the particle.

```lean
theorem PhyslibStatisticalMechanics.MassShell.boost_velocity (b y : ℝ) :
  (↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec
      (PhyslibStatisticalMechanics.MassShell.velocity y) =
    PhyslibStatisticalMechanics.MassShell.velocity (y - b)
```

### `PhyslibStatisticalMechanics.MassShell.measured_energy`

Rest-frame energy in laboratory coordinates.

```lean
theorem PhyslibStatisticalMechanics.MassShell.measured_energy (y E x r s : ℝ) :
  PhyslibStatisticalMechanics.MassShell.pair (PhyslibStatisticalMechanics.MassShell.velocity y)
      (PhyslibStatisticalMechanics.MassShell.components E x r s) =
    Real.cosh y * E - Real.sinh y * x
```

### `PhyslibStatisticalMechanics.MassShell.energy`

The positive-root dispersion relation. a is m² + |p_perp|².

```lean
def PhyslibStatisticalMechanics.MassShell.energy (a x : ℝ) : ℝ
```

Definition:

```lean
def energy (a x : ℝ) := √(a + x^2)
```

### `PhyslibStatisticalMechanics.MassShell.longitudinal`

The transformed first component of the three-momentum on shell.

```lean
def PhyslibStatisticalMechanics.MassShell.longitudinal (a b x : ℝ) : ℝ
```

Definition:

```lean
def longitudinal (a b x : ℝ) := cosh b * x - sinh b * energy a x
```

### `PhyslibStatisticalMechanics.MassShell.energy_sq`

The dispersion relation after squaring.

```lean
theorem PhyslibStatisticalMechanics.MassShell.energy_sq {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
  PhyslibStatisticalMechanics.MassShell.energy a x ^ 2 = a + x ^ 2
```

Hypotheses:

- `ha : 0 ≤ a`

### `PhyslibStatisticalMechanics.MassShell.energy_boost`

The transformed energy is on the same future shell. Includes the
massless limit and the zero vector by continuity.

```lean
theorem PhyslibStatisticalMechanics.MassShell.energy_boost {a : ℝ} (ha : 0 ≤ a) (b x : ℝ) :
  PhyslibStatisticalMechanics.MassShell.energy a
      (PhyslibStatisticalMechanics.MassShell.longitudinal a b x) =
    Real.cosh b * PhyslibStatisticalMechanics.MassShell.energy a x - Real.sinh b * x
```

Hypotheses:

- `ha : 0 ≤ a`

### `PhyslibStatisticalMechanics.MassShell.inverse`

Each transverse slice is mapped bijectively to itself.

```lean
theorem PhyslibStatisticalMechanics.MassShell.inverse {a : ℝ} (ha : 0 ≤ a) (b : ℝ) :
  Function.LeftInverse (PhyslibStatisticalMechanics.MassShell.longitudinal a (-b))
    (PhyslibStatisticalMechanics.MassShell.longitudinal a b)
```

Hypotheses:

- `ha : 0 ≤ a`

### `PhyslibStatisticalMechanics.MassShell.jacobian`

The longitudinal derivative is the entire spatial Jacobian, since
the transverse coordinates are unchanged.

```lean
theorem PhyslibStatisticalMechanics.MassShell.jacobian {a : ℝ} (ha : 0 ≤ a) (b x : ℝ)
  (hx : 0 < PhyslibStatisticalMechanics.MassShell.energy a x) :
  HasDerivAt (PhyslibStatisticalMechanics.MassShell.longitudinal a b)
    (PhyslibStatisticalMechanics.MassShell.energy a
        (PhyslibStatisticalMechanics.MassShell.longitudinal a b x) /
      PhyslibStatisticalMechanics.MassShell.energy a x)
    x
```

Hypotheses:

- `ha : 0 ≤ a`
- `hx : 0 < PhyslibStatisticalMechanics.MassShell.energy a x`

### `PhyslibStatisticalMechanics.MassShell.integral_axis`

On a slice of positive transverse mass, d p′/E′ = d p/E
as a change of variables for integrals on the whole line.

```lean
theorem PhyslibStatisticalMechanics.MassShell.integral_axis.{u_1} {a : ℝ} {V : Type u_1}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (ha : 0 < a) (b : ℝ) (f : ℝ → V) :
  ∫ (x : ℝ),
      (PhyslibStatisticalMechanics.MassShell.energy a x)⁻¹ •
        f (PhyslibStatisticalMechanics.MassShell.longitudinal a b x) =
    ∫ (x : ℝ), (PhyslibStatisticalMechanics.MassShell.energy a x)⁻¹ • f x
```

Hypotheses:

- `ha : 0 < a`

### `PhyslibStatisticalMechanics.MassShell.Spatial`

Three-momentum, transverse pair followed by longitudinal coordinate.

```lean
abbrev PhyslibStatisticalMechanics.MassShell.Spatial : Type
```

Definition:

```lean
abbrev Spatial := (ℝ × ℝ) × ℝ
```

### `PhyslibStatisticalMechanics.MassShell.point`

The shell parametrised by the laboratory three-momentum.

```lean
def PhyslibStatisticalMechanics.MassShell.point (m : ℝ)
  (q : PhyslibStatisticalMechanics.MassShell.Spatial) : PhyslibStatisticalMechanics.MassShell.Four
```

Definition:

```lean
def point (m : ℝ) (q : Spatial) : Four :=
  components (energy (m^2 + q.1.1^2 + q.1.2^2) q.2) q.2 q.1.1 q.1.2
```

### `PhyslibStatisticalMechanics.MassShell.point_mass`

The parametrisation satisfies the mass-shell equation.

```lean
theorem PhyslibStatisticalMechanics.MassShell.point_mass (m : ℝ)
  (q : PhyslibStatisticalMechanics.MassShell.Spatial) :
  PhyslibStatisticalMechanics.MassShell.pair (PhyslibStatisticalMechanics.MassShell.point m q)
      (PhyslibStatisticalMechanics.MassShell.point m q) =
    m ^ 2
```

### `PhyslibStatisticalMechanics.MassShell.point_boost`

A boost preserves the future branch as well as the mass.

```lean
theorem PhyslibStatisticalMechanics.MassShell.point_boost (m b : ℝ)
  (q : PhyslibStatisticalMechanics.MassShell.Spatial) :
  (↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec
      (PhyslibStatisticalMechanics.MassShell.point m q) =
    PhyslibStatisticalMechanics.MassShell.point m
      (q.1,
        PhyslibStatisticalMechanics.MassShell.longitudinal (m ^ 2 + q.1.1 ^ 2 + q.1.2 ^ 2) b q.2)
```

### `PhyslibStatisticalMechanics.MassShell.boosted_distribution`

The scalar equilibrium in rapidity coordinates. Both the gas
and the measuring frame may be moving along the first axis.

```lean
theorem PhyslibStatisticalMechanics.MassShell.boosted_distribution (β μ b y : ℝ)
  (p : PhyslibStatisticalMechanics.MassShell.Four) :
  PhyslibStatisticalMechanics.MassShell.distribution β μ
      (PhyslibStatisticalMechanics.MassShell.velocity (y - b))
      ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p) =
    PhyslibStatisticalMechanics.MassShell.distribution β μ
      (PhyslibStatisticalMechanics.MassShell.velocity y) p
```

### `PhyslibStatisticalMechanics.MassShell.measured_ge_mass`

Any comoving energy on the future shell is bounded below by the rest
mass. This supplies the domain of the Bose distribution when μ < m.

```lean
theorem PhyslibStatisticalMechanics.MassShell.measured_ge_mass (m y : ℝ)
  (q : PhyslibStatisticalMechanics.MassShell.Spatial) :
  m ≤
    PhyslibStatisticalMechanics.MassShell.pair (PhyslibStatisticalMechanics.MassShell.velocity y)
      (PhyslibStatisticalMechanics.MassShell.point m q)
```

### `PhyslibStatisticalMechanics.MassShell.weighted`

Density relative to d³p of the integral of f against d³p/E.

```lean
def PhyslibStatisticalMechanics.MassShell.weighted.{u_1} {V : Type u_1} [SMul ℝ V] (m : ℝ)
  (f : PhyslibStatisticalMechanics.MassShell.Four → V)
  (q : PhyslibStatisticalMechanics.MassShell.Spatial) : V
```

Definition:

```lean
def weighted {V : Type*} [SMul ℝ V] (m : ℝ) (f : Four → V) (q : Spatial) : V :=
  (point m q time)⁻¹ • f (point m q)
```

### `PhyslibStatisticalMechanics.MassShell.integral_boost`

Boost invariance of the mass-shell measure. Integrability is required
in both charts for Fubini's theorem. The result also applies to vector moments.

```lean
theorem PhyslibStatisticalMechanics.MassShell.integral_boost.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [NormedSpace ℝ V] (m b : ℝ) (f : PhyslibStatisticalMechanics.MassShell.Four → V)
  (h :
    MeasureTheory.Integrable (PhyslibStatisticalMechanics.MassShell.weighted m f)
      MeasureTheory.volume)
  (h' :
    MeasureTheory.Integrable
      (PhyslibStatisticalMechanics.MassShell.weighted m fun p =>
        f ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p))
      MeasureTheory.volume) :
  ∫ (q : PhyslibStatisticalMechanics.MassShell.Spatial),
      PhyslibStatisticalMechanics.MassShell.weighted m
        (fun p => f ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p)) q =
    ∫ (q : PhyslibStatisticalMechanics.MassShell.Spatial),
      PhyslibStatisticalMechanics.MassShell.weighted m f q
```

Hypotheses:

- `h : MeasureTheory.Integrable (PhyslibStatisticalMechanics.MassShell.weighted m f) MeasureTheory.volume`
- `h' : MeasureTheory.Integrable (PhyslibStatisticalMechanics.MassShell.weighted m fun p => f ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p)) MeasureTheory.volume`

### `PhyslibStatisticalMechanics.MassShell.rest_weight`

In the rest frame, the weight used for Maxwell–Jüttner moments
is recovered after separating the momentum-independent fugacity factor.
The dimensionless momentum is p/m.

```lean
theorem PhyslibStatisticalMechanics.MassShell.rest_weight {m : ℝ} (hm : 0 < m) (β μ x : ℝ) :
  PhyslibStatisticalMechanics.MassShell.distribution β μ
      (PhyslibStatisticalMechanics.MassShell.velocity 0)
      (PhyslibStatisticalMechanics.MassShell.point m ((0, 0), m * x)) =
    Real.exp (β * (μ - m)) * PhyslibStatisticalMechanics.Juttner.weight (β * m) x
```

Hypotheses:

- `hm : 0 < m`
