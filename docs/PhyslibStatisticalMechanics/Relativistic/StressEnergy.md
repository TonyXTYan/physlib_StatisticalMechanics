# Current and stress-energy from the distribution

Module `PhyslibStatisticalMechanics.Relativistic.StressEnergy`, source [`PhyslibStatisticalMechanics/Relativistic/StressEnergy.lean`](../../../PhyslibStatisticalMechanics/Relativistic/StressEnergy.lean).

With c = 1, contravariant indices and signature (+,−,−,−), integrate
p and p ⊗ p against f d³p/E. The scalar transformation of f and the
integrability of the two moments in each frame are inputs. The change
of variables gives their vector and tensor transformation laws for an
axial boost.

For a rest-frame occupation depending only on energy, reflections and
cyclic permutations of momentum coordinates force the current and
stress-energy into perfect-fluid form. No collision law or equation of
state is needed. The trace then fixes the pressure of a massless gas.

### `PhyslibStatisticalMechanics.StressEnergy.Tensor`

A rank-two contravariant tensor in the same coordinates as the momentum.

```lean
abbrev PhyslibStatisticalMechanics.StressEnergy.Tensor : Type
```

Definition:

```lean
abbrev Tensor := Matrix Coord Coord ℝ
```

### `PhyslibStatisticalMechanics.StressEnergy.FiniteMoment`

Integrability of a vector or tensor moment against d³p/E. The matrix
norm used for rank two is the maximum of the absolute entries.

```lean
abbrev PhyslibStatisticalMechanics.StressEnergy.FiniteMoment.{u_1} {V : Type u_1} [NormedAddCommGroup V]
  [NormedSpace ℝ V] (m : ℝ) (F : PhyslibStatisticalMechanics.MassShell.Four → V) : Prop
```

Definition:

```lean
abbrev FiniteMoment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℝ) (F : Four → V) : Prop := Integrable (weighted m F)
```

### `PhyslibStatisticalMechanics.StressEnergy.flow`

Integrand for the current before the mass-shell weight.

```lean
def PhyslibStatisticalMechanics.StressEnergy.flow (f : PhyslibStatisticalMechanics.MassShell.Four → ℝ)
  (p : PhyslibStatisticalMechanics.MassShell.Four) : PhyslibStatisticalMechanics.MassShell.Four
```

Definition:

```lean
def flow (f : Four → ℝ) (p : Four) : Four := f p • p
```

### `PhyslibStatisticalMechanics.StressEnergy.flux`

Integrand for the stress before the mass-shell weight.

```lean
def PhyslibStatisticalMechanics.StressEnergy.flux (f : PhyslibStatisticalMechanics.MassShell.Four → ℝ)
  (p : PhyslibStatisticalMechanics.MassShell.Four) : PhyslibStatisticalMechanics.StressEnergy.Tensor
```

Definition:

```lean
def flux (f : Four → ℝ) (p : Four) : Tensor := f p • vecMulVec p p
```

### `PhyslibStatisticalMechanics.StressEnergy.current`

The number current N.

```lean
def PhyslibStatisticalMechanics.StressEnergy.current (m : ℝ)
  (f : PhyslibStatisticalMechanics.MassShell.Four → ℝ) : PhyslibStatisticalMechanics.MassShell.Four
```

Definition:

```lean
def current (m : ℝ) (f : Four → ℝ) : Four := ∫ q, weighted m (flow f) q
```

### `PhyslibStatisticalMechanics.StressEnergy.stress`

The stress-energy tensor T.

```lean
def PhyslibStatisticalMechanics.StressEnergy.stress (m : ℝ)
  (f : PhyslibStatisticalMechanics.MassShell.Four → ℝ) :
  PhyslibStatisticalMechanics.StressEnergy.Tensor
```

Definition:

```lean
def stress (m : ℝ) (f : Four → ℝ) : Tensor := ∫ q, weighted m (flux f) q
```

### `PhyslibStatisticalMechanics.StressEnergy.current_transform`

The first moment transforms as N′ = ΛN.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.current_transform {m b : ℝ}
  {f g : PhyslibStatisticalMechanics.MassShell.Four → ℝ}
  (h :
    ∀ (p : Fin 1 ⊕ Fin 3 → ℝ),
      g ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p) = f p)
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flow f))
  (hg :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flow g)) :
  PhyslibStatisticalMechanics.StressEnergy.current m g =
    (↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec
      (PhyslibStatisticalMechanics.StressEnergy.current m f)
```

Hypotheses:

- `h : ∀ (p : Fin 1 ⊕ Fin 3 → ℝ), g ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p) = f p`
- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flow f)`
- `hg : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flow g)`

### `PhyslibStatisticalMechanics.StressEnergy.stress_transform`

The second moment transforms as T′ = Λ T Λᵀ.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.stress_transform {m b : ℝ}
  {f g : PhyslibStatisticalMechanics.MassShell.Four → ℝ}
  (h :
    ∀ (p : Fin 1 ⊕ Fin 3 → ℝ),
      g ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p) = f p)
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux f))
  (hg :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux g)) :
  PhyslibStatisticalMechanics.StressEnergy.stress m g =
    ↑(PhyslibStatisticalMechanics.MassShell.boost b) *
        PhyslibStatisticalMechanics.StressEnergy.stress m f *
      (↑(PhyslibStatisticalMechanics.MassShell.boost b)).transpose
```

Hypotheses:

- `h : ∀ (p : Fin 1 ⊕ Fin 3 → ℝ), g ((↑(PhyslibStatisticalMechanics.MassShell.boost b)).mulVec p) = f p`
- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux f)`
- `hg : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux g)`

### `PhyslibStatisticalMechanics.StressEnergy.perfect`

Perfect-fluid form in terms of proper energy density, pressure and
a unit timelike four-velocity.

```lean
def PhyslibStatisticalMechanics.StressEnergy.perfect (ε P : ℝ)
  (u : PhyslibStatisticalMechanics.MassShell.Four) : PhyslibStatisticalMechanics.StressEnergy.Tensor
```

Definition:

```lean
def perfect (ε P : ℝ) (u : Four) : Tensor :=
  (ε + P) • vecMulVec u u - P • minkowskiMatrix
```

### `PhyslibStatisticalMechanics.StressEnergy.perfect_transform`

Every Lorentz transformation preserves the perfect-fluid form.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.perfect_transform (Λ : ↑(LorentzGroup 3)) (ε P : ℝ)
  (u : PhyslibStatisticalMechanics.MassShell.Four) :
  ↑Λ * PhyslibStatisticalMechanics.StressEnergy.perfect ε P u * (↑Λ).transpose =
    PhyslibStatisticalMechanics.StressEnergy.perfect ε P ((↑Λ).mulVec u)
```

### `PhyslibStatisticalMechanics.StressEnergy.lab_components`

Component form for an active fluid rapidity y. The transverse pressure
stays fixed. In particular a moving gas has different longitudinal and
transverse stresses even for an isotropic rest distribution.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.lab_components (n ε P y : ℝ) :
  have N := n • PhyslibStatisticalMechanics.MassShell.velocity y;
  have A :=
    PhyslibStatisticalMechanics.StressEnergy.perfect ε P
      (PhyslibStatisticalMechanics.MassShell.velocity y);
  N PhyslibStatisticalMechanics.MassShell.time = n * Real.cosh y ∧
    N PhyslibStatisticalMechanics.MassShell.axis = n * Real.sinh y ∧
      A PhyslibStatisticalMechanics.MassShell.time PhyslibStatisticalMechanics.MassShell.time =
          (ε + P) * Real.cosh y ^ 2 - P ∧
        A PhyslibStatisticalMechanics.MassShell.time PhyslibStatisticalMechanics.MassShell.axis =
            (ε + P) * Real.cosh y * Real.sinh y ∧
          A PhyslibStatisticalMechanics.MassShell.axis PhyslibStatisticalMechanics.MassShell.axis =
              (ε + P) * Real.sinh y ^ 2 + P ∧
            A (Sum.inr 1) (Sum.inr 1) = P
```

### `PhyslibStatisticalMechanics.StressEnergy.perfect_trace`

With one index lowered, the trace is invariant and equal to ε−3P.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.perfect_trace (ε P : ℝ)
  {u : PhyslibStatisticalMechanics.MassShell.Four}
  (hu : PhyslibStatisticalMechanics.MassShell.pair u u = 1) :
  (minkowskiMatrix * PhyslibStatisticalMechanics.StressEnergy.perfect ε P u).trace = ε - 3 * P
```

Hypotheses:

- `hu : PhyslibStatisticalMechanics.MassShell.pair u u = 1`

### `PhyslibStatisticalMechanics.StressEnergy.perfect_contraction`

The quadratic contraction TᵃᵇTₐᵦ equals the trace of the square
of the mixed tensor, independent of the fluid velocity.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.perfect_contraction (ε P : ℝ)
  {u : PhyslibStatisticalMechanics.MassShell.Four}
  (hu : PhyslibStatisticalMechanics.MassShell.pair u u = 1) :
  ((minkowskiMatrix * PhyslibStatisticalMechanics.StressEnergy.perfect ε P u) ^ 2).trace =
    ε ^ 2 + 3 * P ^ 2
```

Hypotheses:

- `hu : PhyslibStatisticalMechanics.MassShell.pair u u = 1`

### `PhyslibStatisticalMechanics.StressEnergy.stress_trace`

The kinetic trace is the integral of m² f against d³p/E, directly
from the mass shell. The tensor need not be isotropic.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.stress_trace {m : ℝ}
  {f : PhyslibStatisticalMechanics.MassShell.Four → ℝ}
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux f)) :
  (minkowskiMatrix * PhyslibStatisticalMechanics.StressEnergy.stress m f).trace =
    m ^ 2 *
      ∫ (q : PhyslibStatisticalMechanics.MassShell.Spatial),
        PhyslibStatisticalMechanics.MassShell.weighted m f q
```

Hypotheses:

- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux f)`

### `PhyslibStatisticalMechanics.StressEnergy.current_entry`

Equivalent scalar formula for a component of the number current.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.current_entry {m : ℝ}
  {f : PhyslibStatisticalMechanics.MassShell.Four → ℝ}
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flow f))
  (i : PhyslibStatisticalMechanics.MassShell.Coord) :
  PhyslibStatisticalMechanics.StressEnergy.current m f i =
    ∫ (q : PhyslibStatisticalMechanics.MassShell.Spatial),
      (PhyslibStatisticalMechanics.MassShell.point m q
              PhyslibStatisticalMechanics.MassShell.time)⁻¹ *
          f (PhyslibStatisticalMechanics.MassShell.point m q) *
        PhyslibStatisticalMechanics.MassShell.point m q i
```

Hypotheses:

- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flow f)`

### `PhyslibStatisticalMechanics.StressEnergy.stress_entry`

Equivalent scalar formula for a component of the stress-energy tensor.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.stress_entry {m : ℝ}
  {f : PhyslibStatisticalMechanics.MassShell.Four → ℝ}
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux f))
  (i j : PhyslibStatisticalMechanics.MassShell.Coord) :
  PhyslibStatisticalMechanics.StressEnergy.stress m f i j =
    ∫ (q : PhyslibStatisticalMechanics.MassShell.Spatial),
      (PhyslibStatisticalMechanics.MassShell.point m q
              PhyslibStatisticalMechanics.MassShell.time)⁻¹ *
          f (PhyslibStatisticalMechanics.MassShell.point m q) *
        (PhyslibStatisticalMechanics.MassShell.point m q i *
          PhyslibStatisticalMechanics.MassShell.point m q j)
```

Hypotheses:

- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux f)`

### `PhyslibStatisticalMechanics.StressEnergy.radial`

A distribution specified by energy alone in a particular rest frame.

```lean
def PhyslibStatisticalMechanics.StressEnergy.radial (φ : ℝ → ℝ)
  (p : PhyslibStatisticalMechanics.MassShell.Four) : ℝ
```

Definition:

```lean
def radial (φ : ℝ → ℝ) (p : Four) := φ (p time)
```

### `PhyslibStatisticalMechanics.StressEnergy.isotropic_current`

The odd part of the number current cancels by spatial reflection.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.isotropic_current {m : ℝ} {φ : ℝ → ℝ}
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flow
        (PhyslibStatisticalMechanics.StressEnergy.radial φ))) :
  PhyslibStatisticalMechanics.StressEnergy.current m
      (PhyslibStatisticalMechanics.StressEnergy.radial φ) =
    PhyslibStatisticalMechanics.StressEnergy.current m
        (PhyslibStatisticalMechanics.StressEnergy.radial φ)
        PhyslibStatisticalMechanics.MassShell.time •
      PhyslibStatisticalMechanics.MassShell.velocity 0
```

Hypotheses:

- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flow (PhyslibStatisticalMechanics.StressEnergy.radial φ))`

### `PhyslibStatisticalMechanics.StressEnergy.symmetric`

The momentum flux tensor is symmetric even away from equilibrium.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.symmetric {m : ℝ}
  {f : PhyslibStatisticalMechanics.MassShell.Four → ℝ}
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux f))
  (i j : PhyslibStatisticalMechanics.MassShell.Coord) :
  PhyslibStatisticalMechanics.StressEnergy.stress m f i j =
    PhyslibStatisticalMechanics.StressEnergy.stress m f j i
```

Hypotheses:

- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux f)`

### `PhyslibStatisticalMechanics.StressEnergy.isotropic_stress`

Reflections kill the off-diagonal entries and cyclic permutation
makes the three pressures equal. Thus every energy-only occupation with
finite second moment has the perfect-fluid form at rest.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.isotropic_stress {m : ℝ} {φ : ℝ → ℝ}
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux
        (PhyslibStatisticalMechanics.StressEnergy.radial φ))) :
  PhyslibStatisticalMechanics.StressEnergy.stress m
      (PhyslibStatisticalMechanics.StressEnergy.radial φ) =
    PhyslibStatisticalMechanics.StressEnergy.perfect
      (PhyslibStatisticalMechanics.StressEnergy.stress m
        (PhyslibStatisticalMechanics.StressEnergy.radial φ)
        PhyslibStatisticalMechanics.MassShell.time PhyslibStatisticalMechanics.MassShell.time)
      (PhyslibStatisticalMechanics.StressEnergy.stress m
        (PhyslibStatisticalMechanics.StressEnergy.radial φ)
        PhyslibStatisticalMechanics.MassShell.axis PhyslibStatisticalMechanics.MassShell.axis)
      (PhyslibStatisticalMechanics.MassShell.velocity 0)
```

Hypotheses:

- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux (PhyslibStatisticalMechanics.StressEnergy.radial φ))`

### `PhyslibStatisticalMechanics.StressEnergy.radiation_pressure`

For a massless isotropic gas ε = 3P follows from the kinetic
trace and symmetry, independently of the radial spectral shape.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.radiation_pressure {φ : ℝ → ℝ}
  (hf :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment 0
      (PhyslibStatisticalMechanics.StressEnergy.flux
        (PhyslibStatisticalMechanics.StressEnergy.radial φ))) :
  PhyslibStatisticalMechanics.StressEnergy.stress 0
      (PhyslibStatisticalMechanics.StressEnergy.radial φ) PhyslibStatisticalMechanics.MassShell.axis
      PhyslibStatisticalMechanics.MassShell.axis =
    PhyslibStatisticalMechanics.StressEnergy.stress 0
        (PhyslibStatisticalMechanics.StressEnergy.radial φ)
        PhyslibStatisticalMechanics.MassShell.time PhyslibStatisticalMechanics.MassShell.time /
      3
```

Hypotheses:

- `hf : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment 0 (PhyslibStatisticalMechanics.StressEnergy.flux (PhyslibStatisticalMechanics.StressEnergy.radial φ))`

### `PhyslibStatisticalMechanics.StressEnergy.moving_fluid`

The boosted equilibrium second moment has the active laboratory
rapidity y. The rest occupation φ need not be classical.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.moving_fluid (m y : ℝ) (φ : ℝ → ℝ)
  (hr :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux
        (PhyslibStatisticalMechanics.StressEnergy.radial φ)))
  (hl :
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux fun p =>
        φ
          (PhyslibStatisticalMechanics.MassShell.pair
            (PhyslibStatisticalMechanics.MassShell.velocity y) p))) :
  (PhyslibStatisticalMechanics.StressEnergy.stress m fun p =>
      φ
        (PhyslibStatisticalMechanics.MassShell.pair
          (PhyslibStatisticalMechanics.MassShell.velocity y) p)) =
    PhyslibStatisticalMechanics.StressEnergy.perfect
      (PhyslibStatisticalMechanics.StressEnergy.stress m
        (PhyslibStatisticalMechanics.StressEnergy.radial φ)
        PhyslibStatisticalMechanics.MassShell.time PhyslibStatisticalMechanics.MassShell.time)
      (PhyslibStatisticalMechanics.StressEnergy.stress m
        (PhyslibStatisticalMechanics.StressEnergy.radial φ)
        PhyslibStatisticalMechanics.MassShell.axis PhyslibStatisticalMechanics.MassShell.axis)
      (PhyslibStatisticalMechanics.MassShell.velocity y)
```

Hypotheses:

- `hr : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux (PhyslibStatisticalMechanics.StressEnergy.radial φ))`
- `hl : PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m (PhyslibStatisticalMechanics.StressEnergy.flux fun p => φ (PhyslibStatisticalMechanics.MassShell.pair (PhyslibStatisticalMechanics.MassShell.velocity y) p))`

## An integrable family in every inertial frame

### `PhyslibStatisticalMechanics.StressEnergy.finite_classical`

Exponential decay of the moving classical distribution controls
both moments. No compact momentum cut-off or positive mass is needed.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.finite_classical {β : ℝ} (hβ : 0 < β) (m μ y : ℝ) :
  PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flow
        (PhyslibStatisticalMechanics.MassShell.distribution β μ
          (PhyslibStatisticalMechanics.MassShell.velocity y))) ∧
    PhyslibStatisticalMechanics.StressEnergy.FiniteMoment m
      (PhyslibStatisticalMechanics.StressEnergy.flux
        (PhyslibStatisticalMechanics.MassShell.distribution β μ
          (PhyslibStatisticalMechanics.MassShell.velocity y)))
```

Hypotheses:

- `hβ : 0 < β`

### `PhyslibStatisticalMechanics.StressEnergy.classical_fluid`

The thermal gas is a concrete realisation of the perfect fluid,
including at zero mass. The parameters on the right are integrals in
the rest frame. Exponential decay supplies all integrability hypotheses.

```lean
theorem PhyslibStatisticalMechanics.StressEnergy.classical_fluid {β : ℝ} (hβ : 0 < β) (m μ y : ℝ) :
  have rest :=
    PhyslibStatisticalMechanics.MassShell.distribution β μ
      (PhyslibStatisticalMechanics.MassShell.velocity 0);
  have lab :=
    PhyslibStatisticalMechanics.MassShell.distribution β μ
      (PhyslibStatisticalMechanics.MassShell.velocity y);
  PhyslibStatisticalMechanics.StressEnergy.current m lab =
      PhyslibStatisticalMechanics.StressEnergy.current m rest
          PhyslibStatisticalMechanics.MassShell.time •
        PhyslibStatisticalMechanics.MassShell.velocity y ∧
    PhyslibStatisticalMechanics.StressEnergy.stress m lab =
      PhyslibStatisticalMechanics.StressEnergy.perfect
        (PhyslibStatisticalMechanics.StressEnergy.stress m rest
          PhyslibStatisticalMechanics.MassShell.time PhyslibStatisticalMechanics.MassShell.time)
        (PhyslibStatisticalMechanics.StressEnergy.stress m rest
          PhyslibStatisticalMechanics.MassShell.axis PhyslibStatisticalMechanics.MassShell.axis)
        (PhyslibStatisticalMechanics.MassShell.velocity y)
```

Hypotheses:

- `hβ : 0 < β`
