# Thermodynamic potentials and Maxwell relations

Module `PhyslibStatisticalMechanics.Thermodynamics.Potentials`, source [`PhyslibStatisticalMechanics/Thermodynamics/Potentials.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/Potentials.lean).

Use the convention that work by the system is positive. For a simple compressible
body at fixed composition, the reversible fundamental differential is an input.
Legendre transformation changes the natural variables. The derivative results
apply along any differentiable equilibrium path. A separate minimisation result
uses a supporting tangent, for example from a convex energy as a function of
entropy. The four Maxwell relations apply wherever the potential is twice
continuously differentiable in its natural variables.

### `PhyslibStatisticalMechanics.Potentials.transform`

Subtract the conjugate product. For energy as a function of entropy
use slope T, and for energy as a function of volume use slope −P.

```lean
def PhyslibStatisticalMechanics.Potentials.transform (f : ℝ → ℝ) (y x : ℝ) : ℝ
```

Definition:

```lean
def transform (f : ℝ → ℝ) (y x : ℝ) : ℝ := f x - y * x
```

### `PhyslibStatisticalMechanics.Potentials.minimum_iff`

For x in D, a supporting line of slope y is equivalent to attaining the
Legendre minimum at x. This formulation allows coexistence and nonunique minima.

```lean
theorem PhyslibStatisticalMechanics.Potentials.minimum_iff {D : Set ℝ} (f : ℝ → ℝ) (x y : ℝ) :
  IsMinOn (PhyslibStatisticalMechanics.Potentials.transform f y) D x ↔
    ∀ z ∈ D, f x + y * (z - x) ≤ f z
```

### `PhyslibStatisticalMechanics.Potentials.minimum_of_convex`

A differentiable convex energy attains the transformed minimum when
its slope matches the prescribed conjugate variable.

```lean
theorem PhyslibStatisticalMechanics.Potentials.minimum_of_convex {D : Set ℝ} {f : ℝ → ℝ} {x y : ℝ}
  (hx : x ∈ D) (hf : ConvexOn ℝ D f) (hd : HasDerivAt f y x) :
  IsMinOn (PhyslibStatisticalMechanics.Potentials.transform f y) D x
```

Hypotheses:

- `hx : x ∈ D`
- `hf : ConvexOn ℝ D f`
- `hd : HasDerivAt f y x`

### `PhyslibStatisticalMechanics.Potentials.helmholtz`

Helmholtz energy at fixed composition.

```lean
def PhyslibStatisticalMechanics.Potentials.helmholtz (U T S : ℝ) : ℝ
```

Definition:

```lean
def helmholtz (U T S : ℝ) : ℝ := U - T*S
```

### `PhyslibStatisticalMechanics.Potentials.enthalpy`

Enthalpy at fixed composition.

```lean
def PhyslibStatisticalMechanics.Potentials.enthalpy (U P V : ℝ) : ℝ
```

Definition:

```lean
def enthalpy (U P V : ℝ) : ℝ := U + P*V
```

### `PhyslibStatisticalMechanics.Potentials.commute`

The two transforms commute.

```lean
theorem PhyslibStatisticalMechanics.Potentials.commute (U T S P V : ℝ) :
  PhyslibStatisticalMechanics.Potentials.helmholtz
      (PhyslibStatisticalMechanics.Potentials.enthalpy U P V) T S =
    PhyslibStatisticalMechanics.Potentials.enthalpy
      (PhyslibStatisticalMechanics.Potentials.helmholtz U T S) P V
```

### `PhyslibStatisticalMechanics.Potentials.gibbsEnergy`

Gibbs energy at fixed composition.

```lean
def PhyslibStatisticalMechanics.Potentials.gibbsEnergy (U T S P V : ℝ) : ℝ
```

Definition:

```lean
def gibbsEnergy (U T S P V : ℝ) : ℝ := enthalpy (helmholtz U T S) P V
```

### `PhyslibStatisticalMechanics.Potentials.differentials`

The Legendre transforms of dU = T dS − P dV give the three other
fundamental differentials along a reversible path.

```lean
theorem PhyslibStatisticalMechanics.Potentials.differentials {U S V T P : ℝ → ℝ} {x s v t p : ℝ}
  (hS : HasDerivAt S s x) (hV : HasDerivAt V v x) (hT : HasDerivAt T t x) (hP : HasDerivAt P p x)
  (hU : HasDerivAt U (T x * s - P x * v) x) :
  HasDerivAt (fun u => PhyslibStatisticalMechanics.Potentials.helmholtz (U u) (T u) (S u))
      (-S x * t - P x * v) x ∧
    HasDerivAt (fun u => PhyslibStatisticalMechanics.Potentials.enthalpy (U u) (P u) (V u))
        (T x * s + V x * p) x ∧
      HasDerivAt
        (fun u => PhyslibStatisticalMechanics.Potentials.gibbsEnergy (U u) (T u) (S u) (P u) (V u))
        (-S x * t + V x * p) x
```

Hypotheses:

- `hS : HasDerivAt S s x`
- `hV : HasDerivAt V v x`
- `hT : HasDerivAt T t x`
- `hP : HasDerivAt P p x`
- `hU : HasDerivAt U (T x * s - P x * v) x`

### `PhyslibStatisticalMechanics.Potentials.first`

Partial derivative along the first natural variable.

```lean
def PhyslibStatisticalMechanics.Potentials.first (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ
```

Definition:

```lean
def first (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1,0)
```

### `PhyslibStatisticalMechanics.Potentials.second`

Partial derivative along the second natural variable.

```lean
def PhyslibStatisticalMechanics.Potentials.second (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ
```

Definition:

```lean
def second (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0,1)
```

### `PhyslibStatisticalMechanics.Potentials.maxwell_enthalpy`

Symmetry of mixed partial derivatives gives the enthalpy relation
∂T/∂P at fixed S equals ∂V/∂S at fixed P for H(S,P).

```lean
theorem PhyslibStatisticalMechanics.Potentials.maxwell_enthalpy {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
  (h : ContDiffAt ℝ 2 f z) :
  PhyslibStatisticalMechanics.Potentials.second (PhyslibStatisticalMechanics.Potentials.first f) z =
    PhyslibStatisticalMechanics.Potentials.first (PhyslibStatisticalMechanics.Potentials.second f) z
```

Hypotheses:

- `h : ContDiffAt ℝ 2 f z`

### `PhyslibStatisticalMechanics.Potentials.maxwell_internal`

For U(S,V), T = U_S and P = −U_V give ∂T/∂V = −∂P/∂S.

```lean
theorem PhyslibStatisticalMechanics.Potentials.maxwell_internal {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
  (h : ContDiffAt ℝ 2 f z) :
  PhyslibStatisticalMechanics.Potentials.second (PhyslibStatisticalMechanics.Potentials.first f) z =
    -PhyslibStatisticalMechanics.Potentials.first (-PhyslibStatisticalMechanics.Potentials.second f)
        z
```

Hypotheses:

- `h : ContDiffAt ℝ 2 f z`

### `PhyslibStatisticalMechanics.Potentials.maxwell_helmholtz`

For F(T,V), S = −F_T and P = −F_V give ∂S/∂V = ∂P/∂T.

```lean
theorem PhyslibStatisticalMechanics.Potentials.maxwell_helmholtz {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
  (h : ContDiffAt ℝ 2 f z) :
  PhyslibStatisticalMechanics.Potentials.second (-PhyslibStatisticalMechanics.Potentials.first f)
      z =
    PhyslibStatisticalMechanics.Potentials.first (-PhyslibStatisticalMechanics.Potentials.second f)
      z
```

Hypotheses:

- `h : ContDiffAt ℝ 2 f z`

### `PhyslibStatisticalMechanics.Potentials.maxwell_gibbs`

For G(T,P), S = −G_T and V = G_P give ∂S/∂P = −∂V/∂T.

```lean
theorem PhyslibStatisticalMechanics.Potentials.maxwell_gibbs {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}
  (h : ContDiffAt ℝ 2 f z) :
  PhyslibStatisticalMechanics.Potentials.second (-PhyslibStatisticalMechanics.Potentials.first f)
      z =
    -PhyslibStatisticalMechanics.Potentials.first (PhyslibStatisticalMechanics.Potentials.second f)
        z
```

Hypotheses:

- `h : ContDiffAt ℝ 2 f z`
