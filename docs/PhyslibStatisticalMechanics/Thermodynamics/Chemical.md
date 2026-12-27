# Chemical equilibrium for one reaction

Module `PhyslibStatisticalMechanics.Thermodynamics.Chemical`, source [`PhyslibStatisticalMechanics/Thermodynamics/Chemical.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/Chemical.lean).

Take a finite set of species with integer stoichiometric coefficients ν
(positive for products). At fixed temperature and volume, ideal dilute
activities are concentrations divided by a common standard concentration.
Divide the Helmholtz energy density by that same concentration, so the extent
coordinate is dimensionless. Standard chemical potentials and the gas constant
use the same molar convention. We take the ideal mixing term as input.

The directional derivative along a reaction gives the chemical equilibrium
condition. Any positive stationary composition minimises the energy strictly
against every other positive composition on the same reaction line. The
argument does not cover boundary equilibria or interacting solutions.

### `PhyslibStatisticalMechanics.Chemical.change`

Stoichiometric difference of a molar quantity, products minus reactants.

```lean
def PhyslibStatisticalMechanics.Chemical.change.{u_1} {I : Type u_1} [Fintype I] (ν : I → ℤ)
  (u : I → ℝ) : ℝ
```

Definition:

```lean
def change (ν : I → ℤ) (u : I → ℝ) : ℝ := ∑ i, (ν i : ℝ) * u i
```

### `PhyslibStatisticalMechanics.Chemical.quotient`

The dimensionless reaction quotient.

```lean
def PhyslibStatisticalMechanics.Chemical.quotient.{u_1} {I : Type u_1} [Fintype I] (ν : I → ℤ)
  (a : I → ℝ) : ℝ
```

Definition:

```lean
def quotient (ν : I → ℤ) (a : I → ℝ) : ℝ := ∏ i, a i ^ ν i
```

### `PhyslibStatisticalMechanics.Chemical.equilibriumConstant`

Standard reaction free energy G determines the equilibrium constant.

```lean
def PhyslibStatisticalMechanics.Chemical.equilibriumConstant (R T G : ℝ) : ℝ
```

Definition:

```lean
def equilibriumConstant (R T G : ℝ) : ℝ := exp (-G / (R*T))
```

### `PhyslibStatisticalMechanics.Chemical.chemicalPotential`

Molar chemical potential for standard potential u and activity a.

```lean
def PhyslibStatisticalMechanics.Chemical.chemicalPotential (R T u a : ℝ) : ℝ
```

Definition:

```lean
def chemicalPotential (R T u a : ℝ) : ℝ := u + R*T*log a
```

### `PhyslibStatisticalMechanics.Chemical.free`

Ideal free energy per standard amount in the fixed volume.

```lean
def PhyslibStatisticalMechanics.Chemical.free.{u_1} {I : Type u_1} [Fintype I] (R T : ℝ) (u a : I → ℝ) :
  ℝ
```

Definition:

```lean
def free (R T : ℝ) (u a : I → ℝ) : ℝ :=
  ∑ i, a i * (chemicalPotential R T (u i) (a i) - R*T)
```

### `PhyslibStatisticalMechanics.Chemical.advance`

Concentration change produced by an extent ξ in standard units.

```lean
def PhyslibStatisticalMechanics.Chemical.advance.{u_1} {I : Type u_1} (ν : I → ℤ) (a : I → ℝ) (ξ : ℝ)
  (i : I) : ℝ
```

Definition:

```lean
def advance (ν : I → ℤ) (a : I → ℝ) (ξ : ℝ) (i : I) := a i + ξ * ν i
```

### `PhyslibStatisticalMechanics.Chemical.quotient_pos`

Positive activities give a positive quotient even for negative stoichiometric coefficients.

```lean
theorem PhyslibStatisticalMechanics.Chemical.quotient_pos.{u_1} {I : Type u_1} [Fintype I] (ν : I → ℤ)
  {a : I → ℝ} (ha : ∀ (i : I), 0 < a i) : 0 < PhyslibStatisticalMechanics.Chemical.quotient ν a
```

Hypotheses:

- `ha : ∀ (i : I), 0 < a i`

### `PhyslibStatisticalMechanics.Chemical.change_potential`

The reaction free energy is ΔG° + RT log Q.

```lean
theorem PhyslibStatisticalMechanics.Chemical.change_potential.{u_1} {I : Type u_1} [Fintype I] (ν : I → ℤ)
  (u : I → ℝ) {a : I → ℝ} (R T : ℝ) (ha : ∀ (i : I), 0 < a i) :
  (PhyslibStatisticalMechanics.Chemical.change ν fun i =>
      PhyslibStatisticalMechanics.Chemical.chemicalPotential R T (u i) (a i)) =
    PhyslibStatisticalMechanics.Chemical.change ν u +
      R * T * Real.log (PhyslibStatisticalMechanics.Chemical.quotient ν a)
```

Hypotheses:

- `ha : ∀ (i : I), 0 < a i`

### `PhyslibStatisticalMechanics.Chemical.mass_action`

At positive concentrations a zero stoichiometric sum of chemical
potentials is equivalent to the law of mass action.

```lean
theorem PhyslibStatisticalMechanics.Chemical.mass_action.{u_1} {I : Type u_1} [Fintype I] {R T : ℝ}
  (ν : I → ℤ) (u : I → ℝ) {a : I → ℝ} (hR : 0 < R) (hT : 0 < T) (ha : ∀ (i : I), 0 < a i) :
  (PhyslibStatisticalMechanics.Chemical.change ν fun i =>
        PhyslibStatisticalMechanics.Chemical.chemicalPotential R T (u i) (a i)) =
      0 ↔
    PhyslibStatisticalMechanics.Chemical.quotient ν a =
      PhyslibStatisticalMechanics.Chemical.equilibriumConstant R T
        (PhyslibStatisticalMechanics.Chemical.change ν u)
```

Hypotheses:

- `hR : 0 < R`
- `hT : 0 < T`
- `ha : ∀ (i : I), 0 < a i`

### `PhyslibStatisticalMechanics.Chemical.free_deriv`

The gradient of the ideal free energy yields the molar potentials.
Here the direction is given by the stoichiometry.

```lean
theorem PhyslibStatisticalMechanics.Chemical.free_deriv.{u_1} {I : Type u_1} [Fintype I] (ν : I → ℤ)
  (u : I → ℝ) {a : I → ℝ} (R T : ℝ) (ha : ∀ (i : I), 0 < a i) :
  HasDerivAt
    (fun ξ =>
      PhyslibStatisticalMechanics.Chemical.free R T u
        (PhyslibStatisticalMechanics.Chemical.advance ν a ξ))
    (PhyslibStatisticalMechanics.Chemical.change ν fun i =>
      PhyslibStatisticalMechanics.Chemical.chemicalPotential R T (u i) (a i))
    0
```

Hypotheses:

- `ha : ∀ (i : I), 0 < a i`

### `PhyslibStatisticalMechanics.Chemical.quotient_of_min`

An interior local minimum must obey mass action.

```lean
theorem PhyslibStatisticalMechanics.Chemical.quotient_of_min.{u_1} {I : Type u_1} [Fintype I] {R T : ℝ}
  (ν : I → ℤ) (u : I → ℝ) {a : I → ℝ} (hR : 0 < R) (hT : 0 < T) (ha : ∀ (i : I), 0 < a i)
  (h :
    IsLocalMin
      (fun ξ =>
        PhyslibStatisticalMechanics.Chemical.free R T u
          (PhyslibStatisticalMechanics.Chemical.advance ν a ξ))
      0) :
  PhyslibStatisticalMechanics.Chemical.quotient ν a =
    PhyslibStatisticalMechanics.Chemical.equilibriumConstant R T
      (PhyslibStatisticalMechanics.Chemical.change ν u)
```

Hypotheses:

- `hR : 0 < R`
- `hT : 0 < T`
- `ha : ∀ (i : I), 0 < a i`
- `h : IsLocalMin (fun ξ => PhyslibStatisticalMechanics.Chemical.free R T u (PhyslibStatisticalMechanics.Chemical.advance ν a ξ)) 0`

### `PhyslibStatisticalMechanics.Chemical.strict_minimum`

Sufficiency and strictness on the positive part of the reaction line.
Only a different composition can give a strict inequality.

```lean
theorem PhyslibStatisticalMechanics.Chemical.strict_minimum.{u_1} {I : Type u_1} [Fintype I] {R T : ℝ}
  (ν : I → ℤ) (u : I → ℝ) {a : I → ℝ} (hR : 0 < R) (hT : 0 < T) (ha : ∀ (i : I), 0 < a i)
  (he :
    PhyslibStatisticalMechanics.Chemical.quotient ν a =
      PhyslibStatisticalMechanics.Chemical.equilibriumConstant R T
        (PhyslibStatisticalMechanics.Chemical.change ν u))
  (ξ : ℝ) (hy : ∀ (i : I), 0 < PhyslibStatisticalMechanics.Chemical.advance ν a ξ i)
  (hne : a ≠ PhyslibStatisticalMechanics.Chemical.advance ν a ξ) :
  PhyslibStatisticalMechanics.Chemical.free R T u a <
    PhyslibStatisticalMechanics.Chemical.free R T u
      (PhyslibStatisticalMechanics.Chemical.advance ν a ξ)
```

Hypotheses:

- `hR : 0 < R`
- `hT : 0 < T`
- `ha : ∀ (i : I), 0 < a i`
- `he : PhyslibStatisticalMechanics.Chemical.quotient ν a = PhyslibStatisticalMechanics.Chemical.equilibriumConstant R T (PhyslibStatisticalMechanics.Chemical.change ν u)`
- `hy : ∀ (i : I), 0 < PhyslibStatisticalMechanics.Chemical.advance ν a ξ i`
- `hne : a ≠ PhyslibStatisticalMechanics.Chemical.advance ν a ξ`

### `PhyslibStatisticalMechanics.Chemical.isomerisation`

An explicit positive equilibrium for A ⇌ B with any positive total
activity c. The standard potentials can be different.

```lean
theorem PhyslibStatisticalMechanics.Chemical.isomerisation {R T : ℝ} (hR : 0 < R) (hT : 0 < T) {c : ℝ}
  (hc : 0 < c) (A B : ℝ) :
  have K := PhyslibStatisticalMechanics.Chemical.equilibriumConstant R T (B - A);
  have x := c / (1 + K);
  have y := K * x;
  0 < x ∧
    0 < y ∧
      x + y = c ∧
        PhyslibStatisticalMechanics.Chemical.chemicalPotential R T A x =
          PhyslibStatisticalMechanics.Chemical.chemicalPotential R T B y
```

Hypotheses:

- `hR : 0 < R`
- `hT : 0 < T`
- `hc : 0 < c`

### `PhyslibStatisticalMechanics.Chemical.van_t_Hoff`

Differential van 't Hoff equation. Use the same standard states for
G and K. For a standard Gibbs energy at fixed pressure, H = G − T G′ is
the reaction enthalpy at T. A temperature-dependent change of standard
states changes this derivative. No constant-H assumption is required.

```lean
theorem PhyslibStatisticalMechanics.Chemical.van_t_Hoff {R T : ℝ} {G : ℝ → ℝ} {dG H : ℝ} (hR : 0 < R)
  (hT : 0 < T) (hd : HasDerivAt G dG T) (hH : G T - T * dG = H) :
  HasDerivAt
    (fun t => Real.log (PhyslibStatisticalMechanics.Chemical.equilibriumConstant R t (G t)))
    (H / (R * T ^ 2)) T
```

Hypotheses:

- `hR : 0 < R`
- `hT : 0 < T`
- `hd : HasDerivAt G dG T`
- `hH : G T - T * dG = H`

### `PhyslibStatisticalMechanics.Chemical.ratio_law`

Integrated law for a standard free energy H − TS with constant
enthalpy and entropy differences. All equilibrium constants are dimensionless.

```lean
theorem PhyslibStatisticalMechanics.Chemical.ratio_law {R T₁ T₂ : ℝ} (hR : 0 < R) (h₁ : 0 < T₁)
  (h₂ : 0 < T₂) (H S : ℝ) :
  Real.log
      (PhyslibStatisticalMechanics.Chemical.equilibriumConstant R T₂ (H - T₂ * S) /
        PhyslibStatisticalMechanics.Chemical.equilibriumConstant R T₁ (H - T₁ * S)) =
    H / R * (1 / T₁ - 1 / T₂)
```

Hypotheses:

- `hR : 0 < R`
- `h₁ : 0 < T₁`
- `h₂ : 0 < T₂`
