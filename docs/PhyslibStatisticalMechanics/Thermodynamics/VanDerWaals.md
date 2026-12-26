# Van der Waals isotherms and coexistence

Module `PhyslibStatisticalMechanics.Thermodynamics.VanDerWaals`, source [`PhyslibStatisticalMechanics/Thermodynamics/VanDerWaals.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/VanDerWaals.lean).

Work per particle in units with Boltzmann constant one. Take the equation
of state as input, with positive attraction a and excluded volume b. Only
volumes above b have physical meaning. The Helmholtz energy omits any term
depending solely on temperature, which cancels in the isothermal comparison.

We solve the critical inflection conditions and prove Maxwell's equal-area
criterion by integrating the pressure. Coexistence here means equal pressure
and equal chemical potential on two mechanically stable branches.

### `PhyslibStatisticalMechanics.VanDerWaals.pressure`

Pressure as a function of volume per particle.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.pressure (a b T v : ℝ) : ℝ
```

Definition:

```lean
def pressure (a b T v : ℝ) := T / (v - b) - a / v^2
```

### `PhyslibStatisticalMechanics.VanDerWaals.slope`

Volume derivative along an isotherm. Negative slope means local stability.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.slope (a b T v : ℝ) : ℝ
```

Definition:

```lean
def slope (a b T v : ℝ) := -T / (v - b)^2 + 2*a / v^3
```

### `PhyslibStatisticalMechanics.VanDerWaals.curvature`

Second volume derivative.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.curvature (a b T v : ℝ) : ℝ
```

Definition:

```lean
def curvature (a b T v : ℝ) := 2*T / (v - b)^3 - 6*a / v^4
```

### `PhyslibStatisticalMechanics.VanDerWaals.pressure_deriv`

Differentiate the equation of state at fixed temperature.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.pressure_deriv {b v : ℝ} (a T : ℝ) (hb : 0 < b)
  (hv : b < v) :
  HasDerivAt (PhyslibStatisticalMechanics.VanDerWaals.pressure a b T)
    (PhyslibStatisticalMechanics.VanDerWaals.slope a b T v) v
```

Hypotheses:

- `hb : 0 < b`
- `hv : b < v`

### `PhyslibStatisticalMechanics.VanDerWaals.slope_deriv`

Differentiate the isothermal slope.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.slope_deriv {b v : ℝ} (a T : ℝ) (hb : 0 < b) (hv : b < v) :
  HasDerivAt (PhyslibStatisticalMechanics.VanDerWaals.slope a b T)
    (PhyslibStatisticalMechanics.VanDerWaals.curvature a b T v) v
```

Hypotheses:

- `hb : 0 < b`
- `hv : b < v`

### `PhyslibStatisticalMechanics.VanDerWaals.critical_iff`

The unique solution of the stationary inflection conditions has
v = 3b and T = 8a/(27b).

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.critical_iff {a b T v : ℝ} (ha : 0 < a) (hb : 0 < b)
  (hv : b < v) :
  PhyslibStatisticalMechanics.VanDerWaals.slope a b T v = 0 ∧
      PhyslibStatisticalMechanics.VanDerWaals.curvature a b T v = 0 ↔
    v = 3 * b ∧ T = 8 * a / (27 * b)
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hv : b < v`

### `PhyslibStatisticalMechanics.VanDerWaals.critical_pressure`

Critical pressure.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.critical_pressure {b : ℝ} (a : ℝ) (hb : 0 < b) :
  PhyslibStatisticalMechanics.VanDerWaals.pressure a b (8 * a / (27 * b)) (3 * b) = a / (27 * b ^ 2)
```

Hypotheses:

- `hb : 0 < b`

### `PhyslibStatisticalMechanics.VanDerWaals.critical_crossing`

For a > 0 the critical isotherm crosses its horizontal tangent with a cubic zero.
The factor multiplying the pressure difference is strictly positive for v > b > 0.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.critical_crossing {b v : ℝ} (a : ℝ) (hb : 0 < b)
  (hv : b < v) :
  (PhyslibStatisticalMechanics.VanDerWaals.pressure a b (8 * a / (27 * b)) v - a / (27 * b ^ 2)) *
      (27 * b ^ 2 * v ^ 2 * (v - b)) =
    -a * (v - 3 * b) ^ 3
```

Hypotheses:

- `hb : 0 < b`
- `hv : b < v`

### `PhyslibStatisticalMechanics.VanDerWaals.free`

The volume-dependent part of Helmholtz energy.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.free (a b T v : ℝ) : ℝ
```

Definition:

```lean
def free (a b T v : ℝ) := -T * log (v-b) - a/v
```

### `PhyslibStatisticalMechanics.VanDerWaals.potential`

At an equilibrium volume at external pressure p, this is the chemical
potential up to the omitted temperature term.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.potential (a b T p v : ℝ) : ℝ
```

Definition:

```lean
def potential (a b T p v : ℝ) := free a b T v + p*v
```

### `PhyslibStatisticalMechanics.VanDerWaals.potential_deriv`

The pressure excess is the derivative of minus the potential.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.potential_deriv {b v : ℝ} (a T p : ℝ) (hb : 0 < b)
  (hv : b < v) :
  HasDerivAt (fun x => -PhyslibStatisticalMechanics.VanDerWaals.potential a b T p x)
    (PhyslibStatisticalMechanics.VanDerWaals.pressure a b T v - p) v
```

Hypotheses:

- `hb : 0 < b`
- `hv : b < v`

### `PhyslibStatisticalMechanics.VanDerWaals.maxwell_iff`

Equal signed areas above and below p are equivalent to equal endpoint
potentials. For two roots of the isobar these are the two Gibbs energies.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.maxwell_iff {b l g : ℝ} (a T p : ℝ) (hb : 0 < b)
  (hl : b < l) (hg : l < g) :
  ∫ (v : ℝ) in l..g, PhyslibStatisticalMechanics.VanDerWaals.pressure a b T v - p = 0 ↔
    PhyslibStatisticalMechanics.VanDerWaals.potential a b T p l =
      PhyslibStatisticalMechanics.VanDerWaals.potential a b T p g
```

Hypotheses:

- `hb : 0 < b`
- `hl : b < l`
- `hg : l < g`

### `PhyslibStatisticalMechanics.VanDerWaals.Coexist`

A pair of mechanically stable phases at the same pressure and temperature.
The last condition is Maxwell's signed area.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.Coexist (a b T p l g : ℝ) : Prop
```

Definition:

```lean
def Coexist (a b T p l g : ℝ) : Prop :=
  b < l ∧ l < g ∧ pressure a b T l = p ∧ pressure a b T g = p ∧
  slope a b T l < 0 ∧ slope a b T g < 0 ∧
  (∫ v in l..g, pressure a b T v - p) = 0
```

### `PhyslibStatisticalMechanics.VanDerWaals.coexistence_example`

An explicit subcritical pair with free volumes 1 and 2. Choose the
attraction to clear the endpoint pressure denominators. Equal areas then
reduce to a linear equation in the excluded volume involving log 2.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.coexistence_example :
  ∃ a b T p l g,
    0 < a ∧
      0 < b ∧
        0 < T ∧
          T < 8 * a / (27 * b) ∧ 0 < p ∧ PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g
```
