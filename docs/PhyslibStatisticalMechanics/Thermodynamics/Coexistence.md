# Parametrising the van der Waals coexistence curve

Module `PhyslibStatisticalMechanics.Thermodynamics.Coexistence`, source [`PhyslibStatisticalMechanics/Thermodynamics/Coexistence.lean`](../../../PhyslibStatisticalMechanics/Thermodynamics/Coexistence.lean).

Use the ratio of the two free volumes as parameter. At each ratio above one
the equal-area equation is linear in the liquid free volume after cancelling
positive factors. A third root of the isobar follows from Rolle's theorem.
The three roots determine the cubic and hence the stability of each branch.

The units and conventions are those of `VanDerWaals`. At fixed positive
temperature we prove existence exactly below criticality. Comparison of
the Gibbs minima then gives uniqueness.

### `PhyslibStatisticalMechanics.VanDerWaals.maxwell_stability`

Equal endpoint pressures and chemical potentials force a positive
saturation pressure, negative slopes at both endpoints and a positive
slope at the intervening root. The temperature must be subcritical.
The two volumes straddle the critical volume and pg is bounded by a/b.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.maxwell_stability {a b T p l g : ℝ} (ha : 0 < a)
  (hb : 0 < b) (hl : b < l) (hg : l < g)
  (h₁ : PhyslibStatisticalMechanics.VanDerWaals.pressure a b T l = p)
  (h₂ : PhyslibStatisticalMechanics.VanDerWaals.pressure a b T g = p)
  (hμ :
    PhyslibStatisticalMechanics.VanDerWaals.potential a b T p l =
      PhyslibStatisticalMechanics.VanDerWaals.potential a b T p g) :
  0 < p ∧
    T < 8 * a / (27 * b) ∧
      PhyslibStatisticalMechanics.VanDerWaals.slope a b T l < 0 ∧
        PhyslibStatisticalMechanics.VanDerWaals.slope a b T g < 0 ∧
          l < 3 * b ∧
            3 * b < g ∧
              p * g < a / b ∧
                ∃ m ∈ Set.Ioo l g,
                  PhyslibStatisticalMechanics.VanDerWaals.pressure a b T m = p ∧
                    0 < PhyslibStatisticalMechanics.VanDerWaals.slope a b T m
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hl : b < l`
- `hg : l < g`
- `h₁ : PhyslibStatisticalMechanics.VanDerWaals.pressure a b T l = p`
- `h₂ : PhyslibStatisticalMechanics.VanDerWaals.pressure a b T g = p`
- `hμ : PhyslibStatisticalMechanics.VanDerWaals.potential a b T p l = PhyslibStatisticalMechanics.VanDerWaals.potential a b T p g`

### `PhyslibStatisticalMechanics.VanDerWaals.liquidFree`

Liquid free volume when the ratio of vapour to liquid free volume is r > 1.
The excluded volume b sets the volume scale.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.liquidFree (b r : ℝ) : ℝ
```

Definition:

```lean
def liquidFree (b r : ℝ) :=
  b * (r^2 - 1 - 2*r*log r) / (r*((r+1)*log r - 2*(r-1)))
```

### `PhyslibStatisticalMechanics.VanDerWaals.liquidFree_pos`

Both numerator and denominator are strictly positive on the physical domain.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.liquidFree_pos {b r : ℝ} (hb : 0 < b) (hr : 1 < r) :
  0 < PhyslibStatisticalMechanics.VanDerWaals.liquidFree b r
```

Hypotheses:

- `hb : 0 < b`
- `hr : 1 < r`

### `PhyslibStatisticalMechanics.VanDerWaals.coexist_iff_ratio`

For given attraction and excluded volume, fixing the ratio of free
volumes above one determines the liquid volume, temperature and saturation
pressure uniquely. The vapour volume is fixed by the ratio hypothesis.
No additional stability or equal-area hypotheses are needed in the reverse direction.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.coexist_iff_ratio {a b T p l g r : ℝ} (ha : 0 < a)
  (hb : 0 < b) (hr : 1 < r) (hl : b < l) (hg : g - b = r * (l - b)) :
  PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g ↔
    l - b = PhyslibStatisticalMechanics.VanDerWaals.liquidFree b r ∧
      T = a / (l ^ 2 * g ^ 2) * (l - b) * (g - b) * (l + g) ∧
        p = a / (l ^ 2 * g ^ 2) * ((l - b) * (g - b) - b ^ 2)
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hr : 1 < r`
- `hl : b < l`
- `hg : g - b = r * (l - b)`

### `PhyslibStatisticalMechanics.VanDerWaals.coexistence_of_ratio`

Every ratio r > 1 of free volumes occurs for each material with a,b > 0,
at positive pressure and positive subcritical temperature.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.coexistence_of_ratio {a b r : ℝ} (ha : 0 < a) (hb : 0 < b)
  (hr : 1 < r) :
  ∃ T p l g,
    0 < T ∧
      T < 8 * a / (27 * b) ∧
        0 < p ∧ g - b = r * (l - b) ∧ PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `hr : 1 < r`

### `PhyslibStatisticalMechanics.VanDerWaals.saturationTemperature`

Saturation temperature as a function of the ratio r > 1 of free volumes.

```lean
def PhyslibStatisticalMechanics.VanDerWaals.saturationTemperature (a b r : ℝ) : ℝ
```

Definition:

```lean
def saturationTemperature (a b r : ℝ) :=
  let l := b + liquidFree b r
  let g := b + r * liquidFree b r
  a/(l^2*g^2)*(l-b)*(g-b)*(l+g)
```

### `PhyslibStatisticalMechanics.VanDerWaals.saturation_critical`

The two volumes approach the critical volume from opposite sides as
the free-volume ratio decreases to one. This gives the critical temperature.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.saturation_critical {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
  Filter.Tendsto (PhyslibStatisticalMechanics.VanDerWaals.saturationTemperature a b)
    (nhdsWithin 1 (Set.Ioi 1)) (nhds (8 * a / (27 * b)))
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`

### `PhyslibStatisticalMechanics.VanDerWaals.coexistence_iff_subcritical`

For every positive temperature the Maxwell construction admits
two distinct stable phases at positive pressure exactly below the
critical temperature. This is an existence result at fixed T.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.coexistence_iff_subcritical {a b T : ℝ} (ha : 0 < a)
  (hb : 0 < b) (ht : 0 < T) :
  (∃ p l g, 0 < p ∧ PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g) ↔
    T < 8 * a / (27 * b)
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `ht : 0 < T`

### `PhyslibStatisticalMechanics.VanDerWaals.Coexist.minimum`

The coexisting liquid and vapour volumes are the only global minima
of the homogeneous isothermal potential at saturation pressure. Phase
mixtures use the convex envelope and can also attain the minimum.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.Coexist.minimum {a b T p l g v : ℝ}
  (h : PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g) (ha : 0 < a) (hb : 0 < b)
  (hv : b < v) (hvl : v ≠ l) (hvg : v ≠ g) :
  PhyslibStatisticalMechanics.VanDerWaals.potential a b T p l <
      PhyslibStatisticalMechanics.VanDerWaals.potential a b T p v ∧
    PhyslibStatisticalMechanics.VanDerWaals.potential a b T p g <
      PhyslibStatisticalMechanics.VanDerWaals.potential a b T p v
```

Hypotheses:

- `h : PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g`
- `ha : 0 < a`
- `hb : 0 < b`
- `hv : b < v`
- `hvl : v ≠ l`
- `hvg : v ≠ g`

### `PhyslibStatisticalMechanics.VanDerWaals.coexistence_unique`

At fixed material constants and temperature the saturation pressure
and both coexisting volumes are unique.

```lean
theorem PhyslibStatisticalMechanics.VanDerWaals.coexistence_unique {a b T p l g q u v : ℝ} (ha : 0 < a)
  (hb : 0 < b) (h : PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g)
  (k : PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T q u v) : p = q ∧ l = u ∧ g = v
```

Hypotheses:

- `ha : 0 < a`
- `hb : 0 < b`
- `h : PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T p l g`
- `k : PhyslibStatisticalMechanics.VanDerWaals.Coexist a b T q u v`
