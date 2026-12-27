# Two-state paramagnet and the Weiss equation

Module `PhyslibStatisticalMechanics.Ensembles.Magnetism`, source [`PhyslibStatisticalMechanics/Ensembles/Magnetism.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Magnetism.lean).

A magnetic moment of magnitude μ points with or against the applied field B.
The one-site Gibbs calculation gives the mean moment and its zero-field slope
at inverse thermal energy β. For independent sites the result is per spin.

In the Weiss model one replaces the neighbours of a spin by their mean.
The reduced field then includes k m, where k = β ∑ⱼ Jᵢⱼ = β z J for z
neighbours with equal coupling J. This closure is an input. At zero
external field we classify the solutions of the resulting equation, without
assuming that a finite Ising graph spontaneously magnetises.

### `PhyslibStatisticalMechanics.Magnetism.moment`

Equilibrium mean of the signed moment in an external field.

```lean
def PhyslibStatisticalMechanics.Magnetism.moment (β μ B : ℝ) : ℝ
```

Definition:

```lean
def moment (β μ B : ℝ) : ℝ :=
  mean (gibbs (fun b => β * (-μ * B * spin b))) (fun b => μ * spin b)
```

### `PhyslibStatisticalMechanics.Magnetism.moment_eq`

The mean moment is μ times the hyperbolic tangent of the reduced field.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.moment_eq (β μ B : ℝ) :
  PhyslibStatisticalMechanics.Magnetism.moment β μ B = μ * Real.tanh (β * μ * B)
```

### `PhyslibStatisticalMechanics.Magnetism.curie`

Curie's law for non-interacting two-state moments. The susceptibility
with respect to B per spin is μ²/(k_B T) for β = 1/(k_B T).

```lean
theorem PhyslibStatisticalMechanics.Magnetism.curie (β μ : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Magnetism.moment β μ) (β * μ ^ 2) 0
```

### `PhyslibStatisticalMechanics.Magnetism.weiss`

Right side of the zero-field Weiss equation. The magnetisation m is
dimensionless and normalised to the saturation value.

```lean
def PhyslibStatisticalMechanics.Magnetism.weiss (k m : ℝ) : ℝ
```

Definition:

```lean
def weiss (k m : ℝ) := tanh (k * m)
```

### `PhyslibStatisticalMechanics.Magnetism.weiss_deriv`

The slope of the Weiss map at trial magnetisation m.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.weiss_deriv (k m : ℝ) :
  HasDerivAt (PhyslibStatisticalMechanics.Magnetism.weiss k) (k / Real.cosh (k * m) ^ 2) m
```

### `PhyslibStatisticalMechanics.Magnetism.weiss_zero`

The disordered state is always a self-consistent solution.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.weiss_zero (k : ℝ) :
  PhyslibStatisticalMechanics.Magnetism.weiss k 0 = 0
```

### `PhyslibStatisticalMechanics.Magnetism.weiss_neg`

Reversing every spin is a symmetry at zero applied field.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.weiss_neg (k m : ℝ) :
  PhyslibStatisticalMechanics.Magnetism.weiss k (-m) =
    -PhyslibStatisticalMechanics.Magnetism.weiss k m
```

### `PhyslibStatisticalMechanics.Magnetism.weiss_threshold`

A positive self-consistent magnetisation exists exactly below the
Weiss temperature (k > 1), and it is then unique.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.weiss_threshold (k : ℝ) :
  (∃! m, 0 < m ∧ PhyslibStatisticalMechanics.Magnetism.weiss k m = m) ↔ 1 < k
```

### `PhyslibStatisticalMechanics.Magnetism.disordered`

Above and at the critical temperature only the disordered solution
remains. This statement includes the threshold k = 1.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.disordered {k m : ℝ} (hk : k ≤ 1)
  (h : PhyslibStatisticalMechanics.Magnetism.weiss k m = m) : m = 0
```

Hypotheses:

- `hk : k ≤ 1`
- `h : PhyslibStatisticalMechanics.Magnetism.weiss k m = m`

### `PhyslibStatisticalMechanics.Magnetism.ordered`

Below the Weiss temperature the two nonzero solutions are exactly
opposite, each smaller in magnitude than complete saturation.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.ordered {k : ℝ} (hk : 1 < k) :
  ∃ a ∈ Set.Ioo 0 1,
    ∀ (m : ℝ), PhyslibStatisticalMechanics.Magnetism.weiss k m = m ↔ m = -a ∨ m = 0 ∨ m = a
```

Hypotheses:

- `hk : 1 < k`

### `PhyslibStatisticalMechanics.Magnetism.curie_weiss`

For k < 1 a local Weiss solution through zero exists as a function of the
reduced applied field h. Its dimensionless slope is 1/(1-k), the
Curie–Weiss law. Invert u ↦ u − k tanh u near zero for the total field u.

```lean
theorem PhyslibStatisticalMechanics.Magnetism.curie_weiss {k : ℝ} (hk : k < 1) :
  ∃ f,
    f 0 = 0 ∧ (∀ᶠ (h : ℝ) in nhds 0, f h = Real.tanh (h + k * f h)) ∧ HasDerivAt f (1 / (1 - k)) 0
```

Hypotheses:

- `hk : k < 1`
