# Blackbody radiation

Module `PhyslibStatisticalMechanics.Ensembles.Radiation`, source [`PhyslibStatisticalMechanics/Ensembles/Radiation.lean`](../../../PhyslibStatisticalMechanics/Ensembles/Radiation.lean).

The continuum mode count and the isotropic angular distribution are physical inputs.
The Bose mode mean gives the spectrum in `Photon.planck_spectrum`. Here we integrate
its frequency form. The Stefan–Boltzmann coefficient comes from the fourth zeta value.
We use ordinary frequency, Planck's h and the two photon polarisations.

### `PhyslibStatisticalMechanics.Radiation.integral_series`

Integrate a non-negative exponential series in the dimensionless energy.
The coefficient of term n+1 is (n+1)^m. Both the photon spectrum (m=0)
and the Debye capacity (m=1) reduce to ζ(4).

```lean
theorem PhyslibStatisticalMechanics.Radiation.integral_series (m : ℕ) (f : ℝ → ℝ)
  (hf : ∀ (x : ℝ), 0 < x → HasSum (fun n => (↑n + 1) ^ m * Real.exp (-((↑n + 1) * x))) (f x)) :
  ∫ (x : ℝ) in Set.Ioi 0, x ^ (m + 3) * f x = ↑(m + 3).factorial * (Real.pi ^ 4 / 90)
```

Hypotheses:

- `hf : ∀ (x : ℝ), 0 < x → HasSum (fun n => (↑n + 1) ^ m * Real.exp (-((↑n + 1) * x))) (f x)`

### `PhyslibStatisticalMechanics.Radiation.planck_integral`

The dimensionless Planck integral, including convergence since its value is positive.

```lean
theorem PhyslibStatisticalMechanics.Radiation.planck_integral :
  ∫ (x : ℝ) in Set.Ioi 0, x ^ 3 * PhyslibStatisticalMechanics.QuantumModes.bose x = Real.pi ^ 4 / 15
```

### `PhyslibStatisticalMechanics.Radiation.spectrum`

Energy density per Hz for the two photon polarisations, excluding vacuum energy.
k, h, c and T are positive, with k the Boltzmann constant.

```lean
def PhyslibStatisticalMechanics.Radiation.spectrum (k h c T ν : ℝ) : ℝ
```

Definition:

```lean
def spectrum (k h c T ν : ℝ) :=
  (8 * π * h * ν^3 / c^3) / (exp (h * ν / (k*T)) - 1)
```

### `PhyslibStatisticalMechanics.Radiation.spectrum_eq`

Link the continuum spectrum to the canonical mean of the discrete mode.

```lean
theorem PhyslibStatisticalMechanics.Radiation.spectrum_eq (kB : BoltzmannConstant) {T : Temperature}
  (hT : 0 < T.val) {h ν c : ℝ} (hh : 0 < h) (hν : 0 < ν) (hc : 0 < c) :
  PhyslibStatisticalMechanics.Radiation.spectrum kB.val h c T.toReal ν =
    8 * Real.pi * ν ^ 2 / c ^ 3 *
      CanonicalEnsemble.meanEnergy kB (PhyslibStatisticalMechanics.Photon.mode 0 (h * ν)) T
```

Hypotheses:

- `hT : 0 < T.val`
- `hh : 0 < h`
- `hν : 0 < ν`
- `hc : 0 < c`

### `PhyslibStatisticalMechanics.Radiation.coefficient`

The coefficient in the equilibrium energy density a T⁴.

```lean
def PhyslibStatisticalMechanics.Radiation.coefficient (k h c : ℝ) : ℝ
```

Definition:

```lean
def coefficient (k h c : ℝ) := 8 * π^5 * k^4 / (15*h^3*c^3)
```

### `PhyslibStatisticalMechanics.Radiation.energy_density`

Integrating the Planck spectrum over positive frequencies gives a T⁴.

```lean
theorem PhyslibStatisticalMechanics.Radiation.energy_density {k h c T : ℝ} (hk : 0 < k) (hh : 0 < h)
  (hc : 0 < c) (hT : 0 < T) :
  ∫ (ν : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.Radiation.spectrum k h c T ν =
    PhyslibStatisticalMechanics.Radiation.coefficient k h c * T ^ 4
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.Radiation.stefan_boltzmann`

Stefan–Boltzmann law. The angular factor for outgoing normal flux in
an isotropic photon gas is the average of c μ over μ = cos θ in (0,1),
using density 1/2 on the full interval from −1 to 1.

```lean
theorem PhyslibStatisticalMechanics.Radiation.stefan_boltzmann {k h c T : ℝ} (hk : 0 < k) (hh : 0 < h)
  (hc : 0 < c) (hT : 0 < T) :
  (∫ (μ : ℝ) in 0..1, c * μ / 2) *
      ∫ (ν : ℝ) in Set.Ioi 0, PhyslibStatisticalMechanics.Radiation.spectrum k h c T ν =
    2 * Real.pi ^ 5 * k ^ 4 / (15 * h ^ 3 * c ^ 2) * T ^ 4
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
- `hT : 0 < T`

### `PhyslibStatisticalMechanics.Radiation.pressure`

Normal momentum flux of an isotropic radiation field. For each direction
the momentum projection and normal speed together give μ² times the energy.

```lean
theorem PhyslibStatisticalMechanics.Radiation.pressure (u : ℝ) : (∫ (μ : ℝ) in -1..1, μ ^ 2 / 2) * u = u / 3
```

### `PhyslibStatisticalMechanics.Radiation.entropy_density`

Photon number is unconstrained. With zero chemical potential, the Euler
relation T s = u + p fixes entropy density, here in physical units per volume.

```lean
theorem PhyslibStatisticalMechanics.Radiation.entropy_density {T a s : ℝ} (hT : 0 < T)
  (euler : T * s = a * T ^ 4 + a * T ^ 4 / 3) : s = 4 * a * T ^ 3 / 3
```

Hypotheses:

- `hT : 0 < T`
- `euler : T * s = a * T ^ 4 + a * T ^ 4 / 3`

### `PhyslibStatisticalMechanics.Radiation.shape`

Dimensionless Planck shape x^(n+1)/(exp x−1). For ordinary frequency
use n=2 and x=hν/(kT). For wavelength use n=4 and x=hc/(λkT).

```lean
def PhyslibStatisticalMechanics.Radiation.shape (n : ℕ) (x : ℝ) : ℝ
```

Definition:

```lean
def shape (n : ℕ) (x : ℝ) := x^(n+1) / (exp x - 1)
```

### `PhyslibStatisticalMechanics.Radiation.wien_peak`

The dimensionless spectral maximum exists and is strict. Its position w
lies between n and n+1 and satisfies (n+1−w) exp w = n+1. The zero at x=0
of this same equation is excluded by positivity.

```lean
theorem PhyslibStatisticalMechanics.Radiation.wien_peak {n : ℕ} (hn : 0 < n) :
  ∃ w ∈ Set.Ioo (↑n) (↑n + 1),
    (↑n + 1 - w) * Real.exp w = ↑n + 1 ∧
      ∀ (x : ℝ),
        0 < x →
          x ≠ w →
            PhyslibStatisticalMechanics.Radiation.shape n x <
              PhyslibStatisticalMechanics.Radiation.shape n w
```

Hypotheses:

- `hn : 0 < n`

### `PhyslibStatisticalMechanics.Radiation.wien_displacement`

Wien's displacement law for radiance per unit wavelength. The maximising
product λT = hc/(kw) is independent of temperature.

```lean
theorem PhyslibStatisticalMechanics.Radiation.wien_displacement {k h c : ℝ} (hk : 0 < k) (hh : 0 < h)
  (hc : 0 < c) :
  ∃ b,
    0 < b ∧
      ∀ (T : ℝ),
        0 < T →
          ∀ (l : ℝ),
            0 < l →
              l ≠ b / T →
                2 * h * c ^ 2 / l ^ 5 / (Real.exp (h * c / (l * k * T)) - 1) <
                  2 * h * c ^ 2 / (b / T) ^ 5 / (Real.exp (h * c / (b / T * k * T)) - 1)
```

Hypotheses:

- `hk : 0 < k`
- `hh : 0 < h`
- `hc : 0 < c`
