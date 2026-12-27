# Pure pairs with two thermal marginals

Module `PhyslibStatisticalMechanics.Quantum.Purification`, source [`PhyslibStatisticalMechanics/Quantum/Purification.lean`](../../../PhyslibStatisticalMechanics/Quantum/Purification.lean).

For two copies of a finite system choose the same energy basis on
each side. The thermofield double is a coherent sum of pairs of
matching eigenvectors, weighted by square roots of the Gibbs probabilities.
Both partial traces give the original density operator, although the joint
state has zero entropy. The construction allows independent unitary choices
on each side before specialising to two identical Hamiltonians.

More generally, arbitrary finite pure pairs give two Gram matrices with
matching nonzero spectra. Their purities and von Neumann entropies agree
even when the two factors have different dimensions.

The thermal interpretation assumes θ = k_B T > 0. Lean's total division
at zero gives a formal value at θ = 0, unrelated to the cold limit. These
results concern finite systems only and assume no gravitational interpretation.

### `PhyslibStatisticalMechanics.Quantum.coefficients`

Coefficient matrix of any normalised bipartite pure state. The first
subsystem indexes rows and the second indexes columns.

```lean
def PhyslibStatisticalMechanics.Quantum.coefficients.{u_1, u_2} {d : Type u_1} [Fintype d]
  {e : Type u_2} [Fintype e] (ψ : Ket (d × e)) : Matrix d e ℂ
```

Definition:

```lean
def coefficients (ψ : Ket (d × e)) : Matrix d e ℂ := Matrix.of fun i j => ψ (i,j)
```

### `PhyslibStatisticalMechanics.Quantum.marginal_products`

The two reduced density matrices are Gram products. Transposing the
second product keeps the ket index on the row for complex coefficients.

```lean
theorem PhyslibStatisticalMechanics.Quantum.marginal_products.{u_1, u_2} {d : Type u_1} [Fintype d]
  [DecidableEq d] {e : Type u_2} [Fintype e] [DecidableEq e] (ψ : Ket (d × e)) :
  (MState.pure ψ).traceRight.m =
      PhyslibStatisticalMechanics.Quantum.coefficients ψ *
        (PhyslibStatisticalMechanics.Quantum.coefficients ψ).conjTranspose ∧
    (MState.pure ψ).traceLeft.m =
      ((PhyslibStatisticalMechanics.Quantum.coefficients ψ).conjTranspose *
          PhyslibStatisticalMechanics.Quantum.coefficients ψ).transpose
```

### `PhyslibStatisticalMechanics.Quantum.marginal_charpoly`

Padding each marginal by zeros for the other subsystem gives identical
characteristic polynomials, including multiplicities.

```lean
theorem PhyslibStatisticalMechanics.Quantum.marginal_charpoly.{u_1, u_2} {d : Type u_1} [Fintype d]
  [DecidableEq d] {e : Type u_2} [Fintype e] [DecidableEq e] (ψ : Ket (d × e)) :
  Polynomial.X ^ Fintype.card e * (MState.pure ψ).traceRight.m.charpoly =
    Polynomial.X ^ Fintype.card d * (MState.pure ψ).traceLeft.m.charpoly
```

### `PhyslibStatisticalMechanics.Quantum.marginal_eigenvalues`

When the subsystems have the same index type, their sorted eigenvalues
agree pointwise, including any zero eigenvalues.

```lean
theorem PhyslibStatisticalMechanics.Quantum.marginal_eigenvalues.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] (ψ : Ket (d × d)) : ⋯.eigenvalues = ⋯.eigenvalues
```

### `PhyslibStatisticalMechanics.Quantum.marginal_invariants`

A bipartite pure state gives the same local purity and entropy on both
sides. This also covers rectangular coefficient matrices.

```lean
theorem PhyslibStatisticalMechanics.Quantum.marginal_invariants.{u_1, u_2} {d : Type u_1} [Fintype d]
  [DecidableEq d] {e : Type u_2} [Fintype e] [DecidableEq e] (ψ : Ket (d × e)) :
  (MState.pure ψ).traceRight.purity = (MState.pure ψ).traceLeft.purity ∧
    Sᵥₙ (MState.pure ψ).traceRight = Sᵥₙ (MState.pure ψ).traceLeft
```

### `PhyslibStatisticalMechanics.Quantum.amplitudes`

Coefficients of the pure pair ∑ᵢ √pᵢ Uᵢ ⊗ Vᵢ, with Uᵢ and Vᵢ the
columns of the two basis matrices. The last factor is transposed because
both columns enter as kets.

```lean
def PhyslibStatisticalMechanics.Quantum.amplitudes.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U V : ↥𝐔[d]) (p : d → ℝ) : Matrix d d ℂ
```

Definition:

```lean
def amplitudes (U V : 𝐔[d]) (p : d → ℝ) : Matrix d d ℂ :=
  U.val * Matrix.diagonal (fun i => (Real.sqrt (p i) : ℂ)) * V.valᵀ
```

### `PhyslibStatisticalMechanics.Quantum.pair`

Normalised bipartite vector with the prescribed Schmidt probabilities.

```lean
def PhyslibStatisticalMechanics.Quantum.pair.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U V : ↥𝐔[d]) (p : d → ℝ) (hp : PhyslibStatisticalMechanics.IsProb p) : Ket (d × d)
```

Definition:

```lean
def pair (U V : 𝐔[d]) (p : d → ℝ) (hp : IsProb p) : Ket (d × d) where
  vec x := amplitudes U V p x.1 x.2
  normalized' := by
    have h := congrArg (fun M => (Matrix.trace M).re) (amplitudes_product U V hp)
    simp only [MState.tr', Complex.one_re] at h
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq] at h
    rw [Fintype.sum_prod_type]
    exact h
```

### `PhyslibStatisticalMechanics.Quantum.pair_traceRight`

Discard the second system to obtain the specified mixture on the first.

```lean
theorem PhyslibStatisticalMechanics.Quantum.pair_traceRight.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U V : ↥𝐔[d]) {p : d → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p) :
  (MState.pure (PhyslibStatisticalMechanics.Quantum.pair U V p hp)).traceRight =
    PhyslibStatisticalMechanics.Quantum.mixture U p hp
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Quantum.pair_traceLeft`

Discard the first system to obtain the specified mixture on the second.

```lean
theorem PhyslibStatisticalMechanics.Quantum.pair_traceLeft.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  (U V : ↥𝐔[d]) {p : d → ℝ} (hp : PhyslibStatisticalMechanics.IsProb p) :
  (MState.pure (PhyslibStatisticalMechanics.Quantum.pair U V p hp)).traceLeft =
    PhyslibStatisticalMechanics.Quantum.mixture V p hp
```

Hypotheses:

- `hp : PhyslibStatisticalMechanics.IsProb p`

### `PhyslibStatisticalMechanics.Quantum.thermofield`

A pure state of two copies at common thermal energy θ = k_B T.
Its choice of vector depends on the choice of energy eigenbasis.

```lean
def PhyslibStatisticalMechanics.Quantum.thermofield.{u_1} {d : Type u_1} [Fintype d] [DecidableEq d]
  [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) : Ket (d × d)
```

Definition:

```lean
def thermofield (H : HermitianMat d ℂ) (θ : ℝ) : Ket (d × d) :=
  pair H.H.eigenvectorUnitary H.H.eigenvectorUnitary (gibbs (costs H θ))
    (isProb_gibbs (hasSum_fintype _).summable)
```

### `PhyslibStatisticalMechanics.Quantum.thermal_marginals`

Both partial traces of the thermofield double equal the Gibbs state.
The equality holds for the entire density operator.

```lean
theorem PhyslibStatisticalMechanics.Quantum.thermal_marginals.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  (MState.pure (PhyslibStatisticalMechanics.Quantum.thermofield H θ)).traceRight =
      PhyslibStatisticalMechanics.Quantum.gibbsState H θ ∧
    (MState.pure (PhyslibStatisticalMechanics.Quantum.thermofield H θ)).traceLeft =
      PhyslibStatisticalMechanics.Quantum.gibbsState H θ
```

Hypotheses:

- `[Nonempty d]`

### `PhyslibStatisticalMechanics.Quantum.thermofield_entangled`

Every nontrivial finite system has an entangled thermofield double
at finite positive thermal energy. Full rank rules out a pure marginal.

```lean
theorem PhyslibStatisticalMechanics.Quantum.thermofield_entangled.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] [Nontrivial d] (H : HermitianMat d ℂ) (θ : ℝ) :
  (PhyslibStatisticalMechanics.Quantum.thermofield H θ).IsEntangled
```

Hypotheses:

- `[Nonempty d]`
- `[Nontrivial d]`

### `PhyslibStatisticalMechanics.Quantum.thermofield_information`

A pure joint state with thermal marginals has mutual information
equal to twice the thermodynamic entropy in units of k_B.

```lean
theorem PhyslibStatisticalMechanics.Quantum.thermofield_information.{u_1} {d : Type u_1} [Fintype d]
  [DecidableEq d] [Nonempty d] (H : HermitianMat d ℂ) (θ : ℝ) :
  qMutualInfo (MState.pure (PhyslibStatisticalMechanics.Quantum.thermofield H θ)) =
    2 * Sᵥₙ (PhyslibStatisticalMechanics.Quantum.gibbsState H θ)
```

Hypotheses:

- `[Nonempty d]`
