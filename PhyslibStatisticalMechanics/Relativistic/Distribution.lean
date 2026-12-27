/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.Juttner
import Physlib.Relativity.LorentzGroup.Boosts.Basic

/-!
# Equilibrium on the future mass shell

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
-/

namespace PhyslibStatisticalMechanics.MassShell

open Matrix MeasureTheory Real Set

noncomputable section

/-- One time coordinate and three space coordinates in Physlib's order. -/
abbrev Coord := Fin 1 ⊕ Fin 3

/-- Contravariant components. -/
abbrev Four := Coord → ℝ

/-- Time index. -/
abbrev time : Coord := Sum.inl 0

/-- First spatial index. -/
abbrev axis : Coord := Sum.inr 0

/-- The Minkowski inner product. For a unit future fluid velocity u,
pair u p is the particle energy in the fluid rest frame. -/
def pair (u p : Four) := u ⬝ᵥ minkowskiMatrix *ᵥ p

/-- All Lorentz transformations preserve the energy measured by a
comoving observer when observer and momentum are transformed together. -/
theorem pair_transform (Λ : LorentzGroup 3) (u p : Four) :
    pair (Λ.1 *ᵥ u) (Λ.1 *ᵥ p) = pair u p := by
  unfold pair
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    LorentzGroup.transpose_mul_minkowskiMatrix_mul_self]

/-- The contraction is linear in the particle momentum. -/
theorem pair_add (u p q : Four) : pair u (p + q) = pair u p + pair u q := by
  rw [pair, mulVec_add, dotProduct_add]
  rfl

/-- Classical occupation at proper inverse temperature β, including rest
energy in μ. It is a phase-space density, not a probability per d³p. -/
def distribution (β μ : ℝ) (u p : Four) := exp (β * (μ - pair u p))

/-- The gas occupation is unchanged under a change of frame. -/
theorem scalar (Λ : LorentzGroup 3) (β μ : ℝ) (u p : Four) :
    distribution β μ (Λ.1 *ᵥ u) (Λ.1 *ᵥ p) = distribution β μ u p := by
  rw [distribution, pair_transform]
  rfl

/-- Four components displayed as (energy, longitudinal, transverse pair). -/
def components (E x y z : ℝ) : Four := Sum.elim (fun _ => E) ![x, y, z]

/-- Component form of the mass-shell quadratic expression. -/
theorem pair_components (E x y z E' x' y' z' : ℝ) :
    pair (components E x y z) (components E' x' y' z') =
      E*E' - x*x' - y*y' - z*z' := by
  simp [pair, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
    minkowskiMatrix.mulVec_inl_0, minkowskiMatrix.mulVec_inr_i, components]
  ring

/-- A passive boost along the first axis, parametrised by rapidity. -/
def boost (b : ℝ) : LorentzGroup 3 :=
  LorentzGroup.boost 0 (tanh b) (abs_lt.mpr ⟨neg_one_lt_tanh b, tanh_lt_one b⟩)

/-- The explicit transformation of energy and momentum from the matrix action. -/
theorem boost_components (b E x y z : ℝ) :
    (boost b).1 *ᵥ components E x y z =
      components (cosh b*E - sinh b*x) (cosh b*x - sinh b*E) y z := by
  have h : cosh b * tanh b = sinh b := by
    rw [tanh_eq_sinh_div_cosh]
    have := cosh_pos b
    field_simp
  funext i
  rcases i with i|i <;> fin_cases i <;>
    simp [mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      components, boost, LorentzGroup.boost, LorentzGroup.γ_tanh, h]
    <;> ring

/-- Unit four-velocity at rapidity y in the laboratory. -/
def velocity (y : ℝ) := components (cosh y) (sinh y) 0 0

/-- The velocity has unit timelike norm. -/
theorem velocity_unit (y : ℝ) : pair (velocity y) (velocity y) = 1 := by
  simpa [velocity, pair_components, sq] using cosh_sq_sub_sinh_sq y

/-- Fluid rapidities subtract under the same passive boost as the particle. -/
theorem boost_velocity (b y : ℝ) : (boost b).1 *ᵥ velocity y = velocity (y-b) := by
  rw [velocity, boost_components, velocity, cosh_sub, sinh_sub]
  rw [mul_comm (cosh b), mul_comm (sinh b), mul_comm (cosh b) (sinh y), mul_comm (sinh b) (cosh y)]

/-- Rest-frame energy in laboratory coordinates. -/
theorem measured_energy (y E x r s : ℝ) :
    pair (velocity y) (components E x r s) = cosh y*E - sinh y*x := by
  simp [velocity, pair_components]

/-- The positive-root dispersion relation. a is m² + |p_perp|². -/
def energy (a x : ℝ) := √(a + x^2)

/-- The transformed first component of the three-momentum on shell. -/
def longitudinal (a b x : ℝ) := cosh b * x - sinh b * energy a x

variable {a : ℝ}

/-- The dispersion relation after squaring. -/
theorem energy_sq (ha : 0 ≤ a) (x : ℝ) :
    energy a x ^ 2 = a + x^2 :=
  sq_sqrt (by positivity)

/-- The transformed energy is on the same future shell. Includes the
massless limit and the zero vector by continuity. -/
theorem energy_boost (ha : 0 ≤ a) (b x : ℝ) :
    energy a (longitudinal a b x) = cosh b * energy a x - sinh b * x := by
  have hx : |x| ≤ energy a x := by
    simpa [energy, sqrt_sq_eq_abs] using
      sqrt_le_sqrt (show x^2 ≤ a + x^2 from le_add_of_nonneg_left ha)
  have hc : |sinh b| ≤ cosh b := by
    rw [← abs_of_pos (cosh_pos b), ← sq_le_sq]
    linarith [cosh_sq_sub_sinh_sq b]
  have hn : 0 ≤ cosh b * energy a x - sinh b * x := by
    refine sub_nonneg.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul]
    exact mul_le_mul hc hx (abs_nonneg _) (cosh_pos _).le
  have hsq : (cosh b * energy a x - sinh b * x)^2 = a + longitudinal a b x ^ 2 := by
    unfold longitudinal
    linear_combination (energy a x ^ 2 - x^2) * cosh_sq_sub_sinh_sq b + energy_sq ha x
  exact (sqrt_eq_iff_eq_sq (by positivity) hn).mpr hsq.symm

/-- Each transverse slice is mapped bijectively to itself. -/
theorem inverse (ha : 0 ≤ a) (b : ℝ) :
    Function.LeftInverse (longitudinal a (-b)) (longitudinal a b) := by
  intro x
  rw [longitudinal, energy_boost ha, longitudinal, cosh_neg, sinh_neg]
  linear_combination x * cosh_sq_sub_sinh_sq b

/-- The longitudinal derivative is the entire spatial Jacobian, since
the transverse coordinates are unchanged. -/
theorem jacobian (ha : 0 ≤ a) (b x : ℝ) (hx : 0 < energy a x) :
    HasDerivAt (longitudinal a b) (energy a (longitudinal a b x) / energy a x) x := by
  have hx' : 0 < a + x^2 := sqrt_pos.mp hx
  have he : HasDerivAt (energy a) (x / energy a x) x := by
    convert (((hasDerivAt_id' x).pow 2).const_add a).sqrt hx'.ne' using 1
    · rfl
    simp [energy]
    field_simp
  rw [energy_boost ha]
  convert ((hasDerivAt_id' x).const_mul (cosh b)).sub (he.const_mul (sinh b)) using 1
  · rfl
  field_simp

/-- On a slice of positive transverse mass, d p′/E′ = d p/E
as a change of variables for integrals on the whole line. -/
theorem integral_axis {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ha : 0 < a) (b : ℝ) (f : ℝ → V) :
    (∫ x : ℝ, (energy a x)⁻¹ • f (longitudinal a b x)) =
      ∫ x : ℝ, (energy a x)⁻¹ • f x := by
  have hp (x : ℝ) : 0 < energy a x := by unfold energy; positivity
  have hsur : Function.Surjective (longitudinal a b) := by
    intro x
    exact ⟨longitudinal a (-b) x, by simpa using inverse ha.le (-b) x⟩
  have h := integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
    (fun x _ => (jacobian ha.le b x (hp x)).hasDerivWithinAt)
    (inverse ha.le b).injective.injOn (fun x => (energy a x)⁻¹ • f x)
  rw [image_univ_of_surjective hsur, setIntegral_univ, setIntegral_univ] at h
  rw [h]
  apply integral_congr_ae
  filter_upwards with x
  rw [abs_of_pos (div_pos (hp _) (hp x)), smul_smul]
  congr 1
  have := hp (longitudinal a b x)
  field_simp

/-- Three-momentum, transverse pair followed by longitudinal coordinate. -/
abbrev Spatial := (ℝ × ℝ) × ℝ

/-- The shell parametrised by the laboratory three-momentum. -/
def point (m : ℝ) (q : Spatial) : Four :=
  components (energy (m^2 + q.1.1^2 + q.1.2^2) q.2) q.2 q.1.1 q.1.2

/-- The parametrisation satisfies the mass-shell equation. -/
theorem point_mass (m : ℝ) (q : Spatial) : pair (point m q) (point m q) = m^2 := by
  rw [point, pair_components]
  nlinarith [energy_sq (a := m^2 + q.1.1^2 + q.1.2^2) (by positivity) q.2]

/-- A boost preserves the future branch as well as the mass. -/
theorem point_boost (m b : ℝ) (q : Spatial) :
    (boost b).1 *ᵥ point m q =
      point m (q.1, longitudinal (m^2 + q.1.1^2 + q.1.2^2) b q.2) := by
  unfold point
  rw [boost_components, energy_boost (by positivity)]
  rfl

/-- The scalar equilibrium in rapidity coordinates. Both the gas
and the measuring frame may be moving along the first axis. -/
theorem boosted_distribution (β μ b y : ℝ) (p : Four) :
    distribution β μ (velocity (y - b)) ((boost b).1 *ᵥ p) =
      distribution β μ (velocity y) p := by
  rw [← boost_velocity, scalar]

/-- Any comoving energy on the future shell is bounded below by the rest
mass. This supplies the domain of the Bose distribution when μ < m. -/
theorem measured_ge_mass (m y : ℝ) (q : Spatial) :
    m ≤ pair (velocity y) (point m q) := by
  rw [point, measured_energy, ← energy_boost (by positivity)]
  unfold energy
  refine (le_abs_self m).trans ?_
  rw [← sqrt_sq_eq_abs]
  apply sqrt_le_sqrt
  exact le_add_of_le_of_nonneg
    (le_add_of_le_of_nonneg (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
    (sq_nonneg _)

/-- Density relative to d³p of the integral of f against d³p/E. -/
def weighted {V : Type*} [SMul ℝ V] (m : ℝ) (f : Four → V) (q : Spatial) : V :=
  (point m q time)⁻¹ • f (point m q)

/-- Boost invariance of the mass-shell measure. Integrability is required
in both charts for Fubini's theorem. The result also applies to vector moments. -/
theorem integral_boost {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m b : ℝ) (f : Four → V) (h : Integrable (weighted m f))
    (h' : Integrable (weighted m (fun p => f ((boost b).1 *ᵥ p)))) :
    (∫ q, weighted m (fun p => f ((boost b).1 *ᵥ p)) q) = ∫ q, weighted m f q := by
  refine (integral_prod _ h').trans (Eq.trans ?_ (integral_prod _ h).symm)
  apply integral_congr_ae
  have h0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by
    simp [ae_iff]
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h0] with r hr
  have ha : 0 < m^2 + r.1^2 + r.2^2 := by positivity
  simp only [weighted, point_boost]
  exact integral_axis ha b (fun x => f (point m (r, x)))

/-- In the rest frame, the weight used for Maxwell–Jüttner moments
is recovered after separating the momentum-independent fugacity factor.
The dimensionless momentum is p/m. -/
theorem rest_weight {m : ℝ} (hm : 0 < m) (β μ x : ℝ) :
    distribution β μ (velocity 0) (point m ((0, 0), m*x)) =
      exp (β * (μ - m)) * Juttner.weight (β*m) x := by
  have he : energy (m^2) (m*x) = m * Juttner.lorentz x := by
    unfold energy Juttner.lorentz
    rw [show m^2 + (m*x)^2 = m^2 * (1+x^2) by ring, sqrt_mul (sq_nonneg _), sqrt_sq hm.le]
  simp only [distribution, point, measured_energy, cosh_zero, sinh_zero,
    one_mul, zero_mul, sub_zero, zero_pow (by decide : 2 ≠ 0),
    add_zero, he, Juttner.weight, Juttner.kinetic, ← exp_add]
  congr 1
  ring

end

end PhyslibStatisticalMechanics.MassShell
