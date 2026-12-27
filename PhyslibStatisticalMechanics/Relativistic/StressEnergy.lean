/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.Distribution
import Mathlib.Analysis.Matrix.Normed

/-!
# Current and stress-energy from the distribution

With c = 1, contravariant indices and signature (+,−,−,−), integrate
p and p ⊗ p against f d³p/E. The scalar transformation of f and the
integrability of the two moments in each frame are inputs. The change
of variables gives their vector and tensor transformation laws for an
axial boost.

For a rest-frame occupation depending only on energy, reflections and
cyclic permutations of momentum coordinates force the current and
stress-energy into perfect-fluid form. No collision law or equation of
state is needed. The trace then fixes the pressure of a massless gas.
-/

namespace PhyslibStatisticalMechanics.StressEnergy

open Matrix MeasureTheory Real MassShell
open scoped Matrix.Norms.Elementwise

noncomputable section

/-- A rank-two contravariant tensor in the same coordinates as the momentum. -/
abbrev Tensor := Matrix Coord Coord ℝ

/-- Integrability of a vector or tensor moment against d³p/E. The matrix
norm used for rank two is the maximum of the absolute entries. -/
abbrev FiniteMoment {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (m : ℝ) (F : Four → V) : Prop := Integrable (weighted m F)

/-- Integrand for the current before the mass-shell weight. -/
def flow (f : Four → ℝ) (p : Four) : Four := f p • p

/-- Integrand for the stress before the mass-shell weight. -/
def flux (f : Four → ℝ) (p : Four) : Tensor := f p • vecMulVec p p

/-- The number current N. -/
def current (m : ℝ) (f : Four → ℝ) : Four := ∫ q, weighted m (flow f) q

/-- The stress-energy tensor T. -/
def stress (m : ℝ) (f : Four → ℝ) : Tensor := ∫ q, weighted m (flux f) q

private theorem moment_transform {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (m b : ℝ) (L : V →L[ℝ] V) (F G : Four → V)
    (h : ∀ p, G ((boost b).1 *ᵥ p) = L (F p))
    (hF : Integrable (weighted m F)) (hG : Integrable (weighted m G)) :
    (∫ q, weighted m G q) = L (∫ q, weighted m F q) := by
  have e : weighted m (fun p => G ((boost b).1 *ᵥ p)) =
      fun q => L (weighted m F q) := by
    funext q
    simp only [weighted, h, map_smul]
  have hi : Integrable (weighted m (fun p => G ((boost b).1 *ᵥ p))) := by
    rw [e]
    exact L.integrable_comp hF
  rw [← integral_boost m b G hG hi, e, L.integral_comp_comm hF]

variable {m b : ℝ} {f g : Four → ℝ}

/-- The first moment transforms as N′ = ΛN. -/
theorem current_transform (h : ∀ p, g ((boost b).1 *ᵥ p) = f p)
    (hf : FiniteMoment m (flow f)) (hg : FiniteMoment m (flow g)) :
    current m g = (boost b).1 *ᵥ current m f := by
  refine moment_transform m b ((boost b).1.mulVecLin.toContinuousLinearMap) _ _ ?_ hf hg
  intro p
  change flow g _ = (boost b).1 *ᵥ flow f p
  rw [flow, h, flow, mulVec_smul]

private def transform (Λ : LorentzGroup 3) : Tensor →L[ℝ] Tensor :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => Λ.1 * A * Λ.1ᵀ
    map_add' := by intro A B; rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' := by intro r A; rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }

/-- The second moment transforms as T′ = Λ T Λᵀ. -/
theorem stress_transform (h : ∀ p, g ((boost b).1 *ᵥ p) = f p)
    (hf : FiniteMoment m (flux f)) (hg : FiniteMoment m (flux g)) :
    stress m g = (boost b).1 * stress m f * (boost b).1ᵀ := by
  refine moment_transform m b (transform (boost b)) _ _ ?_ hf hg
  intro p
  change flux g _ = (boost b).1 * flux f p * (boost b).1ᵀ
  rw [flux, h, flux, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul,
    vecMul_transpose]

/-- Perfect-fluid form in terms of proper energy density, pressure and
a unit timelike four-velocity. -/
def perfect (ε P : ℝ) (u : Four) : Tensor :=
  (ε + P) • vecMulVec u u - P • minkowskiMatrix

/-- Every Lorentz transformation preserves the perfect-fluid form. -/
theorem perfect_transform (Λ : LorentzGroup 3) (ε P : ℝ) (u : Four) :
    Λ.1 * perfect ε P u * Λ.1ᵀ = perfect ε P (Λ.1 *ᵥ u) := by
  rw [perfect, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose, Matrix.mul_smul, Matrix.smul_mul,
    LorentzGroup.mul_minkowskiMatrix_mul_transpose, perfect]

/-- Component form for an active fluid rapidity y. The transverse pressure
stays fixed. In particular a moving gas has different longitudinal and
transverse stresses even for an isotropic rest distribution. -/
theorem lab_components (n ε P y : ℝ) :
    let N := n • velocity y
    let A := perfect ε P (velocity y)
    N time = n * cosh y ∧ N axis = n * sinh y ∧
    A time time = (ε+P) * cosh y ^ 2 - P ∧
    A time axis = (ε+P) * cosh y * sinh y ∧
    A axis axis = (ε+P) * sinh y ^ 2 + P ∧
    A (Sum.inr 1) (Sum.inr 1) = P := by
  simp [perfect, velocity, components, time, axis, minkowskiMatrix.as_diagonal,
    Matrix.vecMulVec_apply, sq, mul_assoc]

private def contraction : Tensor →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun A => trace (minkowskiMatrix * A)
    map_add' := by intro A B; rw [Matrix.mul_add, trace_add]
    map_smul' := by intro r A; rw [Matrix.mul_smul, trace_smul]; rfl }

/-- With one index lowered, the trace is invariant and equal to ε−3P. -/
theorem perfect_trace (ε P : ℝ) {u : Four} (hu : pair u u = 1) :
    trace (minkowskiMatrix * perfect ε P u) = ε - 3*P := by
  rw [perfect, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, mul_vecMulVec,
    minkowskiMatrix.sq, trace_sub, trace_smul, trace_vecMulVec, dotProduct_comm,
    ← pair, hu, trace_smul, trace_one]
  norm_num [Coord]
  ring

/-- The quadratic contraction TᵃᵇTₐᵦ equals the trace of the square
of the mixed tensor, independent of the fluid velocity. -/
theorem perfect_contraction (ε P : ℝ) {u : Four} (hu : pair u u = 1) :
    trace ((minkowskiMatrix * perfect ε P u)^2) = ε^2 + 3*P^2 := by
  let Q := vecMulVec (minkowskiMatrix *ᵥ u) u
  have hq : Q * Q = Q := by
    unfold Q
    rw [vecMulVec_mul_vecMulVec, ← pair, hu, one_smul]
  have ht : trace Q = 1 := by
    unfold Q
    rw [trace_vecMulVec, dotProduct_comm]
    exact hu
  have e : minkowskiMatrix * perfect ε P u = (ε + P) • Q - P • (1 : Tensor) := by
    rw [perfect, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, minkowskiMatrix.sq,
      mul_vecMulVec]
  rw [e, sq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, hq, Matrix.one_mul, Matrix.mul_one,
    trace_sub, trace_smul, trace_one, ht, smul_eq_mul]
  norm_num [Coord]
  ring

/-- The kinetic trace is the integral of m² f against d³p/E, directly
from the mass shell. The tensor need not be isotropic. -/
theorem stress_trace (hf : FiniteMoment m (flux f)) :
    trace (minkowskiMatrix * stress m f) =
      m^2 * ∫ q, weighted m f q := by
  change contraction (∫ q, weighted m (flux f) q) = _
  refine (contraction.integral_comp_comm hf).symm.trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with q
  change trace (minkowskiMatrix * weighted m (flux f) q) = _
  rw [weighted, flux, Matrix.mul_smul, Matrix.mul_smul, mul_vecMulVec,
    trace_smul, trace_smul, trace_vecMulVec, dotProduct_comm, ← pair, point_mass]
  simp only [weighted, smul_eq_mul]
  ring

/-- Equivalent scalar formula for a component of the number current. -/
theorem current_entry (hf : FiniteMoment m (flow f)) (i : Coord) :
    current m f i = ∫ q, ((point m q time)⁻¹ * f (point m q)) * point m q i := by
  have e := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Coord => ℝ) i).integral_comp_comm hf
  refine e.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with q
  change weighted m (flow f) q i = _
  simp [weighted, flow, mul_assoc]

/-- Equivalent scalar formula for a component of the stress-energy tensor. -/
theorem stress_entry (hf : FiniteMoment m (flux f)) (i j : Coord) :
    stress m f i j =
      ∫ q, ((point m q time)⁻¹ * f (point m q)) * (point m q i * point m q j) := by
  have e := (entryLinearMap ℝ ℝ i j).toContinuousLinearMap.integral_comp_comm hf
  refine e.symm.trans ?_
  apply integral_congr_ae
  filter_upwards with q
  change weighted m (flux f) q i j = _
  simp [weighted, flux, Matrix.vecMulVec_apply, mul_assoc]

private def flip (i : Fin 3) : Spatial ≃ᵐ Spatial :=
  match i with
  | 0 => (MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg _)
  | 1 => ((MeasurableEquiv.neg _).prodCongr (MeasurableEquiv.refl _)).prodCongr
      (MeasurableEquiv.refl _)
  | 2 => ((MeasurableEquiv.refl _).prodCongr (MeasurableEquiv.neg _)).prodCongr
      (MeasurableEquiv.refl _)

private theorem flip_volume (i : Fin 3) :
    MeasurePreserving (flip i) volume volume := by
  have neg := Measure.measurePreserving_neg (volume : Measure ℝ)
  have id₁ := MeasurePreserving.id (volume : Measure ℝ)
  have id₂ := MeasurePreserving.id (volume : Measure (ℝ × ℝ))
  fin_cases i
  · exact id₂.prod neg
  · exact (neg.prod id₁).prod id₁
  · exact (id₁.prod neg).prod id₁

private theorem point_flip (i : Fin 3) (q : Spatial) (j : Coord) :
    point m (flip i q) j =
      if j = Sum.inr i then -point m q j else point m q j := by
  have f0 : flip 0 q = (q.1, -q.2) := rfl
  have f1 : flip 1 q = ((-q.1.1, q.1.2), q.2) := rfl
  have f2 : flip 2 q = ((q.1.1, -q.1.2), q.2) := rfl
  rcases j with j|j <;> fin_cases j <;> fin_cases i <;>
    simp [point, components, f0, f1, f2, energy]

private def cycleAxes : Spatial ≃ᵐ Spatial :=
  MeasurableEquiv.prodAssoc.trans MeasurableEquiv.prodComm

private theorem cycle_volume :
    MeasurePreserving cycleAxes volume volume :=
  Measure.measurePreserving_swap.comp volume_preserving_prodAssoc

private theorem cycle_time (q : Spatial) :
    point m (cycleAxes q) time = point m q time := by
  change energy (m^2 + q.1.2^2 + q.2^2) q.1.1 = energy (m^2 + q.1.1^2 + q.1.2^2) q.2
  unfold energy
  congr 1
  ring

/-- A distribution specified by energy alone in a particular rest frame. -/
def radial (φ : ℝ → ℝ) (p : Four) := φ (p time)

variable {φ : ℝ → ℝ}

/-- The odd part of the number current cancels by spatial reflection. -/
theorem isotropic_current (hf : FiniteMoment m (flow (radial φ))) :
    current m (radial φ) = current m (radial φ) time • velocity 0 := by
  funext i
  rcases i with i|i
  · fin_cases i
    simp [velocity, components, time]
  · have e : current m (radial φ) (Sum.inr i) = -current m (radial φ) (Sum.inr i) := by
      rw [current_entry hf, ← integral_neg]
      refine ((flip_volume i).integral_comp' _).symm.trans ?_
      apply integral_congr_ae
      filter_upwards with q
      simp [radial, point_flip, time]
    have hz : current m (radial φ) (Sum.inr i) = 0 := by linarith
    fin_cases i <;> simpa [velocity, components] using hz

private theorem off_diagonal (hf : FiniteMoment m (flux (radial φ))) (i : Fin 3)
    {j : Coord} (hj : j ≠ Sum.inr i) :
    stress m (radial φ) (Sum.inr i) j = 0 := by
  have e : stress m (radial φ) (Sum.inr i) j = -stress m (radial φ) (Sum.inr i) j := by
    rw [stress_entry hf, ← integral_neg]
    refine ((flip_volume i).integral_comp' _).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with q
    simp [radial, point_flip, time, hj]
  linarith

/-- The momentum flux tensor is symmetric even away from equilibrium. -/
theorem symmetric (hf : FiniteMoment m (flux f)) (i j : Coord) :
    stress m f i j = stress m f j i := by
  rw [stress_entry hf, stress_entry hf]
  apply integral_congr_ae
  filter_upwards with q
  rw [mul_comm (point m q i)]

private theorem pressure_eq (hf : FiniteMoment m (flux (radial φ))) (i : Fin 3) :
    stress m (radial φ) (Sum.inr i) (Sum.inr i) = stress m (radial φ) axis axis := by
  have step (i j : Coord) (h : ∀ q, point m (cycleAxes q) i = point m q j) :
      stress m (radial φ) i i = stress m (radial φ) j j := by
    rw [stress_entry hf, stress_entry hf]
    refine (cycle_volume.integral_comp' _).symm.trans ?_
    apply integral_congr_ae
    filter_upwards with q
    simp only [radial, h, cycle_time]
  fin_cases i
  · rfl
  · exact (step axis (Sum.inr 1) (fun _ => rfl)).symm
  · exact step (Sum.inr 2) axis (fun _ => rfl)

private theorem perfect_rest (ε P : ℝ) :
    perfect ε P (velocity 0) = Matrix.diagonal (components ε P P P) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    simp [perfect, velocity, components, minkowskiMatrix.as_diagonal,
      Matrix.vecMulVec_apply]

/-- Reflections kill the off-diagonal entries and cyclic permutation
makes the three pressures equal. Thus every energy-only occupation with
finite second moment has the perfect-fluid form at rest. -/
theorem isotropic_stress (hf : FiniteMoment m (flux (radial φ))) :
    stress m (radial φ) = perfect (stress m (radial φ) time time)
      (stress m (radial φ) axis axis) (velocity 0) := by
  rw [perfect_rest]
  ext i j
  rw [Matrix.diagonal_apply]
  by_cases h : i = j
  · rw [ite_eq_left h, h]
    rcases j with j|j
    · fin_cases j
      rfl
    · fin_cases j <;> exact pressure_eq hf _
  rw [ite_eq_right h]
  rcases i with i|i
  · rcases j with j|j
    · exact False.elim (h (congrArg Sum.inl (Subsingleton.elim _ _)))
    · exact (symmetric hf _ _).trans (off_diagonal hf j h)
  · exact off_diagonal hf i (Ne.symm h)

/-- For a massless isotropic gas ε = 3P follows from the kinetic
trace and symmetry, independently of the radial spectral shape. -/
theorem radiation_pressure (hf : FiniteMoment 0 (flux (radial φ))) :
    stress 0 (radial φ) axis axis = stress 0 (radial φ) time time / 3 := by
  have h := stress_trace hf
  rw [isotropic_stress hf, perfect_trace _ _ (velocity_unit 0), zero_pow (by decide : 2 ≠ 0),
    zero_mul] at h
  linarith

/-- The boosted equilibrium second moment has the active laboratory
rapidity y. The rest occupation φ need not be classical. -/
theorem moving_fluid (m y : ℝ) (φ : ℝ → ℝ)
    (hr : FiniteMoment m (flux (radial φ)))
    (hl : FiniteMoment m (flux (fun p => φ (pair (velocity y) p)))) :
    stress m (fun p => φ (pair (velocity y) p)) =
      perfect (stress m (radial φ) time time) (stress m (radial φ) axis axis)
        (velocity y) := by
  have hv : (boost (-y)).1 *ᵥ velocity 0 = velocity y := by simp [boost_velocity]
  have h (p : Four) : φ (pair (velocity y) ((boost (-y)).1 *ᵥ p)) = radial φ p := by
    rw [← hv, pair_transform]
    simp [radial, velocity, pair, components, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_three, minkowskiMatrix.mulVec_inl_0, time]
  rw [stress_transform (b := -y) h hr hl]
  conv_lhs => rw [isotropic_stress hr, perfect_transform, hv]

/-! ## An integrable family in every inertial frame -/

private theorem point_continuous (m : ℝ) (i : Coord) :
    Continuous fun q => point m q i := by
  rcases i with i|i <;> fin_cases i <;>
    simp [point, components, energy] <;> fun_prop

private theorem point_bound (m : ℝ) (q : Spatial) (i : Coord) :
    |point m q i| ≤ point m q time := by
  have h : 0 ≤ energy (m^2 + q.1.1^2 + q.1.2^2) q.2 := sqrt_nonneg _
  rcases i with i|i
  · fin_cases i
    exact (abs_of_nonneg h).le
  suffices (point m q (Sum.inr i))^2 ≤ energy (m^2 + q.1.1^2 + q.1.2^2) q.2 ^ 2 by
    exact (sq_le_sq.mp this).trans (abs_of_nonneg h).le
  rw [energy_sq (by positivity)]
  fin_cases i <;> simp [point, components] <;> nlinarith [sq_nonneg m, sq_nonneg q.1.1,
    sq_nonneg q.1.2, sq_nonneg q.2]

private theorem integrable_abs {d : ℝ} (hd : 0 < d) :
    Integrable fun x : ℝ => exp (-d * |x|) := by
  have hp : IntegrableOn (fun x : ℝ => exp (-d * |x|)) (Set.Ioi 0) := by
    have e : IntegrableOn (fun x : ℝ => exp (-d * x)) (Set.Ioi 0) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num : (-1:ℝ) < 0)
        (by norm_num : (0:ℝ) < 1) hd
    refine e.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [abs_of_pos hx]
  rw [← integrableOn_univ, ← @Set.Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
    integrableOn_Ici_iff_integrableOn_Ioi]
  refine ⟨?_, hp⟩
  rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
  simpa only [Function.comp_def, abs_neg, Set.neg_preimage, Set.neg_Iio, neg_zero] using hp

private theorem integrable_energy_tail (m : ℝ) {d : ℝ} (hd : 0 < d) :
    Integrable fun q => exp (-d * point m q time) := by
  have h := integrable_abs (d := d/3) (by positivity)
  refine ((h.mul_prod h).mul_prod h).mono'
    ((Real.continuous_exp.comp ((point_continuous m time).const_mul (-d))).aestronglyMeasurable) ?_
  filter_upwards with q
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_add, ← exp_add, exp_le_exp]
  have hx : |q.2| ≤ point m q time := point_bound m q axis
  have hy : |q.1.1| ≤ point m q time := point_bound m q (Sum.inr 1)
  have hz : |q.1.2| ≤ point m q time := point_bound m q (Sum.inr 2)
  linear_combination d/3*hx + d/3*hy + d/3*hz

private theorem measured_lower (m y : ℝ) (q : Spatial) :
    (cosh y - |sinh y|) * point m q time ≤ pair (velocity y) (point m q) := by
  have hx : |q.2| ≤ point m q time := point_bound m q axis
  have h := (le_abs_self (sinh y * q.2)).trans
    ((abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left hx (abs_nonneg _)))
  rw [sub_mul]
  exact (sub_le_sub_left h (cosh y * point m q time)).trans_eq
    (measured_energy y _ _ _ _).symm

/-- Exponential decay of the moving classical distribution controls
both moments. No compact momentum cut-off or positive mass is needed. -/
theorem finite_classical {β : ℝ} (hβ : 0 < β) (m μ y : ℝ) :
    FiniteMoment m (flow (distribution β μ (velocity y))) ∧
      FiniteMoment m (flux (distribution β μ (velocity y))) := by
  let F := distribution β μ (velocity y)
  let E := fun q => point m q time
  let d := β * (cosh y - |sinh y|) / 2
  have hc : |sinh y| < cosh y := by
    rw [← abs_of_pos (cosh_pos y), ← sq_lt_sq]
    linarith [cosh_sq_sub_sinh_sq y]
  have hd : 0 < d := by unfold d; exact div_pos (mul_pos hβ (sub_pos.mpr hc)) two_pos
  have econt := point_continuous m time
  have fcont : Continuous fun q => F (point m q) := by
    simp only [F, distribution, point, measured_energy, energy]
    fun_prop
  have hi := (integrable_energy_tail m hd).const_mul (exp (β*μ))
  have hf (q) : F (point m q) * exp (d * E q) ≤ exp (β*μ) * exp (-d * E q) := by
    unfold F distribution
    rw [← exp_add, ← exp_add, exp_le_exp]
    unfold d E
    linear_combination β * measured_lower m y q
  have hp (q) : 0 < F (point m q) := exp_pos _
  have he (q) : 0 ≤ E q := sqrt_nonneg _
  have hi' := econt.measurable.inv.aestronglyMeasurable (μ := volume)
  constructor
  · apply hi.mono'
    · exact hi'.smul (fcont.smul (continuous_pi (point_continuous m))).aestronglyMeasurable
    filter_upwards with q
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => ?_
    simp only [weighted, flow, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    apply le_trans _ (hf q)
    have hn : 1 ≤ exp (d * E q) := one_le_exp_iff.mpr (mul_nonneg hd.le (he q))
    apply le_trans _ (le_mul_of_one_le_right (hp q).le hn)
    by_cases h0 : E q = 0
    · change |E q|⁻¹ * _ ≤ _
      rw [h0, abs_zero, _root_.inv_zero, zero_mul]
      exact (hp _).le
    change |E q|⁻¹ * (|F (point m q)| * |point m q i|) ≤ _
    rw [abs_of_nonneg (he q), abs_of_pos (hp q), inv_mul_le_iff₀ (lt_of_le_of_ne (he q)
      (Ne.symm h0)), mul_comm (E q)]
    exact mul_le_mul_of_nonneg_left (point_bound m q i) (hp _).le
  · refine (hi.const_mul d⁻¹).mono' ?_ ?_
    · have hc' : Continuous (fun q => vecMulVec (point m q) (point m q)) := by
        exact continuous_matrix fun i j => (point_continuous m i).mul (point_continuous m j)
      have : TopologicalSpace.PseudoMetrizableSpace Tensor :=
        inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Coord → Coord → ℝ))
      exact hi'.smul (fcont.smul hc').aestronglyMeasurable
    filter_upwards with q
    refine (Matrix.norm_le_iff (by positivity)).mpr fun i j => ?_
    simp only [weighted, flux, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
      Real.norm_eq_abs, abs_mul, abs_inv]
    change |E q|⁻¹ * (|F (point m q)| * (|point m q i| * |point m q j|)) ≤ _
    rw [abs_of_nonneg (he q), abs_of_pos (hp q), le_inv_mul_iff₀ hd]
    apply le_trans _ (hf q)
    by_cases h0 : E q = 0
    · rw [h0, _root_.inv_zero, zero_mul, mul_zero]
      exact mul_nonneg (hp _).le (exp_pos _).le
    have hq := mul_le_mul (point_bound m q i) (point_bound m q j) (abs_nonneg _) (he q)
    apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hq (hp q).le) (inv_nonneg.mpr (he q))) hd.le)
    change d * ((E q)⁻¹ * (F (point m q) * (E q * E q))) ≤ _
    rw [show d * ((E q)⁻¹ * (F (point m q) * (E q * E q))) =
        F (point m q) * (d * E q) by field_simp]
    exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (d*E q)]) (hp q).le

/-- The thermal gas is a concrete realisation of the perfect fluid,
including at zero mass. The parameters on the right are integrals in
the rest frame. Exponential decay supplies all integrability hypotheses. -/
theorem classical_fluid {β : ℝ} (hβ : 0 < β) (m μ y : ℝ) :
    let rest := distribution β μ (velocity 0)
    let lab := distribution β μ (velocity y)
    current m lab = current m rest time • velocity y ∧
    stress m lab = perfect (stress m rest time time) (stress m rest axis axis)
      (velocity y) := by
  have hr := finite_classical hβ m μ 0
  have hl := finite_classical hβ m μ y
  have h (p : Four) : distribution β μ (velocity y) ((boost (-y)).1 *ᵥ p) =
      distribution β μ (velocity 0) p := by
    simpa using boosted_distribution β μ (-y) 0 p
  have e : distribution β μ (velocity 0) = radial (fun E => exp (β*(μ-E))) := by
    funext p
    simp [distribution, radial, velocity, pair, components, dotProduct, Fintype.sum_sum_type,
      Fin.sum_univ_three, minkowskiMatrix.mulVec_inl_0, time]
  have hN := current_transform h hr.1 hl.1
  have hT := stress_transform h hr.2 hl.2
  rw [e] at hr hN hT
  dsimp only
  rw [e, hN, hT]
  constructor
  · conv_lhs => rw [isotropic_current hr.1, mulVec_smul, boost_velocity, zero_sub, neg_neg]
  · conv_lhs => rw [isotropic_stress hr.2, perfect_transform, boost_velocity, zero_sub, neg_neg]

end

end PhyslibStatisticalMechanics.StressEnergy
