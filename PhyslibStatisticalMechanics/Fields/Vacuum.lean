/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.LHopital
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith

/-!
# The Minkowski vacuum along a uniformly accelerated orbit

Use c = ℏ = k_B = 1 and signature (−,+,+,+). Take as input the massless
real scalar vacuum two-point function in four-dimensional flat spacetime.
Away from the light cone its value is 1/(4π² times the squared interval).
For the Wightman ordering use the boundary value from **below** in complex
proper time. We never integrate through the coincidence pole.

The hyperbola has a stationary pullback. With z the proper time difference
times the proper acceleration, its dimensionless kernel is −1/(4 sinh²(z/2)).
This is holomorphic on −2π < Im z < 0. An estimate uniform on each closed
substrip gives an actual contour shift of the Fourier integral. Imaginary
periodicity alone would not justify such a shift. The detector calculation
uses this result to evaluate the spectrum at the middle of the strip.
-/

@[expose] public section

namespace PhyslibStatisticalMechanics.Vacuum

open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology Interval

noncomputable section

variable {a t x y v w : ℝ}

/-- Scalar Wightman function at a non-null separation. Here x is the signed
longitudinal displacement with transverse displacement zero, or the spatial
distance when only its square matters. -/
def twoPoint (t x : ℝ) : ℝ := 1 / (4 * π^2 * (x^2 - t^2))

/-- The off-cone correlation is unchanged by a longitudinal boost of rapidity b. -/
theorem boost (b : ℝ) (hne : x^2 ≠ t^2) :
    twoPoint (cosh b * t - sinh b * x) (cosh b * x - sinh b * t) = twoPoint t x ∧
    twoPoint t x ≠ 0 := by
  have h : (cosh b * x - sinh b * t)^2 - (cosh b * t - sinh b * x)^2 = x^2 - t^2 := by
    linear_combination (x^2 - t^2) * cosh_sq_sub_sinh_sq b
  rw [twoPoint, twoPoint, h]
  exact ⟨rfl, one_div_ne_zero (mul_ne_zero (by positivity) (sub_ne_zero.mpr hne))⟩

/-- Equal-time correlations at nonzero separation fall as the inverse square. -/
theorem spacelike (hx : x ≠ 0) :
    0 < twoPoint 0 x ∧ x^2 * twoPoint 0 x = 1 / (4 * π^2) := by
  simp only [twoPoint, ne_eq, zero_pow, OfNat.ofNat_ne_zero, not_false_eq_true, sub_zero]
  exact ⟨by positivity, by field_simp⟩

/-- Inertial time at proper time τ on the right hyperbola. -/
def time (a τ : ℝ) : ℝ := sinh (a*τ) / a

/-- Longitudinal position at proper time τ on the right hyperbola. -/
def position (a τ : ℝ) : ℝ := cosh (a*τ) / a

/-- The separation of any two points on the orbit depends only on the
proper time difference s. -/
theorem interval (ha : 0 < a) (τ s : ℝ) :
    (position a (τ+s) - position a τ)^2 - (time a (τ+s) - time a τ)^2 =
      -4 * sinh (a*s/2)^2 / a^2 := by
  have h : cosh (a*(τ+s) - a*τ) = 2 * sinh (a*s/2)^2 + 1 := by
    rw [show a*(τ+s) - a*τ = 2 * (a*s/2) by ring, cosh_two_mul, cosh_sq]
    ring
  rw [cosh_sub] at h
  unfold position time
  field_simp
  linear_combination cosh_sq_sub_sinh_sq (a*(τ+s)) + cosh_sq_sub_sinh_sq (a*τ) - 2*h

/-- Sample the orbit at proper time lag s from its instant of rest.
This is defined away from coincidence for positive acceleration. -/
def sample (a s : ℝ) := twoPoint (time a s - time a 0) (position a s - position a 0)

/-- The interval is timelike. Here the sign of L² is chosen positive
for timelike separation, so the sampled correlation is −1/(4π²L²). -/
theorem sample_eq (ha : 0 < a) {s : ℝ} (hs : s ≠ 0) :
    let Lsq := 4 * sinh (a*s/2)^2 / a^2
    0 < Lsq ∧ sample a s = -1 / (4*π^2*Lsq) := by
  have h := interval ha 0 s
  rw [zero_add] at h
  have hn : sinh (a*s/2) ≠ 0 := by
    rw [Ne, sinh_eq_zero]
    exact div_ne_zero (mul_ne_zero ha.ne' hs) (by norm_num)
  refine ⟨by positivity, ?_⟩
  rw [sample, twoPoint, h, neg_mul, neg_div, mul_neg, div_neg_eq_neg_div, neg_div]

private lemma sinh_limit :
    Tendsto (fun x : ℝ => sinh x / x) (𝓝[≠] 0) (𝓝 1) := by
  simpa [div_eq_mul_inv, mul_comm] using (hasDerivAt_sinh 0).tendsto_slope_zero

private lemma cosh_limit :
    Tendsto (fun x : ℝ => (cosh x - 1) / x^2) (𝓝[≠] 0) (𝓝 (1/2)) := by
  have h : Tendsto (fun x : ℝ => cosh x + 1) (𝓝[≠] 0) (𝓝 2) := by
    simpa [one_add_one_eq_two] using
      (continuous_cosh.continuousWithinAt (s := {0}ᶜ) (x := 0)).tendsto.add_const 1
  have k := (sinh_limit.pow 2).div h (by norm_num)
  rw [one_pow] at k
  refine k.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => ?_)
  have hx' : x ≠ 0 := hx
  have hp := cosh_pos x
  simp only [Pi.div_apply]
  field_simp
  linarith [cosh_sq_sub_sinh_sq x]

private lemma sinh_cubic :
    Tendsto (fun x : ℝ => (sinh x - x) / x^3) (𝓝[≠] 0) (𝓝 (1/6)) := by
  refine HasDerivAt.lhopital_zero_nhdsNE
    (f' := fun x => cosh x - 1) (g' := fun x => 3 * x^2)
    (Eventually.of_forall fun x => (hasDerivAt_sinh x).sub (hasDerivAt_id' x))
    (Eventually.of_forall fun x => ?_) (eventually_mem_nhdsWithin.mono fun x hx => ?_)
    ?_ ?_ ?_
  · simpa using! (hasDerivAt_id' x).pow 3
  · have hx' : x ≠ 0 := hx
    exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx')
  · simpa using! ((continuous_sinh.sub continuous_id).continuousWithinAt
      (s := {0}ᶜ) (x := 0)).tendsto
  · simpa using! ((continuous_id.pow 3).continuousWithinAt
      (s := {0}ᶜ) (x := (0 : ℝ))).tendsto
  · convert (cosh_limit.div_const 3) using 1
    · funext x
      rw [div_div, mul_comm (x^2)]
    · norm_num

private lemma scale_lag {c : ℝ} (hc : c ≠ 0) :
    Tendsto (fun x : ℝ => c*x/2) (𝓝[≠] 0) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun x hx => ?_⟩
  · simpa using! ((continuous_id.const_mul c).div_const 2).continuousWithinAt
      (s := {0}ᶜ) (x := 0) |>.tendsto
  · exact div_ne_zero (mul_ne_zero hc hx) (by norm_num)

/-- As acceleration goes to zero the inertial time separation tends to the
proper time lag and the spatial displacement tends to zero. -/
theorem worldline_limit {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun a => time a s - time a 0) (𝓝[≠] 0) (𝓝 s) ∧
    Tendsto (fun a => position a s - position a 0) (𝓝[≠] 0) (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => a*s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    convert scale_lag (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hs) using 1
    funext a
    ring
  constructor
  · have k := (sinh_limit.comp h).mul_const s
    rw [one_mul] at k
    refine k.congr' (Eventually.of_forall fun a => ?_)
    simp only [Function.comp_apply, time, mul_zero, sinh_zero, zero_div, sub_zero, div_mul_eq_div_div]
    rw [div_mul_cancel₀ _ hs]
  · have k := ((cosh_limit.comp h).mul
      ((tendsto_nhdsWithin_of_tendsto_nhds (s := {0}ᶜ)
        (tendsto_id (x := 𝓝 (0 : ℝ)))).mul_const (s^2)))
    rw [zero_mul, mul_zero] at k
    refine k.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun a ha => ?_)
    have hn : a ≠ 0 := ha
    simp only [Function.comp_apply, position, mul_zero, cosh_zero, id_eq]
    field_simp

/-- At fixed nonzero lag the inertial value is recovered as a tends to zero. -/
theorem inertial_limit {s : ℝ} (hs : s ≠ 0) :
    Tendsto (fun a => sample a s) (𝓝[>] 0) (𝓝 (twoPoint s 0)) := by
  have h := ((sinh_limit.comp (scale_lag hs)).inv₀ one_ne_zero).pow 2
  have h' := h.const_mul (twoPoint s 0)
  rw [inv_one, one_pow, mul_one] at h'
  refine (h'.mono_left (nhdsWithin_mono _ (fun _ hx => ne_of_gt hx))).congr'
    (eventuallyEq_of_mem self_mem_nhdsWithin fun a ha => ?_)
  have ha' : 0 < a := ha
  have hn : sinh (a*s/2) ≠ 0 := by
    rw [Ne, sinh_eq_zero]
    exact div_ne_zero (mul_ne_zero ha'.ne' hs) (by norm_num)
  simp only [Function.comp_apply, (sample_eq ha' hs).2, twoPoint, mul_comm s a]
  field_simp
  ring

/-- Subtracting the inertial correlation removes the short-distance
singularity. The finite coincidence limit is proportional to a². -/
theorem coincidence_limit (ha : 0 < a) :
    Tendsto (fun s => sample a s - twoPoint s 0) (𝓝[≠] 0) (𝓝 (a^2 / (48*π^2))) := by
  have h := (sinh_cubic.mul (sinh_limit.add_const 1)).div (sinh_limit.pow 2) (by norm_num)
  have k := (h.comp (scale_lag ha.ne')).const_mul (a^2/(16*π^2))
  rw [show a^2/(16*π^2) * (1/6 * (1+1) / 1^2) = a^2 / (48*π^2) by ring] at k
  refine k.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun s hs => ?_)
  have hs' : s ≠ 0 := hs
  have hn : sinh (a*s/2) ≠ 0 := by
    rw [Ne, sinh_eq_zero]
    exact div_ne_zero (mul_ne_zero ha.ne' hs') (by norm_num)
  simp only [Function.comp_apply, (sample_eq ha hs').2, twoPoint, Pi.div_apply]
  field_simp
  ring

/-- The dimensionless meromorphic kernel on the accelerated worldline.
Physical normalisation is a²/(4π²). Only values away from poles are used. -/
def kernel (z : ℂ) : ℂ := -1 / (4 * Complex.sinh (z / 2)^2)

/-- The kernel is the pullback of the stated Minkowski vacuum for distinct points. -/
theorem pullback (ha : 0 < a) (τ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    (twoPoint (time a (τ+s) - time a τ) (position a (τ+s) - position a τ) : ℂ) =
    (a : ℂ)^2 / (4 * (π : ℂ)^2) * kernel (a*s) := by
  have hn : sinh (a*s/2) ≠ 0 := by
    rw [Ne, sinh_eq_zero]
    exact div_ne_zero (mul_ne_zero ha.ne' hs) (by norm_num)
  rw [twoPoint, interval ha, kernel, show (a : ℂ)*s/2 = ↑(a*s/2) by push_cast; rfl,
    ← Complex.ofReal_sinh]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have ha' : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hn' : (sinh (a*s/2) : ℂ) ≠ 0 := by exact_mod_cast hn
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  field_simp

/-- Shift by one negative imaginary period. The physical interpretation is
on regular points, with the two edges approached from inside the strip. -/
theorem imaginary_period (z : ℂ) : kernel (z - 2*π*I) = kernel z := by
  unfold kernel
  rw [show (z - 2*π*I) / 2 = z/2 - π*I by ring, Complex.sinh_sub_pi_mul_I, neg_sq]

/-- Reflect about the middle of the strip, interchanging the two orderings. -/
theorem reflection (z : ℂ) : kernel (-z - 2*π*I) = kernel z := by
  rw [imaginary_period, kernel, kernel, neg_div (2 : ℂ), Complex.sinh_neg, neg_sq]

/-- Allowed imaginary parts for the dimensionless time difference. -/
def strip : Set ℝ := Ioo (-(2*π)) 0

private lemma norm_sinh (x y : ℝ) :
    ‖Complex.sinh ((x : ℂ) + y*I)‖^2 = sinh x ^ 2 + sin y ^ 2 := by
  rw [Complex.sinh_add, Complex.sinh_mul_I, Complex.cosh_mul_I,
    ← Complex.ofReal_sinh, ← Complex.ofReal_cosh, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← mul_assoc _ _ I, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add]
  linear_combination (sin y)^2 * cosh_sq_sub_sinh_sq x + (sinh x)^2 * sin_sq_add_cos_sq y

private lemma norm_den (x y : ℝ) :
    ‖4 * Complex.sinh (((x : ℂ) + y*I) / 2)^2‖ =
      4 * (sinh (x/2)^2 + sin (y/2)^2) := by
  rw [norm_mul, norm_pow, Complex.norm_ofNat,
    show ((x : ℂ) + y*I)/2 = ↑(x/2) + ↑(y/2)*I by push_cast; ring, norm_sinh]

private lemma sin_sq_pos (hy : y ∈ strip) : 0 < sin (y/2)^2 := by
  have h : 0 < sin (-(y/2)) := sin_pos_of_pos_of_lt_pi (by linarith [hy.2]) (by linarith [hy.1])
  rw [← neg_sq, ← sin_neg]
  exact sq_pos_of_pos h

private lemma regular (z : ℂ) (hz : z.im ∈ strip) : 4 * Complex.sinh (z / 2)^2 ≠ 0 := by
  rw [← norm_pos_iff, ← Complex.re_add_im z, norm_den]
  exact mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sin_sq_pos hz))

/-- Holomorphy in the open strip. -/
theorem differentiableAt_kernel (z : ℂ) (hz : z.im ∈ strip) :
    DifferentiableAt ℂ kernel z := by
  unfold kernel
  exact (differentiableAt_const (-1 : ℂ)).div (by fun_prop) (regular z hz)

/-- The sign convention is exp(−i ω z) for positive excitation gap ω. -/
def weighted (ω : ℝ) (z : ℂ) : ℂ := Complex.exp (-ω * I * z) * kernel z

private lemma diff (ω : ℝ) (z : ℂ) (hz : z.im ∈ strip) :
    DifferentiableAt ℂ (weighted ω) z := by
  unfold weighted
  exact DifferentiableAt.mul (by fun_prop) (differentiableAt_kernel z hz)

private lemma between (hv : v ∈ strip) (hw : w ∈ strip) {u : ℝ} (hu : u ∈ [[v,w]]) :
    u ∈ strip := by
  rcases mem_uIcc.mp hu with h | h
  · exact ⟨hv.1.trans_le h.1, h.2.trans_lt hw.2⟩
  · exact ⟨hw.1.trans_le h.1, h.2.trans_lt hv.2⟩

private lemma sinh_sq_lower (r : ℝ) : r^2 ≤ sinh r^2 := by
  rcases le_total 0 r with h | h
  · exact pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) _
  · rw [← neg_sq r, ← neg_sq (sinh r), ← sinh_neg]
    exact pow_le_pow_left₀ (neg_nonneg.mpr h) (self_le_sinh_iff.mpr (neg_nonneg.mpr h)) _

/-- The Fourier integrand is absolutely bounded by an integrable function,
uniformly over each closed substrip. -/
theorem majorant (ω : ℝ) (hv : v ∈ strip) (hw : w ∈ strip) :
    ∃ C : ℝ, ∀ y ∈ [[v,w]], ∀ x : ℝ,
      ‖weighted ω (x + y*I)‖ ≤ C * (1 + x^2)⁻¹ := by
  obtain ⟨m,hm,hmin⟩ := isCompact_uIcc.exists_isMinOn ⟨v,left_mem_uIcc⟩
    (f := fun y => 4 * sin (y/2)^2) (by fun_prop)
  let K := min 1 (4 * sin (m/2)^2)
  have hk : 0 < K := lt_min zero_lt_one (mul_pos (by norm_num) (sin_sq_pos (between hv hw hm)))
  refine ⟨exp (|ω| * (2*π)) / K, ?_⟩
  intro y hy x
  have hs := between hv hw hy
  have h₁ : ω*y ≤ |ω| * (2*π) := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_neg hs.2]
    exact mul_le_mul_of_nonneg_left (by linarith [hs.1]) (abs_nonneg ω)
  have h₂ : K * (1 + x^2) ≤ 4 * (sinh (x/2)^2 + sin (y/2)^2) := by
    have hx : K*x^2 ≤ x^2 := mul_le_of_le_one_left (sq_nonneg _) (min_le_left _ _)
    have hy' : K ≤ 4 * sin (y/2)^2 := (min_le_right _ _).trans (hmin hy)
    linarith [sinh_sq_lower (x/2)]
  rw [weighted, kernel, norm_mul, norm_div, norm_neg, norm_one, norm_den,
    Complex.norm_exp, show (-(ω : ℂ)*I*(x + y*I)).re = ω*y by
      simp [Complex.mul_re, Complex.mul_im], ← mul_div_assoc, mul_one,
    ← div_eq_mul_inv, div_div]
  exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr h₁) (by positivity) h₂

/-- Every horizontal contour strictly between the poles gives an absolutely
integrable Fourier integrand. -/
theorem integrable (ω : ℝ) (hy : y ∈ strip) :
    Integrable (fun x : ℝ => weighted ω (x + y*I)) := by
  obtain ⟨C,hC⟩ := majorant ω hy hy
  have hcont : Continuous (fun x : ℝ => weighted ω (x + y*I)) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    apply ContinuousAt.comp (g := weighted ω) (f := fun x : ℝ => (x : ℂ) + y*I)
    · exact (diff ω _ (by simpa using hy)).continuousAt
    · fun_prop
  exact (integrable_inv_one_add_sq.const_mul C).mono' hcont.aestronglyMeasurable
    (Eventually.of_forall (hC y left_mem_uIcc))

/-- Fourier integral on the line Im z = y, including the shift of the
exponential. The physical iε prescription is recovered as y increases to 0. -/
def contour (ω y : ℝ) : ℂ := ∫ x : ℝ, weighted ω (x + y*I)

private lemma vertical (ω : ℝ) (hv : v ∈ strip) (hw : w ∈ strip)
    (f : ℝ → ℝ) (hf : ∀ R : ℝ, (f R)^2 = R^2) :
    Tendsto (fun R => I • ∫ y : ℝ in v..w, weighted ω (f R + y*I)) atTop (𝓝 0) := by
  obtain ⟨C,hC⟩ := majorant ω hv hw
  have hlim : Tendsto (fun R : ℝ => 1 + R^2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by decide))
  have h : Tendsto (fun R : ℝ => C * (1 + R^2)⁻¹ * |w-v|) atTop (𝓝 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp hlim).const_mul C).mul_const |w-v|
  refine squeeze_zero_norm (fun R => ?_) h
  rw [norm_smul, Complex.norm_I, one_mul]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro y hy
  simpa only [hf] using hC y (uIoc_subset_uIcc hy) (f R)

/-- Cauchy–Goursat and the vanishing sides of expanding rectangles give
equality of all horizontal Fourier integrals in the open strip. -/
theorem contour_shift (ω : ℝ) (hv : v ∈ strip) (hw : w ∈ strip) :
    contour ω v = contour ω w := by
  have hor (y : ℝ) (hy : y ∈ strip) :
      Tendsto (fun R : ℝ => ∫ x : ℝ in -R..R, weighted ω (x + y*I)) atTop (𝓝 (contour ω y)) :=
    intervalIntegral_tendsto_integral (integrable ω hy) tendsto_neg_atTop_atBot tendsto_id
  have h := (((hor v hv).sub (hor w hw)).add
    (vertical ω hv hw id (fun _ => rfl))).sub (vertical ω hv hw Neg.neg neg_sq)
  rw [add_zero, sub_zero] at h
  apply sub_eq_zero.mp
  refine tendsto_nhds_unique_of_eventuallyEq h tendsto_const_nhds (Eventually.of_forall fun R => ?_)
  have rectangle := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (weighted ω)
    (-(R : ℂ) + v*I) (R + w*I) (by
      intro z hz
      exact (diff ω z (between hv hw (by simpa using (Complex.mem_reProdIm.mp hz).2))).differentiableWithinAt)
  simpa only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.mul_I_re, Complex.mul_I_im, neg_zero, zero_add, add_zero, id_eq] using! rectangle

end

end PhyslibStatisticalMechanics.Vacuum
