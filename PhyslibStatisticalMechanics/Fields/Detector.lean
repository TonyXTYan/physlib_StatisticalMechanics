/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PhyslibStatisticalMechanics.Fields.Vacuum
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Response of a uniformly accelerated Unruh–DeWitt detector

Take the stationary, pointlike, linearly coupled detector model, to leading
order in the coupling. Divide out the squared monopole matrix element.
Positive signed frequency denotes excitation. Work in natural units.

The input is the Wightman prescription in `Vacuum` for a massless scalar
in the four-dimensional Minkowski vacuum, and the rule taking the long-run
rate to be the boundary Fourier transform. We evaluate the actual integral.
Cauchy–Goursat shifts it to the middle of the strip. There the change of
variable u = exp x / (1 + exp x) gives Euler's beta integral. Gamma reflection
then gives the Planck denominator. The pole is avoided at every stage.

There is no claim here about finite-time switching or a derivation of the
detector coupling from a microscopic apparatus.
-/

@[expose] public section

namespace PhyslibStatisticalMechanics.Detector

open Real Set Filter MeasureTheory
open Complex (I)
open scoped Topology

noncomputable section

variable {a ω Δ ε : ℝ}

private def u (x : ℝ) : ℝ := exp x / (1 + exp x)

private def du (x : ℝ) : ℝ := exp x / (1 + exp x)^2

private lemma du_pos (x : ℝ) : 0 < du x := by unfold du; positivity

private lemma du_deriv (x : ℝ) : HasDerivAt u (du x) x := by
  have d := hasDerivAt_exp x
  exact (d.div (d.const_add 1) (by positivity)).congr_deriv (by unfold du; ring)

private lemma u_mem (x : ℝ) : u x ∈ Ioo (0 : ℝ) 1 := by
  unfold u
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma odds (x : ℝ) : log (u x) - log (1 - u x) = x := by
  rw [← log_div (u_mem x).1.ne' (sub_pos.mpr (u_mem x).2).ne',
    show u x / (1 - u x) = exp x by unfold u; field_simp; ring, log_exp]

private lemma u_inj : InjOn u univ := by
  intro x _ y _ h
  rw [← odds x, h, odds y]

private lemma image_u : u '' univ = Ioo (0 : ℝ) 1 := by
  ext y
  refine ⟨?_, fun hy => ⟨log (y / (1 - y)), mem_univ _, ?_⟩⟩
  · rintro ⟨x,_,rfl⟩
    exact u_mem x
  have h₁ := hy.1
  have h₂ : 0 < 1 - y := sub_pos.mpr hy.2
  rw [u, exp_log (by positivity)]
  field_simp
  ring

private lemma middle_kernel (x : ℝ) :
    Vacuum.kernel ((x : ℂ) + ↑(-π)*I) = ↑(du x) := by
  have hd : 4 * cosh (x/2)^2 = (1 + exp x)^2 / exp x := by
    have h : exp x = exp (x/2)^2 := by
      rw [sq, ← exp_add]; ring_nf
    rw [h, cosh_eq, exp_neg]
    field_simp
    ring
  have hm : Complex.sinh (((x : ℂ) + ↑(-π)*I) / 2) = -↑(cosh (x/2))*I := by
    rw [show ((x : ℂ) + ↑(-π)*I) / 2 = ↑(x/2) - ((π : ℂ)/2)*I by push_cast; ring,
      Complex.sinh_sub, Complex.cosh_mul_I, Complex.sinh_mul_I,
      Complex.sin_pi_div_two, Complex.cos_pi_div_two, Complex.ofReal_cosh]
    ring
  rw [Vacuum.kernel, hm, mul_pow, Complex.I_sq, neg_sq, ← mul_assoc,
    ← Complex.ofReal_pow, show (4 : ℂ) = ↑(4 : ℝ) by norm_num, ← Complex.ofReal_mul, hd,
    du, Complex.ofReal_div, Complex.ofReal_div, div_mul_eq_mul_div, div_div_eq_mul_div]
  ring

private lemma phase (ω x : ℝ) :
    (u x : ℂ) ^ ((1 - (ω : ℂ)*I) - 1) * (1 - (u x : ℂ)) ^ ((1 + (ω : ℂ)*I) - 1) =
      Complex.exp (-ω * I * x) := by
  have h₁ := (u_mem x).1
  have h₂ := sub_pos.mpr (u_mem x).2
  rw [show 1 - (u x : ℂ) = ↑(1-u x) by push_cast; rfl,
    Complex.cpow_def_of_ne_zero (by exact_mod_cast h₁.ne'),
    Complex.cpow_def_of_ne_zero (by exact_mod_cast h₂.ne'),
    ← Complex.ofReal_log h₁.le, ← Complex.ofReal_log h₂.le, ← Complex.exp_add]
  congr 1
  have h := congrArg Complex.ofReal (odds x)
  rw [Complex.ofReal_sub] at h
  linear_combination (-(ω : ℂ) * I) * h

private lemma middle_weighted (ω x : ℝ) :
    Vacuum.weighted ω (x + ↑(-π)*I) =
    ↑(exp (-π*ω)) * (|du x| • ((u x : ℂ) ^ ((1 - (ω : ℂ)*I) - 1) *
      (1 - (u x : ℂ)) ^ ((1 + (ω : ℂ)*I) - 1))) := by
  rw [Vacuum.weighted, middle_kernel, abs_of_pos (du_pos x), Complex.real_smul, phase,
    Complex.ofReal_exp, show -(ω : ℂ) * I * (x + ↑(-π)*I) =
      ↑(-π*ω) + -(ω : ℂ) * I * x by
        push_cast
        linear_combination ((π : ℂ)*ω) * Complex.I_sq, Complex.exp_add]
  ring

/-- At the middle of the analytic strip the kernel is the derivative of
a logistic function. The remaining phase becomes a pair of complex powers. -/
theorem contour_beta (ω : ℝ) :
    Vacuum.contour ω (-π) =
      ↑(exp (-π*ω)) * Complex.betaIntegral (1 - ω*I) (1 + ω*I) := by
  rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, ← image_u,
    integral_image_eq_integral_abs_deriv_smul MeasurableSet.univ
      (fun x _ => (du_deriv x).hasDerivWithinAt) u_inj,
    setIntegral_univ, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall (middle_weighted ω))

private lemma beta_eq (hω : ω ≠ 0) :
    Complex.betaIntegral (1 - ω*I) (1 + ω*I) = ↑(π*ω / sinh (π*ω)) := by
  have h : (ω : ℂ)*I ≠ 0 := mul_ne_zero (by exact_mod_cast hω) Complex.I_ne_zero
  have hΓ : Complex.Gamma ((1 - ω*I) + (1 + ω*I)) = 1 := by
    rw [show (1 - ω*I) + (1 + ω*I) = 1 + (1 : ℂ) by ring,
      Complex.Gamma_add_one 1 one_ne_zero, Complex.Gamma_one, one_mul]
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ (by simp) (by simp), hΓ, div_one,
    add_comm (1 : ℂ), Complex.Gamma_add_one _ h, mul_comm, mul_assoc,
    Complex.Gamma_mul_Gamma_one_sub, ← mul_assoc (π : ℂ), Complex.sin_mul_I,
    Complex.ofReal_div, Complex.ofReal_sinh, Complex.ofReal_mul]
  rw [div_mul_eq_div_div, ← mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ Complex.I_ne_zero,
    ← mul_div_assoc, mul_comm (ω : ℂ)]

private lemma bose_factor (x : ℝ) :
    exp (-x) * (x / sinh x) = 2*x / (exp (2*x) - 1) := by
  have h : exp x - exp (-x) = (exp (2*x) - 1) / exp x := by
    rw [two_mul, exp_add, exp_neg]; field_simp
  rw [sinh_eq, h, div_div_eq_mul_div, div_div_eq_mul_div, exp_neg]
  field_simp

/-- Closed form for the stationary response per unit squared coupling and
squared transition matrix element at a > 0. A negative gap denotes decay. -/
def response (a Δ : ℝ) : ℝ :=
  if Δ = 0 then a / (4*π^2) else Δ / (2*π*(exp (2*π*Δ/a) - 1))

private lemma middle : -π ∈ Vacuum.strip :=
  ⟨by linarith [pi_pos], neg_neg_of_pos pi_pos⟩

/-- Restoring the physical normalisation and acceleration, with dτ = dx/a. -/
theorem spectrum (ha : 0 < a) (Δ : ℝ) {y : ℝ} (hy : y ∈ Vacuum.strip) :
    ↑(a / (4*π^2) : ℝ) * Vacuum.contour (Δ/a) y = ↑(response a Δ) := by
  rw [Vacuum.contour_shift _ hy middle, contour_beta, response]
  by_cases h : Δ = 0
  · subst Δ
    simp [Complex.betaIntegral_eval_one_right (u := 1) (by simp)]
  rw [ite_eq_right h, beta_eq (div_ne_zero h ha.ne'), ← Complex.ofReal_mul, ← Complex.ofReal_mul,
    Complex.ofReal_inj, neg_mul, bose_factor,
    show 2*(π*(Δ/a)) = 2*π*Δ/a by ring]
  field_simp
  ring

/-- The regularised stationary detector integral. The oscillating test
factor is evaluated on real time, the kernel at τ − iε. -/
def regulated (a Δ ε : ℝ) : ℂ :=
  ∫ τ : ℝ, Complex.exp (-Δ*I*τ) *
    (↑(a^2 / (4*π^2) : ℝ) * Vacuum.kernel (a*(τ-ε*I)))

private lemma scaled (ha : 0 < a) (Δ ε : ℝ) :
    regulated a Δ ε =
      ↑(a^2 / (4*π^2) : ℝ) * ↑(exp (Δ*ε)) *
      ∫ τ : ℝ, Vacuum.weighted (Δ/a) (↑(a*τ) + ↑(-(a*ε))*I) := by
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [regulated, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun τ => ?_)
  dsimp only
  rw [Vacuum.weighted, show (a : ℂ)*(τ-ε*I) = ↑(a*τ) + ↑(-(a*ε))*I by push_cast; ring,
    Complex.ofReal_exp, show -(Δ : ℂ)*I*τ =
      ↑(Δ*ε) + -↑(Δ/a)*I*(↑(a*τ) + ↑(-(a*ε))*I) by
        push_cast
        field_simp
        linear_combination (-(Δ : ℂ) * ε) * Complex.I_sq, Complex.exp_add]
  ring

/-- Exact Fourier integral for any positive regulator smaller than the
distance to the next pole. Its regulator dependence is an exponential. -/
theorem regulated_eq (ha : 0 < a) (Δ : ℝ) (hε : 0 < ε) (hε' : ε < 2*π/a) :
    regulated a Δ ε = ↑(exp (Δ*ε) * response a Δ) := by
  have hy : -(a*ε) ∈ Vacuum.strip :=
    ⟨neg_lt_neg (by rw [mul_comm]; exact (lt_div_iff₀ ha).mp hε'), neg_neg_of_pos (by positivity)⟩
  rw [scaled ha, Measure.integral_comp_mul_left
    (fun x : ℝ => Vacuum.weighted (Δ/a) (x + ↑(-(a*ε))*I)) a,
    abs_of_pos (inv_pos.mpr ha), Complex.real_smul, Complex.ofReal_mul, ← spectrum ha Δ hy,
    Vacuum.contour]
  rw [show ↑(a^2 / (4*π^2) : ℝ) = (a : ℂ) * ↑(a / (4*π^2) : ℝ) by
    rw [← Complex.ofReal_mul, sq, mul_div_assoc]]
  have hn : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  rw [Complex.ofReal_inv]
  field_simp

/-- The iε boundary prescription gives the Planck response, including
the removable zero-gap case. No contour crosses the coincidence pole. -/
theorem fourier_limit (ha : 0 < a) (Δ : ℝ) :
    Tendsto (regulated a Δ) (𝓝[>] 0) (𝓝 ↑(response a Δ)) := by
  have c : ContinuousAt (fun t => (↑(exp (Δ*t) * response a Δ) : ℂ)) 0 := by fun_prop
  have hc := tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) c.tendsto
  simp only [mul_zero, exp_zero, one_mul] at hc
  exact hc.congr' (eventuallyEq_of_mem (Ioo_mem_nhdsGT (show 0 < 2*π/a by positivity))
    fun _ ht => (regulated_eq ha Δ ht.1 ht.2).symm)

/-- The removable zero-gap value is the two-sided limit. -/
theorem zero_gap (ha : 0 < a) :
    Tendsto (response a) (𝓝[≠] 0) (𝓝 (a/(4*π^2))) := by
  have e : HasDerivAt (fun d : ℝ => exp (2*π*d/a)) (2*π/a) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (2*π)).div_const a).exp
  have h := (e.tendsto_slope_zero.inv₀ (by positivity)).div_const (2*π)
  rw [show (2*π/a)⁻¹/(2*π) = a/(4*π^2) by field_simp; ring] at h
  refine h.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => ?_)
  have hx' : x ≠ 0 := hx
  simp only [zero_add, mul_zero, zero_div, exp_zero, smul_eq_mul,
    response, ite_eq_right hx']
  simp only [mul_inv_rev, inv_inv, div_eq_mul_inv]
  ring

/-- Leading transition rate for real coupling g and unit transition
matrix element. For a positive gap Δ, use Δ for excitation and −Δ for decay. -/
def rate (g a Δ : ℝ) := g^2 * response a Δ

/-- Detailed balance follows from the Fourier integral. -/
theorem detailed_balance (g : ℝ) (_ha : 0 < a) (Δ : ℝ) :
    rate g a (-Δ) = exp (2*π*Δ/a) * rate g a Δ := by
  unfold rate response
  by_cases hd : Δ = 0
  · simp [hd]
  have h := show 0 < exp (2*π*Δ/a) from exp_pos _
  rw [ite_eq_right (neg_ne_zero.mpr hd), ite_eq_right hd, mul_neg, neg_div a,
    exp_neg, show (exp (2*π*Δ/a))⁻¹ - 1 = -(exp (2*π*Δ/a)-1) / exp (2*π*Δ/a)
      by field_simp; ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_neg, inv_inv]
  ring

/-- The difference of downward and upward rates is the spontaneous
inertial decay rate, independent of a. -/
theorem spontaneous (g : ℝ) (ha : 0 < a) (hΔ : 0 < Δ) :
    rate g a (-Δ) - rate g a Δ = g^2 * Δ/(2*π) := by
  have he : 0 < exp (2*π*Δ/a)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  rw [detailed_balance g ha, rate, response, ite_eq_right hΔ.ne']
  field_simp

/-- Both transitions occur when a, the gap and the squared coupling are positive. -/
theorem positive {g : ℝ} (hg : g ≠ 0) (ha : 0 < a) (hΔ : 0 < Δ) :
    0 < rate g a Δ ∧ 0 < rate g a (-Δ) := by
  have hu : 0 < rate g a Δ := by
    have he : 0 < exp (2*π*Δ/a)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
    rw [rate, response, ite_eq_right hΔ.ne']
    positivity
  rw [detailed_balance g ha]
  exact ⟨hu,mul_pos (exp_pos _) hu⟩

/-- Positive-gap excitation stops in the inertial limit. This is a limit
of the accelerated model. Its formula is specified only for a > 0. -/
theorem inertial_up (g : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun a => rate g a Δ) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun a : ℝ => exp (2*π*Δ/a)) (𝓝[>] 0) atTop := by
    simp only [div_eq_mul_inv]
    exact tendsto_exp_atTop.comp (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity))
  have h' : Tendsto (fun a : ℝ => exp (2*π*Δ/a) - 1) (𝓝[>] 0) atTop := by
    simp only [sub_eq_add_neg, add_comm]
    exact tendsto_const_nhds.add_atTop h
  have h'' := ((h'.const_mul_atTop (show 0 < 2*π by positivity)).const_div_atTop Δ).const_mul (g^2)
  simpa [rate, response, hΔ.ne'] using h''

/-- For a positive gap, downward transitions survive in the inertial limit. -/
theorem inertial_down (g : ℝ) (hΔ : 0 < Δ) :
    Tendsto (fun a => rate g a (-Δ)) (𝓝[>] 0) (𝓝 (g^2*Δ/(2*π))) := by
  have h := (inertial_up g hΔ).const_add (g^2*Δ/(2*π))
  rw [add_zero] at h
  exact h.congr' (eventuallyEq_of_mem self_mem_nhdsWithin fun _ ha =>
    (eq_add_of_sub_eq (spontaneous g ha hΔ)).symm)

end

/-- The integrand at a finite displacement inside the analytic strip is
integrable, for excitation, de-excitation and the zero-gap limit. -/
theorem regulated_integrable (ha : 0 < a) (Δ : ℝ)
    (hε : 0 < ε) (hε' : ε < 2 * π / a) :
    Integrable (fun τ : ℝ => Complex.exp (-Δ * I * τ) *
      (↑(a ^ 2 / (4 * π ^ 2) : ℝ) * Vacuum.kernel (a * (τ - ε * I)))) := by
  have hp : 0 < response a Δ := by
    rcases lt_trichotomy Δ 0 with h | h | h
    · have h' := (positive one_ne_zero ha (neg_pos.mpr h)).2
      simpa [rate] using h'
    · rw [h, response, ite_eq_left rfl]
      positivity
    · simpa [rate] using (positive one_ne_zero ha h).1
  by_contra h
  have z : regulated a Δ ε = 0 := integral_undef h
  rw [regulated_eq ha Δ hε hε', Complex.ofReal_eq_zero] at z
  exact (mul_pos (exp_pos _) hp).ne' z

end PhyslibStatisticalMechanics.Detector
