/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Quantum.DetailedBalance

/-!
# Quantum fluctuation–dissipation relation

In units ℏ = 1 the weight S(ω) occurs with phase exp(iωt) in ⟨A A(t)⟩.
We take half the sum and difference of the forward and reverse spectra.
These are respectively the symmetrised noise and the dissipative part χ″
in the convention where positive-frequency absorption is positive. A
common Fourier normalisation cancels. The finite line calculation derives
both spectra from the matrix anticommutator and commutator. An elastic
line at ω = 0 can carry noise with no absorption.

The continuous example uses the susceptibility of a driven damped
oscillator of unit mass. We compute its harmonic response and find the
noise **assuming** equilibrium detailed balance with this response.
The two-sided zero-frequency limit fixes the continuous extension.
A derivation of the damping from a bath Hamiltonian lies outside this model.
-/

namespace PhyslibStatisticalMechanics.Quantum.FluctuationDissipation

open DetailedBalance KMS Real Filter Topology
noncomputable section

/-- The symmetrised spectrum. -/
def noise (S : ℝ → ℝ) (ω : ℝ) : ℝ := (S ω + S (-ω)) / 2

/-- Dissipative part χ″ in the same units as the noise. -/
def loss (S : ℝ → ℝ) (ω : ℝ) : ℝ := (S ω - S (-ω)) / 2

/-- Thermal multiplier coth(x/2) for non-zero reduced frequency x. -/
def factor (x : ℝ) : ℝ := (1 + exp (-x)) / (1 - exp (-x))

/-- Detailed balance of a signed-frequency spectrum. -/
def Balanced (β : ℝ) (S : ℝ → ℝ) : Prop := ∀ ω, S (-ω) = exp (-β * ω) * S ω

variable {S : ℝ → ℝ} {β ω Ω η : ℝ}

/-- The exponential expression for the thermal factor agrees with coth(x/2) away from zero.
Both expressions use totalised division at zero. -/
theorem factor_coth (x : ℝ) : factor x = cosh (x/2) / sinh (x/2) := by
  have h : exp (-x) = exp (-(x/2)) / exp (x/2) := by
    rw [← Real.exp_sub]
    congr 1
    ring
  have e := Real.exp_ne_zero (x/2)
  rw [factor, h, Real.cosh_eq, Real.sinh_eq,
    div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0),
    ← mul_div_mul_left _ _ e]
  field_simp

/-- The finite zero-frequency rule also applies to purely elastic spectral weight. -/
theorem elastic (S : ℝ → ℝ) : noise S 0 = S 0 ∧ loss S 0 = 0 := by
  simp only [noise, loss, neg_zero]
  constructor <;> ring

/-- Detailed balance is exactly the version of fluctuation–dissipation
with no division by a vanishing frequency factor. -/
theorem balanced_iff (β : ℝ) (S : ℝ → ℝ) :
    Balanced β S ↔ ∀ ω, (1 - exp (-β * ω)) * noise S ω =
      (1 + exp (-β * ω)) * loss S ω := by
  unfold Balanced noise loss
  apply forall_congr'
  intro ω
  constructor <;> intro h <;> linarith

/-- Unsymmetrised spectrum in terms of the response. -/
theorem inverse (h : Balanced β S) (hne : β * ω ≠ 0) :
    S ω = 2 * loss S ω / (1 - exp (-β * ω)) := by
  have hd : 1 - exp (-β * ω) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, exp_eq_one_iff, neg_mul, neg_eq_zero]
    exact hne
  rw [loss, h, eq_div_iff hd]
  ring

/-- **Quantum fluctuation–dissipation relation.** Applied line by line,
or to densities having the stated detailed balance symmetry. -/
theorem fdt (h : Balanced β S) (hne : β * ω ≠ 0) :
    noise S ω = factor (β * ω) * loss S ω := by
  have hd : 1 - exp (-β * ω) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, exp_eq_one_iff, neg_mul, neg_eq_zero]
    exact hne
  rw [factor, ← neg_mul, div_mul_eq_mul_div, eq_div_iff hd, mul_comm]
  exact (balanced_iff β S).mp h ω

/-- A non-negative equilibrium spectrum is passive at positive frequency. -/
theorem passive (h : Balanced β S) (hS : 0 ≤ S ω) (hx : 0 ≤ β * ω) :
    0 ≤ loss S ω := by
  rw [loss, h, neg_mul]
  exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hS
    (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))) (by norm_num)

/-- At high reduced frequency the quantum multiplier tends to one. -/
theorem high_frequency : Tendsto factor atTop (𝓝 1) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero
  simpa using! ((tendsto_const_nhds (x := (1:ℝ))).add h).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub h) (by norm_num)

private theorem low_ratio (hβ : 0 < β) :
    Tendsto (fun ω : ℝ => ω / (1 - exp (-β * ω))) (𝓝[≠] 0) (𝓝 β⁻¹) := by
  have h : HasDerivAt (fun ω : ℝ => 1 - exp (-β * ω)) β 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).const_mul (-β)).exp.const_sub 1)
  simpa [slope_def_field] using (hasDerivAt_iff_tendsto_slope.mp h).inv₀ hβ.ne'

/-- In the low-frequency limit the multiplier behaves as 2/(βω). -/
theorem low_frequency (hβ : 0 < β) :
    Tendsto (fun ω : ℝ => ω * factor (β * ω)) (𝓝[≠] 0) (𝓝 (2 / β)) := by
  have he : Tendsto (fun ω : ℝ => 1 + exp (-β * ω)) (𝓝[≠] 0) (𝓝 2) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have h : ContinuousAt (fun ω : ℝ => 1 + exp (-β * ω)) 0 := by fun_prop
    simpa [one_add_one_eq_two] using h.tendsto
  simpa [factor, neg_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
    using he.mul (low_ratio hβ)

section Finite

variable {d : Type*} [Fintype d] {A : Matrix d d ℂ}

/-- Finite Gibbs systems obey the required spectral symmetry for every
Hermitian observable, including degenerate energy gaps. -/
theorem finite_balance (E : d → ℝ) (β : ℝ) (hA : A.IsHermitian) :
    Balanced β (line E β A) := balance E β hA

/-- The finite quantum fluctuation–dissipation theorem. -/
theorem finite_fdt (E : d → ℝ) (hA : A.IsHermitian) (hne : β * ω ≠ 0) :
    noise (line E β A) ω = factor (β * ω) * loss (line E β A) ω :=
  fdt (finite_balance E β hA) hne

/-- A vanishing gap can retain all the signal. One cannot recover this
elastic line by dividing the commutator by a thermal factor. -/
theorem elastic_flip (β : ℝ) :
    noise (line (twoLevels 0) β KMS.flip) 0 = 1 ∧
    loss (line (twoLevels 0) β KMS.flip) 0 = 0 := by
  rw [(elastic _).1, (elastic _).2, flip_zero]
  exact ⟨rfl, rfl⟩

variable [DecidableEq d]

/-- Time correlation of half the anticommutator, and of half the commutator
in the order [A,A(t)]. Both formulae use the same set of signed gaps. -/
theorem finite_correlations (E : d → ℝ) (β : ℝ) (hA : A.IsHermitian) (z : ℂ) :
    let B := evolve E z A
    let S := line E β A
    (density E β * (A * B + B * A)).trace / 2 =
      ∑ ω ∈ gaps E, (noise S ω : ℂ) * phase ω z ∧
    (density E β * (A * B - B * A)).trace / 2 =
      ∑ ω ∈ gaps E, (loss S ω : ℂ) * phase ω z := by
  have h (w : ℂ) : correlation E β A A w =
      ∑ ω ∈ gaps E, (line E β A ω : ℂ) * phase ω w := by
    simpa only [hA.eq] using synthesise E β A w
  have r : (density E β * (evolve E z A * A)).trace =
      ∑ ω ∈ gaps E, (line E β A (-ω) : ℂ) * phase ω z := by
    rw [← boundary, h]
    refine Finset.sum_congr rfl fun ω _ => ?_
    rw [phase_add, phase_imag, balance E β hA, Complex.ofReal_mul]
    ring
  dsimp only
  unfold correlation at h
  simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub, r,
    h, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_div]
  constructor <;> apply Finset.sum_congr rfl <;> intro ω _ <;>
    simp [noise, loss] <;> ring

end Finite

section Oscillator

/-- Frequency response for a drive exp(−iωt) and restoring force −Ω² x
with viscous damping force −η x'. -/
def response (Ω η ω : ℝ) : ℂ :=
  (((Ω^2 - ω^2 : ℝ) : ℂ) - Complex.I * (η * ω : ℝ))⁻¹

/-- The absorptive part of this susceptibility. -/
def absorption (Ω η ω : ℝ) : ℝ :=
  η * ω / ((Ω^2 - ω^2)^2 + (η * ω)^2)

/-- The imaginary part of the oscillator susceptibility is the dissipative response. -/
theorem response_im (Ω η ω : ℝ) : (response Ω η ω).im = absorption Ω η ω := by
  simp [response, absorption, Complex.inv_im, Complex.normSq_apply, sq]

private theorem denom_pos (hΩ : 0 < Ω) (hη : 0 < η) (ω : ℝ) :
    0 < (Ω^2 - ω^2)^2 + (η * ω)^2 := by
  by_cases h : ω = 0
  · subst ω
    simp
    positivity
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (mul_ne_zero hη.ne' h))

/-- The response solves the forced oscillator equation for each real
drive frequency, including resonance. No transient is included. -/
theorem forced (hΩ : 0 < Ω) (hη : 0 < η) (ω t : ℝ) :
    let a := -Complex.I * ω
    let drive (s : ℝ) := Complex.exp (a * s)
    let x (s : ℝ) := response Ω η ω * drive s
    let v (s : ℝ) := a * x s
    HasDerivAt x (v t) t ∧ HasDerivAt v (drive t - η * v t - ↑(Ω^2 : ℝ) * x t) t := by
  intro a drive x v
  have dx : HasDerivAt x (v t) t := by
    have h := (((hasDerivAt_id' t).ofReal_comp.const_mul a).cexp).const_mul (response Ω η ω)
    convert h using 1
    simp [x, v, drive]
    ring
  refine ⟨dx, ?_⟩
  convert dx.const_mul a using 1
  let b := ((Ω^2 - ω^2 : ℝ) : ℂ) - Complex.I * (η * ω : ℝ)
  have hb : b ≠ 0 := by
    intro hz
    have hd := denom_pos hΩ hη ω
    have h : Complex.normSq b = 0 := by simp [hz]
    simp [b, Complex.normSq_apply, sq] at h
    simp [sq] at hd
    exact hd.ne' h
  have eq : a^2 + η * a + ↑(Ω^2 : ℝ) = b := by
    unfold a b
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  calc
    _ = a * v t + (1 - (a^2 + η * a + ↑(Ω^2 : ℝ)) * response Ω η ω) * drive t := by
      unfold v x
      ring
    _ = a * v t := by rw [eq, show response Ω η ω = b⁻¹ from rfl, mul_inv_cancel₀ hb]; ring

/-- Spectrum reconstructed from the prescribed loss by equilibrium detailed balance.
The value at zero is proved below by a two-sided limit. -/
def spectrum (β Ω η ω : ℝ) : ℝ :=
  if ω = 0 then 2 * η / (β * Ω^4) else 2 * absorption Ω η ω / (1 - exp (-β * ω))

/-- Reversing the driving frequency reverses the dissipative response. -/
theorem absorption_odd (Ω η ω : ℝ) :
    absorption Ω η (-ω) = -absorption Ω η ω := by
  simp [absorption, neg_div]

/-- The reconstructed positive and negative frequency branches match. -/
theorem spectrum_balance (β Ω η : ℝ) : Balanced β (spectrum β Ω η) := by
  intro ω
  by_cases h : ω = 0
  · simp [h]
  simp only [spectrum, neg_eq_zero, h, ite_false, absorption_odd, mul_neg, exp_neg]
  have he := Real.exp_ne_zero (-β * ω)
  rw [show 1 - (exp (-β * ω))⁻¹ = -(1 - exp (-β * ω)) / exp (-β * ω) by field_simp; ring]
  rw [div_div_eq_mul_div, div_neg]
  ring

/-- The constructed spectrum returns the postulated absorption, even at zero. -/
theorem spectrum_loss (hβ : 0 < β) (Ω η ω : ℝ) :
    loss (spectrum β Ω η) ω = absorption Ω η ω := by
  by_cases h : ω = 0
  · simp [h, loss, absorption]
  have hd : 1 - exp (-β * ω) ≠ 0 := by
    rw [ne_eq, sub_eq_zero, eq_comm, exp_eq_one_iff, neg_mul, neg_eq_zero]
    exact mul_ne_zero hβ.ne' h
  rw [loss, spectrum_balance β Ω η ω, spectrum, ite_eq_right h]
  rw [neg_mul] at hd ⊢
  field_simp [hd]

/-- For strictly positive damping the model gives strictly positive spectral
weight on both sides of zero, with a finite positive central value. -/
theorem spectrum_pos (hβ : 0 < β) (hΩ : 0 < Ω) (hη : 0 < η) (ω : ℝ) :
    0 < spectrum β Ω η ω := by
  have hp (x : ℝ) (hx : 0 < x) : 0 < spectrum β Ω η x := by
    rw [spectrum, ite_eq_right hx.ne', absorption]
    exact div_pos (mul_pos (by norm_num) (div_pos (mul_pos hη hx) (denom_pos hΩ hη x)))
      (sub_pos.mpr (exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_neg_of_pos hβ) hx)))
  rcases lt_trichotomy ω 0 with h | h | h
  · rw [← neg_neg ω, spectrum_balance β Ω η (-ω)]
    exact mul_pos (exp_pos _) (hp _ (neg_pos.mpr h))
  · rw [h, spectrum, ite_eq_left rfl]
    positivity
  · exact hp ω h

/-- The damped oscillator fluctuation spectrum, away from the removable
singularity at zero. -/
theorem oscillator_fdt (hβ : 0 < β) (Ω η : ℝ) (hω : ω ≠ 0) :
    noise (spectrum β Ω η) ω = factor (β * ω) * absorption Ω η ω := by
  rw [fdt (spectrum_balance β Ω η) (mul_ne_zero hβ.ne' hω), spectrum_loss hβ]

/-- Both kinds of noise have the same two-sided limit at zero frequency. -/
theorem spectrum_zero (hβ : 0 < β) (hΩ : 0 < Ω) (η : ℝ) :
    Tendsto (spectrum β Ω η) (𝓝[≠] 0) (𝓝 (2 * η / (β * Ω^4))) ∧
    Tendsto (noise (spectrum β Ω η)) (𝓝[≠] 0) (𝓝 (2 * η / (β * Ω^4))) := by
  let D (ω : ℝ) := (Ω^2 - ω^2)^2 + (η * ω)^2
  have hD : Tendsto D (𝓝[≠] 0) (𝓝 (Ω^4)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    have h : ContinuousAt D 0 := by unfold D; fun_prop
    simpa [D, ← pow_mul] using h.tendsto
  have lim : Tendsto (spectrum β Ω η) (𝓝[≠] 0) (𝓝 (2 * η / (β * Ω^4))) := by
    have h := ((low_ratio hβ).const_mul (2*η)).div hD (pow_ne_zero _ hΩ.ne')
    rw [show 2 * η * β⁻¹ / Ω^4 = 2 * η / (β * Ω^4) by ring] at h
    apply h.congr'
    filter_upwards [self_mem_nhdsWithin] with ω hω
    change ω ≠ 0 at hω
    rw [spectrum, ite_eq_right hω, absorption]
    simp only [Pi.div_apply, D]
    ring
  refine ⟨lim, ?_⟩
  have hc : ContinuousAt (spectrum β Ω η) 0 := by
    rw [continuousAt_iff_punctured_nhds, show spectrum β Ω η 0 = 2 * η / (β * Ω^4) by simp [spectrum]]
    exact lim
  have hn : ContinuousAt (noise (spectrum β Ω η)) 0 := by
    have hm : ContinuousAt (fun ω => spectrum β Ω η (-ω)) 0 :=
      hc.comp_of_eq (by fun_prop) (neg_zero)
    exact (hc.add hm).div_const _
  rw [← show noise (spectrum β Ω η) 0 = 2 * η / (β * Ω^4) by rw [(elastic _).1]; simp [spectrum]]
  exact continuousAt_iff_punctured_nhds.mp hn

/-- Among spectra continuous at zero, detailed balance and the oscillator
response determine all frequencies. Without continuity the value at
zero is unconstrained. Here a spectrum is an ordinary function. This
statement says nothing about singular measures. -/
theorem unique_spectrum (hβ : 0 < β) (hΩ : 0 < Ω) (η : ℝ)
    (h : Balanced β S) (hc : ContinuousAt S 0) (hl : loss S = absorption Ω η) :
    S = spectrum β Ω η := by
  have agrees (ω : ℝ) (hω : ω ≠ 0) : S ω = spectrum β Ω η ω := by
    rw [inverse h (mul_ne_zero hβ.ne' hω), hl, spectrum, ite_eq_right hω]
  funext ω
  by_cases hω : ω = 0
  · subst ω
    have eq : S =ᶠ[𝓝[≠] 0] spectrum β Ω η :=
      eventuallyEq_of_mem self_mem_nhdsWithin fun x hx => agrees x hx
    have lim := (continuousAt_iff_punctured_nhds.mp hc).congr' eq
    have v := tendsto_nhds_unique lim (spectrum_zero hβ hΩ η).1
    simpa only [spectrum, ite_true] using v
  · exact agrees ω hω

end Oscillator
end
end PhyslibStatisticalMechanics.Quantum.FluctuationDissipation
