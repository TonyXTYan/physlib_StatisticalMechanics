/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.Ising
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-!
# Two-state paramagnet and the Weiss equation

A magnetic moment of magnitude μ points with or against the applied field B.
The one-site Gibbs calculation gives the mean moment and its zero-field slope
at inverse thermal energy β. For independent sites the result is per spin.

In the Weiss model one replaces the neighbours of a spin by their mean.
The reduced field then includes k m, where k = β ∑ⱼ Jᵢⱼ = β z J for z
neighbours with equal coupling J. This closure is an input. At zero
external field we classify the solutions of the resulting equation, without
assuming that a finite Ising graph spontaneously magnetises.
-/

namespace PhyslibStatisticalMechanics.Magnetism
noncomputable section
open Real FiniteGibbs Ising Set Filter
open scoped Topology

/-- Equilibrium mean of the signed moment in an external field. -/
def moment (β μ B : ℝ) : ℝ :=
  mean (gibbs (fun b => β * (-μ * B * spin b))) (fun b => μ * spin b)

/-- The mean moment is μ times the hyperbolic tangent of the reduced field. -/
theorem moment_eq (β μ B : ℝ) : moment β μ B = μ * tanh (β * μ * B) := by
  rw [moment, mean, tanh_eq]
  simp only [gibbs, partitionSum, tsum_fintype, Fintype.sum_bool, spin, ite_true,
    Bool.false_eq_true, ite_false, mul_one, mul_neg, neg_mul, neg_neg, mul_assoc]
  field_simp
  ring

private theorem tanh_deriv (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have he : tanh = fun y => sinh y / cosh y := funext tanh_eq_sinh_div_cosh
  rw [he]
  exact ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_deriv
    (by rw [← sq, ← sq, cosh_sq_sub_sinh_sq])

/-- Curie's law for non-interacting two-state moments. The susceptibility
with respect to B per spin is μ²/(k_B T) for β = 1/(k_B T). -/
theorem curie (β μ : ℝ) : HasDerivAt (moment β μ) (β * μ ^ 2) 0 := by
  rw [show moment β μ = fun B => μ * tanh (β * μ * B) from funext (moment_eq β μ)]
  refine (((tanh_deriv _).comp 0 ((hasDerivAt_id' (0 : ℝ)).const_mul
    (β * μ))).const_mul μ).congr_deriv ?_
  simp
  ring

/-- Right side of the zero-field Weiss equation. The magnetisation m is
dimensionless and normalised to the saturation value. -/
def weiss (k m : ℝ) := tanh (k * m)

/-- The slope of the Weiss map at trial magnetisation m. -/
theorem weiss_deriv (k m : ℝ) :
    HasDerivAt (weiss k) (k / cosh (k * m) ^ 2) m := by
  exact ((tanh_deriv _).comp m ((hasDerivAt_id' m).const_mul k)).congr_deriv (by ring)

private theorem cont (k : ℝ) : Continuous (weiss k) :=
  continuous_iff_continuousAt.mpr fun m => (weiss_deriv k m).continuousAt

/-- The disordered state is always a self-consistent solution. -/
theorem weiss_zero (k : ℝ) : weiss k 0 = 0 := by simp [weiss]

/-- Reversing every spin is a symmetry at zero applied field. -/
theorem weiss_neg (k m : ℝ) : weiss k (-m) = -weiss k m := by
  simp [weiss, mul_neg, tanh_neg]

variable {k m n : ℝ}

private theorem unit_slope (hm : m < n) (em : weiss k m = m) (en : weiss k n = n) :
    ∃ c ∈ Ioo m n, k = cosh (k * c) ^ 2 := by
  obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (weiss k)
    (fun x => k / cosh (k * x) ^ 2) hm (cont k).continuousOn fun x _ => weiss_deriv k x
  rw [em, en, div_self (sub_pos.mpr hm).ne'] at he
  exact ⟨c,hc, (div_eq_one_iff_eq (pow_ne_zero 2 (cosh_pos _).ne')).mp he⟩

private theorem low_temperature (hm : 0 < m) (em : weiss k m = m) : 1 < k := by
  obtain ⟨c,hc,h⟩ := unit_slope hm (weiss_zero k) em
  have hp : 0 < k := h.symm ▸ (sq_pos_of_pos (cosh_pos (k*c)))
  have hcosh := one_lt_cosh.mpr (mul_pos hp hc.1).ne'
  nlinarith

private theorem no_second (hm : 0 < m) (hn : m < n)
    (em : weiss k m = m) (en : weiss k n = n) : False := by
  obtain ⟨x,hx,h⟩ := unit_slope hm (weiss_zero k) em
  obtain ⟨y,hy,h'⟩ := unit_slope hn em en
  have hp : 0 < k := zero_lt_one.trans (low_temperature hm em)
  have hc : cosh (k*x) < cosh (k*y) := by
    rw [cosh_lt_cosh, abs_of_pos (mul_pos hp hx.1), abs_of_pos (mul_pos hp (hm.trans hy.1))]
    exact mul_lt_mul_of_pos_left (hx.2.trans hy.1) hp
  nlinarith [cosh_pos (k*x)]

/-- A positive self-consistent magnetisation exists exactly below the
Weiss temperature (k > 1), and it is then unique. -/
theorem weiss_threshold (k : ℝ) :
    (∃! m, 0 < m ∧ weiss k m = m) ↔ 1 < k := by
  constructor
  · rintro ⟨m, ⟨hm,em⟩, _⟩
    exact low_temperature hm em
  intro hk
  have hs : Tendsto (fun x => weiss k x / x) (𝓝[>] 0) (𝓝 k) := by
    rw [show (fun x => weiss k x / x) = slope (weiss k) 0 by
      funext x; simp [slope_def_field, weiss_zero]]
    simpa using
      (hasDerivAt_iff_tendsto_slope_left_right.mp (weiss_deriv k 0)).2
  obtain ⟨a,⟨ha,ha'⟩,h⟩ := ((eventually_mem_nhdsWithin.and
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one))).and
    (hs.eventually (lt_mem_nhds hk))).exists
  have ha₀ : 0 < a := ha
  have ha₁ : a < 1 := ha'
  have hab : a < weiss k a := by simpa using (lt_div_iff₀ ha₀).mp h
  obtain ⟨x,hx,hx'⟩ := intermediate_value_Ioo' ha₁.le
    ((cont k).sub continuous_id).continuousOn
    (show 0 ∈ Ioo (weiss k 1 - 1) (weiss k a - a) from
      ⟨sub_neg.mpr (tanh_lt_one _), sub_pos.mpr hab⟩)
  have xp := ha₀.trans hx.1
  have ex : weiss k x = x := sub_eq_zero.mp hx'
  refine ⟨x, ⟨xp, ex⟩, ?_⟩
  rintro y ⟨yp,ey⟩
  exact le_antisymm (le_of_not_gt fun h => no_second xp h ex ey)
    (le_of_not_gt fun h => no_second yp h ey ex)

/-- Above and at the critical temperature only the disordered solution
remains. This statement includes the threshold k = 1. -/
theorem disordered (hk : k ≤ 1) (h : weiss k m = m) : m = 0 := by
  rcases lt_trichotomy m 0 with hp|hp|hp
  · have h' : weiss k (-m) = -m := by rw [weiss_neg, h]
    exact False.elim (hk.not_gt (low_temperature (neg_pos.mpr hp) h'))
  · exact hp
  · exact False.elim (hk.not_gt (low_temperature hp h))

/-- Below the Weiss temperature the two nonzero solutions are exactly
opposite, each smaller in magnitude than complete saturation. -/
theorem ordered (hk : 1 < k) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ m, weiss k m = m ↔ m = -a ∨ m = 0 ∨ m = a := by
  obtain ⟨a,⟨ha,ea⟩,uniq⟩ := (weiss_threshold k).mpr hk
  have ha' : a < 1 := ea ▸ (show weiss k a < 1 from tanh_lt_one _)
  refine ⟨a, ⟨ha,ha'⟩, fun m => ⟨fun hm => ?_, ?_⟩⟩
  · rcases lt_trichotomy m 0 with hp|hp|hp
    · have en : weiss k (-m) = -m := by rw [weiss_neg, hm]
      exact Or.inl (neg_eq_iff_eq_neg.mp (uniq (-m) ⟨neg_pos.mpr hp,en⟩))
    · exact Or.inr (Or.inl hp)
    · exact Or.inr (Or.inr (uniq m ⟨hp,hm⟩))
  · rintro (rfl|rfl|rfl)
    · rw [weiss_neg, ea]
    · exact weiss_zero k
    · exact ea

/-- For k < 1 a local Weiss solution through zero exists as a function of the
reduced applied field h. Its dimensionless slope is 1/(1-k), the
Curie–Weiss law. Invert u ↦ u − k tanh u near zero for the total field u. -/
theorem curie_weiss (hk : k < 1) :
    ∃ f : ℝ → ℝ, f 0 = 0 ∧ (∀ᶠ h in 𝓝 0, f h = tanh (h + k * f h)) ∧
      HasDerivAt f (1 / (1-k)) 0 := by
  let F := fun u => u - k * tanh u
  have dt : HasStrictDerivAt tanh 1 0 := by
    rw [show tanh = fun x => sinh x / cosh x from funext tanh_eq_sinh_div_cosh]
    exact ((hasStrictDerivAt_sinh 0).div (hasStrictDerivAt_cosh 0)
      (cosh_pos _).ne').congr_deriv (by simp)
  have dF : HasStrictDerivAt F (1-k) 0 :=
    ((hasStrictDerivAt_id (0 : ℝ)).sub (dt.const_mul k)).congr_deriv (by ring)
  have h₀ : F 0 = 0 := by simp [F]
  have hn := (sub_pos.mpr hk).ne'
  let g := dF.localInverse F (1-k) 0 hn
  have left : g (F 0) = 0 := (dF.eventually_left_inverse hn).self_of_nhds
  have right : ∀ᶠ h in 𝓝 (F 0), F (g h) = h := dF.eventually_right_inverse hn
  have dg : HasStrictDerivAt g (1-k)⁻¹ (F 0) := dF.to_localInverse hn
  rw [h₀] at left right dg
  refine ⟨tanh ∘ g, by simp [left], ?_, ?_⟩
  · filter_upwards [right] with h hx
    change g h - k * tanh (g h) = h at hx
    simp only [Function.comp_apply, ← eq_add_of_sub_eq hx]
  · have dt' : HasStrictDerivAt tanh 1 (g 0) := left.symm ▸ dt
    exact (dt'.comp 0 dg).hasDerivAt.congr_deriv (by rw [one_mul, one_div])

end
end PhyslibStatisticalMechanics.Magnetism
