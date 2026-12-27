/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Tactic.FieldSimp

/-!
# Chemical equilibrium for one reaction

Take a finite set of species with integer stoichiometric coefficients ν
(positive for products). At fixed temperature and volume, ideal dilute
activities are concentrations divided by a common standard concentration.
Divide the Helmholtz energy density by that same concentration, so the extent
coordinate is dimensionless. Standard chemical potentials and the gas constant
use the same molar convention. We take the ideal mixing term as input.

The directional derivative along a reaction gives the chemical equilibrium
condition. Any positive stationary composition minimises the energy strictly
against every other positive composition on the same reaction line. The
argument does not cover boundary equilibria or interacting solutions.
-/

@[expose] public section
namespace PhyslibStatisticalMechanics.Chemical
noncomputable section

open Real
variable {I : Type*} [Fintype I]

/-- Stoichiometric difference of a molar quantity, products minus reactants. -/
def change (ν : I → ℤ) (u : I → ℝ) : ℝ := ∑ i, (ν i : ℝ) * u i

/-- The dimensionless reaction quotient. -/
def quotient (ν : I → ℤ) (a : I → ℝ) : ℝ := ∏ i, a i ^ ν i

/-- Standard reaction free energy G determines the equilibrium constant. -/
def equilibriumConstant (R T G : ℝ) : ℝ := exp (-G / (R*T))

/-- Molar chemical potential for standard potential u and activity a. -/
def chemicalPotential (R T u a : ℝ) : ℝ := u + R*T*log a

/-- Ideal free energy per standard amount in the fixed volume. -/
def free (R T : ℝ) (u a : I → ℝ) : ℝ :=
  ∑ i, a i * (chemicalPotential R T (u i) (a i) - R*T)

/-- Concentration change produced by an extent ξ in standard units. -/
def advance (ν : I → ℤ) (a : I → ℝ) (ξ : ℝ) (i : I) := a i + ξ * ν i

variable {R T : ℝ} (ν : I → ℤ) (u : I → ℝ) {a : I → ℝ}

/-- Positive activities give a positive quotient even for negative stoichiometric coefficients. -/
theorem quotient_pos (ha : ∀ i, 0 < a i) : 0 < quotient ν a :=
  Finset.prod_pos fun i _ => zpow_pos (ha i) _

/-- The reaction free energy is ΔG° + RT log Q. -/
theorem change_potential (R T : ℝ) (ha : ∀ i, 0 < a i) :
    change ν (fun i => chemicalPotential R T (u i) (a i)) =
      change ν u + R*T*log (quotient ν a) := by
  unfold quotient change chemicalPotential
  rw [log_prod (fun i _ => (zpow_pos (ha i) (ν i)).ne'), Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [log_zpow]
  ring

/-- At positive concentrations a zero stoichiometric sum of chemical
potentials is equivalent to the law of mass action. -/
theorem mass_action (hR : 0 < R) (hT : 0 < T) (ha : ∀ i, 0 < a i) :
    change ν (fun i => chemicalPotential R T (u i) (a i)) = 0 ↔
      quotient ν a = equilibriumConstant R T (change ν u) := by
  rw [change_potential ν u R T ha, equilibriumConstant,
    ← (log_injOn_pos.eq_iff (x := quotient ν a) (y := exp (-change ν u / (R*T)))
      (quotient_pos ν ha) (exp_pos _)), log_exp,
    eq_div_iff (mul_pos hR hT).ne']
  constructor <;> intro h <;> linarith

/-- The gradient of the ideal free energy yields the molar potentials.
Here the direction is given by the stoichiometry. -/
theorem free_deriv (R T : ℝ) (ha : ∀ i, 0 < a i) :
    HasDerivAt (fun ξ => free R T u (advance ν a ξ))
      (change ν (fun i => chemicalPotential R T (u i) (a i))) 0 := by
  unfold free change
  apply HasDerivAt.fun_sum
  intro i _
  have hi : HasDerivAt (fun ξ => advance ν a ξ i) (ν i : ℝ) 0 := by
    simpa [advance] using ((hasDerivAt_id' (0 : ℝ)).mul_const (ν i : ℝ)).const_add (a i)
  have hl := hi.log (by simpa [advance] using (ha i).ne')
  refine (hi.mul (((hl.const_mul (R*T)).const_add (u i)).sub_const (R*T))).congr_deriv ?_
  simp only [advance, zero_mul, add_zero, chemicalPotential]
  have h := ha i
  field_simp
  ring

/-- An interior local minimum must obey mass action. -/
theorem quotient_of_min (hR : 0 < R) (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (h : IsLocalMin (fun ξ => free R T u (advance ν a ξ)) 0) :
    quotient ν a = equilibriumConstant R T (change ν u) :=
  (mass_action ν u hR hT ha).mp (h.hasDerivAt_eq_zero (free_deriv ν u R T ha))

private theorem tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hne : x ≠ y)
    (hR : 0 < R) (hT : 0 < T) (m : ℝ) :
    x * (chemicalPotential R T m x - R*T) + (y-x) * chemicalPotential R T m x <
      y * (chemicalPotential R T m y - R*T) := by
  have h := log_lt_sub_one_of_pos (div_pos hx hy) (by
    rw [ne_eq, div_eq_iff hy.ne', one_mul]
    exact hne)
  rw [log_div hx.ne' hy.ne'] at h
  have h' := mul_lt_mul_of_pos_right h hy
  simp only [sub_mul, div_mul_cancel₀ _ hy.ne'] at h'
  unfold chemicalPotential
  linarith [mul_lt_mul_of_pos_left h' (mul_pos hR hT)]

/-- Sufficiency and strictness on the positive part of the reaction line.
Only a different composition can give a strict inequality. -/
theorem strict_minimum (hR : 0 < R) (hT : 0 < T) (ha : ∀ i, 0 < a i)
    (he : quotient ν a = equilibriumConstant R T (change ν u))
    (ξ : ℝ) (hy : ∀ i, 0 < advance ν a ξ i) (hne : a ≠ advance ν a ξ) :
    free R T u a < free R T u (advance ν a ξ) := by
  have hz := (mass_action ν u hR hT ha).mpr he
  have hs : (∑ i, (advance ν a ξ i - a i) * chemicalPotential R T (u i) (a i)) = 0 := by
    rw [← mul_zero ξ, ← hz]
    unfold change
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold advance
    ring
  unfold free
  rw [← add_zero (∑ i, a i * _), ← hs, ← Finset.sum_add_distrib]
  apply Finset.sum_lt_sum
  · intro i _
    by_cases h : a i = advance ν a ξ i
    · simp only [h, sub_self, zero_mul, add_zero, le_refl]
    exact (tangent (ha i) (hy i) h hR hT _).le
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ _, tangent (ha i) (hy i) hi hR hT _⟩

/-- An explicit positive equilibrium for A ⇌ B with any positive total
activity c. The standard potentials can be different. -/
theorem isomerisation (hR : 0 < R) (hT : 0 < T) {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    let K := equilibriumConstant R T (B-A)
    let x := c/(1+K)
    let y := K*x
    0 < x ∧ 0 < y ∧ x + y = c ∧ chemicalPotential R T A x = chemicalPotential R T B y := by
  intro K x y
  have hk : 0 < K := exp_pos _
  have hx : 0 < x := div_pos hc (by positivity)
  refine ⟨hx, mul_pos hk hx, ?_, ?_⟩
  · unfold y x
    field_simp
  · unfold chemicalPotential y
    rw [log_mul hk.ne' hx.ne', show log K = -(B-A)/(R*T) from log_exp _]
    field_simp
    ring

/-- Differential van 't Hoff equation. Use the same standard states for
G and K. For a standard Gibbs energy at fixed pressure, H = G − T G′ is
the reaction enthalpy at T. A temperature-dependent change of standard
states changes this derivative. No constant-H assumption is required. -/
theorem van_t_Hoff {G : ℝ → ℝ} {dG H : ℝ} (hR : 0 < R) (hT : 0 < T)
    (hd : HasDerivAt G dG T) (hH : G T - T*dG = H) :
    HasDerivAt (fun t => log (equilibriumConstant R t (G t))) (H / (R*T^2)) T := by
  simp only [equilibriumConstant, log_exp]
  refine (hd.neg.div ((hasDerivAt_id' T).const_mul R) (mul_pos hR hT).ne').congr_deriv ?_
  rw [← hH, Pi.neg_apply]
  field_simp
  ring

/-- Integrated law for a standard free energy H − TS with constant
enthalpy and entropy differences. All equilibrium constants are dimensionless. -/
theorem ratio_law {T₁ T₂ : ℝ} (hR : 0 < R) (h₁ : 0 < T₁) (h₂ : 0 < T₂) (H S : ℝ) :
    log (equilibriumConstant R T₂ (H - T₂*S) / equilibriumConstant R T₁ (H - T₁*S)) =
      H/R * (1/T₁ - 1/T₂) := by
  unfold equilibriumConstant
  rw [log_div (exp_pos _).ne' (exp_pos _).ne', log_exp, log_exp]
  field_simp
  ring

end
end PhyslibStatisticalMechanics.Chemical
