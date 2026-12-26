/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic.Ring

/-!
# Thermodynamic potentials and Maxwell relations

Use the convention that work by the system is positive. For a simple compressible
body at fixed composition, the reversible fundamental differential is an input.
Legendre transformation changes the natural variables. The derivative results
apply along any differentiable equilibrium path. A separate minimisation result
uses a supporting tangent, for example from a convex energy as a function of
entropy. The four Maxwell relations apply wherever the potential is twice
continuously differentiable in its natural variables.
-/

@[expose] public section
noncomputable section
namespace PhyslibStatisticalMechanics.Potentials

/-- Subtract the conjugate product. For energy as a function of entropy
use slope T, and for energy as a function of volume use slope −P. -/
def transform (f : ℝ → ℝ) (y x : ℝ) : ℝ := f x - y * x

/-- For x in D, a supporting line of slope y is equivalent to attaining the
Legendre minimum at x. This formulation allows coexistence and nonunique minima. -/
theorem minimum_iff {D : Set ℝ} (f : ℝ → ℝ) (x y : ℝ) :
    IsMinOn (transform f y) D x ↔ ∀ z ∈ D, f x + y * (z - x) ≤ f z := by
  rw [isMinOn_iff]
  simp only [transform]
  exact forall_congr' fun z => forall_congr' fun _ => by constructor <;> intro <;> linarith

/-- A differentiable convex energy attains the transformed minimum when
its slope matches the prescribed conjugate variable. -/
theorem minimum_of_convex {D : Set ℝ} {f : ℝ → ℝ} {x y : ℝ} (hx : x ∈ D)
    (hf : ConvexOn ℝ D f) (hd : HasDerivAt f y x) :
    IsMinOn (transform f y) D x := by
  rw [minimum_iff]
  intro z hz
  rcases lt_trichotomy x z with h | h | h
  · have hs := hf.le_slope_of_hasDerivAt hx hz h hd
    rw [slope_def_field] at hs
    linarith [(le_div_iff₀ (sub_pos.mpr h)).mp hs]
  · simp [h]
  · have hs := hf.slope_le_of_hasDerivAt hz hx h hd
    rw [slope_def_field] at hs
    linarith [(div_le_iff₀ (sub_pos.mpr h)).mp hs]

/-- Helmholtz energy at fixed composition. -/
def helmholtz (U T S : ℝ) : ℝ := U - T*S

/-- Enthalpy at fixed composition. -/
def enthalpy (U P V : ℝ) : ℝ := U + P*V

/-- The two transforms commute. -/
theorem commute (U T S P V : ℝ) :
    helmholtz (enthalpy U P V) T S = enthalpy (helmholtz U T S) P V := by
  unfold helmholtz enthalpy
  ring

/-- Gibbs energy at fixed composition. -/
def gibbsEnergy (U T S P V : ℝ) : ℝ := enthalpy (helmholtz U T S) P V

variable {U S V T P : ℝ → ℝ} {x s v t p : ℝ}

/-- The Legendre transforms of dU = T dS − P dV give the three other
fundamental differentials along a reversible path. -/
theorem differentials (hS : HasDerivAt S s x) (hV : HasDerivAt V v x)
    (hT : HasDerivAt T t x) (hP : HasDerivAt P p x)
    (hU : HasDerivAt U (T x * s - P x * v) x) :
    HasDerivAt (fun u => helmholtz (U u) (T u) (S u)) (-S x * t - P x * v) x ∧
    HasDerivAt (fun u => enthalpy (U u) (P u) (V u)) (T x * s + V x * p) x ∧
    HasDerivAt (fun u => gibbsEnergy (U u) (T u) (S u) (P u) (V u)) (-S x * t + V x * p) x := by
  have hf := hU.sub (hT.mul hS)
  exact ⟨hf.congr_deriv (by ring), (hU.add (hP.mul hV)).congr_deriv (by ring),
    (hf.add (hP.mul hV)).congr_deriv (by ring)⟩

/-- Partial derivative along the first natural variable. -/
def first (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (1,0)

/-- Partial derivative along the second natural variable. -/
def second (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := fderiv ℝ f z (0,1)

variable {f : ℝ × ℝ → ℝ} {z : ℝ × ℝ}

/-- Symmetry of mixed partial derivatives gives the enthalpy relation
∂T/∂P at fixed S equals ∂V/∂S at fixed P for H(S,P). -/
theorem maxwell_enthalpy (h : ContDiffAt ℝ 2 f z) :
    second (first f) z = first (second f) z := by
  have hd := (h.fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  unfold first second
  rw [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_clm_apply hd (differentiableAt_const _)]
  simpa using (h.isSymmSndFDerivAt (by simp)).eq (0,1) (1,0)

/-- For U(S,V), T = U_S and P = −U_V give ∂T/∂V = −∂P/∂S. -/
theorem maxwell_internal (h : ContDiffAt ℝ 2 f z) :
    second (first f) z = -first (-second f) z := by
  rw [maxwell_enthalpy h]
  simp [first, fderiv_neg]

/-- For F(T,V), S = −F_T and P = −F_V give ∂S/∂V = ∂P/∂T. -/
theorem maxwell_helmholtz (h : ContDiffAt ℝ 2 f z) :
    second (-first f) z = first (-second f) z := by
  have hx := maxwell_enthalpy h
  simp only [first, second, fderiv_neg, neg_apply] at hx ⊢
  exact congrArg Neg.neg hx

/-- For G(T,P), S = −G_T and V = G_P give ∂S/∂P = −∂V/∂T. -/
theorem maxwell_gibbs (h : ContDiffAt ℝ 2 f z) :
    second (-first f) z = -first (second f) z := by
  rw [← maxwell_enthalpy h]
  simp [second, fderiv_neg]

end PhyslibStatisticalMechanics.Potentials
