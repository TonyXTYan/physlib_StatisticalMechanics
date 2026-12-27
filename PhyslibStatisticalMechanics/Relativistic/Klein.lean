/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.Equilibrium

/-!
# Diffusive equilibrium in a static gravitational field

Two supported reservoirs of a neutral conserved species exchange redshifted
energy and particle number. The particle counts are continuous thermodynamic
variables. Energy and chemical potential include rest energy. We assume fixed
local volumes, negligible interactions between reservoirs, prescribed positive
clock rates, no external electromagnetic field and no backreaction.

The thermodynamic input is the entropy differential dS = (dU − μ dn)/T.
The two independent transfers give two separate stationarity conditions.
An interior entropy maximum requires constant redshifted temperature and
chemical potential. These conditions suffice if the total entropy is concave
on the admissible transfers.
-/

namespace PhyslibStatisticalMechanics.Klein

open Real Set Filter
open scoped Topology

noncomputable section

variable {S R : ℝ → ℝ → ℝ} {A B U V n m T T' μ μ' : ℝ}

/-- The local fundamental relation at fixed volume, expressed in all
directions (x,y) in the energy and particle number plane. -/
def EntropyDifferential (S : ℝ → ℝ → ℝ) (U n T μ : ℝ) : Prop :=
  ∀ x y : ℝ, HasDerivAt (fun t => S (U+t*x) (n+t*y)) ((x-μ*y)/T) 0

/-- The first component of p is conserved energy and the second is particle
number transferred from the first body to the second. The budgets are
A U + B V and n + m. -/
def totalEntropy (S R : ℝ → ℝ → ℝ) (A B U V n m : ℝ) (p : ℝ × ℝ) : ℝ :=
  S (U-p.1/A) (n-p.2) + R (V+p.1/B) (m+p.2)

/-- The change of entropy per unit transfer in direction p. Redshift acts
on energy and leaves the conserved particle count unchanged. -/
theorem transfer_deriv (A B : ℝ) (dS : EntropyDifferential S U n T μ)
    (dR : EntropyDifferential R V m T' μ') (p : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ => totalEntropy S R A B U V n m (t • p))
      (p.1*(1/(B*T') - 1/(A*T)) + p.2*(μ/T - μ'/T')) 0 := by
  have hd := (dS (-(p.1/A)) (-p.2)).add (dR (p.1/B) p.2)
  have hfun : (fun t : ℝ => totalEntropy S R A B U V n m (t • p)) =
      fun t => S (U+t*(-(p.1/A))) (n+t*(-p.2)) + R (V+t*(p.1/B)) (m+t*p.2) := by
    funext t
    simp [totalEntropy, mul_div_assoc, sub_eq_add_neg]
  rw [hfun]
  exact hd.congr_deriv (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- At an interior local maximum, independent exchange of energy and of
particles equalises both N T and μ/T between the reservoirs. -/
theorem stationary (dS : EntropyDifferential S U n T μ)
    (dR : EntropyDifferential R V m T' μ')
    (hm : IsLocalMax (totalEntropy S R A B U V n m) 0) :
    A*T = B*T' ∧ μ/T = μ'/T' := by
  have zero (p : ℝ × ℝ) :
      p.1*(1/(B*T') - 1/(A*T)) + p.2*(μ/T - μ'/T') = 0 := by
    have h : IsLocalMax (totalEntropy S R A B U V n m) ((0:ℝ) • p) := by simpa
    have h' := h.comp_continuous (g := fun t : ℝ => t • p)
      (continuousAt_id.smul continuousAt_const)
    exact h'.hasDerivAt_eq_zero (transfer_deriv A B dS dR p)
  constructor
  · symm
    simpa only [one_mul, zero_mul, add_zero, sub_eq_zero, one_div, inv_inj]
      using zero (1,0)
  · simpa only [zero_mul, one_mul, zero_add, sub_eq_zero] using zero (0,1)

private theorem ratio_iff (hT : 0 < T) (hT' : 0 < T') (hA : 0 < A)
    (ht : A*T = B*T') : μ/T = μ'/T' ↔ A*μ = B*μ' := by
  have hB : 0 < B := pos_of_mul_pos_left (ht ▸ mul_pos hA hT : 0 < B*T') hT'.le
  rw [← mul_div_mul_left μ T hA.ne', ← mul_div_mul_left μ' T' hB.ne',
    ht, div_left_inj₀ (mul_pos hB hT').ne']

/-- The Tolman–Klein conditions follow even at an interior local maximum,
without a concavity assumption on the equation of state. -/
theorem tolman_klein (hA : 0 < A) (hT : 0 < T) (hT' : 0 < T')
    (dS : EntropyDifferential S U n T μ) (dR : EntropyDifferential R V m T' μ')
    (hm : IsLocalMax (totalEntropy S R A B U V n m) 0) :
    A*T = B*T' ∧ A*μ = B*μ' := by
  obtain ⟨ht, hp⟩ := stationary dS dR hm
  exact ⟨ht, (ratio_iff hT hT' hA ht).mp hp⟩

/-- For concave total entropy the redshifted pair of conditions is
equivalent to a global maximum. The admissible set may couple energy and
particle number, for instance by a rest-energy constraint. -/
theorem equilibrium_iff (hA : 0 < A) (hT : 0 < T) (hT' : 0 < T')
    (dS : EntropyDifferential S U n T μ) (dR : EntropyDifferential R V m T' μ')
    {Ω : Set (ℝ × ℝ)} (hΩ : Ω ∈ 𝓝 0)
    (hc : ConcaveOn ℝ Ω (totalEntropy S R A B U V n m)) :
    IsMaxOn (totalEntropy S R A B U V n m) Ω 0 ↔ A*T = B*T' ∧ A*μ = B*μ' := by
  refine ⟨fun h => tolman_klein hA hT hT' dS dR (h.isLocalMax hΩ), ?_⟩
  rintro ⟨ht, hp⟩ p h
  have hr := (ratio_iff hT hT' hA ht).mpr hp
  let L := LinearMap.toSpanSingleton ℝ (ℝ × ℝ) p
  have hd : HasDerivAt (totalEntropy S R A B U V n m ∘ L) 0 0 := by
    simpa [L, Function.comp_def, ht, hr] using transfer_deriv A B dS dR p
  have hs := (hc.comp_linearMap L).slope_le_of_hasDerivAt
    (x := 0) (y := 1) (by simpa [L] using mem_of_mem_nhds hΩ)
    (by simpa [L] using h) zero_lt_one hd
  simpa [slope_def_field, L, sub_nonpos] using hs

/-- The reduced cost β(E − μN) of every microstate is unchanged on
converting local energies, temperature and chemical potential to a common
clock rate. This is an algebraic identity. Interpreting the weights as
probabilities requires a nonempty state space and a finite partition sum,
with k and T positive. -/
theorem grand_probability {ι : Type*} (E : ι → ℝ) (N : ι → ℕ) (hA : 0 < A)
    (k T μ : ℝ) :
    GrandCanonical.probability (fun i => A * E i) N (1/(k*(A*T))) (A*μ) =
      GrandCanonical.probability E N (1/(k*T)) μ := by
  unfold GrandCanonical.probability
  congr 1
  funext i
  rw [GrandCanonical.exponent, GrandCanonical.exponent, mul_assoc A μ,
    ← mul_sub, show k*(A*T) = A*(k*T) by ring]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp

/-- When the local clock rate is A, the same redshift of temperature,
chemical potential and energy leaves the Fermi occupation unchanged.
This includes negative, zero and positive reduced costs. -/
theorem fermi_occupation (hA : 0 < A) (k T E μ : ℝ) :
    QuantumModes.fermi ((A*E - A*μ)/(k*(A*T))) =
      QuantumModes.fermi ((E-μ)/(k*T)) := by
  rw [← mul_sub, show k*(A*T) = A*(k*T) by ring, mul_div_mul_left _ _ hA.ne']

/-- A form of the log occupation with all exponential arguments non-positive.
The correction log(1 + exp(−|x|)) stays bounded even deep in the dilute tail. -/
theorem log_fermi (x : ℝ) : log (QuantumModes.fermi x) =
    -max x 0 - log (1 + exp (-|x|)) := by
  rw [QuantumModes.fermi, one_div, log_inv]
  rcases le_total 0 x with hx | hx
  · rw [max_eq_left hx, abs_of_nonneg hx,
      show exp x + 1 = exp x * (1 + exp (-x)) by rw [exp_neg]; field_simp,
      log_mul (exp_pos _).ne' (by positivity), log_exp]
    ring
  · rw [max_eq_right hx, abs_of_nonpos hx, neg_neg, neg_zero, zero_sub, add_comm]

/-! ## A reservoir with a particle rest-energy cost

In units k_B = 1 a substrate of unit heat capacity has thermal energy U − ε n.
The particles contribute a fixed local energy ε each and ideal mixing entropy
n(1 − log n), with n measured relative to a fixed reference amount.
-/

/-- Entropy for the substrate and its neutral particles, for n > 0 and U > ε n. -/
def mixing (ε U n : ℝ) : ℝ := log (U-ε*n) + n + negMulLog n

/-- The substrate temperature is T = U − ε n. The chemical potential
ε + T log n includes the fixed energy cost of one particle. -/
theorem mixing_differential (ε : ℝ) (hT : 0 < T) (hn : 0 < n) :
    EntropyDifferential (mixing ε) (T+ε*n) n T (ε+T*log n) := by
  intro x y
  have d := hasDerivAt_mul_const (x := (0:ℝ)) y
  have dn := d.const_add n
  have hu := ((hasDerivAt_mul_const (x := (0:ℝ)) x).const_add (T+ε*n)).sub
    (dn.const_mul ε)
  have df := hu.log (by simpa using hT.ne')
  have dg := (hasDerivAt_negMulLog hn.ne').comp_of_eq 0 dn (by simp)
  refine ((df.add dn).add dg).congr_deriv ?_
  simp only [Pi.sub_apply, zero_mul, add_zero, add_sub_cancel_right]
  field_simp
  ring

/-- In diffusive equilibrium a common positive redshifted temperature θ
and reference chemical potential η set the particle abundance at lapse A.
For ε > 0 a smaller lapse then corresponds to greater abundance. -/
theorem mixing_abundance {ε θ η : ℝ} (hA : 0 < A) (hT : 0 < T) (hn : 0 < n)
    (ht : A*T = θ) (hp : A*(ε + T*log n) = η) :
    n = exp ((η-A*ε)/θ) := by
  have hθ : 0 < θ := ht ▸ mul_pos hA hT
  have hh : (η-A*ε)/θ = log n := (div_eq_iff hθ.ne').mpr (by rw [← ht, ← hp]; ring)
  rw [hh, exp_log hn]

private theorem mixing_bound {ε a b : ℝ} (hT : 0 < T) (hn : 0 < n)
    (ha : 0 < T+a-ε*b) (hb : 0 < n+b) :
    mixing ε (T+ε*n+a) (n+b) ≤ mixing ε (T+ε*n) n + (a-(ε+T*log n)*b)/T := by
  have h₁ := log_le_sub_one_of_pos (div_pos ha hT)
  rw [log_div ha.ne' hT.ne'] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hn hb)) hb.le
  rw [log_div hn.ne' hb.ne'] at h₂
  have e : (n+b)*(n/(n+b)-1) = -b := by field_simp; ring
  rw [e] at h₂
  have g : (a-(ε+T*log n)*b)/T = (T+a-ε*b)/T - 1 - log n*b := by field_simp; ring
  rw [mixing, mixing, g, show T+ε*n+a-ε*(n+b) = T+a-ε*b by ring,
    add_sub_cancel_right, negMulLog, negMulLog]
  linarith

/-- The Tolman–Klein conditions really yield a local entropy maximum for
this model, including the variation of the thermal energy with particle
number. Positivity is preserved throughout a neighbourhood of zero transfer. -/
theorem mixing_maximum {ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hT : 0 < T) (hT' : 0 < T')
    (hn : 0 < n) (hm : 0 < m) (ht : A*T = B*T')
    (hp : A*(ε + T*log n) = B*(ε + T'*log m)) :
    IsLocalMax (totalEntropy (mixing ε) (mixing ε) A B (T+ε*n) (T'+ε*m) n m) 0 := by
  have hr := (ratio_iff hT hT' hA ht).mpr hp
  have ev (f : ℝ × ℝ → ℝ) (hf : Continuous f) (hf₀ : 0 < f 0) :
      ∀ᶠ p in 𝓝 0, 0 < f p := hf.continuousAt.eventually (lt_mem_nhds hf₀)
  filter_upwards [ev (fun p => T + -(p.1/A) - ε*(-p.2)) (by fun_prop) (by simpa),
    ev (fun p => T' + p.1/B - ε*p.2) (by fun_prop) (by simpa),
    ev (fun p => n + -p.2) (by fun_prop) (by simpa),
    ev (fun p => m + p.2) (by fun_prop) (by simpa)] with p hu hv hn' hm'
  have h₁ := mixing_bound hT hn hu hn'
  have h₂ := mixing_bound hT' hm hv hm'
  have zero : (-(p.1/A)-(ε+T*log n)*(-p.2))/T +
      (p.1/B-(ε+T'*log m)*p.2)/T' = 0 := by
    calc
      _ = p.1*(1/(B*T')-1/(A*T)) + p.2*((ε+T*log n)/T-(ε+T'*log m)/T') := by
        field_simp
        ring
      _ = 0 := by rw [ht, hr]; ring
  simp only [totalEntropy, Prod.fst_zero, Prod.snd_zero, zero_div, neg_zero, add_zero,
    sub_eq_add_neg]
  linarith

end
end PhyslibStatisticalMechanics.Klein
