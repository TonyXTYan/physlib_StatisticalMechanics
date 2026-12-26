/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Physlib.Thermodynamics.Temperature.Basic
import PhyslibStatisticalMechanics.Ensembles.Counting

/-!
# Temperature and equilibrium of two Einstein solids

Use the common oscillator quantum as the unit of energy. The smooth entropy function
agrees with the limit in `entropy_limit` at positive integer mode and energy densities.
Its derivative also equals the exact backward difference of the finite shell entropy
there. In the bulk model the densities can be arbitrary positive real numbers.

At fixed total energy we call a split an equilibrium if it maximises the sum of the
two entropies over positive splits. For bodies with negligible interaction energy
and no work or particle exchange, this occurs precisely at equal temperature. The
maximum is unique. The sign of the initial entropy slope describes the favourable
direction of heat transfer. Selecting that direction dynamically is a physical input.
-/

namespace PhyslibStatisticalMechanics.Einstein

open Real

noncomputable section

variable {n m r u v w : ℝ}

/-- The entropy slope is positive at positive mode and energy densities. -/
theorem beta_pos (hn : 0 < n) (hu : 0 < u) : 0 < beta n u :=
  log_pos ((one_lt_div hu).2 (by linarith))

/-- The temperature inferred from the occupation `u/n`, in Physlib's units. -/
def temperature (kB : BoltzmannConstant) (n u : ℝ) : Temperature :=
  Temperature.ofβ kB (beta n u).toNNReal

/-- Physlib's inverse temperature agrees with the slope of the dimensionless entropy. -/
theorem temperature_beta (kB : BoltzmannConstant) (hn : 0 < n) (hu : 0 < u) :
    ((temperature kB n u).β kB : ℝ) = beta n u := by
  rw [temperature, Temperature.β_ofβ, Real.coe_toNNReal _ (beta_pos hn hu).le]

/-- Positive mode and energy densities give a positive absolute temperature. -/
theorem temperature_pos (kB : BoltzmannConstant) (hn : 0 < n) (hu : 0 < u) :
    0 < (temperature kB n u : ℝ) := by
  change 0 < (Temperature.ofβ kB (beta n u).toNNReal).toReal
  rw [Temperature.ofβ_toReal, Real.coe_toNNReal _ (beta_pos hn hu).le]
  exact one_div_pos.mpr (mul_pos kB.val_pos (beta_pos hn hu))

/-- The derivative of entropy measured in units of `kB` is the inverse temperature. -/
theorem hasDerivAt_bulkEntropy (hn : 0 < n) (hu : 0 < u) :
    HasDerivAt (bulkEntropy n) (beta n u) u := by
  have ha := (hasDerivAt_mul_log (add_pos hn hu).ne').comp_of_eq u
    ((hasDerivAt_id' u).const_add n) rfl
  have hd := (ha.sub_const (n * log n)).sub (hasDerivAt_mul_log hu.ne')
  rw [mul_one, add_sub_add_right_eq_sub, ← log_div (add_pos hn hu).ne' hu.ne'] at hd
  exact hd

/-- Holding the number of modes fixed, the entropy in physical units obeys
`dS/dU = 1/T`. Here both energy and `kB` use the common oscillator quantum. -/
theorem hasDerivAt_entropy (kB : BoltzmannConstant) (hn : 0 < n) (hu : 0 < u) :
    HasDerivAt (fun x => (kB : ℝ) * bulkEntropy n x) (1 / (temperature kB n u : ℝ)) u := by
  have h := (hasDerivAt_bulkEntropy hn hu).const_mul (kB : ℝ)
  rwa [← temperature_beta kB hn hu, Temperature.β_toReal, ← mul_div_assoc,
    mul_div_mul_left _ _ kB.val_ne_zero] at h

/-- Move heat from the first body to the second. At zero transfer the
entropy slope is `1/T₂ - 1/T₁`, positive if the first body is hotter. -/
theorem transfer_derivative (kB : BoltzmannConstant) (hn : 0 < n) (hu : 0 < u)
    (hm : 0 < m) (hv : 0 < v) :
    HasDerivAt (fun x => (kB : ℝ) * bulkEntropy n (u-x) + (kB : ℝ) * bulkEntropy m (v+x))
      (1 / (temperature kB m v : ℝ) - 1 / (temperature kB n u : ℝ)) 0 := by
  have ha := (hasDerivAt_entropy kB hn hu).comp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).const_sub u) (by simp)
  have hb := (hasDerivAt_entropy kB hm hv).comp_of_eq 0
    ((hasDerivAt_id' (0 : ℝ)).const_add v) (by simp)
  have h := ha.add hb
  rw [mul_neg_one, mul_one, add_comm (-_ : ℝ), ← sub_eq_add_neg] at h
  exact h

/-- When the donor is hotter, the slope for a transfer to the receiver is positive. -/
theorem transfer_deriv_pos (kB : BoltzmannConstant) (hn : 0 < n) (hu : 0 < u)
    (hm : 0 < m) (hv : 0 < v)
    (hot : (temperature kB m v : ℝ) < (temperature kB n u : ℝ)) :
    0 < deriv (fun x => (kB : ℝ) * bulkEntropy n (u-x) + (kB : ℝ) * bulkEntropy m (v+x)) 0 := by
  rw [(transfer_derivative kB hn hu hm hv).deriv]
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (temperature_pos kB hm hv) hot)

/-- A split of the conserved energy maximises the joint entropy among positive splits.
Use energies in quanta and entropies in units of `kB`. -/
def InEquilibrium (n u m v : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → 0 < b → a + b = u + v →
    bulkEntropy n a + bulkEntropy m b ≤ bulkEntropy n u + bulkEntropy m v

/-- At fixed mode density the entropy lies strictly below its tangent away from
the point of contact. -/
theorem entropy_lt_tangent (hn : 0 < n) (hu : 0 < u) (hw : 0 < w) (hne : w ≠ u) :
    bulkEntropy n w < bulkEntropy n u + beta n u * (w - u) := by
  have h₁ := log_lt_sub_one_of_pos (div_pos (add_pos hn hw) (add_pos hn hu))
    (fun h => hne (add_left_cancel ((div_eq_one_iff_eq (add_pos hn hu).ne').mp h)))
  have h₂ := log_le_sub_one_of_pos
    (div_pos (mul_pos (add_pos hn hw) hu) (mul_pos (add_pos hn hu) hw))
  have h := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h₁ hn) (mul_le_mul_of_nonneg_left h₂ hw.le)
  have hz : n * ((n + w)/(n + u) - 1) + w * (((n + w)*u)/((n + u)*w) - 1) = 0 := by
    field_simp
    ring
  rw [hz, log_div (by positivity) (by positivity), log_div (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  rw [bulkEntropy, bulkEntropy, beta, log_div (by positivity) (by positivity)]
  linarith

/-- At equal inverse temperatures each other positive split has strictly less entropy. -/
theorem strict_maximum (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hv : 0 < v)
    (he : beta n u = beta m v) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hs : a + b = u + v) (hne : a ≠ u) :
    bulkEntropy n a + bulkEntropy m b < bulkEntropy n u + bulkEntropy m v := by
  have h₁ := entropy_lt_tangent hn hu ha hne
  have h₂ := entropy_lt_tangent hm hv hb (show b ≠ v by intro hb'; apply hne; linarith)
  rw [he] at h₁
  linarith [congrArg (fun x => beta m v * x) hs]

/-- An interior split maximises total entropy exactly when both slopes coincide. -/
theorem inEquilibrium_iff_beta (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hv : 0 < v) :
    InEquilibrium n u m v ↔ beta n u = beta m v := by
  constructor
  · intro h
    have hm₀ : IsMaxOn (fun x => bulkEntropy n (u-x) + bulkEntropy m (v+x))
        (Set.Ioo (-v) u) 0 := by
      intro x hx
      simp only [sub_zero, add_zero]
      exact h _ _ (sub_pos.mpr hx.2) (by linarith [hx.1]) (by ring)
    have ha := (hasDerivAt_bulkEntropy hn hu).comp_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).const_sub u) (by simp)
    have hb := (hasDerivAt_bulkEntropy hm hv).comp_of_eq 0
      ((hasDerivAt_id' (0 : ℝ)).const_add v) (by simp)
    have hm₁ := hm₀.isLocalMax (Ioo_mem_nhds (neg_lt_zero.mpr hv) hu)
    have hd := hm₁.hasDerivAt_eq_zero (ha.add hb)
    linarith
  · intro he a b ha hb hs
    by_cases h : a = u
    · rw [h, show b = v by linarith]
    exact (strict_maximum hn hu hm hv he ha hb hs h).le

/-- For fixed total energy `w`, sharing in proportion to the mode densities gives
an equilibrium. By `strict_maximum` every other positive split is worse. -/
theorem proportional_split (hn : 0 < n) (hm : 0 < m) (hw : 0 < w) :
    InEquilibrium n (n*w/(n+m)) m (m*w/(n+m)) := by
  rw [inEquilibrium_iff_beta hn (by positivity) hm (by positivity), beta, beta]
  congr 1
  field_simp

/-- A positive energy budget admits exactly one positive equilibrium split. -/
theorem existsUnique_equilibrium (hn : 0 < n) (hm : 0 < m) (hw : 0 < w) :
    ∃! a, a ∈ Set.Ioo 0 w ∧ InEquilibrium n a m (w-a) := by
  have h : w - n*w/(n+m) = m*w/(n+m) := by field_simp; ring
  have hp : 0 < n*w/(n+m) := by positivity
  have ht : 0 < w - n*w/(n+m) := by rw [h]; positivity
  have he := proportional_split hn hm hw
  rw [← h] at he
  refine ⟨_, ⟨⟨hp, sub_pos.mp ht⟩, he⟩, ?_⟩
  rintro a ⟨⟨ha, hl⟩, he'⟩
  by_contra hne
  have hlt := strict_maximum hn hp hm ht ((inEquilibrium_iff_beta hn hp hm ht).mp he)
    ha (sub_pos.mpr hl) (by ring) hne
  exact (not_lt_of_ge (he' _ _ hp ht (by ring))) hlt

/-- The equilibrium criterion is equality of temperatures. -/
theorem inEquilibrium_iff_temperature (kB : BoltzmannConstant)
    (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hv : 0 < v) :
    InEquilibrium n u m v ↔ temperature kB n u = temperature kB m v := by
  rw [inEquilibrium_iff_beta hn hu hm hv]
  constructor
  · intro h
    rw [temperature, temperature, h]
  · intro h
    rw [← temperature_beta kB hn hu, ← temperature_beta kB hm hv, h]

/-- Zeroth law for this equilibrium criterion. -/
theorem zeroth_law (hn : 0 < n) (hu : 0 < u) (hm : 0 < m) (hv : 0 < v)
    (hr : 0 < r) (hw : 0 < w)
    (h₁ : InEquilibrium n u m v) (h₂ : InEquilibrium m v r w) :
    InEquilibrium n u r w :=
  (inEquilibrium_iff_beta hn hu hr hw).mpr <|
    ((inEquilibrium_iff_beta hn hu hm hv).mp h₁).trans
      ((inEquilibrium_iff_beta hm hv hr hw).mp h₂)

end

end PhyslibStatisticalMechanics.Einstein
