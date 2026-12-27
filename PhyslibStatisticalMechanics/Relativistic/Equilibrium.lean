/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Thermodynamics.SecondLaw
import PhyslibStatisticalMechanics.Ensembles.QuantumModes

/-!
# Tolman–Ehrenfest equilibrium and quantum thermometers

In a prescribed static field let A and B be the positive ratios of local proper
time to a common Killing time. An energy U measured locally contributes A U to
the conserved energy at the reference clock. This redshift law is an input.
Compare two supported reservoirs at fixed volumes, particle numbers and geometry,
neglecting interaction energy. Each has a positive energy domain and dS/dU = 1/T.

At an interior entropy maximum A T = B T', even for unequal local temperatures.
Strict concavity gives the converse and uniqueness when a maximum exists. A
thermometer with a fixed local gap measures a different population at each
temperature. A cyclic device exchanging heat with this equilibrium bath cannot
deliver positive work at the reference clock.
-/

namespace PhyslibStatisticalMechanics.Tolman

open Real Set

noncomputable section

variable {S R : ℝ → ℝ} {A B U V T T' : ℝ}

/-- Entropy maximum over positive local energies at fixed redshifted energy.
The compared split is (U,V), and each body's entropy uses local units. -/
def InEquilibrium (S R : ℝ → ℝ) (A B U V : ℝ) : Prop :=
  ∀ u v : ℝ, 0 < u → 0 < v → A*u+B*v = A*U+B*V →
    S u + R v ≤ S U + R V

/-- Transfer x units of conserved energy from the first reservoir to the second.
The entropy slope compares the reciprocals of redshifted temperatures. -/
theorem transfer_deriv (A B : ℝ) (dS : HasDerivAt S (1/T) U) (dR : HasDerivAt R (1/T') V) :
    HasDerivAt (fun x => S (U-x/A) + R (V+x/B)) (1/(B*T') - 1/(A*T)) 0 := by
  have d := hasDerivAt_id' (0 : ℝ)
  have d₁ := dS.comp_of_eq 0 ((d.div_const A).const_sub U) (by simp)
  have d₂ := dR.comp_of_eq 0 ((d.div_const B).const_add V) (by simp)
  exact (d₁.add d₂).congr_deriv (by simp only [div_eq_mul_inv, mul_inv_rev]; ring)

/-- The transfer from A to B initially gains entropy exactly when A's
redshifted temperature is higher. This determines the favourable direction
without postulating a rate of heat transport. -/
theorem transfer_gain_iff (hA : 0 < A) (hB : 0 < B) (hT : 0 < T) (hT' : 0 < T')
    (dS : HasDerivAt S (1/T) U) (dR : HasDerivAt R (1/T') V) :
    0 < deriv (fun x => S (U-x/A) + R (V+x/B)) 0 ↔ B*T' < A*T := by
  rw [(transfer_deriv A B dS dR).deriv, sub_pos,
    div_lt_div_iff₀ (mul_pos hA hT) (mul_pos hB hT'), one_mul, one_mul]

/-- For two supported reservoirs exchanging energy, stationarity forces
equality of the two redshifted temperatures. -/
theorem tolman (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (dS : HasDerivAt S (1/T) U) (dR : HasDerivAt R (1/T') V)
    (he : InEquilibrium S R A B U V) : A*T = B*T' := by
  have hm : IsMaxOn (fun x => S (U-x/A) + R (V+x/B)) (Ioo (-(B*V)) (A*U)) 0 := by
    intro x hx
    simp only [zero_div, sub_zero, add_zero]
    have h₁ : 0 < U - x / A := sub_pos.mpr ((div_lt_iff₀ hA).mpr (by rw [mul_comm]; exact hx.2))
    have h₂ : 0 < V + x / B := by
      rw [add_comm, ← neg_lt_iff_pos_add, lt_div_iff₀ hB, neg_mul, mul_comm]
      exact hx.1
    exact he _ _ h₁ h₂ (by field_simp; ring)
  have hl := hm.isLocalMax (Ioo_mem_nhds (neg_lt_zero.mpr (mul_pos hB hV)) (mul_pos hA hU))
  have hx := sub_eq_zero.mp (hl.hasDerivAt_eq_zero (transfer_deriv A B dS dR))
  simpa only [one_div, inv_inj] using hx.symm

private theorem lt_tangent {u : ℝ} (cS : StrictConcaveOn ℝ (Ioi 0) S)
    (dS : HasDerivAt S (1/T) U) (hU : 0 < U) (hu : 0 < u) (hne : u ≠ U) :
    S u < S U + (1/T)*(u-U) := by
  rcases hne.lt_or_gt with h | h
  · have h₀ := cS.lt_slope_of_hasDerivAt hu hU h dS
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr h)] at h₀
    linarith
  · have h₀ := cS.slope_lt_of_hasDerivAt hU hu h dS
    rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr h)] at h₀
    linarith

/-- Under strict concavity and Tolman equilibrium every distinct positive
split with the same redshifted energy has strictly lower entropy. -/
theorem strict_maximum (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hT : 0 < T) (hT' : 0 < T') (cS : StrictConcaveOn ℝ (Ioi 0) S)
    (cR : StrictConcaveOn ℝ (Ioi 0) R) (dS : HasDerivAt S (1/T) U)
    (dR : HasDerivAt R (1/T') V) (ht : A*T = B*T') {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (budget : A*u+B*v = A*U+B*V) (hne : u ≠ U) : S u + R v < S U + R V := by
  have hv' : v ≠ V := by
    rintro rfl
    exact hne (mul_left_cancel₀ hA.ne' (add_right_cancel budget))
  have zero : (1/T)*(u-U) + (1/T')*(v-V) = 0 := by
    calc
      _ = A*(u-U)/(A*T) + B*(v-V)/(B*T') := by field_simp
      _ = 0 := by rw [ht, ← add_div, show A*(u-U) + B*(v-V) = 0 by linarith, zero_div]
  linarith [lt_tangent cS dS hU hu hne, lt_tangent cR dR hV hv hv']

/-- At positive energies and temperatures, strict concavity makes the
Tolman relation necessary and sufficient for entropy maximisation. -/
theorem equilibrium_iff (hA : 0 < A) (hB : 0 < B) (hU : 0 < U) (hV : 0 < V)
    (hT : 0 < T) (hT' : 0 < T') (cS : StrictConcaveOn ℝ (Ioi 0) S)
    (cR : StrictConcaveOn ℝ (Ioi 0) R) (dS : HasDerivAt S (1/T) U)
    (dR : HasDerivAt R (1/T') V) :
    InEquilibrium S R A B U V ↔ A*T = B*T' := by
  refine ⟨tolman hA hB hU hV dS dR, ?_⟩
  intro ht u v hu hv budget
  by_cases h : u = U
  · subst u
    rw [mul_left_cancel₀ hB.ne' (add_left_cancel budget)]
  exact (strict_maximum hA hB hU hV hT hT' cS cR dS dR ht hu hv budget h).le

/-- Two unit-heat-capacity reservoirs, each with U = T and S = log U in
fixed units, share any positive redshifted budget equally at equilibrium. -/
theorem log_reservoirs (hA : 0 < A) (hB : 0 < B) {E : ℝ} (hE : 0 < E) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧ 0 < p.2 ∧ A*p.1+B*p.2 = E ∧ InEquilibrium log log A B p.1 p.2 := by
  have d (x : ℝ) (hx : 0 < x) : HasDerivAt log (1/x) x := by
    rw [one_div]; exact hasDerivAt_log hx.ne'
  have hu : 0 < E/(2*A) := by positivity
  have hv : 0 < E/(2*B) := by positivity
  refine ⟨(E/(2*A), E/(2*B)), ⟨hu, hv, ?_, ?_⟩, ?_⟩
  · dsimp
    field_simp
    ring
  · rw [equilibrium_iff hA hB hu hv hu hv strictConcaveOn_log_Ioi strictConcaveOn_log_Ioi
      (d _ hu) (d _ hv)]
    field_simp
  · rintro ⟨u,v⟩ ⟨hu', hv', budget, he⟩
    have ht := tolman hA hB hu' hv' (d _ hu') (d _ hv') he
    dsimp at ht budget
    apply Prod.ext <;> dsimp <;> field_simp <;> linarith

/-- For each heat contact the local entropy bound uses local heat Q (positive
into the working body) and the reservoir's local T. Under the cyclic entropy
balance and the first law in conserved energy, the device delivers no positive
work to the reference clock. -/
theorem work_nonpos {I : Type*} [Fintype I] (N T Q ΔS : I → ℝ) {T₀ W : ℝ}
    (hT₀ : 0 < T₀) (hT : ∀ i, 0 < T i) (eq : ∀ i, N i*T i = T₀)
    (bound : ∀ i, Q i / T i ≤ ΔS i) (cycle : ∑ i, ΔS i = 0)
    (energy : W = ∑ i, N i * Q i) : W ≤ 0 := by
  have h := SecondLaw.clausius_cycle Q T ΔS bound cycle
  have e : W = T₀ * ∑ i, Q i / T i := by
    rw [energy, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [← eq i]; have := hT i; field_simp
  exact e.trans_le (mul_nonpos_of_nonneg_of_nonpos hT₀.le h)

/-- Ratio dτ/dt for a supported observer in the Schwarzschild exterior,
with G = c = 1 and time normalised at infinity. -/
def clockRate (M r : ℝ) : ℝ := √(1 - 2*M/r)

/-- A static exterior observer has strictly positive clock rate. -/
theorem clockRate_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 2*M < r) : 0 < clockRate M r := by
  have hr' : 0 < r := lt_of_le_of_lt (by positivity) hr
  exact sqrt_pos.mpr (sub_pos.mpr ((div_lt_one hr').mpr hr))

/-- For positive mass a supported clock at larger radius runs faster. -/
theorem clockRate_strictMono {M : ℝ} (hM : 0 < M) : StrictMonoOn (clockRate M) (Ioi (2*M)) := by
  intro r hr s _ hrs
  have h : 0 < r := lt_trans (show 0 < 2*M by positivity) hr
  exact sqrt_lt_sqrt (sub_nonneg.mpr ((div_le_one h).mpr (le_of_lt hr))) <|
    sub_lt_sub_left (div_lt_div_of_pos_left (by positivity) h hrs) _

/-- Local Gibbs population of the upper level of a non-degenerate pair.
The gap d is given in temperature units, Δ/k_B. -/
def excited (d T : ℝ) : ℝ := QuantumModes.fermiLaw (d/T) true

/-- The logarithmic excitation odds record the local Boltzmann exponent. -/
theorem log_odds (d T : ℝ) : log (excited d T / (1 - excited d T)) = -(d/T) := by
  have h : 0 < exp (d/T) + 1 := by positivity
  rw [excited, QuantumModes.fermi_probability, QuantumModes.fermi,
    show 1 - 1/(exp (d/T)+1) = exp (d/T)/(exp (d/T)+1) by field_simp; ring,
    div_div_div_cancel_right₀ h.ne', one_div, log_inv, log_exp]

/-- At Tolman equilibrium two probes have equal readings exactly when
their redshifted gaps agree. -/
theorem excited_eq_iff (hA : 0 < A) (hB : 0 < B) (hT' : 0 < T')
    (ht : A*T = B*T') (d e : ℝ) : excited d T = excited e T' ↔ A*d = B*e := by
  rw [excited, excited, QuantumModes.fermi_probability, QuantumModes.fermi_probability,
    QuantumModes.fermi, QuantumModes.fermi, one_div, one_div, inv_inj,
    add_left_inj, Real.exp_injective.eq_iff, ← mul_div_mul_left d T hA.ne',
    ← mul_div_mul_left e T' hB.ne', ht, div_left_inj₀ (mul_pos hB hT').ne']

/-- For identical probes with positive gap the lower Schwarzschild observer
measures the higher local temperature and excitation probability. -/
theorem inner_hotter {M r s d : ℝ} (hM : 0 < M) (hr : 2*M < r) (hrs : r < s)
    (hd : 0 < d) (hT' : 0 < T')
    (ht : clockRate M r*T = clockRate M s*T') :
    T' < T ∧ excited d T' < excited d T := by
  have h := clockRate_strictMono hM hr (hr.trans hrs) hrs
  have htemp : T' < T := by
    apply lt_of_mul_lt_mul_left _ (clockRate_pos hM.le hr).le
    rw [ht]
    exact mul_lt_mul_of_pos_right h hT'
  refine ⟨htemp, ?_⟩
  rw [excited, excited, QuantumModes.fermi_probability, QuantumModes.fermi_probability,
    QuantumModes.fermi, QuantumModes.fermi]
  exact one_div_lt_one_div_of_lt (by positivity) (add_lt_add_left
    (exp_lt_exp.mpr (div_lt_div_of_pos_left hd hT' htemp)) 1)

/-- For a Schwarzschild bath with T∞ = 150√3 K, supported probes at
r = 3M and r = 8M have local temperatures 450 and 300 K. Signed heats
of +3 and −2 J into a reversible device give zero work at infinity. -/
theorem supported_pair {M : ℝ} (hM : 0 < M) :
    clockRate M (3*M)*450 = 150*√3 ∧ clockRate M (8*M)*300 = 150*√3 ∧
    clockRate M (3*M)*3 + clockRate M (8*M)*(-2) = 0 := by
  have h₁ : clockRate M (3*M) = √3/3 := by
    rw [clockRate, show 1 - 2*M/(3*M) = (3:ℝ)/9 by field_simp; ring,
      Real.sqrt_div (by norm_num), show √(9:ℝ) = 3 by
        rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
        norm_num]
  have h₂ : clockRate M (8*M) = √3/2 := by
    rw [clockRate, show 1 - 2*M/(8*M) = (3:ℝ)/4 by field_simp; ring,
      Real.sqrt_div (by norm_num), show √(4:ℝ) = 2 by
        rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
        norm_num]
  rw [h₁, h₂]
  exact ⟨by ring, by ring, by ring⟩

/-- Readings of the supported pair with equal local gap Δ/k_B = 900 log 2 K. -/
theorem probe_readings :
    excited (900*log 2) 450 = 1/5 ∧ excited (900*log 2) 300 = 1/9 := by
  simp only [excited, QuantumModes.fermi_probability, QuantumModes.fermi,
    show 900*log 2/450 = (↑(2:ℕ) : ℝ)*log 2 by norm_num; ring,
    show 900*log 2/300 = (↑(3:ℕ) : ℝ)*log 2 by norm_num; ring,
    exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2)]
  norm_num

end
end PhyslibStatisticalMechanics.Tolman
