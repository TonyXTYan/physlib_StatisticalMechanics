/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Relativistic.CollisionEntropy
import PhyslibStatisticalMechanics.Relativistic.Cosmology

/-!
# Relativistic ideal quantum gases

Use k_B = ℏ = c = 1, one internal state and positive temperature. The
chemical potential includes rest energy. The grand canonical mean at
energy p·u supplies the distribution. For bosons require μ below the
mode energy. For fermions no such restriction is needed.

The final-state factors are 1+n for bosons and 1−n for fermions. They
give both the single-mode variance and the gain and loss rates of the
quantum Boltzmann equation. We assume factorisation of incoming and
outgoing occupation factors in that equation, and count a reversible
channel once. The entropy production proof is for finite sets of cells.

Use the factorised Uehling–Uhlenbeck rates for distinct microscopic
modes or coarse-grained cells. A forbidden microscopic channel, such as
two fermions in the same incoming mode, must have zero coefficient.
For repeated labels the polynomial is an algebraic extension. It may
differ from the microscopic matrix element, including the multiplicities
for bosons.
-/

namespace PhyslibStatisticalMechanics.QuantumGas

open Real MassShell MeasureTheory Set Filter Matrix
open scoped Topology

noncomputable section

/-- The two statistics conventions. -/
inductive Species where
  | boson
  | fermion

/-- Sign in the final-state occupation factor. -/
def sign : Species → ℝ
  | .boson => 1
  | .fermion => -1

/-- The sign is its own reciprocal. -/
theorem sign_sq (s : Species) : sign s ^ 2 = 1 := by
  cases s <;> norm_num [sign]

/-- Cost x = (E−μ)/T lies in the domain of the grand canonical law. -/
def Valid (s : Species) (x : ℝ) : Prop := 0 < exp x - sign s

/-- Bose modes require a strictly positive excitation cost. -/
theorem valid_boson (x : ℝ) : Valid .boson x ↔ 0 < x := by
  rw [Valid, sign, sub_pos, one_lt_exp_iff]

/-- Fermi modes also admit negative and zero excitation costs. -/
theorem valid_fermion (x : ℝ) : Valid .fermion x := by
  rw [Valid, sign, sub_neg_eq_add]
  positivity

/-- Occupation per internal state. -/
def occupation (s : Species) (x : ℝ) := (exp x - sign s)⁻¹

/-- The mean occupation of the unrestricted mode. -/
theorem occupation_boson (x : ℝ) : occupation .boson x = QuantumModes.bose x := by
  rw [occupation, sign, QuantumModes.bose, one_div]

/-- The mean occupation of the binary mode. -/
theorem occupation_fermion (x : ℝ) : occupation .fermion x = QuantumModes.fermi x := by
  rw [occupation, sign, sub_neg_eq_add, QuantumModes.fermi, one_div]

/-- Bose enhancement or Pauli blocking. -/
def factor (s : Species) (n : ℝ) := 1 + sign s * n

/-- Interior of the physically allowed occupation interval. -/
def Interior (s : Species) (n : ℝ) : Prop := 0 < n ∧ 0 < factor s n

/-- Fluctuation of the occupation at cost x. -/
def variance (s : Species) (x : ℝ) := occupation s x * factor s (occupation s x)

/-- The entropy of one mode, in nats. -/
def modeEntropy (s : Species) (n : ℝ) :=
  sign s * (factor s n * log (factor s n)) - n * log n

/-- The logarithm of the one-mode grand partition sum at cost x. -/
def logPartition (s : Species) (x : ℝ) := sign s * log (factor s (occupation s x))

/-- Entropy gradient of a mode. -/
def affinity (s : Species) (n : ℝ) := log (factor s n) - log n

variable {s : Species} {x : ℝ}

/-- Ratio of the final-state factor to the mean occupation. -/
theorem factor_eq (h : Valid s x) :
    factor s (occupation s x) = exp x * occupation s x := by
  unfold Valid at h
  rw [factor, occupation]
  field_simp
  ring

/-- Valid thermal modes have strictly positive initial and final factors. -/
theorem admissible (h : Valid s x) : Interior s (occupation s x) := by
  have hp : 0 < occupation s x := inv_pos.mpr h
  exact ⟨hp, by rw [factor_eq h]; exact mul_pos (exp_pos _) hp⟩

/-- On a thermal mode the entropy gradient is its dimensionless cost. -/
theorem affinity_eq (h : Valid s x) : affinity s (occupation s x) = x := by
  rw [affinity, factor_eq h, log_mul (exp_pos _).ne' (admissible h).1.ne', log_exp,
    add_sub_cancel_right]

/-- Variance from the unrestricted geometric distribution. -/
theorem bose_fluctuation (h : 0 < x) :
    HasSum (fun n : ℕ => QuantumModes.boseLaw x n * (n - occupation .boson x)^2)
      (variance .boson x) := by
  simpa [variance, factor, sign, occupation_boson] using QuantumModes.bose_variance h

/-- Variance from the Pauli-limited occupation law. -/
theorem fermi_fluctuation (x : ℝ) :
    HasSum (fun b : Bool => QuantumModes.fermiLaw x b * (b.toNat - occupation .fermion x)^2)
      (variance .fermion x) := by
  simpa [variance, factor, sign, occupation_fermion, sub_eq_add_neg] using
    QuantumModes.fermi_variance x

/-- Static response to the dimensionless cost is minus the variance. -/
theorem response (h : Valid s x) :
    HasDerivAt (occupation s) (-variance s x) x := by
  refine ((Real.hasDerivAt_exp x).sub_const (sign s) |>.inv h.ne').congr_deriv ?_
  rw [variance, factor_eq h, occupation]
  simp only [div_eq_mul_inv, ← inv_pow]
  ring

/-- The sign is the same for the two statistics: raising the chemical
potential increases the mean occupation. -/
theorem chemical_response {β μ E : ℝ} (h : Valid s (β*(E-μ))) :
    HasDerivAt (fun a => occupation s (β*(E-a))) (β * variance s (β*(E-μ))) μ := by
  refine ((response h).comp μ ((hasDerivAt_id' μ).const_sub E |>.const_mul β)).congr_deriv ?_
  ring

/-- The entropy gradient governs the change along a differentiable path. -/
theorem entropy_gradient {f : ℝ → ℝ} {t v : ℝ}
    (hd : HasDerivAt f v t) (h : Interior s (f t)) :
    HasDerivAt (fun r => modeEntropy s (f r)) (affinity s (f t) * v) t := by
  have hf : HasDerivAt (fun r => factor s (f r)) (sign s * v) t :=
    (hd.const_mul (sign s)).const_add 1
  refine (((hf.fun_mul (hf.log h.2.ne')).const_mul (sign s)).fun_sub
    (hd.fun_mul (hd.log h.1.ne'))).congr_deriv ?_
  simp only [affinity]
  rw [mul_div_cancel₀ _ h.2.ne', mul_div_cancel₀ _ h.1.ne']
  linear_combination (v * log (factor s (f t)) + v) * sign_sq s

/-- Grand canonical entropy relation for one mode. -/
theorem mode_euler (h : Valid s x) :
    modeEntropy s (occupation s x) = x * occupation s x + logPartition s x := by
  have e := affinity_eq h
  unfold affinity at e
  unfold modeEntropy logPartition
  rw [show factor s (occupation s x) * log (factor s (occupation s x)) =
      (1 + sign s * occupation s x) * log (factor s (occupation s x)) from rfl]
  linear_combination occupation s x * e + occupation s x * log (factor s (occupation s x)) * sign_sq s

/-- For Bose particles the entropy equals that of the full geometric law. -/
theorem bose_entropy (h : 0 < x) :
    modeEntropy .boson (occupation .boson x) = entropy (QuantumModes.boseLaw x) := by
  have hv := (valid_boson x).mpr h
  rw [mode_euler hv, CosmicRadiation.mode_entropy h, logPartition, sign, one_mul,
    factor_eq hv, occupation_boson]
  have e : exp x * QuantumModes.bose x = (1 - exp (-x))⁻¹ := by
    rw [QuantumModes.bose, exp_neg]
    have := one_lt_exp_iff.mpr h
    rw [show 1 - (exp x)⁻¹ = (exp x - 1) / exp x by field_simp, inv_div]
    ring
  rw [e, log_inv]
  ring

/-- For fermions the entropy equals that of the binary occupation law. -/
theorem fermi_entropy (x : ℝ) :
    modeEntropy .fermion (occupation .fermion x) = entropy (QuantumModes.fermiLaw x) := by
  have h := (QuantumModes.fermi_isProb x).hasSum.tsum_eq
  rw [tsum_fintype, Fintype.sum_bool, QuantumModes.fermi_probability] at h
  have h₀ : QuantumModes.fermiLaw x false = 1 - QuantumModes.fermi x := by linarith
  rw [entropy, tsum_fintype, Fintype.sum_bool, h₀, QuantumModes.fermi_probability,
    occupation_fermion, modeEntropy, factor, sign]
  simp only [negMulLog, neg_one_mul, sub_eq_add_neg]
  ring

/-- Cost derivative of log Z, hence the mean number. -/
theorem logPartition_derivative (h : Valid s x) :
    HasDerivAt (logPartition s) (-occupation s x) x := by
  have hf : HasDerivAt (fun t => factor s (occupation s t))
      (sign s * -variance s x) x := ((response h).const_mul (sign s)).const_add 1
  refine ((hf.log (admissible h).2.ne').const_mul (sign s)).congr_deriv ?_
  rw [variance]
  have hv := (admissible h).2
  field_simp
  linear_combination -(occupation s x) * sign_sq s

/-- Occupation in terms of a four-momentum and fluid four-velocity. -/
def equilibrium (s : Species) (β μ : ℝ) (u p : Four) :=
  occupation s (β * (pair u p - μ))

/-- The quantum equilibrium is a scalar under Lorentz transformations. -/
theorem scalar (s : Species) (β μ : ℝ) (u p : Four) (Λ : LorentzGroup 3) :
    equilibrium s β μ (Λ.1 *ᵥ u) (Λ.1 *ᵥ p) = equilibrium s β μ u p := by
  rw [equilibrium, pair_transform]
  rfl

/-- The global domain μ < m suffices even for a moving Bose
gas. For fermions the potential is unrestricted. -/
theorem on_shell {m μ β : ℝ} (hβ : 0 < β) (hμ : s = .boson → μ < m)
    (y : ℝ) (q : Spatial) :
    Interior s (equilibrium s β μ (velocity y) (point m q)) := by
  apply admissible
  cases s
  · exact (valid_boson _).mpr (mul_pos hβ (sub_pos.mpr
      ((hμ rfl).trans_le (measured_ge_mass m y q))))
  · exact valid_fermion _

/-! ## Quantum collision channels -/

open CollisionEntropy

variable {ι κ : Type*}

/-- Forward product multiplied by the enhancement or blocking of the
two outgoing modes. -/
def gain (s : Species) (r : Channel ι) (f : ι → ℝ) :=
  forward r f * reverse r (fun i => factor s (f i))

/-- Reverse product, with the roles of input and output interchanged. -/
def loss (s : Species) (r : Channel ι) (f : ι → ℝ) :=
  reverse r f * forward r (fun i => factor s (f i))

/-- Thermodynamic driving force for any collision in the interior. -/
theorem affinity_jump (r : Channel ι) {f : ι → ℝ} (h : ∀ i, Interior s (f i)) :
    jump r (fun i => affinity s (f i)) = log (gain s r f) - log (loss s r f) := by
  unfold jump affinity gain loss forward reverse
  simp only [log_mul (mul_pos (h _).1 (h _).1).ne' (mul_pos (h _).2 (h _).2).ne',
    log_mul (h _).1.ne' (h _).1.ne', log_mul (h _).2.ne' (h _).2.ne']
  ring

/-- Four-momentum conservation implies the cancellation of the two
collision products, including the quantum factors. -/
theorem quantum_balance {r : Channel ι} {p : ι → Four} (hc : Conserves r p)
    {β μ : ℝ} {u : Four} (h : ∀ i, Valid s (β * (pair u (p i) - μ))) :
    gain s r (fun i => equilibrium s β μ u (p i)) =
      loss s r (fun i => equilibrium s β μ u (p i)) := by
  have hE := congrArg (pair u) hc
  rw [pair_add, pair_add] at hE
  have he : exp (β * (pair u (p r.c) - μ)) * exp (β * (pair u (p r.d) - μ)) =
      exp (β * (pair u (p r.a) - μ)) * exp (β * (pair u (p r.b) - μ)) := by
    rw [← exp_add, ← exp_add]
    congr 1
    linear_combination -β * hE
  simp only [gain, loss, forward, reverse, equilibrium, factor_eq (h _)]
  linear_combination
    (occupation s (β * (pair u (p r.a) - μ)) * occupation s (β * (pair u (p r.b) - μ)) *
      occupation s (β * (pair u (p r.c) - μ)) * occupation s (β * (pair u (p r.d) - μ))) * he

/-- Net forward rate in the Uehling–Uhlenbeck model. -/
def quantumRates (s : Species) (C : κ → Channel ι) (w : κ → ℝ) (f : ι → ℝ) (k : κ) :=
  w k * (gain s (C k) f - loss s (C k) f)

/-- Differential equation at time t, with one coefficient per reversible pair. -/
def SolvesQuantum [DecidableEq ι] [Fintype κ] (s : Species) (C : κ → Channel ι)
    (w : κ → ℝ) (f : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun u => f u i) (net C (quantumRates s C w (f t)) i) t

/-- Entropy production for quantum collision channels. -/
def quantumProduction [Fintype κ] (s : Species) (C : κ → Channel ι)
    (w : κ → ℝ) (f : ι → ℝ) :=
  ∑ k, w k * dissipation (gain s (C k) f) (loss s (C k) f)

/-- The finite network has a stationary relativistic quantum equilibrium. -/
theorem quantum_stationary [DecidableEq ι] [Fintype κ] {C : κ → Channel ι}
    {p : ι → Four} (hc : ∀ k, Conserves (C k) p) {β μ : ℝ} {u : Four}
    (h : ∀ i, Valid s (β * (pair u (p i) - μ))) (w : κ → ℝ) (t : ℝ) :
    SolvesQuantum s C w (fun _ i => equilibrium s β μ u (p i)) t := by
  intro i
  simpa [net, quantumRates, quantum_balance (hc _) h] using
    hasDerivAt_const t (equilibrium s β μ u (p i))

/-- Quantum production is non-negative at every interior state. -/
theorem quantum_nonneg [Fintype κ] (C : κ → Channel ι) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k)
    {f : ι → ℝ} (h : ∀ i, Interior s (f i)) :
    0 ≤ quantumProduction s C w f :=
  Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (dissipation_nonneg
    (mul_pos (mul_pos (h _).1 (h _).1) (mul_pos (h _).2 (h _).2))
    (mul_pos (mul_pos (h _).1 (h _).1) (mul_pos (h _).2 (h _).2)))

/-- The quantum H-theorem. Along any interior solution the time derivative
of the sum of the mode entropies is exactly the non-negative production. -/
theorem quantum_H [Fintype ι] [DecidableEq ι] [Fintype κ] {C : κ → Channel ι}
    {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) {F : ℝ → ι → ℝ} {t : ℝ}
    (hd : SolvesQuantum s C w F t) (h : ∀ i, Interior s (F t i)) :
    HasDerivAt (fun r => ∑ i, modeEntropy s (F r i)) (quantumProduction s C w (F t)) t ∧
      0 ≤ quantumProduction s C w (F t) := by
  refine ⟨?_, quantum_nonneg C hw h⟩
  have e := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => entropy_gradient (hd i) (h i))
  rw [weak_form] at e
  refine e.congr_deriv ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [affinity_jump _ h, quantumRates, dissipation]
  ring

/-! ## Radial densities and pressure

Assume isotropy in the fluid frame and the free-particle continuum count
4πp² dp/(2π)³ per unit volume. Number, energy, pressure and entropy
below are densities per unit momentum magnitude. The kinetic pressure
is one third of the momentum times the group velocity per particle.
We derive its equality after integration to the pressure obtained from
the grand partition function.
-/

/-- Radial dimensionless energy, with rest energy included. -/
def cost (β μ m p : ℝ) := β * (energy (m^2) p - μ)

/-- Particle number per volume and momentum interval. -/
def number (s : Species) (β μ m p : ℝ) :=
  p^2 / (2*π^2) * occupation s (cost β μ m p)

/-- Energy per volume and momentum interval. -/
def energyDensity (s : Species) (β μ m p : ℝ) :=
  energy (m^2) p * number s β μ m p

/-- Isotropic momentum flux per momentum interval. -/
def pressure (s : Species) (β μ m p : ℝ) :=
  p^2 / (3 * energy (m^2) p) * number s β μ m p

/-- Entropy per volume and momentum interval. -/
def entropyDensity (s : Species) (β μ m p : ℝ) :=
  p^2 / (2*π^2) * modeEntropy s (occupation s (cost β μ m p))

/-- Log partition sum per volume and momentum interval. -/
def grand (s : Species) (β μ m p : ℝ) :=
  p^2 / (2*π^2) * logPartition s (cost β μ m p)

/-- Boundary term from radial integration by parts. -/
def surface (s : Species) (β μ m p : ℝ) :=
  p^3 / (6*π^2) * logPartition s (cost β μ m p)

variable {β μ m p : ℝ}

private theorem energy_ge_mass (m p : ℝ) : m ≤ energy (m^2) p :=
  (le_abs_self m).trans ((sqrt_sq_eq_abs m).symm.le.trans
    (sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg p))))

private theorem energy_ge_p (m p : ℝ) : p ≤ energy (m^2) p :=
  (le_abs_self p).trans ((sqrt_sq_eq_abs p).symm.le.trans
    (sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg m))))

/-- The normal phase. For m ≥ 0 the condition on the ground mode is
precisely μ < m for bosons, and automatically holds for fermions. -/
theorem radial_valid (hβ : 0 < β) (h : Valid s (β*(m-μ))) (p : ℝ) :
    Valid s (cost β μ m p) :=
  lt_of_lt_of_le h (sub_le_sub_right (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (sub_le_sub_right (energy_ge_mass m p) μ) hβ.le)) _)

/-- Local Euler relation. The log partition term replaces βP only
after integrating over momentum. -/
theorem spectral_euler (h : Valid s (cost β μ m p)) :
    entropyDensity s β μ m p =
      β * (energyDensity s β μ m p - μ * number s β μ m p) + grand s β μ m p := by
  rw [entropyDensity, mode_euler h, energyDensity, number, grand, cost]
  ring

/-- Pointwise trace relation. The mass term is the only source of trace. -/
theorem spectral_trace (s : Species) (β μ m : ℝ) (hp : 0 < p) :
    energyDensity s β μ m p - 3 * pressure s β μ m p =
      m^2 / energy (m^2) p * number s β μ m p := by
  have he := hp.trans_le (energy_ge_p m p)
  rw [energyDensity, pressure]
  field_simp
  linear_combination number s β μ m p * energy_sq (sq_nonneg m) p

/-- The derivative of the boundary term relates the two pressure densities. -/
theorem surface_derivative (h : Valid s (cost β μ m p)) (hp : 0 < p) :
    HasDerivAt (surface s β μ m) (grand s β μ m p - β * pressure s β μ m p) p := by
  have he : 0 < m^2 + p^2 := by positivity
  have d : HasDerivAt (energy (m^2)) (p / energy (m^2) p) p := by
    refine ((((hasDerivAt_id' p).fun_pow 2).const_add (m^2)).sqrt he.ne').congr_deriv ?_
    simp [energy]
    field_simp
  have d' : HasDerivAt (cost β μ m) (β * (p / energy (m^2) p)) p :=
    (d.sub_const μ).const_mul β
  refine ((((hasDerivAt_id' p).fun_pow 3).div_const (6*π^2)).fun_mul
    ((logPartition_derivative h).comp p d')).congr_deriv ?_
  simp only [grand, pressure, number, Function.comp_apply, Nat.cast_ofNat]
  ring

private theorem exp_bound (hβ : 0 < β) (μ m p : ℝ) :
    exp (-cost β μ m p) ≤ exp (β*μ) * exp (-β*p) := by
  rw [← exp_add, exp_le_exp, cost]
  linear_combination β * energy_ge_p m p

private theorem bounds (hβ : 0 < β) (h : Valid s (β*(m-μ))) :
    ∃ C : ℝ, 0 < C ∧ ∀ p : ℝ, occupation s (cost β μ m p) ≤ C * exp (-β*p) ∧
      0 ≤ logPartition s (cost β μ m p) ∧ logPartition s (cost β μ m p) ≤ C * exp (-β*p) := by
  cases s
  · have hx := (valid_boson _).mp h
    have hd : 0 < 1 - exp (-(β*(m-μ))) := by
      rw [sub_pos, exp_lt_one_iff]
      exact neg_lt_zero.mpr hx
    refine ⟨exp (β*μ) / (1 - exp (-(β*(m-μ)))), by positivity, fun p => ?_⟩
    let x := cost β μ m p
    have hv := radial_valid hβ h p
    have hn : 0 < occupation .boson x := (admissible hv).1
    have hd' : 1 - exp (-(β*(m-μ))) ≤ 1 - exp (-x) := by
      apply sub_le_sub_left
      apply exp_le_exp.mpr
      unfold x cost
      linear_combination β * energy_ge_mass m p
    have he : occupation .boson x = exp (-x) / (1 - exp (-x)) := by
      rw [occupation, sign, exp_neg]
      have hp : 0 < exp x - 1 := hv
      rw [show 1 - (exp x)⁻¹ = (exp x - 1) / exp x by field_simp]
      field_simp
    have bound : occupation .boson x ≤ exp (β*μ) / (1 - exp (-(β*(m-μ)))) * exp (-β*p) := by
      rw [he, div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (exp_bound hβ μ m p) hd hd'
    refine ⟨bound, ?_, le_trans ?_ bound⟩
    · simp only [logPartition, factor, sign, one_mul]
      exact log_nonneg (le_add_of_nonneg_right hn.le)
    · simp only [logPartition, factor, sign, one_mul]
      exact (log_le_sub_one_of_pos (add_pos zero_lt_one hn)).trans_eq (by ring)
  · refine ⟨exp (β*μ), exp_pos _, fun p => ?_⟩
    let x := cost β μ m p
    have hZ : logPartition .fermion x = log (1 + exp (-x)) := by
      rw [logPartition, factor_eq (valid_fermion x), occupation, sign, sub_neg_eq_add,
        neg_one_mul, ← log_inv, exp_neg]
      congr 1
      field_simp
    rw [show cost β μ m p = x from rfl, hZ]
    refine ⟨le_trans ?_ (exp_bound hβ μ m p), log_nonneg (le_add_of_nonneg_right
      (exp_pos _).le), le_trans ?_ (exp_bound hβ μ m p)⟩
    · change occupation .fermion x ≤ exp (-x)
      rw [occupation, sign, sub_neg_eq_add, exp_neg]
      simpa only [one_div] using one_div_le_one_div_of_le (exp_pos x)
        (le_add_of_nonneg_right zero_le_one)
    · exact (log_le_sub_one_of_pos (add_pos zero_lt_one (exp_pos _))).trans_eq (by ring)

private theorem continuous_cost (β μ m : ℝ) : Continuous (cost β μ m) := by
  unfold cost energy
  fun_prop

private theorem moments {C : ℝ} {f : ℝ → ℝ} (hβ : 0 < β) (hc : Continuous f)
    (h0 : ∀ p, 0 ≤ f p) (h : ∀ p, f p ≤ C * exp (-β*p)) (k : ℕ) :
    IntegrableOn (fun p => p^k / (2*π^2) * f p) (Ioi 0) := by
  have hi : IntegrableOn (fun p : ℝ => p^k * exp (-β*p)) (Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow
      (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1:ℝ) < (k:ℝ)) zero_lt_one hβ
  apply (hi.const_mul (C / (2 * π^2))).mono'
  · exact (show Continuous (fun p => p^k / (2*π^2) * f p) by fun_prop).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  change 0 < p at hp
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (h0 p))]
  exact (mul_le_mul_of_nonneg_left (h p) (show 0 ≤ p^k / (2*π^2) by positivity)).trans_eq
    (by ring)

/-- All radial integrals needed for the equation of state converge in
the normal phase. These bounds work also at zero mass for μ < 0. -/
theorem finite_densities (hβ : 0 < β) (h : Valid s (β*(m-μ))) :
    IntegrableOn (number s β μ m) (Ioi 0) ∧
    IntegrableOn (energyDensity s β μ m) (Ioi 0) ∧
    IntegrableOn (pressure s β μ m) (Ioi 0) ∧
    IntegrableOn (grand s β μ m) (Ioi 0) := by
  obtain ⟨C, _, hC⟩ := bounds hβ h
  have hv := radial_valid hβ h
  have hn : Continuous (fun p => occupation s (cost β μ m p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (response (hv p)).continuousAt.comp (continuous_cost β μ m).continuousAt
  have hl : Continuous (fun p => logPartition s (cost β μ m p)) :=
    continuous_iff_continuousAt.mpr fun p =>
      (logPartition_derivative (hv p)).continuousAt.comp (continuous_cost β μ m).continuousAt
  have hn0 (p) := (admissible (hv p)).1.le
  have hN : IntegrableOn (number s β μ m) (Ioi 0) :=
    moments hβ hn hn0 (fun p => (hC p).1) 2
  have hG : IntegrableOn (grand s β μ m) (Ioi 0) :=
    moments hβ hl (fun p => (hC p).2.1) (fun p => (hC p).2.2) 2
  have hn' : Continuous (number s β μ m) := by unfold number; exact (by fun_prop)
  have hc : Continuous (energy (m^2)) := by unfold energy; fun_prop
  have hnp (p) : 0 ≤ number s β μ m p := mul_nonneg (by positivity) (hn0 _)
  have hE : IntegrableOn (energyDensity s β μ m) (Ioi 0) := by
    have hu := (hN.const_mul |m|).add (moments hβ hn hn0 (fun p => (hC p).1) 3)
    refine hu.mono' (hc.mul hn').aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
    change 0 < p at hp
    have e : energy (m^2) p ≤ |m| + p := by
      rw [energy, sqrt_le_iff]
      exact ⟨by positivity, by nlinarith [sq_abs m, mul_nonneg (abs_nonneg m) hp.le]⟩
    have he : 0 ≤ energy (m^2) p := sqrt_nonneg _
    rw [Real.norm_eq_abs, energyDensity, abs_of_nonneg (mul_nonneg he (hnp p))]
    apply (mul_le_mul_of_nonneg_right e (hnp p)).trans_eq
    simp only [Pi.add_apply, number]
    ring
  refine ⟨hN, hE, ?_, hG⟩
  have hc' : ContinuousOn (pressure s β μ m) (Ioi 0) := by
    have ha : Continuous (fun p : ℝ => p^2) := by fun_prop
    have hb : Continuous (fun p : ℝ => 3*energy (m^2) p) := hc.const_mul 3
    have hne (p : ℝ) (hp : p ∈ Ioi (0:ℝ)) : 3*energy (m^2) p ≠ 0 :=
      (mul_pos (by norm_num) (lt_of_lt_of_le hp (energy_ge_p m p))).ne'
    exact (ha.continuousOn.div hb.continuousOn hne).mul hn'.continuousOn
  refine hE.mono' (hc'.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  change 0 < p at hp
  have he := hp.trans_le (energy_ge_p m p)
  rw [Real.norm_eq_abs, pressure, energyDensity, abs_of_nonneg (mul_nonneg (by positivity) (hnp p))]
  apply mul_le_mul_of_nonneg_right _ (hnp p)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [energy_sq (sq_nonneg m) p, sq_nonneg m, sq_nonneg p]

private theorem surface_limit (hβ : 0 < β) (h : Valid s (β*(m-μ))) :
    Tendsto (surface s β μ m) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := bounds hβ h
  have he := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp (tendsto_id.const_mul_atTop hβ)
  have hlim : Tendsto (fun p => p^3 / (6*π^2) * (C * exp (-β*p))) atTop (𝓝 0) := by
    convert he.const_mul (C / (6*π^2*β^3)) using 2
    · simp only [Function.comp_apply, id_eq, neg_mul]
      field_simp
    · ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with p hp
    exact mul_nonneg (by positivity) (hC p).2.1
  filter_upwards [eventually_ge_atTop (0:ℝ)] with p hp
  exact mul_le_mul_of_nonneg_left (hC p).2.2 (by positivity)

/-- The kinetic pressure equals T times the log partition sum per
volume. The proof controls the endpoints and convergence of both
integrals, without a cut-off. -/
theorem grand_pressure (hβ : 0 < β) (h : Valid s (β*(m-μ))) :
    (∫ p in Ioi 0, grand s β μ m p) = β * ∫ p in Ioi 0, pressure s β μ m p := by
  obtain ⟨_, _, hP, hG⟩ := finite_densities hβ h
  have hc : ContinuousAt (surface s β μ m) 0 := by
    refine ContinuousAt.fun_mul (by fun_prop)
      ((logPartition_derivative (radial_valid hβ h 0)).continuousAt.comp
        (continuous_cost β μ m).continuousAt)
  have e := integral_Ioi_of_hasDerivAt_of_tendsto hc.continuousWithinAt
    (fun p hp => surface_derivative (radial_valid hβ h p) hp)
    (hG.sub (hP.const_mul β)) (surface_limit hβ h)
  rw [integral_sub hG (hP.const_mul β), integral_const_mul] at e
  apply sub_eq_zero.mp
  simpa [surface] using e

/-- The integrated relativistic Euler relation s = β(ε + P − μn)
for one free quantum species. -/
theorem gas_euler (hβ : 0 < β) (h : Valid s (β*(m-μ))) :
    (∫ p in Ioi 0, entropyDensity s β μ m p) =
      β * ((∫ p in Ioi 0, energyDensity s β μ m p) +
        (∫ p in Ioi 0, pressure s β μ m p) - μ * ∫ p in Ioi 0, number s β μ m p) := by
  obtain ⟨hN, hE, _, hG⟩ := finite_densities hβ h
  have e : entropyDensity s β μ m = fun p =>
      β * (energyDensity s β μ m p - μ * number s β μ m p) + grand s β μ m p :=
    funext fun p => spectral_euler (radial_valid hβ h p)
  have hu : IntegrableOn (fun p => β * (energyDensity s β μ m p - μ * number s β μ m p))
      (Ioi 0) := (hE.sub (hN.const_mul μ)).const_mul β
  rw [e]
  simp only
  rw [integral_add hu hG, integral_const_mul, integral_sub hE (hN.const_mul μ),
    integral_const_mul, grand_pressure hβ h]
  ring

end

end PhyslibStatisticalMechanics.QuantumGas
