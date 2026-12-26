/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Thermodynamics.FreeEnergy

/-!
# One quantum oscillator and Planck's law

Take a single non-degenerate ladder of states `n : ℕ` with energy `E₀ + n ε`.
The spectrum and the canonical postulate are physical inputs. The geometric
series and its first moment give the partition function, probabilities and
mean energy of a Physlib canonical ensemble. The zero-point energy shifts
the mean energy but leaves the occupation probabilities unchanged.

For photons set `ε = h ν` and subtract the vacuum energy. The last result
uses the usual continuum mode density per volume and ordinary frequency,
including two polarisations. Counting cavity modes is a separate assumption.
-/

namespace PhyslibStatisticalMechanics.Photon

open MeasureTheory Real

noncomputable section

/-- A single oscillator of gap `ε` and ground-state energy `E₀`, counted once
at each occupation number. The harmonic oscillator has `E₀ = ε/2`. -/
def mode (E₀ ε : ℝ) : CanonicalEnsemble ℕ where
  energy n := E₀ + n * ε
  dof := 0
  energy_measurable := measurable_of_countable _
  μ := Measure.count

/-- The occupation numbers carry counting measure. -/
theorem discrete (E₀ ε : ℝ) : IsDiscrete (mode E₀ ε) := ⟨rfl, rfl⟩

variable (kB : BoltzmannConstant) {T : Temperature} (E₀ : ℝ) {ε : ℝ}

private theorem ratio_lt_one (hT : 0 < T.val) (hε : 0 < ε) :
    exp (-(T.β kB : ℝ) * ε) < 1 := by
  rw [exp_lt_one_iff, neg_mul]
  exact neg_neg_of_pos (mul_pos (T.beta_pos kB hT) hε)

private theorem weight_eq (T : Temperature) (ε : ℝ) (n : ℕ) :
    exp (-boltzmannExponent kB (mode E₀ ε) T n) =
      exp (-(T.β kB : ℝ) * E₀) * exp (-(T.β kB : ℝ) * ε) ^ n := by
  rw [← exp_nat_mul, ← exp_add]
  unfold boltzmannExponent mode
  dsimp
  congr 1
  ring

/-- Convergence and value of the canonical sum, including the ground-state factor. -/
theorem hasSum_weights (hT : 0 < T.val) (hε : 0 < ε) :
    HasSum (fun n => exp (-boltzmannExponent kB (mode E₀ ε) T n))
      (exp (-(T.β kB : ℝ) * E₀) / (1 - exp (-(T.β kB : ℝ) * ε))) := by
  simp only [weight_eq, div_eq_mul_inv]
  exact (hasSum_geometric_of_lt_one (exp_pos _).le (ratio_lt_one kB hT hε)).mul_left _

/-- The oscillator partition function as a closed geometric sum. -/
theorem partition_eq (hT : 0 < T.val) (hε : 0 < ε) :
    (mode E₀ ε).partitionFunction kB T =
      exp (-(T.β kB : ℝ) * E₀) / (1 - exp (-(T.β kB : ℝ) * ε)) := by
  rw [(discrete E₀ ε).partitionFunction_eq]
  exact (hasSum_weights kB E₀ hT hε).tsum_eq

/-- Positive temperature and gap suffice for normalisation of the infinite ladder. -/
theorem isProb (hT : 0 < T.val) (hε : 0 < ε) :
    IsProb ((mode E₀ ε).probability kB T) :=
  (discrete E₀ ε).isProb_probability (hasSum_weights kB E₀ hT hε).summable

/-- The geometric occupation law is independent of the ground-state energy. -/
theorem probability_eq (hT : 0 < T.val) (hε : 0 < ε) (n : ℕ) :
    (mode E₀ ε).probability kB T n =
      (1 - exp (-(T.β kB : ℝ) * ε)) * exp (-(T.β kB : ℝ) * ε) ^ n := by
  rw [(discrete E₀ ε).probability_eq_gibbs, gibbs, weight_eq, partitionSum,
    (hasSum_weights kB E₀ hT hε).tsum_eq, div_div_eq_mul_div]
  field_simp

/-- Planck occupation number. The first moment series converges, even with
arbitrarily large occupation numbers allowed. -/
theorem hasSum_occupation (hT : 0 < T.val) (hε : 0 < ε) :
    HasSum (fun n : ℕ => (mode E₀ ε).probability kB T n * n)
      (1 / (exp ((T.β kB : ℝ) * ε) - 1)) := by
  let q := exp (-(T.β kB : ℝ) * ε)
  have hq : q < 1 := ratio_lt_one kB hT hε
  have hpos : 0 < q := exp_pos _
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_pos hpos]
  have hs := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).mul_left (1 - q)
  have he : exp ((T.β kB : ℝ) * ε) = q⁻¹ := by
    simp [q, neg_mul, exp_neg]
  have hd : 0 < 1 - q := sub_pos.mpr hq
  have he' : 0 < q⁻¹ - 1 := sub_pos.mpr (one_lt_inv₀ hpos |>.mpr hq)
  rw [he]
  convert hs using 1
  · funext n
    rw [probability_eq kB E₀ hT hε]
    dsimp [q]
    ring
  · field_simp

/-- The energy series converges to the ground energy plus the thermal contribution. -/
theorem hasSum_energy (hT : 0 < T.val) (hε : 0 < ε) :
    HasSum (fun n => (mode E₀ ε).probability kB T n * (mode E₀ ε).energy n)
      (E₀ + ε / (exp ((T.β kB : ℝ) * ε) - 1)) := by
  have hs := ((isProb kB E₀ hT hε).hasSum.mul_right E₀).add
    ((hasSum_occupation kB E₀ hT hε).mul_right ε)
  convert hs using 1
  · funext n
    change _ * (E₀ + n * ε) = _
    ring
  · ring

/-- The oscillator equilibrium is the unique free energy minimiser among
all trial laws with finite mean energy. The geometric series discharges both
summability requirements for the equilibrium distribution. -/
theorem freeEnergy_minimum (hT : 0 < T.val) (hε : 0 < ε)
    {q : ℕ → ℝ} (hq : IsProb q) (hqE : Summable fun n => q n * (mode E₀ ε).energy n) :
    let F := freeEnergy kB T (mode E₀ ε).energy
    let p := (mode E₀ ε).probability kB T
    F p ≤ F q ∧ (F q = F p ↔ q = p) := by
  have d := discrete E₀ ε
  have hz := (hasSum_weights kB E₀ hT hε).summable
  have he := (hasSum_energy kB E₀ hT hε).summable
  dsimp only
  rw [d.freeEnergy_probability hT hz he]
  exact ⟨d.helmholtzFreeEnergy_le hT hz hq hqE, fun e =>
    d.eq_probability_of_freeEnergy_le hT hz hq hqE e.le,
    fun e => e.symm ▸ d.freeEnergy_probability hT hz he⟩

/-- The mean energy includes the chosen ground-state energy. -/
theorem meanEnergy_eq (hT : 0 < T.val) (hε : 0 < ε) :
    (mode E₀ ε).meanEnergy kB T = E₀ + ε / (exp ((T.β kB : ℝ) * ε) - 1) := by
  rw [(discrete E₀ ε).meanEnergy_eq]
  exact (hasSum_energy kB E₀ hT hε).tsum_eq

/-- Planck's mean thermal energy in a single photon mode of ordinary frequency
`ν`. Energies are measured from the vacuum. -/
theorem planck (hT : 0 < T.val) {h ν : ℝ} (hh : 0 < h) (hν : 0 < ν) :
    (mode 0 (h * ν)).meanEnergy kB T =
      h * ν / (exp (h * ν / (kB * (T : ℝ))) - 1) := by
  rw [meanEnergy_eq kB 0 hT (mul_pos hh hν), zero_add, T.β_toReal,
    one_div, inv_mul_eq_div]

/-- Planck's spectral energy density per unit ordinary frequency, assuming
the free-space mode density `8πν²/c³` for two polarisations. -/
theorem planck_spectrum (hT : 0 < T.val) {h ν c : ℝ}
    (hh : 0 < h) (hν : 0 < ν) (hc : 0 < c) :
    (8 * π * ν ^ 2 / c ^ 3) * (mode 0 (h * ν)).meanEnergy kB T =
      (8 * π * h * ν ^ 3 / c ^ 3) / (exp (h * ν / (kB * (T : ℝ))) - 1) := by
  rw [planck kB hT hh hν, ← mul_div_assoc]
  congr 1
  field_simp

example : IsProb ((mode (1/2) 1).probability 1 ⟨1⟩) :=
  isProb 1 _ (by exact zero_lt_one) zero_lt_one

end

end PhyslibStatisticalMechanics.Photon
