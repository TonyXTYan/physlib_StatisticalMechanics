/-
Copyright (c) 2026 Tony Yan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PhyslibStatisticalMechanics.Ensembles.GrandCanonical
import PhyslibStatisticalMechanics.Ensembles.Ising

/-!
# An interacting lattice gas and particle–hole symmetry

A site is vacant or singly occupied. Each bond with both ends occupied
contributes `-ε` to the energy. With `true` encoding both an occupied site
and an up spin, the state spaces coincide. On a regular lattice the change
of variables `nᵢ = (1 + σᵢ)/2` gives a uniform Ising field.

The comparison uses grand canonical probabilities, keeping the constant
energy shift in the partition sum. Exchanging particles and holes reflects
the chemical potential about `-d ε/2`, where the equilibrium filling is one half.
-/

namespace PhyslibStatisticalMechanics.LatticeGas

open Ising GrandCanonical Real

noncomputable section

variable {V E : Type*} [Fintype V] [Fintype E]

/-- The number at a site is zero or one. -/
def occupation (b : Bool) : ℕ := if b then 1 else 0

/-- Number of occupied sites. -/
def number (σ : V → Bool) : ℕ := ∑ i, occupation (σ i)

/-- Pair energy, with positive `ε` for attraction. The two endpoint maps
list each bond once, as in the Ising Hamiltonian. -/
def energy (l r : E → V) (ε : ℝ) (σ : V → Bool) : ℝ :=
  -ε * ∑ e, (occupation (σ (l e)) : ℝ) * occupation (σ (r e))

/-- Every site occurs `d` times among all bond endpoints, expressed by
summing arbitrary site observables over the endpoints. -/
def Regular (l r : E → V) (d : ℕ) : Prop :=
  ∀ f : V → ℝ, ∑ e, (f (l e) + f (r e)) = d * ∑ i, f i

/-- The periodic chain has degree two, counting both ends of a loop. -/
theorem regular_ring (n : ℕ) : Regular id (finRotate (n + 1)) 2 := by
  intro f
  rw [Finset.sum_add_distrib, Equiv.sum_comp]
  simp [two_mul]

/-- Coupling the gas to a reservoir produces this magnetic field. -/
def field (d : ℕ) (ε μ : ℝ) : ℝ := d * ε / 4 + μ / 2

/-- The microscopic change of variables. -/
theorem occupation_eq (b : Bool) : (occupation b : ℝ) = (1 + spin b) / 2 := by
  cases b <;> norm_num [occupation, spin]

/-- The total spin measures the excess of particles over holes. -/
theorem number_eq (σ : V → Bool) :
    (number σ : ℝ) = (Fintype.card V + magnetisation σ) / 2 := by
  simp only [number, Nat.cast_sum, occupation_eq, div_eq_mul_inv, ← Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    magnetisation]

variable {l r : E → V} {d : ℕ}

/-- **Lattice gas–Ising correspondence.** On a regular lattice the grand
canonical energy is the Ising energy plus a configuration-independent shift. -/
theorem energy_sub_mu_number (hd : Regular l r d) (ε μ : ℝ) (σ : V → Bool) :
    energy l r ε σ - μ * number σ =
      hamiltonian l r (ε / 4) (field d ε μ) σ -
        (ε * Fintype.card E / 4 + μ * Fintype.card V / 2) := by
  have pair (a b : Bool) : (occupation a : ℝ) * occupation b =
      (1 + (spin a + spin b) + spin a * spin b) / 4 := by
    rw [occupation_eq, occupation_eq]
    ring
  have hs := hd (fun i => spin (σ i))
  simp only [energy, pair, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, number_eq, hamiltonian,
    field, magnetisation] at hs ⊢
  rw [hs]
  ring

/-- The grand partition sum includes the Boltzmann factor of the energy shift. -/
theorem partitionSum_eq (hd : Regular l r d) (β ε μ : ℝ) :
    partitionSum (exponent (energy l r ε) number β μ) =
      exp (β * (ε * Fintype.card E / 4 + μ * Fintype.card V / 2)) *
        partitionSum (fun σ => β * hamiltonian l r (ε / 4) (field d ε μ) σ) := by
  rw [partitionSum, partitionSum, ← tsum_mul_left]
  refine tsum_congr fun σ => ?_
  rw [exponent, energy_sub_mu_number hd, ← exp_add]
  congr 1
  ring

/-- The normalised distributions agree configuration by configuration. -/
theorem probability_eq (hd : Regular l r d) (β ε μ : ℝ) (σ : V → Bool) :
    probability (energy l r ε) number β μ σ =
      gibbs (fun τ => β * hamiltonian l r (ε / 4) (field d ε μ) τ) σ := by
  rw [probability, gibbs, gibbs, partitionSum_eq hd, exponent, energy_sub_mu_number hd,
    mul_sub, neg_sub, sub_eq_add_neg, exp_add, mul_div_mul_left _ _ (exp_pos _).ne']

/-- Exchanging particles and holes replaces the particle count by its complement. -/
theorem number_flip (σ : V → Bool) :
    (number (flip V σ) : ℝ) = Fintype.card V - (number σ : ℝ) := by
  rw [number_eq, number_eq, magnetisation_flip]
  ring

variable [DecidableEq V]

/-- **Particle–hole symmetry.** On a regular lattice, reversing every occupation
and reflecting the chemical potential about `-d ε/2` leaves probabilities unchanged. -/
theorem probability_flip (hd : Regular l r d) (β ε μ : ℝ) (σ : V → Bool) :
    probability (energy l r ε) number β μ (flip V σ) =
      probability (energy l r ε) number β (-(d * ε) - μ) σ := by
  have hf : field d ε (-(d * ε) - μ) = -field d ε μ := by unfold field; ring
  rw [probability_eq hd, probability_eq hd, hf, gibbs, gibbs, hamiltonian_flip,
    partitionSum_neg_field]

/-- At reflected chemical potentials, the two mean particle numbers add up to
the total number of sites. This requires regularity but no limit in the lattice size. -/
theorem meanNumber_add_reflected (hd : Regular l r d) (β ε μ : ℝ) :
    meanNumber (energy l r ε) number β μ +
      meanNumber (energy l r ε) number β (-(d * ε) - μ) = Fintype.card V := by
  let p := probability (energy l r ε) number β (-(d * ε) - μ)
  have hp : IsProb p := isProb_probability (hasSum_fintype _).summable
  have hs : ∑ σ, p σ = 1 := by simpa [tsum_fintype] using hp.hasSum.tsum_eq
  unfold meanNumber FiniteGibbs.mean
  rw [← Equiv.sum_comp (flip V), ← Finset.sum_add_distrib]
  calc
    _ = ∑ σ, p σ * (Fintype.card V : ℝ) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp only [probability_flip hd, number_flip]
      unfold p
      ring
    _ = _ := by rw [← Finset.sum_mul, hs, one_mul]

/-- At the symmetry point a regular lattice gas has exactly half filling in
expectation, including when the number of sites is odd. -/
theorem meanNumber_half (hd : Regular l r d) (β ε : ℝ) :
    meanNumber (energy l r ε) number β (-(d * ε) / 2) = Fintype.card V / 2 := by
  have h := meanNumber_add_reflected hd β ε (-(d * ε) / 2)
  rw [show -(d * ε) - -(d * ε) / 2 = -(d * ε) / 2 by ring] at h
  linarith

/-- On a nonempty regular lattice at positive inverse temperature, the symmetry
point is the unique chemical potential that gives half filling. -/
theorem meanNumber_half_iff [Nonempty V] (hd : Regular l r d) {β : ℝ} (hβ : 0 < β)
    (ε μ : ℝ) :
    meanNumber (energy l r ε) number β μ = Fintype.card V / 2 ↔ μ = -(d * ε) / 2 := by
  have hN : ∃ σ τ : V → Bool, number σ ≠ number τ := by
    refine ⟨fun _ => false, fun _ => true, ?_⟩
    simpa [number, occupation] using (Fintype.card_ne_zero (α := V)).symm
  rw [← meanNumber_half hd β ε]
  exact (strictMono_meanNumber (energy l r ε) hN hβ).injective.eq_iff

/-- On a periodic chain the gas partition sum is therefore known explicitly
at every chemical potential, with the shift included. -/
theorem ring_partitionSum (n : ℕ) (β ε μ : ℝ) :
    partitionSum (exponent (energy id (finRotate (n + 1)) ε) number β μ) =
      exp (β * (ε * (n + 1 : ℕ) / 4 + μ * (n + 1 : ℕ) / 2)) *
        (root β (ε / 4) (field 2 ε μ) true ^ (n + 1) +
         root β (ε / 4) (field 2 ε μ) false ^ (n + 1)) := by
  rw [partitionSum_eq (regular_ring n), Fintype.card_fin, ← ringPartition_eq]
  rfl

-- Three sites with a nonzero attractive interaction.
example : meanNumber (energy id (finRotate 3) 1) number 1 (-1) = 3 / 2 := by
  simpa using meanNumber_half (regular_ring 2) 1 1

end

end PhyslibStatisticalMechanics.LatticeGas
