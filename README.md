# physlib_StatisticalMechanics

Lean 4 proofs of statistical mechanics and thermodynamics, from counting microstates to
thermal equilibrium, fluctuations and irreversible processes.

**Read the proofs** on the [documentation website](https://tonyxtyan.github.io/physlib_StatisticalMechanics/)
or in the [plain-text reference](docs/README.md). Both give the statements with their hypotheses.
The [worked examples](scripts/CheckExamples.lean) include a two-level system in a heat bath
and a three-state current that persists in a stationary distribution.

The library uses [Physlib](https://github.com/TonyXTYan/physlib)'s canonical ensemble, temperature
and Boltzmann constant. Physlib already gives the finite-state sums, the identity `F = U − TS`
and the heat capacity in terms of energy fluctuations. We use `β = 1/(k_B T)` and natural logarithms.

## From microstates to equilibrium

For an Einstein solid, counting states gives an entropy. Its slope determines the temperature.
Coupling a small system to a growing solid then gives the canonical distribution at that same
temperature. For example, take levels 0 and 1, a bath with `L + 1` modes and a total of `L` quanta.
The limiting inverse temperature is `log 2`, and the probability of the excited level tends to ⅓.

In the tables, the file names are relative to `PhyslibStatisticalMechanics/`. The middle column
lists selected declarations, with the namespace omitted where it is clear.

| Result | Lean | Conditions |
|---|---|---|
| **Counting and entropy.** For `n + 1` modes and `q` quanta there are `choose(n + q, q)` states. In units of the Boltzmann constant, entropy is the log of this count. The finite difference and bulk limit are explicit. | `multiplicity_eq`, `entropy_uniform`, `entropy_difference`, `entropy_limit` (`Ensembles/Counting`) | Uniform shell of distinguishable modes with one common energy quantum. The limit scales to `nL + 1` modes and `qL` quanta for positive integers `n, q`. |
| **Temperature and the zeroth law.** The entropy slope is `1/T`. Equal temperatures characterise the unique entropy maximum. Equilibrium is transitive. A small transfer from hotter to colder has positive entropy slope. | `hasDerivAt_entropy`, `existsUnique_equilibrium`, `inEquilibrium_iff_temperature`, `zeroth_law`, `transfer_deriv_pos` (`Thermodynamics/Contact`) | Smooth bulk entropy extended to positive real mode and energy densities. Two bodies exchange only heat at fixed total energy. The maximum is over positive splits. |
| **Reservoir derivation.** The marginal of the uniform joint shell converges state by state to Physlib's canonical probabilities. The Boltzmann factor follows from a ratio of multiplicities. | `mem_jointShell`, `eventually_isProb_marginal`, `relativeCount_limit`, `marginal_limit_canonical` (`Ensembles/Reservoir`) | Fixed finite system, non-negative integer energies, additive energy and the same scaling and quantum as above. A probability law requires an accessible state, guaranteed eventually for a nonempty system. |

## Entropy and free energy on counted states

| Result | Lean | Conditions |
|---|---|---|
| **Gibbs' inequality.** For `Z = ∑ exp(−X)`, entropy satisfies `−∑ q log q ≤ ⟨X⟩_q + log Z`. Only Gibbs weights reach equality. Finiteness of the entropy follows. | `entropy_le_mean_add_log`, `eq_gibbs_of_mean_add_log_le`, `summable_entropy` (`Ensembles/MaximumEntropy`) | Probability law with finite mean of `X` and finite partition sum. |
| **Maximum entropy.** Gibbs weights maximise entropy uniquely over laws with at most the Gibbs mean of `X`. | `entropy_gibbs`, `entropy_le_gibbs`, `eq_gibbs_of_entropy_ge` (`Ensembles/MaximumEntropy`) | Finite partition sum and finite means. |
| **Canonical ensemble.** Physlib's partition function, probabilities and mean energy are the corresponding sums. Thermodynamic entropy is `−k_B ∑ p log p`. The canonical law maximises entropy uniquely at its mean energy. | `IsDiscrete.partitionFunction_eq`, `IsDiscrete.probability_eq_gibbs`, `IsDiscrete.meanEnergy_eq`, `IsDiscrete.thermodynamicEntropy_eq`, `IsDiscrete.entropy_le`, `IsDiscrete.eq_probability_of_entropy_ge` (`Ensembles/Canonical`) | Finitely or countably many states counted once, with measurable singletons. The maximum needs a finite partition sum and finite mean energies. |
| **Lowest free energy.** `−k_B T log Z ≤ ⟨E⟩_q − T S(q)`. Equality identifies the canonical law. | `IsDiscrete.freeEnergy_probability`, `IsDiscrete.helmholtzFreeEnergy_le`, `IsDiscrete.eq_probability_of_freeEnergy_le` (`Thermodynamics/FreeEnergy`) | Positive temperature, finite partition sum and finite trial mean energy. Attainment requires a finite equilibrium mean too. |

## Response, particle exchange and speeds

| Result | Lean | Conditions |
|---|---|---|
| **Fluctuations and response.** For a field coupled to `B`, the derivative of a fixed observable's mean is its covariance with `B`. Linear coupling gives `(log Z)″ = Var(B)`. A unique positive β gives the target energy exactly between the ground energy and the uniform mean, excluding both endpoints. | `hasDerivAt_mean`, `hasDerivAt_deriv_log_partitionSum`, `existsUnique_pos_meanEnergy_iff` (`Ensembles/Response`) | Finite nonempty state space. The reduced energy has derivative `−B`. The temperature result requires a nonconstant energy spectrum. |
| **Grand canonical ensemble.** The grand potential bounds `⟨E⟩ − μ⟨N⟩ − TS` from below. Only the grand canonical law can reach it. Also `∂Ω/∂μ = −⟨N⟩` and `∂⟨N⟩/∂μ = β Var(N)`. | `trialPotential_eq_iff`, `trialPotential_probability`, `hasDerivAt_potential`, `hasDerivAt_meanNumber`, `strictMono_meanNumber` (`Ensembles/GrandCanonical`) | Positive β and finite grand partition sum. The bound needs finite trial means of energy and particle count, attainment needs both equilibrium means. Derivatives use finite state spaces. Strict increase needs varying particle counts. |
| **Maxwell speeds and equipartition.** Radial integration gives a normalised speed density proportional to `v^(d−1) exp(−a v²)` and total mean kinetic energy `d k_B T / 2`. | `speed_average`, `speedDensity_integral`, `mean_square_speed`, `velocity_equipartition` (`Ensembles/Maxwell`) | Continuous velocity space of positive finite dimension with translation-invariant volume. Assume the canonical velocity weight with `a = m/(2 k_B T)`, positive mass and temperature. Averages require integrable observables. |

## Dynamics and large systems

| Result | Lean | Conditions |
|---|---|---|
| **Markov chains.** Detailed balance implies stationarity. A common part in all rows gives geometric convergence and uniqueness. Metropolis sampling converges to the Gibbs law. | `stationary_of_detailedBalance`, `distance_iterate_le`, `tendsto_stationary`, `stationary_unique`, `tendsto_metropolis_gibbs` (`Dynamics/Markov`) | Finite chain. Convergence to a stationary law uses a common probability component of strictly positive weight. For Metropolis we prove this from a symmetric, everywhere positive proposal. |
| **Local equivalence.** In the uniform shell with `k` occupied sites out of `n`, a fixed pattern of `a` occupied and `b` empty sites has limiting probability `p^a (1−p)^b`. | `wordProbability_event`, `wordProbability_eq`, `local_equivalence`, `canonical_limit` (`Ensembles/Equivalence`) | Labelled binary sites with `k/n → p`, including 0 and 1. Only fixed patterns are tested. With unit gap and positive β the canonical density is below ½. |
| **First-order transition.** Reduced pressure converges uniformly to the absolute value of the field. At zero field the limiting pressure has no derivative and susceptibility diverges. Either sign of the field selects its corresponding phase. | `pressure_uniform`, `first_order_transition`, `susceptibility_diverges`, `positive_phase`, `negative_phase` (`Thermodynamics/TwoPhase`) | Exactly two allowed configurations with reduced energies `±nh`. All spins must align. This constraint excludes domain walls. |
| **Irreversibility.** The forward/reverse log ratio obeys integral and detailed fluctuation relations. At stationarity its mean is positive precisely when detailed balance fails. Relative entropy decreases under reversible evolution. | `integral_fluctuation`, `detailed_fluctuation`, `production_pos_iff_not_detailedBalance`, `relativeEntropy_step_le` (`Dynamics/Fluctuation`) | Finite path laws with identical support. The detailed relation uses an involution. The entropy decrease uses positive initial and reversible weights. |
| **Sudden energy changes.** Jarzynski's equality holds. Mean work done on the system exceeds the free energy change strictly if two levels shift differently. | `jarzynski_quench`, `meanProduction_quench`, `quench_work_ge`, `quench_work_gt` (`Dynamics/Fluctuation`) | Finite nonempty system, canonical initial law and fixed states during the switch. Energies are in units of `k_B T` at a common positive temperature. |

### Physical interpretation

The equilibrium calculations specify which law to use or which entropy to maximise.
A microscopic mechanism for reaching a uniform shell remains a physical assumption.
The Markov convergence results apply to the stated transition rules. Interpreting a
path likelihood ratio as thermodynamic entropy production also requires a model of
the reverse experiment. A sudden switch leaves the system's Shannon entropy unchanged.
Its mean log ratio measures dissipated work relative to the new equilibrium.

## Use it in your project

The library is built with Lean `v4.36.0` and Mathlib `v4.36.0`, so your `lean-toolchain` file has to say
`leanprover/lean4:v4.36.0`. Add this to your `lakefile.toml`:

```toml
[[require]]
name = "PhyslibStatisticalMechanics"
git = "https://github.com/TonyXTYan/physlib_StatisticalMechanics"
rev = "main"  # better: a commit, so that your build does not change
```

Fetch it, with a prebuilt Mathlib (the rest is compiled on your machine):

```
lake update PhyslibStatisticalMechanics
lake exe cache get
```

Then import one file, or everything with `import PhyslibStatisticalMechanics`:

```lean
import PhyslibStatisticalMechanics.Thermodynamics.FreeEnergy

-- the canonical ensemble has the lowest free energy at its temperature
#check @PhyslibStatisticalMechanics.IsDiscrete.helmholtzFreeEnergy_le
```

It builds on the Physlib fork at commit `9e41c32`, which Lake fetches.

## Related libraries

These libraries share one Physlib commit and one version of Lean and Mathlib, so they can be used together:

- [physlib_ColdAtoms](https://github.com/TonyXTYan/physlib_ColdAtoms): trapped gases, condensates and
  collisions of cold atoms. The ideal Bose gas, its grand canonical weights and its condensation are there.
- [physlib_QuantumMechanics](https://github.com/TonyXTYan/physlib_QuantumMechanics): general quantum
  mechanics, from square wells and spin to Bragg pulses and Bell tests. Thermal states of many particles are
  there.
- [physlib_QuantumOptics](https://github.com/TonyXTYan/physlib_QuantumOptics): mode overlap, two-photon
  interference, squeezed light and frequency combs.
- [physlib_Relativity](https://github.com/TonyXTYan/physlib_Relativity): special relativity and light and
  orbits around a Schwarzschild black hole.

An overview of the libraries is at [tonyxtyan.github.io/lean](https://tonyxtyan.github.io/lean/).

## Building

```
lake exe cache get
lake build
lake env lean scripts/CheckAxioms.lean
lake env lean scripts/CheckExamples.lean
```

Every push and pull request runs the build, the examples and the axiom audit. The audit checks every
declaration in the library and permits only `propext`, `Classical.choice` and `Quot.sound`.

After changing a statement or docstring, run `lake env lean --run scripts/AgentDocs.lean` and commit
`docs/`. The build fails if the reference is out of date. The website is rebuilt when `main` changes.

Notes for agents who change this library: [AGENTS.md](AGENTS.md). Settled decisions: `.ai/memory/results/`.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
