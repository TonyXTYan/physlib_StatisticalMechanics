# physlib_StatisticalMechanics

Lean 4 proofs of statistical mechanics and thermodynamics, from counting microstates to
thermal equilibrium, transport, fluctuations and irreversible processes.

**Read the proofs** in the [plain-text reference](docs/README.md), including every statement
and its hypotheses. The [worked examples](scripts/CheckExamples.lean) include a two-level
Otto engine, two samplers for the same interacting spins and a stationary current.

The [documentation website](https://tonyxtyan.github.io/physlib_StatisticalMechanics/) is generated
from the same library by GitHub Actions on changes to the main branch.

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

## Gases, radiation and thermodynamic potentials

| Result | Lean | Conditions |
|---|---|---|
| **Classical ideal gas.** The phase-space integral gives the partition function. Differentiating the free energy yields `PV = Nk_B T` and entropy. Internal energy is `3Nk_B T/2`. The entropy per particle has the Sackur–Tetrode limit. | `IdealGas.partition_eq`, `pressure_mul_volume`, `internalEnergy_eq`, `entropy_per_particle_limit` (`Ensembles/IdealGas`) | Classical monatomic gas in a three-dimensional cube. Divide by `N!` and use a phase-space cell of volume `h³` per particle. Mass, cell scale, volume and temperature are positive. The limit holds at fixed temperature and volume per particle. |
| **Quantum occupations.** A single orbital has geometric Bose or Bernoulli Fermi statistics. Its mean is 1/(exp x ∓ 1), its variance is m(1 ± m) for mean m, and both means approach the classical weight in relative terms. At zero chemical potential the Bose mode gives the photon energy and the Rayleigh–Jeans limit. | `bose_grand_summable_iff`, `bose_mean`, `fermi_mean`, `bose_variance`, `fermi_variance`, `photon_energy`, `tendsto_rayleighJeans` (`Ensembles/QuantumModes`) | Single spin-resolved orbital with additive energy, x = β(ε − μ). Bosons allow any natural occupation and require μ < ε at positive β. Fermions allow zero or one particle at any chemical potential. |
| **Radiation.** A single oscillator has geometric occupations independent of the energy zero. Its equilibrium law uniquely minimises free energy over trial laws of finite mean energy. The mean excitation energy gives Planck's law. | `Photon.probability_eq`, `hasSum_occupation`, `Photon.meanEnergy_eq`, `freeEnergy_minimum`, `planck_spectrum` (`Ensembles/Photon`) | One non-degenerate ladder with positive gap and temperature. For light use `hν` above the vacuum and assume a continuum mode density of `8πν²/c³` per volume and ordinary frequency, counting both polarisations. |
| **Potentials.** A supporting tangent gives the Legendre minimum. The transforms give the differentials of Helmholtz energy, enthalpy and Gibbs energy. Mixed partials give all four Maxwell relations. | `minimum_of_convex`, `differentials`, `maxwell_internal`, `maxwell_enthalpy`, `maxwell_helmholtz`, `maxwell_gibbs` (`Thermodynamics/Potentials`) | The minimum uses convexity and a matching slope. For a reversible path at fixed composition assume `dU = T dS − P dV`. Maxwell relations require a twice continuously differentiable potential in its natural variables. |
| **Van der Waals coexistence.** The critical point has `v = 3b`, `T = 8a/(27b)` and `P = a/(27b²)`. The critical isotherm crosses its tangent cubically. Maxwell's equal areas give equal endpoint potentials. An explicit subcritical pair has two mechanically stable volumes. | `critical_iff`, `critical_pressure`, `critical_crossing`, `maxwell_iff`, `coexistence_example` (`Thermodynamics/VanDerWaals`) | Assume the equation of state with positive attraction and excluded volume, `v > b`, and temperature in energy units. Coexistence requires equal pressure and negative slope at both endpoints. The example gives one explicit pair. |
| **Coexistence curve.** A pair of distinct stable volumes at equal pressure and chemical potential exists precisely below the critical temperature. The ratio of their free volumes determines both volumes, temperature and pressure explicitly. | `maxwell_stability`, `coexist_iff_ratio`, `coexistence_of_ratio`, `saturation_critical`, `coexistence_iff_subcritical`, `Coexist.minimum`, `coexistence_unique` (`Thermodynamics/Coexistence`) | Positive a, b and T. The ratio (g − b)/(l − b) exceeds one. At fixed temperature the saturation pressure and both volumes are unique. The two minima refer to the homogeneous potential before convexification. |

## Heat engines and the second law

Heat into a working body and work out of it count as positive. Temperature is in energy units
and entropy in units of the Boltzmann constant. Microscopic detailed balance is compatible
with irreversible heat transfer when the initial law differs from equilibrium.

| Result | Lean | Conditions |
|---|---|---|
| **Clausius inequality.** During one bath contact, entropy gain minus `Q/T` equals a non-negative mean log ratio. Summing local bounds over a cycle gives `∑ Qᵢ/Tᵢ ≤ 0`. | `entropy_balance`, `clausius_step`, `clausius_itinerary` (`Thermodynamics/SecondLaw`) | Finite state space, positive initial probabilities, fixed levels, positive bath temperature and detailed balance with Boltzmann weights. The cycle theorem takes the local bounds as input. |
| **Carnot and Otto.** The Carnot efficiency deficit is proportional to entropy production. A finite Otto engine gives efficiency `1 − 1/r` and strictly positive work below the Carnot limit. | `efficiency_gap`, `carnot`, `refrigerator`, `two_contact_engine`, `otto` (`Thermodynamics/SecondLaw`) | Two positive bath temperatures with `Tc < Th`, cyclic energy balance and Clausius inequality. The microscopic bound uses two detailed-balance contacts and probability-preserving level changes. The Otto example assumes complete thermalisation, a nonconstant spectrum and uniform rescaling by `1 < r < Th/Tc`. |

## Interactions, sampling and concentration

| Result | Lean | Conditions |
|---|---|---|
| **Finite Ising susceptibility.** At zero field the mean magnetisation vanishes. The derivative of the mean with respect to field is β times the second moment of total magnetisation. | `mean_zero_field`, `susceptibility_zero_field` (`Ensembles/Ising`) | Any finite bond system with uniform field. Divide the response by the site count for susceptibility per spin. The zero mean concerns the equilibrium law, even when an observed trajectory stays in one phase. |
| **Ising chain.** The full configuration sum is the trace of the transfer matrix power. Both roots give the exact finite answer. The logarithm of the dominant root gives the limiting reduced pressure per spin, differentiable even at zero field. | `ringPartition_eq_trace`, `ringPartition_eq`, `Ising.pressure_limit`, `differentiable_pressure` (`Ensembles/Ising`) | Nonempty one-dimensional periodic chain, uniform field and coupling, finite β. Count a bond from each site to its successor. |
| **Lattice gas.** For pair energy `−ε nᵢ nⱼ`, the grand canonical law equals the Ising law at `J = ε/4` and field `dε/4 + μ/2`. Particle–hole symmetry fixes half filling at `μ = −dε/2`. | `energy_sub_mu_number`, `LatticeGas.probability_eq`, `probability_flip`, `meanNumber_half_iff` (`Ensembles/LatticeGas`) | Binary occupations on a finite regular lattice of degree d. Uniqueness of the half-filling chemical potential needs nonempty sites and positive β. |
| **Sampling uncertainty.** The variance of an average of n observations equals the sum of n diagonal variances and twice the lag covariances weighted by n − lag, divided by n². For uncorrelated readings it falls as 1/n. Repeating one reading gives no reduction. | `variance_average`, `uncorrelated`, `repeated` (`Dynamics/Sampling`) | Probability on a finite trajectory space, n positive and covariance depending only on lag inside the window. The identity uses population covariances. It gives no error guarantee for an estimate from one chain. |
| **Local updates.** Both heat bath and single-site Metropolis updates converge in law to the same Gibbs distribution from any initial law. A positive power of the transition matrix suffices for convergence at all times. | `tendsto_of_block_pos`, `tendsto_heatBath_gibbs`, `tendsto_site_metropolis_gibbs` (`Dynamics/LocalUpdates`) | Finite nonempty product of finite nonempty site spaces, finite reduced energies and uniform random site selection. The concrete Metropolis proposal redraws a value uniformly, including the current one. No mixing time uniform in system size is claimed. |
| **Large deviations.** Binary relative entropy bounds the tails exponentially and gives the exact log probability per site of a shell at fixed rational density in the limit. Restricting the mixture to typical shells preserves every fixed pattern probability in the limit. | `shell_tail_le`, `log_shellMass_limit`, `sum_shellMass_wordProbability`, `tendsto_typicalWord` (`Ensembles/Concentration`) | Independent binary sites with interior occupation probability p. Exact shells scale occupied and empty counts in a fixed positive integer ratio. Typical intervals have interior endpoints strictly bracketing p. |

## Transport and molecular motion

A shared example is a walker that moves one spacing a to the left or right every Δt.
Its mean square displacement grows as 2Dt with D = a²/(2Δt). The same D enters
the discrete heat equation for expected observables. In a weak field the drift
response is D/(k_B T) when the forward and backward steps obey local detailed balance.

| Result | Lean | Conditions |
|---|---|---|
| **Heat conduction.** An insulated network conserves energy. Entropy production is non-negative and vanishes precisely when every conducting edge has equal endpoint temperatures. A forward Euler step preserves energy, bounds temperatures and cannot lower entropy under the step limit. | `conservative`, `production_zero_iff`, `energy_deriv`, `entropy_deriv`, `step_energy`, `step_bounds`, `step_entropy` (`Dynamics/HeatConduction`) | Symmetric non-negative Fourier conductances, constant positive heat capacities and positive absolute temperatures. For the step bounds and entropy require Δt ≥ 0 and Δt ∑ⱼ Gᵢⱼ ≤ Cᵢ at each cell. Time derivatives assume the heat equation at the point of interest. |
| **Diffusion.** Exact walk moments, the discrete heat equation and the Einstein relation for linear mobility. | `walk_mean`, `walk_variance`, `heat_equation`, `mean_square_displacement`, `balance_iff`, `einstein` (`Dynamics/Diffusion`) | Independent line jumps of fixed length at fixed positive time intervals. The heat equation uses equal jump probabilities. For the force response assume a forward/backward ratio exp(Fa/(k_B T)) at positive temperature. |
| **Kinetic pressure and collisions.** Wall impulse and frequency give the pressure contribution of one particle. The Maxwell average gives P = n k_B T. The mean free path is 1/(nσ) for fixed targets and 1/(√2 nσ) for identical moving particles. | `wall_momentum`, `average_wall`, `maxwell_pressure`, `swept_volume`, `survival_limit`, `fixed_path`, `moving_path` (`Dynamics/KineticTheory`) | Elastic walls, positive dimension, n the number density. Collision rates use the dilute swept-volume model with constant cross section σ. Fixed targets use independent short trials. Moving particles use a Maxwell relative-speed law with half the single-particle Gaussian parameter. |

## Magnetism, quantum gases and thermal radiation

| Result | Lean | Conditions |
|---|---|---|
| **Magnetism.** The single-spin moment is μ tanh(βμB), with slope βμ² at zero field. The zero-field Weiss equation has only the zero solution for k ≤ 1 and exactly two additional opposite solutions for k > 1. The reduced response is 1/(1−k) for k < 1. | `moment_eq`, `curie`, `weiss_threshold`, `ordered`, `curie_weiss` (`Ensembles/Magnetism`) | Two magnetic orientations. The Weiss closure replaces neighbours by their mean, with k = βzJ for z identical neighbours. The classification concerns self-consistent solutions. The finite Ising Gibbs mean still vanishes at zero field. |
| **Ideal Fermi gas.** Counting states gives a density proportional to √E and the Fermi energy at fixed number density n. At zero temperature U/V = 3nE_F/5 and P = 2nE_F/5. The number and energy integrals approach their filled-state values as temperature tends to zero. | `count_deriv`, `count_fermiEnergy`, `energy_density`, `degeneracy_pressure`, `number_limit`, `energy_limit` (`Ensembles/FermiGas`) | Three-dimensional continuum, dispersion p²/(2m) and g/h³ states per phase-space volume including degeneracy. The pressure derivative fixes particle number. The low-temperature limits fix positive chemical potential. |
| **Solid heat capacity.** Both Einstein and Debye models approach 3 k_B per atom at high temperature. At low temperature the Einstein contribution freezes out exponentially and the Debye capacity is asymptotic to (12π⁴/5) k_B (T/θ)³. | `capacity_derivative`, `mode_frozen_ratio`, `einstein_classical`, `debye_modes`, `debye_low`, `debye_classical` (`Ensembles/SolidHeat`) | Independent harmonic modes of fixed frequency at constant volume. Three equal gaps per atom for Einstein. Debye uses density 9u² on fractional frequencies from zero to one, with cut-off temperature θ. |
| **Blackbody radiation.** Integrating the Planck spectrum gives the Stefan–Boltzmann coefficient 2π⁵ k_B⁴/(15 h³ c²). The frequency and wavelength shapes each have a unique maximum. The wavelength peak varies as 1/T. Pressure is a third of the energy density. | `planck_integral`, `stefan_boltzmann`, `wien_peak`, `wien_displacement`, `Radiation.pressure`, `Radiation.entropy_density` (`Ensembles/Radiation`) | Positive absolute temperature, ordinary frequency, continuum mode count including two polarisations and isotropic directions. The entropy density uses the zero-chemical-potential Euler relation. |

## Reactions and sampling errors

| Result | Lean | Conditions |
|---|---|---|
| **Chemical equilibrium.** Differentiating the ideal Helmholtz energy along one reaction gives mass action. An interior equilibrium minimises the free energy strictly against any distinct positive composition on the reaction line. The van 't Hoff equation gives the temperature derivative of log K. | `free_deriv`, `mass_action`, `quotient_of_min`, `Chemical.strict_minimum`, `isomerisation`, `van_t_Hoff`, `ratio_law` (`Thermodynamics/Chemical`) | Integer stoichiometry, positive dimensionless activities, ideal mixing at fixed volume. Use matching standard states for K and the reaction free energy G. At fixed pressure for standard Gibbs energy, H = G − TG′ is reaction enthalpy. The integrated formula takes constant enthalpy and entropy differences. |
| **Monte Carlo error.** A common part in the transition rows gives an L² contraction and geometric autocovariance bound. The variance of the mean of n stationary readings is at most (2−δ) Var(f)/(nδ). Chebyshev then bounds the probability of a specified error. | `gap_of_common`, `metropolis_gap`, `block_gap`, `lag_bound`, `variance_bound`, `stationary_error`, `mixing_bias` (`Dynamics/MonteCarlo`) | Finite chain with stationary law p. Each row dominates δp for 0 < δ ≤ 1, possibly after grouping steps. The variance bound also accepts a direct L² contraction. The probability result uses stationary pair laws. The separate transient bound concerns a single reading. |

For a fresh independent draw at every step, δ = 1 recovers Var(f)/n. For a slowly
mixing chain the bound can be much larger. The contraction and population variance
are inputs to the error bound. Estimates of either from a single run carry their
own uncertainty.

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
`docs/`. The build fails if the reference is out of date. The website workflow runs on relevant changes to `main`.

Notes for agents who change this library: [AGENTS.md](AGENTS.md). Settled decisions: `.ai/memory/results/`.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
