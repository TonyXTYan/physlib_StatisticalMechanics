# physlib_StatisticalMechanics

Lean 4 proofs of statistical mechanics and thermodynamics, from counting microstates to
thermal equilibrium, transport, fluctuations, quantum states, free fields and gravitating matter.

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
| **Energy shells.** Gibbs weights cancel at fixed energy. The total variance is the average conditional variance plus the variance of the conditional means. | `conditional_mean`, `variance_mixture`, `within_le_total` (`Ensembles/EnergyShell`) | Finite states, nonempty shell. The mixture identity assumes the marginal is the weighted sum of the conditional laws. |
| **Work from a record.** Extracted work in thermal units is at most the information gained in nats. A repeated reading adds nothing once the original is known. | `work_le_information`, `information_chain`, `no_gain` (`Ensembles/Feedback`) | Finite Gibbs start, fixed energies, nondisturbing observations and a permutation for each complete record. Excludes apparatus costs. |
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
| **Clipped jumps.** Capping the two directions at the same probability can change the stationary law. Capping jumps of 1/5 and 2/5 at 3/10 changes the equilibrium mass of the second state from 1/3 to 2/5. | `clipped_current`, `preserves_iff`, `stationary_mass_iff`, `common_cap_counterexample` (`Dynamics/ClippedJumps`) | Two states, per-step probabilities and non-negative capacities. Rejections stay put. With initially balanced nonzero flow, the two directions must retain the same fraction to preserve balance. |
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
| **Single-mode radiance.** PhyslibAlpha's oscillator is the zero-ground-energy ladder above. Its partition sum is (1 − exp(−βhν))⁻¹. The Gibbs law uniquely minimises free energy and its mean energy times 2ν²/c² gives Planck spectral radiance. | `PhotonMode.oscillator_eq_mode`, `partitionFunction_eq`, `admissible`, `minimum`, `spectralRadiance_eq_sum` (`Ensembles/PhotonMode`) | Ordinary frequency ν > 0, T > 0, one state per occupation number, spacing hν = ℏω and finite mean energy for trial laws. Physlib supplies the radiance factor. |
| **Potentials.** A supporting tangent gives the Legendre minimum. The transforms give the differentials of Helmholtz energy, enthalpy and Gibbs energy. Mixed partials give all four Maxwell relations. | `minimum_of_convex`, `differentials`, `maxwell_internal`, `maxwell_enthalpy`, `maxwell_helmholtz`, `maxwell_gibbs` (`Thermodynamics/Potentials`) | The minimum uses convexity and a matching slope. For a reversible path at fixed composition assume `dU = T dS − P dV`. Maxwell relations require a twice continuously differentiable potential in its natural variables. |
| **Van der Waals coexistence.** The critical point has `v = 3b`, `T = 8a/(27b)` and `P = a/(27b²)`. The critical isotherm crosses its tangent cubically. Maxwell's equal areas give equal endpoint potentials. An explicit subcritical pair has two mechanically stable volumes. | `critical_iff`, `critical_pressure`, `critical_crossing`, `maxwell_iff`, `coexistence_example` (`Thermodynamics/VanDerWaals`) | Assume the equation of state with positive attraction and excluded volume, `v > b`, and temperature in energy units. Coexistence requires equal pressure and negative slope at both endpoints. The example gives one explicit pair. |
| **Coexistence curve.** A pair of distinct stable volumes at equal pressure and chemical potential exists precisely below the critical temperature. The ratio of their free volumes determines both volumes, temperature and pressure explicitly. | `maxwell_stability`, `coexist_iff_ratio`, `coexistence_of_ratio`, `saturation_critical`, `coexistence_iff_subcritical`, `Coexist.minimum`, `coexistence_unique` (`Thermodynamics/Coexistence`) | Positive a, b and T. The ratio (g − b)/(l − b) exceeds one. At fixed temperature the saturation pressure and both volumes are unique. The two minima refer to the homogeneous potential before convexification. |

The [interoperability programme](https://github.com/TonyXTYan/physlib_Electromagnetism/issues/2)
connects the Gibbs principle to PhyslibAlpha's [quantised oscillator and Planck law](https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean).
The spectral radiance and the energy density per unit frequency use different factors.
The single-mode result assumes the radiance law and leaves the continuum limit open.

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

## Quantum statistical mechanics

The quantum results use Physlib's finite-dimensional complex density operators,
Hermitian matrices and partial traces. Entropy is measured in nats. In the
thermal state, θ = k_B T is positive and Z = Tr exp(−H/θ). Some algebraic
identities hold for arbitrary real θ. Substituting zero into Lean's total
division does not give the zero-temperature limit.

| Result | Lean | Conditions |
|---|---|---|
| **Quantum Gibbs state.** The normalised exponential uniquely minimises free energy. For any trial state the excess free energy is θ times its quantum relative entropy to the Gibbs state. | `partition_eq_trace`, `gibbsState_eq_exp`, `freeEnergy_eq_relative`, `freeEnergy_minimum`, `freeEnergy_eq_iff`, `gibbs_shift` (`Quantum/Gibbs`) | Nonempty finite spectrum and θ > 0. The Hamiltonian can be degenerate. The trial state can be singular and need not commute with H. |
| **Dephasing.** A change of basis preserves von Neumann entropy. Discarding the outcome of an energy measurement preserves expected energy and can only raise entropy. Equality characterises the states left unchanged. | `entropy_uConj`, `mean_dephase`, `entropy_le_dephase`, `entropy_dephase_eq_iff` (`Quantum/Entropy`) | A complete orthonormal basis resolves individual vectors, even inside a degenerate eigenspace. The energy claim uses an eigenbasis. |
| **Thermal entanglement.** Any pure pair has marginals of equal purity and entropy. The pure thermofield pair has mutual information twice the entropy of one copy. | `marginal_charpoly`, `marginal_invariants`, `pair_traceRight`, `pair_traceLeft`, `thermal_marginals`, `thermofield_entangled`, `thermofield_information` (`Quantum/Purification`) | The marginal identities allow unequal dimensions. The thermal construction uses two copies with the same spectrum and positive θ. Entanglement needs at least two levels. |
| **Qubit relaxation.** A Kraus channel preserves trace and positivity. Its population deviation is multiplied by λ, its off-diagonal entries by √λ. The iterates converge to the thermal state for λ < 1. | `Thermalisation.state_posSemidef_iff`, `Thermalisation.channel`, `Thermalisation.update`, `Thermalisation.iterate`, `Thermalisation.relaxes`, `Thermalisation.no_contact` (`Quantum/Thermalisation`) | Generalised amplitude damping with fixed excited-state target and 0 ≤ λ ≤ 1. For positive gap and finite positive temperature the Gibbs target lies strictly between 0 and 1/2. At λ = 1 every input is stationary. |
| **Quantum work.** Born probabilities for two energy measurements give Crooks' relation, Jarzynski's equality and a lower bound on mean work done on the system. | `TPM.diagonal_after`, `TPM.log_ratio`, `TPM.crooks`, `TPM.jarzynski`, `TPM.work_bound`, `TPM.two_level_paths`, `TPM.flip_realised` (`Quantum/Work`) | Finite unitary drive, initial Gibbs law, reverse started in the final Gibbs law with the adjoint drive. Positive common β. The log ratio only uses paths in the common support. Degenerate energies are measured in a chosen resolving basis. |
| **Otto cycle with partial thermal contact.** The periodic state, cycle heat and work, engine condition and efficiency follow from the two channels. | `Otto.periodic_iff`, `Otto.tends_periodic`, `Otto.first_law`, `Otto.efficiency`, `Otto.reset_orbit`, `Otto.reset_entropy` (`Quantum/Otto`) | Fixed energy basis and population-preserving work strokes. Positive ordered gaps and temperatures, both contacts active for the full cycle theorem. The population and entropy results allow one inactive contact. Work out is positive. |
| **Landauer erasure.** Heat to the bath bounds the loss of memory readout entropy multiplied by θ. With full initial support exact erasure is impossible. An unbiased bit incurs a strict excess for any biased final readout. | `Erasure.landauer_heat`, `Erasure.marginal_pos`, `Erasure.landauer_strict`, `Erasure.swap_transfer` (`Quantum/Erasure`) | A diagonal degenerate memory initially independent of a finite positive-temperature Gibbs bath. Joint unitary drive with unchanged endpoint bath Hamiltonian. No side information. |

## Relativistic equilibrium and gravitating matter

A pair of supported thermometers can disagree at equilibrium. At Schwarzschild
radii 3M and 8M the clock rates are 1/√3 and √3/2 in units G = c = 1. Local
temperatures 450 K and 300 K therefore give the same temperature at infinity.
For a gap of 900 k_B log(2) kelvin, the excited populations are 1/5 and 1/9.
A reversible device absorbs 3 J locally and rejects 2 J locally. After
redshift the two contributions cancel exactly.

| Result | Lean | Conditions |
|---|---|---|
| **Maxwell–Jüttner gas.** The unshifted radial integral is K₂(z)/z. Momentum flux gives P = n k_B T. The heat capacity per particle tends to 3 k_B/2 in the cold limit and 3 k_B in the hot limit. | `unscaled_integral`, `Juttner.pressure_eq_one`, `Juttner.mean_speed`, `capacity_eq_fluctuation`, `cold_capacity`, `hot_capacity` (`Relativistic/Juttner`) | Classical massive gas, isotropic in its rest frame, measure d³p, z = mc²/(k_B T) > 0. K₂ uses its hyperbolic integral representation. |
| **Tolman–Ehrenfest equilibrium.** Entropy is maximal exactly when N T agrees at the two reservoirs. Cyclic work at the reference clock is non-positive. | `Tolman.equilibrium_iff`, `Tolman.work_nonpos`, `supported_pair`, `probe_readings` (`Relativistic/Equilibrium`) | Positive static clock rates N, conserved redshifted energy and positive local temperatures. Strict concavity for sufficiency, a local entropy bound and a cyclic first law for work. |
| **Quantum work in a static field.** Joint operations on two local Gibbs states cannot deliver positive work at common redshifted temperature if the initial state is a product. With correlations the work is bounded by the decrease of mutual information times the redshifted thermal energy. | `gibbs_redshift`, `QuantumBath.decomposition`, `work_le_information`, `QuantumBath.passive` (`Relativistic/QuantumBath`) | Finite systems with thermal marginals, positive fixed clock rates, a joint unitary and additive redshifted energy at both endpoints. |
| **Klein equilibrium.** Energy and particle exchange impose common N T and N μ. Local grand canonical probabilities agree with those using redshifted energies. | `tolman_klein`, `Klein.equilibrium_iff`, `Klein.grand_probability`, `Klein.mixing_maximum` (`Relativistic/Klein`) | One conserved neutral species, μ including rest energy. Continuous transfer variables with an interior extremum and the specified entropy differential. Concavity for sufficiency. Normalised probabilities need a nonempty state space, a finite partition sum and positive thermal energy. |
| **Radiation along a ray.** A frequency ratio g maps T to gT and integrated radiance to g⁴ times its emitted value. Both spectral coordinates give the same integral. | `RadiativeTransfer.planck_iff`, `bolometric`, `wavelength_transfer`, `integral_per_micrometre` (`Relativistic/RadiativeTransfer`) | Positive achromatic g and invariant Iν/ν³ along the ray. No change of apparent solid angle is included. |
| **Expanding blackbody.** Planck occupations determine the temperature law. Photon number and entropy in a comoving volume are conserved and the energy density scales as a⁻⁴. | `CosmicRadiation.flrw_iff`, `free_stream`, `number_eq`, `entropy_eq`, `CosmicRadiation.euler`, `CosmicRadiation.expansion` (`Relativistic/Cosmology`) | Collisionless propagation with inverse-scale-factor redshift. Two polarisations and independent continuum modes at zero chemical potential. |
| **Virial balance.** Newtonian attraction gives the gravitational virial and a boundary term in a time average. An isolated homologous sequence has negative heat capacity. | `forceVirial_eq`, `average_balance`, `limiting_balance`, `negative_heat_capacity`, `hotter_smaller` (`Dynamics/Virial`) | Collision-free trajectories with gravitational pair forces, bounded scalar virial and convergent averages for the long-time relation. Three classical translational degrees of freedom, fixed particle count and U = −B/R with B fixed for the thermal sequence. |
| **Circular binary.** Two unit masses on opposite circular orbits satisfy the Newtonian virial assumptions for all time, with K = 1 and U = −2. | `BinaryOrbit.exists_circular_binary` (`Dynamics/BinaryOrbit`) | Plane, no external forces, G = 4 and unit orbital radius and speed. This is a mechanical example. The thermal gas closure is separate. |
| **Stellar equilibrium.** The Schwarzschild interior solves both stellar structure equations. A cold Fermi gas obeys e + P = nμ and its pressure equation is equivalent to d(Nμ)/dr = 0 in the interior. | `regular_centre`, `interior_tov`, `interior_clock_deriv`, `central_limit`, `weak_field`, `ColdFermi.enthalpy`, `ColdFermi.sound_speed`, `ColdFermi.hydrostatic_iff` (`Relativistic/Stellar`) | Static spherical perfect fluid in G = c = 1 units. The exact interior assumes uniform energy density and 0 < 2M/R < 8/9. The separate gas assumes positive mass, isotropic occupied momenta and zero temperature. Hydrostatic equivalence uses positive interior density and lapse, differentiable Fermi momentum, and the mass and lapse equations. No dynamical stability assumption or conclusion. |

## Equilibrium correlations and thermal contact

Set ℏ = k_B = 1. At βΔ = log 2 the bath has twice the spectral weight
at +Δ as at −Δ for a Hermitian observable. A two-level thermometer with
equal coupling to the two lines decays twice as fast as it excites.
Its equilibrium excited population is 1/3.

| Result | Lean | Conditions |
|---|---|---|
| **Kubo–Martin–Schwinger condition.** The Gibbs correlation is entire and bounded on the thermal strip. The upper boundary reverses the order of the operators. The boundary identity characterises the Gibbs state. | `KMS.entire`, `strip_bound`, `boundary`, `isKMS_iff` (`Quantum/KMS`) | Full matrix algebra on a finite nonempty energy basis, degeneracies allowed. The converse requires trace one and all operator pairs. The strip uses β ≥ 0. |
| **Detailed balance.** Reversing a spectral line multiplies its weight by exp(−βω). Entropy production of the two-level rate equation is strictly positive away from thermal equilibrium. | `DetailedBalance.reverse_line`, `rates_from_lines`, `production_positive_iff` (`Quantum/DetailedBalance`) | Sum all transitions at a signed frequency, with adjoint operators for the reverse line. A rate ratio needs nonzero denominator. The entropy derivative uses positive total rate and interior population. |
| **Thermal master equation.** A unique qubit solution has a Kraus representation and tends to the Gibbs state. The population entropy minus β times the mean energy increases strictly for a nonthermal initial population. | `MasterEquation.unique`, `kraus_solution`, `second_law`, `relaxes` (`Quantum/MasterEquation`) | Prescribed time-independent raising and lowering generator with thermal rates and no additional dephasing. Non-negative elapsed time and total rate for the channel, positive rate for relaxation. The entropy statement concerns the populations. |
| **Fluctuation and dissipation.** Symmetrised noise and the absorptive part of the response obey the finite spectral relation. A damped oscillator has a finite continuous noise limit at zero frequency. | `FluctuationDissipation.finite_fdt`, `forced`, `oscillator_fdt`, `spectrum_zero` (`Quantum/FluctuationDissipation`) | Hermitian observable in finite Gibbs equilibrium and βω ≠ 0 for the coth formula. A zero-frequency line may carry noise without absorption. The continuous example assumes equilibrium detailed balance, positive temperature, damping and natural frequency, with no added elastic line. |

## Relativistic kinetic theory

For these results the metric has signature (+,−,−,−). The local temperature
and the chemical potential including rest energy belong to the rest frame.
A change of observer changes the coordinate cell volume by E′/E.

| Result | Lean | Conditions |
|---|---|---|
| **Distribution on the mass shell.** The Boltzmann factor is a Lorentz scalar. The momentum integral uses the invariant measure d³p/E. | `MassShell.scalar`, `jacobian`, `integral_boost` (`Relativistic/Distribution`) | Future mass shell, excluding the zero four-vector. General Lorentz transformation for the scalar identity. The integral uses an axial boost and assumes integrability in both frames. |
| **Current and stress-energy.** The first two moments transform as a vector and a tensor. Isotropy gives the perfect fluid form. The classical exponential distribution realises it. | `StressEnergy.current_transform`, `stress_transform`, `isotropic_stress`, `classical_fluid` (`Relativistic/StressEnergy`) | Scalar distribution with integrable moments in the two frames of an axial boost. The classical example proves integrability for β > 0. |
| **Boltzmann H-theorem.** Binary collisions conserve four-momentum and decrease H. An explicit elastic four-beam solution decreases H strictly unless initially balanced. | `CollisionEntropy.four_conservation`, `H_antitone`, `FourBeam.solves`, `FourBeam.H_strict` (`Relativistic/CollisionEntropy`) | Finite equally weighted momentum cells, positive occupations, factorised input and equal non-negative coefficients for both directions. Assume equal total incoming and outgoing four-momentum on each channel for conservation. The general theorem assumes a solution, and the strict example takes a positive coefficient. |
| **Bose and Fermi gases.** The chemical response is β times the occupation variance. Stimulation and blocking give a quantum H-theorem. Integrated momentum flux agrees with grand pressure and satisfies the Euler relation. | `QuantumGas.chemical_response`, `quantum_H`, `grand_pressure`, `gas_euler` (`Relativistic/QuantumGas`) | One internal state and positive temperature. The quantum H-theorem assumes an interior solution of the finite, factorised gain and loss equations with a common non-negative coefficient in both directions. The continuum integrals use μ < m for bosons and arbitrary μ for fermions. No condensate term is included. |

## Free thermal fields

The imaginary-time convention uses exp(+iντ) in the forward transform
and exp(−iντ)/β in the inverse. The real-time vacuum calculation below uses
signature (−,+,+,+) and takes its boundary value from below.

| Result | Lean | Conditions |
|---|---|---|
| **Imaginary-time propagators.** Summing oscillator weights and taking the fermionic trace give the kernels, the jumps at the boundary and the Green identities. | `Propagator.number_sum`, `fermion_trace`, `boson_green`, `fermion_green` (`Fields/Propagator`) | Positive β, unit-mass oscillator of positive frequency with the adjacent-level selection rule, and one free fermion level measured from μ. Endpoints are one-sided. |
| **Matsubara expansion.** Periodicity and antiperiodicity select the even and odd multiples of π/β. The resolvents reconstruct both kernels. | `Matsubara.boson_transform`, `fermion_transform`, `boson_series`, `fermion_series`, `fermion_sum` (`Fields/Matsubara`) | Free modes as above. The boson series includes the zero mode. For the fermion, subtract the known zero-energy kernel carrying the jump before summing the residual. |
| **Photon gas.** The momentum-ball volume gives the density of states. Integrating gives number density, energy density u, heat capacity and energy variance per unit volume, and outward flux u/4. | `PhotonGas.two_polarisations`, `energy_eq`, `fluctuation`, `flux` (`Fields/PhotonGas`) | Independent massless modes, c = 1, T > 0, two transverse polarisations, μ = 0, no vacuum energy and one state per (2π)³ per polarisation per unit volume. The flux assumes isotropy. |
| **Vacuum correlations.** Restriction to a uniformly accelerated orbit is stationary. Subtracting the inertial pole gives a finite coincidence limit, and the regulated Fourier integral can be shifted inside the analytic strip. | `Vacuum.interval`, `coincidence_limit`, `pullback`, `contour_shift` (`Fields/Vacuum`) | Given the four-dimensional Minkowski vacuum two-point function of a massless scalar with the Wightman boundary prescription. Nonzero proper-time separation before taking the limit. |

## Accelerated thermometers and horizons

A supported thermometer outside a Schwarzschild black hole gives a useful
distinction between two temperatures. The ratio of its local acceleration
temperature to the local Tolman temperature T_H/N is (2M/r)². It is
1/4 at r = 4M and tends to one as the horizon is approached from outside.

| Result | Lean | Conditions |
|---|---|---|
| **Unruh–DeWitt response.** A contour shift and Euler's beta integral evaluate the Fourier transform, including its zero-gap limit. The two rates obey thermal detailed balance. | `Detector.regulated_integrable`, `contour_beta`, `fourier_limit`, `zero_gap`, `detailed_balance` (`Fields/Detector`) | The preceding vacuum input, positive uniform acceleration and a stationary, pointlike, linearly coupled probe. The leading-order rate is taken to be the boundary Fourier transform. Finite-time switching is outside this model. |
| **Rindler equilibrium.** A uniformly accelerated probe reads T = a/(2π). Static probes at different distances from the horizon agree after lapse weighting. | `Rindler.metric`, `proper_acceleration`, `fourier_temperature_iff`, `tolman`, `relaxes` (`Fields/Rindler`) | Right wedge, positive distance and time scale. A nonzero coupling and positive gap identify a unique temperature. Relaxation uses the two-level master equation with the computed rates. |
| **Schwarzschild temperature.** The circumference to proper-radius limit in the Euclidean radial plane fixes T = 1/(8πM). The acceleration temperature agrees with the local equilibrium temperature in the near-horizon ratio limit. | `Hawking.cone_limit`, `regular_iff`, `occupation`, `acceleration_ratio`, `near_horizon` (`Relativistic/Hawking`) | Positive mass in Planck units. Identify imaginary time period with inverse temperature and impose Euclidean regularity. Static thermal equilibrium outside the horizon. This calculation leaves particle creation during collapse and greybody factors open. |
| **Area law.** The first law fixes entropy up to a constant and gives negative heat capacity. Nondecreasing total horizon area bounds the fraction of energy radiated in a merger. | `AreaLaw.first_law`, `unique_up_to_constant`, `heat_capacity`, `radiated_bound` (`Relativistic/AreaLaw`) | Use dS = dM/T and fix the constant by S = A/4. The merger bound assumes the area inequality, two initially separated Schwarzschild holes and a Schwarzschild remnant with no extra energy input. |
| **Evaporation.** The unique positive solution obeys M(t)³ = M₀³ − 3αt. Ideal photon emission from the horizon area gives α = 1/(15360π). | `Evaporation.blackbody`, `solves`, `unique`, `endpoints`, `net_entropy` (`Relativistic/Evaporation`) | Prescribe outward power P = α/M², constant α > 0 and no incoming energy. Stop at a positive mass. The coarse-grained total entropy result assumes outgoing entropy rate 4P/(3T). The endpoint at zero mass is outside the model. |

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

### Related work

[OpenAI's mathematics repository](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185), in Lean and under Apache 2.0, has
two proofs of phase transitions in interacting systems:

- The [quantum Heisenberg ferromagnet](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/MathematicalPhysics/Heisenberg/Main.lean#L60)
  with nearest neighbours, in three or more dimensions and for every spin `S`: at low enough temperature there
  is a translation-invariant equilibrium state with magnetisation at least `S/4` and no field.
- [Classical particles in space](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/Probability/ContinuumTransition/Main.lean#L21)
  with one specially built pair potential: at one temperature, the derivative of the free energy with respect to
  the inverse temperature jumps, for a whole range of densities.

Nothing in this library uses or copies that work. Its statements were read on 2 January 2027, and its proofs were not
built here.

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
