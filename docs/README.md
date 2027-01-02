# PhyslibStatisticalMechanics: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
931 theorems and 390 definitions (with structures and instances) in
71 files.

**How to find something**

- By name or keyword: search `docs/declarations.tsv`, one line per declaration with the columns `name`,
  `kind`, `page`, `source` and `summary`. For example `grep -i boost docs/declarations.tsv`.
- By topic: use the list of files below. Each page follows its Lean file from top to bottom.
- By formula: search all pages, for example `grep -rn "Real.sqrt" docs/`.

**How to read an entry**

- The statement in the first code block is printed by Lean from the compiled library, with every variable
  and every hypothesis, also those that the source file declares once with `variable`. It is what is proved.
- `⋯` in a statement stands for a proof that Lean leaves out when it prints, never for a missing hypothesis.
- *Hypotheses* repeats the arguments that are propositions. A structure among the other arguments can carry
  more assumptions: they are the fields shown in its own entry.
- The text above the statement is the docstring from the source, a summary for readers. Where the two
  seem to differ, the statement counts.
- Definitions, structures and instances also show the text that defines them.
- A hypothesis is assumed, not proved. What the library as a whole assumes is in the
  [README](../README.md).

`lake env lean scripts/CheckAxioms.lean` checks that no declaration uses `sorry` or an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`.

These files are generated: do not edit them. After a change to a statement or a docstring run
`lake build` and then `lake env lean --run scripts/AgentDocs.lean`, and commit the result. CI fails if
they are out of date.

**Files**

`Dynamics/`

- [A circular binary in virial balance](PhyslibStatisticalMechanics/Dynamics/BinaryOrbit.md): `PhyslibStatisticalMechanics.Dynamics.BinaryOrbit`, 1 theorem, 0 definitions
- [Clipping jump probabilities in a two-state sampler](PhyslibStatisticalMechanics/Dynamics/ClippedJumps.md): `PhyslibStatisticalMechanics.Dynamics.ClippedJumps`, 7 theorems, 3 definitions
- [Diffusion and linear mobility on a line](PhyslibStatisticalMechanics/Dynamics/Diffusion.md): `PhyslibStatisticalMechanics.Dynamics.Diffusion`, 12 theorems, 5 definitions
- [Entropy production and fluctuation relations on finite spaces](PhyslibStatisticalMechanics/Dynamics/Fluctuation.md): `PhyslibStatisticalMechanics.Dynamics.Fluctuation`, 15 theorems, 4 definitions
- [Fourier conduction on an insulated network](PhyslibStatisticalMechanics/Dynamics/HeatConduction.md): `PhyslibStatisticalMechanics.Dynamics.HeatConduction`, 11 theorems, 3 definitions
- [Kinetic pressure and mean free paths](PhyslibStatisticalMechanics/Dynamics/KineticTheory.md): `PhyslibStatisticalMechanics.Dynamics.KineticTheory`, 10 theorems, 4 definitions
- [Local updates on a finite lattice](PhyslibStatisticalMechanics/Dynamics/LocalUpdates.md): `PhyslibStatisticalMechanics.Dynamics.LocalUpdates`, 13 theorems, 5 definitions
- [Finite Markov chains and relaxation to Gibbs equilibrium](PhyslibStatisticalMechanics/Dynamics/Markov.md): `PhyslibStatisticalMechanics.Dynamics.Markov`, 11 theorems, 7 definitions
- [From a Markov contraction to finite Monte Carlo error](PhyslibStatisticalMechanics/Dynamics/MonteCarlo.md): `PhyslibStatisticalMechanics.Dynamics.MonteCarlo`, 14 theorems, 6 definitions
- [Fluctuations of a sample mean](PhyslibStatisticalMechanics/Dynamics/Sampling.md): `PhyslibStatisticalMechanics.Dynamics.Sampling`, 3 theorems, 1 definition
- [Newtonian gravity and negative heat capacity](PhyslibStatisticalMechanics/Dynamics/Virial.md): `PhyslibStatisticalMechanics.Dynamics.Virial`, 16 theorems, 13 definitions

`Ensembles/`

- [Physlib's canonical ensemble has the largest entropy at its mean energy](PhyslibStatisticalMechanics/Ensembles/Canonical.md): `PhyslibStatisticalMechanics.Ensembles.Canonical`, 12 theorems, 2 definitions
- [Concentration of the binary canonical ensemble](PhyslibStatisticalMechanics/Ensembles/Concentration.md): `PhyslibStatisticalMechanics.Ensembles.Concentration`, 10 theorems, 4 definitions
- [Counting states of an Einstein solid](PhyslibStatisticalMechanics/Ensembles/Counting.md): `PhyslibStatisticalMechanics.Ensembles.Counting`, 9 theorems, 5 definitions
- [Fluctuations at fixed energy and at fixed temperature](PhyslibStatisticalMechanics/Ensembles/EnergyShell.md): `PhyslibStatisticalMechanics.Ensembles.EnergyShell`, 4 theorems, 0 definitions
- [Local equivalence of ensembles for two-level sites](PhyslibStatisticalMechanics/Ensembles/Equivalence.md): `PhyslibStatisticalMechanics.Ensembles.Equivalence`, 5 theorems, 2 definitions
- [How much work can a record buy?](PhyslibStatisticalMechanics/Ensembles/Feedback.md): `PhyslibStatisticalMechanics.Ensembles.Feedback`, 5 theorems, 3 definitions
- [The three-dimensional ideal Fermi gas](PhyslibStatisticalMechanics/Ensembles/FermiGas.md): `PhyslibStatisticalMechanics.Ensembles.FermiGas`, 12 theorems, 5 definitions
- [Exchanging particles with a reservoir](PhyslibStatisticalMechanics/Ensembles/GrandCanonical.md): `PhyslibStatisticalMechanics.Ensembles.GrandCanonical`, 9 theorems, 5 definitions
- [Classical monatomic ideal gas](PhyslibStatisticalMechanics/Ensembles/IdealGas.md): `PhyslibStatisticalMechanics.Ensembles.IdealGas`, 7 theorems, 5 definitions
- [The Ising model on a finite set of bonds and the periodic chain](PhyslibStatisticalMechanics/Ensembles/Ising.md): `PhyslibStatisticalMechanics.Ensembles.Ising`, 13 theorems, 7 definitions
- [An interacting lattice gas and particle–hole symmetry](PhyslibStatisticalMechanics/Ensembles/LatticeGas.md): `PhyslibStatisticalMechanics.Ensembles.LatticeGas`, 12 theorems, 5 definitions
- [Two-state paramagnet and the Weiss equation](PhyslibStatisticalMechanics/Ensembles/Magnetism.md): `PhyslibStatisticalMechanics.Ensembles.Magnetism`, 9 theorems, 2 definitions
- [Gibbs weights have the largest entropy](PhyslibStatisticalMechanics/Ensembles/MaximumEntropy.md): `PhyslibStatisticalMechanics.Ensembles.MaximumEntropy`, 14 theorems, 4 definitions
- [Maxwell speeds and translational equipartition](PhyslibStatisticalMechanics/Ensembles/Maxwell.md): `PhyslibStatisticalMechanics.Ensembles.Maxwell`, 9 theorems, 2 definitions
- [One quantum oscillator and Planck's law](PhyslibStatisticalMechanics/Ensembles/Photon.md): `PhyslibStatisticalMechanics.Ensembles.Photon`, 11 theorems, 1 definition
- [A single radiation mode in the discrete Gibbs ensemble](PhyslibStatisticalMechanics/Ensembles/PhotonMode.md): `PhyslibStatisticalMechanics.Ensembles.PhotonMode`, 8 theorems, 1 definition
- [One orbital in a particle reservoir](PhyslibStatisticalMechanics/Ensembles/QuantumModes.md): `PhyslibStatisticalMechanics.Ensembles.QuantumModes`, 15 theorems, 4 definitions
- [Blackbody radiation](PhyslibStatisticalMechanics/Ensembles/Radiation.md): `PhyslibStatisticalMechanics.Ensembles.Radiation`, 9 theorems, 3 definitions
- [The canonical distribution from a growing oscillator reservoir](PhyslibStatisticalMechanics/Ensembles/Reservoir.md): `PhyslibStatisticalMechanics.Ensembles.Reservoir`, 9 theorems, 5 definitions
- [Equilibrium fluctuations and response to a field](PhyslibStatisticalMechanics/Ensembles/Response.md): `PhyslibStatisticalMechanics.Ensembles.Response`, 15 theorems, 4 definitions
- [Einstein and Debye heat capacities](PhyslibStatisticalMechanics/Ensembles/SolidHeat.md): `PhyslibStatisticalMechanics.Ensembles.SolidHeat`, 11 theorems, 4 definitions

`Fields/`

- [Response of a uniformly accelerated Unruh–DeWitt detector](PhyslibStatisticalMechanics/Fields/Detector.md): `PhyslibStatisticalMechanics.Fields.Detector`, 11 theorems, 3 definitions
- [Matsubara frequencies and the free thermal resolvents](PhyslibStatisticalMechanics/Fields/Matsubara.md): `PhyslibStatisticalMechanics.Fields.Matsubara`, 17 theorems, 4 definitions
- [The free photon gas in angular frequency](PhyslibStatisticalMechanics/Fields/PhotonGas.md): `PhyslibStatisticalMechanics.Fields.PhotonGas`, 15 theorems, 9 definitions
- [Thermal propagators of one free mode](PhyslibStatisticalMechanics/Fields/Propagator.md): `PhyslibStatisticalMechanics.Fields.Propagator`, 19 theorems, 4 definitions
- [Rindler clocks and the Unruh thermometer](PhyslibStatisticalMechanics/Fields/Rindler.md): `PhyslibStatisticalMechanics.Fields.Rindler`, 14 theorems, 8 definitions
- [The Minkowski vacuum along a uniformly accelerated orbit](PhyslibStatisticalMechanics/Fields/Vacuum.md): `PhyslibStatisticalMechanics.Fields.Vacuum`, 14 theorems, 8 definitions

`Quantum/`

- [Detailed balance in spectra and in a two-level rate equation](PhyslibStatisticalMechanics/Quantum/DetailedBalance.md): `PhyslibStatisticalMechanics.Quantum.DetailedBalance`, 19 theorems, 9 definitions
- [Von Neumann entropy and removal of coherences](PhyslibStatisticalMechanics/Quantum/Entropy.md): `PhyslibStatisticalMechanics.Quantum.Entropy`, 11 theorems, 3 definitions
- [Landauer's bound for a driven bit and a finite thermal bath](PhyslibStatisticalMechanics/Quantum/Erasure.md): `PhyslibStatisticalMechanics.Quantum.Erasure`, 21 theorems, 8 definitions
- [Quantum fluctuation–dissipation relation](PhyslibStatisticalMechanics/Quantum/FluctuationDissipation.md): `PhyslibStatisticalMechanics.Quantum.FluctuationDissipation`, 21 theorems, 7 definitions
- [Quantum Gibbs states and the free energy minimum](PhyslibStatisticalMechanics/Quantum/Gibbs.md): `PhyslibStatisticalMechanics.Quantum.Gibbs`, 17 theorems, 4 definitions
- [The finite Kubo–Martin–Schwinger condition](PhyslibStatisticalMechanics/Quantum/KMS.md): `PhyslibStatisticalMechanics.Quantum.KMS`, 23 theorems, 8 definitions
- [The thermal qubit master equation](PhyslibStatisticalMechanics/Quantum/MasterEquation.md): `PhyslibStatisticalMechanics.Quantum.MasterEquation`, 19 theorems, 9 definitions
- [The qubit Otto cycle with incomplete thermal contacts](PhyslibStatisticalMechanics/Quantum/Otto.md): `PhyslibStatisticalMechanics.Quantum.Otto`, 18 theorems, 11 definitions
- [Pure pairs with two thermal marginals](PhyslibStatisticalMechanics/Quantum/Purification.md): `PhyslibStatisticalMechanics.Quantum.Purification`, 9 theorems, 4 definitions
- [A qubit in contact with a heat bath](PhyslibStatisticalMechanics/Quantum/Thermalisation.md): `PhyslibStatisticalMechanics.Quantum.Thermalisation`, 16 theorems, 5 definitions
- [Work from two projective energy measurements](PhyslibStatisticalMechanics/Quantum/Work.md): `PhyslibStatisticalMechanics.Quantum.Work`, 24 theorems, 6 definitions

`Relativistic/`

- [Schwarzschild entropy and the area law](PhyslibStatisticalMechanics/Relativistic/AreaLaw.md): `PhyslibStatisticalMechanics.Relativistic.AreaLaw`, 12 theorems, 4 definitions
- [The relativistic Boltzmann H-theorem on a finite velocity set](PhyslibStatisticalMechanics/Relativistic/CollisionEntropy.md): `PhyslibStatisticalMechanics.Relativistic.CollisionEntropy`, 29 theorems, 21 definitions
- [Expansion of a collisionless blackbody](PhyslibStatisticalMechanics/Relativistic/Cosmology.md): `PhyslibStatisticalMechanics.Relativistic.Cosmology`, 11 theorems, 5 definitions
- [Equilibrium on the future mass shell](PhyslibStatisticalMechanics/Relativistic/Distribution.md): `PhyslibStatisticalMechanics.Relativistic.Distribution`, 19 theorems, 14 definitions
- [Tolman–Ehrenfest equilibrium and quantum thermometers](PhyslibStatisticalMechanics/Relativistic/Equilibrium.md): `PhyslibStatisticalMechanics.Relativistic.Equilibrium`, 14 theorems, 3 definitions
- [A quasi-static evaporation model with a positive cut-off](PhyslibStatisticalMechanics/Relativistic/Evaporation.md): `PhyslibStatisticalMechanics.Relativistic.Evaporation`, 14 theorems, 4 definitions
- [Euclidean regularity and the Schwarzschild equilibrium temperature](PhyslibStatisticalMechanics/Relativistic/Hawking.md): `PhyslibStatisticalMechanics.Relativistic.Hawking`, 15 theorems, 8 definitions
- [Maxwell–Jüttner gas in its rest frame](PhyslibStatisticalMechanics/Relativistic/Juttner.md): `PhyslibStatisticalMechanics.Relativistic.Juttner`, 33 theorems, 15 definitions
- [Diffusive equilibrium in a static gravitational field](PhyslibStatisticalMechanics/Relativistic/Klein.md): `PhyslibStatisticalMechanics.Relativistic.Klein`, 10 theorems, 3 definitions
- [Work from a pair of quantum systems at gravitational equilibrium](PhyslibStatisticalMechanics/Relativistic/QuantumBath.md): `PhyslibStatisticalMechanics.Relativistic.QuantumBath`, 4 theorems, 1 definition
- [Relativistic ideal quantum gases](PhyslibStatisticalMechanics/Relativistic/QuantumGas.md): `PhyslibStatisticalMechanics.Relativistic.QuantumGas`, 31 theorems, 23 definitions
- [Collisionless transfer of radiation](PhyslibStatisticalMechanics/Relativistic/RadiativeTransfer.md): `PhyslibStatisticalMechanics.Relativistic.RadiativeTransfer`, 13 theorems, 3 definitions
- [Hydrostatic equilibrium in general relativity](PhyslibStatisticalMechanics/Relativistic/Stellar.md): `PhyslibStatisticalMechanics.Relativistic.Stellar`, 28 theorems, 16 definitions
- [Current and stress-energy from the distribution](PhyslibStatisticalMechanics/Relativistic/StressEnergy.md): `PhyslibStatisticalMechanics.Relativistic.StressEnergy`, 16 theorems, 8 definitions

`Thermodynamics/`

- [Chemical equilibrium for one reaction](PhyslibStatisticalMechanics/Thermodynamics/Chemical.md): `PhyslibStatisticalMechanics.Thermodynamics.Chemical`, 9 theorems, 6 definitions
- [Parametrising the van der Waals coexistence curve](PhyslibStatisticalMechanics/Thermodynamics/Coexistence.md): `PhyslibStatisticalMechanics.Thermodynamics.Coexistence`, 8 theorems, 2 definitions
- [Temperature and equilibrium of two Einstein solids](PhyslibStatisticalMechanics/Thermodynamics/Contact.md): `PhyslibStatisticalMechanics.Thermodynamics.Contact`, 14 theorems, 2 definitions
- [In contact with a heat bath the free energy is lowest in equilibrium](PhyslibStatisticalMechanics/Thermodynamics/FreeEnergy.md): `PhyslibStatisticalMechanics.Thermodynamics.FreeEnergy`, 3 theorems, 1 definition
- [Thermodynamic potentials and Maxwell relations](PhyslibStatisticalMechanics/Thermodynamics/Potentials.md): `PhyslibStatisticalMechanics.Thermodynamics.Potentials`, 8 theorems, 6 definitions
- [From detailed balance to Clausius and Carnot](PhyslibStatisticalMechanics/Thermodynamics/SecondLaw.md): `PhyslibStatisticalMechanics.Thermodynamics.SecondLaw`, 12 theorems, 2 definitions
- [A first-order transition in a constrained two-phase model](PhyslibStatisticalMechanics/Thermodynamics/TwoPhase.md): `PhyslibStatisticalMechanics.Thermodynamics.TwoPhase`, 11 theorems, 3 definitions
- [Van der Waals isotherms and coexistence](PhyslibStatisticalMechanics/Thermodynamics/VanDerWaals.md): `PhyslibStatisticalMechanics.Thermodynamics.VanDerWaals`, 8 theorems, 6 definitions
