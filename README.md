# physlib_StatisticalMechanics

Machine-checked proofs of textbook statistical mechanics and thermodynamics, in Lean 4: the largest entropy,
the canonical ensemble and its free energy, for systems with finitely or infinitely many states.

Every declaration is checked by Lean, with no `sorry` and no added axioms: `scripts/CheckAxioms.lean`
goes through the whole library and fails unless it uses only `propext`, `Classical.choice` and
`Quot.sound`. It runs on every push and pull request.

**Read the proofs:** [documentation website](https://tonyxtyan.github.io/physlib_StatisticalMechanics/), with
every statement and its hypotheses. AI agents: start at [docs/README.md](docs/README.md), the same reference
as plain text.

[TonyXTYan/physlib](https://github.com/TonyXTYan/physlib), a fork of leanprover-community/physlib, already has
the canonical ensemble on any measure space of states, its sums for finitely many states, the identity
`F = U - TS`, the relation of the heat capacity to the energy fluctuations, and temperature with `β = 1/k_BT`.
This library builds on those definitions and adds what Physlib does not have yet.

## What is proved

In the table, `name` (`Folder/File`) is a declaration in `PhyslibStatisticalMechanics/Folder/File.lean`,
written without its namespace. "Proved" means that Lean checked the statement with the hypotheses that its row
names.

| Result | Lean | Status |
|---|---|---|
| **Gibbs' inequality**: `-∑ q log q ≤ ⟨X⟩_q + log Z` with `Z = ∑ e^{-X}`, for any probabilities `q` on finitely or infinitely many states, with equality only for `q = e^{-X}/Z` | `entropy_le_mean_add_log`, `eq_gibbs_of_mean_add_log_le` (`Ensembles/MaximumEntropy`) | proved for finite `Z` and `⟨X⟩_q`; that the entropy of `q` is finite is part of the result (`summable_entropy`) |
| **Largest entropy**: of all distributions whose mean of `X` is not larger, the weights `e^{-X}/Z` have the largest entropy, `⟨X⟩ + log Z`, and no other distribution reaches it. With `X = (E - μN)/k_BT` these are the grand canonical weights | `entropy_gibbs`, `entropy_le_gibbs`, `eq_gibbs_of_entropy_ge` (`Ensembles/MaximumEntropy`) | proved for finite `Z` and `⟨X⟩` |
| **Physlib's canonical ensemble with countably many states**, each counted once: its partition function, probabilities and mean energy are the sums over states, and its thermodynamic entropy is `-k_B ∑ p log p` | `IsDiscrete.partitionFunction_eq`, `IsDiscrete.probability_eq_gibbs`, `IsDiscrete.meanEnergy_eq`, `IsDiscrete.thermodynamicEntropy_eq` (`Ensembles/Canonical`) | proved; Physlib has this for finitely many states |
| **The canonical ensemble has the largest entropy** of all distributions with at most its mean energy, and no other distribution reaches it | `IsDiscrete.entropy_le`, `IsDiscrete.eq_probability_of_entropy_ge` (`Ensembles/Canonical`) | proved for finite `Z` and mean energies |
| **Lowest free energy at a given temperature**: `-k_BT log Z ≤ ⟨E⟩_q - T S(q)` for every distribution `q` with a finite mean energy, whatever its mean energy is, with equality only for the canonical ensemble | `IsDiscrete.freeEnergy_probability`, `IsDiscrete.helmholtzFreeEnergy_le`, `IsDiscrete.eq_probability_of_freeEnergy_le` (`Thermodynamics/FreeEnergy`) | proved for `T > 0` and finite `Z` |
| **A single photon mode** has partition function (1 − exp(−βhν))⁻¹ and a unique free energy minimiser. Its mean energy gives Planck radiance after multiplication by 2ν²/c². | [`PhotonMode.partitionFunction_eq`, `admissible`, `minimum`, `spectralRadiance_eq_sum`](docs/PhyslibStatisticalMechanics/Ensembles/PhotonMode.md) | ν > 0, T > 0. Each occupation number counts once, with vacuum energy zero and spacing hν = ℏω. Competing probabilities must have finite mean energy. |

The [interoperability programme](https://github.com/TonyXTYan/physlib_Electromagnetism/issues/2)
connects these results to PhyslibAlpha's [quantised oscillator and Planck law](https://github.com/TonyXTYan/physlib/blob/9e41c325e7102c87ca15c8f293f622672c34a3e3/PhyslibAlpha/QuantumMechanics/Blackbody/RayleighJeans.lean).
The mode relation uses the radiance factor supplied by Physlib. The density of modes and
the passage to a continuum are separate questions.

## What is assumed

Lean checks that the conclusions follow. These steps are **not** proved here:

- **The principle itself.** That a system in equilibrium is described by the distribution of largest entropy, or
  of lowest free energy, is the starting point. Nothing here says how a system gets there.
- **The temperature.** The ensemble is given with its temperature. That some temperature gives a wanted mean
  energy is not proved.
- **Counted states.** The states can be counted one by one. A classical gas, with its continuous positions and
  momenta, is not covered by these files.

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
```

After a change to a statement or a docstring, run `lake env lean --run scripts/AgentDocs.lean` and commit
`docs/`: the build fails if it is out of date. The website is made again when `main` changes.

Notes for agents who change this library: [AGENTS.md](AGENTS.md). Settled decisions: `.ai/memory/results/`.

## Licence

Apache 2.0, see [LICENSE](LICENSE).
