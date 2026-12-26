# PhyslibStatisticalMechanics: reference in plain text

Start here to look up what this library proves without running Lean or opening a browser. It covers
36 theorems and 8 definitions (with structures and instances) in
4 files.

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

`Ensembles/`

- [Physlib's canonical ensemble has the largest entropy at its mean energy](PhyslibStatisticalMechanics/Ensembles/Canonical.md): `PhyslibStatisticalMechanics.Ensembles.Canonical`, 12 theorems, 2 definitions
- [Gibbs weights have the largest entropy](PhyslibStatisticalMechanics/Ensembles/MaximumEntropy.md): `PhyslibStatisticalMechanics.Ensembles.MaximumEntropy`, 14 theorems, 4 definitions
- [A single radiation mode in the discrete Gibbs ensemble](PhyslibStatisticalMechanics/Ensembles/PhotonMode.md): `PhyslibStatisticalMechanics.Ensembles.PhotonMode`, 7 theorems, 1 definition

`Thermodynamics/`

- [In contact with a heat bath the free energy is lowest in equilibrium](PhyslibStatisticalMechanics/Thermodynamics/FreeEnergy.md): `PhyslibStatisticalMechanics.Thermodynamics.FreeEnergy`, 3 theorems, 1 definition
