# Audit of the computed claims in the H7 and H8 notes (#58)

The thirty-one notes H7-R1 to H7-R17 and H8-1 to H8-14 on #58 present many results as computed. This folder holds an audit that recomputes them from the notes alone. H8-15 has its own folder, `../h8-15/`.

- **`audit.md`:** the audit, with one section per note. It was written by a research agent that could read the notes and nothing else: no repository, no Lean.
- **`scripts/<label>.py` and `scripts/<label>.out`:** one script per note, with its output, and `H8-13-mutations.py`. Standard library only.
- **`ids.tsv`:** each note's label, comment id and time. Line numbers in `audit.md` are lines of the comment bodies as fetched on 2026-12-02.

## To run
`python3 -I evidence/h7-h8-audit/scripts/<label>.py`. Each script states its reading of the note in its docstring. The note's reported numbers appear only in its final comparison lines.

## The result
- **259 claims** were inventoried. 229 reproduce, none fails, 3 are underspecified, 17 are hand-checkable, and 10 were not attempted.
- **54 of the 229 reproduce only inside a model the agent supplied,** since the note states them in terms of repository definitions that it does not restate.
- **The audit shows that the numbers are right, not that the original runs happened.** Later notes withdraw the execution claims of H8-4 to H8-8.
- **Nothing here runs Lean.** The notes' statements about `PSh`, `EquivC`, `CaseArrow` and execution are citations, and the audit checks none of them.

## What was checked afterwards
All 32 scripts were run again, each as above. Every one exits 0 with no error output, and every output is identical to the stored one. Their 237 comparison lines all read OK.
