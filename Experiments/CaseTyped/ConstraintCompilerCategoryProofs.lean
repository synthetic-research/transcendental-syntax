import Experiments.CaseTyped.ConstraintCompilerCategory

/-!
# R_c⁺: the constraint compiler and the arrow category, proved

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves the first statement of the specification
`CaseTyped.ConstraintCompilerCategory`, `constraintCompiler_composition`, by its `_holds` theorem;
the specification's eight statements on the restricted category are not proved yet. No Gate 0
definition, base target, existing statement or checker changes.

**What it proves.**
- *Operational composition on admitted inputs* (`constraintCompiler_composition_holds`), by #498's
  `CaseHom.toFun_comp`, under `HMGU`. The theorem is #530's, moved here from
  `CaseTyped.ConstraintCompilerProofs` with its name and its proof unchanged (the review of #530,
  review 6164795280, item 8).

**Source contract.** As in `CaseTyped.ConstraintCompilerCategory`: H8-15 (#58 record 7342327667),
§c, l. 31, "toFun_comp gives congruence (HMGU)"; H8-14 (7341973333), §d, l. 38.

**What is not claimed.** A restricted category, the realisation of every map of admitted values, a
native empty arrow, or a compiler from guards to arrows: `constraintCompiler_composition_holds` is
the congruence alone.

**Choice.** `constraintCompiler_composition_holds` uses `Classical.choice`, through `CaseHom.comp`
and `CaseHom.toFun`.

**Ledger** (plan §4). Scope: base. Generated here: `constraintCompiler_composition_holds`, with
its statement's row (G1.comp, given S0.*, S1.wire, L.hMGU and L.encoding; lean proved). Supplied
here: nothing.

**Imports.** `CaseTyped.ConstraintCompilerCategory`, for the statement, and through it
`CaseTyped.ArrowCategory` (`CaseHom.toFun_comp`). No calibration module is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Operational composition on admitted inputs (H8-15c, l. 31) -/

/-- **Operational composition on admitted inputs, proved** (generated; ledger G1.comp, given
S0.*, S1.wire, L.hMGU and L.encoding; #58 record 7342327667, H8-15c, l. 31: "toFun_comp gives
congruence (HMGU)"): `constraintCompiler_composition`. In #498's bundled category the function of
a composite, an execution of the wired cut, is the composite of the functions
(`CaseHom.toFun_comp`, under `HMGU`). So the composite keeps the admitted values when its factors
do, and two composites agree on the admitted inputs when their factors agree on admitted values,
the first factor's values being admitted. The systems enter through their admitted values only.
It uses `Classical.choice`, through `CaseHom.comp` and `CaseHom.toFun`. Moved here from
`CaseTyped.ConstraintCompilerProofs`, its name and its proof unchanged (the review of #530,
item 8). -/
theorem constraintCompiler_composition_holds : constraintCompiler_composition := by
  intro hMGU S T U cs ds es f f' g g' hf hg hff' hgg' x hx
  rw [CaseHom.toFun_comp hMGU f g, CaseHom.toFun_comp hMGU f' g']
  refine ⟨hg _ (hf x hx), ?_⟩
  show g.toFun (f.toFun x) = g'.toFun (f'.toFun x)
  rw [← hff' x hx, hgg' _ (hf x hx)]

end TranscendentalSyntax.MLL.CaseTyped
