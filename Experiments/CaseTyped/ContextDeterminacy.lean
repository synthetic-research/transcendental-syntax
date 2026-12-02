import Experiments.CaseTyped.ContextComposition

/-!
# R_c⁺: relative determinacy, the composites of a context with a candidate up to `≃_c`

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module carries the P1 of the review of #510, relative
determinacy, after the cut-level `ContextOK` theorem of `CaseTyped.ContextComposition`.

**What it defines.** *Reachable functionality* (`ReachablyFunctional p M`): for `p` at `Γ → A` and
a candidate `M` at `A → B`, `R_M` relates each input that `p` reaches, a `y` with `(γ, y)` in
`R_p`, to at most one output. It reads the relations `R_p` and `R_M` only, and it is a predicate
distinct from `ContextOK`, which counts the stars of `M` that admit each such `y`.

**Source contract.**
- The review of #510, its P1: "Distinguish ContextOK from functionality of R_M restricted to
  reachable inputs".
- The HD4 record, issuecomment-7327782545 (its body, line by line): HD4b, l. 15, "The two anchored
  counts distinguish branch existence, branch uniqueness and output functionality, which are
  different"; HD4e, l. 31, "If M is functional at reachable points".

**What is not claimed.** Nothing yet: this step defines the predicate. No definition of Gate 0
(`P_sh`, `RcShaped`, `H3_c`, `≃_c`, `IsExecution`, `CompositeExecution`), no `CaseArrow`, no
`ContextOK` and no target is changed.

**Choices made here.** *The reachable inputs* are the outputs of the pairs of `R_p`, as
`ContextOK` quantifies them; for a case-defined `p` they are closed values (`isValue_of_arrowRel`),
`p`'s image at the closed values of `Γ`. The predicate is the hypothesis that
`caseArrow_freshNormal_contextSpecialization` states inline, named.

**Choice.** `ReachablyFunctional` uses no `Classical.choice`.

**Ledger** (plan §4). Scope: base. Support: `ReachablyFunctional` (S0.sequent), with the HD4
record. Supplied here: nothing. Generated here: nothing.

**Imports.** `CaseTyped.ContextComposition`; through it `CaseTyped.ContextSpecialization`
(`ContextOK`) and `CaseTyped.Constellations` (`ArrowRel`). It imports no calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## Reachable functionality -/

section Reach

variable {S : SortSignature}

/-- **`M` is functional on the inputs that `p` reaches** (support; ledger S0.sequent; the review of
#510, P1: "Distinguish ContextOK from functionality of R_M restricted to reachable inputs"; HD4e,
issuecomment-7327782545, l. 31: "If M is functional at reachable points"). For `p` at `Γ → A`, at
the arrows' placement `arrowLocation κ g a`, and a candidate `M` at `A → B`, at
`arrowLocation κ a b`: at every pair `(γ, y)` of `R_p` (`ArrowRel`), `R_M` relates `y` to at most
one output. For a case-defined `p` the pairs of `R_p` are closed values, so the inputs are `p`'s
image at the closed values of `Γ`. It reads the relations only, not the stars of `M`: two stars
that admit `y` with one output satisfy it, though they fail `ContextOK`, and one star with a fresh
output variable of a type with two values fails it, though it can satisfy `ContextOK` (HD4b, l. 15:
"a single fresh output variable of sort 2 gives one input-matching branch but two output values;
two duplicate closed stars give two input matches but one output value"). -/
def ReachablyFunctional (κ : Nat → Option (CaseSort S.Base)) (g a b : Nat)
    (p M : RawConstellation signature) : Prop :=
  ∀ γ y z z', ArrowRel S (arrowLocation κ g a) (rootSite 0) (rootSite 1) p γ y →
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z →
    ArrowRel S (arrowLocation κ a b) (rootSite 0) (rootSite 1) M y z' → z = z'

end Reach

end TranscendentalSyntax.MLL.CaseTyped
