import Experiments.CaseTyped.Recursion.Locations
import Experiments.CaseTyped.Naturals.Targets

/-!
# E-rec: the two members, parity and doubling, written out, with their internal sites

The case-typed regime R_c⁺ (#58, question I, P4: recursion by interaction) is an experimental
alternative in the blueprint's sense (role X): semantics that the sources do not define, not ES2022
as printed; (c) stays the established reconstruction in the main library. This module writes out
the two members of agent FS's slice (#58 record 7411227784; FS's spec §2.2, `evidence/recursion-FS/
spec.md` on the evidence branch at 63c0243b), as finite constellations of two-ray stars with one
private case-typed site `k`: RE's `fold(2, a, not)` for parity and `fold(N, 0, ss)` for doubling,
the constellations RE's builder returns, with no `fold` definition (FS's spec §9.2, item 5:
"avoided in general"). Syntax only, **with no proof**: what they compute is the targets'
(`CaseTyped.Recursion.Targets`).

**What it defines.**
- *The internal site* `loopSite = (4, [])`, FS's `k` (D8: ".address (n, []) with n ≥ 4").
- *PAR* (`parityMember i o k`), four stars at `{i : N, o : 2; k : N × 2}`, `a = inl ⋆`, `b = inr ⋆`:
  `[+i(y), −k(pair(y, a))]`, `[+k(pair(0, x)), −o(x)]`, `[+k(pair(s y, a)), −k(pair(y, b))]` and
  `[+k(pair(s y, b)), −k(pair(y, a))]`; its internal sites `[(k, N × 2)]`
  (`parityInternalSites`).
- *DBL* (`doublingMember i o k`), three stars at `{i : N, o : N; k : N × N}`: `[+i(y), −k(pair(y,
  0))]`, `[+k(pair(0, x)), −o(x)]` and `[+k(pair(s y, x)), −k(pair(y, ss x))]`; its internal sites
  `[(k, N × N)]` (`doublingInternalSites`).

Each star's variables are its own (`.var 0` and `.var 1`), and each star is the base's
`twoRayStar`, `[+head, −tail]`.

**What it proves.** Nothing: what the members compute is the targets'.

**Source contract.**
- RE's report (`evidence/judgment-P1/RE/final-report.md` at 934b2761), ll. 183–187: "the
  constellation Fold = [+i(y), −k(pair(y, c₀))] + [+k(pair(0, x)), −o(x)] + Σ_j [+k(pair(s y_j,
  π_j)), −k(pair(y_j, t_j))], at k : N × C"; l. 349, the folds supplied "as syntax". RE's code on
  the evidence branch at 934b2761, as FS's spec §2.1 cites it: `zoo.py`, `fold_parity` (ll. 33–34)
  and `doubling` (ll. 59–60), built by `rec_engine.py`'s `fold` (ll. 595–609).
- FS's spec: §2.2 (the members, and their Lean sketch with the base's `twoRayStar`), §2.3 (against
  every clause, by script and by hand), and §9.7, D1 ("PAR: the same shape as DBL …, and
  literally the fold of (2, [a, not]), the algebra parityNoMember refutes") and D8.

**What is not claimed.** That the members are in `B_rec`, run, halt, compute parity or doubling, are
members or compose: those are the targets. No `fold` constructor and no fold equation: the members
are two constellations, written out.

**Choices made here, where the sources leave them open.**
- *The sites are parameters*, `i`, `o` and `k`, as FS's sketch has them; the targets read them at
  the roots `(0, [])`, `(1, [])` and at `loopSite`.
- *The constants* are N's (`zeroTerm`, `succTerm`) and `2`'s closed values `a = inl ⋆` and
  `b = inr ⋆` (`valueA`, `valueB`), as parity's graph reads them (`parityGraph`).
- *The internal sites' lists are functions of `k`*, one entry each, with the sorts `N × 2` and
  `N × N`.

**Choice.** No `Classical.choice` (the axiom probe): every definition here is choice-free.

**Ledger** (plan §4). Scope: recursion. Supplied here: S4.folds, `loopSite`, `parityMember`,
`doublingMember`, `parityInternalSites` and `doublingInternalSites` (RE report ll. 183–187, 349;
FS's spec §2.2, D1, D8). Generated here: nothing.

**Imports.** `CaseTyped.Recursion.Locations`, for `InternalSites`; `CaseTyped.Naturals.Targets`, for
`twoRayStar`, `valueA` and `valueB`, and through it N's signature and terms (`natSignature`,
`sortNat`, `sortTwo`, `zeroTerm`, `succTerm`). No calibration module.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Recursion

open SourceStellar
open Naturals

/-- **The internal site `k` of PAR and DBL**, `(4, [])` (S4.folds; supplied; ledger S4.folds; FS's
spec §2.2 and D8, ".address (n, []) with n ≥ 4"): off the roots `0` to `3`, the arrows' and the
cut's. No choice. -/
def loopSite : StableSite := .address (4, [])

/-- **PAR, parity by interaction** (S4.folds; supplied; ledger S4.folds; FS's spec §2.2 and D1; RE
report ll. 183–187, `fold(2, a, not)`; RE's `zoo.py`, `fold_parity`): at `{i : N, o : 2;
k : N × 2}`, the entry `[+i(y), −k(pair(y, a))]`, the exit `[+k(pair(0, x)), −o(x)]`, and the two
steps `[+k(pair(s y, a)), −k(pair(y, b))]` and `[+k(pair(s y, b)), −k(pair(y, a))]`. No choice. -/
def parityMember (i o k : StableSite) : RawConstellation signature :=
  RawConstellation.ofList
    [twoRayStar i k (.var 0) (pairTerm (.var 0) valueA),
     twoRayStar k o (pairTerm zeroTerm (.var 0)) (.var 0),
     twoRayStar k k (pairTerm (succTerm (.var 0)) valueA) (pairTerm (.var 0) valueB),
     twoRayStar k k (pairTerm (succTerm (.var 0)) valueB) (pairTerm (.var 0) valueA)]

/-- **DBL, doubling by interaction** (S4.folds; supplied; ledger S4.folds; FS's spec §2.2; RE report
ll. 183–187, `fold(N, 0, ss)`; RE's `zoo.py`, `doubling`): at `{i : N, o : N; k : N × N}`, the entry
`[+i(y), −k(pair(y, 0))]`, the exit `[+k(pair(0, x)), −o(x)]`, and the step
`[+k(pair(s y, x)), −k(pair(y, ss x))]`. No choice. -/
def doublingMember (i o k : StableSite) : RawConstellation signature :=
  RawConstellation.ofList
    [twoRayStar i k (.var 0) (pairTerm (.var 0) zeroTerm),
     twoRayStar k o (pairTerm zeroTerm (.var 0)) (.var 0),
     twoRayStar k k (pairTerm (succTerm (.var 0)) (.var 1))
       (pairTerm (.var 0) (succTerm (succTerm (.var 1))))]

/-- **PAR's internal sites**, `[(k, N × 2)]` (S4.folds; supplied; ledger S4.folds; FS's spec §9.5,
"K_par = [(k, .prod sortNat sortTwo)]"). No choice. -/
def parityInternalSites (k : StableSite) : InternalSites natSignature :=
  [(k, .prod sortNat sortTwo)]

/-- **DBL's internal sites**, `[(k, N × N)]` (S4.folds; supplied; ledger S4.folds; FS's spec §9.5,
"K_dbl = [(k, .prod sortNat sortNat)]"). No choice. -/
def doublingInternalSites (k : StableSite) : InternalSites natSignature :=
  [(k, .prod sortNat sortNat)]

end TranscendentalSyntax.MLL.CaseTyped.Recursion
