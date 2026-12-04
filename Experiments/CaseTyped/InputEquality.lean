import Experiments.CaseTyped.Behaviours

/-!
# R_c⁺: the input equality `≃_in`, shared by the extensions P2 and P4 (S5)

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module holds ET's supplied item (S5), the input equality
`≃_in`, in the shared scope that the R_c⁺ Lean plan sets for it (issuecomment-7284732686, the module
row l. 779, "InputEquality (shared) | Behaviours | ≃_in"): the empty type P2 (the row E-0, l. 134)
and the recursion extension P4 (the row E-rec, l. 136, "Convention (b) with ≃_in") both read it.
Statement first: a definition, and the first target of P2's order (l. 659, "the shared ≃_in:
≃_c ⇒ ≃_in by probe inclusion"), **with no proof**.

**What it defines.**
- *The input observer* `[−i(c)] ⊎ T` (`inputObserver`): a closed point at the input, beside a test
  `T` at the output.
- *The input equality* (`EquivIn`, S5): at a location `L` with the input `i` of sort `A` and the
  output `o` of sort `B`, `f ≃_in g` when `f` and `g` get the same verdict under `P_sh` against
  `[−i(c)] ⊎ T` for every closed value `c` of `A` and every interface test `T` at `{o : B}`, blank
  stars and pads included. At an uninhabited `A` it relates every pair: there is no `c`.
- *Its form at the arrows' placement* (`ArrowEquivIn`), at `⊢ A^⊥, B` with `κ a = some A` and
  `κ b = some B`: the input `(0, [])` and the output `(1, [])`.

**What it states.** `equivCImpliesEquivIn` (P2's item 1, "≃_c ⇒ ≃_in by probe inclusion"): at a
location where the input and the output are distinct case-typed sites, every input observer is an
interface test of the location, so `≃_c` implies `≃_in`. Not proved here.

**Source contract.** ET's record (issuecomment-7237443079), §1, l. 27: "(S5) ≃_in, for the members
layer. It is equality of verdicts against [−p(c)] ⊎ T, for every closed c ∈ V_A and every typed
interface test T at {q}"; ET's report (evidence/judgment-P1/ET), §1.1, l. 96, "(S5) ≃_in, for the
layer of members only (§1.3)", and §1.3, R5, l. 161: "At {p : A, q : B}, f ≃_in g iff f and g get
the same verdict against [−p(c)] ⊎ T for every closed c ∈ V_A and every typed interface test T at
{q}, blank stars and pads included. At uninhabited A it relates every pair", with R5 (a), l. 164,
"≃_c ⊆ ≃_in is immediate"; VET's report, §1.3 (d), ll. 206–215, and VET's record
(issuecomment-7238094827), §3, ll. 59–62, for the congruence gap at uninhabited domains, which no
statement here touches. ET §2 lists `≃_in` as supplied (ll. 350–374: "≃_in, for the members layer").

**What is not claimed.** That `≃_in` is generated: it is supplied (S5). That it is a congruence, under
any execution (ET's R5 (d), with VET's repair at uninhabited domains), that it agrees with `≃_c` on
R_c-shaped candidates (R5 (a)), that it is strictly coarser off them (R5 (c)), or that it is
equality of incarnations (R5 (b)): none is stated here. No closure of P2, P4 or C3.

**Choices made here, where the sources leave them open.**
- *General locations.* `EquivIn` takes the location, the input with its sort and the output with
  its sort, so that P4's arrows, which live at the same placement, read it unchanged; P2's arrows
  read it through `ArrowEquivIn`.
- *"Every typed interface test T at {q}"* is the tests' universe at `{o : B}` (`TestUniverse`,
  typed with finite support and no internal links), and the verdict is `P_sh` at `L` (`PSh`), as
  `EquivC` reads it.
- *The observer is a union*, `(point i c).disjointUnion T`, the point's star first, as the base
  writes unions of a member and a test (`pairUnion`).

**Choice.** No `Classical.choice`: `inputObserver`, `EquivIn`, `ArrowEquivIn` and the statement
`equivCImpliesEquivIn`.

**Ledger** (plan §4). Scope: shared-input. Supplied here: S2.in, `EquivIn` and `ArrowEquivIn` (ET
record §1, l. 27; ET report l. 96, l. 161). Support: `inputObserver` (S2.in). Target (generated, lean
target until its proof): `equivCImpliesEquivIn` (G1.eqc, given S0.* and S2.in: no G2 item names a
comparison of equalities, and G1.eqc is the generated item of the equality on arrows). Generated
here: nothing else.

**Imports.** `CaseTyped.Behaviours`: `EquivC`, `arrowLocation`, and through it `PSh`,
`TestUniverse`, `Location`, `point` and `IsValue`. No module of an extension.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

section Definitions

variable {S : SortSignature}

/-- **The input observer `[−i(c)] ⊎ T`** (support; ledger S2.in; ET report l. 161): the closed
point `[−i(c)]` at the input, beside the test `T`, the point's star first. No choice. -/
def inputObserver (i : StableSite) (c : Term signature) (T : RawConstellation signature) :
    RawConstellation signature :=
  (point i c).disjointUnion T

/-- **The input equality `f ≃_in g`** (S5; supplied; ledger S2.in; ET record §1, l. 27; ET report
§1.1, l. 96, and §1.3, R5, l. 161): at the location `L`, with the input `i` of sort `A` and the
output `o` of sort `B`, `f` and `g` get the same verdict under `P_sh` against `[−i(c)] ⊎ T`
(`inputObserver`) for every closed value `c` of `A` and every interface test `T` at `{o : B}`,
blank stars and pads included. At an uninhabited `A` it relates every pair. No choice. -/
def EquivIn (L : Location S) (i : StableSite) (A : CaseSort S.Base) (o : StableSite)
    (B : CaseSort S.Base) (f g : RawConstellation signature) : Prop :=
  ∀ c, IsValue S A c → ∀ T, TestUniverse (Location.single o B) T →
    (PSh L f (inputObserver i c T) ↔ PSh L g (inputObserver i c T))

/-- **`≃_in` at the arrows' placement** `⊢ A^⊥, B` (S5; supplied; ledger S2.in; ET report §1.3, R5,
l. 161, "At {p : A, q : B}"): `EquivIn` at `arrowLocation κ a b`, with the input `(0, [])` of sort
`A` and the output `(1, [])` of sort `B`. No choice. -/
def ArrowEquivIn (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (A B : CaseSort S.Base)
    (f g : RawConstellation signature) : Prop :=
  EquivIn (arrowLocation κ a b) (.address (0, [])) A (.address (1, [])) B f g

end Definitions

/-- **The statement: `≃_c` implies `≃_in`, by probe inclusion** (target; ledger G1.eqc, given S0.*
and S2.in; the plan's P2 order, l. 659, "the shared ≃_in: ≃_c ⇒ ≃_in by probe inclusion"; ET report
§1.3, R5 (a), l. 164, "≃_c ⊆ ≃_in is immediate"), over every sort signature: at a location `L` whose
input `i` and output `o` are distinct case-typed sites, of sorts `A` and `B`, every input observer
`[−i(c)] ⊎ T` is an interface test at `L`, so two constellations that are `≃_c` at `L` are `≃_in`.
The sites must differ: at `i = o` the point would face the test's `+` rays. Not proved here. -/
def equivCImpliesEquivIn : Prop :=
  ∀ (S : SortSignature) (L : Location S) (i o : StableSite) (A B : CaseSort S.Base),
    L.CaseTypedAt i A → L.CaseTypedAt o B → i ≠ o →
      ∀ f g, EquivC L f g → EquivIn L i A o B f g

end TranscendentalSyntax.MLL.CaseTyped
