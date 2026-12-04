import Experiments.CaseTyped.Recursion.Locations

/-!
# E-rec: the class `B_rec`, its properties, runs, member cycles and the run class

The case-typed regime R_c⁺ (#58, question I, P4: recursion by interaction) is an experimental
alternative in the blueprint's sense (role X): semantics that the sources do not define, not ES2022
as printed; (c) stays the established reconstruction in the main library. This module carries the
first of P4's items (the R_c⁺ Lean plan, issuecomment-7284732686, the P4 order, item 1: `B_rec`),
statement first, as agent FS's specification lays it out (#58 record 7411227784; FS's spec §9.4,
`evidence/recursion-FS/spec.md` on the evidence branch at 63c0243b), with the syntax of a run and
of a member cycle and the run class on which FS's closed-point census is stated. Definitions only.

**What it defines.**
- *(S2) up to pads* (`HeadTail`): a star has one `+` site ray, its head, at the input `(0, [])` or
  at an internal site; one `−` site ray, its tail, at an internal site or at the output `(1, [])`;
  and every other ray a pad, a plain term (the base's `IsArrowStar` between the two sites).
- *`B_rec`* (`BRec`): RE's class at the location `{i : A, o : B; K}`: the internal sites off the
  interface (`OffInterface`), finite support, typed at `recLocation`, (S2) up to pads, (S4) the
  heads' guards at one site pairwise non-unifiable, (S6) a tail and (S7) a head at every internal
  site.
- *RE's properties, not universe clauses*: (S3) determinacy, every variable of a star's tail in its
  head's payload (`RecDeterminate`); exhaustiveness at the input and at every internal site
  (`ExhaustiveAtSites`, the base's `ExhaustiveAt` at each).
- *B10 with the first waiver* (`RecSplitsWellShaped`): the base's split shape
  (`SplitsWellShaped`) on one side, its even-profile clause asked only of splits at sites that are
  not internal.
- *A run* (`RunFrom`, FS's D14: syntax only): a chain of stars, each head matching the payload that
  the previous tail produced, from a payload at a site to the value at the output.
- *A solvable member cycle* (`SolvableCycle`): stars in a cycle, each tail at the next head's site,
  whose link equations are jointly solvable, each star's variables apart.
- *One output key* (`OneOutputKey`): the member's `−` rays at the output lie in one star or in the
  alternatives of one split, so a consumer at the output faces one skeleton key.
- *The run class* (`RunClass`): FS's §4.1 hypotheses: `B_rec`, (S3), B10 with the first waiver, one
  output key, no solvable member cycle, and a run from every closed input to its output `e c`, a
  closed value of the output's sort, the sorts read from the typing (`IsValueAt`).

**What it proves.** Nothing: the statements about these are `CaseTyped.Recursion.Targets`'.

**Source contract.**
- RE's report (`evidence/judgment-P1/RE/final-report.md` at 934b2761), ll. 58–66, E1.1, `B_rec(L)`:
  "(S2) every star has exactly two rays: a head: a + ray at i or at some k ∈ K; a tail: a − ray at
  some k ∈ K or at o" (ll. 59–61), "There are no pads" (l. 63), "(S4) at each site, the heads'
  guards are pairwise non-unifiable" (l. 64), "(S6) every internal site has a caller (a tail
  there)" (l. 65), "(S7) every internal site has a head" (l. 66); ll. 68–71, "Properties, not
  universe clauses: (S3) determinacy: vars(tail) ⊆ vars(head); (S5) SCT (§2.2); exhaustiveness of
  every split"; ll. 93–98, the three relaxations of H3_c, the first "the even-split clause becomes
  (S2)"; ll. 126–137, the run lemma (L1), the structure (L2) and no correct member cycle (L3).
- VR's record (issuecomment-7240128805), l. 84, and VR's report (`evidence/judgment-P1/VR/
  final-report.md`), l. 307: "E5: read (S2) up to pads. Pads never link and are invisible to
  shadows".
- RJ's report (`evidence/judgment-P1/RJ/final-report.md`), ll. 23–26: is-even's three relaxations,
  "An entry-star variant removes" the third.
- FS's spec: §1.2 (B_rec up to pads), §2.4 (the two waivers the slice needs, both at internal
  sites), §4.1 (the census's hypotheses), §4.2 (no correct member cycle), §4.3 (the runs), §6.2
  (one output key), §9.4 (the sketches of `HeadTail`, `BRec`, `RecDeterminate`, `RunFrom`,
  `SolvableCycle`, `OneOutputKey` and `RunClass`) and §9.7, D6 (no SCT), D7 (pads) and D14
  (`RunFrom`, support only).

**What is not claimed.** That any of these is generated: `B_rec` and the waiver are supplied
(S4.int). SCT is not defined (FS's D6): the slice proves termination and the absence of a correct
member cycle per member. No fold, no fold equation, no initiality and no closure of any gate.
That a run is a diagram, or that the run class's members are members: those are the targets
`closedPointCensus` and `runClassMember`.

**Choices made here, where the sources leave them open.**
- *(S2) up to pads* reads a pad as a plain ray, as the base's arrow stars do (`IsArrowStar`); pads
  never link under the typed duality, which relates site rays only (`DualC`).
- *(S4)* compares the `+` rays at one site of two distinct stars (`GuardAt`); under (S2) these are
  the heads.
- *(S6) and (S7)* ask a `−` and a `+` site ray at every internal site (`HasSiteRay`).
- *(S3)* is read on every `+` and `−` site ray of a star, which (S2) makes its head and its tail.
- *Exhaustiveness* is the base's `ExhaustiveAt` at the input, of the input's sort, and at each
  internal site, of its sort in `K`.
- *A run* matches a head's guard against the payload by a substitution, with no sort asked: the
  census reads it at closed payloads, where (S3) makes the next payload closed. Its last star has
  its tail at the output; every earlier tail is elsewhere.
- *A member cycle* is indexed by `Fin (m + 1)`, the next index taken modulo `m + 1`, so a star whose
  head is linked to its own tail is a cycle of length one, which B13 allows (FS's spec §4.2).
- *One output key* is FS's "the member's −o tails lie in one split's alternatives or in one star",
  with the base's alternatives (`IsAlternative`) and R00's `HoldsSite` at the sign `−`.
- *Sorts are read from the typing `κ`*, as the base's sequents read them (`arrowSequent κ a b`):
  "a closed value of the input's sort" is a closed value of the sort that `κ` gives the atom `a`
  (`IsValueAt`), and FS's signatures (`RunClass κ a b K M e`) are kept.

**Choice.** No `Classical.choice` (the axiom probe): every definition here is choice-free.

**Ledger** (plan §4). Scope: recursion. Supplied here: S4.int, `HeadTail`, `BRec` and
`RecSplitsWellShaped` (RE report ll. 58–66, 93–98; VR report l. 307; FS's spec §§1.2, 2.4). Support:
`RecDeterminate` and `ExhaustiveAtSites` (S4.int; RE report ll. 68–71); `RunFrom` and
`SolvableCycle` (G4.runs; FS's spec §§4.2–4.3, D14); `IsValueAt`, `OneOutputKey` and `RunClass`
(G4.CIR; FS's spec §§4.1, 6.2). Generated here: nothing.

**Imports.** `CaseTyped.Recursion.Locations`, for the internal sites and `recLocation`; through it
`CaseTyped.Execution` (`IsArrowStar`), `CaseTyped.Constellations` (`GuardAt`, `IsAlternative`,
`EvenProfiles`, `Typed`, `ExhaustiveAt`), `CaseTyped.Targets` (`rootSite`), and R00's `HasSiteRay`,
`HoldsSite`, `Unifiable` and `siteRay`. No calibration module, and no proofs module of the base.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Recursion

open SourceStellar

variable {S : SortSignature}

/-! ## `B_rec` (S2, S4, S6, S7), with (S2) up to pads -/

/-- **(S2) up to pads: a head and a tail** (S4.int; supplied; ledger S4.int; RE report ll. 59–61;
VR report l. 307, "read (S2) up to pads"; FS's spec §1.2, §9.4, D7): one `+` site ray, at the input
`(0, [])` or at an internal site; one `−` site ray, at an internal site or at the output `(1, [])`;
every other ray a pad, a plain term. No choice. -/
def HeadTail (K : InternalSites S) (s : RawStar signature) : Prop :=
  ∃ (h t : StableSite) (π u : Term signature), (h = rootSite 0 ∨ IsInternal K h) ∧
    (IsInternal K t ∨ t = rootSite 1) ∧ IsArrowStar h t s π u

/-- **`B_rec` at `{i : A, o : B; K}`** (S4.int; supplied; ledger S4.int; RE report ll. 58–66, E1.1,
with (S2) up to pads, VR report l. 307; FS's spec §9.4): the internal sites private, finite
support, typed at `recLocation`, and RE's clauses (S2), (S4), (S6) and (S7). (S1), typing, is in
RE's code only (`shape_check`; FS's spec §1.2). No choice. -/
structure BRec (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S)
    (M : RawConstellation signature) : Prop where
  /-- The internal sites are off the interface (RE report l. 5: "internal case-typed sites"). -/
  offInterface : OffInterface K
  /-- Finite support. -/
  support : ∃ N, M.SupportBelow N
  /-- Typed at `{i : A, o : B; K}`. -/
  typed : Typed S (recLocation κ a b K) M
  /-- (S2), up to pads: a head and a tail. -/
  headTail : ∀ k s, M k = some s → HeadTail K s
  /-- (S4): at each site, the heads' guards of two stars are not unifiable. -/
  disjoint : ∀ k k' ℓ p p' g g', k ≠ k' → GuardAt M k ℓ p g → GuardAt M k' ℓ p' g' →
    ¬ LocalisedStellar.Unifiable g g'
  /-- (S6): every internal site has a caller, a tail there. -/
  callers : ∀ ℓ, IsInternal K ℓ → LocalisedStellar.HasSiteRay M false ℓ
  /-- (S7): every internal site has a head. -/
  heads : ∀ ℓ, IsInternal K ℓ → LocalisedStellar.HasSiteRay M true ℓ

/-! ## RE's properties, not universe clauses: (S3) and exhaustiveness -/

/-- **(S3), determinacy: every variable of a tail occurs in its head** (support; ledger S4.int; RE
report ll. 68–71, "(S3) determinacy: vars(tail) ⊆ vars(head)"; FS's spec §9.4): for every `+` site
ray and every `−` site ray of a star of `M`, which (S2) makes its head and its tail. No choice. -/
def RecDeterminate (M : RawConstellation signature) : Prop :=
  ∀ k s, M k = some s → ∀ (p q : Fin s.1) (h t : StableSite) (π u : Term signature),
    s.2 p = LocalisedStellar.siteRay true h π → s.2 q = LocalisedStellar.siteRay false t u →
      ∀ x, u.HasVar x → π.HasVar x

/-- **Exhaustive at the input and at every internal site** (support; ledger S4.int; RE report
ll. 68–71, "exhaustiveness of every split"; FS's spec §9.4, `ExhaustiveAtSite`, and §9.5, item 1,
"exhaustive at every site"): every closed value of the input's sort, the sort `κ a`, is an instance
of a head's guard at the input, and every closed value of an internal site's sort, of one at that
site (the base's `ExhaustiveAt`, at `{i : A, o : B; K}`). No choice. -/
def ExhaustiveAtSites (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S)
    (M : RawConstellation signature) : Prop :=
  (∀ A, κ a = some A → ExhaustiveAt S (recLocation κ a b K) (rootSite 0) A M) ∧
    ∀ ℓ τ, (ℓ, τ) ∈ K → ExhaustiveAt S (recLocation κ a b K) ℓ τ M

/-! ## B10 with the first waiver: the even-profile clause off the internal sites -/

/-- **B10 on one side, with the even-profile clause waived at the internal sites** (S4.int;
supplied; ledger S4.int; the first of the two waivers, FS's spec §2.4, "(1) the even-profile
clause waived for the split at k"; RE report ll. 93–98, "the even-split clause becomes (S2)"; RJ
report ll. 23–26; the plan, l. 136, "B10's even-split clause"): the base's split shape
(`SplitsWellShaped`), one guard per alternative, pairwise non-unifiable guards and one split per
star, with even profiles asked only of the alternatives of a split at a site that is not internal.
No choice. -/
structure RecSplitsWellShaped (L : Location S) (K : InternalSites S)
    (Φ : RawConstellation signature) : Prop where
  /-- One `+` ray at `d` in each alternative. -/
  oneGuard : ∀ k d, IsAlternative L Φ k d → ∀ p p' g g', GuardAt Φ k d p g → GuardAt Φ k d p' g' →
    p = p'
  /-- Pairwise non-unifiable guards. -/
  disjoint : ∀ k k' d, IsAlternative L Φ k d → IsAlternative L Φ k' d → k ≠ k' →
    ∀ p p' g g', GuardAt Φ k d p g → GuardAt Φ k' d p' g' → ¬ LocalisedStellar.Unifiable g g'
  /-- One split per star. -/
  oneSplit : ∀ k d d', IsAlternative L Φ k d → IsAlternative L Φ k d' → d = d'
  /-- Even profiles, at a split whose site is not internal. -/
  even : ∀ k k' d s s', ¬ IsInternal K d → IsAlternative L Φ k d → IsAlternative L Φ k' d →
    Φ k = some s → Φ k' = some s' → EvenProfiles s s'

/-! ## Runs and member cycles, as syntax -/

/-- **A run from the payload `u` at the site `ℓ` to the value `v` at the output** (support; ledger
G4.runs; FS's spec §9.4 and D14, "RunFrom, support only"; §4.3; RE report l. 126, the run lemma
(L1)): a chain of stars of `M`, each an arrow star from its head to its tail (`IsArrowStar`, pads
allowed), whose head's guard is matched to the current payload by a substitution; the next payload
is its tail's under that substitution. The last star's tail is at the output `(1, [])`, and its
payload there is `v`. No function is supplied: the census (`closedPointCensus`) is to show that the
pole's diagrams are the runs. No choice. -/
inductive RunFrom (M : RawConstellation signature) :
    StableSite → Term signature → Term signature → Prop where
  /-- The last star: its head at `ℓ` matches `u`, its tail is at the output. -/
  | exit {ℓ : StableSite} {u : Term signature} {k : Nat} {s : RawStar signature}
      {π t : Term signature} {σ : Nat → Term signature} :
      M k = some s → IsArrowStar ℓ (rootSite 1) s π t → Term.subst σ π = u →
        RunFrom M ℓ u (Term.subst σ t)
  /-- A step: its head at `ℓ` matches `u`, its tail at `ℓ'`, not the output, carries the next
  payload. -/
  | step {ℓ ℓ' : StableSite} {u v : Term signature} {k : Nat} {s : RawStar signature}
      {π t : Term signature} {σ : Nat → Term signature} :
      M k = some s → IsArrowStar ℓ ℓ' s π t → ℓ' ≠ rootSite 1 → Term.subst σ π = u →
        RunFrom M ℓ' (Term.subst σ t) v → RunFrom M ℓ u v

/-- **A solvable member cycle** (support; ledger G4.runs; FS's spec §4.2 and §9.4, "A cyclic chain
of member stars at internal sites whose link equations are solvable"; RE report l. 134, (L3)): stars
`k 0, …, k m` of `M`, the `j`-th an arrow star from `ℓ j` to `ℓ (j + 1)`, indices modulo `m + 1`,
whose link equations, the `j`-th tail's payload against the next head's, are jointly solvable,
each star's variables apart (one substitution `ξ j` each). At `m = 0` a star's head is linked to its
own tail. No choice. -/
def SolvableCycle (M : RawConstellation signature) : Prop :=
  ∃ (m : Nat) (k : Fin (m + 1) → Nat) (s : Fin (m + 1) → RawStar signature)
    (ℓ : Fin (m + 1) → StableSite) (π t : Fin (m + 1) → Term signature)
    (ξ : Fin (m + 1) → Nat → Term signature),
    (∀ j, M (k j) = some (s j)) ∧ (∀ j, IsArrowStar (ℓ j) (ℓ (j + 1)) (s j) (π j) (t j)) ∧
      ∀ j, Term.subst (ξ j) (t j) = Term.subst (ξ (j + 1)) (π (j + 1))

/-- **One output key** (support; ledger G4.CIR; FS's spec §6.2 and §9.4, "The member's −o tails lie
in one split's alternatives or in one star"; RE report ll. 93–98, the third relaxation, made vacuous
"by an entry-star or exit-star normal form"; RJ report l. 26): the stars of `M` with a `−` ray at
the output are one star, or all alternatives of one split. So a consumer at the output faces one
skeleton key, and the third relaxation is not needed. No choice. -/
def OneOutputKey (L : Location S) (M : RawConstellation signature) : Prop :=
  (∀ k k', LocalisedStellar.HoldsSite M (fun _ => false) k (rootSite 1) →
      LocalisedStellar.HoldsSite M (fun _ => false) k' (rootSite 1) → k = k') ∨
    ∃ d, ∀ k, LocalisedStellar.HoldsSite M (fun _ => false) k (rootSite 1) → IsAlternative L M k d

/-! ## The run class -/

/-- **`x` is a closed value of the sort that `κ` gives the atom `a`** (support; ledger G4.CIR): of
the input's sort at `a`, of the output's at `b`, as the base's sequents read the sorts through `κ`.
No choice. -/
def IsValueAt (κ : Nat → Option (CaseSort S.Base)) (a : Nat) (x : Term signature) : Prop :=
  ∃ A, κ a = some A ∧ IsValue S A x

/-- **The run class** (support; ledger G4.CIR; FS's spec §4.1 and §9.4, "§4.1's hypotheses, and the
outputs"), at `{i : A, o : B; K}`, with the outputs `e`: `M` is in `B_rec`, determinate (S3), its
splits are B10's with the first waiver, its output rays are one key, it has no solvable member
cycle, and from every closed value `c` of `A` at the input there is a run to `e c`, a closed value
of `B`, `A` and `B` the sorts that `κ` gives `a` and `b`. `e` is a parameter: the census, not this
definition, is to read it off the pole. No choice. -/
structure RunClass (κ : Nat → Option (CaseSort S.Base)) (a b : Nat) (K : InternalSites S)
    (M : RawConstellation signature) (e : Term signature → Term signature) : Prop where
  /-- `B_rec`. -/
  brec : BRec κ a b K M
  /-- (S3). -/
  determinate : RecDeterminate M
  /-- B10 with the even-profile clause waived at the internal sites. -/
  splits : RecSplitsWellShaped (recLocation κ a b K) K M
  /-- One output key. -/
  oneOutputKey : OneOutputKey (recLocation κ a b K) M
  /-- No solvable member cycle. -/
  noCycle : ¬ SolvableCycle M
  /-- A run from every closed input to its output, a closed value of `B`. -/
  runs : ∀ c, IsValueAt κ a c → RunFrom M (rootSite 0) c (e c) ∧ IsValueAt κ b (e c)

end TranscendentalSyntax.MLL.CaseTyped.Recursion
