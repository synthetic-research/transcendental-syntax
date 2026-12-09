import Experiments.CaseTyped.Recursion.Universe
import Experiments.CaseTyped.Recursion.ParityDoubling

/-!
# E-rec's contracts: termination from a fixed closed input, and the location contract

The case-typed regime R_c⁺ (#58, question I, P4: recursion by interaction) is an experimental
alternative in the blueprint's sense (role X): semantics that the sources do not define, not ES2022
as printed; (c) stays the established reconstruction in the main library. This module states, for
review before any proof, the two contracts that the review of #585 asks for before the proof
tranche (porter P4R, wave 6): the scope of termination (its item 1) and the location contract (its
item 3). Every target is a `def … : Prop`: **nothing is proved here**, and nothing here is a
hypothesis of any definition.

**What it states.**
- *Termination, reachable from a fixed closed input* (the review's item 1). #576's bar, "absence of
  spurious/divergent executions", is read as the absence of divergence reachable from a fixed
  closed input, the claim the review calls sensible here, not as global normalisation, which it
  calls not warranted. The targets are on forward interaction (`RunStep`, `RunSteps` and
  `InfiniteRun`, in `CaseTyped.Recursion.Class`), whose definitions assume no termination.
  - `parityMemberTerminates`, `doublingMemberTerminates`: from the numeral `n` at the input, no
    infinite run, and every step sequence has at most `n + 2` steps: the entry, `n` recursive steps
    and the exit (FS's spec §4.3: "The run halts after n + 2 member vertices for every n").
  - `runClassTerminates`: on the run class, from every closed value at the input, no infinite run
    and a bound on every step sequence. It is what the class's finite run gives with (S3) and (S4),
    stated, not assumed.
- *The location contract* (the review's item 3), before composition. Every member's internal sites
  are off the interface and declared once (`OffInterface`, `DeclaredOnce`, both asked by `B_rec`);
  the stronger freshness `InternalApart` is asked only of initial allocations and relocations
  (`CaseTyped.Recursion.Locations`). On it:
  - `recPoleAtRecLocation`: at a member's own location, `recPole`, an existential over the lists
    that present the location, is the member's pole `PShRec` at its sites: it observes no more.
  - `recPoleRelocate`: `recPole` is invariant under a relocation of the internal sites that fixes
    the input and the output, so the observed pole does not depend on where the private sites are.

**What it proves.** Nothing: every target is a statement, for review before its proof.

**Source contract.**
- The review of #585, item 1: `RunClass` "assumes a finite `RunFrom` for each closed input and
  excludes `SolvableCycle`"; "absence of a solvable finite cycle does not imply absence of an
  infinite computation"; "State whether #576's bar means absence of divergence reachable from a
  fixed closed input (the sensible claim here) or global normalization (not warranted). For the
  former, add a precise operational successor/reachability predicate and a theorem excluding
  infinite reachable runs for PAR and DBL, or a bound on every reachable step sequence (n recursive
  steps, plus entry/exit). Do not assume the desired termination in a definition."
- #576's review: "account for saturation, uniqueness/multiplicity and absence of spurious/divergent
  executions".
- FS's spec (`evidence/recursion-FS/spec.md` on the evidence branch at 63c0243b): §4.2 (no correct
  member cycle, by the occurs check on the counter), §4.3 (the run lemmas, by induction on the
  counter; "The run halts after n + 2 member vertices for every n"), §4.4 (no SCT) and §9.7, D6.
- RE's report (`evidence/judgment-P1/RE/final-report.md` at 934b2761), ll. 126–137: the run lemma
  (L1) and (L4), every run halting at `o` or stuck, which SCT's soundness gave there; l. 5, "K is a
  finite set of internal case-typed sites", a set, which the list of `CaseTyped.Recursion.Locations`
  presents with each site once.
- The review of #585, item 3: "Make the location contract explicit before proving composition …
  add a relocation/recPole invariance target. The existential presentation in recPole must not
  broaden the observed pole."
- FS's spec §1.8, item 5 (`≃_in` compares members whose internal sites differ, as DBL's and DBL2's),
  and §9.7, D8 (the internal sites and the relocations).

**What is not claimed.**
- *Global normalisation.* Termination is claimed of what a fixed closed input reaches, and of
  nothing else. The review's boundary example, by hand: at `{i : N, o : N; k : N}`, the entry and
  exit arrow `[+i(x), −o(x)]` beside the private star `[+k(x), −k(s(x))]` satisfies the run class's
  conditions (head and tail, finite support, determinacy, a caller and a head at `k`, one output
  key, disjoint guards, no solvable member cycle, since around a cycle `x = sᵐ(x)` has no finite
  solution, and a run from every closed input, with `e c = c`). Yet it has an infinite run from the
  state `(k, 0)`, through `(k, s(0))`, `(k, s(s(0)))`, …, a state that no closed input reaches. So
  `runClassTerminates` bounds the reachable runs, and no target bounds the others. Nor is there a
  uniform bound for PAR and DBL: `n + 2` grows with the input, and from a generic point at the input
  their correct finite diagrams have every length (`parityMemberGenericRejected`).
- SCT (FS's D6, with this termination scope): termination is per member, by the counter's descent
  (FS's spec §§4.2–4.4). Lee, Jones and Ben-Amram's size-change principle (POPL 2001), which tells
  finite cyclic configurations from infinite descending or ascending call sequences, is not
  formalised.
- That a bounded step sequence is a diagram, or that the runs are the pole's diagrams: those are the
  census targets of `CaseTyped.Recursion.Targets` (`closedPointCensus`, `runClassPath`).
- *Of the location contract*: that `≃_in` is invariant under relocation, or anything about two
  arbitrary members' composite. The composition targets (`cutUnionPre`, `cutUnionPost`,
  `cutUnionCongr`) compose a member with case-defined arrows, on either side only.

**Reading choices.**
- *A step sequence's length counts member stars*: the entry and the exit are steps, as the stars
  that FS's §4.3 counts are, so PAR and DBL take `n + 2` steps from the numeral `n`.
- *The bound and the infinite run are both stated*: the bound implies that no run is infinite; the
  review asks for either, and the infinite run is the divergence it names.
- *The run class's bound is existential*: its length is its run's, which `RunFrom`, a proposition,
  does not carry.
- *Relocation fixes the interface and moves the member only*: the tests are interface tests, which
  a relocation fixing `(0, [])` and `(1, [])` leaves in place; the relocated sites are
  `InternalSites.relocate`'s, sorts kept.
- *Both hypotheses of the location targets are the member's contract*: off the interface and
  declared once, as `B_rec` asks.

**Choice.** By the axiom probe, the termination targets and `recPoleAtRecLocation` use no
`Classical.choice` (`propext` and `Quot.sound` only); `recPoleRelocate` uses it, through
`SiteRelocation.relocate`, which renames colours by choice.

**Ledger** (plan §4). Scope: recursion. Targets (generated, lean target until their proofs):
`parityMemberTerminates`, `doublingMemberTerminates` and `runClassTerminates` (G4.runs);
`recPoleAtRecLocation` and `recPoleRelocate` (G4.CIR). Supplied here: nothing.

**Imports.** `CaseTyped.Recursion.Universe`, for E-rec's pole at a location (`recPole`, `PShRec`),
and through it the run class, forward interaction and the location contract
(`CaseTyped.Recursion.Class`, `CaseTyped.Recursion.Locations`);
`CaseTyped.Recursion.ParityDoubling`, for the members, and through it N's numerals
(`CaseTyped.Naturals.Targets`). No calibration module, and no proofs module of the base.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Recursion

open SourceStellar
open Naturals

/-! ## Item 1: termination, reachable from a fixed closed input -/

/-- **The statement: PAR terminates from every numeral, within `n + 2` steps** (target; ledger
G4.runs, given S0.*, S3.N and S4.folds; the review of #585, item 1; FS's spec §4.3, "The run halts
after n + 2 member vertices for every n", §4.2 and D6): from the numeral `n` at the input, PAR has
no infinite run of forward interaction, and every step sequence has at most `n + 2` steps, the
entry, `n` steps at `k` and the exit. Only what `n` reaches is bounded: not global normalisation.
Not proved here. -/
def parityMemberTerminates : Prop :=
  ∀ n : Nat,
    ¬ InfiniteRun (parityMember (rootSite 0) (rootSite 1) loopSite) (rootSite 0, numeral n) ∧
      ∀ m st, RunSteps (parityMember (rootSite 0) (rootSite 1) loopSite) m
        (rootSite 0, numeral n) st → m ≤ n + 2

/-- **The statement: DBL terminates from every numeral, within `n + 2` steps** (target; ledger
G4.runs, given S0.*, S3.N and S4.folds; the review of #585, item 1; FS's spec §4.3, §4.2 and D6):
as `parityMemberTerminates`, for DBL. Not proved here. -/
def doublingMemberTerminates : Prop :=
  ∀ n : Nat,
    ¬ InfiniteRun (doublingMember (rootSite 0) (rootSite 1) loopSite) (rootSite 0, numeral n) ∧
      ∀ m st, RunSteps (doublingMember (rootSite 0) (rootSite 1) loopSite) m
        (rootSite 0, numeral n) st → m ≤ n + 2

/-- **The statement: on the run class, every closed input terminates** (target; ledger G4.runs,
given S0.*, S3.N and S4.int; the review of #585, item 1; FS's spec §4.1, "its run from c halts", and
§4.4): for a member of the run class at `{i : A, o : B; K}`, from every closed value `c` of `A` at
the input there is no infinite run, and the step sequences are bounded. The class's run is finite
and, by (S3) and (S4), the only one, since at a closed payload at most one head matches and the
next payload is closed; a target, so that no definition assumes it. It bounds what `c` reaches
only: the boundary example of this module's header is in the class and diverges elsewhere. Not
proved here. -/
def runClassTerminates : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (A : CaseSort natSignature.Base)
    (K : InternalSites natSignature) (M : RawConstellation signature)
    (e : Term signature → Term signature), κ a = some A → RunClass κ a b K M e →
      ∀ c, IsValue natSignature A c →
        ¬ InfiniteRun M (rootSite 0, c) ∧ ∃ N, ∀ m st, RunSteps M m (rootSite 0, c) st → m ≤ N

/-! ## Item 3: the location contract -/

/-- **The statement: at a member's own location, E-rec's pole is its pole at its internal sites**
(target; ledger G4.CIR, given S0.*, S3.N, S4.int and S4.convB; the review of #585, item 3: "The
existential presentation in `recPole` must not broaden the observed pole"): for internal sites `K`
off the interface and declared once, `recPole` at `recLocation κ a b K`, `PShRec` at some list that
presents this location, is `PShRec` at `K`. So `EquivInRec`, which reads `recPole` at each member's
location, reads each member's own pole. Both hypotheses are needed: a list with a site at the
interface, or with a repeated site, presents the location of another list, and is not `B_rec`'s.
Not proved here. -/
def recPoleAtRecLocation : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (K : InternalSites natSignature)
    (M T : RawConstellation signature), OffInterface K → DeclaredOnce K →
      (recPole κ a b (recLocation κ a b K) M T ↔ PShRec κ a b K M T)

/-- **The statement: E-rec's pole is invariant under relocation** (target; ledger G4.CIR, given
S0.*, S3.N, S4.int and S4.convB; the review of #585, item 3: "add a relocation/recPole invariance
target"): for internal sites `K` off the interface and declared once, and a relocation `ρ` that
fixes the input and the output, the member relocated by `ρ`, at the relocated sites, gets the
verdict that the member gets at `K`, against every test, which `ρ` does not move. So the pole does
not depend on where the private sites are: the premise of comparing members at different internal
sites (`EquivInRec`) and of relocating a composite's factors. Not proved here. -/
def recPoleRelocate : Prop :=
  ∀ (κ : Nat → Option (CaseSort natSignature.Base)) (a b : Nat) (K : InternalSites natSignature)
    (ρ : SiteRelocation) (M T : RawConstellation signature),
    ρ.map (rootSite 0) = rootSite 0 → ρ.map (rootSite 1) = rootSite 1 → OffInterface K →
      DeclaredOnce K →
        (recPole κ a b (recLocation κ a b (InternalSites.relocate ρ K)) (ρ.relocate M) T ↔
          recPole κ a b (recLocation κ a b K) M T)

end TranscendentalSyntax.MLL.CaseTyped.Recursion
