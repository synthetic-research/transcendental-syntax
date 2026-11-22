# C3 study note: can the located semantics characterise MLL without MIX?

*2026-11-20, main `b98ff8c`. Raised by #329's review (section 3) and #331's review. Every claim is labelled* Lean (name), *by hand or open. The source is ES2022, with pp. 43–45 and 56–57 rendered and checked.*

## 1. What the source does for MLL

- **Def 5.1 (p. 44).** `Φ₁ ⊥¹_A Φ₂` means `|Ex_A(Φ₁ ⊎ Φ₂)| = 1`. `Φ₁ ⊥^R_A Φ₂` means `Ex(Φ₁ ⊎ Φ₂) = {Roots(Φ₁ ⊎ Φ₂)}`, where `Roots` is the star of uncoloured rays. Neither restricts the universe. Under both, `∅ ⊥ ∅` fails, since `Ex(∅)` has no star. *By hand.*
- **How Thm 4.31 (p. 43) sees connectedness.** The test beside the vehicle is deterministic and exact (Cor 4.29). By Lemma 3.14 each connected component executes on its own. Without cuts every component carries conclusions (Prop 4.30), and a tree component yields one star made of its conclusion rays `p_v(X)`. So `k` components give `k` distinct stars, and "one star equal to `[p_{v₁}(X),…,p_{vₙ}(X)]`" says connected and acyclic. *By hand.* The roots do real work here: they make each component's star distinct and non-empty, so even a count of the *set* of entries sees the components. The library proves this:
  - counting classes: *Lean* (`correctMLL_iff_passesTest`, `forest_connected_iff_orthogonalOneClasses`, `correctMLL_iff_orthogonalRootsClasses`);
  - on sets, for a structure with a conclusion: *Lean* (`correctMLL_iff_passesTestEntries`, `forest_connected_iff_orthogonalOne`).
- **§6.2 (pp. 56–57).**
  - Thm 6.12 (soundness) is claimed "with the same arguments", only the axiom case differing. *By hand.*
  - The source says itself that Lemma 6.8 (`Tests ⊆ ⟦⊢Γ⟧^⊥`) fails for MLL: its base case is an arbitrary atomic sequent, valid when only acyclicity is asked.
  - Thm 6.14 therefore proves completeness for the **strict interpretations** `⟪⊢Γ⟫ = Tests(⊢Γ)^⊥` (Def 6.13). These use no basis, and the vehicle must be proof-like for a *provable* sequent.
  - So the source never characterises MLL by `⟦⊢Γ⟧_Ω`. *By hand.*

## 2. Why the located semantics is MLL+MIX

- **Universe and pole are one set.** `𝒰_L` is a `BaseUniverse` and the pole of `O_L`. *Lean* (`Locations.isPole_universeAt`, `baseUniverse_linearConstellations`)
- **The closure under unions with no link across is semantic MIX.** That field gives #297's MIX law, and it puts the pre-tensor inside `𝒰_L`. *Lean* (`tensorIn_subset_localParAt`, `Locations.pretensor_universeAt`)
- **The located tests erase roots.** Every ray of `V` is `+s_x(X)` and every ray of `Test(⊢Γ)^ϕ` is `−s_x(X)`, at leaf sites. *Lean* (`stableVehicle_oneSign`, `switchingTest_ref`) So `V ⊎ Test^ϕ` has no free ray, and each tree component closes into the entry `[]`. *By hand.*
- **`mixAxioms`.**
  - Its structure is not `CorrectMLL`. *Lean* (`mixAxioms_not_correctMLL`)
  - Its vehicle lies in `⟦⊢ X₀, X₀^⊥, X₁, X₁^⊥⟧` over `oneRayBasis`. *By hand*, by instantiating `LocatedBasis.vehicle_mem`, as #329's review says.

## 3. Candidate observations

**(a) A one-class pole.**

- **Is it a pole?**
  - Exactly one class is the relation of no pole, because a pole asks `∅ ⊥ ∅`. *Lean, #334* (`not_isPole_orthogonalOneClasses`)
  - "At most one class" is a pole. *By hand*, via `IsPole.of_iff` with presentation invariance from `transportBijection`.
  - It is no base universe: a class of `X` and a class of `Y`, with no link across, are two classes of `X ⊎ Y`. So a pole over a base universe whose relation counts at most one class cannot have two such members. *Lean, #334* (`not_atMostOneClass_disjointUnion`, `not_baseUniverse_of_atMostOneClass`)
  - So MLL needs a pole **strictly inside** a MIX-closed universe: `O¹ X Y := 𝒰_L(X ⊎ Y) ∧ SingleClass(X ⊎ Y)`, with orthogonals still taken in `𝒰_L`. `IsPole` cannot express this.
- **Laws.**
  - Symmetry, presentation invariance and union-only dependence hold, so the currying steps survive. *By hand*
  - Results that go through `IsPole.iff`/`hasEmptyTest` must be re-proved. *Open*
  - Associativity (#301) needs `⊥¹`'s Lemma 5.2 counting classes: class counts preserved when foreign links are contracted. That fails in general (#192). It holds for the tests' tree components *Lean* (`ProofStructureTestClasses`), and is plausible in the linear base after #320. *Open*
  - The empty-site unit and `one` use `∅ ∈ pole`, so they fail as stated. *By hand*
- **`mixAxioms`.**
  - `V ⊎ Test^ϕ` has two closed tree components, so two classes, and the test rejects it. *By hand*
  - On sets of entries both components give `[]`: one entry, accepted. Without roots, `⊥¹` must count classes. *By hand*
- **η.** `etaStructure A` is `CorrectMLL`. *Lean* (`EtaStructure.correctMLL`) So it has one class against each test. *By hand*

**(b) Rooted located tests.** Add an inert, uncoloured root ray to each conclusion's test star.

- **Effect.** Each component's entry is then distinct and non-empty, so `⊥¹` on sets sees connectedness, as in Thm 4.31. *By hand* Counting classes, they add nothing. *By hand*
- **Pole.** `⊥^R` inherits the presentation dependence of `Roots` *Lean* (`roots_depends_on_presentation`, `rootsBehaviour_distinguishes`), so it is not presentation invariant as printed and not an `IsPole` relation.
- **Cost.**
  - #319's `switchingTest_linearAt` and the one-sign lemmas need restating. *Open*, probably easy: uncoloured rays have no links.
  - #332's per-switching bridge from the source test (which keeps roots) to the located test covers acyclicity only. Extending it to connectivity is *open*; #316's `stable_connected` is the ingredient.

**(c) A located strict interpretation (Def 6.13's route).** `⟪⊢Γ⟫¹_L := {V ∈ 𝒰_L | ∀ϕ, SingleClass(V ⊎ Test(⊢Γ)^ϕ)}`, counting classes, with no basis and no connective laws.

- **Target.** `CorrectMLL ↔ V ∈ ⟪⊢Γ⟫¹_L` for eligible structures. The MLL analogue of #319. *Open*
- **Two lemmas are needed.**
  - **(i)** Connectivity transfers through #314's contraction, by #316's `stable_connected`. *By hand*
  - **(ii)** In a closed, acyclic union with at most one partner per ray, each component has exactly one correct saturated class, so classes = components. *By hand*: diagrams cannot fold back without a cycle, and saturation fills the component. The library has the analogue for source tests (`forest_connected_iff_orthogonalOneClasses`).
- **Status of the four checks.**
  - Pole: it is not a behaviour, so the question does not arise.
  - MIX: rejected on `mixAxioms`. *By hand*
  - η: kept. *By hand*
  - #299–#305: untouched.

**(d) `⟦⊢Γ⟧` rebuilt with `O¹`.**

- **Cost.** Every connective law, the units, flip and relocation, the denotational cut (#324, #330) and soundness (#321, now without the MIX case) would have to be re-proved over a new "pole inside a universe" API.
- **Completeness.** The source admits its completeness lemma fails here (§6.2), so completeness would be new mathematics. *Open*

## 4. Recommendation

1. **Pursue (c)**, counting classes, as one PR.
   - Lemmas (i) and (ii), then `correctMLL_iff_strictOneClass` for eligible structures.
   - Calibrate on `mixAxioms` (rejected), `tensorAxioms` and `right₆` (accepted).
   - **Why:** it is the source's own route for MLL (Thm 6.14), and it re-proves nothing established.
   - **Cost:** moderate, mostly lemma (ii); compare `StellarCorrectness`'s class-and-tree lemmas.
   - **Not claimed:** membership of `⟦⊢Γ⟧`, soundness for MLL, or ES2022 Thm 6.14 as printed (proof-likeness, provable `Γ`).
2. **Treat (b) as optional.** It matters only for the sets-of-entries reading. If wanted, extend #332 to connectivity rather than root the located tests.
3. **Leave (d) as a stated boundary.**
   - `⟦⊢Γ⟧` is an MLL+MIX semantics by design: its universe is its pole and is closed under unions (*Lean*, #334).
   - An MLL-only behavioural semantics is a separate research programme. Its first gate would be a pole-inside-universe API and `⊥¹`'s Lemma 5.2 counting classes in the linear base.
   - Record this in `docs/located-linear-semantics.md` as a design decision with a proved obstruction.

## Calibration PR

#334 (`Calibration/OneClassPoleObstruction.lean`). Local CI: all seven checks ok. Statement hashes against `b98ff8c`: missing 0, changed 0, added 5.
