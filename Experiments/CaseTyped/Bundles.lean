import Experiments.CaseTyped.Constellations

/-!
# R_c⁺: the typed duality, per-side splits, the skeleton, H3_c and the universes by role

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. Its duality changes Def 2.11's at case-typed sites (H report
l. 512). This module carries B9–B12 of the plan (issuecomment-7284732686, §1.1) and the universes by
role of §1.4, all on a pair `(M, T)`, the member and the test. Definitions, the symmetry of `D_c`
and of partners, and the typing of a pair's union.

**What it defines.**
- *The two link relations.* `DualC L`, the typed duality D_c (B9): two site rays are dual when they
  have opposite signs at one site and either the site is case-typed or the payloads unify (H report
  ll. 161–168, repair R3; vh `dual`, ll. 214–221; rc `dual`, ll. 183–190). `DualD`, ES2022's duality
  D, the library's `Dual` for the site colours, which execution uses on cut unions (B21).
- *Pairs and sides.* `pairUnion M T`, the union `M ⊎ T` with the member's stars at even indices and
  the test's at odd ones; `sideOf`; `AltIn`, the alternatives of each side's own splits (B10, per
  side: H report l. 154, repair R6; VH report l. 255; vh `splits`, l. 243).
- *The skeleton* (B11, §1.2 step 2): `SkelOf`, the key of a ray, its bundle `(split, site, sign)`
  for a ray of an alternative and the ray itself otherwise (vh `skel`, ll. 269–272; rc `skel_ray`,
  ll. 362–367; H report ll. 176–177).
- *H3_c* (B11): `H3c`, the three clauses: both sides' splits well-shaped; AtMostOnePartner on the
  skeleton; no two partners of one ray in one star (H report ll. 175–180, repair R1; vh `h3c_ok`,
  ll. 275–286; rc `h3c`, ll. 370–385).
- *Rays with a partner* (`HasPartner`), and the symmetry of `D_c` and of partners (`DualC.symm`,
  `PartnerC.symm`): support that F2 (`CaseTyped.RelationalInvariance`) and F3
  (`CaseTyped.TreeComponents`) both use, and both declared; they live here, with `DualC` and
  `PartnerC`, in one copy each.
- *The union of two typed constellations is typed* (`typed_pairUnion`), moved here, beside
  `pairUnion`, from F1's `CaseTyped.Grounding` in the layering follow-up after D4 (the review of
  #481, §4), so that F3 need not import F1.
- *The universes* (B12 without its finiteness clause, which needs shadows: `CaseTyped.Shadows`):
  `UniverseOne` for one constellation (typed, located, finite support: plan §1.4),
  `PairUniverseCore` on a pair, and the universes by role, `MemberUniverse` and `TestUniverse`
  (tests have no internal links: B17, TFa brief l. 97).

**Choices made here.** None beyond the plan's §1.4: splits per side; one constellation's universe
typed, located and of finite support, H3_c staying a pair condition; tests with no internal links
under D_c. A pad of an alternative has no skeleton key; it has no partner (tfsorts `skel`,
ll. 144–149, patches the crash of vh l. 271; plan §1.5, item 5).

**Source contract.** The regime's sources, on the evidence branch
`research/c3-judgment-evidence` at 934b2761, cited by the plan's labels (§0): TFa's brief, H's
brief and report, VH's report, and the executors `vh`, `tfsorts`, `gvh` and `rc`, with their
line numbers; the #58 records by comment id. Where the text and the scripts differ, the text
is followed, with the plan's choices (§§1.4–1.5).

**What is not claimed.** That H3_c, the typed duality or the universes are generated: they are
supplied (H report §3; TFa §4). That `D_c` and `D` agree on the cut unions of admissible arrows
is the target `dEqualsDc`.

**Ledger** (plan §4). Scope: base. Supplied here: S0.duality (B9; H report ll. 161–168; TFa brief
l. 68; vh ll. 214–221; rc ll. 183–190), S0.H3c (B10, B11; H report ll. 154–159, 175–180; TFa brief
l. 70; B4 synthesis l. 18; vh ll. 236–286; rc ll. 334–385), S0.universe (B12's typing and H3_c; H
report ll. 170–173, 183, 294; VH report l. 255) and S0.interface (the universes by role, B17; TFa
brief l. 97; plan §1.4). Support, proved: `DualC.symm` (S0.duality), `PartnerC.symm` and
`HasPartner` (S0.H3c), and `typed_pairUnion` (S0.universe, with the row it had in
`CaseTyped.Grounding`). Generated here: nothing.

**Imports.** `CaseTyped.Constellations`.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The two link relations (B9, B21) -/

/-- **The typed duality `D_c`** (B9; ledger S0.duality): opposite signs at one site, and either the
site is case-typed or the payloads unify, with their variables kept apart (H report ll. 161–168;
vh `dual`, ll. 214–221). A constructor clash at a case-typed site is then an unsolvable equation,
not a missing link (H report ll. 13–14). -/
def DualC (L : Location S) (x y : Term signature) : Prop :=
  ∃ (b : Bool) (ℓ : StableSite) (t u : Term signature),
    x = LocalisedStellar.siteRay b ℓ t ∧ y = LocalisedStellar.siteRay (!b) ℓ u ∧
      PlainTerm t ∧ PlainTerm u ∧ (L.IsCaseTyped ℓ ∨ LocalisedStellar.Unifiable t u)

/-- **ES2022's duality `D`** (B21; ledger S0.exec): the library's `Dual` for the site colours, which
on site rays is opposite signs, one site and unifiable payloads (`dual_siteRay_iff`). -/
abbrev DualD (x y : Term signature) : Prop := Dual selectStable x y

/-! ## Pairs, sides and the skeleton (B10, B11, §1.2) -/

/-- **The union `M ⊎ T` of a pair** (ledger S0.universe; B12): the member's stars at even indices,
the test's at odd ones. -/
abbrev pairUnion (M T : RawConstellation signature) : RawConstellation signature :=
  M.disjointUnion T

/-- **The side of a star of `M ⊎ T`** (ledger S0.H3c): `false` for the member, `true` for the test.
-/
def sideOf (k : Nat) : Bool := k % 2 == 1

/-- **Star `k` of `M ⊎ T` is an alternative of its own side's split at `d`** (B10, per side; ledger
S0.H3c; H report l. 154, repair R6; vh `splits`, ll. 236–248, called on each side). -/
def AltIn (L : Location S) (M T : RawConstellation signature) (k : Nat) (d : StableSite) : Prop :=
  (k % 2 = 0 ∧ IsAlternative L M (k / 2) d) ∨ (k % 2 = 1 ∧ IsAlternative L T (k / 2) d)

/-- **A key of the skeleton** (ledger S0.H3c; B11, §1.2 step 2): a bundle
`(side, split site, site, sign)`, or a ray `(star, position)` of a star that is no alternative. -/
inductive SkelKey where
  /-- The bundle of a split's rays at one signed site. -/
  | bundle (side : Bool) (d ℓ : StableSite) (b : Bool)
  /-- A ray of a star that is no alternative. -/
  | ray (k p : Nat)
  deriving DecidableEq

/-- **The skeleton key of the ray at `(k, p)` of `M ⊎ T`** (B11, §1.2 step 2; ledger S0.H3c): its
bundle when star `k` is an alternative, the ray itself otherwise (vh `skel`, ll. 269–272; rc
`skel_ray`, ll. 362–367). -/
def SkelOf (L : Location S) (M T : RawConstellation signature) (k p : Nat) (K : SkelKey) : Prop :=
  (∃ d, AltIn L M T k d ∧ ∃ (b : Bool) (ℓ : StableSite) (t : Term signature),
      (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t) ∧
        K = .bundle (sideOf k) d ℓ b) ∨
    ((¬ ∃ d, AltIn L M T k d) ∧ K = .ray k p)

/-- **The rays at `(k, p)` and `(j, q)` of `X` are partners under `D_c`** (ledger S0.H3c; B9, B11;
vh `partners`, ll. 224–231). -/
def PartnerC (L : Location S) (X : RawConstellation signature) (k p j q : Nat) : Prop :=
  ∃ x y, X.rayRef k p = some x ∧ X.rayRef j q = some y ∧ DualC L x y

/-- **H3_c on the pair `(M, T)`** (B11; ledger S0.H3c): (i) the splits of each side are well-shaped;
(ii) AtMostOnePartner on the skeleton: the partners of all the rays of one skeleton ray lie in at
most one skeleton ray; (iii) no two partners of one ray lie in one star (H report ll. 175–180,
repair R1; vh `h3c_ok`, ll. 275–286; plan §1.5, item 9: "each alternative met at most once" is (iii)
given (ii)). -/
structure H3c (L : Location S) (M T : RawConstellation signature) : Prop where
  /-- (i) The member's splits are well-shaped. -/
  splitsMember : SplitsWellShaped L M
  /-- (i) The test's splits are well-shaped. -/
  splitsTest : SplitsWellShaped L T
  /-- (ii) AtMostOnePartner on the skeleton. -/
  skeleton : ∀ k p k' p' j q j' q' K K₁ K₂, SkelOf L M T k p K → SkelOf L M T k' p' K →
    PartnerC L (pairUnion M T) k p j q → PartnerC L (pairUnion M T) k' p' j' q' →
    SkelOf L M T j q K₁ → SkelOf L M T j' q' K₂ → K₁ = K₂
  /-- (iii) No two partners of one ray in one star. -/
  oneRayPerStar : ∀ k p j q q', PartnerC L (pairUnion M T) k p j q →
    PartnerC L (pairUnion M T) k p j q' → q = q'

/-! ## Partners: the symmetry of `D_c` and of partners, and rays with a partner -/

section Partners

variable {L : Location S}

/-- **`D_c` is symmetric** (support; ledger S0.duality). Moved here from `CaseTyped.TreeComponents`
(F3); `CaseTyped.RelationalInvariance` (F2) uses it too. -/
theorem DualC.symm {x y : Term signature} (h : DualC L x y) : DualC L y x := by
  obtain ⟨b, ℓ, t, u, hx, hy, ht, hu, hc⟩ := h
  refine ⟨!b, ℓ, u, t, hy, ?_, hu, ht, hc.imp id LocalisedStellar.Unifiable.symm⟩
  rw [Bool.not_not]
  exact hx

/-- **Partners are symmetric** (support; ledger S0.H3c). Moved here from `CaseTyped.TreeComponents`
(F3); `CaseTyped.RelationalInvariance` (F2) uses it too. -/
theorem PartnerC.symm {X : RawConstellation signature} {k p j q : Nat}
    (h : PartnerC L X k p j q) : PartnerC L X j q k p :=
  let ⟨x, y, hx, hy, hd⟩ := h
  ⟨y, x, hy, hx, hd.symm⟩

/-- **The ray at `(k, p)` of `X` has a partner under `D_c`** (support; ledger S0.H3c): it is an
edge end of `D_c[X]`, so a saturated diagram links it. Moved here from `CaseTyped.TreeComponents`
(F3); `CaseTyped.RelationalInvariance` (F2) uses it too. -/
def HasPartner (L : Location S) (X : RawConstellation signature) (k p : Nat) : Prop :=
  ∃ j q, PartnerC L X k p j q

end Partners

/-! ## The union of a typed pair -/

/-- **The union of two typed constellations is typed** (support; ledger S0.universe). Moved here
from `CaseTyped.Grounding` (F1) in the layering follow-up after D4 (the review of #481, §4), beside
`pairUnion`: F3 and most later modules use it, and F3 does not need F1. -/
theorem typed_pairUnion {L : Location S} {M T : RawConstellation signature} (hM : Typed S L M)
    (hT : Typed S L T) : Typed S L (pairUnion M T) := by
  intro k s hk
  unfold pairUnion RawConstellation.disjointUnion at hk
  split at hk
  · exact hM _ _ hk
  · exact hT _ _ hk

/-! ## The universes (B12, §1.4) -/

/-- **One constellation in the universe at `L`** (plan §1.4; ledger S0.universe): typed (hence
located), with finite support. VET writes of a member out of `0` that "it is located and typed"
(7238094827 §2). -/
def UniverseOne (L : Location S) (Φ : RawConstellation signature) : Prop :=
  Typed S L Φ ∧ ∃ N, Φ.SupportBelow N

/-- **No internal links** (B17; ledger S0.interface): no two rays of `T` are dual under `D_c` (TFa
brief l. 97; plan §1.5, item 12: a convention on the test families, which `verdict` does not check).
-/
def NoInternalLinks (L : Location S) (T : RawConstellation signature) : Prop :=
  ∀ k p j q x y, T.rayRef k p = some x → T.rayRef j q = some y → ¬ DualC L x y

/-- **The members' universe at `L`** (plan §1.4, universes by role; ledger S0.universe). -/
def MemberUniverse (L : Location S) : PreBehaviour signature := UniverseOne L

/-- **The tests' universe at `L`** (B17, plan §1.4; ledger S0.interface): interface tests, in the
universe and with no internal links. Blank stars and pads are allowed (TFa brief l. 97). -/
def TestUniverse (L : Location S) : PreBehaviour signature :=
  fun T => UniverseOne L T ∧ NoInternalLinks L T

/-- **The pair `(M, T)` in `𝒰_c`, without the finiteness clause** (B12; ledger S0.universe): both
typed with finite support, and H3_c on the pair (H report ll. 170–173; VH report l. 255: "𝒰_c is a
property of the pair (member, test), not of the union"). The finiteness clause is in
`PairUniverse` (`CaseTyped.Shadows`). -/
structure PairUniverseCore (L : Location S) (M T : RawConstellation signature) : Prop where
  /-- The member, typed and finite. -/
  member : UniverseOne L M
  /-- The test, typed and finite. -/
  test : UniverseOne L T
  /-- H3_c on the pair. -/
  h3c : H3c L M T

end TranscendentalSyntax.MLL.CaseTyped
