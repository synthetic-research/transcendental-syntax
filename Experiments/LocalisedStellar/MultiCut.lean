import Experiments.LocalisedStellar.MultiCutSpecialisation

/-!
# The localised stellar model: the multi-link composite

In the localised stellar model ((V0) in #58, C3), in its regime R00: the wired cut at a negative
`⅋`-product, through one wire per leaf, of two constellations whose stars hold at most one cut ray
each, computed explicitly, up to presentation: the constellation of the fused stars. It extends the
one-star composite of `LocalisedStellar.OneStarCut`, at a negative literal with one link, to a
negative `⅋`-product with one link per leaf. K3's decomposition (`LocalisedStellar.Decomposition`,
E9) computes its composites through it. From #468's C2 on, it is the case of an injective `a` of
E10's composite with several cut rays per star (`LocalisedStellar.GeneralMultiCut`), whose proof is
the one proof of both: this module keeps E8's statements, `wiredCut_multi` and the flat data
`MultiCutData` with its lemmas, and derives each from E10's counterpart through the renaming of the
fused stars of `LocalisedStellar.MultiCutSpecialisation`. Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.

**The multi-link composite** (`wiredCut_multi hMGU`). Let `A` be a negative `⅋`-product
(`IsNegPar A`), `X = ⊎ₛ [xs s]` (`starsOf xs`, one star for each `s : Fin m`) a member of `⊢ A, Γ`
with `A` at `w`, and `Y = ⊎_q [ys q]` (`starsOf ys`, one star for each leaf
`q : Fin A.leafRoutes.length`) a member of `⊢ A^⊥, Δ` with `A^⊥` at `w′`, the placement
`(A, w), (A, w′), Γ, Δ` apart. For each leaf `q`, let the star `ys q` hold the cut ray
`+w′·π_q(X)` at `d q`, and the star `xs (a q)` the cut ray `−w·π_q(u_q)` at `c q`, each star of `X`
holding at most one cut ray (`b s = some q ↔ a q = s`); let no other ray of either side have a
colour of the interface (`cutSites A w w'`), and the variables of the rays of `X` be below `N`. Then
the wired cut `wiredCut hMGU A w w' X Y` is, up to presentation (`PresentationEquivalent`: a
bijection of the star occurrences, with corresponding stars variants), `⊎ₛ [fusedRays … s]`: a star
of `X` that holds no cut ray is kept, and the one that holds the cut ray of the leaf `q` is fused
with `ys q`, as in E7's one-star composite `oneStarRays (xs s) (ys q) (c q) (d q) (u q) N`: its rays
without the cut ray, then those of `ys q` without theirs under `cutSubst (u q) N`
(`LocalisedStellar.OneStarCut`'s: `x ↦ u q`, and every other variable `y ↦ y + N`). No hypothesis
is added: the payloads `u q` are plain because `X` is a member, so its rays are located, and the
leaves of `A` at `w` are apart from those at `w′` because the placement is.

**The proof**, from #468's C2 on: E10's, specialised. Nothing here contracts or freezes a union.
- *The composite* (`wiredCut_multi`), by the derivation of #468's step C1 (#469). A bound `K` on
  the variables of the stars of `Y` exists, since they are finitely many rays
  (`MultiCutSpecialisation.exists_familyVarBound`). With it, E10's `wiredCut_genMulti` presents the
  wired cut by `⊎ₛ [genFusedRays … N K s]`. The variables of the payloads are below `N`, each
  payload being under a cut ray of `X` (`MultiCutSpecialisation.payload_varBound`), so the renaming
  of the fused stars (`MultiCutSpecialisation.presentationEquivalent_genFusedRays`) presents that
  constellation by `⊎ₛ [fusedRays … N s]`, and the two equivalences compose. The proof cites no
  lemma of `MultiCutData` or `GenMultiCutData` (E10's proof uses the latter), and neither the
  observation at `K = 0` nor the equivalence by transitivity through one wired cut.
- *The data* (`MultiCutData`): E8's flat structure, unchanged, and one conversion to E10's data,
  `MultiCutData.toGen`, which forgets `b` and `hab`. The union is E10's, literally:
  `cutUnion A w w' (starsOf xs) (starsOf ys)`.
- *The union, the links and the classes* (`rayRef_x` to `reach_classOf`): each lemma is its
  counterpart of `GenMultiCutData` at `D.toGen`, in one line. `solved` is E10's at the offset
  `K = 0`: E8's solution `MultiCut.solution u N` is E10's `GeneralMultiCut.solution u N 0`, by its
  definition from #468's C3 on (before C3 the two were equal by definition too, `N + q·0` reducing
  to `N`). In this module `solved` alone uses it. `a_inj` keeps its own proof, from `hab`.
- *The star of a class, the contraction and the freeze*: E8's seven lemmas, each from its
  counterpart of `GenMultiCutData` at `D.toGen` and the renaming of the fused stars.
  - `star_variant_some`, `star_variant`, `contracted_equivalent` and
    `frozenContraction_equivalent`, whose statements bound `X` only (`hN`), take a bound `K` on the
    variables of `Y` (`exists_familyVarBound`) and the payloads' bound (`payload_varBound`, from
    `D.hc` and `D.hu`). Then `MultiCutSpecialisation.variant_oneStarRays`, `variant_genFusedRays`
    and `presentationEquivalent_genFusedRays`, the last two reversed, carry E10's fused stars to
    E8's.
  - `star_variant_none`, whose statement has no bound, takes bounds `N` on `X` and `K` on `Y`
    (`exists_familyVarBound`): E10's fused star of a star that holds no leaf is that star, for every
    `N` and `K` (`MultiCutSpecialisation.genFusedRays_of_none`).
  - `fused_not_selected`, which has no bound either, is E10's at `N` and `K = 1` through
    `MultiCutSpecialisation.not_selected_fusedRays`, which holds for every bound and uses
    `D.hplain`; any `K` would serve. `freeze_fused` follows from it by
    `MultiCutSpecialisation.freeze_starsOf`, `LocalisedStellar.GeneralMultiCut`'s from #468's C3
    on, through which E10's `freeze_fused` is proved too.
- E8's own proof is deleted, so that the proof owner is single: E7's one-star argument run leaf by
  leaf, with the class's principal substitutions and the family `MultiCut.solution`. Its proofs of
  the seven lemmas above took 397 lines, and take 31 now; those of the other lemmas but `a_inj` and
  of `wiredCut_multi` took 137, and take 27.

**What some names mean, exactly.**
- `MultiCutData A w w' m` bundles the data and hypotheses of `wiredCut_multi` but for the placements
  and the bound `N`, with two facts that follow from the placements (`hplain`, the payloads plain;
  `hww`, the leaves at `w` apart from those at `w′`). It is a proof device, not a notion of the
  sources. `D.toGen` is the same data with `b` and `hab` forgotten.
- `starsOf`, `fusedRays` and the tools in the module namespace `MultiCut` are
  `LocalisedStellar.GeneralMultiCut`'s from #468's C2 on, and its header says what they mean.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier, is
explicit wherever a contraction or the wired cut occurs, and it is never discharged. It is the first
explicit argument of `wiredCut_multi`; in `MultiCutData.star_variant_some`, `star_variant_none`,
`star_variant`, `contracted_equivalent` and `frozenContraction_equivalent` it is the first explicit
argument after the data `D : MultiCutData A w w' m`, the namespace's variable, as on the research
branch. Beyond it, and the formulas, vertices, lists, indices and terms that each statement names,
the theorems assume exactly:
- `wiredCut_multi`: `IsNegPar A` (`_hA`); the apartness of `(A, w), (A, w′), Γ, Δ` (`_hap`);
  `starsOf xs` placed at `(A, w), Γ` (`_hX`) and `starsOf ys` at `(A^⊥, w′), Δ` (`_hY`);
  `b s = some q ↔ a q = s` (`_hab`); `c q < (xs (a q)).length` (`hc`) and `d q < (ys q).length`
  (`hd`); the two cut rays,
  `(xs (a q))[c q] = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q)` (`_hu`) and
  `(ys q)[d q] = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X` (`_hv`); that no other
  ray has a colour of the interface, at a position `p` of `xs s` with `p ≠ c q` whenever `a q = s`
  (`_hfreeX`) or of `ys q` with `p ≠ d q` (`_hfreeY`); and
  `∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N` (`_hN`);
- the theorems on `D : MultiCutData A w w' m`, beyond its fields: `star_variant_some` and
  `star_variant`: the bound `hN` on the variables of `X`, a solvable forest `H` of the union for
  the interface's colours, and that the union has a star at `2(2s)` (`h0`, for `s = a q` in the
  first); `star_variant_none`: `H`, `b s = none` and `h0`; `contracted_equivalent` and
  `frozenContraction_equivalent`: `hN` and `H`; `rayRef_cases`: a ray of the union; `selected`: a
  ray of the union with a colour of the interface; `dual`: two rays of the union and a link between
  them; `isSome_cases`: a star of the union; `linked_classOf`: a link of the union;
  `reach_classOf`: a path of links; `a_inj`: equal images under `a`; `toGen` and the others nothing
  more.

**Source contract** (agent PP's package, §5). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` wherever a contraction or the wired cut occurs, never discharged. The equality is up to
presentation, on representatives, for the cut at a negative `⅋`-product through one wire per leaf,
of two constellations whose stars hold at most one cut ray each, with the hypotheses exactly as
`wiredCut_multi` states them. R00 is one of the regimes investigated (R00, R10, R01 and R11;
`docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus without
qualification.

**What is not claimed.**
- Composites where a star holds several cut rays: those are E10's, below this module
  (`LocalisedStellar.GeneralMultiCut`), whose second side is still one star for each leaf;
  composites where it is not are not computed.
- Anything about classes: the composite is computed on representatives. Its use for the classes of
  `admStar`, K3 for several inputs, is in `LocalisedStellar.Decomposition` and
  `LocalisedStellar.FamilyFunctor` (E9); K3 for one input is `LocalisedStellar.FamilyProducts`',
  which does not use this module.
- That `fusedRays … s` is the star of a class outside the hypotheses of `wiredCut_multi`, or that
  the order of the fused rays is canonical: the equality is up to presentation.

**The public surface.** All 30 declarations are public: the 29 that the promotion's map keeps here
and that #468's C2 did not move, and `MultiCutData.toGen`, which C2 added. All are in the model's
namespace, the structure `MultiCutData` and 28 in its namespace among them. The other 23 rows of
E8's map, `starsOf`, `fusedRays` and the 21 tools in `MultiCut`, are filed in
`LocalisedStellar.GeneralMultiCut` from C2 on.
- the headline: `wiredCut_multi`;
- the data and the proof: `MultiCutData`, and in its namespace `toGen`, `union`, `rayRef_x`,
  `rayRef_w`, `rayRef_y`, `rayRef_cutX`, `rayRef_cutY`, `rayRef_wire₀`, `rayRef_wire₁`,
  `rayRef_cases`, `isSome_cases`, `isSome_x`, `a_inj`, `selected`, `dual`, `link₁`, `solved`,
  `reach_w`, `reach_y`, `linked_classOf`, `reach_classOf`, `star_variant_some`,
  `star_variant_none`, `star_variant`, `contracted_equivalent`, `fused_not_selected`,
  `freeze_fused` and `frozenContraction_equivalent`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`, and, for each
of the 29 of E8's map, the same as before #468's C2, which is its research form's. All three for
`wiredCut_multi` and for `MultiCutData`'s `star_variant_some`, `star_variant_none`,
`star_variant`, `contracted_equivalent`, `fused_not_selected`, `freeze_fused` and
`frozenContraction_equivalent`; `propext` and `Quot.sound` for the other 22, `toGen` among them.

**The records** (#58). Agent K stated K3 by hand, with `C_neg ≃ Fam_×(M)` on nonempty families
(issuecomment-7224838632). Agent L2 stated the multi-link composite before its proof (as the
proposition `MultiCutStatement`, `Probe/R00MultiCutStatement.lean`, committed in 972d38c before the
proof) and proved it exactly as stated, in its phase 4 (issuecomment-7230482761), after the one-star
composite of its phase 3 (issuecomment-7229628964) [Lean research, branch
`research/c3-r00-products`]. Review 32 (issuecomment-7235747978) decided to promote the R00 results;
agent PP's package (issuecomment-7236523004, PR E8, its contract in §5), review 33
(issuecomment-7236752909), PP's addendum (issuecomment-7237456343, its §5 for the discharges of the
statement in a later PR, E9) and PP's gate tools (issuecomment-7238176614) set their names,
contracts and checks. #468, the C3 consolidation after E10 and E12, made E10's proof the one proof
of the composite: its plan (issuecomment-7272529235, C2 and C4), the plan's review
(issuecomment-7272779396, "C2: one proof owner, preserve the API"), and the review of its step C1
(#469, issuecomment-7274210284, "C2 follow-ups").

**Changes from the research proofs.** The probes `Probe/R00MultiCutStatement.lean` (blob 63ef96a,
last changed in 972d38c) and `Probe/R00MultiCut.lean` (blob 7566a01, last changed in 666ebc0) of
branch `research/c3-r00-products` at 408998d, with statements and proofs unchanged, when E8 ported
them, but for these.
- *The statement is written out.* The probe's statement proposition `MultiCutStatement hMGU` is not
  ported: its content, with its binder names, is the type of `wiredCut_multi`, which the probe typed
  by it. `starsOf` and `fusedRays` come from the statement's probe.
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's, and its prefix `mc_`
  the module namespace `MultiCut`, with `cutPayload`, `cutPayload_fin` and `rayRef_wiring_negPar`
  for `mc_payloadAt`, `mc_payloadAt_fin` and `mc_rayRef_wiring` (the package's clash fixes).
- *Fifteen copies are dropped*, for declarations with the same statements (and, for the
  definitions, the same values). The probe restated them so that it imported only the one-star
  composite's statement, an import that this module does not need to avoid.
  - Nine, as the map replaces them, for `LocalisedStellar.OneStarCut`'s: the probe's positions
    `mc_erasedPos`, `mc_unerasedPos`, `mc_erasedPos_lt`, `mc_erasedPos_inj`, `mc_unerasedPos_ne`,
    `mc_unerasedPos_lt`, `mc_erasedPos_unerasedPos` and `mc_getElem_eraseIdx_erasedPos`, for
    `erasedPos` and its lemmas, and `mc_plainTerm_cutSubst`, for `oneStar_plainTerm_cutSubst`.
  - Six that the map ported, found by E8's duplicate check and reclassified as replaceable on the
    coordinator's decision: `mc_fused`, `mc_length_fused`, `mc_getElem_fused_left`,
    `mc_getElem_fused_right` and `mc_fused_cases`, for `LocalisedStellar.OneStarCut`'s
    `oneStarRays`, `length_oneStarRays`, `getElem_oneStarRays_left`, `getElem_oneStarRays_right`
    and `oneStarRays_cases`; and `mc_isNegativeRoute`, for `IsNegPar.route_negative`, which E8
    moved, unchanged, from E3's `LocalisedStellar.ReusableObjects` to E1's
    `LocalisedStellar.NegParArrows`, the owner of `IsNegPar`. `star_variant_some`'s statement thus
    names `oneStarRays` for the probe's `mc_fused`, which the comparison with the research build
    reads as the same constant.
- E8 made the module header new, and the docstrings exact, with no change to any statement:
  `fusedRays`'s names its cases; "a `⅋` of negative literals" is "a negative `⅋`-product"
  (`IsNegPar`); `MultiCutData`'s names `wiredCut_multi` for the probe's statement proposition;
  `MultiCut.classOf`'s says where links keep it; `MultiCut.starsOf_starAt`'s names its occurrence
  `o`; `star_variant`'s says that it is about the class of each star of `X`; `solved`'s and
  `star_variant_some`'s name `MultiCut.solution D.u N`; and `wiredCut_multi`'s states its
  hypotheses and says that the equality is up to presentation. Lines longer than 100 characters
  after the renames are broken, with no other change.

**Changes in #468's C2**, which made E10's proof the one proof of the multi-link composite.
- *The shared definitions and tools moved down*, unchanged and under their names, to
  `LocalisedStellar.GeneralMultiCut`: `starsOf`, `fusedRays` and the 21 tools in `MultiCut`. A
  module move need not migrate the namespace (the review's decision, issuecomment-7272779396), so
  `MultiCut.starsOf_apply`, for example, is still `MultiCut.starsOf_apply`. Then the import was
  reversed: `LocalisedStellar.GeneralMultiCut` no longer imports this module, and this module
  imports `LocalisedStellar.MultiCutSpecialisation`, which imports E10's. One value changed, as
  declared: `fusedRays`' `some` branch is E7's `oneStarRays` (C4, the review of #464).
- *The data stay flat* (the review, issuecomment-7272779396, C2): `MultiCutData` keeps its fields in
  their order, its constructor, recursor and projections, and gains one conversion, `toGen`.
- *The proofs.* Every statement is unchanged. `wiredCut_multi` is proved by C1's derivation
  (above), which #469 had stated again as `wiredCut_multi_of_genMulti`; C2 removed that theorem, so
  one theorem carries the statement. The lemmas of `MultiCutData` but `a_inj` are wrappers of
  E10's, as above, and E8's own proof is deleted.
- *An auxiliary proof's name*, a remark: the statements of `MultiCutData`, of its lemmas on the
  union's rays and links and of `wiredCut_multi` contain one auxiliary proof, of
  `q < A.leafRoutes.length` for `A.leafRoutes[q]`. Lean names it after the first declaration of the
  module that needs it, so it is `MultiCutData._proof_1` here, where it was
  `MultiCut.route_inj._proof_1` before `MultiCut.route_inj` moved: a proof of the same statement.
- *Docstrings.* The header describes the derivation from E10's composite; `MultiCutData`'s says
  where its two derived facts come from, without E8's proof; the lemmas' docstrings say how each
  is derived; `wiredCut_multi`'s says that it is proved from `wiredCut_genMulti`.

**Changes in #468's C3**, in the module below (the review of #470, issuecomment-7276160842, P2):
none of this module's declarations changes, in statement or proof.
- `MultiCut.solution u N`, `LocalisedStellar.GeneralMultiCut`'s, is defined as
  `GeneralMultiCut.solution u N 0`, so `solved` reads it at the offset `K = 0` by its definition.
- `MultiCutSpecialisation.freeze_starsOf`, which `freeze_fused` uses, moved to
  `LocalisedStellar.GeneralMultiCut` under its name, and E10's `freeze_fused` is proved through it
  too: one freezing lemma for both freeze proofs.
- *Docstrings.* The header and `solved`'s say so.

**Imports.** `LocalisedStellar.MultiCutSpecialisation` (#468, C1) only, minimised by the build and
CheckImports. It owns the steps of the derivation (`MultiCutSpecialisation.exists_familyVarBound`,
`payload_varBound`, `variant_oneStarRays`, `variant_genFusedRays`,
`presentationEquivalent_genFusedRays`, `genFusedRays_of_none` and `not_selected_fusedRays`). In its
closure are E10's `LocalisedStellar.GeneralMultiCut` (`wiredCut_genMulti`, `GenMultiCutData` and its
lemmas, `genFusedRays`, `starsOf`, `fusedRays`, `MultiCut.solution`, `MultiCut.classOf` and, from
#468's C3 on, the derivation's last step, `MultiCutSpecialisation.freeze_starsOf`), E7's
`LocalisedStellar.OneStarCut` (`oneStarRays`), E1's `LocalisedStellar.NegParArrows` (`IsNegPar`),
and the model's modules of the wired cut and its contraction (among them `BlockFusion`: `cutSites`,
`cutUnion`; `WiredCut`: `wiring`, `wiredCut`; `ForestContraction`: `SolvableForest`, `forestClass`,
`contractedStar`, `contracted`; `FrozenCut`: `frozenContraction`; `Freezing`: `freeze`;
`Interpretation`: `placed`). Before #468's C2 the module imported E7's `LocalisedStellar.OneStarCut`
and E1's `LocalisedStellar.NegParArrows`, which `LocalisedStellar.GeneralMultiCut` imports now.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The data of a multi-link cut -/

/-- **The data of a multi-link cut**: those of `wiredCut_multi` but for the placements and the
bound `N`, with two facts that follow from the placements: the plain payloads `u q` (`hplain`) and
the leaves of `A` at `w` apart from those at `w'` (`hww`), which E10's `wiredCut_genMulti` derives
for its `GenMultiCutData`. Each star of `X` holds at most one cut ray: `b` is the inverse of `a`
(`hab`). A proof device, not a notion of the sources. -/
structure MultiCutData (A : Formula) (w w' : SequentVertex) (m : Nat) where
  hA : IsNegPar A
  xs : Fin m → List (Term signature)
  ys : Fin A.leafRoutes.length → List (Term signature)
  a : Fin A.leafRoutes.length → Fin m
  b : Fin m → Option (Fin A.leafRoutes.length)
  hab : ∀ s q, b s = some q ↔ a q = s
  c : Fin A.leafRoutes.length → Nat
  d : Fin A.leafRoutes.length → Nat
  hc : ∀ q, c q < (xs (a q)).length
  hd : ∀ q, d q < (ys q).length
  u : Fin A.leafRoutes.length → Term signature
  hu : ∀ q, (xs (a q))[c q]'(hc q) =
    siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q)
  hv : ∀ q, (ys q)[d q]'(hd q) = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X
  hfreeX : ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
    ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p]
  hfreeY : ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
    ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p]
  hplain : ∀ q, PlainTerm (u q)
  hww : ∀ q q' : Fin A.leafRoutes.length,
    StableSite.address (w.1, w.2 ++ A.leafRoutes[q]) ≠ .address (w'.1, w'.2 ++ A.leafRoutes[q'])

namespace MultiCutData

variable {A : Formula} {w w' : SequentVertex} {m : Nat} (D : MultiCutData A w w' m)

/-- **The data of E10's composite**: `D` with `b` and `hab` forgotten. Its union is `D`'s
literally, `cutUnion A w w' (starsOf D.xs) (starsOf D.ys)`, so `D`'s lemmas are
`GenMultiCutData`'s at `D.toGen`. -/
abbrev toGen : GenMultiCutData A w w' m :=
  ⟨D.hA, D.xs, D.ys, D.a, D.c, D.d, D.hc, D.hd, D.u, D.hu, D.hv, D.hfreeX, D.hfreeY, D.hplain,
    D.hww⟩

/-! ### The union and its rays -/

/-- **The union that the wired cut contracts**: the star `s` of `X` at `2(2s)`, the wire of the
leaf `q` at `2(2q + 1)`, and the star of `Y` of the leaf `q` at `2q + 1`. -/
noncomputable abbrev union : RawConstellation signature :=
  cutUnion A w w' (starsOf D.xs) (starsOf D.ys)

/-- **The rays of the star `s` of `X`**, at `2(2s)`. -/
theorem rayRef_x (s : Fin m) (p : Nat) : D.union.rayRef (2 * (2 * s.val)) p = (D.xs s)[p]? :=
  D.toGen.rayRef_x s p

/-- **The rays of the wire of the leaf `q`**, at `2(2q + 1)`. -/
theorem rayRef_w (q p : Nat) :
    D.union.rayRef (2 * (2 * q + 1)) p = (wiring A w w').rayRef q p :=
  D.toGen.rayRef_w q p

/-- **The rays of the star of `Y` of the leaf `q`**, at `2q + 1`. -/
theorem rayRef_y (q : Fin A.leafRoutes.length) (p : Nat) :
    D.union.rayRef (2 * q.val + 1) p = (D.ys q)[p]? :=
  D.toGen.rayRef_y q p

/-- **The cut ray of the leaf `q` in `X`**, `−w·π_q(u_q)`. -/
theorem rayRef_cutX (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * (D.a q).val)) (D.c q) =
      some (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q)) :=
  D.toGen.rayRef_cutX q

/-- **The cut ray of the leaf `q` in `Y`**, `+w'·π_q(X)`. -/
theorem rayRef_cutY (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * q.val + 1) (D.d q) =
      some (siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) :=
  D.toGen.rayRef_cutY q

/-- **The first ray of the wire of the leaf `q`**, `+w·π_q(X)`. -/
theorem rayRef_wire₀ (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * q.val + 1)) 0 =
      some (siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) :=
  D.toGen.rayRef_wire₀ q

/-- **The second ray of the wire of the leaf `q`**, `−w'·π_q(X)`. -/
theorem rayRef_wire₁ (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * q.val + 1)) 1 =
      some (siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) :=
  D.toGen.rayRef_wire₁ q

/-- **Every ray of the union** is a ray of a star of `X`, of a wire, or of a star of `Y`. -/
theorem rayRef_cases {k p : Nat} {x : Term signature} (h : D.union.rayRef k p = some x) :
    (∃ s : Fin m, k = 2 * (2 * s.val) ∧ (D.xs s)[p]? = some x) ∨
      (∃ q : Fin A.leafRoutes.length, k = 2 * (2 * q.val + 1) ∧
        ((p = 0 ∧ x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
          (p = 1 ∧ x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X))) ∨
      ∃ q : Fin A.leafRoutes.length, k = 2 * q.val + 1 ∧ (D.ys q)[p]? = some x :=
  D.toGen.rayRef_cases h

/-- **Every star of the union** is a star of `X`, a wire, or a star of `Y`. -/
theorem isSome_cases {k : Nat} (h : (D.union k).isSome) :
    (∃ s : Fin m, k = 2 * (2 * s.val)) ∨
      (∃ q : Fin A.leafRoutes.length, k = 2 * (2 * q.val + 1)) ∨
      ∃ q : Fin A.leafRoutes.length, k = 2 * q.val + 1 :=
  D.toGen.isSome_cases h

/-- **The stars of `X` are stars of the union.** -/
theorem isSome_x (s : Fin m) : (D.union (2 * (2 * s.val))).isSome :=
  D.toGen.isSome_x s

/-- **The leaf whose cut ray a star of `X` holds is unique**: `a` is injective. -/
theorem a_inj {q q' : Fin A.leafRoutes.length} (h : D.a q = D.a q') : q = q' :=
  Option.some.inj (((D.hab (D.a q') q).mpr h).symm.trans ((D.hab (D.a q') q').mpr rfl))

/-! ### The links of the union -/

/-- **The rays of the union with a colour of the interface**: the cut rays of `X` and `Y`, and the
rays of the wires. -/
theorem selected {e : Nat × Nat} {x : Term signature} (hx : D.union.rayRef e.1 e.2 = some x)
    (hs : HasSelectedColour (siteColours (cutSites A w w')) x) :
    (∃ q : Fin A.leafRoutes.length, e = (2 * (2 * (D.a q).val), D.c q) ∧
        x = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q)) ∨
      (∃ q : Fin A.leafRoutes.length, e = (2 * q.val + 1, D.d q) ∧
        x = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) ∨
      (∃ q : Fin A.leafRoutes.length, e = (2 * (2 * q.val + 1), 0) ∧
        x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
      ∃ q : Fin A.leafRoutes.length, e = (2 * (2 * q.val + 1), 1) ∧
        x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X :=
  D.toGen.selected hx hs

/-- **The links of the union**: for each leaf `q`, the cut ray of `X` with the first ray of the wire
of `q`, and the second ray of that wire with the cut ray of `Y`, each in both orders. -/
theorem dual {e e' : Nat × Nat} {x y : Term signature}
    (hx : D.union.rayRef e.1 e.2 = some x) (hy : D.union.rayRef e'.1 e'.2 = some y)
    (hd : Dual (siteColours (cutSites A w w')) x y) :
    ∃ q : Fin A.leafRoutes.length,
      (e = (2 * (2 * (D.a q).val), D.c q) ∧ e' = (2 * (2 * q.val + 1), 0) ∧
          x = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q) ∧
          y = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
        (e = (2 * (2 * q.val + 1), 0) ∧ e' = (2 * (2 * (D.a q).val), D.c q) ∧
          x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X ∧
          y = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q)) ∨
        (e = (2 * (2 * q.val + 1), 1) ∧ e' = (2 * q.val + 1, D.d q) ∧
          x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X ∧
          y = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) ∨
        (e = (2 * q.val + 1, D.d q) ∧ e' = (2 * (2 * q.val + 1), 1) ∧
          x = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X ∧
          y = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) :=
  D.toGen.dual hx hy hd

/-- **The link at `w·π_q`**: the cut ray of `X` and the first ray of the wire. -/
theorem link₁ (q : Fin A.leafRoutes.length) :
    Dual (siteColours (cutSites A w w'))
      (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q))
      (siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) :=
  D.toGen.link₁ q

/-- **The family `MultiCut.solution D.u N` solves the links**: both links of the leaf `q` equate
`u q` with the `X` of the wire, and `cutSubst (u q) N` sends the `X` of the cut ray of `Y` to
`u q`. It is E10's `GenMultiCutData.solved` at the offset `K = 0`: `MultiCut.solution u N` is
defined as `GeneralMultiCut.solution u N 0` (#468's C3), `N + q·0` reducing to `N`. -/
theorem solved (N : Nat) :
    D.union.LinksSolvedBySubstitutions (siteColours (cutSites A w w'))
      (MultiCut.solution D.u N) :=
  D.toGen.solved N 0

/-! ### The classes of the union -/

/-- **The star of `X` that holds the cut ray of the leaf `q` reaches the wire of `q`.** -/
theorem reach_w (q : Fin A.leafRoutes.length) :
    D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val))
      (2 * (2 * q.val + 1)) :=
  D.toGen.reach_w q

/-- **And the star of `Y` of the leaf `q`**, through the wire. -/
theorem reach_y (q : Fin A.leafRoutes.length) :
    D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val)) (2 * q.val + 1) :=
  D.toGen.reach_y q

/-- **Links keep the star of `X` of the class.** -/
theorem linked_classOf {i j : Nat}
    (h : D.union.Linked (siteColours (cutSites A w w')) i j) :
    MultiCut.classOf D.a i = MultiCut.classOf D.a j :=
  D.toGen.linked_classOf h

/-- **And so does reachability**: two stars of one class have one star of `X`. -/
theorem reach_classOf {i j : Nat}
    (h : D.union.LinkReach (siteColours (cutSites A w w')) i j) :
    MultiCut.classOf D.a i = MultiCut.classOf D.a j :=
  D.toGen.reach_classOf h

/-! ### The star of a class -/

section Star

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The class of a star of `X` that holds the cut ray of the leaf `q` contracts to its fused
star**, E7's one-star composite of `xs (a q)` and `ys q`, up to a variant. The class is that star,
the wire of `q` and the star of `Y` of `q`. It is E10's `GenMultiCutData.star_variant` at `a q`,
with a bound `K` on the variables of `Y` (`MultiCutSpecialisation.exists_familyVarBound`), and
E10's fused star of `a q` is a variant of E7's one-star composite
(`MultiCutSpecialisation.variant_oneStarRays`), the payloads' variables being below `N`
(`MultiCutSpecialisation.payload_varBound`). -/
theorem star_variant_some {N M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) (q : Fin A.leafRoutes.length)
    (h0 : (D.union (2 * (2 * (D.a q).val))).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * (2 * (D.a q).val), h0⟩)).Variant
      (listStar (oneStarRays (D.xs (D.a q)) (D.ys q) (D.c q) (D.d q) (D.u q) N)) := by
  obtain ⟨K, hK⟩ := MultiCutSpecialisation.exists_familyVarBound D.ys
  have huN := MultiCutSpecialisation.payload_varBound D.hc
    (fun q => .address (w.1, w.2 ++ A.leafRoutes[q])) D.hu hN
  exact (D.toGen.star_variant hMGU hN hK H (D.a q) h0).trans
    (MultiCutSpecialisation.variant_oneStarRays D.hab hN hK huN q)

/-- **The class of a star of `X` that holds no cut ray is that star alone**, and contracts to it, up
to a variant. It is E10's `GenMultiCutData.star_variant` at `s`, with bounds `N` on the variables of
`X` and `K` on those of `Y` (`MultiCutSpecialisation.exists_familyVarBound`), which the statement
does not take: E10's fused star of a star that holds no leaf is that star, for every `N` and `K`
(`MultiCutSpecialisation.genFusedRays_of_none`). -/
theorem star_variant_none {M : Nat} (H : SolvableForest D.union (siteColours (cutSites A w w')) M)
    (s : Fin m) (hs : D.b s = none) (h0 : (D.union (2 * (2 * s.val))).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * (2 * s.val), h0⟩)).Variant (listStar (D.xs s)) := by
  obtain ⟨N, hN⟩ := MultiCutSpecialisation.exists_familyVarBound D.xs
  obtain ⟨K, hK⟩ := MultiCutSpecialisation.exists_familyVarBound D.ys
  have h := D.toGen.star_variant hMGU hN hK H s h0
  rwa [MultiCutSpecialisation.genFusedRays_of_none D.hab hs N K] at h

/-- **The class of each star `s` of `X` contracts to its fused star** `fusedRays … s`, up to a
variant. It is E10's `GenMultiCutData.star_variant` at `s`, with a bound `K` on the variables of
`Y` (`MultiCutSpecialisation.exists_familyVarBound`), and E10's fused star of `s` is a variant of
E8's (`MultiCutSpecialisation.variant_genFusedRays`, reversed), the payloads' variables being below
`N` (`MultiCutSpecialisation.payload_varBound`). -/
theorem star_variant {N M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) (s : Fin m)
    (h0 : (D.union (2 * (2 * s.val))).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * (2 * s.val), h0⟩)).Variant
      (listStar (fusedRays D.xs D.ys D.b D.c D.d D.u N s)) := by
  obtain ⟨K, hK⟩ := MultiCutSpecialisation.exists_familyVarBound D.ys
  have huN := MultiCutSpecialisation.payload_varBound D.hc
    (fun q => .address (w.1, w.2 ++ A.leafRoutes[q])) D.hu hN
  exact (D.toGen.star_variant hMGU hN hK H s h0).trans
    (MultiCutSpecialisation.variant_genFusedRays D.hab hN hK huN s).symm

/-- **The contraction of the union is the constellation of the fused stars**, up to presentation:
its classes are the stars of `X`, each with the wires and the stars of `Y` of the leaves whose cut
rays it holds. It is E10's `GenMultiCutData.contracted_equivalent`, with a bound `K` on the
variables of `Y` (`MultiCutSpecialisation.exists_familyVarBound`), and E10's constellation of the
fused stars is an equivalent presentation of E8's
(`MultiCutSpecialisation.presentationEquivalent_genFusedRays`, reversed). -/
theorem contracted_equivalent {N M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) :
    (contracted hMGU D.union (siteColours (cutSites A w w'))).PresentationEquivalent
      (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)) := by
  obtain ⟨K, hK⟩ := MultiCutSpecialisation.exists_familyVarBound D.ys
  have huN := MultiCutSpecialisation.payload_varBound D.hc
    (fun q => .address (w.1, w.2 ++ A.leafRoutes[q])) D.hu hN
  obtain ⟨e₁⟩ := D.toGen.contracted_equivalent hMGU hN hK H
  obtain ⟨e₂⟩ := MultiCutSpecialisation.presentationEquivalent_genFusedRays (c := D.c)
    (d := D.d) D.hab hN hK huN
  exact ⟨e₁.trans e₂.symm⟩

end Star

/-! ### The freeze -/

/-- **No ray of a fused star has a colour of the interface**: the rays of `X` and `Y` off the cut
rays have none, and `cutSubst (u q) N` is plain. It is E10's `GenMultiCutData.fused_not_selected`,
through `MultiCutSpecialisation.not_selected_fusedRays`, which holds for every bound and uses the
plain payloads (`D.hplain`): no bound on the variables is needed, and any `K` serves, here `1`. -/
theorem fused_not_selected (N : Nat) (s : Fin m) :
    ∀ x ∈ fusedRays D.xs D.ys D.b D.c D.d D.u N s,
      ¬ HasSelectedColour (siteColours (cutSites A w w')) x :=
  MultiCutSpecialisation.not_selected_fusedRays D.hab D.hplain
    (D.toGen.fused_not_selected N 1 s)

/-- **Freezing keeps the fused stars**, no ray of them having a colour of the interface
(`fused_not_selected`, `MultiCutSpecialisation.freeze_starsOf`). -/
theorem freeze_fused (N : Nat) :
    freeze (cutSites A w w') (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)) =
      starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N) :=
  MultiCutSpecialisation.freeze_starsOf _ _ (D.fused_not_selected N)

/-- **The frozen contraction of the union is the constellation of the fused stars**, up to
presentation. It is E10's `GenMultiCutData.frozenContraction_equivalent`, with a bound `K` on the
variables of `Y` (`MultiCutSpecialisation.exists_familyVarBound`), and E10's constellation of the
fused stars is an equivalent presentation of E8's
(`MultiCutSpecialisation.presentationEquivalent_genFusedRays`, reversed). -/
theorem frozenContraction_equivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {N M : Nat}
    (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) :
    (frozenContraction hMGU (cutSites A w w') D.union).PresentationEquivalent
      (starsOf (fusedRays D.xs D.ys D.b D.c D.d D.u N)) := by
  obtain ⟨K, hK⟩ := MultiCutSpecialisation.exists_familyVarBound D.ys
  have huN := MultiCutSpecialisation.payload_varBound D.hc
    (fun q => .address (w.1, w.2 ++ A.leafRoutes[q])) D.hu hN
  obtain ⟨e₁⟩ := D.toGen.frozenContraction_equivalent hMGU hN hK H
  obtain ⟨e₂⟩ := MultiCutSpecialisation.presentationEquivalent_genFusedRays (c := D.c)
    (d := D.d) D.hab hN hK huN
  exact ⟨e₁.trans e₂.symm⟩

end MultiCutData

/-! ## The multi-link composite -/

/-- **The multi-link composite**: the wired cut at a negative `⅋`-product `A`, through one wire per
leaf, of `X = ⊎ₛ [xs s]`, a member of `⊢ A, Γ` with `A` at `w`, and `Y = ⊎_q [ys q]`, one of
`⊢ A^⊥, Δ` with `A^⊥` at `w'`, the placement apart, the star `ys q` holding the cut ray of the leaf
`q` at `d q`, the star `xs (a q)` holding its cut ray at `c q`, each star of `X` at most one cut
ray (`a` and `b` inverse), no other ray of either side with a colour of the interface, and the
variables of the rays of `X` below `N`, is, up to presentation, the constellation of the fused
stars, `⊎ₛ [fusedRays … s]`. No hypothesis is added. It is proved from E10's `wiredCut_genMulti`,
with a bound `K` on the variables of the stars of `Y`, which exists since they are finitely many
rays (`MultiCutSpecialisation.exists_familyVarBound`): E10's constellation of the fused stars is an
equivalent presentation of E8's (`MultiCutSpecialisation.presentationEquivalent_genFusedRays`), the
payloads' variables being below `N` (`MultiCutSpecialisation.payload_varBound`). -/
theorem wiredCut_multi
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∀ {A : Formula} (_hA : IsNegPar A) {w w' : SequentVertex} {Γ Δ : Placement} {m : Nat}
      (_hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
      (xs : Fin m → List (Term signature)) (ys : Fin A.leafRoutes.length → List (Term signature))
      (_hX : placed ((A, w) :: Γ) (starsOf xs)) (_hY : placed ((A.dual, w') :: Δ) (starsOf ys))
      (a : Fin A.leafRoutes.length → Fin m) (b : Fin m → Option (Fin A.leafRoutes.length))
      (_hab : ∀ s q, b s = some q ↔ a q = s)
      (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
      (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
      (_hu : ∀ q, (xs (a q))[c q]'(hc q) =
        siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q))
      (_hv : ∀ q, (ys q)[d q]'(hd q) = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X)
      (_hfreeX : ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
        ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p])
      (_hfreeY : ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
        ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p])
      {N : Nat} (_hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N),
      (wiredCut hMGU A w w' (starsOf xs) (starsOf ys)).PresentationEquivalent
        (starsOf (fusedRays xs ys b c d u N)) := by
  intro A hA w w' Γ Δ m hap xs ys hX hY a b hab c d hc hd u hu hv hfreeX hfreeY N hN
  obtain ⟨K, hK⟩ := MultiCutSpecialisation.exists_familyVarBound ys
  obtain ⟨e₁⟩ := wiredCut_genMulti hMGU hA hap xs ys hX hY a c d hc hd u hu hv hfreeX hfreeY hN hK
  have huN := MultiCutSpecialisation.payload_varBound hc
    (fun q => .address (w.1, w.2 ++ A.leafRoutes[q])) hu hN
  obtain ⟨e₂⟩ : (starsOf (fusedRays xs ys b c d u N)).PresentationEquivalent
      (starsOf (genFusedRays xs ys a c d u N K)) :=
    MultiCutSpecialisation.presentationEquivalent_genFusedRays hab hN hK huN
  exact ⟨e₁.trans e₂.symm⟩

end TranscendentalSyntax.MLL.LocalisedStellar
