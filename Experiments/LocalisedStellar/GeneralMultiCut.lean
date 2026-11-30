import Experiments.LocalisedStellar.OneStarCut
import Experiments.LocalisedStellar.NegParArrows

/-!
# The localised stellar model: the multi-link composite, several cut rays per star

In the localised stellar model ((V0) in #58, C3), in its regime R00: the wired cut at a negative
`⅋`-product, through one wire per leaf, of two constellations, each star of the second holding the
cut ray of its leaf and each star of the first the cut rays of any number of leaves, computed
explicitly, up to presentation: the constellation of the fused stars. From #468's C2 on, this is
the one proof of the multi-link composite in the model, and this module owns the definitions and
tools that the composites share. E8's multi-link composite (`LocalisedStellar.MultiCut`), whose
stars hold at most one cut ray each, is derived from it for an injective `a`, through the renaming
of the fused stars of `LocalisedStellar.MultiCutSpecialisation`; both modules are above this one.
K3's explicit representative (`LocalisedStellar.ExplicitRepresentative`) computes its composite
`∂ ∘ E` through it, where one star of `E` holds the cut rays of all the outputs that come from its
input. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, with its tools
in the module namespaces `GeneralMultiCut` and, for the tools it shares with E8's composite,
`MultiCut` and, for the freezing lemma of both, `MultiCutSpecialisation`.

**The multi-link composite, several cut rays per star** (`wiredCut_genMulti hMGU`). Let `A` be a
negative `⅋`-product (`IsNegPar A`), `X = ⊎ₛ [xs s]` (`starsOf xs`, one star for each
`s : Fin m`) a member of `⊢ A, Γ` with `A` at `w`, and `Y = ⊎_q [ys q]` (one star for each leaf
`q : Fin A.leafRoutes.length`) a member of `⊢ A^⊥, Δ` with `A^⊥` at `w′`, the placement
`(A, w), (A, w′), Γ, Δ` apart. For each leaf `q`, let the star `ys q` hold the cut ray
`+w′·π_q(X)` at `d q`, and the star `xs (a q)` the cut ray `−w·π_q(u_q)` at `c q`, where `a` need
not be injective: the star `xs s` holds the cut rays of all the leaves `q` with `a q = s`
(`genHeldLeaves a s`, in increasing `q`). Let no other ray of either side have a colour of the
interface (`cutSites A w w'`), the variables of the rays of `X` be below `N`, and those of every
star of `Y` below `K`. Then the wired cut `wiredCut hMGU A w w' X Y` is, up to presentation
(`PresentationEquivalent`: a bijection of the star occurrences, with corresponding stars
variants), `⊎ₛ [genFusedRays xs ys a c d u N K s]`: the rays of `xs s` off its cut positions
(`genKeptRays`, a filter on the positions), then, for each held leaf `q` in increasing order, the
rays of `ys q` off `d q` under `cutSubst (u q) (N + q·K)` (E7's `cutSubst`: `x ↦ u q`, and every
other variable `y ↦ y + N + q·K`). A star that holds no cut ray is kept. No hypothesis is added:
the payloads `u q` are plain because `X` is a member, so its rays are located, and the leaves of
`A` at `w` are apart from those at `w′` because the placement is.

**The proof**: the wired cut contracts the union of `X`, the wiring and `Y`, one class for each star
of `X`; the classes are contracted by their principal substitutions, and the contraction is frozen.
- *The union and its links* (`GenMultiCutData.union`, the model's `cutUnion`, `(X ⊎ W) ⊎ Y` for the
  wiring `W`; `rayRef_x`, `rayRef_w`, `rayRef_y`, `rayRef_cases`, `selected`, `dual`, `solved`). The
  star `s` of `X` is at `2(2s)`, the wire of `q` at `2(2q + 1)` and the star `ys q` at `2q + 1`. At
  a leaf of a negative `⅋`-product the literal is negative (`IsNegPar.route_negative`,
  `LocalisedStellar.NegParArrows`), so by the model's `rayRef_wiring` the star `q` of the wiring is
  the wire `[+w·π_q(X), −w′·π_q(X)]` of the leaf `q`, in leaf order
  (`MultiCut.rayRef_wiring_negPar`). The rays of the union with a colour of the interface are the
  cut rays and the wires' rays, and its links are, for each leaf `q`, the cut ray of `X` with the
  first ray of the wire of `q`, and the second ray of that wire with the cut ray of `Y`: two leaves
  at one address are one (`MultiCut.route_inj`, from the main library's `Formula.leafRoutes_nodup`),
  and the leaves at `w` are apart from those at `w′`. None of these uses that `a` is injective, and
  E8's `MultiCutData` has them through `MultiCutData.toGen`.
- *The classes*: links keep `MultiCut.classOf a`, the star of `X` that a star of the union goes
  with (`linked_classOf`, `reach_classOf`), and the star `a q` reaches the wire and the star of `Y`
  of `q` (`reach_w`, `reach_y`). So there is one class for each star `s` of `X`: `s`, with the wire
  and the star of `Y` of every leaf that `s` holds, a star-shaped tree with one branch of two links
  per held leaf. A star that holds no cut ray is a class alone.
- *The rays of a fused star, by reference* (`refs`, `val`, `fused_eq_map`). `refs s` lists the
  references in the union of the rays of `genFusedRays … s`, in its order: `(2(2s), p)` for the
  positions `p` of `xs s` off the cut positions, in increasing `p`, then `(2q + 1, p)` for the
  positions `p` of `ys q` off `d q`, block by block in increasing `q`. The fused star is `refs s`
  mapped by `val`, the ray of the union under the solution below, and `refs s` has no repetition
  (`refs_nodup`).
- *The star of a class* (`star_variant`), by the model's `rawStar_variant_of_mutual_instances`,
  with one substitution per held leaf. Forth: the family `GeneralMultiCut.solution u N K` (the
  identity on `X`, `u q` on the wire of `q` and `cutSubst (u q) (N + q·K)` on `ys q`) solves every
  link (`solved`), so it factors through the principal substitutions (the model's
  `exists_factor_principalSubst`). Back: `μ` is `θ_s` below `N`, and `θ_{ys q}` shifted by
  `N + q·K` above, read off as `θ_{ys ((z − N) / K)}` at `(z − N) % K`. The two links of `q` make
  `θ_s u_q = θ_{ys q} X`, and the offsets keep the blocks `[N + q·K, N + (q + 1)·K)` of the held
  leaves apart, which uses the bound `K`. A free port lies in the class (the model's
  `contracted_star_rays`), so it is a ray of `xs s` off the cut positions or of a held `ys q` off
  `d q`; the free ports and the positions of the fused star correspond one to one through the
  position in `refs s` (the model's `freeRayRef_inj` and `exists_freeRayRef_of_hasVertexAt`).
- *The contraction* (`contracted_equivalent`) has one star for each class, so an `IndexBijection`
  between the classes and the stars of `X`, and the main library's `RawConstellation.ofFamilyEquiv`,
  present it as `⊎ₛ [genFusedRays … s]`.
- *The freeze* (`fused_not_selected`, `freeze_fused`, `frozenContraction_equivalent`): no ray of a
  fused star has a colour of the interface, each `cutSubst (u q) (N + q·K)` being plain
  (`oneStar_plainTerm_cutSubst`), so freezing keeps them (`MultiCutSpecialisation.freeze_starsOf`,
  for any `starsOf F` with no ray of a colour of the interface), and the model's
  `freeze_presentationEquiv` carries the contraction over.
- *The wired cut*: the model's `wiredCut_contraction` gives the solvable forest and presents the
  wired cut by the frozen contraction of the union.

**The definitions and tools shared with E8's composite**, owned here from #468's C2 on, moved
unchanged and under their names from `LocalisedStellar.MultiCut` (E8's module, above this one):
- `starsOf`, in both composites' statements, and E8's `fusedRays`, the fused stars when each star
  of `X` holds at most one cut ray. One value changed in the move, as declared (C4, below):
  `fusedRays`' `some` branch is E7's `oneStarRays`.
- E8's tools, in the module namespace `MultiCut`, stated for any lists and indices: one star for
  each index (`starsOf_apply`, `rayRef_starsOf`, `rayRef_starsOf_fin`, `lt_of_starsOf`,
  `isSome_starsOf`, `starsOf_starAt`); the wires of a negative `⅋`-product (`rayRef_wiring_negPar`,
  `route_inj`, `link₂`); and the payloads, E8's solution of the links and the classes
  (`cutPayload`, `cutPayload_fin`, `solution`, `solution_x`, `solution_w`, `solution_y`, `ownerAt`,
  `ownerAt_fin`, `classOf`, `classOf_x`, `classOf_w`, `classOf_y`). `MultiCut.solution u N`, the
  identity on `X`, `u q` on the wire of `q` and `cutSubst (u q) N` on `ys q`, is the family that
  E8's `MultiCutData.solved` states solves the links. From #468's C3 on it is E10's
  `GeneralMultiCut.solution u N 0` by definition, and `solution_x`, `solution_w` and `solution_y`
  are E10's at `K = 0`.

**The freezing lemma of both composites** (`MultiCutSpecialisation.freeze_starsOf`), owned here
from #468's C3 on, moved under its name, with its statement and proof unchanged, from
`LocalisedStellar.MultiCutSpecialisation` (#468's C1, above this module): freezing keeps
`starsOf F` when no ray has a colour of `L₁`. E10's `GenMultiCutData.freeze_fused` and E8's
`MultiCutData.freeze_fused` are both proved through it.

**The tools**, in the module namespace `GeneralMultiCut`: positions in a list with one entry
removed, beside E7's `erasedPos` and `unerasedPos` (`unerasedPos_erasedPos`, `unerasedPos_inj`,
`getElem_eraseIdx`); and the solution of the links, one offset per leaf (`solution`, `solution_x`,
`solution_w`, `solution_y`), of which E8's `MultiCut.solution` is the offset `K = 0`. The tools in
`MultiCut` above, E7's positions (`erasedPos`, `unerasedPos`, `erasedPos_lt`, `unerasedPos_lt`,
`unerasedPos_ne`, `erasedPos_unerasedPos`) and Lean core's `List.Nodup.idxOf_getElem`, the index of
an entry of a list with no repetition, are used as they are stated.

**What some names mean, exactly.**
- `starsOf f` is the constellation with one star `listStar (f i)` for each `i : Fin n`, in order
  (`RawConstellation.ofList`); a star may have no ray.
- `fusedRays xs ys b c d u N s` is defined for every `s`; it is the star of the class of `s` only
  under the hypotheses of E8's `wiredCut_multi`.
- `genHeldLeaves a s`, `genKeptRays xs a c s` and `genFusedRays xs ys a c d u N K s` are defined
  for every argument; `genFusedRays … s` is the star of the class of `s` only under the hypotheses
  of `wiredCut_genMulti`.
- `GenMultiCutData A w w' m` bundles the data and hypotheses of `wiredCut_genMulti` but for the
  placements and the bounds `N` and `K`, with the two facts that its proof derives from the
  placements (`hplain`, the payloads plain; `hww`, the leaves at `w` apart from those at `w′`). E8's
  `MultiCutData` is it with an inverse `b` of `a` (`hab`), and `MultiCutData.toGen` forgets them. It
  is a proof device, not a notion of the sources.
- `MultiCut.cutPayload u i` and `MultiCut.ownerAt a i` take the junk values `X` and `0` past the
  leaves. `MultiCut.solution`, `MultiCut.classOf` and `GeneralMultiCut.solution` read an index of
  the union in its three blocks, and they mean what their docstrings say only at the union's stars.
- `MultiCut.solution u N` is `GeneralMultiCut.solution u N 0` by definition, from #468's C3 on;
  at the star of `Y` of the leaf `q`, `N + q·0` reduces to `N`. This `K = 0` is an offset of the
  solution of the links, which holds for every `K`, not a bound on the variables of `Y`.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is explicit wherever a contraction or the wired cut occurs, and it is never discharged. It is the
first explicit argument of `wiredCut_genMulti`; in `GenMultiCutData.star_variant`,
`contracted_equivalent` and `frozenContraction_equivalent` it is the first explicit argument after
the data `D : GenMultiCutData A w w' m`, the namespace's variable, as on the research branch and as
in E8's `MultiCutData`. The other 65 declarations do not take it. Beyond it, and the formulas,
vertices, lists, indices and terms that each statement names, the theorems assume exactly:
- `wiredCut_genMulti`: `IsNegPar A` (`_hA`); the apartness of `(A, w), (A, w′), Γ, Δ` (`_hap`);
  `starsOf xs` placed at `(A, w), Γ` (`_hX`) and `starsOf ys` at `(A^⊥, w′), Δ` (`_hY`);
  `c q < (xs (a q)).length` (`hc`) and `d q < (ys q).length` (`hd`); the two cut rays,
  `(xs (a q))[c q] = siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q)` (`_hu`) and
  `(ys q)[d q] = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X` (`_hv`); that no other
  ray has a colour of the interface, at a position `p` of `xs s` with `p ≠ c q` for every `q` with
  `a q = s` (`_hfreeX`) or of `ys q` with `p ≠ d q` (`_hfreeY`); and the bounds
  `∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N` (`_hN`) and
  `∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K` (`_hK`). Unlike E8's `wiredCut_multi`, it has no `b`
  and no `_hab`, and it has the bound `_hK`;
- the theorems on `D : GenMultiCutData A w w' m`, beyond its fields: `star_variant`: the bounds
  `hN` and `hK`, a solvable forest `H` of the union for the interface's colours, and that the union
  has a star at `2(2s)` (`h0`); `contracted_equivalent` and `frozenContraction_equivalent`: `hN`,
  `hK` and `H`; `rayRef_cases`: a ray of the union; `selected`: a ray of the union with a colour of
  the interface; `dual`: two rays of the union and a link between them; `isSome_cases`: a star of
  the union; `linked_classOf`: a link of the union; `reach_classOf`: a path of links; `val_x`,
  `val_y`: a position (`hp`); `mem_refs_x`: a position off the cut positions (`hp`, `hk`);
  `mem_refs_y`: a held leaf and a position off `d q` (`hq`, `hp`, `hpd`); `refs_cases`: a
  reference (`he`); the others nothing more;
- the tools: `GeneralMultiCut.unerasedPos_erasedPos`: `p ≠ c` (`hpc`); `unerasedPos_inj`: equal
  images (`h`); `getElem_eraseIdx`: `c` and `k` in range (`hc`, `hk`);
  `MultiCut.rayRef_wiring_negPar`: `IsNegPar A`; `MultiCut.route_inj`: equal addresses of two
  leaves; `MultiCut.lt_of_starsOf`: a star of `starsOf F`; `MultiCutSpecialisation.freeze_starsOf`:
  no ray of the lists with a colour of `L₁` (`h`); the others nothing.

**Source contract** (agent PP's package, §5). The localised stellar model of
`LocalisedStellar.Core`, whose header states its contract in full, in the regime R00, the repaired
model: intrinsic polarity, the one-class pole, the localised universe, admissibility, static
saturation and the wired cut, under the hypotheses H1–H4; not ES2022 as printed, nor unrestricted
stellar resolution. It works on the library's ray-injective execution (ES2022 Def 2.27 read through
ES2020 Def 18 and thesis §49.16), with ES2022's correctness, counting correct saturated classes.
`hMGU` wherever a contraction or the wired cut occurs, never discharged. The multi-link composite
with several cut rays per star is a presentation equivalence of representatives, not a general cut
theorem: for the cut at a negative `⅋`-product through one wire per leaf, of a constellation whose
stars hold any number of cut rays and one with one star for each leaf, holding that leaf's cut ray,
with the hypotheses exactly as `wiredCut_genMulti` states them. R00 is one of the regimes
investigated (R00, R10, R01 and R11; `docs/phase-report-foundational.md`, §2.4). Nothing here
claims that R00 is the correct interpretation of stellar resolution, or that these results hold for
Eng–Seiller's calculus without qualification.

**What is not claimed.**
- Anything about classes: the composite is computed on representatives. Its use for the classes of
  `admStar`, the explicit representative of K3, is in `LocalisedStellar.ExplicitRepresentative`.
- A cut theorem beyond the stated hypotheses: the second side has one star for each leaf, holding
  that leaf's cut ray; composites outside these hypotheses are not computed here.
- That `genFusedRays … s` is the star of a class outside the hypotheses of `wiredCut_genMulti`, or
  `fusedRays … s` outside those of E8's `wiredCut_multi`, or that the order of the fused rays is
  canonical: the equality is up to presentation.
- Here, anything about E8's composite beyond the definitions and tools it shares: its derivation
  from this one is above this module, in `LocalisedStellar.MultiCutSpecialisation` (the renaming of
  the fused stars) and `LocalisedStellar.MultiCut` (`wiredCut_multi` and the wrappers of
  `MultiCutData`).
- That `erasedPos` or `unerasedPos` means anything at the removed position.
- Anything of Lemma S or D2: neither is used, and `IsNegPar` is E1's one inductive.
- Anything about other regimes.

**The public surface.** All 69 declarations are public: E10's 45, as the promotion's map keeps
them, less the row that E10's duplicate check reclassified as replaceable (below), the 23 that
#468's C2 moved here from `LocalisedStellar.MultiCut`, and the one that #468's C3 moved here from
`LocalisedStellar.MultiCutSpecialisation`. 40 are in the model's namespace (the structure
`GenMultiCutData` and 33 in its namespace among them), the module's 7 tools in `GeneralMultiCut`,
E8's 21 tools in `MultiCut`, and #468's C1's one in `MultiCutSpecialisation`.
- the statements' definitions and the headline: `starsOf` and `fusedRays` (moved), and
  `genHeldLeaves`, `genKeptRays`, `genFusedRays` and `wiredCut_genMulti`;
- the data and the proof: `GenMultiCutData`, and in its namespace `union`, `rayRef_x`, `rayRef_w`,
  `rayRef_y`, `rayRef_cutX`, `rayRef_cutY`, `rayRef_wire₀`, `rayRef_wire₁`, `rayRef_cases`,
  `isSome_cases`, `isSome_x`, `selected`, `dual`, `link₁`, `solved`, `reach_w`, `reach_y`,
  `linked_classOf`, `reach_classOf`, `refs`, `val`, `val_x`, `val_y`, `mem_refs_x`, `mem_refs_y`,
  `refs_cases`, `refs_nodup`, `fused_eq_map`, `star_variant`, `contracted_equivalent`,
  `fused_not_selected`, `freeze_fused` and `frozenContraction_equivalent`;
- the tools: `GeneralMultiCut.unerasedPos_erasedPos`, `unerasedPos_inj`, `getElem_eraseIdx`,
  `solution`, `solution_x`, `solution_w` and `solution_y`; and, moved, `MultiCut.starsOf_apply`,
  `rayRef_starsOf`, `rayRef_starsOf_fin`, `lt_of_starsOf`, `isSome_starsOf`, `starsOf_starAt`,
  `rayRef_wiring_negPar`, `route_inj`, `link₂`, `cutPayload`, `cutPayload_fin`, `solution`,
  `solution_x`, `solution_w`, `solution_y`, `ownerAt`, `ownerAt_fin`, `classOf`, `classOf_x`,
  `classOf_w` and `classOf_y`;
- the freezing lemma of both composites, moved: `MultiCutSpecialisation.freeze_starsOf`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`; for each of
E10's 45, equal to its research form's, for each of the 23 that C2 moved, to what it was in
`LocalisedStellar.MultiCut`, and for the one that C3 moved, to what it was in
`LocalisedStellar.MultiCutSpecialisation`; no set changed in #468's C3. All three for
`wiredCut_genMulti` (as the research build's record has it), for `GenMultiCutData`'s
`star_variant`, `contracted_equivalent`, `fused_eq_map`, `fused_not_selected`, `freeze_fused`,
`frozenContraction_equivalent` and `refs_nodup`, for `GeneralMultiCut.getElem_eraseIdx` and for
`MultiCutSpecialisation.freeze_starsOf`; none for `fusedRays`, `genHeldLeaves`, `genKeptRays`,
`genFusedRays`, `GeneralMultiCut.solution`, `MultiCut.cutPayload`, `cutPayload_fin`, `solution`,
`ownerAt`, `ownerAt_fin` and `classOf`; `propext` and `Quot.sound` for the other 48.

**The records** (#58). Agent K stated K3 by hand, with `C_neg ≃ Fam_×(M)` on nonempty families
(issuecomment-7224838632). Agent L2 proved E8's multi-link composite in its phase 4
(issuecomment-7230482761), and, in its phase 6 (issuecomment-7232119622), this composite with
several cut rays per star, for K3's explicit representative [Lean research, branch
`research/c3-r00-products`]: its statement was committed before any proof
(`Probe/R00ExplicitRepStatements.lean`, in a8c8df1, which no later commit touches), and its proof
in bff566a. Review 32 (issuecomment-7235747978) decided to promote the R00 results; agent PP's
package (issuecomment-7236523004, PR E10, its contract in §5), review 33
(issuecomment-7236752909), PP's addendum (issuecomment-7237456343) and PP's gate tools
(issuecomment-7238176614) set their names, contracts and checks. The review of #464
(issuecomment-7258382249) kept the case of several cut rays per star for E10, and read E8's
composite as a presentation equivalence of representatives, not a general multi-port theorem.
#468, the C3 consolidation after E10 and E12, made this module the one owner of the cut layer:
its plan (issuecomment-7272529235, C2 and C4), the plan's review (issuecomment-7272779396, "C2: one
proof owner, preserve the API"), and the review of its step C1 (#469, issuecomment-7274210284,
"C2 follow-ups"). The review of its step C2 (#470, issuecomment-7276160842, "P2 — residual
duplication") asked for one solution of the links and one freezing lemma, which its step C3 made.

**Changes from the research proofs.** The probes `Probe/R00ExplicitRepStatements.lean` (blob
024ca65, last changed in a8c8df1), its first section, and `Probe/R00GenMultiCut.lean` (blob
3c2aea3, last changed in bff566a) of branch `research/c3-r00-products` at 408998d, with statements
and proofs unchanged but for these.
- *The statement is written out.* The probe's statement proposition `GenMultiCutStatement hMGU` is
  not ported: its content, with its binder names, is the type of `wiredCut_genMulti`, which the
  probe typed by it. `genHeldLeaves`, `genKeptRays` and `genFusedRays` come from the statement's
  probe; its `example` on closed data is not ported (the probes' examples are not rows).
- *Names.* The probes' namespace `…LocalisedStellar.ProbeR00` is the model's, and the prefix `gm_`
  the module namespace `GeneralMultiCut`. The probe's `mc_` names are their promoted forms: E8's
  `MultiCut.classOf`, `classOf_x`, `classOf_w`, `classOf_y`, `rayRef_starsOf`,
  `rayRef_starsOf_fin`, `lt_of_starsOf`, `isSome_starsOf`, `starsOf_starAt`, `route_inj` and
  `link₂`, with `MultiCut.cutPayload`, `cutPayload_fin` and `rayRef_wiring_negPar` for
  `mc_payloadAt`, `mc_payloadAt_fin` and `mc_rayRef_wiring`; E7's `erasedPos`, `unerasedPos`,
  `erasedPos_lt`, `unerasedPos_lt`, `unerasedPos_ne` and `erasedPos_unerasedPos` for the copies
  that E8's map replaced; and E7's `oneStar_plainTerm_cutSubst` for `mc_plainTerm_cutSubst`.
- *One copy is dropped*, found by E10's duplicate check and reclassified as replaceable on the
  coordinator's decision: the probe's `gm_idxOf_getElem` states Lean core's
  `List.Nodup.idxOf_getElem` (the same type hash, 2456746165), with the index `i` implicit where
  core's is explicit. Its one use, in `GenMultiCutData.star_variant`, is core's lemma,
  `(D.refs_nodup s).idxOf_getElem k hk'`, as the probe itself uses it in `er_kept`.
- The module header is new. Docstrings are made exact, with no change to any statement: they name
  `wiredCut_genMulti` for the probe's statement proposition and E8's `fusedRays`, `MultiCutData`
  and `MultiCut.solution`; `genKeptRays`' and `genFusedRays`' remarks are marked as not proved
  here; `genFusedRays`' says where it is the star of a class; `GenMultiCutData`'s says it is a
  proof device; "a `⅋` of negative literals" is "a negative `⅋`-product" (`IsNegPar`);
  `wiredCut_genMulti`'s states its hypotheses and says that the equality is up to presentation; the
  three solution lemmas, which had none, have one. Lines longer than 100 characters after the
  renames are broken, with no other change.

**Changes in #468's C2**, which made this module the one owner of the cut layer.
- *The shared definitions and tools moved here* from `LocalisedStellar.MultiCut`: `starsOf`,
  `fusedRays` and the 21 `MultiCut` tools above, before the import between the two modules was
  reversed. Their names are kept, a module move not entailing a namespace migration (the review's
  decision, issuecomment-7272779396), so `MultiCut.starsOf_apply`, for example, is still
  `MultiCut.starsOf_apply`, filed here. Their statements, proofs and docstrings are unchanged, but
  for `fusedRays`' value and docstring (C4).
- *`fusedRays`' `some` branch is E7's `oneStarRays (xs s) (ys q) (c q) (d q) (u q) N`* (C4, the
  review of #464, P2.2), a declared change of value: E8's module had it written out,
  `(xs s).eraseIdx (c q) ++ ((ys q).eraseIdx (d q)).map (Term.subst (cutSubst (u q) N))`, which
  is `oneStarRays`' value at these arguments. Seven of the proofs that unfold `fusedRays`, in E9's
  `LocalisedStellar.Decomposition`, unfold `oneStarRays` too.
- *E8's composite is derived from this one*, above this module: the renaming of the fused stars
  (`LocalisedStellar.MultiCutSpecialisation`, C1) and E8's `wiredCut_multi` and `MultiCutData`
  lemmas as its wrappers (`LocalisedStellar.MultiCut`). E8's own proof, the one-star argument run
  leaf by leaf, is deleted.
- *The wires' lemmas come after `GenMultiCutData`*, a remark on the order: the statements of
  `MultiCut.route_inj`, `MultiCut.link₂`, `GenMultiCutData` and its lemmas contain one auxiliary
  proof, of `q < A.leafRoutes.length` for `A.leafRoutes[q]`, which Lean names after the first
  declaration of the module that needs it. In this order it keeps E10's name,
  `GenMultiCutData._proof_1`, and `route_inj` and `link₂` cite it where E8's module had
  `MultiCut.route_inj._proof_1`, a proof of the same statement.
- *Docstrings.* `fusedRays`' names `oneStarRays`; `genKeptRays`' and `genFusedRays`' remarks say
  where they are proved for an injective `a`. No statement changes.

**Changes in #468's C3**, which left one solution of the links and one freezing lemma (the review of
#470, issuecomment-7276160842, P2). Every statement and name is unchanged.
- *`MultiCut.solution u N` is `GeneralMultiCut.solution u N 0` by definition*, a declared change of
  value. It was written out: at `k`, `cutSubst (MultiCut.cutPayload u (k / 2)) N` if
  `k % 2 = 1`, else `fun _ => MultiCut.cutPayload u (k / 2 / 2)` if `k / 2 % 2 = 1`, else
  `Term.var`. That is the value of `GeneralMultiCut.solution u N 0` with `N` for `N + k / 2 * 0`, a
  term that reduces to `N`: the two were equal by definition before, as E8's `MultiCutData.solved`
  used. So `MultiCut.cutPayload`, `cutPayload_fin` and E10's solution come first in the module,
  then E8's solution and the classes.
- *`MultiCut.solution_x`, `solution_w` and `solution_y` are E10's at `K = 0`*:
  `GeneralMultiCut.solution_x u N 0 s`, `solution_w u N 0 q` and `solution_y u N 0 q`, with their
  statements, `N + q·0` reducing to `N` in the third. Their own proofs by cases on the index are
  deleted.
- *`MultiCutSpecialisation.freeze_starsOf` moved here* from
  `LocalisedStellar.MultiCutSpecialisation` (#468's C1), under its name, with its statement and
  proof unchanged, after the tools on `starsOf`, where both freeze proofs can use it; its docstring
  says so. E10's `GenMultiCutData.freeze_fused` is now proved through it, as E8's
  `MultiCutData.freeze_fused` already was, and its own case analysis of the rays of
  `starsOf (genFusedRays …)` is deleted.

**Imports.** The module imports the two modules that own what it uses and that no other of them
imports, minimised by the build and CheckImports, as E8's module imported them before #468's C2:
- `LocalisedStellar.OneStarCut` (E7), which owns `cutSubst`, `erasedPos`, `unerasedPos`, their
  lemmas, `oneStarRays` and `oneStar_plainTerm_cutSubst`; in its closure are the model's
  `BlockFusion` (`cutSites`, `cutUnion`, `wiredCut_contraction`, `contracted_star_rays`),
  `WiredCut` (`wiring`, `wiredCut`), `WiringRelocation` (`rayRef_wiring`, `exists_route_of_wiring`,
  `dual_siteColours_iff`), `UnionContraction` (the rays and stars of a disjoint union),
  `ForestContraction` (`SolvableForest`, `forestClass`, `principalSubst`, `contractedStar`,
  `freeRayRef` and their lemmas), `FrozenCut` (`frozenContraction`), `Freezing` (`freeze`,
  `freeze_presentationEquiv`), `ContractionStages` (`rawStar_variant_of_mutual_instances`),
  `TestFrames` (`Located.rayRef_siteRay`, `subst_underlying_siteRay_inj`), `Interpretation`
  (`placed`), `SiteColours` and `Core`; and the main library's modules of constellations, diagrams
  and execution (among them `MultiLeafTransport`, `Formula.leafRoutes_nodup`;
  `ExecutionConstellation`, `RawConstellation.ofFamilyEquiv`; `Indexing`,
  `IndexBijection.ofBijective`);
- `LocalisedStellar.NegParArrows` (E1), which owns `IsNegPar` and `IsNegPar.route_negative`, and is
  not in the closure of the first.

Before #468's C2 the module imported `LocalisedStellar.MultiCut` (E8) only, for `starsOf` and the
`MultiCut` tools, which are now here. The probe imported `Probe/R00ExplicitRepStatements.lean`,
which imports the bridge's probe `Probe/R00Bridge.lean` (E12's,
`LocalisedStellar.TermCategoryBridge`); no declaration of the bridge is used here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The statements' definitions -/

/-- **One star per index**: the constellation `[f 0] ⊎ … ⊎ [f (n − 1)]`. -/
def starsOf {n : Nat} (f : Fin n → List (Term signature)) : RawConstellation signature :=
  RawConstellation.ofList ((List.finRange n).map fun i => listStar (f i))

/-- **The fused stars of a multi-link cut**, E8's: the star `s` of `X` is kept when it holds no cut
ray (`b s = none`); when it holds the cut ray of the leaf `q` (`b s = some q`), it is fused with
`ys q` as in E7's one-star composite, `oneStarRays (xs s) (ys q) (c q) (d q) (u q) N`: its rays
without the one at `c q`, then those of `ys q` without the one at `d q`, under `cutSubst (u q) N`.
-/
def fusedRays {m n : Nat} (xs : Fin m → List (Term signature)) (ys : Fin n → List (Term signature))
    (b : Fin m → Option (Fin n)) (c d : Fin n → Nat) (u : Fin n → Term signature) (N : Nat) :
    Fin m → List (Term signature) :=
  fun s => match b s with
    | some q => oneStarRays (xs s) (ys q) (c q) (d q) (u q) N
    | none => xs s

/-- **The leaves whose cut rays the star `s` of `X` holds**: the `q` with `a q = s`, in increasing
order. -/
def genHeldLeaves {m n : Nat} (a : Fin n → Fin m) (s : Fin m) : List (Fin n) :=
  (List.finRange n).filter fun q => decide (a q = s)

/-- **The rays of the star `s` of `X` off its cut positions**, in order. They are those at the
positions `p` with `p ≠ c q` for every leaf `q` that `s` holds, the predicate of
`wiredCut_genMulti`'s `_hfreeX`. The encoding is a filter on the positions (`List.zipIdx`): it
needs no further data, and no hypothesis on `c` beyond those of `wiredCut_genMulti`. It is defined
for every `xs`, `a`, `c` and `s`. A remark, not proved here: when `s` holds no leaf, it is `xs s`;
when `s` holds one leaf `q`, it is `(xs s).eraseIdx (c q)`. For an injective `a` both cases are
proved above this module, in `LocalisedStellar.MultiCutSpecialisation` (`genKeptRays_of_none`,
`genKeptRays_of_some`). -/
def genKeptRays {m n : Nat} (xs : Fin m → List (Term signature)) (a : Fin n → Fin m)
    (c : Fin n → Nat) (s : Fin m) : List (Term signature) :=
  ((xs s).zipIdx.filter fun e => decide (∀ q, a q = s → e.2 ≠ c q)).map Prod.fst

/-- **The fused stars of a multi-link cut, several cut rays per star.** The star `s` of `X` keeps
its rays off its cut positions (`genKeptRays`). They are followed, for each leaf `q` that `s` holds
(`genHeldLeaves`, in increasing `q`), by the rays of `ys q` off `d q` under
`cutSubst (u q) (N + q·K)`. A star that holds no cut ray is kept. It is defined for every `s`; it
is the star of the class of `s` only under the hypotheses of `wiredCut_genMulti`.

The offsets. Take the variables of `X` below `N` and those of every `ys q` below `K`. Then
`cutSubst (u q) (N + q·K)` sends `x` to `u q`, and the other variables of `ys q` into
`[N + q·K + 1, N + (q + 1)·K)`. So the attached stars are apart from `X` and from each other.

E8's `fusedRays` is the case of an injective `a`, with its inverse `b`, up to a renaming. There the
star `s` with `b s = some q` is E7's `oneStarRays (xs s) (ys q) (c q) (d q) (u q) N`,
`(xs s).eraseIdx (c q)` followed by `(ys q).eraseIdx (d q)` under `cutSubst (u q) N`, where this
has `cutSubst (u q) (N + q·K)`. When the variables of `X` and of the payloads are below `N` and
those of `Y` below `K`, the two stars are variants, by the permutation of the variables that
exchanges `y + N` and `y + N + q·K` for `0 < y < K`. That is proved above this module, in
`LocalisedStellar.MultiCutSpecialisation` (`variant_genFusedRays`), not here. -/
def genFusedRays {m n : Nat} (xs : Fin m → List (Term signature))
    (ys : Fin n → List (Term signature)) (a : Fin n → Fin m) (c d : Fin n → Nat)
    (u : Fin n → Term signature) (N K : Nat) : Fin m → List (Term signature) :=
  fun s => genKeptRays xs a c s ++ (genHeldLeaves a s).flatMap fun q =>
    ((ys q).eraseIdx (d q)).map (Term.subst (cutSubst (u q) (N + q.val * K)))

/-! ## One star per index -/

section Stars

variable {n : Nat} (F : Fin n → List (Term signature))

/-- **The star `i` of `starsOf F`** is `F i`, for `i < n`, and there is none beyond. -/
theorem MultiCut.starsOf_apply (i : Nat) :
    starsOf F i = if h : i < n then some (listStar (F ⟨i, h⟩)) else none := by
  unfold starsOf RawConstellation.ofList
  split
  · rename_i h
    simp [h]
  · rename_i h
    simp [h]

/-- **The rays of `starsOf F`**: those of `F i` at the star `i`. -/
theorem MultiCut.rayRef_starsOf (i p : Nat) :
    (starsOf F).rayRef i p = if h : i < n then (F ⟨i, h⟩)[p]? else none := by
  unfold RawConstellation.rayRef
  rw [MultiCut.starsOf_apply]
  by_cases h : i < n
  · rw [dite_eq_left h, dite_eq_left h]
    simp only [listStar]
    by_cases hp : p < (F ⟨i, h⟩).length
    · simp [hp]
    · simp [hp]
  · rw [dite_eq_right h, dite_eq_right h]

/-- **The rays of the star `s`**, for an index `s : Fin n`. -/
theorem MultiCut.rayRef_starsOf_fin (s : Fin n) (p : Nat) :
    (starsOf F).rayRef s.val p = (F s)[p]? := by
  rw [MultiCut.rayRef_starsOf, dite_eq_left s.isLt]

/-- **The stars of `starsOf F` are below `n`.** -/
theorem MultiCut.lt_of_starsOf {i : Nat} (h : (starsOf F i).isSome) : i < n := by
  rw [MultiCut.starsOf_apply] at h
  split at h
  · assumption
  · cases h

/-- **Every index is a star**, possibly with no ray. -/
theorem MultiCut.isSome_starsOf (s : Fin n) : (starsOf F s.val).isSome := by
  rw [MultiCut.starsOf_apply, dite_eq_left s.isLt]
  rfl

/-- **The star of `starsOf F` at an occurrence `o`** is `F o`. -/
theorem MultiCut.starsOf_starAt (o : (starsOf F).Occurrence) :
    (starsOf F).starAt o = listStar (F ⟨o.val, MultiCut.lt_of_starsOf F o.property⟩) := by
  have e : starsOf F o.val = some (listStar (F ⟨o.val, MultiCut.lt_of_starsOf F o.property⟩)) := by
    rw [MultiCut.starsOf_apply, dite_eq_left (MultiCut.lt_of_starsOf F o.property)]
  exact Option.get_of_eq_some _ e

end Stars

/-! ## Freezing one star per index -/

/-- **Freezing keeps `starsOf F` when no ray has a colour of `L₁`**: the step from
`fused_not_selected` to `freeze_fused`, for E10's `GenMultiCutData` and E8's `MultiCutData` alike.
#468's C1 proved it in `LocalisedStellar.MultiCutSpecialisation`, and its C3 moved it here, under
its name, below both freeze proofs. -/
theorem MultiCutSpecialisation.freeze_starsOf {k : Nat} (L₁ : StableSite → Prop)
    (F : Fin k → List (Term signature))
    (h : ∀ s, ∀ x ∈ F s, ¬ HasSelectedColour (siteColours L₁) x) :
    freeze L₁ (starsOf F) = starsOf F := by
  refine RawConstellation.mapRays_eq_self fun r => freezeRay_of_not_selected ?_
  have hr := r.rayRef_eq
  rw [MultiCut.rayRef_starsOf] at hr
  split at hr
  · obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp hr
    rw [← hv]
    exact h _ _ (List.getElem_mem hk)
  · cases hr

/-! ## Positions -/

section Positions

/-- **`unerasedPos` inverts `erasedPos`** off the erased position. -/
theorem GeneralMultiCut.unerasedPos_erasedPos {c p : Nat} (hpc : p ≠ c) :
    unerasedPos c (erasedPos c p) = p := by
  unfold unerasedPos erasedPos
  by_cases h : p < c
  · simp [h]
  · have h' : ¬ p - 1 < c := by omega
    simp only [h, ↓reduceIte, h']
    omega

/-- **`unerasedPos` is injective.** -/
theorem GeneralMultiCut.unerasedPos_inj {c k k' : Nat} (h : unerasedPos c k = unerasedPos c k') :
    k = k' := by
  have e := congrArg (erasedPos c) h
  rwa [erasedPos_unerasedPos, erasedPos_unerasedPos] at e

/-- **The entry `k` of `l.eraseIdx c`** is the entry of `l` at `unerasedPos c k`. -/
theorem GeneralMultiCut.getElem_eraseIdx {α : Type _} {l : List α} {c k : Nat} (hc : c < l.length)
    (hk : k < (l.eraseIdx c).length) :
    (l.eraseIdx c)[k] = l[unerasedPos c k]'(unerasedPos_lt
      (by rw [List.length_eraseIdx_of_lt hc] at hk; exact hk) hc) := by
  rw [List.getElem_eraseIdx]
  by_cases h : k < c
  · rw [dite_eq_left h]
    exact getElem_congr_idx (by unfold unerasedPos; rw [ite_eq_left h])
  · rw [dite_eq_right h]
    exact getElem_congr_idx (by unfold unerasedPos; rw [ite_eq_right h])

end Positions

/-! ## The payloads, and the solution of the links, one offset per leaf -/

section Solution

variable {n : Nat}

/-- **The payload of the leaf `i`**, and `X` past the leaves. -/
def MultiCut.cutPayload (u : Fin n → Term signature) (i : Nat) : Term signature :=
  if h : i < n then u ⟨i, h⟩ else X

theorem MultiCut.cutPayload_fin (u : Fin n → Term signature) (q : Fin n) :
    MultiCut.cutPayload u q.val = u q := by
  unfold MultiCut.cutPayload
  rw [dite_eq_left q.isLt]

/-- **The family that solves the links of the union, one offset per leaf**: the identity on the star
`s` of `X` (at `2(2s)`), `u q` on the wire of the leaf `q` (at `2(2q + 1)`), and
`cutSubst (u q) (N + q·K)` on the star of `Y` of the leaf `q` (at `2q + 1`). E8's
`MultiCut.solution` is its view at the offset `K = 0`. It reads an index of the union in its three
blocks, and it means this only at the union's stars. -/
def GeneralMultiCut.solution (u : Fin n → Term signature) (N K k : Nat) : Nat → Term signature :=
  if k % 2 = 1 then cutSubst (MultiCut.cutPayload u (k / 2)) (N + k / 2 * K)
  else if k / 2 % 2 = 1 then fun _ => MultiCut.cutPayload u (k / 2 / 2)
  else Term.var

/-- **At the star `s` of `X`**, the identity. -/
theorem GeneralMultiCut.solution_x (u : Fin n → Term signature) (N K s : Nat) :
    GeneralMultiCut.solution u N K (2 * (2 * s)) = Term.var := by
  unfold GeneralMultiCut.solution
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-- **At the wire of the leaf `q`**, the constant `u q`. -/
theorem GeneralMultiCut.solution_w (u : Fin n → Term signature) (N K : Nat) (q : Fin n) :
    GeneralMultiCut.solution u N K (2 * (2 * q.val + 1)) = fun _ => u q := by
  unfold GeneralMultiCut.solution
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * (2 * q.val + 1) / 2 / 2 = q.val by omega, MultiCut.cutPayload_fin]

/-- **At the star of `Y` of the leaf `q`**, `cutSubst (u q) (N + q·K)`. -/
theorem GeneralMultiCut.solution_y (u : Fin n → Term signature) (N K : Nat) (q : Fin n) :
    GeneralMultiCut.solution u N K (2 * q.val + 1) = cutSubst (u q) (N + q.val * K) := by
  unfold GeneralMultiCut.solution
  rw [ite_eq_left (by omega), show (2 * q.val + 1) / 2 = q.val by omega, MultiCut.cutPayload_fin]

end Solution

/-! ## E8's solution of the links, the offset `K = 0`, and the classes -/

section Solution

variable {n m : Nat}

/-- **The family that solves the links of the union**: the identity on the star `s` of `X` (at
`2(2s)`), `u q` on the wire of the leaf `q` (at `2(2q + 1)`), and `cutSubst (u q) N` on the star of
`Y` of the leaf `q` (at `2q + 1`). It is `GeneralMultiCut.solution u N 0`, the offset `K = 0`, by
definition (#468's C3), where `N + q·0` reduces to `N`. -/
def MultiCut.solution (u : Fin n → Term signature) (N k : Nat) : Nat → Term signature :=
  GeneralMultiCut.solution u N 0 k

/-- **At the star `s` of `X`**, the identity: `GeneralMultiCut.solution_x` at `K = 0`. -/
theorem MultiCut.solution_x (u : Fin n → Term signature) (N s : Nat) :
    MultiCut.solution u N (2 * (2 * s)) = Term.var :=
  GeneralMultiCut.solution_x u N 0 s

/-- **At the wire of the leaf `q`**, the constant `u q`: `GeneralMultiCut.solution_w` at
`K = 0`. -/
theorem MultiCut.solution_w (u : Fin n → Term signature) (N : Nat) (q : Fin n) :
    MultiCut.solution u N (2 * (2 * q.val + 1)) = fun _ => u q :=
  GeneralMultiCut.solution_w u N 0 q

/-- **At the star of `Y` of the leaf `q`**, `cutSubst (u q) N`: `GeneralMultiCut.solution_y` at
`K = 0`, `N + q·0` reducing to `N`. -/
theorem MultiCut.solution_y (u : Fin n → Term signature) (N : Nat) (q : Fin n) :
    MultiCut.solution u N (2 * q.val + 1) = cutSubst (u q) N :=
  GeneralMultiCut.solution_y u N 0 q

/-- **The star of `X` that holds the cut ray of the leaf `i`**, and `0` past the leaves. -/
def MultiCut.ownerAt (a : Fin n → Fin m) (i : Nat) : Nat :=
  if h : i < n then (a ⟨i, h⟩).val else 0

/-- **The star of `X` in the class of a star of the union**: itself, for a star of `X`, and the star
that holds the cut ray of its leaf, for a wire or a star of `Y`. Under the data of a multi-link
cut, links keep it (`MultiCutData.linked_classOf`). -/
def MultiCut.classOf (a : Fin n → Fin m) (k : Nat) : Nat :=
  if k % 2 = 1 then MultiCut.ownerAt a (k / 2)
  else if k / 2 % 2 = 1 then MultiCut.ownerAt a (k / 2 / 2) else k / 2 / 2

theorem MultiCut.ownerAt_fin (a : Fin n → Fin m) (q : Fin n) :
    MultiCut.ownerAt a q.val = (a q).val := by
  unfold MultiCut.ownerAt
  rw [dite_eq_left q.isLt]

theorem MultiCut.classOf_x (a : Fin n → Fin m) (s : Nat) :
    MultiCut.classOf a (2 * (2 * s)) = s := by
  unfold MultiCut.classOf
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  omega

theorem MultiCut.classOf_w (a : Fin n → Fin m) (q : Fin n) :
    MultiCut.classOf a (2 * (2 * q.val + 1)) = (a q).val := by
  unfold MultiCut.classOf
  rw [ite_eq_right (by omega), ite_eq_left (by omega),
    show 2 * (2 * q.val + 1) / 2 / 2 = q.val by omega, MultiCut.ownerAt_fin]

theorem MultiCut.classOf_y (a : Fin n → Fin m) (q : Fin n) :
    MultiCut.classOf a (2 * q.val + 1) = (a q).val := by
  unfold MultiCut.classOf
  rw [ite_eq_left (by omega), show (2 * q.val + 1) / 2 = q.val by omega, MultiCut.ownerAt_fin]

end Solution

/-! ## The data of a multi-link cut, several cut rays per star -/

/-- **The data of a multi-link cut, several cut rays per star**: the stars, the cut rays and the
freeness hypotheses of `wiredCut_genMulti`, with the two facts that its proof derives from the
placements, as in E8's `MultiCutData`: the plain payloads `u q` (`hplain`) and the leaves of `A` at
`w` apart from those at `w'` (`hww`). There is no `b`: `a` need not be injective. A proof device,
not a notion of the sources. -/
structure GenMultiCutData (A : Formula) (w w' : SequentVertex) (m : Nat) where
  hA : IsNegPar A
  xs : Fin m → List (Term signature)
  ys : Fin A.leafRoutes.length → List (Term signature)
  a : Fin A.leafRoutes.length → Fin m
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

/-! ## The wires of a cut at a negative `⅋`-product

E8's lemmas, moved here by #468's C2. They come after `GenMultiCutData`, whose statements cite the
same auxiliary proof of `q < A.leafRoutes.length`: in this order it keeps E10's name (the header's
remark on the order). -/

section Wiring

/-- **The rays of the wiring of a negative `⅋`-product, in leaf order**: its star `q` is the
wire `[+w·π_q(X), −w'·π_q(X)]` of the leaf `q`. -/
theorem MultiCut.rayRef_wiring_negPar {A : Formula} (hA : IsNegPar A) {w w' : SequentVertex}
    {q p : Nat} {x : Term signature} :
    (wiring A w w').rayRef q p = some x ↔ ∃ h : q < A.leafRoutes.length,
      (p = 0 ∧ x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
        (p = 1 ∧ x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  rw [rayRef_wiring]
  constructor
  · rintro ⟨π, hπ, hx⟩
    obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.mp hπ
    rw [hA.route_negative (List.getElem_mem hq)] at hx
    exact ⟨hq, hx⟩
  · rintro ⟨hq, hx⟩
    refine ⟨_, List.getElem?_eq_getElem hq, ?_⟩
    rw [hA.route_negative (List.getElem_mem hq)]
    exact hx

/-- **Two leaves at one address of `A` are one leaf.** -/
theorem MultiCut.route_inj {A : Formula} {v : SequentVertex} {q q' : Fin A.leafRoutes.length}
    (h : StableSite.address (v.1, v.2 ++ A.leafRoutes[q]) =
      .address (v.1, v.2 ++ A.leafRoutes[q'])) : q = q' := by
  have e := List.append_cancel_left (Prod.mk.inj (StableSite.address.inj h)).2
  exact Fin.ext ((Formula.leafRoutes_nodup A).getElem_inj.mp e)

/-- **The link at `w'·π_q`**: the second ray of the wire of the leaf `q` and the cut ray of `Y`. -/
theorem MultiCut.link₂ {A : Formula} (w w' : SequentVertex) (q : Fin A.leafRoutes.length) :
    Dual (siteColours (cutSites A w w'))
      (siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X)
      (siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) :=
  (dual_siteColours_iff plainTerm_X plainTerm_X).mpr
    ⟨.inr (formulaSites_of_route A w' (List.getElem_mem q.isLt)), rfl, rfl, unifiable_X X⟩

end Wiring

namespace GenMultiCutData

variable {A : Formula} {w w' : SequentVertex} {m : Nat} (D : GenMultiCutData A w w' m)

/-! ### The union and its rays -/

/-- **The union that the wired cut contracts**: the star `s` of `X` at `2(2s)`, the wire of the
leaf `q` at `2(2q + 1)`, and the star of `Y` of the leaf `q` at `2q + 1`. -/
noncomputable abbrev union : RawConstellation signature :=
  cutUnion A w w' (starsOf D.xs) (starsOf D.ys)

/-- **The rays of the star `s` of `X`**, at `2(2s)`. -/
theorem rayRef_x (s : Fin m) (p : Nat) : D.union.rayRef (2 * (2 * s.val)) p = (D.xs s)[p]? := by
  rw [rayRef_disjointUnion_even, rayRef_disjointUnion_even, MultiCut.rayRef_starsOf_fin]

/-- **The rays of the wire of the leaf `q`**, at `2(2q + 1)`. -/
theorem rayRef_w (q p : Nat) :
    D.union.rayRef (2 * (2 * q + 1)) p = (wiring A w w').rayRef q p := by
  rw [rayRef_disjointUnion_even, rayRef_disjointUnion_odd]

/-- **The rays of the star of `Y` of the leaf `q`**, at `2q + 1`. -/
theorem rayRef_y (q : Fin A.leafRoutes.length) (p : Nat) :
    D.union.rayRef (2 * q.val + 1) p = (D.ys q)[p]? := by
  rw [rayRef_disjointUnion_odd, MultiCut.rayRef_starsOf_fin]

/-- **The cut ray of the leaf `q` in `X`**, `−w·π_q(u_q)`. -/
theorem rayRef_cutX (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * (D.a q).val)) (D.c q) =
      some (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q)) := by
  rw [D.rayRef_x, List.getElem?_eq_getElem (D.hc q), D.hu q]

/-- **The cut ray of the leaf `q` in `Y`**, `+w'·π_q(X)`. -/
theorem rayRef_cutY (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * q.val + 1) (D.d q) =
      some (siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  rw [D.rayRef_y, List.getElem?_eq_getElem (D.hd q), D.hv q]

/-- **The first ray of the wire of the leaf `q`**, `+w·π_q(X)`. -/
theorem rayRef_wire₀ (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * q.val + 1)) 0 =
      some (siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) := by
  rw [D.rayRef_w]
  exact (MultiCut.rayRef_wiring_negPar D.hA).mpr ⟨q.isLt, .inl ⟨rfl, rfl⟩⟩

/-- **The second ray of the wire of the leaf `q`**, `−w'·π_q(X)`. -/
theorem rayRef_wire₁ (q : Fin A.leafRoutes.length) :
    D.union.rayRef (2 * (2 * q.val + 1)) 1 =
      some (siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  rw [D.rayRef_w]
  exact (MultiCut.rayRef_wiring_negPar D.hA).mpr ⟨q.isLt, .inr ⟨rfl, rfl⟩⟩

/-- **Every ray of the union** is a ray of a star of `X`, of a wire, or of a star of `Y`. -/
theorem rayRef_cases {k p : Nat} {x : Term signature} (h : D.union.rayRef k p = some x) :
    (∃ s : Fin m, k = 2 * (2 * s.val) ∧ (D.xs s)[p]? = some x) ∨
      (∃ q : Fin A.leafRoutes.length, k = 2 * (2 * q.val + 1) ∧
        ((p = 0 ∧ x = siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) ∨
          (p = 1 ∧ x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X))) ∨
      ∃ q : Fin A.leafRoutes.length, k = 2 * q.val + 1 ∧ (D.ys q)[p]? = some x := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [rayRef_disjointUnion_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [rayRef_disjointUnion_of_even e', MultiCut.rayRef_starsOf] at h
      split at h
      · rename_i hlt
        exact .inl ⟨⟨k / 2 / 2, hlt⟩, by show k = 2 * (2 * (k / 2 / 2)); omega, h⟩
      · cases h
    · rw [rayRef_disjointUnion_of_odd e'] at h
      obtain ⟨hlt, hx⟩ := (MultiCut.rayRef_wiring_negPar D.hA).mp h
      exact .inr (.inl ⟨⟨k / 2 / 2, hlt⟩, by show k = 2 * (2 * (k / 2 / 2) + 1); omega, hx⟩)
  · rw [rayRef_disjointUnion_of_odd e, MultiCut.rayRef_starsOf] at h
    split at h
    · rename_i hlt
      exact .inr (.inr ⟨⟨k / 2, hlt⟩, by show k = 2 * (k / 2) + 1; omega, h⟩)
    · cases h

/-- **Every star of the union** is a star of `X`, a wire, or a star of `Y`. -/
theorem isSome_cases {k : Nat} (h : (D.union k).isSome) :
    (∃ s : Fin m, k = 2 * (2 * s.val)) ∨
      (∃ q : Fin A.leafRoutes.length, k = 2 * (2 * q.val + 1)) ∨
      ∃ q : Fin A.leafRoutes.length, k = 2 * q.val + 1 := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [isSome_disjointUnion_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [isSome_disjointUnion_of_even e'] at h
      exact .inl ⟨⟨k / 2 / 2, MultiCut.lt_of_starsOf D.xs h⟩,
        by show k = 2 * (2 * (k / 2 / 2)); omega⟩
    · rw [isSome_disjointUnion_of_odd e'] at h
      obtain ⟨π, hπ⟩ := exists_route_of_wiring h
      exact .inr (.inl ⟨⟨k / 2 / 2, (List.getElem?_eq_some_iff.mp hπ).1⟩,
        by show k = 2 * (2 * (k / 2 / 2) + 1); omega⟩)
  · rw [isSome_disjointUnion_of_odd e] at h
    exact .inr (.inr ⟨⟨k / 2, MultiCut.lt_of_starsOf D.ys h⟩, by show k = 2 * (k / 2) + 1; omega⟩)

/-- **The stars of `X` are stars of the union.** -/
theorem isSome_x (s : Fin m) : (D.union (2 * (2 * s.val))).isSome := by
  rw [isSome_disjointUnion_of_even (by omega), show 2 * (2 * s.val) / 2 = 2 * s.val by omega,
    isSome_disjointUnion_of_even (by omega), show 2 * s.val / 2 = s.val by omega]
  exact MultiCut.isSome_starsOf D.xs s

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
        x = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X := by
  obtain ⟨k, p⟩ := e
  rcases D.rayRef_cases hx with ⟨s, rfl, h⟩ | ⟨q, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨q, rfl, h⟩
  · obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp h
    by_cases hq : ∃ q, D.a q = s ∧ p = D.c q
    · obtain ⟨q, rfl, rfl⟩ := hq
      exact .inl ⟨q, rfl, D.hu q⟩
    · exact absurd hs (D.hfreeX s p hp fun q hqs hpq => hq ⟨q, hqs, hpq⟩)
  · exact .inr (.inr (.inl ⟨q, rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨q, rfl, rfl⟩))
  · obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp h
    by_cases hpd : p = D.d q
    · subst hpd
      exact .inr (.inl ⟨q, rfl, D.hv q⟩)
    · exact absurd hs (D.hfreeY q p hp hpd)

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
          y = siteRay false (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X) := by
  have key : ∀ {s s' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}, PlainTerm t →
      PlainTerm t' → Dual (siteColours (cutSites A w w')) (siteRay s ℓ t) (siteRay s' ℓ' t') →
        s = !s' ∧ ℓ = ℓ' := fun ht ht' h => by
    obtain ⟨-, hs, hl, -⟩ := (dual_siteColours_iff ht ht').mp h
    exact ⟨hs, hl⟩
  -- the rays with a colour of the interface: the cut rays of `X` and `Y`, and the wires' rays
  rcases D.selected hx hd.1 with ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ | ⟨q, rfl, rfl⟩ <;>
  rcases D.selected hy hd.2.1 with ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ | ⟨q', rfl, rfl⟩ |
    ⟨q', rfl, rfl⟩
  -- the cut ray of `X` with: a cut ray of `X`, of `Y`, a first ray of a wire, a second one
  · exact absurd (key (D.hplain q) (D.hplain q') hd).1 (by decide)
  · exact absurd (key (D.hplain q) plainTerm_X hd).2 (D.hww q q')
  · obtain rfl := MultiCut.route_inj (key (D.hplain q) plainTerm_X hd).2
    exact ⟨_, .inl ⟨rfl, rfl, rfl, rfl⟩⟩
  · exact absurd (key (D.hplain q) plainTerm_X hd).1 (by decide)
  -- the cut ray of `Y` with them
  · exact absurd (key plainTerm_X (D.hplain q') hd).2.symm (D.hww q' q)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · obtain rfl := MultiCut.route_inj (key plainTerm_X plainTerm_X hd).2
    exact ⟨_, .inr (.inr (.inr ⟨rfl, rfl, rfl, rfl⟩))⟩
  -- the first ray of a wire with them
  · obtain rfl := MultiCut.route_inj (key plainTerm_X (D.hplain q') hd).2
    exact ⟨_, .inr (.inl ⟨rfl, rfl, rfl, rfl⟩)⟩
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)
  · exact absurd (key plainTerm_X plainTerm_X hd).2 (D.hww q q')
  -- the second ray of a wire with them
  · exact absurd (key plainTerm_X (D.hplain q') hd).1 (by decide)
  · obtain rfl := MultiCut.route_inj (key plainTerm_X plainTerm_X hd).2
    exact ⟨_, .inr (.inr (.inl ⟨rfl, rfl, rfl, rfl⟩))⟩
  · exact absurd (key plainTerm_X plainTerm_X hd).2.symm (D.hww q' q)
  · exact absurd (key plainTerm_X plainTerm_X hd).1 (by decide)

/-- **The link at `w·π_q`**: the cut ray of `X` and the first ray of the wire. -/
theorem link₁ (q : Fin A.leafRoutes.length) :
    Dual (siteColours (cutSites A w w'))
      (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (D.u q))
      (siteRay true (.address (w.1, w.2 ++ A.leafRoutes[q])) X) :=
  (dual_siteColours_iff (D.hplain q) plainTerm_X).mpr
    ⟨.inl (formulaSites_of_route A w (List.getElem_mem q.isLt)), rfl, rfl,
      (unifiable_X (D.u q)).symm⟩

/-- **The family `GeneralMultiCut.solution D.u N K` solves the links**: both links of the leaf `q`
equate `u q` with the `X` of the wire, and `cutSubst (u q) (N + q·K)` sends the `X` of the cut ray
of `Y` to `u q`. -/
theorem solved (N K : Nat) :
    D.union.LinksSolvedBySubstitutions (siteColours (cutSites A w w'))
      (GeneralMultiCut.solution D.u N K) := by
  refine linksSolvedBySubstitutions_of_refs fun e e' x y hx hy hd => ?_
  obtain ⟨q, ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩⟩ := D.dual hx hy hd
  · dsimp only
    rw [GeneralMultiCut.solution_x, GeneralMultiCut.solution_w,
      subst_underlying_siteRay _ _ _ (D.hplain q),
      subst_underlying_siteRay _ _ _ plainTerm_X, Term.subst_var]
    rfl
  · dsimp only
    rw [GeneralMultiCut.solution_x, GeneralMultiCut.solution_w,
      subst_underlying_siteRay _ _ _ (D.hplain q),
      subst_underlying_siteRay _ _ _ plainTerm_X, Term.subst_var]
    rfl
  · dsimp only
    rw [GeneralMultiCut.solution_w, GeneralMultiCut.solution_y,
      subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]
    rfl
  · dsimp only
    rw [GeneralMultiCut.solution_w, GeneralMultiCut.solution_y,
      subst_underlying_siteRay _ _ _ plainTerm_X,
      subst_underlying_siteRay _ _ _ plainTerm_X]
    rfl

/-! ### The classes of the union -/

/-- **The star of `X` that holds the cut ray of the leaf `q` reaches the wire of `q`.** -/
theorem reach_w (q : Fin A.leafRoutes.length) :
    D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val))
      (2 * (2 * q.val + 1)) :=
  .single (RawConstellation.linked_of_rayRef (a := (2 * (2 * (D.a q).val), D.c q))
    (b := (2 * (2 * q.val + 1), 0)) (D.rayRef_cutX q) (D.rayRef_wire₀ q) (D.link₁ q))

/-- **And the star of `Y` of the leaf `q`**, through the wire. -/
theorem reach_y (q : Fin A.leafRoutes.length) :
    D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val)) (2 * q.val + 1) :=
  (D.reach_w q).trans (.single (RawConstellation.linked_of_rayRef
    (a := (2 * (2 * q.val + 1), 1)) (b := (2 * q.val + 1, D.d q)) (D.rayRef_wire₁ q)
    (D.rayRef_cutY q) (MultiCut.link₂ w w' q)))

/-- **Links keep the star of `X` of the class.** -/
theorem linked_classOf {i j : Nat}
    (h : D.union.Linked (siteColours (cutSites A w w')) i j) :
    MultiCut.classOf D.a i = MultiCut.classOf D.a j := by
  obtain ⟨r, r', hd⟩ := h
  obtain ⟨q, ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩ | ⟨h₁, h₂, -, -⟩⟩ :=
    D.dual (e := (i, r.index.val)) (e' := (j, r'.index.val)) r.rayRef_eq r'.rayRef_eq hd
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, MultiCut.classOf_x, MultiCut.classOf_w]
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, MultiCut.classOf_x, MultiCut.classOf_w]
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, MultiCut.classOf_w, MultiCut.classOf_y]
  · rw [(Prod.mk.inj h₁).1, (Prod.mk.inj h₂).1, MultiCut.classOf_w, MultiCut.classOf_y]

/-- **And so does reachability**: two stars of one class have one star of `X`. -/
theorem reach_classOf {i j : Nat}
    (h : D.union.LinkReach (siteColours (cutSites A w w')) i j) :
    MultiCut.classOf D.a i = MultiCut.classOf D.a j :=
  RawConstellation.LinkReach.img_eq (fun _ _ hl => D.linked_classOf hl) h

/-! ### The rays of a fused star, by reference -/

/-- **The references of the rays of the fused star of `s`**, in its order: `(2(2s), p)` for each
position `p` of `xs s` off the cut positions, in increasing `p`, then, for each leaf `q` that `s`
holds, in increasing `q`, `(2q + 1, p)` for each position `p` of `ys q` off `d q`, in increasing
`p`. The first part is the filter of `genKeptRays`, the second lists the positions of
`(ys q).eraseIdx (d q)` through `unerasedPos`. -/
def refs (s : Fin m) : List (Nat × Nat) :=
  (((D.xs s).zipIdx.filter fun e => decide (∀ q, D.a q = s → e.2 ≠ D.c q)).map
      fun e => (2 * (2 * s.val), e.2)) ++
    (genHeldLeaves D.a s).flatMap fun q =>
      (List.range ((D.ys q).length - 1)).map fun k => (2 * q.val + 1, unerasedPos (D.d q) k)

/-- **The ray of the fused star at a reference**: the ray of the union there, under the solution
`GeneralMultiCut.solution u N K` at its star. -/
noncomputable def val (N K : Nat) (e : Nat × Nat) : Term signature :=
  Term.subst (GeneralMultiCut.solution D.u N K e.1) ((D.union.rayRef e.1 e.2).getD X)

/-- **At a ray of the star `s` of `X`**, the ray itself. -/
theorem val_x (N K : Nat) {s : Fin m} {p : Nat} (hp : p < (D.xs s).length) :
    D.val N K (2 * (2 * s.val), p) = (D.xs s)[p] := by
  show Term.subst (GeneralMultiCut.solution D.u N K (2 * (2 * s.val)))
    ((D.union.rayRef (2 * (2 * s.val)) p).getD X) = _
  rw [D.rayRef_x, List.getElem?_eq_getElem hp, GeneralMultiCut.solution_x, Option.getD_some,
    Term.subst_var]

/-- **At a ray of the star of `Y` of the leaf `q`**, the ray under `cutSubst (u q) (N + q·K)`. -/
theorem val_y (N K : Nat) (q : Fin A.leafRoutes.length) {p : Nat} (hp : p < (D.ys q).length) :
    D.val N K (2 * q.val + 1, p) = Term.subst (cutSubst (D.u q) (N + q.val * K)) (D.ys q)[p] := by
  show Term.subst (GeneralMultiCut.solution D.u N K (2 * q.val + 1))
    ((D.union.rayRef (2 * q.val + 1) p).getD X) = _
  rw [D.rayRef_y, List.getElem?_eq_getElem hp, GeneralMultiCut.solution_y, Option.getD_some]

/-- **A ray of `xs s` off the cut positions has its reference.** -/
theorem mem_refs_x {s : Fin m} {p : Nat} (hp : p < (D.xs s).length)
    (hk : ∀ q, D.a q = s → p ≠ D.c q) : (2 * (2 * s.val), p) ∈ D.refs s :=
  List.mem_append_left _ (List.mem_map.mpr ⟨((D.xs s)[p], p), List.mem_filter.mpr
    ⟨List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hp), decide_eq_true hk⟩, rfl⟩)

/-- **A ray of `ys q` off `d q`, for a leaf `q` that `s` holds, has its reference.** -/
theorem mem_refs_y {s : Fin m} {q : Fin A.leafRoutes.length} {p : Nat} (hq : D.a q = s)
    (hp : p < (D.ys q).length) (hpd : p ≠ D.d q) : (2 * q.val + 1, p) ∈ D.refs s := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨q, ?_, List.mem_map.mpr
    ⟨erasedPos (D.d q) p, List.mem_range.mpr (erasedPos_lt hp (D.hd q) hpd), ?_⟩⟩)
  · unfold genHeldLeaves
    exact List.mem_filter.mpr ⟨List.mem_finRange q, decide_eq_true hq⟩
  · rw [GeneralMultiCut.unerasedPos_erasedPos hpd]

/-- **Every reference is one of these.** -/
theorem refs_cases {s : Fin m} {e : Nat × Nat} (he : e ∈ D.refs s) :
    (∃ p, e = (2 * (2 * s.val), p) ∧ p < (D.xs s).length ∧ ∀ q, D.a q = s → p ≠ D.c q) ∨
      ∃ q p, D.a q = s ∧ e = (2 * q.val + 1, p) ∧ p < (D.ys q).length ∧ p ≠ D.d q := by
  rcases List.mem_append.mp he with he | he
  · obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨hz, hk⟩ := List.mem_filter.mp he'
    exact .inl ⟨e'.2, rfl,
      (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hz)).1, of_decide_eq_true hk⟩
  · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp he
    unfold genHeldLeaves at hq
    exact .inr ⟨q, _, of_decide_eq_true (List.mem_filter.mp hq).2, rfl,
      unerasedPos_lt (List.mem_range.mp hk) (D.hd q), unerasedPos_ne _ _⟩

/-- **No reference repeats**: the positions of one star are distinct, the stars `2(2s)` of `X` are
even and the stars `2q + 1` of `Y` odd, and the held leaves are distinct. -/
theorem refs_nodup (s : Fin m) : (D.refs s).Nodup := by
  unfold refs
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr ?_
    have hz : ((D.xs s).zipIdx).Pairwise fun e e' => e.2 ≠ e'.2 := by
      have h := List.nodup_range' (s := 0) (n := (D.xs s).length)
      rw [← List.zipIdx_map_snd 0 (D.xs s)] at h
      exact List.pairwise_map.mp h
    exact List.Pairwise.imp (fun h e => h (Prod.mk.inj e).2) (List.Pairwise.filter _ hz)
  · refine List.pairwise_flatMap.mpr ⟨fun q _ => ?_, ?_⟩
    · exact List.pairwise_map.mpr (List.Pairwise.imp
        (fun h e => h (GeneralMultiCut.unerasedPos_inj (congrArg Prod.snd e))) List.nodup_range)
    · refine List.Pairwise.imp (fun {q q'} h x hx y hy e => h ?_)
        (List.Pairwise.filter _ (List.nodup_finRange _))
      obtain ⟨k, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨k', -, rfl⟩ := List.mem_map.mp hy
      have e' : 2 * q.val + 1 = 2 * q'.val + 1 := congrArg Prod.fst e
      exact Fin.ext (by omega)
  · intro x hx y hy e
    obtain ⟨e', -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨k, -, rfl⟩ := List.mem_map.mp hy
    have e'' : 2 * (2 * s.val) = 2 * q.val + 1 := congrArg Prod.fst e
    omega

/-- **The fused star of `s` is the ray at each of its references, in order.** -/
theorem fused_eq_map (N K : Nat) (s : Fin m) :
    genFusedRays D.xs D.ys D.a D.c D.d D.u N K s = (D.refs s).map (D.val N K) := by
  dsimp only [genFusedRays, refs]
  rw [List.map_append, List.map_flatMap, List.map_map]
  congr 1
  · unfold genKeptRays
    refine List.map_congr_left fun e he => ?_
    obtain ⟨hlt, heq⟩ :=
      List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp (List.mem_filter.mp he).1)
    show e.1 = D.val N K (2 * (2 * s.val), e.2)
    rw [D.val_x N K hlt, heq]
  · congr 1
    funext q
    rw [List.map_map]
    refine List.ext_getElem (by simp [List.length_eraseIdx_of_lt (D.hd q)]) fun k h₁ h₂ => ?_
    rw [List.getElem_map, List.getElem_map, GeneralMultiCut.getElem_eraseIdx (D.hd q) _]
    simp only [Function.comp_apply, List.getElem_range]
    rw [D.val_y N K q]

/-! ### The star of a class -/

section Star

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The class of a star of `X` contracts to its fused star.** The class is the star `s`, with the
wire and the star of `Y` of every leaf `q` that `s` holds. Its free rays are those of `xs s` off the
cut positions, under its principal substitution `θ_s`, and those of each held `ys q` off `d q`,
under `θ_{ys q}`. The family `GeneralMultiCut.solution D.u N K` solves the links, so it factors
through the principal one, which sends the contracted star to the fused one. Back, `μ` is `θ_s`
below `N`, and `θ_{ys q}` at `(z − N) % K` on the block of `q`, where `(z − N) / K = q`: the two
links of `q` make `θ_s (u q) = θ_{ys q} X`, and the variables of `ys q` are below `K`. A star that
holds no cut ray is the case with no held leaf. The model's `rawStar_variant_of_mutual_instances`
concludes. -/
theorem star_variant {N K M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ D.ys q, ∀ y, r.HasVar y → y < K)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) (s : Fin m)
    (h0 : (D.union (2 * (2 * s.val))).isSome) :
    (contractedStar hMGU (forestClass H ⟨2 * (2 * s.val), h0⟩)).Variant
      (listStar (genFusedRays D.xs D.ys D.a D.c D.d D.u N K s)) := by
  rw [D.fused_eq_map N K s]
  let dc := forestClass H ⟨2 * (2 * s.val), h0⟩
  -- the stars of `Y` of the leaves that `s` holds are in its class
  have h1 : ∀ q : Fin A.leafRoutes.length, (D.union (2 * q.val + 1)).isSome := fun q =>
    RawConstellation.isSome_of_rayRef (D.rayRef_cutY q)
  have hcl : ∀ q, D.a q = s → forestClass H ⟨2 * q.val + 1, h1 q⟩ = dc := fun q hq =>
    (forestClass_eq_iff H _ _).mpr (by
      show D.union.LinkReach _ (2 * q.val + 1) (2 * (2 * s.val))
      rw [← hq]
      exact (D.reach_y q).symm)
  -- the two links of each held leaf `q` make `θ_s (u q) = θ_{ys q} X`
  have hθ : ∀ q, D.a q = s → Term.subst (principalSubst hMGU H (2 * (2 * s.val))) (D.u q) =
      principalSubst hMGU H (2 * q.val + 1) 0 := fun q hq => by
    have r₁ := D.rayRef_cutX q
    rw [hq] at r₁
    exact (subst_underlying_siteRay_inj (D.hplain q) plainTerm_X
      (principalSubst_solves hMGU H (a := (2 * (2 * s.val), D.c q))
        (b := (2 * (2 * q.val + 1), 0)) r₁ (D.rayRef_wire₀ q) (D.link₁ q))).trans
      (subst_underlying_siteRay_inj plainTerm_X plainTerm_X
        (principalSubst_solves hMGU H (a := (2 * (2 * q.val + 1), 1))
          (b := (2 * q.val + 1, D.d q)) (D.rayRef_wire₁ q) (D.rayRef_cutY q)
            (MultiCut.link₂ w w' q)))
  -- a free port is a ray of `xs s` off the cut positions, or of a held `ys q` off `d q`
  have hport : ∀ g : Fin (freePortCount dc),
      (∃ p, freeRayRef dc g = (2 * (2 * s.val), p) ∧ p < (D.xs s).length ∧
          ∀ q, D.a q = s → p ≠ D.c q) ∨
        ∃ q p, D.a q = s ∧ freeRayRef dc g = (2 * q.val + 1, p) ∧ p < (D.ys q).length ∧
          p ≠ D.d q := by
    intro g
    have hx := rayRef_freeRayRef dc g
    have himg : MultiCut.classOf D.a (2 * (2 * s.val)) = MultiCut.classOf D.a (freeRayRef dc g).1 :=
      D.reach_classOf ((contracted_star_rays hMGU H ⟨_, h0⟩).2.2.1 g).1
    rw [MultiCut.classOf_x] at himg
    rcases D.rayRef_cases hx with ⟨s', hk, hp⟩ | ⟨q', hk, ⟨hp, -⟩ | ⟨hp, -⟩⟩ | ⟨q', hk, hp⟩
    · rw [hk, MultiCut.classOf_x] at himg
      have hs : s' = s := Fin.ext himg.symm
      rw [hs] at hk hp
      refine .inl ⟨_, Prod.ext hk rfl, (List.getElem?_eq_some_iff.mp hp).1, fun q hq hpc => ?_⟩
      exact not_dual_freeRayRef dc g (b := (2 * (2 * q.val + 1), 0))
        (by rw [show freeRayRef dc g = (2 * (2 * (D.a q).val), D.c q) by
              rw [hq]; exact Prod.ext hk hpc]
            exact D.rayRef_cutX q)
        (D.rayRef_wire₀ q) (D.link₁ q)
    · exact absurd (D.link₁ q').symm (not_dual_freeRayRef dc g
        (b := (2 * (2 * (D.a q').val), D.c q'))
        (by rw [show freeRayRef dc g = (2 * (2 * q'.val + 1), 0) from Prod.ext hk hp]
            exact D.rayRef_wire₀ q')
        (D.rayRef_cutX q'))
    · exact absurd (MultiCut.link₂ w w' q') (not_dual_freeRayRef dc g
        (b := (2 * q'.val + 1, D.d q'))
        (by rw [show freeRayRef dc g = (2 * (2 * q'.val + 1), 1) from Prod.ext hk hp]
            exact D.rayRef_wire₁ q')
        (D.rayRef_cutY q'))
    · rw [hk, MultiCut.classOf_y] at himg
      refine .inr ⟨q', _, Fin.ext himg.symm, Prod.ext hk rfl,
        (List.getElem?_eq_some_iff.mp hp).1, fun hpd => ?_⟩
      exact not_dual_freeRayRef dc g (b := (2 * (2 * q'.val + 1), 1))
        (by rw [show freeRayRef dc g = (2 * q'.val + 1, D.d q') from Prod.ext hk hpd]
            exact D.rayRef_cutY q')
        (D.rayRef_wire₁ q') (MultiCut.link₂ w w' q').symm
  -- the substitution back: `θ_s` below `N`, and `θ_{ys q}` on the block of `q` above
  let μ : Nat → Term signature := fun z =>
    if z < N then principalSubst hMGU H (2 * (2 * s.val)) z
    else principalSubst hMGU H (2 * ((z - N) / K) + 1) ((z - N) % K)
  have hμ : ∀ t : Term signature, (∀ y, t.HasVar y → y < N) →
      Term.subst μ t = Term.subst (principalSubst hMGU H (2 * (2 * s.val))) t :=
    fun t ht => Term.subst_congr_hasVar _ _ fun z hz => by
      show (if z < N then _ else _) = _
      rw [ite_eq_left (ht z hz)]
  have huN : ∀ q, ∀ y, (D.u q).HasVar y → y < N := fun q y hy =>
    hN (D.a q) _ (List.getElem_mem (D.hc q)) y (by rw [D.hu q]; exact ⟨⟨0, arity_site _⟩, hy⟩)
  have hμ₁ : ∀ q, D.a q = s → ∀ z, z < K →
      Term.subst μ (cutSubst (D.u q) (N + q.val * K) z) =
        principalSubst hMGU H (2 * q.val + 1) z := by
    intro q hq z hz
    by_cases hz0 : z = 0
    · subst hz0
      show Term.subst μ (if (0 : Nat) = 0 then D.u q else Term.var (0 + (N + q.val * K))) = _
      rw [ite_eq_left rfl, hμ (D.u q) (huN q), hθ q hq]
    · show Term.subst μ (if z = 0 then D.u q else Term.var (z + (N + q.val * K))) = _
      rw [ite_eq_right hz0]
      show (if z + (N + q.val * K) < N then _ else _) = _
      rw [ite_eq_right (by omega), show z + (N + q.val * K) - N = z + q.val * K by omega,
        Nat.add_mul_div_right _ _ (by omega : 0 < K), Nat.div_eq_of_lt hz, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hz]
  -- the substitution forth, through the principal one
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H (D.solved N K) ⟨2 * (2 * s.val), h0⟩
  have hτ₀ : (fun z => Term.subst τ (principalSubst hMGU H (2 * (2 * s.val)) z)) = Term.var :=
    funext fun z => (hτ ⟨_, h0⟩ rfl z).trans (congrFun (GeneralMultiCut.solution_x D.u N K _) z)
  have hτ₁ : ∀ q, D.a q = s →
      (fun z => Term.subst τ (principalSubst hMGU H (2 * q.val + 1) z)) =
        cutSubst (D.u q) (N + q.val * K) := fun q hq =>
    funext fun z => (hτ ⟨_, h1 q⟩ (hcl q hq) z).trans
      (congrFun (GeneralMultiCut.solution_y D.u N K q) z)
  -- the ray of the class at each free port, both ways
  have hray : ∀ g, Term.subst τ ((contractedStar hMGU dc).2 g) = D.val N K (freeRayRef dc g) ∧
      (contractedStar hMGU dc).2 g = Term.subst μ (D.val N K (freeRayRef dc g)) := by
    intro g
    rcases hport g with ⟨p, h, hp, -⟩ | ⟨q, p, hq, h, hp, -⟩
    · have hx : D.union.rayRef (freeRayRef dc g).1 (freeRayRef dc g).2 = some (D.xs s)[p] := by
        rw [h]
        exact (D.rayRef_x s p).trans (List.getElem?_eq_getElem hp)
      have hc' : (contractedStar hMGU dc).2 g =
          Term.subst (principalSubst hMGU H (2 * (2 * s.val))) (D.xs s)[p] :=
        (contractedStar_freeRayRef hMGU H dc g hx).trans (by rw [h])
      rw [hc', h, D.val_x N K hp]
      refine ⟨?_, (hμ _ fun y hy => hN _ _ (List.getElem_mem hp) y hy).symm⟩
      rw [SourceDualDescent.subst_subst, hτ₀, Term.subst_var]
    · have hx : D.union.rayRef (freeRayRef dc g).1 (freeRayRef dc g).2 = some (D.ys q)[p] := by
        rw [h]
        exact (D.rayRef_y q p).trans (List.getElem?_eq_getElem hp)
      have hc' : (contractedStar hMGU dc).2 g =
          Term.subst (principalSubst hMGU H (2 * q.val + 1)) (D.ys q)[p] :=
        (contractedStar_freeRayRef hMGU H dc g hx).trans (by rw [h])
      rw [hc', h, D.val_y N K q hp]
      refine ⟨?_, ?_⟩
      · rw [SourceDualDescent.subst_subst, hτ₁ q hq]
      · rw [SourceDualDescent.subst_subst]
        exact Term.subst_congr_hasVar _ _ fun z hz =>
          (hμ₁ q hq z (hK q _ (List.getElem_mem hp) z hz)).symm
  -- the correspondence of the rays, through the position in `refs s`
  have hmem : ∀ g, freeRayRef dc g ∈ D.refs s := fun g => by
    rcases hport g with ⟨p, h, hp, hk⟩ | ⟨q, p, hq, h, hp, hpd⟩
    · rw [h]
      exact D.mem_refs_x hp hk
    · rw [h]
      exact D.mem_refs_y hq hp hpd
  have hidx : ∀ g, (D.refs s).idxOf (freeRayRef dc g) < ((D.refs s).map (D.val N K)).length :=
    fun g => by
      rw [List.length_map]
      exact List.idxOf_lt_length_of_mem (hmem g)
  let F : Fin (freePortCount dc) → Fin (listStar ((D.refs s).map (D.val N K))).1 :=
    fun g => ⟨(D.refs s).idxOf (freeRayRef dc g), hidx g⟩
  have hF : ∀ g, (listStar ((D.refs s).map (D.val N K))).2 (F g) = D.val N K (freeRayRef dc g) :=
    fun g => by
      show ((D.refs s).map (D.val N K))[(D.refs s).idxOf (freeRayRef dc g)]'(hidx g) = _
      rw [List.getElem_map, List.getElem_idxOf]
  have hinj : Function.Injective F := by
    intro g g' e
    have e' : (D.refs s).idxOf (freeRayRef dc g) = (D.refs s).idxOf (freeRayRef dc g') :=
      congrArg Fin.val e
    have href : freeRayRef dc g = freeRayRef dc g' :=
      (List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem g))).symm.trans
        ((getElem_congr_idx e').trans
          (List.getElem_idxOf (List.idxOf_lt_length_of_mem (hmem g'))))
    exact Fin.ext (freeRayRef_inj H href).2
  have hv₀ : dc.HasVertexAt (2 * (2 * s.val)) := forestClass_hasVertexAt H ⟨_, h0⟩
  have hv₁ : ∀ q, D.a q = s → dc.HasVertexAt (2 * q.val + 1) := fun q hq =>
    hcl q hq ▸ forestClass_hasVertexAt H ⟨_, h1 q⟩
  have hsurj : ∀ k : Fin (listStar ((D.refs s).map (D.val N K))).1, ∃ g, F g = k := by
    intro ⟨k, hk⟩
    have hk' : k < (D.refs s).length := by
      have h2 : k < ((D.refs s).map (D.val N K)).length := hk
      rwa [List.length_map] at h2
    have hidxk : (D.refs s).idxOf (D.refs s)[k] = k := (D.refs_nodup s).idxOf_getElem k hk'
    rcases D.refs_cases (List.getElem_mem hk') with ⟨p, hpe, hp, hkp⟩ |
      ⟨q, p, hq, hpe, hp, hpd⟩
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * (2 * s.val), p))
        ((D.rayRef_x s p).trans (List.getElem?_eq_getElem hp)) hv₀
        fun _ _ _ hd' => D.hfreeX s p hp hkp hd'.1
      refine ⟨g, Fin.ext ?_⟩
      show (D.refs s).idxOf (freeRayRef dc g) = k
      rw [hg, ← hpe, hidxk]
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (2 * q.val + 1, p))
        ((D.rayRef_y q p).trans (List.getElem?_eq_getElem hp)) (hv₁ q hq)
        fun _ _ _ hd' => D.hfreeY q p hp hpd hd'.1
      refine ⟨g, Fin.ext ?_⟩
      show (D.refs s).idxOf (freeRayRef dc g) = k
      rw [hg, ← hpe, hidxk]
  let πb : IndexBijection (Fin (freePortCount dc))
      (Fin (listStar ((D.refs s).map (D.val N K))).1) :=
    IndexBijection.ofBijective F hinj hsurj
  have h : ∀ g, Term.subst τ ((contractedStar hMGU dc).2 g) =
      (listStar ((D.refs s).map (D.val N K))).2 (πb.forward g) :=
    fun g => (hray g).1.trans (hF g).symm
  have h' : ∀ k, Term.subst μ ((listStar ((D.refs s).map (D.val N K))).2 k) =
      (contractedStar hMGU dc).2 (πb.backward k) := by
    intro k
    rw [(hray (πb.backward k)).2, ← hF (πb.backward k)]
    show _ = Term.subst μ ((listStar ((D.refs s).map (D.val N K))).2 (πb.forward (πb.backward k)))
    rw [πb.rightInv k]
  exact rawStar_variant_of_mutual_instances
    (a := fun g : Fin (freePortCount dc) => (contractedStar hMGU dc).2 g)
    (b := (listStar ((D.refs s).map (D.val N K))).2) πb h h'

/-- **The contraction of the union is the constellation of the fused stars**, up to presentation:
its classes are the stars of `X`, each with the wires and the stars of `Y` of the leaves whose cut
rays it holds. -/
theorem contracted_equivalent {N K M : Nat} (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ D.ys q, ∀ y, r.HasVar y → y < K)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) :
    (contracted hMGU D.union (siteColours (cutSites A w w'))).PresentationEquivalent
      (starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)) := by
  have hocc : ∀ o : (starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)).Occurrence,
      (D.union (2 * (2 * o.val))).isSome := fun o =>
    D.isSome_x ⟨o.val, MultiCut.lt_of_starsOf _ o.property⟩
  let f : (starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)).Occurrence →
      RayInjectiveCorrectSaturatedDiagram (quotientOfRaw D.union)
        (siteColours (cutSites A w w')) :=
    fun o => forestClass H ⟨2 * (2 * o.val), hocc o⟩
  have hinj : Function.Injective f := fun o o' e => Subtype.ext (by
    have h := D.reach_classOf ((forestClass_eq_iff H _ _).mp e)
    rw [MultiCut.classOf_x, MultiCut.classOf_x] at h
    exact h)
  have hsurj : ∀ dc, ∃ o, f o = dc := by
    intro dc
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H dc
    rcases D.isSome_cases o.property with ⟨s, hs⟩ | ⟨q, hq⟩ | ⟨q, hq⟩
    · refine ⟨⟨s.val, MultiCut.isSome_starsOf _ s⟩, (forestClass_eq_iff H _ _).mpr ?_⟩
      show D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * s.val)) o.val
      rw [hs]
      exact .refl
    · refine ⟨⟨(D.a q).val, MultiCut.isSome_starsOf _ (D.a q)⟩, (forestClass_eq_iff H _ _).mpr ?_⟩
      show D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val)) o.val
      rw [hq]
      exact D.reach_w q
    · refine ⟨⟨(D.a q).val, MultiCut.isSome_starsOf _ (D.a q)⟩, (forestClass_eq_iff H _ _).mpr ?_⟩
      show D.union.LinkReach (siteColours (cutSites A w w')) (2 * (2 * (D.a q).val)) o.val
      rw [hq]
      exact D.reach_y q
  let bij := IndexBijection.ofBijective f hinj hsurj
  have e : (contracted hMGU D.union (siteColours (cutSites A w w'))).PresentationEquivalent
      (RawConstellation.ofFamily
        (fun o : (starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)).Occurrence => o.val)
        (starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)).starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) bij.symm fun dc => ?_⟩
    have hdc : forestClass H ⟨2 * (2 * (bij.backward dc).val), hocc (bij.backward dc)⟩ = dc :=
      bij.rightInv dc
    have hv := D.star_variant hMGU hN hK H
      ⟨(bij.backward dc).val, MultiCut.lt_of_starsOf _ (bij.backward dc).property⟩
      (hocc (bij.backward dc))
    rw [hdc] at hv
    show (contractedStar hMGU dc).Variant
      ((starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)).starAt (bij.symm.forward dc))
    rw [show bij.symm.forward dc = bij.backward dc from rfl, MultiCut.starsOf_starAt]
    exact hv
  obtain ⟨e⟩ := e
  exact ⟨e.trans (RawConstellation.ofFamilyStarAt _)⟩

end Star

/-! ### The freeze -/

/-- **No ray of a fused star has a colour of the interface**: the rays of `X` and `Y` off the cut
rays have none, and each `cutSubst (u q) (N + q·K)` is plain. -/
theorem fused_not_selected (N K : Nat) (s : Fin m) :
    ∀ x ∈ genFusedRays D.xs D.ys D.a D.c D.d D.u N K s,
      ¬ HasSelectedColour (siteColours (cutSites A w w')) x := by
  intro x hx
  rw [D.fused_eq_map N K s] at hx
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
  rcases D.refs_cases he with ⟨p, rfl, hp, hk⟩ | ⟨q, p, -, rfl, hp, hpd⟩
  · rw [D.val_x N K hp]
    exact D.hfreeX s p hp hk
  · rw [D.val_y N K q hp]
    exact fun hs => D.hfreeY q p hp hpd
      (HasSelectedColour.of_subst_plain (oneStar_plainTerm_cutSubst (D.hplain q) _) hs)

/-- **Freezing keeps the fused stars**, no ray of them having a colour of the interface
(`fused_not_selected`, `MultiCutSpecialisation.freeze_starsOf`). -/
theorem freeze_fused (N K : Nat) :
    freeze (cutSites A w w') (starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)) =
      starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K) :=
  MultiCutSpecialisation.freeze_starsOf _ _ (D.fused_not_selected N K)

/-- **The frozen contraction of the union is the constellation of the fused stars**, up to
presentation. -/
theorem frozenContraction_equivalent
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) {N K M : Nat}
    (hN : ∀ s, ∀ r ∈ D.xs s, ∀ y, r.HasVar y → y < N)
    (hK : ∀ q, ∀ r ∈ D.ys q, ∀ y, r.HasVar y → y < K)
    (H : SolvableForest D.union (siteColours (cutSites A w w')) M) :
    (frozenContraction hMGU (cutSites A w w') D.union).PresentationEquivalent
      (starsOf (genFusedRays D.xs D.ys D.a D.c D.d D.u N K)) := by
  obtain ⟨e⟩ := D.contracted_equivalent hMGU hN hK H
  have e' := freeze_presentationEquiv (cutSites A w w') e
  rw [D.freeze_fused N K] at e'
  exact ⟨e'⟩

end GenMultiCutData

/-! ## The multi-link composite, several cut rays per star -/

/-- **The multi-link composite, several cut rays per star**: the wired cut at a negative
`⅋`-product `A`, through one wire per leaf, of `X = ⊎ₛ [xs s]`, a member of `⊢ A, Γ` with `A` at
`w`, and `Y = ⊎_q [ys q]`, one of `⊢ A^⊥, Δ` with `A^⊥` at `w'`, the placement apart, the star
`ys q` holding the cut ray of the leaf `q` at `d q`, the star `xs (a q)` holding its cut ray at
`c q`, any number of cut rays per star of `X` (`a` need not be injective), no other ray of either
side with a colour of the interface, the variables of the rays of `X` below `N` and those of the
stars of `Y` below `K`, is, up to presentation, the constellation of the fused stars,
`⊎ₛ [genFusedRays … s]`. No hypothesis is added: the payloads are plain since the rays of `X` are
located, and the leaves of `A` at `w` are apart from those at `w'` since the placement is. An
equivalence of representatives, not a general cut theorem. -/
theorem wiredCut_genMulti
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∀ {A : Formula} (_hA : IsNegPar A) {w w' : SequentVertex} {Γ Δ : Placement} {m : Nat}
      (_hap : PlacedApart ((A, w) :: (A, w') :: (Γ ++ Δ)))
      (xs : Fin m → List (Term signature)) (ys : Fin A.leafRoutes.length → List (Term signature))
      (_hX : placed ((A, w) :: Γ) (starsOf xs)) (_hY : placed ((A.dual, w') :: Δ) (starsOf ys))
      (a : Fin A.leafRoutes.length → Fin m)
      (c d : Fin A.leafRoutes.length → Nat) (hc : ∀ q, c q < (xs (a q)).length)
      (hd : ∀ q, d q < (ys q).length) (u : Fin A.leafRoutes.length → Term signature)
      (_hu : ∀ q, (xs (a q))[c q]'(hc q) =
        siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q))
      (_hv : ∀ q, (ys q)[d q]'(hd q) = siteRay true (.address (w'.1, w'.2 ++ A.leafRoutes[q])) X)
      (_hfreeX : ∀ (s : Fin m) (p : Nat) (hp : p < (xs s).length), (∀ q, a q = s → p ≠ c q) →
        ¬ HasSelectedColour (siteColours (cutSites A w w')) (xs s)[p])
      (_hfreeY : ∀ (q : Fin A.leafRoutes.length) (p : Nat) (hp : p < (ys q).length), p ≠ d q →
        ¬ HasSelectedColour (siteColours (cutSites A w w')) (ys q)[p])
      {N : Nat} (_hN : ∀ s, ∀ r ∈ xs s, ∀ y, r.HasVar y → y < N)
      {K : Nat} (_hK : ∀ q, ∀ r ∈ ys q, ∀ y, r.HasVar y → y < K),
      (wiredCut hMGU A w w' (starsOf xs) (starsOf ys)).PresentationEquivalent
        (starsOf (genFusedRays xs ys a c d u N K)) := by
  intro A hA w w' Γ Δ m hap xs ys hX hY a c d hc hd u hu hv hfreeX hfreeY N hN K hK
  have hww : ∀ q q' : Fin A.leafRoutes.length,
      StableSite.address (w.1, w.2 ++ A.leafRoutes[q]) ≠
        .address (w'.1, w'.2 ++ A.leafRoutes[q']) :=
    fun q q' e => hap.head (A, w') List.mem_cons_self _ ⟨_, rfl⟩ ⟨_, e⟩
  have hplain : ∀ q, PlainTerm (u q) := fun q => by
    have hx : (starsOf xs).rayRef (a q).val (c q) =
        some (siteRay false (.address (w.1, w.2 ++ A.leafRoutes[q])) (u q)) := by
      rw [MultiCut.rayRef_starsOf_fin, List.getElem?_eq_getElem (hc q), hu q]
    exact (hX.1.2.rayRef_siteRay hx).1
  let D : GenMultiCutData A w w' m :=
    ⟨hA, xs, ys, a, c, d, hc, hd, u, hu, hv, hfreeX, hfreeY, hplain, hww⟩
  obtain ⟨⟨M, H⟩, ⟨e₁⟩⟩ := wiredCut_contraction hMGU hap hX hY
  obtain ⟨e₂⟩ := D.frozenContraction_equivalent hMGU hN hK H
  exact ⟨e₁.trans e₂⟩

end TranscendentalSyntax.MLL.LocalisedStellar
