import Experiments.LocalisedStellar.BlockFusion

/-!
# The localised stellar model: the one-star composite

In the localised stellar model ((V0) in #58, C3), in its regime R00: the wired cut at a negative
literal of two one-star members, with one link between them, is one star, computed explicitly. It
is the composite through which `LocalisedStellar.UnaryComposites` computes K3's composites on the
literals. Like the rest of the model, this is an experimental alternative in the blueprint's sense
(role X), not ES2022 as printed; (c) stays the established reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`.

**The one-star composite** (`wiredCut_oneStar hMGU`). Let `X = [rs₁]` be a member of `⊢ Xⱼ^⊥, Γ`
with `Xⱼ^⊥` at `w`, and `Y = [rs₂]` one of `⊢ Xⱼ, Δ` with `Xⱼ` at `w′`, the placement
`(Xⱼ^⊥, w), (Xⱼ^⊥, w′), Γ, Δ` apart. Let their only rays with a colour of the interface
(`cutSites (.negAtom j) w w'`) be the cut rays `rs₁[c₁] = −w(u)` and `rs₂[c₂] = +w′(X)`, and the
variables of `rs₁` be below `N`. Then the wired cut `wiredCut hMGU (.negAtom j) w w' X Y` presents,
up to presentation (`PresentationEquivalent`: a bijection of the star occurrences, with
corresponding stars variants), the one star `rs₁ ∖ c₁ ++ (rs₂ ∖ c₂)[cutSubst u N]` (`oneStarRays`),
where `cutSubst u N` sends `x` to `u` and every other variable `y` to `y + N`. No hypothesis is
added: the payload `u` is plain because `X` is a member, so its rays are located, and `w` and `w′`
are apart because the placement is.

**The proof.**
- *The union* (`oneStarUnion`, the model's `cutUnion`) has the star of `X` at `0`, that of `Y` at
  `1` and the wire `[+w(X), −w′(X)]` at `2` (`oneStarUnion_rayRef`, `oneStarUnion_isSome`). Its
  links are the cut ray of `X` with the wire's first ray, and the wire's second ray with the cut ray
  of `Y` (`oneStarUnion_dual`). So it is one component (`oneStarUnion_linkReach`), and its free
  rays are those of `X` off `c₁` and those of `Y` off `c₂`.
- *The star of the class* (`oneStar_star_variant`) is the argument of E3's
  `ReusableObjects.coassoc_star_variant` and of the model's `Attached.star_variant`, for lists of
  rays, a class of three stars and a payload `u`. The family `oneStarSolution u N`, the identity on
  `X`, `u` on the wire and `cutSubst u N` on `Y`, solves the links (`oneStarUnion_solved`). So it
  factors through the principal substitutions `θᵢ` (the model's `exists_factor_principalSubst`),
  and the factor sends the contracted star to the composite's. Back, `μ`, which is `θ₀` below `N`
  and `θ₁` shifted by `N` above, sends the composite's star to the contracted one, since the two
  link equations make `θ₀ u = θ₁ X` (`principalSubst_solves`). The rays correspond through
  `erasedPos`, one to one by the model's `freeRayRef_inj` and `exists_freeRayRef_of_hasVertexAt`,
  and the model's `rawStar_variant_of_mutual_instances` concludes.
- *The contraction* (`oneStar_contracted_equivalent`) has one class, so it is that star, up to
  presentation (the main library's `RawConstellation.ofFamilyEquiv`).
- *The freeze* (`freeze_oneStarRays`): no ray of the composite's star has a colour of the
  interface, `cutSubst u N` being plain, so freezing keeps it, and the model's
  `freeze_presentationEquiv` carries the contraction over (`oneStar_frozenContraction`).
- *The wired cut*: the model's `wiredCut_contraction` gives the solvable forest and presents the
  wired cut by the frozen contraction of the union.

**The tools**, stated for any lists: the positions in a list with one entry removed (`erasedPos`,
`unerasedPos`, inverse to each other off the removed entry, and `getElem_eraseIdx_erasedPos`), the
composite's rays (`length_oneStarRays`, `getElem_oneStarRays_left`, `getElem_oneStarRays_right`,
`oneStarRays_cases`), and `oneStar_plainTerm_cutSubst`: `cutSubst u N` is plain for a plain `u`.

**What some names mean, exactly.** `erasedPos c p` is `p` below `c` and `p - 1` above it: the
position of `l[p]` in `l.eraseIdx c` for `p ≠ c`, as `erasedPos`'s lemmas use it; for `p = c` it
is still defined, with no meaning. `unerasedPos c k` is the position in `l` of
`(l.eraseIdx c)[k]`.

**Hypotheses.** `hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)`, the
library's assumption that every solvable single equation over `Fin n` admits a principal unifier,
is the first explicit argument of `oneStar_star_variant`, `oneStar_contracted_equivalent`,
`oneStar_frozenContraction` and `wiredCut_oneStar`, where contractions and the wired cut occur, and
it is never discharged. Beyond it, and the lists, positions, addresses and terms that each statement
names, the theorems assume exactly:
- `wiredCut_oneStar`: the apartness of `(Xⱼ^⊥, w), (Xⱼ^⊥, w′), Γ, Δ`; `c₁ < rs₁.length`,
  `c₂ < rs₂.length`; `[rs₁]` placed at `(Xⱼ^⊥, w), Γ` and `[rs₂]` at `(Xⱼ, w′), Δ`;
  `rs₁[c₁] = siteRay false (.address w) u` and `rs₂[c₂] = siteRay true (.address w') X`; that no
  other ray of either has a colour of the interface; and `∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N`;
- `oneStar_star_variant`: `.address w ≠ .address w'`, `PlainTerm u`, the bounds, the two cut rays,
  the two freeness hypotheses and the bound `N` as above, a solvable forest `H` of the union for
  the interface's colours, and that the union has a star at `0`; `oneStar_contracted_equivalent`
  and `oneStar_frozenContraction`: the same, without the star at `0`;
- `oneStarUnion_dual` and `oneStarUnion_solved`: `.address w ≠ .address w'`, `PlainTerm u`, the
  bounds, the two cut rays and the two freeness hypotheses; `oneStarUnion_selected`: the bounds,
  the cut rays and the freeness hypotheses, with the ray and its colour; `oneStarUnion_linkReach`:
  `PlainTerm u`, the bounds and the cut rays; `oneStarUnion_rayRef_cut₁` and
  `oneStarUnion_rayRef_cut₂`: the bound and the cut ray of their side; `oneStarUnion_link₁`:
  `PlainTerm u`;
- `freeze_oneStarRays`: `PlainTerm u`, the bounds and the two freeness hypotheses;
  `oneStar_plainTerm_cutSubst`: `PlainTerm u`;
- the positions: `erasedPos_lt`: `p < n`, `c < n`, `p ≠ c`; `erasedPos_inj`: `p ≠ c`, `q ≠ c` and
  equal positions; `unerasedPos_lt`: `k < n - 1` and `c < n`; `getElem_eraseIdx_erasedPos`:
  `p < l.length`, `c < l.length`, `p ≠ c`;
- the composite's rays: `length_oneStarRays` and `oneStarRays_cases`: the two bounds;
  `getElem_oneStarRays_left`: `c₁ < rs₁.length`, `p < rs₁.length`, `p ≠ c₁`;
  `getElem_oneStarRays_right`: the two bounds, `q < rs₂.length`, `q ≠ c₂`;
- the others: nothing.

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states its
contract in full, in the regime R00, the repaired model: intrinsic polarity, the one-class pole,
the localised universe, admissibility, static saturation and the wired cut, under the hypotheses
H1–H4; not ES2022 as printed, nor unrestricted stellar resolution. It works on the library's
ray-injective execution (ES2022 Def 2.27 read through ES2020 Def 18 and thesis §49.16), with
ES2022's correctness, counting correct saturated classes. The equality is up to presentation, on
representatives, for the cut at a negative literal of two one-star members with one link. R00 is
one of the regimes investigated (R00, R10, R01 and R11; `docs/phase-report-foundational.md`, §2.4).
Nothing here claims that R00 is the correct interpretation of stellar resolution, or that these
results hold for Eng–Seiller's calculus without qualification.

**What is not claimed.**
- Composites of constellations with more than one star, or with more than one link between them:
  at a negative `⅋`-product, one link per leaf, with at most one cut ray in each star, in
  `LocalisedStellar.MultiCut` (E8), and with several cut rays in a star in
  `LocalisedStellar.GeneralMultiCut` (E10).
- Anything about classes: the composite is computed on representatives; its use for classes of
  `admStar` is `LocalisedStellar.UnaryComposites`'.
- That `erasedPos` means anything at the removed position.

**The public surface.** All 35 declarations are public, as the promotion's map keeps them:
`cutSubst`; `erasedPos`, `unerasedPos`, `erasedPos_lt`, `erasedPos_inj`, `unerasedPos_ne`,
`unerasedPos_lt`, `erasedPos_unerasedPos` and `getElem_eraseIdx_erasedPos`; `oneStarRays`,
`length_oneStarRays`, `getElem_oneStarRays_left`, `getElem_oneStarRays_right` and
`oneStarRays_cases`; `oneStarUnion`, `oneStar_wiring_rayRef`, `oneStarUnion_rayRef`,
`oneStarUnion_isSome`, `oneStarUnion_rayRef_cut₁`, `oneStarUnion_rayRef_cut₂`,
`oneStarUnion_rayRef_wire₀`, `oneStarUnion_rayRef_wire₁`, `oneStarUnion_link₁`,
`oneStarUnion_link₂`, `oneStarUnion_selected`, `oneStarUnion_dual`, `oneStarSolution`,
`oneStarUnion_solved` and `oneStarUnion_linkReach`; `oneStar_star_variant` and
`oneStar_contracted_equivalent`; `oneStar_plainTerm_cutSubst`, `freeze_oneStarRays`,
`oneStar_frozenContraction`; and `wiredCut_oneStar`.

**Axioms** (`#print axioms`): within `propext`, `Classical.choice` and `Quot.sound`;
`wiredCut_oneStar` uses all three, as on the research branch.

**The records** (#58). Agent L2 stated the one-star composite before its proof (as the proposition
`OneStarCutStatement`, `Probe/R00OneStarStatement.lean`) and proved it, in its phase 3
(issuecomment-7229628964) [Lean research, branch `research/c3-r00-products`]. Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004, PR E7, its contract in §5), review 33 (issuecomment-7236752909) and PP's
addendum (issuecomment-7237456343, its §5 for the discharges of the statement) set their names and
contracts.

**Changes from the research proofs.** The probes `Probe/R00OneStarStatement.lean` (blob 385405c,
last changed in e63e2e4) and `Probe/R00OneStarCut.lean` (blob 345dd8c, last changed in 950318f) of
branch `research/c3-r00-products` at 408998d, with statements and proofs unchanged but for these.
- *The statement is written out.* The probe's statement proposition `OneStarCutStatement hMGU` is
  not ported: its content, with its binder names, is the type of `wiredCut_oneStar`, which the
  probe typed by it. `cutSubst` comes from the statement's probe.
- *Names.* The probe's namespace `…LocalisedStellar.ProbeR00` is the model's.
- The module header is new. Docstrings are made exact, with no change to any statement: "L1's
  `coR_star_variant` (`Probe/ReusableObjects.lean`)" is E3's `ReusableObjects.coassoc_star_variant`,
  "main's" `Attached.star_variant`, `exists_factor_principalSubst`, `freeRayRef_inj`,
  `exists_freeRayRef_of_hasVertexAt`, `rawStar_variant_of_mutual_instances`,
  `freeze_presentationEquiv` and `wiredCut_contraction` are the model's, and `wiredCut_oneStar`'s
  docstring says that the equality is up to presentation.

**Imports.** `LocalisedStellar.BlockFusion`, which owns `cutSites`, `cutUnion` and
`wiredCut_contraction`, as the probe imported it. Every other module that owns a declaration used
here is in its closure: in the model, `LocalisedStellar.WiredCut` (`wiring`, `wiredCut`),
`LocalisedStellar.ForestContraction` (`SolvableForest`, `contractedStar`, `forestClass`,
`principalSubst`, `exists_factor_principalSubst`, `freeRayRef`), `LocalisedStellar.FrozenCut`
(`frozenContraction`), `LocalisedStellar.Freezing` (`freeze`, `freeze_presentationEquiv`),
`LocalisedStellar.ContractionStages` (`rawStar_variant_of_mutual_instances`),
`LocalisedStellar.UnionContraction`, `LocalisedStellar.CutWirings`, `LocalisedStellar.SiteColours`,
`LocalisedStellar.WiringRelocation` (`dual_siteColours_iff`), `LocalisedStellar.TestFrames` and
`LocalisedStellar.Core`; in the main library, `DerivationTransport` (`ofPairs`, `rayRef_ofPairs`),
`LocatedSwitchingTests` (`listStar`, `rayRef_ofList_listStar`) and `Indexing`
(`IndexBijection.ofBijective`).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-- **The substitution of the second star**: `x ↦ u`, and every other variable `y ↦ y + N`, apart
from the variables of the first star. -/
def cutSubst (u : Term signature) (N : Nat) : Nat → Term signature :=
  fun y => if y = 0 then u else .var (y + N)

/-! ## Positions in a list with one entry removed -/

section Positions

/-- **The position of `l[p]` in `l.eraseIdx c`**, for `p ≠ c`. -/
def erasedPos (c p : Nat) : Nat := if p < c then p else p - 1

/-- **Its inverse**: the position in `l` of `(l.eraseIdx c)[k]`. -/
def unerasedPos (c k : Nat) : Nat := if k < c then k else k + 1

theorem erasedPos_lt {c p n : Nat} (hp : p < n) (hc : c < n) (hpc : p ≠ c) :
    erasedPos c p < n - 1 := by
  unfold erasedPos
  split <;> omega

theorem erasedPos_inj {c p q : Nat} (hp : p ≠ c) (hq : q ≠ c)
    (h : erasedPos c p = erasedPos c q) : p = q := by
  unfold erasedPos at h
  split at h <;> split at h <;> omega

theorem unerasedPos_ne (c k : Nat) : unerasedPos c k ≠ c := by
  unfold unerasedPos
  split <;> omega

theorem unerasedPos_lt {c k n : Nat} (hk : k < n - 1) (hc : c < n) : unerasedPos c k < n := by
  unfold unerasedPos
  split <;> omega

theorem erasedPos_unerasedPos (c k : Nat) : erasedPos c (unerasedPos c k) = k := by
  unfold erasedPos unerasedPos
  by_cases h : k < c
  · simp [h]
  · have h' : ¬ k + 1 < c := by omega
    simp [h, h']

/-- **The entry of `l.eraseIdx c` at the position of `l[p]`** is `l[p]`. -/
theorem getElem_eraseIdx_erasedPos {α : Type _} {l : List α} {c p : Nat} (hp : p < l.length)
    (hc : c < l.length) (hpc : p ≠ c) :
    (l.eraseIdx c)[erasedPos c p]'(by
      rw [List.length_eraseIdx_of_lt hc]; exact erasedPos_lt hp hc hpc) = l[p] := by
  rw [List.getElem_eraseIdx]
  by_cases h : p < c
  · simp only [erasedPos, h, ↓reduceIte, ↓reduceDIte]
  · have h' : ¬ p - 1 < c := by omega
    simp only [erasedPos, h, ↓reduceIte, h', ↓reduceDIte]
    congr 1
    omega

end Positions

/-! ## The rays of the composite -/

section Composite

variable {rs₁ rs₂ : List (Term signature)} {c₁ c₂ : Nat} {u : Term signature} {N : Nat}

/-- **The rays of the composite**: those of the first star without its cut ray, then those of the
second without its cut ray, under `cutSubst u N`. -/
abbrev oneStarRays (rs₁ rs₂ : List (Term signature)) (c₁ c₂ : Nat) (u : Term signature)
    (N : Nat) : List (Term signature) :=
  rs₁.eraseIdx c₁ ++ (rs₂.eraseIdx c₂).map (Term.subst (cutSubst u N))

theorem length_oneStarRays (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length) :
    (oneStarRays rs₁ rs₂ c₁ c₂ u N).length = (rs₁.length - 1) + (rs₂.length - 1) := by
  rw [List.length_append, List.length_map, List.length_eraseIdx_of_lt hc₁,
    List.length_eraseIdx_of_lt hc₂]

/-- **A ray of the first star off its cut ray**, in the composite. -/
theorem getElem_oneStarRays_left (hc₁ : c₁ < rs₁.length) {p : Nat} (hp : p < rs₁.length)
    (hpc : p ≠ c₁) (h : erasedPos c₁ p < (oneStarRays rs₁ rs₂ c₁ c₂ u N).length) :
    (oneStarRays rs₁ rs₂ c₁ c₂ u N)[erasedPos c₁ p] = rs₁[p] := by
  have h₁ : erasedPos c₁ p < (rs₁.eraseIdx c₁).length := by
    rw [List.length_eraseIdx_of_lt hc₁]; exact erasedPos_lt hp hc₁ hpc
  rw [List.getElem_append_left h₁]
  exact getElem_eraseIdx_erasedPos hp hc₁ hpc

/-- **A ray of the second star off its cut ray**, in the composite, under `cutSubst u N`. -/
theorem getElem_oneStarRays_right (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length) {q : Nat}
    (hq : q < rs₂.length) (hqc : q ≠ c₂)
    (h : rs₁.length - 1 + erasedPos c₂ q < (oneStarRays rs₁ rs₂ c₁ c₂ u N).length) :
    (oneStarRays rs₁ rs₂ c₁ c₂ u N)[rs₁.length - 1 + erasedPos c₂ q] =
      Term.subst (cutSubst u N) rs₂[q] := by
  have h₁ : (rs₁.eraseIdx c₁).length ≤ rs₁.length - 1 + erasedPos c₂ q := by
    rw [List.length_eraseIdx_of_lt hc₁]; omega
  rw [List.getElem_append_right h₁]
  simp only [List.length_eraseIdx_of_lt hc₁, Nat.add_sub_cancel_left, List.getElem_map]
  rw [getElem_eraseIdx_erasedPos hq hc₂ hqc]

/-- **Every position of the composite is one of these.** -/
theorem oneStarRays_cases (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length) {k : Nat}
    (hk : k < (oneStarRays rs₁ rs₂ c₁ c₂ u N).length) :
    (∃ p, p < rs₁.length ∧ p ≠ c₁ ∧ erasedPos c₁ p = k) ∨
      ∃ q, q < rs₂.length ∧ q ≠ c₂ ∧ rs₁.length - 1 + erasedPos c₂ q = k := by
  rw [length_oneStarRays hc₁ hc₂] at hk
  by_cases h : k < rs₁.length - 1
  · exact .inl ⟨unerasedPos c₁ k, unerasedPos_lt h hc₁, unerasedPos_ne c₁ k,
      erasedPos_unerasedPos c₁ k⟩
  · refine .inr ⟨unerasedPos c₂ (k - (rs₁.length - 1)), unerasedPos_lt (by omega) hc₂,
      unerasedPos_ne _ _, ?_⟩
    rw [erasedPos_unerasedPos]
    omega

end Composite

/-! ## The union of the cut: its stars, rays and links -/

section Union

variable {j : Nat} {w w' : SequentVertex} {rs₁ rs₂ : List (Term signature)} {c₁ c₂ : Nat}
  {u : Term signature}

/-- **The union that the wired cut contracts**: the first star at `0`, the second at `1`, and the
wire `[+w(X), −w'(X)]` of the cut at `Xⱼ^⊥` at `2`. -/
noncomputable abbrev oneStarUnion (j : Nat) (w w' : SequentVertex)
    (rs₁ rs₂ : List (Term signature)) : RawConstellation signature :=
  cutUnion (.negAtom j) w w' (RawConstellation.ofList [listStar rs₁])
    (RawConstellation.ofList [listStar rs₂])

/-- **The wire of the cut at a negative literal**: `[+w(X), −w'(X)]`. -/
theorem oneStar_wiring_rayRef {i p : Nat} {x : Term signature} :
    (wiring (.negAtom j) w w').rayRef i p = some x ↔
      i = 0 ∧ ((p = 0 ∧ x = siteRay true (.address w) X) ∨
        (p = 1 ∧ x = siteRay false (.address w') X)) := by
  show (ofPairs [((true, .address w), (false, .address w'))]).rayRef i p = some x ↔ _
  rw [rayRef_ofPairs]
  show (if p < 2 then Option.map signedRay
      [(true, StableSite.address w), (false, StableSite.address w')][2 * i + p]? else none) =
    some x ↔ _
  rcases i with _ | i
  · rcases p with _ | _ | p
    · simp [signedRay, stableRay_eq_siteRay, eq_comm]
    · simp [signedRay, stableRay_eq_siteRay, eq_comm]
    · simp
  · rw [show 2 * (i + 1) + p = 2 * i + p + 1 + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_cons_succ, List.getElem?_nil]
    simp

/-- **The rays of the union**: those of the first star at `0`, of the second at `1`, of the wire
at `2`. -/
theorem oneStarUnion_rayRef {k p : Nat} {x : Term signature} :
    (oneStarUnion j w w' rs₁ rs₂).rayRef k p = some x ↔
      (k = 0 ∧ rs₁[p]? = some x) ∨ (k = 1 ∧ rs₂[p]? = some x) ∨
        (k = 2 ∧ ((p = 0 ∧ x = siteRay true (.address w) X) ∨
          (p = 1 ∧ x = siteRay false (.address w') X))) := by
  rw [RawConstellation.rayRef_disjointUnion]
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk, RawConstellation.rayRef_disjointUnion]
    by_cases hk' : k / 2 % 2 = 0
    · rw [ite_eq_left hk', rayRef_ofList_listStar]
      by_cases h0 : k / 2 / 2 = 0
      · obtain rfl : k = 0 := by omega
        simp
      · rw [ite_eq_right h0]
        constructor
        · intro h
          cases h
        · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) <;> omega
    · rw [ite_eq_right hk', oneStar_wiring_rayRef]
      constructor
      · rintro ⟨h0, h⟩
        exact .inr (.inr ⟨by omega, h⟩)
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, h⟩)
        · omega
        · omega
        · exact ⟨rfl, h⟩
  · rw [ite_eq_right hk, rayRef_ofList_listStar]
    by_cases h0 : k / 2 = 0
    · obtain rfl : k = 1 := by omega
      simp
    · rw [ite_eq_right h0]
      constructor
      · intro h
        cases h
      · rintro (⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩) <;> omega

/-- **The stars of the union** are at `0`, `1` and `2`. -/
theorem oneStarUnion_isSome {k : Nat} (h : ((oneStarUnion j w w' rs₁ rs₂) k).isSome) :
    k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [isSome_disjointUnion_of_even e] at h
    rcases Nat.mod_two_eq_zero_or_one (k / 2) with e' | e'
    · rw [isSome_disjointUnion_of_even e'] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp only [List.length_singleton] at this
      omega
    · rw [isSome_disjointUnion_of_odd e'] at h
      have := RawConstellation.ofList_isSome_iff.mp h
      simp only [cutWirePairs, List.map_cons, List.map_nil, List.length_singleton] at this
      omega
  · rw [isSome_disjointUnion_of_odd e] at h
    have := RawConstellation.ofList_isSome_iff.mp h
    simp only [List.length_singleton] at this
    omega

/-- **The first cut ray**, `−w(u)` at `(0, c₁)`. -/
theorem oneStarUnion_rayRef_cut₁ (hc₁ : c₁ < rs₁.length)
    (hu₁ : rs₁[c₁] = siteRay false (.address w) u) :
    (oneStarUnion j w w' rs₁ rs₂).rayRef 0 c₁ = some (siteRay false (.address w) u) :=
  oneStarUnion_rayRef.mpr (.inl ⟨rfl, by rw [List.getElem?_eq_getElem hc₁, hu₁]⟩)

/-- **The second cut ray**, `+w'(X)` at `(1, c₂)`. -/
theorem oneStarUnion_rayRef_cut₂ (hc₂ : c₂ < rs₂.length)
    (hu₂ : rs₂[c₂] = siteRay true (.address w') X) :
    (oneStarUnion j w w' rs₁ rs₂).rayRef 1 c₂ = some (siteRay true (.address w') X) :=
  oneStarUnion_rayRef.mpr (.inr (.inl ⟨rfl, by rw [List.getElem?_eq_getElem hc₂, hu₂]⟩))

/-- **The first ray of the wire**, `+w(X)` at `(2, 0)`. -/
theorem oneStarUnion_rayRef_wire₀ :
    (oneStarUnion j w w' rs₁ rs₂).rayRef 2 0 = some (siteRay true (.address w) X) :=
  oneStarUnion_rayRef.mpr (.inr (.inr ⟨rfl, .inl ⟨rfl, rfl⟩⟩))

/-- **The second ray of the wire**, `−w'(X)` at `(2, 1)`. -/
theorem oneStarUnion_rayRef_wire₁ :
    (oneStarUnion j w w' rs₁ rs₂).rayRef 2 1 = some (siteRay false (.address w') X) :=
  oneStarUnion_rayRef.mpr (.inr (.inr ⟨rfl, .inr ⟨rfl, rfl⟩⟩))

/-- **The link at `w`**: the first cut ray and the first ray of the wire. -/
theorem oneStarUnion_link₁ (hu : PlainTerm u) :
    Dual (siteColours (cutSites (.negAtom j) w w')) (siteRay false (.address w) u)
      (siteRay true (.address w) X) :=
  (dual_siteColours_iff hu plainTerm_X).mpr ⟨.inl rfl, rfl, rfl, (unifiable_X u).symm⟩

/-- **The link at `w'`**: the second ray of the wire and the second cut ray. -/
theorem oneStarUnion_link₂ :
    Dual (siteColours (cutSites (.negAtom j) w w')) (siteRay false (.address w') X)
      (siteRay true (.address w') X) :=
  (dual_siteColours_iff plainTerm_X plainTerm_X).mpr ⟨.inr rfl, rfl, rfl, unifiable_X X⟩

/-- **The rays of the union with a colour of the interface**: the two cut rays and the two rays of
the wire. -/
theorem oneStarUnion_selected (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length)
    (hu₁ : rs₁[c₁] = siteRay false (.address w) u) (hu₂ : rs₂[c₂] = siteRay true (.address w') X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q])
    {a : Nat × Nat} {x : Term signature}
    (hx : (oneStarUnion j w w' rs₁ rs₂).rayRef a.1 a.2 = some x)
    (hs : HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) x) :
    (a = (0, c₁) ∧ x = siteRay false (.address w) u) ∨
      (a = (1, c₂) ∧ x = siteRay true (.address w') X) ∨
      (a = (2, 0) ∧ x = siteRay true (.address w) X) ∨
      (a = (2, 1) ∧ x = siteRay false (.address w') X) := by
  obtain ⟨k, p⟩ := a
  rcases oneStarUnion_rayRef.mp hx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · obtain ⟨hp, rfl⟩ := List.getElem?_eq_some_iff.mp h
    by_cases hpc : p = c₁
    · subst hpc
      exact .inl ⟨rfl, hu₁⟩
    · exact absurd hs (hfree₁ p hp hpc)
  · obtain ⟨hq, rfl⟩ := List.getElem?_eq_some_iff.mp h
    by_cases hqc : p = c₂
    · subst hqc
      exact .inr (.inl ⟨rfl, hu₂⟩)
    · exact absurd hs (hfree₂ p hq hqc)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

/-- **The links of the union**: the first cut ray with the first ray of the wire, and the second
ray of the wire with the second cut ray, each in both orders. The two addresses are apart. -/
theorem oneStarUnion_dual (hww : StableSite.address w ≠ .address w') (hu : PlainTerm u)
    (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length)
    (hu₁ : rs₁[c₁] = siteRay false (.address w) u) (hu₂ : rs₂[c₂] = siteRay true (.address w') X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q])
    {a b : Nat × Nat} {x y : Term signature}
    (hx : (oneStarUnion j w w' rs₁ rs₂).rayRef a.1 a.2 = some x)
    (hy : (oneStarUnion j w w' rs₁ rs₂).rayRef b.1 b.2 = some y)
    (hd : Dual (siteColours (cutSites (.negAtom j) w w')) x y) :
    (a = (0, c₁) ∧ b = (2, 0) ∧ x = siteRay false (.address w) u ∧
        y = siteRay true (.address w) X) ∨
      (a = (2, 0) ∧ b = (0, c₁) ∧ x = siteRay true (.address w) X ∧
        y = siteRay false (.address w) u) ∨
      (a = (2, 1) ∧ b = (1, c₂) ∧ x = siteRay false (.address w') X ∧
        y = siteRay true (.address w') X) ∨
      (a = (1, c₂) ∧ b = (2, 1) ∧ x = siteRay true (.address w') X ∧
        y = siteRay false (.address w') X) := by
  have key : ∀ {s s' : Bool} {ℓ ℓ' : StableSite} {t t' : Term signature}, PlainTerm t →
      PlainTerm t' →
      Dual (siteColours (cutSites (.negAtom j) w w')) (siteRay s ℓ t) (siteRay s' ℓ' t') →
        s = !s' ∧ ℓ = ℓ' := fun ht ht' h => by
    obtain ⟨-, hs, hl, -⟩ := (dual_siteColours_iff ht ht').mp h
    exact ⟨hs, hl⟩
  rcases oneStarUnion_selected hc₁ hc₂ hu₁ hu₂ hfree₁ hfree₂ hx hd.1 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases oneStarUnion_selected hc₁ hc₂ hu₁ hu₂ hfree₁ hfree₂ hy hd.2.1 with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  obtain ⟨hs, hl⟩ := key (by first | exact hu | exact plainTerm_X)
    (by first | exact hu | exact plainTerm_X) hd <;>
  first
    | exact absurd hs (by decide)
    | exact absurd hl hww
    | exact absurd hl.symm hww
    | simp

/-- **The family that solves the links**: the identity on the first star, `u` on the wire, and
`cutSubst u N` on the second star. -/
def oneStarSolution (u : Term signature) (N : Nat) : Nat → Nat → Term signature
  | 1 => cutSubst u N
  | 2 => fun _ => u
  | _ => Term.var

/-- **It solves the links of the union**: both links equate `u` with the wire's `X`, and the
second cut ray's `X` is sent to `u`. -/
theorem oneStarUnion_solved (hww : StableSite.address w ≠ .address w') (hu : PlainTerm u)
    (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length)
    (hu₁ : rs₁[c₁] = siteRay false (.address w) u) (hu₂ : rs₂[c₂] = siteRay true (.address w') X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q]) (N : Nat) :
    (oneStarUnion j w w' rs₁ rs₂).LinksSolvedBySubstitutions
      (siteColours (cutSites (.negAtom j) w w')) (oneStarSolution u N) := by
  refine linksSolvedBySubstitutions_of_refs fun a b x y hx hy hd => ?_
  rcases oneStarUnion_dual hww hu hc₁ hc₂ hu₁ hu₂ hfree₁ hfree₂ hx hy hd with
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · show Term.subst Term.var (Term.underlying (siteRay false (.address w) u)) =
      Term.subst (fun _ => u) (Term.underlying (siteRay true (.address w) X))
    rw [subst_underlying_siteRay _ _ _ hu, subst_underlying_siteRay _ _ _ plainTerm_X,
      Term.subst_var]
    rfl
  · show Term.subst (fun _ => u) (Term.underlying (siteRay true (.address w) X)) =
      Term.subst Term.var (Term.underlying (siteRay false (.address w) u))
    rw [subst_underlying_siteRay _ _ _ hu, subst_underlying_siteRay _ _ _ plainTerm_X,
      Term.subst_var]
    rfl
  · show Term.subst (fun _ => u) (Term.underlying (siteRay false (.address w') X)) =
      Term.subst (cutSubst u N) (Term.underlying (siteRay true (.address w') X))
    rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    rfl
  · show Term.subst (cutSubst u N) (Term.underlying (siteRay true (.address w') X)) =
      Term.subst (fun _ => u) (Term.underlying (siteRay false (.address w') X))
    rw [subst_underlying_siteRay _ _ _ plainTerm_X, subst_underlying_siteRay _ _ _ plainTerm_X]
    rfl

/-- **The union is one component**: every star reaches the first. -/
theorem oneStarUnion_linkReach (hu : PlainTerm u) (hc₁ : c₁ < rs₁.length)
    (hc₂ : c₂ < rs₂.length) (hu₁ : rs₁[c₁] = siteRay false (.address w) u)
    (hu₂ : rs₂[c₂] = siteRay true (.address w') X) {k : Nat}
    (hk : ((oneStarUnion j w w' rs₁ rs₂) k).isSome) :
    (oneStarUnion j w w' rs₁ rs₂).LinkReach (siteColours (cutSites (.negAtom j) w w')) k 0 := by
  have l₂₀ : (oneStarUnion j w w' rs₁ rs₂).Linked (siteColours (cutSites (.negAtom j) w w')) 2 0 :=
    RawConstellation.linked_of_rayRef (a := (2, 0)) (b := (0, c₁)) oneStarUnion_rayRef_wire₀
      (oneStarUnion_rayRef_cut₁ hc₁ hu₁) (oneStarUnion_link₁ hu).symm
  have l₁₂ : (oneStarUnion j w w' rs₁ rs₂).Linked (siteColours (cutSites (.negAtom j) w w')) 1 2 :=
    RawConstellation.linked_of_rayRef (a := (1, c₂)) (b := (2, 1))
      (oneStarUnion_rayRef_cut₂ hc₂ hu₂) oneStarUnion_rayRef_wire₁ oneStarUnion_link₂.symm
  rcases oneStarUnion_isSome hk with rfl | rfl | rfl
  · exact .refl
  · exact (RawConstellation.LinkReach.single l₁₂).trans (RawConstellation.LinkReach.single l₂₀)
  · exact RawConstellation.LinkReach.single l₂₀

end Union

/-! ## The star of the class -/

section Star

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {j : Nat} {w w' : SequentVertex} {rs₁ rs₂ : List (Term signature)} {c₁ c₂ : Nat}
  {u : Term signature} {N M : Nat}

/-- **The class of the union contracts to the composite's star.** Its free rays are the rays of the
first star off `c₁` and those of the second off `c₂`, the first under the principal substitution
`θ₀` of their star, the second under `θ₁`. The family `oneStarSolution u N` solves the links, so it
factors through the principal one, which sends the contracted star to the explicit one; and back,
`μ`, which is `θ₀` below `N` and `θ₁` shifted by `N` above, sends the explicit star to the
contracted one, since the links make `θ₀ u = θ₁ X`. -/
theorem oneStar_star_variant (hww : StableSite.address w ≠ .address w') (hu : PlainTerm u)
    (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length)
    (hu₁ : rs₁[c₁] = siteRay false (.address w) u) (hu₂ : rs₂[c₂] = siteRay true (.address w') X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q])
    (hN : ∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest (oneStarUnion j w w' rs₁ rs₂) (siteColours (cutSites (.negAtom j) w w')) M)
    (h0 : ((oneStarUnion j w w' rs₁ rs₂) 0).isSome) :
    (contractedStar hMGU (forestClass H ⟨0, h0⟩)).Variant
      (listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)) := by
  -- the cut rays, the wire's rays, and the two links
  have r₁ := oneStarUnion_rayRef_cut₁ (j := j) (w' := w') (rs₂ := rs₂) hc₁ hu₁
  have r₂ := oneStarUnion_rayRef_cut₂ (j := j) (w := w) (rs₁ := rs₁) hc₂ hu₂
  have k₀ := oneStarUnion_rayRef_wire₀ (j := j) (w := w) (w' := w') (rs₁ := rs₁) (rs₂ := rs₂)
  have k₁ := oneStarUnion_rayRef_wire₁ (j := j) (w := w) (w' := w') (rs₁ := rs₁) (rs₂ := rs₂)
  have hd₁ := oneStarUnion_link₁ (j := j) (w := w) (w' := w') hu
  have hd₂ := oneStarUnion_link₂ (j := j) (w := w) (w' := w')
  have h1 : ((oneStarUnion j w w' rs₁ rs₂) 1).isSome := RawConstellation.isSome_of_rayRef r₂
  have hcl₁ : forestClass H ⟨1, h1⟩ = forestClass H ⟨0, h0⟩ :=
    (forestClass_eq_iff H _ _).mpr (oneStarUnion_linkReach hu hc₁ hc₂ hu₁ hu₂ h1)
  -- the links make `θ₀ u = θ₁ X`
  have hθ : Term.subst (principalSubst hMGU H 0) u = principalSubst hMGU H 1 0 :=
    (subst_underlying_siteRay_inj hu plainTerm_X
      (principalSubst_solves hMGU H (a := (0, c₁)) (b := (2, 0)) r₁ k₀ hd₁)).trans
    (subst_underlying_siteRay_inj plainTerm_X plainTerm_X
      (principalSubst_solves hMGU H (a := (2, 1)) (b := (1, c₂)) k₁ r₂ hd₂))
  let d := forestClass H ⟨0, h0⟩
  -- a free port is a ray of the first star off `c₁`, or of the second off `c₂`
  have hport : ∀ g : Fin (freePortCount d),
      (∃ p, freeRayRef d g = (0, p) ∧ p < rs₁.length ∧ p ≠ c₁) ∨
        (∃ q, freeRayRef d g = (1, q) ∧ q < rs₂.length ∧ q ≠ c₂) := by
    intro g
    have hx := rayRef_freeRayRef d g
    rcases oneStarUnion_rayRef.mp hx with ⟨h, hp⟩ | ⟨h, hq⟩ | ⟨h, ⟨hp, -⟩ | ⟨hp, -⟩⟩
    · refine .inl ⟨_, Prod.ext h rfl, (List.getElem?_eq_some_iff.mp hp).1, fun hpc => ?_⟩
      exact not_dual_freeRayRef d g (b := (2, 0))
        (by rw [show freeRayRef d g = (0, c₁) from Prod.ext h hpc]; exact r₁) k₀ hd₁
    · refine .inr ⟨_, Prod.ext h rfl, (List.getElem?_eq_some_iff.mp hq).1, fun hqc => ?_⟩
      exact not_dual_freeRayRef d g (b := (2, 1))
        (by rw [show freeRayRef d g = (1, c₂) from Prod.ext h hqc]; exact r₂) k₁ hd₂.symm
    · exact absurd hd₁.symm (not_dual_freeRayRef d g (b := (0, c₁))
        (by rw [show freeRayRef d g = (2, 0) from Prod.ext h hp]; exact k₀) r₁)
    · exact absurd hd₂ (not_dual_freeRayRef d g (b := (1, c₂))
        (by rw [show freeRayRef d g = (2, 1) from Prod.ext h hp]; exact k₁) r₂)
  -- the position of the composite's star that a free port stands for
  let G : Fin (freePortCount d) → Nat := fun g =>
    if (freeRayRef d g).1 = 0 then erasedPos c₁ (freeRayRef d g).2
    else rs₁.length - 1 + erasedPos c₂ (freeRayRef d g).2
  have hG₀ : ∀ g p, freeRayRef d g = (0, p) → G g = erasedPos c₁ p := fun g p h => by
    show (if _ then _ else _) = _
    rw [h]
    rfl
  have hG₁ : ∀ g q, freeRayRef d g = (1, q) → G g = rs₁.length - 1 + erasedPos c₂ q :=
    fun g q h => by
      show (if _ then _ else _) = _
      rw [h]
      rfl
  have hlen := length_oneStarRays (u := u) (N := N) hc₁ hc₂
  have hGlt : ∀ g, G g < (oneStarRays rs₁ rs₂ c₁ c₂ u N).length := fun g => by
    rw [hlen]
    rcases hport g with ⟨p, h, hp, hpc⟩ | ⟨q, h, hq, hqc⟩
    · rw [hG₀ g p h]
      have := erasedPos_lt hp hc₁ hpc
      omega
    · rw [hG₁ g q h]
      have := erasedPos_lt hq hc₂ hqc
      omega
  -- the substitution back: `θ₀` below `N`, `θ₁` shifted by `N` above
  let μ : Nat → Term signature := fun z =>
    if z < N then principalSubst hMGU H 0 z else principalSubst hMGU H 1 (z - N)
  have hμ : ∀ t : Term signature, (∀ y, t.HasVar y → y < N) →
      Term.subst μ t = Term.subst (principalSubst hMGU H 0) t := fun t ht =>
    Term.subst_congr_hasVar _ _ fun z hz => by
      show (if z < N then _ else _) = _
      rw [ite_eq_left (ht z hz)]
  have huN : ∀ y, u.HasVar y → y < N := fun y hy =>
    hN rs₁[c₁] (List.getElem_mem hc₁) y (by rw [hu₁]; exact ⟨⟨0, arity_site _⟩, hy⟩)
  have hμ₁ : ∀ z, Term.subst μ (cutSubst u N z) = principalSubst hMGU H 1 z := fun z => by
    by_cases hz : z = 0
    · subst hz
      show Term.subst μ (if (0 : Nat) = 0 then u else Term.var (0 + N)) = _
      rw [ite_eq_left rfl, hμ u huN, hθ]
    · show Term.subst μ (if z = 0 then u else Term.var (z + N)) = _
      rw [ite_eq_right hz]
      show (if z + N < N then _ else _) = _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  -- the substitution forth, through the principal one
  obtain ⟨τ, hτ⟩ := exists_factor_principalSubst hMGU H
    (oneStarUnion_solved hww hu hc₁ hc₂ hu₁ hu₂ hfree₁ hfree₂ N) ⟨0, h0⟩
  have hτ₀ : (fun z => Term.subst τ (principalSubst hMGU H 0 z)) = Term.var :=
    funext fun z => hτ ⟨0, h0⟩ rfl z
  have hτ₁ : (fun z => Term.subst τ (principalSubst hMGU H 1 z)) = cutSubst u N :=
    funext fun z => hτ ⟨1, h1⟩ hcl₁ z
  -- the ray of the class at each free port, both ways
  have hray : ∀ g, Term.subst τ ((contractedStar hMGU d).2 g) =
        (oneStarRays rs₁ rs₂ c₁ c₂ u N)[G g]'(hGlt g) ∧
      (contractedStar hMGU d).2 g =
        Term.subst μ ((oneStarRays rs₁ rs₂ c₁ c₂ u N)[G g]'(hGlt g)) := by
    intro g
    rcases hport g with ⟨p, h, hp, hpc⟩ | ⟨q, h, hq, hqc⟩
    · have hx : (oneStarUnion j w w' rs₁ rs₂).rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some rs₁[p] := by
        rw [h]
        exact oneStarUnion_rayRef.mpr (.inl ⟨rfl, List.getElem?_eq_getElem hp⟩)
      have hc : (contractedStar hMGU d).2 g = Term.subst (principalSubst hMGU H 0) rs₁[p] :=
        (contractedStar_freeRayRef hMGU H d g hx).trans (by rw [h])
      have hE : (oneStarRays rs₁ rs₂ c₁ c₂ u N)[G g]'(hGlt g) = rs₁[p] := by
        rw [getElem_congr_idx (hG₀ g p h)]
        exact getElem_oneStarRays_left hc₁ hp hpc _
      rw [hc, hE, SourceDualDescent.subst_subst, hτ₀, Term.subst_var]
      exact ⟨rfl, (hμ _ fun y hy => hN _ (List.getElem_mem hp) y hy).symm⟩
    · have hx : (oneStarUnion j w w' rs₁ rs₂).rayRef (freeRayRef d g).1 (freeRayRef d g).2 =
          some rs₂[q] := by
        rw [h]
        exact oneStarUnion_rayRef.mpr (.inr (.inl ⟨rfl, List.getElem?_eq_getElem hq⟩))
      have hc : (contractedStar hMGU d).2 g = Term.subst (principalSubst hMGU H 1) rs₂[q] :=
        (contractedStar_freeRayRef hMGU H d g hx).trans (by rw [h])
      have hE : (oneStarRays rs₁ rs₂ c₁ c₂ u N)[G g]'(hGlt g) =
          Term.subst (cutSubst u N) rs₂[q] := by
        rw [getElem_congr_idx (hG₁ g q h)]
        exact getElem_oneStarRays_right hc₁ hc₂ hq hqc _
      rw [hc, hE, SourceDualDescent.subst_subst, hτ₁, SourceDualDescent.subst_subst]
      exact ⟨rfl, congrArg (fun θ => Term.subst θ rs₂[q]) (funext hμ₁).symm⟩
  -- the correspondence of the rays
  let F : Fin (freePortCount d) → Fin (listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)).1 :=
    fun g => ⟨G g, hGlt g⟩
  have hinj : Function.Injective F := by
    intro g g' e
    have e' : G g = G g' := congrArg Fin.val e
    have href : freeRayRef d g = freeRayRef d g' := by
      rcases hport g with ⟨p, h, hp, hpc⟩ | ⟨q, h, hq, hqc⟩ <;>
        rcases hport g' with ⟨p', h', hp', hpc'⟩ | ⟨q', h', hq', hqc'⟩
      · rw [hG₀ g p h, hG₀ g' p' h'] at e'
        rw [h, h', erasedPos_inj hpc hpc' e']
      · rw [hG₀ g p h, hG₁ g' q' h'] at e'
        have := erasedPos_lt hp hc₁ hpc
        omega
      · rw [hG₁ g q h, hG₀ g' p' h'] at e'
        have := erasedPos_lt hp' hc₁ hpc'
        omega
      · rw [hG₁ g q h, hG₁ g' q' h'] at e'
        rw [h, h', erasedPos_inj hqc hqc' (by omega)]
    exact Fin.ext (freeRayRef_inj H href).2
  have hv₀ : d.HasVertexAt 0 := forestClass_hasVertexAt H ⟨0, h0⟩
  have hv₁ : (forestClass H ⟨0, h0⟩).HasVertexAt 1 := hcl₁ ▸ forestClass_hasVertexAt H ⟨1, h1⟩
  have hsurj : ∀ k : Fin (listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)).1, ∃ g, F g = k := by
    intro ⟨k, hk⟩
    rcases oneStarRays_cases hc₁ hc₂ hk with ⟨p, hp, hpc, rfl⟩ | ⟨q, hq, hqc, rfl⟩
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (0, p))
        (oneStarUnion_rayRef.mpr (.inl ⟨rfl, List.getElem?_eq_getElem hp⟩)) hv₀
        fun _ _ _ hd => hfree₁ p hp hpc hd.1
      exact ⟨g, Fin.ext (hG₀ g p hg)⟩
    · obtain ⟨g, hg⟩ := exists_freeRayRef_of_hasVertexAt H (a := (1, q))
        (oneStarUnion_rayRef.mpr (.inr (.inl ⟨rfl, List.getElem?_eq_getElem hq⟩))) hv₁
        fun _ _ _ hd => hfree₂ q hq hqc hd.1
      exact ⟨g, Fin.ext (hG₁ g q hg)⟩
  let πb : IndexBijection (Fin (freePortCount d))
      (Fin (listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)).1) :=
    IndexBijection.ofBijective F hinj hsurj
  have h : ∀ g, Term.subst τ ((contractedStar hMGU d).2 g) =
      (listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)).2 (πb.forward g) := fun g => (hray g).1
  have h' : ∀ k, Term.subst μ ((listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)).2 k) =
      (contractedStar hMGU d).2 (πb.backward k) := by
    intro k
    rw [(hray (πb.backward k)).2]
    show _ = Term.subst μ
      ((listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)).2 (πb.forward (πb.backward k)))
    rw [πb.rightInv k]
  exact rawStar_variant_of_mutual_instances
    (a := fun g : Fin (freePortCount d) => (contractedStar hMGU d).2 g)
    (b := (listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)).2) πb h h'

/-- **The contraction of the union is the composite's star**, up to presentation: the union is one
class, which contracts to that star. -/
theorem oneStar_contracted_equivalent (hww : StableSite.address w ≠ .address w')
    (hu : PlainTerm u) (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length)
    (hu₁ : rs₁[c₁] = siteRay false (.address w) u) (hu₂ : rs₂[c₂] = siteRay true (.address w') X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q])
    (hN : ∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest (oneStarUnion j w w' rs₁ rs₂)
      (siteColours (cutSites (.negAtom j) w w')) M) :
    (contracted hMGU (oneStarUnion j w w' rs₁ rs₂)
      (siteColours (cutSites (.negAtom j) w w'))).PresentationEquivalent
        (RawConstellation.ofList [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)]) := by
  have h0 : ((oneStarUnion j w w' rs₁ rs₂) 0).isSome :=
    RawConstellation.isSome_of_rayRef (oneStarUnion_rayRef_cut₁ (j := j) (w' := w') (rs₂ := rs₂)
      hc₁ hu₁)
  have hT : ∀ o : (RawConstellation.ofList
      [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)]).Occurrence, o.val = 0 := fun o => by
    have := RawConstellation.ofList_isSome_iff.mp o.property
    simp only [List.length_singleton] at this
    omega
  let f : (RawConstellation.ofList [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)]).Occurrence →
      RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (oneStarUnion j w w' rs₁ rs₂))
        (siteColours (cutSites (.negAtom j) w w')) := fun _ => forestClass H ⟨0, h0⟩
  have hinj : Function.Injective f := fun o o' _ => Subtype.ext ((hT o).trans (hT o').symm)
  have hsurj : ∀ d, ∃ o, f o = d := by
    intro d
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
    exact ⟨⟨0, RawConstellation.ofList_isSome_iff.mpr (by simp)⟩,
      (forestClass_eq_iff H _ _).mpr (oneStarUnion_linkReach hu hc₁ hc₂ hu₁ hu₂ o.property).symm⟩
  let b := IndexBijection.ofBijective f hinj hsurj
  have e : (contracted hMGU (oneStarUnion j w w' rs₁ rs₂)
      (siteColours (cutSites (.negAtom j) w w'))).PresentationEquivalent
        (RawConstellation.ofFamily (fun o : (RawConstellation.ofList
          [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)]).Occurrence => o.val)
          (RawConstellation.ofList [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)]).starAt) := by
    refine ⟨RawConstellation.ofFamilyEquiv RayInjectiveCorrectSaturatedDiagram.natCode_injective
      (fun _ _ h => Subtype.ext h) b.symm fun d => ?_⟩
    have hd : forestClass H ⟨0, h0⟩ = d := b.rightInv d
    rw [RawConstellation.ofList_starAt, List.getElem_singleton, ← hd]
    exact oneStar_star_variant hMGU hww hu hc₁ hc₂ hu₁ hu₂ hfree₁ hfree₂ hN H h0
  obtain ⟨e⟩ := e
  exact ⟨e.trans (RawConstellation.ofFamilyStarAt _)⟩

end Star

/-! ## The freeze, and the wired cut -/

section Wired

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {j : Nat} {w w' : SequentVertex} {rs₁ rs₂ : List (Term signature)} {c₁ c₂ : Nat}
  {u : Term signature} {N M : Nat}

/-- **The substitution of the second star is plain** for a plain payload. -/
theorem oneStar_plainTerm_cutSubst (hu : PlainTerm u) (N z : Nat) :
    PlainTerm (cutSubst u N z) := by
  unfold cutSubst
  split
  · exact hu
  · exact PlainTerm.var _

/-- **Freezing keeps the composite's star**: none of its rays has a colour of the interface, since
`cutSubst u N` is plain when `u` is. -/
theorem freeze_oneStarRays (hu : PlainTerm u) (hc₁ : c₁ < rs₁.length)
    (hc₂ : c₂ < rs₂.length)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q]) :
    freeze (cutSites (.negAtom j) w w')
        (RawConstellation.ofList [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)]) =
      RawConstellation.ofList [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)] := by
  refine RawConstellation.mapRays_eq_self fun r => freezeRay_of_not_selected ?_
  have h := r.rayRef_eq
  rw [rayRef_ofList_listStar] at h
  split at h
  · obtain ⟨hk, hv⟩ := List.getElem?_eq_some_iff.mp h
    rw [← hv]
    rcases oneStarRays_cases hc₁ hc₂ hk with ⟨p, hp, hpc, hkp⟩ | ⟨q, hq, hqc, hkq⟩
    · rw [getElem_congr_idx hkp.symm, getElem_oneStarRays_left hc₁ hp hpc]
      exact hfree₁ p hp hpc
    · rw [getElem_congr_idx hkq.symm, getElem_oneStarRays_right hc₁ hc₂ hq hqc]
      exact fun hs => hfree₂ q hq hqc
        (HasSelectedColour.of_subst_plain (oneStar_plainTerm_cutSubst hu N) hs)
  · cases h

/-- **The frozen contraction of the union is the composite's star**, up to presentation. -/
theorem oneStar_frozenContraction (hww : StableSite.address w ≠ .address w')
    (hu : PlainTerm u) (hc₁ : c₁ < rs₁.length) (hc₂ : c₂ < rs₂.length)
    (hu₁ : rs₁[c₁] = siteRay false (.address w) u) (hu₂ : rs₂[c₂] = siteRay true (.address w') X)
    (hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
    (hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
      ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q])
    (hN : ∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N)
    (H : SolvableForest (oneStarUnion j w w' rs₁ rs₂)
      (siteColours (cutSites (.negAtom j) w w')) M) :
    (frozenContraction hMGU (cutSites (.negAtom j) w w')
      (oneStarUnion j w w' rs₁ rs₂)).PresentationEquivalent
        (RawConstellation.ofList [listStar (oneStarRays rs₁ rs₂ c₁ c₂ u N)]) := by
  obtain ⟨e⟩ := oneStar_contracted_equivalent hMGU hww hu hc₁ hc₂ hu₁ hu₂ hfree₁ hfree₂ hN H
  have e' := freeze_presentationEquiv (cutSites (.negAtom j) w w') e
  rw [freeze_oneStarRays hu hc₁ hc₂ hfree₁ hfree₂] at e'
  exact ⟨e'⟩

end Wired

/-- **The one-star composite**: the wired cut at a negative literal of two one-star members with one
link between them is, up to presentation, the star of their free rays, the second's under
`cutSubst u N`. The payload `u` is plain since the first member's rays are located, and the two
addresses differ since the placement is apart. -/
theorem wiredCut_oneStar
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    ∀ {j : Nat} {w w' : SequentVertex} {Γ Δ : Placement}
      (_hap : PlacedApart ((.negAtom j, w) :: (.negAtom j, w') :: (Γ ++ Δ)))
      {rs₁ rs₂ : List (Term signature)} {c₁ c₂ : Nat} (hc₁ : c₁ < rs₁.length)
      (hc₂ : c₂ < rs₂.length)
      (_hX : placed ((.negAtom j, w) :: Γ) (RawConstellation.ofList [listStar rs₁]))
      (_hY : placed (((Formula.negAtom j).dual, w') :: Δ) (RawConstellation.ofList [listStar rs₂]))
      {u : Term signature} (_hu₁ : rs₁[c₁] = siteRay false (.address w) u)
      (_hu₂ : rs₂[c₂] = siteRay true (.address w') X)
      (_hfree₁ : ∀ (p : Nat) (hp : p < rs₁.length), p ≠ c₁ →
        ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₁[p])
      (_hfree₂ : ∀ (q : Nat) (hq : q < rs₂.length), q ≠ c₂ →
        ¬ HasSelectedColour (siteColours (cutSites (.negAtom j) w w')) rs₂[q])
      {N : Nat} (_hN : ∀ r ∈ rs₁, ∀ y, r.HasVar y → y < N),
      (wiredCut hMGU (.negAtom j) w w' (RawConstellation.ofList [listStar rs₁])
          (RawConstellation.ofList [listStar rs₂])).PresentationEquivalent
        (RawConstellation.ofList
          [listStar (rs₁.eraseIdx c₁ ++ (rs₂.eraseIdx c₂).map (Term.subst (cutSubst u N)))]) := by
  intro j w w' Γ Δ hap rs₁ rs₂ c₁ c₂ hc₁ hc₂ hX hY u hu₁ hu₂ hfree₁ hfree₂ N hN
  have hww : StableSite.address w ≠ StableSite.address w' := fun e =>
    hap.head (.negAtom j, w') List.mem_cons_self _ (below_self w) (e ▸ below_self w')
  have hx : (RawConstellation.ofList [listStar rs₁]).rayRef 0 c₁ =
      some (siteRay false (.address w) u) := by
    rw [rayRef_ofList_listStar, ite_eq_left rfl, List.getElem?_eq_getElem hc₁, hu₁]
  have hu : PlainTerm u := (hX.1.2.rayRef_siteRay hx).1
  obtain ⟨⟨M, H⟩, ⟨e₁⟩⟩ := wiredCut_contraction hMGU hap hX hY
  obtain ⟨e₂⟩ := oneStar_frozenContraction hMGU hww hu hc₁ hc₂ hu₁ hu₂ hfree₁ hfree₂ hN H
  exact ⟨e₁.trans e₂⟩

end TranscendentalSyntax.MLL.LocalisedStellar
