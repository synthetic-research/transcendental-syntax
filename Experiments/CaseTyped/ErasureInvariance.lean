import Experiments.CaseTyped.RelationalInvariance

/-!
# R_c⁺: erasure invariance (F2's corollaries (b) and (d))

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module proves two corollaries of F2, relational invariance
(`CaseTyped.RelationalInvariance`), that the R_c⁺ Lean plan lists (issuecomment-7284732686, §0
Finding 3 and §3, "F: foundations"): (b) `~E ⇒ ≃_c` between typed constellations, VH's repair 6,
and (d) `~ps` invariance. Both are RIT applied to one relational correspondence, built from
presentations of the erasures.

**What it defines.**
- *Positions under a filter* (`filterPos`, `filterIdx`): the bijection between the positions of a
  list that a predicate keeps and the positions of the filtered list.
- *R00's erasure, star by star* (`keepB`, `starList`, `erasePlain_eq_listStar`): a star's erasure is
  its list of rays with the plain ones filtered out.
- *The position maps of a presentation of erasures* (`erasedPosMap`, `erasedPosInv`): from a star's
  kept positions to its erasure's, through the presentation's ray bijection, and back to the kept
  positions of the matched star.
- *The erasure correspondence* (`ErasureStar`, `ErasurePort`, `erasureCorrespondence`): RIT's data
  for two pairs whose members' erasures are presented by `eM` and whose tests' are presented by
  `eT`, side by side (`pairSide`, `pairIndex`, `pairSideEquiv`).

**What it proves.**
- *Renamings are invisible*: to unification apart (`unifiable_rename_iff`), to `D_c`
  (`dualC_rename_iff`), and to typing, under the renamed sort context (`RayTyped.rename`), whose
  sorts the renamed ray reads back (`RayTyped.ctx_rename`, through `InTWith.subst_inv`).
- *A presentation of erasures matches each ray that is not plain with its renaming*
  (`erasedPosMap_spec`, `erasedPosInv_spec`).
- *One side's splits are kept*: alternatives (`isAlternative_iff_of_erasure`), guards
  (`guardAt_back`) and profiles (`evenProfiles_of_erasure`, through `evenProfiles_of_maps`), so
  well-shaped splits (`splitsWellShaped_of_erasure`); and finite support
  (`supportBelow_of_erasure`).
- *Ground port relations move across the renaming* (`starGround_transfer`, `side_ground_forth`,
  `side_ground_back`): a sorted ground instance of a star gives one of the matched star that grounds
  each matched ray alike.
- *The erasure correspondence is a relational correspondence* (`erasureCorrespondence`): partners
  (`ErasurePort.partnerC_iff`, `ErasurePort.hasPartner_iff`), ground port relations
  (`ErasureStar.ground_forth`, `ErasureStar.ground_back`) and labels (`ErasureStar.vertexLabel`,
  `ErasureStar.endLabel`) correspond. So H3_c transfers (`h3c_of_erasure`, the skeleton clauses
  through `RelationalCorrespondence.h3c`), the pair stays in `𝒰_c` (`pairUniverseCore_of_erasure`),
  and the verdict is kept (`psh_of_erasure`, `psh_iff_of_erasedEquivalent`).
- *Corollary (b), `~E ⇒ ≃_c` between typed constellations* (`equivC_of_erasedEquivalent`): two
  typed constellations with presentation-equivalent erasures pass the same interface tests.
- *Typing is kept along `~ps`* (`typed_of_plainSiteEquivalent`): `~ps` renames a star's variables
  and may move a plain ray `ℓ(u)` to another site, `ℓ'(u)`, whose colour is no generated
  constructor (`not_isGenSymbol_colour`). So *corollary (d), `~ps` invariance*, needs only the first
  constellation typed (`psh_iff_of_plainSiteEquivalent`, `equivC_of_plainSiteEquivalent`).

**Choices made here.**
- *Ports are the rays that are not plain.* Under `D_c` a partner's ray is a site ray, and plain rays
  are not (`LocalisedStellar.siteRay_not_plain`), so plain rays have no partner and need no match.
  `~E` forgets exactly them.
- *`~E` is read through presentations of the erasures*
  (`LocalisedStellar.erasedEquivalent_iff_presentationEquivalent`), each star's rays by position.
- *The two sides are presented separately*: the member's erasures by `eM`, the test's by `eT`, so
  each star keeps its side (`ErasureStar.sideOf_eq`).
- *Repair 6 is taken in its typed form.* VH gives two forms: "holds between typed constellations, or
  with plain rays exempt from sorting". The second changes the typing (B3), so it is not taken here.
  Both constellations of (b) are typed: `~E` does not constrain plain rays, and a plain ray holding
  a variable of a case sort makes a star untyped (VH report l. 31, row 7b, and l. 235, t7 (c1)).

**Source contract.** The regime's sources, on the evidence branch `research/c3-judgment-evidence`
at 934b2761, cited by the plan's labels (§0), and the #58 records by comment id.
- VH's repair 6 (VH report l. 281): "≃_c ⊇ ~E: holds between typed constellations, or with plain
  rays exempt from sorting"; the plain-ray gap (l. 31, row 7b; ll. 234–235).
- The plan's corollaries (§0 Finding 3: "~E ⇒ ≃_c between typed constellations (VH's repair 6,
  l. 281)"; §3: "F2, RIT, with its corollaries: ~E ⇒ ≃_c for typed constellations; ~ps
  invariance; …").
- R00's `~E` and `~ps` (`LocalisedStellar.ErasedEquivalent`, `LocalisedStellar.PlainSiteEquivalent`,
  `LocalisedStellar.ErasedEquivalent.of_plainSite`).

**What is not claimed.** `~E ⇒ ≃_c` with plain rays exempt from sorting, the other form of repair 6.
The converse, `≃_c ⇒ ~E`, which fails: `id_U ≃_c const û`, which are not `~E` (VH report l. 20,
(J-H3c)). Anything needing the sequent interpretation (`interpDualC`, B18).

**Choice.** R00's erasure decides by excluded middle whether a ray is plain
(`LocalisedStellar.erasePlain`, `LocalisedStellar.forgetSite`), so every declaration here that
mentions `erasePlain`, `ErasedEquivalent` or `PlainSiteEquivalent` depends on `Classical.choice`,
`keepB` included. Besides, `psh_of_erasure` goes through `RelationalCorrespondence.psh_of`
(`SortOracle.classical`), `h3c_of_erasure` through `RelationalCorrespondence.h3c`
(`exists_skelOf`), and `ErasureStar.endLabel` decides by excluded middle whether a star is an
alternative. The lemmas on positions, renamings, sides and typing that do not mention the erasure
are choice-free.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Positions under a filter -/

section Filter

variable {α : Type} (P : α → Bool)

/-- **The position in `l` of the `i`-th element of `l.filter P`** (support; ledger S0.psh). -/
def filterPos : List α → Nat → Nat
  | [], _ => 0
  | a :: l, 0 => if P a then 0 else filterPos l 0 + 1
  | a :: l, i + 1 => if P a then filterPos l i + 1 else filterPos l (i + 1) + 1

/-- **The index in `l.filter P` of the element at position `p` of `l`** (support; ledger S0.psh):
the number of elements before it that satisfy `P`. -/
def filterIdx : List α → Nat → Nat
  | [], _ => 0
  | _ :: _, 0 => 0
  | a :: l, p + 1 => (if P a then 1 else 0) + filterIdx l p

variable {P}

theorem filterPos_cons_false {a : α} {l : List α} (h : P a = false) (i : Nat) :
    filterPos P (a :: l) i = filterPos P l i + 1 := by
  cases i <;> simp [filterPos, h]

theorem filterPos_spec : ∀ (l : List α) (i : Nat), i < (l.filter P).length →
    l[filterPos P l i]? = (l.filter P)[i]?
  | [], _, h => by simp at h
  | a :: l, i, h => by
      cases ha : P a
      · rw [List.filter_cons, ite_eq_right (by simp [ha])] at h ⊢
        rw [filterPos_cons_false ha]
        exact filterPos_spec l i h
      · rw [List.filter_cons, ite_eq_left ha] at h ⊢
        cases i with
        | zero => simp [filterPos, ha]
        | succ i =>
            simp only [filterPos, ha, ↓reduceIte, List.getElem?_cons_succ]
            exact filterPos_spec l i (by simpa using h)

theorem filterIdx_spec : ∀ (l : List α) (p : Nat) (a : α), l[p]? = some a → P a = true →
    filterIdx P l p < (l.filter P).length ∧ (l.filter P)[filterIdx P l p]? = some a
  | [], _, _, h, _ => by simp at h
  | b :: l, 0, a, h, ha => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [filterIdx, ha]
  | b :: l, p + 1, a, h, ha => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨h₁, h₂⟩ := filterIdx_spec l p a h ha
      cases hb : P b
      · simp only [filterIdx, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
          List.filter_cons]
        exact ⟨h₁, h₂⟩
      · simp only [filterIdx, hb, ↓reduceIte, List.filter_cons, List.length_cons]
        refine ⟨by omega, ?_⟩
        rw [Nat.add_comm, List.getElem?_cons_succ]
        exact h₂

theorem filterPos_filterIdx : ∀ (l : List α) (p : Nat) (a : α), l[p]? = some a → P a = true →
    filterPos P l (filterIdx P l p) = p
  | [], _, _, h, _ => by simp at h
  | b :: l, 0, a, h, ha => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [filterIdx, filterPos, ha]
  | b :: l, p + 1, a, h, ha => by
      simp only [List.getElem?_cons_succ] at h
      have ih := filterPos_filterIdx l p a h ha
      cases hb : P b
      · simp only [filterIdx, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        rw [filterPos_cons_false hb, ih]
      · simp only [filterIdx, hb, ↓reduceIte]
        rw [Nat.add_comm]
        simp only [filterPos, hb, ↓reduceIte]
        rw [ih]

theorem filterIdx_filterPos : ∀ (l : List α) (i : Nat), i < (l.filter P).length →
    filterIdx P l (filterPos P l i) = i
  | [], _, h => by simp at h
  | b :: l, i, h => by
      cases hb : P b
      · rw [List.filter_cons, ite_eq_right (by simp [hb])] at h
        rw [filterPos_cons_false hb]
        simp only [filterIdx, hb, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact filterIdx_filterPos l i h
      · rw [List.filter_cons, ite_eq_left hb] at h
        cases i with
        | zero => simp [filterPos, filterIdx, hb]
        | succ i =>
            simp only [filterPos, hb, ↓reduceIte, filterIdx]
            rw [filterIdx_filterPos l i (by simpa using h), Nat.add_comm]

end Filter

/-! ## The erasure of plain rays, by lists -/

section Erasure

open Classical in
/-- **The erasure's predicate** (support; ledger S0.interface): a ray is kept iff it is not plain,
decided classically as R00's `keepRays` decides it. -/
noncomputable def keepB (t : Term signature) : Bool := decide (¬ PlainTerm t)

open Classical in
theorem keepB_eq_true {t : Term signature} : keepB t = true ↔ ¬ PlainTerm t := by
  unfold keepB
  exact decide_eq_true_iff

/-- **The rays of a star, as a list** (support; ledger S0.psh); `[]` where there is no star. -/
def starList (X : RawConstellation signature) (k : Nat) : List (Term signature) :=
  match X k with
  | some s => List.ofFn s.2
  | none => []

theorem rayRef_eq_starList (X : RawConstellation signature) (k p : Nat) :
    X.rayRef k p = (starList X k)[p]? := by
  unfold starList RawConstellation.rayRef
  cases X k with
  | none => simp
  | some s => rw [List.getElem?_ofFn]

/-- **A star's erasure is its list of rays, filtered** (support; ledger S0.interface). -/
theorem erasePlain_eq_listStar {X : RawConstellation signature} {k : Nat}
    {s : RawStar signature} (h : X k = some s) :
    LocalisedStellar.erasePlain X k = some (listStar ((starList X k).filter keepB)) := by
  show LocalisedStellar.keepRays (fun t => ¬ PlainTerm t) X k = _
  rw [LocalisedStellar.keepRays_eq h]
  unfold starList
  rw [h]
  congr 2
  exact List.filter_congr fun t _ => decide_eq_decide.mpr Iff.rfl

theorem erasePlain_isSome {X : RawConstellation signature} {k : Nat} :
    (LocalisedStellar.erasePlain X k).isSome = (X k).isSome :=
  LocalisedStellar.keepRays_isSome _ X k

/-- **The rays of a star's erasure** (support; ledger S0.interface): the kept rays, in order. -/
theorem rayRef_erasePlain_eq {X : RawConstellation signature} {k : Nat} (hk : (X k).isSome)
    (i : Nat) :
    (LocalisedStellar.erasePlain X).rayRef k i = ((starList X k).filter keepB)[i]? := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  exact LocalisedStellar.rayRef_of_listStar (erasePlain_eq_listStar hs) i

/-- **The star at an occurrence, by reference** (support; ledger S0.psh). -/
theorem rayRef_starAt (X : RawConstellation signature) (o : X.Occurrence) (i : Fin (X.starAt o).1) :
    X.rayRef o.val i.val = some ((X.starAt o).2 i) := by
  have hs : X o.val = some (X.starAt o) := (Option.some_get o.property).symm
  rw [LocalisedStellar.rayRef_of_some hs, dite_eq_left i.isLt]

/-- **The length of a star's erasure** (support; ledger S0.interface). -/
theorem starAt_erasePlain_length {X : RawConstellation signature}
    (o : (LocalisedStellar.erasePlain X).Occurrence) :
    ((LocalisedStellar.erasePlain X).starAt o).1 = ((starList X o.val).filter keepB).length := by
  have hk : (X o.val).isSome := erasePlain_isSome.symm.trans o.property
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  have e := erasePlain_eq_listStar hs
  have : (LocalisedStellar.erasePlain X).starAt o = listStar ((starList X o.val).filter keepB) :=
    Option.some.inj ((Option.some_get o.property).trans e)
  rw [this]
  rfl

end Erasure

/-! ## Renaming -/

section Renaming

theorem rename_siteRay (ν : Nat → Nat) (b : Bool) (ℓ : StableSite) (t : Term signature) :
    Term.rename ν (LocalisedStellar.siteRay b ℓ t) =
      LocalisedStellar.siteRay b ℓ (Term.rename ν t) :=
  rfl

theorem rename_symm_rename (ν : VariablePermutation) (t : Term signature) :
    Term.rename ν.backward (Term.rename ν.forward t) = t := by
  rw [Term.rename_comp]
  have : (ν.backward ∘ ν.forward) = id := funext ν.leftInv
  rw [this, Term.rename_id]

theorem rename_rename_symm (ν : VariablePermutation) (t : Term signature) :
    Term.rename ν.forward (Term.rename ν.backward t) = t :=
  rename_symm_rename ν.symm t

/-- **Unification apart does not see renamings** (support; ledger S0.duality). -/
theorem unifiable_rename_iff (ν₁ ν₂ : VariablePermutation) (t u : Term signature) :
    LocalisedStellar.Unifiable (Term.rename ν₁.forward t) (Term.rename ν₂.forward u) ↔
      LocalisedStellar.Unifiable t u := by
  constructor
  · rintro ⟨α, β, e⟩
    rw [Term.subst_rename, Term.subst_rename] at e
    exact ⟨_, _, e⟩
  · rintro ⟨α, β, e⟩
    refine ⟨fun x => α (ν₁.backward x), fun x => β (ν₂.backward x), ?_⟩
    rw [Term.subst_rename, Term.subst_rename]
    simp only [ν₁.leftInv, ν₂.leftInv]
    exact e

/-- **Typed duality does not see renamings** (support; ledger S0.duality): renaming each ray's
variables keeps its partners. -/
theorem dualC_rename_iff {L : Location S} (ν₁ ν₂ : VariablePermutation) (r z : Term signature) :
    DualC L (Term.rename ν₁.forward r) (Term.rename ν₂.forward z) ↔ DualC L r z := by
  have key : ∀ (ν₁ ν₂ : VariablePermutation) (r z : Term signature), DualC L r z →
      DualC L (Term.rename ν₁.forward r) (Term.rename ν₂.forward z) := by
    rintro ν₁ ν₂ r z ⟨b, ℓ, t, u, rfl, rfl, ht, hu, hc⟩
    exact ⟨b, ℓ, _, _, rename_siteRay _ _ _ _, rename_siteRay _ _ _ _,
      (LocalisedStellar.plainTerm_rename_iff _ _).mpr ht,
      (LocalisedStellar.plainTerm_rename_iff _ _).mpr hu,
      hc.imp id (unifiable_rename_iff ν₁ ν₂ t u).mpr⟩
  refine ⟨fun h => ?_, key ν₁ ν₂ r z⟩
  have := key ν₁.symm ν₂.symm _ _ h
  rwa [show (ν₁.symm).forward = ν₁.backward from rfl, show (ν₂.symm).forward = ν₂.backward from rfl,
    rename_symm_rename, rename_symm_rename] at this

/-- **The variables of a renamed term** (support; ledger S0.sorts). -/
theorem exists_of_hasVar_rename {ν : Nat → Nat} {t : Term signature} {z : Nat}
    (h : (Term.rename ν t).HasVar z) : ∃ y, t.HasVar y ∧ ν y = z := by
  rw [Term.rename_eq_subst] at h
  obtain ⟨y, hy, hz⟩ := exists_hasVar_of_hasVar_subst h
  exact ⟨y, hy, hz⟩

/-- **A renamed typed ray is typed, under the renamed context** (support; ledger S0.universe). -/
theorem RayTyped.rename {L : Location S} {Γ : SortCtx S} {r : Term signature}
    (h : RayTyped S L Γ r) (ν : VariablePermutation) :
    RayTyped S L (fun z => Γ (ν.backward z)) (Term.rename ν.forward r) := by
  have hR : ∀ {t : Term signature}, R00Payload S Γ t →
      R00Payload S (fun z => Γ (ν.backward z)) (Term.rename ν.forward t) := by
    intro t ht
    refine ⟨(LocalisedStellar.plainTerm_rename_iff _ _).mpr ht.1, fun z hz => ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := exists_of_hasVar_rename hz
      show Γ (ν.backward (ν.forward y)) = none
      rw [ν.leftInv]
      exact ht.2.1 y hy
    · rw [Term.rename_eq_subst]
      exact noGenCtor_subst ht.2.2 fun _ _ => trivial
  rcases h with ⟨b, ℓ, t, rfl, hℓ, ⟨τ, hτ, ht⟩ | ⟨hτ, ht⟩⟩ | hpad
  · refine .inl ⟨b, ℓ, _, rename_siteRay _ _ _ _, hℓ, .inl ⟨τ, hτ, ?_⟩⟩
    rw [Term.rename_eq_subst]
    refine ht.subst fun x s hx => .var ⟨?_, hx.2⟩
    show Γ (ν.backward (ν.forward x)) = some s
    rw [ν.leftInv]
    exact hx.1
  · exact .inl ⟨b, ℓ, _, rename_siteRay _ _ _ _, hℓ, .inr ⟨hτ, hR ht⟩⟩
  · exact .inr (hR hpad)

/-- **Sorts are kept by a renaming** (support; ledger S0.universe): a typed ray and its renaming,
typed under any context, give a variable and its image one sort. -/
theorem RayTyped.ctx_rename {L : Location S} {Γ Γ' : SortCtx S} {r : Term signature}
    (h : RayTyped S L Γ r) (ν : VariablePermutation)
    (h' : RayTyped S L Γ' (Term.rename ν.forward r)) {y : Nat} (hy : r.HasVar y) :
    Γ' (ν.forward y) = Γ y := by
  have := RayTyped.ctx_eq (h.rename ν) h' (Term.HasVar.rename _ hy)
  rw [← this]
  show Γ (ν.backward (ν.forward y)) = Γ y
  rw [ν.leftInv]

/-- **A non-plain ray of a typed constellation is a site ray** (support; ledger S0.universe). -/
theorem Typed.siteRay_of_not_plain {L : Location S} {X : RawConstellation signature}
    (h : Typed S L X) {k p : Nat} {r : Term signature} (hr : X.rayRef k p = some r)
    (hn : ¬ PlainTerm r) : ∃ b ℓ t, r = LocalisedStellar.siteRay b ℓ t := by
  obtain ⟨rr, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef hr
  obtain ⟨Γ, hΓ⟩ := h _ ⟨rr.count, rr.star⟩ rr.found
  rcases hΓ rr.index with ⟨b, ℓ, t, he, -⟩ | hpad
  · exact ⟨b, ℓ, t, he⟩
  · exact absurd hpad.1 hn

end Renaming

/-! ## The position maps of a presentation of erasures -/

section Positions

variable {A A' : RawConstellation signature}

/-- **A bijection of `Fin`s, read on `Nat`** (support; ledger S0.psh). -/
def finFwd {n m : Nat} (g : IndexBijection (Fin n) (Fin m)) (i : Nat) : Nat :=
  if h : i < n then (g.forward ⟨i, h⟩).val else 0

theorem finFwd_of_lt {n m : Nat} (g : IndexBijection (Fin n) (Fin m)) (i : Fin n) :
    finFwd g i.val = (g.forward i).val := by
  unfold finFwd
  rw [dite_eq_left i.isLt]

theorem finFwd_symm {n m : Nat} (g : IndexBijection (Fin n) (Fin m)) (i : Fin n) :
    finFwd g.symm (g.forward i).val = i.val := by
  rw [finFwd_of_lt]
  show (g.backward (g.forward i)).val = i.val
  rw [g.leftInv]

theorem finFwd_symm' {n m : Nat} (g : IndexBijection (Fin n) (Fin m)) (j : Fin m) :
    finFwd g (g.backward j).val = j.val := by
  rw [finFwd_of_lt, g.rightInv]

/-- **Where a kept ray goes** (support; ledger S0.interface): the position in `A'`'s star of the ray
that the presentation `e` of the erasures matches with the ray at `p` of `A`'s star `o`. -/
noncomputable def erasedPosMap
    (e : RawConstellation.PresentationEquiv (LocalisedStellar.erasePlain A)
      (LocalisedStellar.erasePlain A'))
    (o : (LocalisedStellar.erasePlain A).Occurrence) (p : Nat) : Nat :=
  filterPos keepB (starList A' (e.occurrence.forward o).val)
    (finFwd (e.star o).rays (filterIdx keepB (starList A o.val) p))

/-- **Where a kept ray comes from** (support; ledger S0.interface): the inverse of
`erasedPosMap`. -/
noncomputable def erasedPosInv
    (e : RawConstellation.PresentationEquiv (LocalisedStellar.erasePlain A)
      (LocalisedStellar.erasePlain A'))
    (o : (LocalisedStellar.erasePlain A).Occurrence) (p' : Nat) : Nat :=
  filterPos keepB (starList A o.val)
    (finFwd (e.star o).rays.symm (filterIdx keepB (starList A' (e.occurrence.forward o).val) p'))

theorem occurs_of_erasePlain {X : RawConstellation signature}
    (o : (LocalisedStellar.erasePlain X).Occurrence) : (X o.val).isSome :=
  erasePlain_isSome.symm.trans o.property

/-- **The kept ray at an index of the erasure** (support; ledger S0.interface). -/
theorem starAt_erasePlain_ray {X : RawConstellation signature}
    (o : (LocalisedStellar.erasePlain X).Occurrence)
    (i : Fin ((LocalisedStellar.erasePlain X).starAt o).1) :
    ((starList X o.val).filter keepB)[i.val]? =
      some (((LocalisedStellar.erasePlain X).starAt o).2 i) := by
  rw [← rayRef_erasePlain_eq (occurs_of_erasePlain o)]
  exact rayRef_starAt _ o i

/-- **A kept ray goes to its renaming** (support; ledger S0.interface; VH report l. 281, repair 6):
the ray at `p` of `A`'s star, not plain, is matched with its renaming by the presentation's
permutation, at `erasedPosMap`, from where `erasedPosInv` comes back. -/
theorem erasedPosMap_spec
    (e : RawConstellation.PresentationEquiv (LocalisedStellar.erasePlain A)
      (LocalisedStellar.erasePlain A'))
    (o : (LocalisedStellar.erasePlain A).Occurrence) {p : Nat} {r : Term signature}
    (hr : A.rayRef o.val p = some r) (hn : ¬ PlainTerm r) :
    A'.rayRef (e.occurrence.forward o).val (erasedPosMap e o p) =
        some (Term.rename (e.star o).permutation.forward r) ∧
      erasedPosInv e o (erasedPosMap e o p) = p := by
  rw [rayRef_eq_starList] at hr
  have hkeep : keepB r = true := keepB_eq_true.mpr hn
  obtain ⟨hi, hfi⟩ := filterIdx_spec _ p r hr hkeep
  have hn₁ := starAt_erasePlain_length o
  have hi' : filterIdx keepB (starList A o.val) p <
      ((LocalisedStellar.erasePlain A).starAt o).1 := by omega
  have h₁ := starAt_erasePlain_ray o ⟨_, hi'⟩
  rw [hfi] at h₁
  have hmap := (e.star o).maps ⟨_, hi'⟩
  rw [← Option.some.inj h₁] at hmap
  have h₂ := starAt_erasePlain_ray (e.occurrence.forward o) ((e.star o).rays.forward ⟨_, hi'⟩)
  rw [← hmap] at h₂
  have hn₂ := starAt_erasePlain_length (e.occurrence.forward o)
  have hj : ((e.star o).rays.forward ⟨_, hi'⟩).val <
      ((starList A' (e.occurrence.forward o).val).filter keepB).length := by
    have := ((e.star o).rays.forward ⟨_, hi'⟩).isLt
    omega
  have hfw := finFwd_of_lt (e.star o).rays ⟨_, hi'⟩
  refine ⟨?_, ?_⟩
  · unfold erasedPosMap
    rw [hfw, rayRef_eq_starList, filterPos_spec _ _ hj]
    exact h₂
  · unfold erasedPosInv erasedPosMap
    rw [hfw, filterIdx_filterPos _ _ hj, finFwd_symm]
    exact filterPos_filterIdx _ p r hr hkeep

/-- **A kept ray of `A'` comes from one of `A`** (support; ledger S0.interface): the ray at `p'` of
`A'`'s star, not plain, is the renaming of the ray at `erasedPosInv` of `A`'s star, and
`erasedPosMap` goes back. -/
theorem erasedPosInv_spec
    (e : RawConstellation.PresentationEquiv (LocalisedStellar.erasePlain A)
      (LocalisedStellar.erasePlain A'))
    (o : (LocalisedStellar.erasePlain A).Occurrence) {p' : Nat} {r' : Term signature}
    (hr' : A'.rayRef (e.occurrence.forward o).val p' = some r') (hn : ¬ PlainTerm r') :
    ∃ r, A.rayRef o.val (erasedPosInv e o p') = some r ∧
      r' = Term.rename (e.star o).permutation.forward r ∧
        erasedPosMap e o (erasedPosInv e o p') = p' := by
  rw [rayRef_eq_starList] at hr'
  have hkeep : keepB r' = true := keepB_eq_true.mpr hn
  obtain ⟨hi, hfi⟩ := filterIdx_spec _ p' r' hr' hkeep
  have hn₂ := starAt_erasePlain_length (e.occurrence.forward o)
  have hi' : filterIdx keepB (starList A' (e.occurrence.forward o).val) p' <
      ((LocalisedStellar.erasePlain A').starAt (e.occurrence.forward o)).1 := by omega
  have h₁ := starAt_erasePlain_ray (e.occurrence.forward o) ⟨_, hi'⟩
  rw [hfi] at h₁
  have hm := (e.star o).rays.rightInv ⟨_, hi'⟩
  have hmap := (e.star o).maps ((e.star o).rays.backward ⟨_, hi'⟩)
  rw [hm, ← Option.some.inj h₁] at hmap
  have h₂ := starAt_erasePlain_ray o ((e.star o).rays.backward ⟨_, hi'⟩)
  have hn₁ := starAt_erasePlain_length o
  have hmlt : ((e.star o).rays.backward ⟨_, hi'⟩).val <
      ((starList A o.val).filter keepB).length := by
    have := ((e.star o).rays.backward ⟨_, hi'⟩).isLt
    omega
  have hbw : finFwd (e.star o).rays.symm
      (filterIdx keepB (starList A' (e.occurrence.forward o).val) p') =
        ((e.star o).rays.backward ⟨_, hi'⟩).val :=
    finFwd_of_lt (e.star o).rays.symm ⟨_, hi'⟩
  refine ⟨((LocalisedStellar.erasePlain A).starAt o).2 ((e.star o).rays.backward ⟨_, hi'⟩), ?_,
    hmap.symm, ?_⟩
  · unfold erasedPosInv
    rw [hbw, rayRef_eq_starList, filterPos_spec _ _ hmlt]
    exact h₂
  · unfold erasedPosMap erasedPosInv
    rw [hbw, filterIdx_filterPos _ _ hmlt, finFwd_symm']
    exact filterPos_filterIdx _ p' r' hr' hkeep

end Positions

/-! ## Ground instances across a renaming -/

section GroundRename

variable {L : Location S}

/-- **A sorted variable's ray is not plain** (support; ledger S0.universe). -/
theorem not_plain_of_sorted {Γ : SortCtx S} {r : Term signature} (h : RayTyped S L Γ r) {y : Nat}
    (hy : r.HasVar y) {τ : CaseSort S.Base} (hτ : Γ y = some τ) : ¬ PlainTerm r := by
  rcases h with ⟨b, ℓ, t, rfl, -⟩ | hpad
  · exact LocalisedStellar.siteRay_not_plain
  · rw [hpad.2.1 y hy] at hτ
    cases hτ

/-- **Sorted ground instances move across a renaming of the kept rays** (support; ledger S0.pres;
VH report l. 281, repair 6). Let the kept rays of a star `s` of `X` and of a star `s'` of `X'`
correspond through `F` and `G`, those of `s'` being the renamings by `ν` of those of `s`. Then every
sorted ground instance `ζ` of `s` has one `ζ'` of `s'` that gives each kept ray's renaming the
ground ray `ζ` gives it. `s'`'s pads may differ from `s`'s: their variables are R00 ones, grounded
apart. -/
theorem starGround_transfer {X X' : RawConstellation signature} {k k' : Nat}
    {s s' : RawStar signature} (hs : X k = some s) (hs' : X' k' = some s')
    (ht' : StarTyped S L s') (ν : VariablePermutation) (F G : Nat → Nat)
    (hF : ∀ p r, X.rayRef k p = some r → ¬ PlainTerm r →
      X'.rayRef k' (F p) = some (Term.rename ν.forward r))
    (hG : ∀ p' r', X'.rayRef k' p' = some r' → ¬ PlainTerm r' →
      ∃ r, X.rayRef k (G p') = some r ∧ r' = Term.rename ν.forward r)
    {ζ : Nat → Term signature} (hζ : StarGround L s ζ) :
    ∃ ζ', StarGround L s' ζ' ∧ ∀ p r, X.rayRef k p = some r → ¬ PlainTerm r →
      Term.subst ζ' (Term.underlying (Term.rename ν.forward r)) =
        Term.subst ζ (Term.underlying r) := by
  obtain ⟨Γ, hΓ, hcl, hr00⟩ := hζ
  obtain ⟨Γ₁, hΓ₁⟩ := ht'
  have rayOf : ∀ {p r}, X.rayRef k p = some r → ∃ i, s.2 i = r := fun hr => by
    rw [rayRef_eq_rayAt hs] at hr
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt hr
    exact ⟨i, hi⟩
  have rayOf' : ∀ {p' r'}, X'.rayRef k' p' = some r' → ∃ i, s'.2 i = r' := fun hr => by
    rw [rayRef_eq_rayAt hs'] at hr
    obtain ⟨i, hi, -⟩ := exists_of_starRayAt hr
    exact ⟨i, hi⟩
  let img := (starVars s).map ν.forward
  let ζ' : Nat → Term signature := fun z =>
    if z ∈ img then ζ (ν.backward z) else branchTerm .left
  have hζ' : ∀ y, y ∈ starVars s → ζ' (ν.forward y) = ζ y := fun y hy => by
    show (if ν.forward y ∈ img then ζ (ν.backward (ν.forward y)) else branchTerm .left) = ζ y
    rw [ite_eq_left (List.mem_map_of_mem hy), ν.leftInv]
  -- a kept ray's renaming is a ray of `s'`, typed under `Γ₁`
  have renTyped : ∀ {p r}, X.rayRef k p = some r → ¬ PlainTerm r →
      RayTyped S L Γ₁ (Term.rename ν.forward r) := fun hr hn => by
    obtain ⟨i', hi'⟩ := rayOf' (hF _ _ hr hn)
    rw [← hi']
    exact hΓ₁ i'
  refine ⟨ζ', ⟨restrictCtx Γ₁ s', RayTyped.restrictCtx hΓ₁, fun z τ hz => ?_, fun z hz => ?_⟩, ?_⟩
  · unfold restrictCtx at hz
    split at hz
    · rename_i hmem
      obtain ⟨i', hi'⟩ := mem_starVars.mp hmem
      have hn' := not_plain_of_sorted (hΓ₁ i') hi' hz
      obtain ⟨r, hr, hrr⟩ := hG _ _ (by rw [rayRef_eq_rayAt hs']; exact starRayAt_val s' i') hn'
      rw [hrr] at hi' hn'
      obtain ⟨y, hy, rfl⟩ := exists_of_hasVar_rename hi'
      obtain ⟨i, hi⟩ := rayOf hr
      have hys : y ∈ starVars s := mem_starVars.mpr ⟨i, by rw [hi]; exact hy⟩
      rw [hζ' y hys]
      have hn : ¬ PlainTerm r := fun h => hn' ((LocalisedStellar.plainTerm_rename_iff _ _).mpr h)
      have hsort := RayTyped.ctx_rename (by rw [← hi]; exact hΓ i) ν (renTyped hr hn) hy
      rw [hz] at hsort
      exact hcl y τ hsort.symm
    · cases hz
  · by_cases himg : z ∈ img
    · obtain ⟨y, hys, rfl⟩ := List.mem_map.mp himg
      rw [hζ' y hys]
      have hy : Γ y = none := by
        cases hτ : Γ y with
        | none => rfl
        | some τ =>
            exfalso
            obtain ⟨i, hi⟩ := mem_starVars.mp hys
            have hn := not_plain_of_sorted (hΓ i) hi hτ
            have hr : X.rayRef k i.val = some (s.2 i) := by
              rw [rayRef_eq_rayAt hs]
              exact starRayAt_val s i
            have hsort := RayTyped.ctx_rename (hΓ i) ν (renTyped hr hn) hi
            obtain ⟨i', hi'⟩ := rayOf' (hF _ _ hr hn)
            have hmem : ν.forward y ∈ starVars s' :=
              mem_starVars.mpr ⟨i', by rw [hi']; exact Term.HasVar.rename _ hi⟩
            unfold restrictCtx at hz
            rw [ite_eq_left hmem, hsort, hτ] at hz
            cases hz
      obtain ⟨hg, hR⟩ := hr00 y hy
      exact ⟨hg, hR.1, fun w hw => absurd hw (Term.ground_iff_forall_not_hasVar.mp hg w), hR.2.2⟩
    · have e : ζ' z = branchTerm .left := ite_eq_right himg
      rw [e]
      exact ⟨ground_branchTerm _, plainTerm_branchTerm _, fun w hw =>
        absurd hw (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _) w),
        noGenCtor_branchTerm _⟩
  · intro p r hr _
    obtain ⟨i, hi⟩ := rayOf hr
    rw [Term.rename_eq_subst, underlying_subst, SourceDualDescent.subst_subst]
    refine Term.subst_congr_hasVar _ _ fun y hy => ?_
    have hys : y ∈ starVars s :=
      mem_starVars.mpr ⟨i, by rw [hi]; exact Term.HasVar.of_underlying hy⟩
    exact hζ' y hys

/-- **Even profiles from maps of the site rays** (support; ledger S0.H3c): if `F` sends each site
ray of `s` to its renaming in `s'` and `G` comes back, and conversely, the two stars have the same
multiset of signed sites. -/
theorem evenProfiles_of_maps {s s' : RawStar signature} (F G : Nat → Nat) (ν : VariablePermutation)
    (hF : ∀ p r, starRayAt s p = some r → (∃ b ℓ t, r = LocalisedStellar.siteRay b ℓ t) →
      starRayAt s' (F p) = some (Term.rename ν.forward r) ∧ G (F p) = p)
    (hG : ∀ p' r', starRayAt s' p' = some r' → (∃ b ℓ t, r' = LocalisedStellar.siteRay b ℓ t) →
      ∃ r, starRayAt s (G p') = some r ∧ r' = Term.rename ν.forward r ∧ F (G p') = p') :
    EvenProfiles s s' := by
  have lt_of_rayAt : ∀ {u : RawStar signature} {p : Nat} {r : Term signature},
      starRayAt u p = some r → p < u.1 := fun {u p r} h => by
    unfold starRayAt at h
    by_cases hp : p < u.1
    · exact hp
    · rw [dite_eq_right hp] at h
      cases h
  have siteAt : ∀ {u : RawStar signature} {q : Fin u.1}, IsSiteRayPos u q →
      ∃ b ℓ t, u.2 q = LocalisedStellar.siteRay b ℓ t := fun ⟨b, ℓ, t, h⟩ => ⟨b, ℓ, t, h⟩
  have fwd : ∀ q : {p : Fin s.1 // IsSiteRayPos s p}, ∃ h : F q.1.val < s'.1,
      s'.2 ⟨F q.1.val, h⟩ = Term.rename ν.forward (s.2 q.1) ∧ G (F q.1.val) = q.1.val := by
    intro q
    obtain ⟨h₁, h₂⟩ := hF _ _ (starRayAt_val s q.1) (siteAt q.2)
    have hlt := lt_of_rayAt h₁
    refine ⟨hlt, ?_, h₂⟩
    have := starRayAt_val s' ⟨_, hlt⟩
    exact Option.some.inj (this.symm.trans h₁)
  have bwd : ∀ q : {p : Fin s'.1 // IsSiteRayPos s' p}, ∃ h : G q.1.val < s.1,
      s'.2 q.1 = Term.rename ν.forward (s.2 ⟨G q.1.val, h⟩) ∧ F (G q.1.val) = q.1.val := by
    intro q
    obtain ⟨r, h₁, h₂, h₃⟩ := hG _ _ (starRayAt_val s' q.1) (siteAt q.2)
    have hlt := lt_of_rayAt h₁
    refine ⟨hlt, ?_, h₃⟩
    have := starRayAt_val s ⟨_, hlt⟩
    rw [Option.some.inj (this.symm.trans h₁)]
    exact h₂
  have renSite : ∀ (r : Term signature) (b : Bool) (ℓ : StableSite),
      (∃ t, r = LocalisedStellar.siteRay b ℓ t) ↔
        ∃ t, Term.rename ν.forward r = LocalisedStellar.siteRay b ℓ t := by
    intro r b ℓ
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, rename_siteRay _ _ _ _⟩
    · rintro ⟨t, ht⟩
      refine ⟨Term.rename ν.backward t, ?_⟩
      rw [← rename_symm_rename ν r, ht]
      rfl
  refine ⟨⟨fun q => ⟨⟨F q.1.val, (fwd q).1⟩, ?_⟩, fun q => ⟨⟨G q.1.val, (bwd q).1⟩, ?_⟩,
    fun q => ?_, fun q => ?_⟩, fun q b ℓ => ?_⟩
  · obtain ⟨b, ℓ, t, h⟩ := siteAt q.2
    refine ⟨b, ℓ, Term.rename ν.forward t, ?_⟩
    show s'.2 _ = _
    rw [(fwd q).2.1, h]
    rfl
  · obtain ⟨b, ℓ, t, h⟩ := siteAt q.2
    refine ⟨b, ℓ, ?_⟩
    have h' := h
    rw [(bwd q).2.1] at h'
    exact (renSite _ b ℓ).mpr ⟨t, h'⟩
  · apply Subtype.ext
    apply Fin.ext
    exact (fwd q).2.2
  · apply Subtype.ext
    apply Fin.ext
    exact (bwd q).2.2
  · show SiteRayAt s q.1 b ℓ ↔ SiteRayAt s' ⟨F q.1.val, (fwd q).1⟩ b ℓ
    unfold SiteRayAt
    rw [(fwd q).2.1]
    exact renSite _ b ℓ

end GroundRename


/-! ## One side: splits along a presentation of erasures -/

section Side

variable {L : Location S} {A A' : RawConstellation signature}
  (e : RawConstellation.PresentationEquiv (LocalisedStellar.erasePlain A)
    (LocalisedStellar.erasePlain A'))

/-- **An index with a star is an occurrence of the erasure** (support; ledger S0.interface). -/
theorem exists_occ_of_isSome {k : Nat} (h : (A k).isSome) :
    ∃ o : (LocalisedStellar.erasePlain A).Occurrence, o.val = k :=
  ⟨⟨k, erasePlain_isSome.trans h⟩, rfl⟩

/-- **An index of `A'` with a star is the image of an occurrence** (support; ledger
S0.interface). -/
theorem exists_occ_of_isSome' {k' : Nat} (h : (A' k').isSome) :
    ∃ o : (LocalisedStellar.erasePlain A).Occurrence, (e.occurrence.forward o).val = k' :=
  ⟨e.occurrence.backward ⟨k', erasePlain_isSome.trans h⟩, by rw [e.occurrence.rightInv]⟩

theorem occurrence_forward_injective {o₁ o₂ : (LocalisedStellar.erasePlain A).Occurrence}
    (h : (e.occurrence.forward o₁).val = (e.occurrence.forward o₂).val) : o₁ = o₂ := by
  rw [← e.occurrence.leftInv o₁, ← e.occurrence.leftInv o₂, Subtype.ext h]

/-- **The star at an image occurrence** (support; ledger S0.interface). -/
theorem exists_star_forward (o : (LocalisedStellar.erasePlain A).Occurrence) :
    ∃ s', A' (e.occurrence.forward o).val = some s' :=
  Option.isSome_iff_exists.mp (occurs_of_erasePlain (e.occurrence.forward o))

theorem exists_star_occ (o : (LocalisedStellar.erasePlain A).Occurrence) :
    ∃ s, A o.val = some s :=
  Option.isSome_iff_exists.mp (occurs_of_erasePlain o)

/-- **A renamed site ray comes from a site ray** (support; ledger S0.duality). -/
theorem eq_siteRay_of_rename {ν : VariablePermutation} {r t : Term signature} {b : Bool}
    {ℓ : StableSite} (h : Term.rename ν.forward r = LocalisedStellar.siteRay b ℓ t) :
    r = LocalisedStellar.siteRay b ℓ (Term.rename ν.backward t) := by
  rw [← rename_symm_rename ν r, h]
  rfl

/-- **Holding a `+` ray at `d` is kept** (support; ledger S0.H3c). -/
theorem holdsPlusAt_iff_of_erasure (o : (LocalisedStellar.erasePlain A).Occurrence)
    (d : StableSite) :
    HoldsPlusAt A o.val d ↔ HoldsPlusAt A' (e.occurrence.forward o).val d := by
  constructor
  · rintro ⟨p, t, hr⟩
    exact ⟨_, _, (erasedPosMap_spec e o hr LocalisedStellar.siteRay_not_plain).1⟩
  · rintro ⟨p', t', hr'⟩
    obtain ⟨r, hr, he, -⟩ := erasedPosInv_spec e o hr' LocalisedStellar.siteRay_not_plain
    exact ⟨_, _, hr.trans (congrArg some (eq_siteRay_of_rename he.symm))⟩

/-- **Alternatives are kept** (support; ledger S0.H3c): a star is an alternative at `d` iff its
image is. -/
theorem isAlternative_iff_of_erasure (o : (LocalisedStellar.erasePlain A).Occurrence)
    (d : StableSite) :
    IsAlternative L A o.val d ↔ IsAlternative L A' (e.occurrence.forward o).val d := by
  constructor
  · rintro ⟨hc, hh, k₁, hne, hh₁⟩
    obtain ⟨p, t, hr⟩ := hh₁
    obtain ⟨o₁, rfl⟩ := exists_occ_of_isSome (RawConstellation.isSome_of_rayRef hr)
    refine ⟨hc, (holdsPlusAt_iff_of_erasure e o d).mp hh, _, fun h => hne ?_,
      (holdsPlusAt_iff_of_erasure e o₁ d).mp ⟨p, t, hr⟩⟩
    rw [occurrence_forward_injective e h]
  · rintro ⟨hc, hh, k₁', hne, hh₁⟩
    obtain ⟨p', t', hr'⟩ := hh₁
    obtain ⟨o₁, rfl⟩ := exists_occ_of_isSome' e (RawConstellation.isSome_of_rayRef hr')
    refine ⟨hc, (holdsPlusAt_iff_of_erasure e o d).mpr hh, _, fun h => hne ?_,
      (holdsPlusAt_iff_of_erasure e o₁ d).mpr ⟨p', t', hr'⟩⟩
    rw [Subtype.ext h]

/-- **A guard of `A'` comes from a guard of `A`** (support; ledger S0.H3c). -/
theorem guardAt_back (o : (LocalisedStellar.erasePlain A).Occurrence) {d : StableSite} {p' : Nat}
    {g' : Term signature} (h : GuardAt A' (e.occurrence.forward o).val d p' g') :
    GuardAt A o.val d (erasedPosInv e o p') (Term.rename (e.star o).permutation.backward g') ∧
      erasedPosMap e o (erasedPosInv e o p') = p' := by
  obtain ⟨r, hr, he, hp⟩ := erasedPosInv_spec e o h LocalisedStellar.siteRay_not_plain
  exact ⟨hr.trans (congrArg some (eq_siteRay_of_rename he.symm)), hp⟩

/-- **Corresponding stars have even profiles** (support; ledger S0.H3c): their site rays match
through the presentation, at their signs and sites. -/
theorem evenProfiles_of_erasure (o : (LocalisedStellar.erasePlain A).Occurrence)
    {s s' : RawStar signature} (hs : A o.val = some s)
    (hs' : A' (e.occurrence.forward o).val = some s') : EvenProfiles s s' := by
  refine evenProfiles_of_maps (erasedPosMap e o) (erasedPosInv e o) (e.star o).permutation
    (fun p r hr hsite => ?_) (fun p' r' hr' hsite => ?_)
  · obtain ⟨b, ℓ, t, rfl⟩ := hsite
    rw [← rayRef_eq_rayAt hs] at hr
    have h := erasedPosMap_spec e o hr LocalisedStellar.siteRay_not_plain
    rw [rayRef_eq_rayAt hs'] at h
    exact h
  · obtain ⟨b, ℓ, t, rfl⟩ := hsite
    rw [← rayRef_eq_rayAt hs'] at hr'
    obtain ⟨r, h₁, h₂, h₃⟩ := erasedPosInv_spec e o hr' LocalisedStellar.siteRay_not_plain
    rw [rayRef_eq_rayAt hs] at h₁
    exact ⟨r, h₁, h₂, h₃⟩

include e in
/-- **Well-shaped splits are kept** (support; ledger S0.H3c; VH report l. 281, repair 6): along a
presentation of the erasures, guards, alternatives and profiles correspond. -/
theorem splitsWellShaped_of_erasure (h : SplitsWellShaped L A) : SplitsWellShaped L A' := by
  have pull : ∀ {k' d}, IsAlternative L A' k' d → ∃ o : (LocalisedStellar.erasePlain A).Occurrence,
      (e.occurrence.forward o).val = k' ∧ IsAlternative L A o.val d := by
    intro k' d ha
    obtain ⟨p', t', hr'⟩ := ha.2.1
    obtain ⟨o, rfl⟩ := exists_occ_of_isSome' e (RawConstellation.isSome_of_rayRef hr')
    exact ⟨o, rfl, (isAlternative_iff_of_erasure e o d).mpr ha⟩
  refine ⟨fun k' d ha p₁ p₂ g₁ g₂ h₁ h₂ => ?_, fun k₁' k₂' d ha₁ ha₂ hne p₁ p₂ g₁ g₂ h₁ h₂ => ?_,
    fun k' d d' ha ha' => ?_, fun k₁' k₂' d s₁' s₂' ha₁ ha₂ hs₁ hs₂ => ?_⟩
  · obtain ⟨o, rfl, ha₀⟩ := pull ha
    obtain ⟨g₁₀, hp₁⟩ := guardAt_back e o h₁
    obtain ⟨g₂₀, hp₂⟩ := guardAt_back e o h₂
    rw [← hp₁, ← hp₂, h.oneGuard _ _ ha₀ _ _ _ _ g₁₀ g₂₀]
  · obtain ⟨o₁, rfl, ha₁₀⟩ := pull ha₁
    obtain ⟨o₂, rfl, ha₂₀⟩ := pull ha₂
    have hne₀ : o₁.val ≠ o₂.val := fun he => hne (by rw [Subtype.ext he])
    have hd := h.disjoint _ _ _ ha₁₀ ha₂₀ hne₀ _ _ _ _ (guardAt_back e o₁ h₁).1
      (guardAt_back e o₂ h₂).1
    exact fun hu => hd ((unifiable_rename_iff (e.star o₁).permutation.symm
      (e.star o₂).permutation.symm g₁ g₂).mpr hu)
  · obtain ⟨o, rfl, ha₀⟩ := pull ha
    exact h.oneSplit _ _ _ ha₀ ((isAlternative_iff_of_erasure e o d').mpr ha')
  · obtain ⟨o₁, rfl, ha₁₀⟩ := pull ha₁
    obtain ⟨o₂, rfl, ha₂₀⟩ := pull ha₂
    obtain ⟨s₁, hs₁₀⟩ := exists_star_occ o₁
    obtain ⟨s₂, hs₂₀⟩ := exists_star_occ o₂
    exact ((evenProfiles_of_erasure e o₁ hs₁₀ hs₁).symm.trans
      (h.even _ _ _ _ _ ha₁₀ ha₂₀ hs₁₀ hs₂₀)).trans (evenProfiles_of_erasure e o₂ hs₂₀ hs₂)

include e in
/-- **Finite support is kept** (support; ledger S0.universe). -/
theorem supportBelow_of_erasure {N : Nat} (h : A.SupportBelow N) : ∃ N', A'.SupportBelow N' := by
  have h₀ : (LocalisedStellar.erasePlain A).SupportBelow N := fun i hi =>
    h i (erasePlain_isSome.symm.trans hi)
  obtain ⟨N', hN'⟩ := RawConstellation.SupportBelow.exists_of_presentationEquiv e h₀
  exact ⟨N', fun i hi => hN' i (erasePlain_isSome.trans hi)⟩

end Side


/-! ## Ground instances along a presentation of erasures -/

section SideGround

variable {L : Location S} {A A' : RawConstellation signature}
  (e : RawConstellation.PresentationEquiv (LocalisedStellar.erasePlain A)
    (LocalisedStellar.erasePlain A'))

theorem rename_symm_forward_rename (ν : VariablePermutation) (r : Term signature) :
    Term.rename ν.symm.forward (Term.rename ν.forward r) = r :=
  rename_symm_rename ν r

/-- **Sorted ground instances move forth along a presentation of erasures** (support; ledger
S0.pres; VH report l. 281, repair 6). -/
theorem side_ground_forth (hA' : Typed S L A') (o : (LocalisedStellar.erasePlain A).Occurrence)
    {s : RawStar signature} (hs : A o.val = some s) {ζ : Nat → Term signature}
    (hζ : StarGround L s ζ) :
    ∃ s' ζ', A' (e.occurrence.forward o).val = some s' ∧ StarGround L s' ζ' ∧
      ∀ p r, A.rayRef o.val p = some r → ¬ PlainTerm r →
        Term.subst ζ' (Term.underlying (Term.rename (e.star o).permutation.forward r)) =
          Term.subst ζ (Term.underlying r) := by
  obtain ⟨s', hs'⟩ := exists_star_forward e o
  obtain ⟨ζ', hζ', heq⟩ := starGround_transfer hs hs' (hA' _ _ hs') (e.star o).permutation
    (erasedPosMap e o) (erasedPosInv e o) (fun _ _ hr hn => (erasedPosMap_spec e o hr hn).1)
    (fun _ _ hr' hn => let ⟨r, h₁, h₂, _⟩ := erasedPosInv_spec e o hr' hn; ⟨r, h₁, h₂⟩) hζ
  exact ⟨s', ζ', hs', hζ', heq⟩

/-- **Sorted ground instances move back along a presentation of erasures** (support; ledger
S0.pres; VH report l. 281, repair 6). -/
theorem side_ground_back (hA : Typed S L A) (o : (LocalisedStellar.erasePlain A).Occurrence)
    {s' : RawStar signature} (hs' : A' (e.occurrence.forward o).val = some s')
    {ζ' : Nat → Term signature} (hζ' : StarGround L s' ζ') :
    ∃ s ζ, A o.val = some s ∧ StarGround L s ζ ∧
      ∀ p r, A.rayRef o.val p = some r → ¬ PlainTerm r →
        Term.subst ζ' (Term.underlying (Term.rename (e.star o).permutation.forward r)) =
          Term.subst ζ (Term.underlying r) := by
  obtain ⟨s, hs⟩ := exists_star_occ o
  obtain ⟨ζ, hζ, heq⟩ := starGround_transfer hs' hs (hA _ _ hs) (e.star o).permutation.symm
    (erasedPosInv e o) (erasedPosMap e o)
    (fun _ _ hr' hn => by
      obtain ⟨r, h₁, h₂, -⟩ := erasedPosInv_spec e o hr' hn
      rw [h₁, h₂, rename_symm_forward_rename])
    (fun _ r hr hn => ⟨_, (erasedPosMap_spec e o hr hn).1,
      (rename_symm_forward_rename _ r).symm⟩) hζ'
  refine ⟨s, ζ, hs, hζ, fun p r hr hn => ?_⟩
  have hn' : ¬ PlainTerm (Term.rename (e.star o).permutation.forward r) := fun h =>
    hn ((LocalisedStellar.plainTerm_rename_iff _ _).mp h)
  have := heq _ _ (erasedPosMap_spec e o hr hn).1 hn'
  rw [rename_symm_forward_rename] at this
  exact this.symm

end SideGround

/-! ## The pair: a relational correspondence from presentations of the erasures -/

section Pair

/-- **The side `b` of a pair** (support; ledger S0.psh): the member for `false`, the test for
`true`. -/
def pairSide (M T : RawConstellation signature) : Bool → RawConstellation signature
  | false => M
  | true => T

/-- **The index in `M ⊎ T` of star `k` of side `b`** (support; ledger S0.psh). -/
def pairIndex (b : Bool) (k : Nat) : Nat := 2 * k + b.toNat

theorem pairUnion_pairIndex (M T : RawConstellation signature) (b : Bool) (k : Nat) :
    pairUnion M T (pairIndex b k) = pairSide M T b k := by
  cases b
  · exact pairUnion_member M T k
  · exact pairUnion_test M T k

theorem rayRef_pairIndex (M T : RawConstellation signature) (b : Bool) (k p : Nat) :
    (pairUnion M T).rayRef (pairIndex b k) p = (pairSide M T b).rayRef k p :=
  rayRef_congr (pairUnion_pairIndex M T b k) p

theorem pairIndex_inj : ∀ {b b' : Bool} {k k' : Nat}, pairIndex b k = pairIndex b' k' →
    b = b' ∧ k = k'
  | false, false, _, _, h => ⟨rfl, by change 2 * _ + 0 = 2 * _ + 0 at h; omega⟩
  | true, true, _, _, h => ⟨rfl, by change 2 * _ + 1 = 2 * _ + 1 at h; omega⟩
  | false, true, _, _, h => absurd h (by change ¬ (2 * _ + 0 = 2 * _ + 1); omega)
  | true, false, _, _, h => absurd h (by change ¬ (2 * _ + 1 = 2 * _ + 0); omega)

theorem exists_pairIndex (x : Nat) : ∃ b k, x = pairIndex b k := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · exact ⟨false, x / 2, by change x = 2 * (x / 2) + 0; omega⟩
  · exact ⟨true, x / 2, by change x = 2 * (x / 2) + 1; omega⟩

theorem sideOf_pairIndex (b : Bool) (k : Nat) : sideOf (pairIndex b k) = b := by
  cases b
  · exact sideOf_member k
  · show ((2 * k + 1) % 2 == 1) = true
    rw [show (2 * k + 1) % 2 = 1 by omega]
    rfl

theorem altIn_pairIndex {L : Location S} {M T : RawConstellation signature} (b : Bool) (k : Nat)
    (d : StableSite) : AltIn L M T (pairIndex b k) d ↔ IsAlternative L (pairSide M T b) k d := by
  cases b
  · exact altIn_member
  · exact altIn_test

theorem typed_pairSide {L : Location S} {M T : RawConstellation signature} (hM : Typed S L M)
    (hT : Typed S L T) : ∀ b, Typed S L (pairSide M T b)
  | false => hM
  | true => hT

/-- **The presentations of the two sides' erasures** (support; ledger S0.interface). -/
def pairSideEquiv {M T M' T' : RawConstellation signature}
    (eM : (LocalisedStellar.erasePlain M).PresentationEquiv (LocalisedStellar.erasePlain M'))
    (eT : (LocalisedStellar.erasePlain T).PresentationEquiv (LocalisedStellar.erasePlain T')) :
    (b : Bool) → (LocalisedStellar.erasePlain (pairSide M T b)).PresentationEquiv
      (LocalisedStellar.erasePlain (pairSide M' T' b))
  | false => eM
  | true => eT

variable {L : Location S} {M T M' T' : RawConstellation signature}
  (eM : (LocalisedStellar.erasePlain M).PresentationEquiv (LocalisedStellar.erasePlain M'))
  (eT : (LocalisedStellar.erasePlain T).PresentationEquiv (LocalisedStellar.erasePlain T'))

/-- **Corresponding stars** (support; ledger S0.psh; VH report l. 281, repair 6): star `x` of
`M ⊎ T` and star `x'` of `M' ⊎ T'` lie on one side and are matched by that side's presentation of
the erasures, through its occurrence bijection. -/
def ErasureStar (x x' : Nat) : Prop :=
  ∃ (b : Bool) (o : (LocalisedStellar.erasePlain (pairSide M T b)).Occurrence),
    x = pairIndex b o.val ∧ x' = pairIndex b ((pairSideEquiv eM eT b).occurrence.forward o).val

/-- **Corresponding rays** (support; ledger S0.psh; VH report l. 281, repair 6), given by
position: the ray at `p` of star `x` is not plain, and `p'` is the position of the ray the
presentation matches with it. -/
def ErasurePort (x x' p p' : Nat) : Prop :=
  ∃ (b : Bool) (o : (LocalisedStellar.erasePlain (pairSide M T b)).Occurrence),
    x = pairIndex b o.val ∧ x' = pairIndex b ((pairSideEquiv eM eT b).occurrence.forward o).val ∧
      p' = erasedPosMap (pairSideEquiv eM eT b) o p ∧
        ∃ r, (pairSide M T b).rayRef o.val p = some r ∧ ¬ PlainTerm r

variable {eM eT}

theorem ErasurePort.star {x x' p p' : Nat} (h : ErasurePort eM eT x x' p p') :
    ErasureStar eM eT x x' :=
  let ⟨b, o, hx, hx', _⟩ := h
  ⟨b, o, hx, hx'⟩

theorem ErasureStar.unique {x x₁ x₂ : Nat} (h₁ : ErasureStar eM eT x x₁)
    (h₂ : ErasureStar eM eT x x₂) : x₁ = x₂ := by
  obtain ⟨b, o, rfl, rfl⟩ := h₁
  obtain ⟨b₂, o₂, hx, rfl⟩ := h₂
  obtain ⟨rfl, hk⟩ := pairIndex_inj hx
  rw [Subtype.ext hk]

theorem ErasureStar.unique_left {x₁ x₂ x' : Nat} (h₁ : ErasureStar eM eT x₁ x')
    (h₂ : ErasureStar eM eT x₂ x') : x₁ = x₂ := by
  obtain ⟨b, o, rfl, rfl⟩ := h₁
  obtain ⟨b₂, o₂, rfl, hx⟩ := h₂
  obtain ⟨rfl, hk⟩ := pairIndex_inj hx
  rw [occurrence_forward_injective _ hk]

theorem ErasureStar.exists_of_isSome {x : Nat} (h : (pairUnion M T x).isSome) :
    ∃ x', ErasureStar eM eT x x' := by
  obtain ⟨b, k, rfl⟩ := exists_pairIndex x
  rw [pairUnion_pairIndex] at h
  obtain ⟨o, rfl⟩ := exists_occ_of_isSome h
  exact ⟨_, b, o, rfl, rfl⟩

theorem ErasureStar.exists_of_isSome' {x' : Nat} (h : (pairUnion M' T' x').isSome) :
    ∃ x, ErasureStar eM eT x x' := by
  obtain ⟨b, k, rfl⟩ := exists_pairIndex x'
  rw [pairUnion_pairIndex] at h
  obtain ⟨o, rfl⟩ := exists_occ_of_isSome' (pairSideEquiv eM eT b) h
  exact ⟨_, b, o, rfl, rfl⟩

/-- **The rays of corresponding positions** (support; ledger S0.psh): a ray that is not plain and
its renaming. -/
theorem ErasurePort.rays {x x' p p' : Nat} (h : ErasurePort eM eT x x' p p') :
    ∃ (r : Term signature) (ν : VariablePermutation), (pairUnion M T).rayRef x p = some r ∧
      ¬ PlainTerm r ∧ (pairUnion M' T').rayRef x' p' = some (Term.rename ν.forward r) := by
  obtain ⟨b, o, rfl, rfl, rfl, r, hr, hn⟩ := h
  refine ⟨r, ((pairSideEquiv eM eT b).star o).permutation, ?_, hn, ?_⟩
  · rw [rayRef_pairIndex]
    exact hr
  · rw [rayRef_pairIndex]
    exact (erasedPosMap_spec _ o hr hn).1

theorem ErasurePort.exists_of_star {x x' p : Nat} {r : Term signature}
    (hs : ErasureStar eM eT x x') (hr : (pairUnion M T).rayRef x p = some r) (hn : ¬ PlainTerm r) :
    ∃ p', ErasurePort eM eT x x' p p' := by
  obtain ⟨b, o, rfl, rfl⟩ := hs
  rw [rayRef_pairIndex] at hr
  exact ⟨_, b, o, rfl, rfl, rfl, r, hr, hn⟩

theorem ErasurePort.exists_of_star' {x x' p' : Nat} {r' : Term signature}
    (hs : ErasureStar eM eT x x') (hr' : (pairUnion M' T').rayRef x' p' = some r')
    (hn : ¬ PlainTerm r') : ∃ p, ErasurePort eM eT x x' p p' := by
  obtain ⟨b, o, rfl, rfl⟩ := hs
  rw [rayRef_pairIndex] at hr'
  obtain ⟨r, h₁, h₂, h₃⟩ := erasedPosInv_spec _ o hr' hn
  refine ⟨_, b, o, rfl, rfl, h₃.symm, r, h₁, fun hp => hn ?_⟩
  rw [h₂]
  exact (LocalisedStellar.plainTerm_rename_iff _ _).mpr hp

theorem ErasurePort.functional {x x' p p₁ p₂ : Nat} (h₁ : ErasurePort eM eT x x' p p₁)
    (h₂ : ErasurePort eM eT x x' p p₂) : p₁ = p₂ := by
  obtain ⟨b, o, rfl, -, rfl, -⟩ := h₁
  obtain ⟨b₂, o₂, hx, -, rfl, -⟩ := h₂
  obtain ⟨rfl, hk⟩ := pairIndex_inj hx
  rw [Subtype.ext hk]

theorem ErasurePort.injective {x x' p₁ p₂ p' : Nat} (h₁ : ErasurePort eM eT x x' p₁ p')
    (h₂ : ErasurePort eM eT x x' p₂ p') : p₁ = p₂ := by
  obtain ⟨b, o, rfl, -, rfl, r₁, hr₁, hn₁⟩ := h₁
  obtain ⟨b₂, o₂, hx, -, he, r₂, hr₂, hn₂⟩ := h₂
  obtain ⟨rfl, hk⟩ := pairIndex_inj hx
  have ho : o = o₂ := Subtype.ext hk
  subst ho
  calc p₁ = erasedPosInv (pairSideEquiv eM eT b) o (erasedPosMap (pairSideEquiv eM eT b) o p₁) :=
        ((erasedPosMap_spec _ o hr₁ hn₁).2).symm
    _ = erasedPosInv (pairSideEquiv eM eT b) o (erasedPosMap (pairSideEquiv eM eT b) o p₂) := by
        rw [he]
    _ = p₂ := (erasedPosMap_spec _ o hr₂ hn₂).2

/-- **Corresponding rays are site rays of one sign at one site** (support; ledger S0.psh). -/
theorem ErasurePort.siteRays (hM : Typed S L M) (hT : Typed S L T) {x x' p p' : Nat}
    (h : ErasurePort eM eT x x' p p') :
    ∃ b ℓ t t', (pairUnion M T).rayRef x p = some (LocalisedStellar.siteRay b ℓ t) ∧
      (pairUnion M' T').rayRef x' p' = some (LocalisedStellar.siteRay b ℓ t') := by
  obtain ⟨r, ν, hr, hn, hr'⟩ := h.rays
  obtain ⟨b, ℓ, t, rfl⟩ := Typed.siteRay_of_not_plain (typed_pairUnion hM hT) hr hn
  exact ⟨b, ℓ, t, Term.rename ν.forward t, hr, hr'⟩

/-- **Partners correspond ray by ray** (support; ledger S0.duality): `D_c` does not see the
renamings. -/
theorem ErasurePort.partnerC_iff {k k' p p' j j' q q' : Nat} (h₁ : ErasurePort eM eT k k' p p')
    (h₂ : ErasurePort eM eT j j' q q') :
    PartnerC L (pairUnion M T) k p j q ↔ PartnerC L (pairUnion M' T') k' p' j' q' := by
  obtain ⟨r, ν, hr, -, hr'⟩ := h₁.rays
  obtain ⟨z, μ, hz, -, hz'⟩ := h₂.rays
  constructor
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain rfl := Option.some.inj (hr.symm.trans hx)
    obtain rfl := Option.some.inj (hz.symm.trans hy)
    exact ⟨_, _, hr', hz', (dualC_rename_iff ν μ _ _).mpr hd⟩
  · rintro ⟨x, y, hx, hy, hd⟩
    obtain rfl := Option.some.inj (hr'.symm.trans hx)
    obtain rfl := Option.some.inj (hz'.symm.trans hy)
    exact ⟨_, _, hr, hz, (dualC_rename_iff ν μ _ _).mp hd⟩

/-- **A ray has a partner iff the corresponding ray has one** (support; ledger S0.duality). -/
theorem ErasurePort.hasPartner_iff {k k' p p' : Nat} (h : ErasurePort eM eT k k' p p') :
    HasPartner L (pairUnion M T) k p ↔ HasPartner L (pairUnion M' T') k' p' := by
  constructor
  · rintro ⟨j, q, hpc⟩
    obtain ⟨b, ℓ, t, hz⟩ := hpc.symm.siteRay
    obtain ⟨j', hj⟩ := ErasureStar.exists_of_isSome (eM := eM) (eT := eT)
      (RawConstellation.isSome_of_rayRef hz)
    obtain ⟨q', hq⟩ := ErasurePort.exists_of_star hj hz LocalisedStellar.siteRay_not_plain
    exact ⟨j', q', (h.partnerC_iff hq).mp hpc⟩
  · rintro ⟨j', q', hpc⟩
    obtain ⟨b, ℓ, t, hz⟩ := hpc.symm.siteRay
    obtain ⟨j, hj⟩ := ErasureStar.exists_of_isSome' (eM := eM) (eT := eT)
      (RawConstellation.isSome_of_rayRef hz)
    obtain ⟨q, hq⟩ := ErasurePort.exists_of_star' hj hz LocalisedStellar.siteRay_not_plain
    exact ⟨j, q, (h.partnerC_iff hq).mpr hpc⟩

/-- **Ground port relations, forth** (support; ledger S0.pres; VH report l. 281, repair 6). -/
theorem ErasureStar.ground_forth (hM' : Typed S L M') (hT' : Typed S L T') (x : Nat)
    (g : Nat → Term signature) (h : GroundPortRel L (pairUnion M T) x g) :
    ∃ x' g', ErasureStar eM eT x x' ∧ GroundPortRel L (pairUnion M' T') x' g' ∧
      ∀ p p', ErasurePort eM eT x x' p p' → g' p' = g p := by
  obtain ⟨s, ζ, hs, hζ, hg⟩ := h
  obtain ⟨b, k, rfl⟩ := exists_pairIndex x
  rw [pairUnion_pairIndex] at hs
  obtain ⟨o, rfl⟩ := exists_occ_of_isSome (Option.isSome_iff_exists.mpr ⟨s, hs⟩)
  obtain ⟨s', ζ', hs', hζ', heq⟩ :=
    side_ground_forth (pairSideEquiv eM eT b) (typed_pairSide hM' hT' b) o hs hζ
  refine ⟨_, groundRays (pairUnion M' T')
      (pairIndex b ((pairSideEquiv eM eT b).occurrence.forward o).val) ζ', ⟨b, o, rfl, rfl⟩,
    ⟨s', ζ', by rw [pairUnion_pairIndex]; exact hs', hζ', fun _ _ hr => groundRays_of_rayRef hr⟩,
    fun p p' hp => ?_⟩
  obtain ⟨b₂, o₂, hx, -, rfl, r, hr, hn⟩ := hp
  obtain ⟨rfl, hk⟩ := pairIndex_inj hx
  have ho : o = o₂ := Subtype.ext hk
  subst ho
  rw [groundRays_of_rayRef (by rw [rayRef_pairIndex]; exact (erasedPosMap_spec _ o hr hn).1),
    heq p r hr hn, hg p r (by rw [rayRef_pairIndex]; exact hr)]

/-- **Ground port relations, back** (support; ledger S0.pres; VH report l. 281, repair 6). -/
theorem ErasureStar.ground_back (hM : Typed S L M) (hT : Typed S L T) (x' : Nat)
    (g' : Nat → Term signature) (h : GroundPortRel L (pairUnion M' T') x' g') :
    ∃ x g, ErasureStar eM eT x x' ∧ GroundPortRel L (pairUnion M T) x g ∧
      ∀ p p', ErasurePort eM eT x x' p p' → g' p' = g p := by
  obtain ⟨s', ζ', hs', hζ', hg'⟩ := h
  obtain ⟨b, k', rfl⟩ := exists_pairIndex x'
  rw [pairUnion_pairIndex] at hs'
  obtain ⟨o, rfl⟩ := exists_occ_of_isSome' (pairSideEquiv eM eT b)
    (Option.isSome_iff_exists.mpr ⟨s', hs'⟩)
  obtain ⟨s, ζ, hs, hζ, heq⟩ :=
    side_ground_back (pairSideEquiv eM eT b) (typed_pairSide hM hT b) o hs' hζ'
  refine ⟨pairIndex b o.val, groundRays (pairUnion M T) (pairIndex b o.val) ζ, ⟨b, o, rfl, rfl⟩,
    ⟨s, ζ, by rw [pairUnion_pairIndex]; exact hs, hζ, fun _ _ hr => groundRays_of_rayRef hr⟩,
    fun p p' hp => ?_⟩
  obtain ⟨b₂, o₂, hx, -, rfl, r, hr, hn⟩ := hp
  obtain ⟨rfl, hk⟩ := pairIndex_inj hx
  have ho : o = o₂ := Subtype.ext hk
  subst ho
  rw [hg' _ _ (by rw [rayRef_pairIndex]; exact (erasedPosMap_spec _ o hr hn).1), heq p r hr hn,
    groundRays_of_rayRef (by rw [rayRef_pairIndex]; exact hr)]

end Pair


/-! ## Labels, the correspondence, and RIT for erasure-equivalent pairs -/

section Labels

variable {L : Location S} {M T M' T' : RawConstellation signature}
  {eM : (LocalisedStellar.erasePlain M).PresentationEquiv (LocalisedStellar.erasePlain M')}
  {eT : (LocalisedStellar.erasePlain T).PresentationEquiv (LocalisedStellar.erasePlain T')}

theorem ErasureStar.altIn_iff {x x' : Nat} (h : ErasureStar eM eT x x') (d : StableSite) :
    AltIn L M T x d ↔ AltIn L M' T' x' d := by
  obtain ⟨b, o, rfl, rfl⟩ := h
  rw [altIn_pairIndex, altIn_pairIndex]
  exact isAlternative_iff_of_erasure _ o d

theorem ErasureStar.sideOf_eq {x x' : Nat} (h : ErasureStar eM eT x x') : sideOf x' = sideOf x := by
  obtain ⟨b, o, rfl, rfl⟩ := h
  rw [sideOf_pairIndex, sideOf_pairIndex]

/-- **The vertex labels of two corresponding pairs of stars** (support; ledger S0.psh): splits
kept, the stars `x` and `y` sent to `x'` and `y'`. -/
def twoStarLabel (x x' y y' : Nat) : VertexLabel → VertexLabel
  | .alt s d => .alt s d
  | .star z => if z = x then .star x' else if z = y then .star y' else .star z

theorem ErasureStar.vertexLabelOf_iff {x x' : Nat} (h : ErasureStar eM eT x x')
    (β : VertexLabel → VertexLabel) (hβ : β (.star x) = .star x')
    (hβa : ∀ s d, β (.alt s d) = .alt s d) (lab' : VertexLabel) :
    VertexLabelOf L M' T' x' lab' ↔ ∃ lab, VertexLabelOf L M T x lab ∧ lab' = β lab := by
  have halt := h.altIn_iff (L := L)
  have hside := h.sideOf_eq
  constructor
  · rintro (⟨d, hd, rfl⟩ | ⟨hn, rfl⟩)
    · exact ⟨.alt (sideOf x) d, .inl ⟨d, (halt d).mpr hd, rfl⟩, by rw [hβa, hside]⟩
    · exact ⟨.star x, .inr ⟨fun ⟨d, hd⟩ => hn ⟨d, (halt d).mp hd⟩, rfl⟩, hβ.symm⟩
  · rintro ⟨lab, (⟨d, hd, rfl⟩ | ⟨hn, rfl⟩), rfl⟩
    · rw [hβa, ← hside]
      exact .inl ⟨d, (halt d).mp hd, rfl⟩
    · rw [hβ]
      exact .inr ⟨fun ⟨d, hd⟩ => hn ⟨d, (halt d).mpr hd⟩, rfl⟩

/-- **Skeleton vertices correspond** (support; ledger S0.psh). -/
theorem ErasureStar.vertexLabel {x x' y y' : Nat} (hx : ErasureStar eM eT x x')
    (hy : ErasureStar eM eT y y') :
    SameVertexLabel L M T x y ↔ SameVertexLabel L M' T' x' y' := by
  have hβx : twoStarLabel x x' y y' (.star x) = .star x' := by
    show (if x = x then VertexLabel.star x' else if x = y then .star y' else .star x) = .star x'
    rw [ite_eq_left rfl]
  have hβy : twoStarLabel x x' y y' (.star y) = .star y' := by
    show (if y = x then VertexLabel.star x' else if y = y then .star y' else .star y) = .star y'
    by_cases hxy : y = x
    · rw [ite_eq_left hxy]
      subst hxy
      rw [ErasureStar.unique hx hy]
    · rw [ite_eq_right hxy, ite_eq_left rfl]
  have shape : ∀ {z : Nat} {lab : VertexLabel}, VertexLabelOf L M T z lab →
      (∃ s d, lab = .alt s d) ∨ lab = .star z := by
    rintro z lab (⟨d, -, rfl⟩ | ⟨-, rfl⟩)
    · exact .inl ⟨_, _, rfl⟩
    · exact .inr rfl
  have img : ∀ {lab : VertexLabel}, (VertexLabelOf L M T x lab ∨ VertexLabelOf L M T y lab) →
      (∃ s d, lab = .alt s d) ∨
        ∃ z z', ErasureStar eM eT z z' ∧ lab = .star z ∧ twoStarLabel x x' y y' lab = .star z' := by
    rintro lab (h | h)
    · rcases shape h with h | rfl
      · exact .inl h
      · exact .inr ⟨x, x', hx, rfl, hβx⟩
    · rcases shape h with h | rfl
      · exact .inl h
      · exact .inr ⟨y, y', hy, rfl, hβy⟩
  refine sameVertexLabel_iff_of_map (twoStarLabel x x' y y')
    (hx.vertexLabelOf_iff _ hβx (fun _ _ => rfl)) (hy.vertexLabelOf_iff _ hβy (fun _ _ => rfl))
    fun lab₁ lab₂ h₁ h₂ he => ?_
  rcases img h₁ with ⟨s₁, d₁, rfl⟩ | ⟨z₁, z₁', hz₁, rfl, hb₁⟩ <;>
    rcases img h₂ with ⟨s₂, d₂, rfl⟩ | ⟨z₂, z₂', hz₂, rfl, hb₂⟩
  · exact he
  · rw [hb₂] at he
    cases he
  · rw [hb₁] at he
    cases he
  · rw [hb₁, hb₂] at he
    obtain rfl := VertexLabel.star.inj he
    rw [ErasureStar.unique_left hz₁ hz₂]

theorem endLabelOf_alt_iff {M T : RawConstellation signature} {k p : Nat}
    (ha : ∃ d, AltIn L M T k d) {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion M T).rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) (lab : EndLabel) :
    EndLabelOf L M T k p lab ↔ lab = .bundle ℓ b := by
  constructor
  · rintro (⟨-, b', ℓ', t', hr', rfl⟩ | ⟨hn, -⟩)
    · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj (hr'.symm.trans hr))
      rfl
    · exact absurd ha hn
  · rintro rfl
    exact .inl ⟨ha, b, ℓ, t, hr, rfl⟩

theorem sameEndLabel_of_not_alt {M T : RawConstellation signature} {k p q : Nat}
    (hn : ¬ ∃ d, AltIn L M T k d) : SameEndLabel L M T k p k q ↔ p = q := by
  constructor
  · intro h
    rcases (h (.position p)).mp (.inr ⟨hn, rfl⟩) with ⟨ha, -⟩ | ⟨-, he⟩
    · exact absurd ha hn
    · exact EndLabel.position.inj he
  · rintro rfl
    exact fun _ => Iff.rfl

/-- **Within one skeleton vertex, keys correspond** (support; ledger S0.psh): bundles keep their
signed sites, and a star that is no alternative keeps the order of its rays. -/
theorem ErasureStar.endLabel (hM : Typed S L M) (hT : Typed S L T) {x x' j j' p p' q q' : Nat}
    (hx : ErasureStar eM eT x x') (hj : ErasureStar eM eT j j') (hv : SameVertexLabel L M T x j)
    (hp : ErasurePort eM eT x x' p p') (hq : ErasurePort eM eT j j' q q') :
    SameEndLabel L M T x p j q ↔ SameEndLabel L M' T' x' p' j' q' := by
  by_cases ha : ∃ d, AltIn L M T x d
  · have hja : ∃ d, AltIn L M T j d := by
      obtain ⟨d, hd⟩ := ha
      rcases (hv (.alt (sideOf x) d)).mp (.inl ⟨d, hd, rfl⟩) with ⟨d', hd', -⟩ | ⟨-, he⟩
      · exact ⟨d', hd'⟩
      · cases he
    have ha' : ∃ d, AltIn L M' T' x' d := let ⟨d, hd⟩ := ha; ⟨d, (hx.altIn_iff d).mp hd⟩
    have hja' : ∃ d, AltIn L M' T' j' d := let ⟨d, hd⟩ := hja; ⟨d, (hj.altIn_iff d).mp hd⟩
    obtain ⟨b₁, ℓ₁, t₁, t₁', hr₁, hr₁'⟩ := hp.siteRays hM hT
    obtain ⟨b₂, ℓ₂, t₂, t₂', hr₂, hr₂'⟩ := hq.siteRays hM hT
    exact forall_congr' fun lab => by
      rw [endLabelOf_alt_iff ha hr₁, endLabelOf_alt_iff ha' hr₁', endLabelOf_alt_iff hja hr₂,
        endLabelOf_alt_iff hja' hr₂']
  · obtain rfl : x = j := by
      rcases (hv (.star x)).mp (.inr ⟨ha, rfl⟩) with ⟨d, -, he⟩ | ⟨-, he⟩
      · cases he
      · exact VertexLabel.star.inj he
    obtain rfl := ErasureStar.unique hx hj
    have ha' : ¬ ∃ d, AltIn L M' T' x' d := fun ⟨d, hd⟩ => ha ⟨d, (hx.altIn_iff d).mpr hd⟩
    rw [sameEndLabel_of_not_alt ha, sameEndLabel_of_not_alt ha']
    exact ⟨fun h => by subst h; exact hp.functional hq, fun h => by subst h; exact hp.injective hq⟩

end Labels

section Correspondence

variable {L : Location S} {M T M' T' : RawConstellation signature}
  (eM : (LocalisedStellar.erasePlain M).PresentationEquiv (LocalisedStellar.erasePlain M'))
  (eT : (LocalisedStellar.erasePlain T).PresentationEquiv (LocalisedStellar.erasePlain T'))

include eM eT

/-- **The relational correspondence of two pairs with presented erasures** (support; ledger S0.psh;
VH report l. 281, repair 6): stars matched through the occurrence bijections, rays that are not
plain matched by position, through the bijection between a star's kept positions and its erasure's
positions composed with the presentation's ray bijection. Plain rays have no partner under `D_c`,
so they need no match. -/
def erasureCorrespondence (hM : Typed S L M) (hT : Typed S L T) (hM' : Typed S L M')
    (hT' : Typed S L T') : RelationalCorrespondence L M T M' T' where
  star := ErasureStar eM eT
  port := ErasurePort eM eT
  port_siteRay _ hp := hp.siteRays hM hT
  port_functional _ h₁ h₂ := h₁.functional h₂
  port_injective _ h₁ h₂ := h₁.injective h₂
  port_total hs h := by
    obtain ⟨j, q, hpc⟩ := h
    obtain ⟨b, ℓ, t, hr⟩ := hpc.siteRay
    exact ErasurePort.exists_of_star hs hr LocalisedStellar.siteRay_not_plain
  port_total' hs h := by
    obtain ⟨j, q, hpc⟩ := h
    obtain ⟨b, ℓ, t, hr⟩ := hpc.siteRay
    exact ErasurePort.exists_of_star' hs hr LocalisedStellar.siteRay_not_plain
  partners _ hp := hp.hasPartner_iff
  ground_forth := ErasureStar.ground_forth hM' hT'
  ground_back := ErasureStar.ground_back hM hT
  vertexLabel hx hy := hx.vertexLabel hy
  endLabel hx hj hv hp hq := ErasureStar.endLabel hM hT hx hj hv hp hq

/-- **H3_c is kept** (support; ledger S0.H3c; VH report l. 281, repair 6): the splits' shape through
the position bijections (`splitsWellShaped_of_erasure`), the skeleton clauses through
`RelationalCorrespondence.h3c`. -/
theorem h3c_of_erasure (hM : Typed S L M) (hT : Typed S L T) (hM' : Typed S L M')
    (hT' : Typed S L T') (h : H3c L M T) : H3c L M' T' :=
  (erasureCorrespondence eM eT hM hT hM' hT').h3c
    (fun _ hk' => ErasureStar.exists_of_isSome' hk') (fun _ _ hp hq => hp.partnerC_iff hq) h
    (splitsWellShaped_of_erasure eM h.splitsMember) (splitsWellShaped_of_erasure eT h.splitsTest)

/-- **The pair stays in `𝒰_c`, without the finiteness clause** (support; ledger S0.universe), when
the target is typed. -/
theorem pairUniverseCore_of_erasure (hM' : Typed S L M') (hT' : Typed S L T')
    (h : PairUniverseCore L M T) : PairUniverseCore L M' T' := by
  obtain ⟨⟨hM, N, hN⟩, ⟨hT, K, hK⟩, h3⟩ := h
  exact ⟨⟨hM', supportBelow_of_erasure eM hN⟩, ⟨hT', supportBelow_of_erasure eT hK⟩,
    h3c_of_erasure eM eT hM hT hM' hT' h3⟩

/-- **The pole is kept, forwards** (support; ledger S0.psh): RIT along `erasureCorrespondence`. -/
theorem psh_of_erasure (hM' : Typed S L M') (hT' : Typed S L T') (h : PSh L M T) :
    PSh L M' T' :=
  (erasureCorrespondence eM eT h.1.core.member.1 h.1.core.test.1 hM' hT').psh_of
    (pairUniverseCore_of_erasure eM eT hM' hT' h.1.core) h

end Correspondence

/-- **Erasure-equivalent typed pairs get one verdict** (support; ledger S0.psh; VH report l. 281,
repair 6; plan §0, Finding 3: "~E ⇒ ≃_c between typed constellations (VH's repair 6, l. 281)"): two
typed members whose erasures are presentation-equivalent, against two typed tests whose erasures
are, are orthogonal together or not at all. -/
theorem psh_iff_of_erasedEquivalent {L : Location S} {M T M' T' : RawConstellation signature}
    (hM : Typed S L M) (hT : Typed S L T) (hM' : Typed S L M') (hT' : Typed S L T')
    (hMM' : LocalisedStellar.ErasedEquivalent M M')
    (hTT' : LocalisedStellar.ErasedEquivalent T T') :
    PSh L M T ↔ PSh L M' T' := by
  obtain ⟨eM⟩ := LocalisedStellar.erasedEquivalent_iff_presentationEquivalent.mp hMM'
  obtain ⟨eT⟩ := LocalisedStellar.erasedEquivalent_iff_presentationEquivalent.mp hTT'
  exact ⟨psh_of_erasure eM eT hM' hT', psh_of_erasure eM.symm eT.symm hM hT⟩

/-- **`~E ⇒ ≃_c` between typed constellations** (generated; ledger G1.eqc; VH report l. 281,
repair 6: "≃_c ⊇ ~E: holds between typed constellations"; plan §0, Finding 3, and §3, F2's
corollaries): typed members whose erasures are presentation-equivalent have the same verdict
against every interface test. -/
theorem equivC_of_erasedEquivalent {L : Location S} {f g : RawConstellation signature}
    (hf : Typed S L f) (hg : Typed S L g) (h : LocalisedStellar.ErasedEquivalent f g) :
    EquivC L f g := fun T hT =>
  psh_iff_of_erasedEquivalent hf hT.1.1 hg hT.1.1 h (LocalisedStellar.ErasedEquivalent.refl T)


/-! ## `~ps`: typing along a change of plain sites -/

section PlainSite

variable {L : Location S}

/-- **A site's colour is no generated constructor's symbol** (support; ledger S0.universe): site
colours are odd (`7 + 4k`), the generated symbols even. -/
theorem not_isGenSymbol_colour (ℓ : StableSite) : ¬ IsGenSymbol ℓ.colour := by
  rintro ⟨g, hg⟩
  have h : ℓ.colour = 7 + 4 * ℓ.key := rfl
  cases g <;> (simp only [GenCtor.symbol] at hg; omega)

theorem hasVar_of_unaryApp {f x : Nat} {u : Term signature} (h : (unaryApp f u).HasVar x) :
    u.HasVar x := by
  obtain ⟨_, hi⟩ := h
  exact hi

theorem hasVar_unaryApp_colour {ℓ : StableSite} {x : Nat} {u : Term signature} (h : u.HasVar x) :
    (unaryApp ℓ.colour u).HasVar x :=
  ⟨⟨0, lt_arity_of_six_le (by show 6 ≤ 7 + 4 * ℓ.key; omega)⟩, h⟩

/-- **A plain ray `ℓ(u)` typed as an R00 payload stays one at another site** (support; ledger
S0.universe): its variables are `u`'s, and a site's colour is no generated constructor. -/
theorem R00Payload.unaryApp_colour {Γ : SortCtx S} {ℓ ℓ' : StableSite} {u : Term signature}
    (hu : PlainTerm u) (h : R00Payload S Γ (unaryApp ℓ.colour u)) :
    R00Payload S Γ (unaryApp ℓ'.colour u) := by
  obtain ⟨-, hv, hg⟩ := h
  obtain ⟨-, hargs⟩ := hg
  exact ⟨LocalisedStellar.plainTerm_unaryApp hu,
    fun x hx => hv x (hasVar_unaryApp_colour (hasVar_of_unaryApp hx)),
    not_isGenSymbol_colour ℓ', fun _ => hargs ⟨0, lt_arity_of_six_le (by
      show 6 ≤ 7 + 4 * ℓ.key; omega)⟩⟩

/-- **A typed plain ray `ℓ(u)` stays typed at another site** (support; ledger S0.universe): a plain
ray is no site ray, so it is typed as an R00 payload. -/
theorem RayTyped.unaryApp_colour {Γ : SortCtx S} {ℓ ℓ' : StableSite} {u : Term signature}
    (hu : PlainTerm u) (h : RayTyped S L Γ (unaryApp ℓ.colour u)) :
    RayTyped S L Γ (unaryApp ℓ'.colour u) := by
  rcases h with ⟨b, d, t, he, -⟩ | hp
  · exact absurd (he ▸ LocalisedStellar.plainTerm_unaryApp hu) LocalisedStellar.siteRay_not_plain
  · exact .inr (hp.unaryApp_colour hu)

/-- **Typing is kept along `~ps`** (support; ledger S0.universe; plan §3, F2's corollaries, "~ps
invariance"): `~ps` renames each star's variables and may move a plain ray `ℓ(u)` to another site
`ℓ'(u)`; the renamed sort context types the result. -/
theorem typed_of_plainSiteEquivalent {f g : RawConstellation signature} (hf : Typed S L f)
    (h : LocalisedStellar.PlainSiteEquivalent f g) : Typed S L g := by
  obtain ⟨b, hb⟩ := LocalisedStellar.plainSiteEquivalent_iff.mp h
  intro k' s' hs'
  have hk' : (g k').isSome := by rw [hs']; rfl
  have hstar : g.starAt (b.forward (b.backward ⟨k', hk'⟩)) = s' := by
    rw [b.rightInv]
    exact Option.some.inj ((Option.some_get hk').trans hs')
  subst hstar
  obtain ⟨π, ν, hπ⟩ := hb (b.backward ⟨k', hk'⟩)
  obtain ⟨Γ, hΓ⟩ := hf _ (f.starAt (b.backward ⟨k', hk'⟩))
    (Option.some_get (b.backward ⟨k', hk'⟩).property).symm
  refine ⟨fun z => Γ (ν.backward z), fun i' => ?_⟩
  have h₁ := hπ (π.backward i')
  rw [π.rightInv] at h₁
  have h₂ := (hΓ (π.backward i')).rename ν
  rcases h₁ with h₁ | ⟨ℓ, ℓ', u, hu, h₃, h₄⟩
  · rw [← h₁]
    exact h₂
  · rw [h₄]
    rw [h₃] at h₂
    exact h₂.unaryApp_colour hu

/-- **`~ps` keeps the verdict between typed pairs** (support; ledger S0.psh; plan §3, F2's
corollaries, "~ps invariance"): through `ErasedEquivalent.of_plainSite` and the typing it keeps. -/
theorem psh_iff_of_plainSiteEquivalent {M T M' T' : RawConstellation signature}
    (hM : Typed S L M) (hT : Typed S L T) (hMM' : LocalisedStellar.PlainSiteEquivalent M M')
    (hTT' : LocalisedStellar.PlainSiteEquivalent T T') : PSh L M T ↔ PSh L M' T' :=
  psh_iff_of_erasedEquivalent hM hT (typed_of_plainSiteEquivalent hM hMM')
    (typed_of_plainSiteEquivalent hT hTT') (LocalisedStellar.ErasedEquivalent.of_plainSite hMM')
    (LocalisedStellar.ErasedEquivalent.of_plainSite hTT')

/-- **`~ps` invariance** (generated; ledger G1.eqc; plan §3, F2's corollaries, "~ps invariance"):
a typed member and any `~ps`-equivalent constellation have the same verdict against every interface
test. -/
theorem equivC_of_plainSiteEquivalent {f g : RawConstellation signature} (hf : Typed S L f)
    (h : LocalisedStellar.PlainSiteEquivalent f g) : EquivC L f g :=
  equivC_of_erasedEquivalent hf (typed_of_plainSiteEquivalent hf h)
    (LocalisedStellar.ErasedEquivalent.of_plainSite h)

end PlainSite

end TranscendentalSyntax.MLL.CaseTyped
