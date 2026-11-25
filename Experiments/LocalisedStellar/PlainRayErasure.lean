import TranscendentalSyntax.RayTruncation
import Experiments.LocalisedStellar.Admissibility

/-!
# The localised stellar model: erasing the plain rays

`erasePlain Φ` (`E Φ`) deletes the plain rays of every star of `Φ` and keeps every star, including
those that are left with no ray: it keeps the rays that are not plain (`keepRays`, for any predicate
on rays). Plain rays have no colour, so they link with nothing, and nothing that the model observes
sees them. In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**The classes.** Sorting each star, its rays that are not plain first, is a change of presentation
(`sortRays`, `sortRaysEquiv`). Then, for any `T` and any selection, `T ⊎ E Φ` is a truncation of
`T ⊎ Φ` sorted, in the sense of the main library's `RawConstellation.Truncation`
(`truncation_union_erasePlain`, from `truncation_keepRays` and `truncation_disjointUnion_left`). So,
by the main library's `RayTruncation`, `T ⊎ Φ` has one class, finitely many classes, or at most one
partner for each ray, exactly when `T ⊎ E Φ` has (`singleClass_union_erasePlain_iff`,
`finiteClasses_union_erasePlain_iff`, `atMostOnePartner_union_erasePlain_iff`).

**What follows**, with no hypothesis on `Φ` or `T`. Plain rays are always located, so locatedness
holds for both or for neither (`located_union_erasePlain_iff`); so do the bound on the support
(`supportBelow_union_erasePlain_iff`) and the universe (`universe_union_erasePlain_iff`,
`universe_erasePlain_iff`). So orthogonality to any test at any location
(`orthogonal_erasePlain_iff`, with the test first) and membership of any placement
(`placed_erasePlain_iff`) do not see the plain rays. Nor does admissibility at an entry, which asks
for site rays, and a site ray is not plain (`admissibleAt_erasePlain_iff`, through
`hasSiteRay_keepRays_notPlain`); nor being an arrow or an admissible arrow
(`isArrow_erasePlain_iff`, `isAdmissibleArrow_erasePlain_iff`). No `hMGU` is used.

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the correct saturated classes of the library's ray-injective execution, counted,
  through the main library's `RayTruncation`; no execution is computed.
- Item 2 [H4]: plain rays, which are located and link with nothing, and site rays, which are not
  plain.
- Item 4 [H3, H4] and item 5 [H3]: the universe and orthogonality.
- Item 9: membership of a placement; and admissibility (`LocalisedStellar.Admissibility`).

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/ResidualErasure.lean` (its sections `Sorting` and `Erase`, and `ofFn_listStar` and
`ofFn_mapRays`), of the section `Among` of `Probe/ResidualDeletion.lean` (`keepRays` and the rays
among the rays of another constellation), of `listStar_ofFn` of `Probe/ResidualAgreement.lean`, and
of the section `Erase` of `Probe/PolycategoryPaddedVehicle.lean` (admissibility), of branch
`research/c3-v0-profiles` at 2a1c06f, unchanged but for the names. The same files are at
`research/c3-v0-multiplicative` 97f7640, and the first three at
`research/c3-v0-formula-associativity` e950331. The probe's truncations are the main library's
`RawConstellation.Truncation`, so its `Truncation.disjointUnion_left` is
`truncation_disjointUnion_left`: the model puts nothing in the main library's namespaces. Not
ported, as no promoted result uses them: the bijection of the classes itself
(`classBijection_union_erasePlain`), `orthogonal_erasePlain_iff_left`, `RaysAmong.refl`,
`RaysAmong.trans`, the deletion of stars (`keepStars`, `raysAmong_keepStars`), and the probes'
deletion of rays at a cut and residual policies.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Rays among the rays of another constellation -/

section Among

variable {Φ Φ' : RawConstellation signature}

/-- **The active site rays of `Φ'` are among those of `Φ`**, sign and site. -/
def SiteRaysAmong (Φ' Φ : RawConstellation signature) : Prop :=
  ∀ (s : Bool) (ℓ : StableSite), HasSiteRay Φ' s ℓ → HasSiteRay Φ s ℓ

/-- **Every ray of `Φ'` is a ray of `Φ`**, the same term, at any star and position. Any result of
deleting rays, stars or whole components of `Φ`, in any order and with any reindexing, is so. -/
def RaysAmong (Φ' Φ : RawConstellation signature) : Prop :=
  ∀ (k p : Nat) (x : Term signature), Φ'.rayRef k p = some x → ∃ k' p', Φ.rayRef k' p' = some x

theorem RaysAmong.siteRaysAmong (h : RaysAmong Φ' Φ) : SiteRaysAmong Φ' Φ :=
  fun _ _ ⟨k, p, t, hx⟩ =>
    let ⟨k', p', hx'⟩ := h k p _ hx
    ⟨k', p', t, hx'⟩

open Classical in
/-- **Keeping the rays that satisfy `P`** in every star, and deleting the others. Every star is
kept, possibly with no ray. -/
noncomputable def keepRays (P : Term signature → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  fun k => (Φ k).map fun s => listStar ((List.ofFn s.2).filter fun t => decide (P t))

/-- **A ray by reference, at a star that is there.** -/
theorem rayRef_of_some {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (hk : Φ k = some s) (p : Nat) :
    Φ.rayRef k p = if h : p < s.1 then some (s.2 ⟨p, h⟩) else none := by
  unfold RawConstellation.rayRef
  rw [hk]

/-- **The rays of a star after keeping some of them.** -/
theorem rayRef_keepRays {P : Term signature → Prop} {Φ : RawConstellation signature} {k p : Nat}
    {x : Term signature} (hx : (keepRays P Φ).rayRef k p = some x) :
    P x ∧ ∃ q, Φ.rayRef k q = some x := by
  classical
  cases hk : Φ k with
  | none =>
      unfold RawConstellation.rayRef keepRays at hx
      rw [hk] at hx
      cases hx
  | some s =>
      have hk' : keepRays P Φ k =
          some (listStar ((List.ofFn s.2).filter fun t => decide (P t))) := by
        unfold keepRays
        rw [hk]
        rfl
      rw [rayRef_of_some hk'] at hx
      split at hx
      · rename_i hp
        obtain rfl := Option.some.inj hx
        have hmem := List.getElem_mem (l := (List.ofFn s.2).filter fun t => decide (P t)) hp
        obtain ⟨hmem', hP⟩ := List.mem_filter.mp hmem
        obtain ⟨q, hq⟩ := List.mem_ofFn.mp hmem'
        refine ⟨of_decide_eq_true hP, q.val, ?_⟩
        rw [rayRef_of_some hk, dite_eq_left q.isLt]
        exact congrArg some hq
      · cases hx

/-- **Deleting rays keeps rays among the old ones.** -/
theorem raysAmong_keepRays (P : Term signature → Prop) (Φ : RawConstellation signature) :
    RaysAmong (keepRays P Φ) Φ := fun _ _ _ hx =>
  let ⟨_, q, hq⟩ := rayRef_keepRays hx
  ⟨_, q, hq⟩

/-- **The rays that are kept are all there**: a ray of `Φ` that satisfies `P` is a ray of
`keepRays P Φ`, in the same star. -/
theorem rayRef_keepRays_of {P : Term signature → Prop} {Φ : RawConstellation signature} {k q : Nat}
    {x : Term signature} (hx : Φ.rayRef k q = some x) (hP : P x) :
    ∃ p, (keepRays P Φ).rayRef k p = some x := by
  classical
  cases hk : Φ k with
  | none =>
      unfold RawConstellation.rayRef at hx
      rw [hk] at hx
      cases hx
  | some s =>
      rw [rayRef_of_some hk] at hx
      split at hx
      · rename_i hq
        obtain rfl := Option.some.inj hx
        have hmem : s.2 ⟨q, hq⟩ ∈ (List.ofFn s.2).filter fun t => decide (P t) :=
          List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨⟨q, hq⟩, rfl⟩, decide_eq_true hP⟩
        obtain ⟨p, hp, hpx⟩ := List.mem_iff_getElem.mp hmem
        have hk' : keepRays P Φ k =
            some (listStar ((List.ofFn s.2).filter fun t => decide (P t))) := by
          unfold keepRays
          rw [hk]
          rfl
        refine ⟨p, ?_⟩
        rw [rayRef_of_some hk', dite_eq_left (show p < (listStar _).1 from hp)]
        exact congrArg some hpx
      · cases hx

/-- **Deleting the plain rays keeps every active site ray**: a site ray is not plain. In
particular, deleting the frozen rays of a composite, which are plain, keeps all its active rays. -/
theorem hasSiteRay_keepRays_notPlain {Φ : RawConstellation signature} {s : Bool} {ℓ : StableSite} :
    HasSiteRay (keepRays (fun t => ¬ PlainTerm t) Φ) s ℓ ↔ HasSiteRay Φ s ℓ := by
  constructor
  · exact (raysAmong_keepRays _ Φ).siteRaysAmong s ℓ
  · rintro ⟨k, q, t, hx⟩
    obtain ⟨p, hp⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hx siteRay_not_plain
    exact ⟨k, p, t, hp⟩

end Among

/-! ## Stars given by the lists of their rays -/

section Lists

theorem ofFn_listStar (l : List (Term signature)) : List.ofFn (listStar l).2 = l :=
  List.ofFn_getElem

theorem ofFn_mapRays (f : Term signature → Term signature) (s : RawStar signature) :
    List.ofFn (s.mapRays f).2 = (List.ofFn s.2).map f := by
  rw [List.map_ofFn]
  rfl

/-- **A star given by the list of its rays is the star.** -/
theorem listStar_ofFn (s : RawStar signature) : listStar (List.ofFn s.2) = s := by
  obtain ⟨n, f⟩ := s
  have key : ∀ (m : Nat) (hm : m = n) (g : Fin m → Term signature),
      (∀ i : Fin m, g i = f ⟨i.val, hm ▸ i.isLt⟩) → (⟨m, g⟩ : RawStar signature) = ⟨n, f⟩ := by
    intro m hm g hg
    subst hm
    exact congrArg (Sigma.mk m) (funext fun i => hg i)
  exact key _ List.length_ofFn _ fun i => List.getElem_ofFn _

end Lists

/-! ## Sorting the rays of each star, and deleting the last ones -/

section Sorting

/-- **`ofFn` is a map over the indices.** -/
theorem ofFn_eq_map_finRange {α : Type} {n : Nat} (f : Fin n → α) :
    List.ofFn f = (List.finRange n).map f :=
  List.ext_getElem (by simp) fun i h₁ h₂ => by
    simp [List.getElem_ofFn, List.getElem_map, List.getElem_finRange]

/-- **The rays of a star given by a list.** -/
theorem rayRef_of_listStar {Φ : RawConstellation signature} {k : Nat} {l : List (Term signature)}
    (hk : Φ k = some (listStar l)) (p : Nat) : Φ.rayRef k p = l[p]? := by
  rw [rayRef_of_some hk]
  by_cases hp : p < l.length
  · rw [dite_eq_left (show p < (listStar l).1 from hp), List.getElem?_eq_getElem hp]
    rfl
  · rw [dite_eq_right (show ¬ p < (listStar l).1 from hp), List.getElem?_eq_none (by omega)]

open Classical in
/-- **A star with its rays sorted**: those that satisfy `P` first, in order, then the others. -/
noncomputable def sortRaysStar (P : Term signature → Prop) (s : RawStar signature) :
    RawStar signature :=
  listStar ((List.ofFn s.2).filter (fun t => decide (P t)) ++
    (List.ofFn s.2).filter (fun t => !decide (P t)))

/-- **Every star sorted.** -/
noncomputable def sortRays (P : Term signature → Prop) (Φ : RawConstellation signature) :
    RawConstellation signature :=
  fun k => (Φ k).map (sortRaysStar P)

open Classical in
/-- **The kept rays' list.** -/
theorem keepRays_eq {P : Term signature → Prop} {Φ : RawConstellation signature} {k : Nat}
    {s : RawStar signature} (hk : Φ k = some s) :
    keepRays P Φ k = some (listStar ((List.ofFn s.2).filter (fun t => decide (P t)))) := by
  unfold keepRays
  rw [hk]
  rfl

theorem sortRays_eq {P : Term signature → Prop} {Φ : RawConstellation signature} {k : Nat}
    {s : RawStar signature} (hk : Φ k = some s) : sortRays P Φ k = some (sortRaysStar P s) := by
  unfold sortRays
  rw [hk]
  rfl

open Classical in
/-- **Keeping the rays that satisfy `P` truncates the sorted stars**, when the others have no colour
of `S`. -/
theorem truncation_keepRays {P : Term signature → Prop} {S : Bool → Nat → Prop}
    (hP : ∀ t, ¬ P t → ¬ HasSelectedColour S t) (Φ : RawConstellation signature) :
    RawConstellation.Truncation (keepRays P Φ) (sortRays P Φ) S where
  occurs k := by
    unfold keepRays sortRays
    rw [Option.isSome_map, Option.isSome_map]
  sub {k p x} hx := by
    cases hk : Φ k with
    | none =>
        rw [rayRef_of_eq_none (by unfold keepRays; rw [hk]; rfl)] at hx
        cases hx
    | some s =>
        rw [rayRef_of_listStar (keepRays_eq hk)] at hx
        rw [rayRef_of_listStar (sortRays_eq hk), List.getElem?_append_left
          (List.getElem?_eq_some_iff.mp hx).1]
        exact hx
  back {k p x} hx hsel := by
    cases hk : Φ k with
    | none =>
        rw [rayRef_of_eq_none (by unfold sortRays; rw [hk]; rfl)] at hx
        cases hx
    | some s =>
        rw [rayRef_of_listStar (sortRays_eq hk)] at hx
        rw [rayRef_of_listStar (keepRays_eq hk)]
        by_cases hp : p < ((List.ofFn s.2).filter (fun t => decide (P t))).length
        · rwa [List.getElem?_append_left hp] at hx
        · exfalso
          rw [List.getElem?_append_right (by omega)] at hx
          have hmem := List.mem_of_getElem? hx
          have hnot := (List.mem_filter.mp hmem).2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hnot
          exact hP x hnot hsel

open Classical in
/-- The indices of a star, those whose ray satisfies `P` first. -/
noncomputable def sortOrder (P : Term signature → Prop) (s : RawStar signature) : List (Fin s.1) :=
  (List.finRange s.1).filter (fun q => decide (P (s.2 q))) ++
    (List.finRange s.1).filter (fun q => !decide (P (s.2 q)))

open Classical in
theorem map_sortOrder (P : Term signature → Prop) (s : RawStar signature) :
    (sortOrder P s).map s.2 = (List.ofFn s.2).filter (fun t => decide (P t)) ++
      (List.ofFn s.2).filter (fun t => !decide (P t)) := by
  unfold sortOrder
  rw [ofFn_eq_map_finRange, List.filter_map, List.filter_map, List.map_append]
  rfl

open Classical in
theorem mem_sortOrder (P : Term signature → Prop) (s : RawStar signature) (i : Fin s.1) :
    i ∈ sortOrder P s := by
  unfold sortOrder
  rw [List.mem_append, List.mem_filter, List.mem_filter]
  by_cases h : P (s.2 i)
  · exact .inl ⟨List.mem_finRange i, decide_eq_true h⟩
  · exact .inr ⟨List.mem_finRange i, by simp [h]⟩

open Classical in
theorem nodup_sortOrder (P : Term signature → Prop) (s : RawStar signature) :
    (sortOrder P s).Nodup := by
  unfold sortOrder
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).sublist List.filter_sublist,
    (List.nodup_finRange _).sublist List.filter_sublist, fun a ha b hb hab => ?_⟩
  subst hab
  have h₁ := (List.mem_filter.mp ha).2
  have h₂ := (List.mem_filter.mp hb).2
  rw [h₁] at h₂
  exact absurd h₂ (by decide)

open Classical in
theorem length_sortRaysStar (P : Term signature → Prop) (s : RawStar signature) :
    (sortRaysStar P s).1 = (sortOrder P s).length := by
  show ((List.ofFn s.2).filter (fun t => decide (P t)) ++
    (List.ofFn s.2).filter (fun t => !decide (P t))).length = _
  rw [← map_sortOrder, List.length_map]

open Classical in
/-- **Sorting is a change of presentation of a star**: the identity on variables, and the
permutation of the rays given by the sorted indices. -/
noncomputable def sortVariantMap (P : Term signature → Prop) (s : RawStar signature) :
    s.VariantMap (sortRaysStar P s) where
  rays :=
    { forward := fun i => ⟨(sortOrder P s).idxOf i, by
        rw [length_sortRaysStar]
        exact List.idxOf_lt_length_iff.mpr (mem_sortOrder P s i)⟩
      backward := fun j => (sortOrder P s)[j.val]'(by rw [← length_sortRaysStar]; exact j.isLt)
      leftInv := fun i => List.getElem_idxOf _
      rightInv := fun j => Fin.ext ((nodup_sortOrder P s).idxOf_getElem _ _) }
  permutation := VariablePermutation.identity
  maps i := by
    have hl : (sortOrder P s).idxOf i < ((sortOrder P s).map s.2).length := by
      rw [List.length_map]
      exact List.idxOf_lt_length_iff.mpr (mem_sortOrder P s i)
    show Term.rename VariablePermutation.identity.forward (s.2 i) =
      ((List.ofFn s.2).filter (fun t => decide (P t)) ++
        (List.ofFn s.2).filter (fun t => !decide (P t)))[(sortOrder P s).idxOf i]'(by
          rw [← map_sortOrder]; exact hl)
    rw [show VariablePermutation.identity.forward = id from rfl, Term.rename_id,
      ← List.getElem_of_eq (map_sortOrder P s) hl, List.getElem_map, List.getElem_idxOf]

theorem starAt_sortRays (P : Term signature → Prop) (Φ : RawConstellation signature)
    (o : Φ.Occurrence) (h : (sortRays P Φ o.val).isSome) :
    (sortRays P Φ).starAt ⟨o.val, h⟩ = sortRaysStar P (Φ.starAt o) := by
  unfold RawConstellation.starAt sortRays
  exact Option.get_map

/-- **Sorting is a change of presentation.** -/
noncomputable def sortRaysEquiv (P : Term signature → Prop) (Φ : RawConstellation signature) :
    Φ.PresentationEquiv (sortRays P Φ) where
  occurrence :=
    { forward := fun o => ⟨o.val, by unfold sortRays; rw [Option.isSome_map]; exact o.property⟩
      backward := fun o => ⟨o.val, by
        have h := o.property
        unfold sortRays at h
        rwa [Option.isSome_map] at h⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  star o := (sortVariantMap P (Φ.starAt o)).trans
    (RawStar.VariantMap.ofEq (starAt_sortRays P Φ o _).symm)

/-- **A union with a truncation is a truncation.** -/
theorem truncation_disjointUnion_left {R₁ R₂ : RawConstellation signature}
    {S : Bool → Nat → Prop} (h : RawConstellation.Truncation R₁ R₂ S)
    (T : RawConstellation signature) :
    RawConstellation.Truncation (T.disjointUnion R₁) (T.disjointUnion R₂) S where
  occurs k := by
    unfold RawConstellation.disjointUnion
    split
    · rfl
    · exact h.occurs _
  sub {k p x} hx := by
    rw [RawConstellation.rayRef_disjointUnion] at hx ⊢
    split at hx
    · rename_i hk
      rw [ite_eq_left hk]
      exact hx
    · rename_i hk
      rw [ite_eq_right hk]
      exact h.sub hx
  back {k p x} hx hsel := by
    rw [RawConstellation.rayRef_disjointUnion] at hx ⊢
    split at hx
    · rename_i hk
      rw [ite_eq_left hk]
      exact hx
    · rename_i hk
      rw [ite_eq_right hk]
      exact h.back hx hsel

end Sorting

/-! ## Erasing the plain rays -/

section Erase

/-- **`E Φ`: the plain rays of every star deleted**, every star kept, including those that are left
with no ray. -/
noncomputable abbrev erasePlain (Φ : RawConstellation signature) : RawConstellation signature :=
  keepRays (fun t => ¬ PlainTerm t) Φ

/-- A deleted ray is plain, so it has no selected colour. -/
theorem not_selected_of_not_not_plain {S : Bool → Nat → Prop} :
    ∀ t : Term signature, ¬ ¬ PlainTerm t → ¬ HasSelectedColour S t :=
  fun _ h => PlainTerm.not_hasSelectedColour (Classical.not_not.mp h)

variable {S : Bool → Nat → Prop}

/-- The union with `E Φ` truncates the union with `Φ` sorted. -/
theorem truncation_union_erasePlain (T Φ : RawConstellation signature) :
    RawConstellation.Truncation (T.disjointUnion (erasePlain Φ))
      (T.disjointUnion (sortRays (fun t => ¬ PlainTerm t) Φ)) S :=
  truncation_disjointUnion_left (truncation_keepRays not_selected_of_not_not_plain Φ) T

theorem singleClass_union_erasePlain_iff (T Φ : RawConstellation signature) :
    (T.disjointUnion Φ).SingleClass S ↔ (T.disjointUnion (erasePlain Φ)).SingleClass S := by
  rw [(truncation_union_erasePlain (S := S) T Φ).singleClass_iff]
  exact ⟨fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)),
    fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)).symm⟩

theorem finiteClasses_union_erasePlain_iff (T Φ : RawConstellation signature) :
    (T.disjointUnion Φ).FiniteClasses S ↔ (T.disjointUnion (erasePlain Φ)).FiniteClasses S := by
  rw [(truncation_union_erasePlain (S := S) T Φ).finiteClasses_iff]
  exact ⟨fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)),
    fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)).symm⟩

theorem atMostOnePartner_union_erasePlain_iff (T Φ : RawConstellation signature) :
    (T.disjointUnion Φ).AtMostOnePartner S ↔
      (T.disjointUnion (erasePlain Φ)).AtMostOnePartner S := by
  rw [(truncation_union_erasePlain (S := S) T Φ).atMostOnePartner_iff]
  exact ⟨fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)),
    fun h => h.of_presentationEquiv ((RawConstellation.PresentationEquiv.refl T).disjointUnion
      (sortRaysEquiv (fun t => ¬ PlainTerm t) Φ)).symm⟩

theorem supportBelow_union_erasePlain_iff (T Φ : RawConstellation signature) {N : Nat} :
    (T.disjointUnion Φ).SupportBelow N ↔ (T.disjointUnion (erasePlain Φ)).SupportBelow N := by
  have hocc : ∀ k, ((T.disjointUnion (erasePlain Φ)) k).isSome = ((T.disjointUnion Φ) k).isSome :=
    fun k => by
      unfold RawConstellation.disjointUnion
      split
      · rfl
      · unfold erasePlain keepRays
        rw [Option.isSome_map]
  exact ⟨fun hN i hi => hN i ((hocc i) ▸ hi), fun hN i hi => hN i ((hocc i).symm ▸ hi)⟩

theorem located_union_erasePlain_iff (L : StableSite → Prop) (T Φ : RawConstellation signature) :
    Located L (T.disjointUnion Φ) ↔ Located L (T.disjointUnion (erasePlain Φ)) := by
  constructor
  · intro h k p x hx
    rw [RawConstellation.rayRef_disjointUnion] at hx
    split at hx
    · rename_i hk
      exact h k p x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_left hk]; exact hx)
    · rename_i hk
      obtain ⟨-, q, hq⟩ := rayRef_keepRays hx
      exact h k q x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_right hk]; exact hq)
  · intro h k p x hx
    by_cases hpl : PlainTerm x
    · exact .inr hpl
    · rw [RawConstellation.rayRef_disjointUnion] at hx
      split at hx
      · rename_i hk
        exact h k p x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_left hk]; exact hx)
      · rename_i hk
        obtain ⟨p', hp'⟩ := rayRef_keepRays_of (P := fun t => ¬ PlainTerm t) hx hpl
        exact h k p' x (by rw [RawConstellation.rayRef_disjointUnion, ite_eq_right hk]; exact hp')

/-- **The universe does not see the plain rays of a member of a union.** -/
theorem universe_union_erasePlain_iff (L : StableSite → Prop) (T Φ : RawConstellation signature) :
    Universe L (T.disjointUnion Φ) ↔ Universe L (T.disjointUnion (erasePlain Φ)) := by
  constructor
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, hloc⟩
    exact ⟨⟨⟨N, (supportBelow_union_erasePlain_iff T Φ).mp hN⟩,
      (atMostOnePartner_union_erasePlain_iff T Φ).mp hone,
      (finiteClasses_union_erasePlain_iff T Φ).mp hf⟩,
      (located_union_erasePlain_iff L T Φ).mp hloc⟩
  · rintro ⟨⟨⟨N, hN⟩, hone, hf⟩, hloc⟩
    exact ⟨⟨⟨N, (supportBelow_union_erasePlain_iff T Φ).mpr hN⟩,
      (atMostOnePartner_union_erasePlain_iff T Φ).mpr hone,
      (finiteClasses_union_erasePlain_iff T Φ).mpr hf⟩,
      (located_union_erasePlain_iff L T Φ).mpr hloc⟩

/-- **Orthogonality to any test does not see the plain rays**: the universe and the number of
classes are those of `E Φ`. Plain rays never link. -/
theorem orthogonal_erasePlain_iff (L : StableSite → Prop) (T Φ : RawConstellation signature) :
    Orthogonal L T Φ ↔ Orthogonal L T (erasePlain Φ) :=
  and_congr (universe_union_erasePlain_iff L T Φ) (singleClass_union_erasePlain_iff T Φ)

/-- **Nor does the universe.** -/
theorem universe_erasePlain_iff (L : StableSite → Prop) (Φ : RawConstellation signature) :
    Universe L Φ ↔ Universe L (erasePlain Φ) := by
  have e₁ := RawConstellation.disjointUnion_empty_left Φ
  have e₂ := RawConstellation.disjointUnion_empty_left (erasePlain Φ)
  constructor
  · intro h
    exact ((universe_union_erasePlain_iff L _ Φ).mp (h.of_equiv (fun _ h => h) e₁.symm)).of_equiv
      (fun _ h => h) e₂
  · intro h
    exact ((universe_union_erasePlain_iff L _ Φ).mpr (h.of_equiv (fun _ h => h) e₂.symm)).of_equiv
      (fun _ h => h) e₁

/-- **Membership does not see the plain rays**: `placed Θ Φ ↔ placed Θ (E Φ)`. -/
theorem placed_erasePlain_iff (Θ : Placement) (Φ : RawConstellation signature) :
    placed Θ Φ ↔ placed Θ (erasePlain Φ) :=
  and_congr (universe_erasePlain_iff _ Φ)
    (forall_congr' fun T => imp_congr Iff.rfl (orthogonal_erasePlain_iff _ T Φ))

end Erase

/-! ## Arrows, admissibility and the plain rays -/

section Admissibility

variable {Θ : Placement} {Φ : RawConstellation signature} {C : Formula} {w : SequentVertex}

/-- **Admissibility at an entry does not see the plain rays**: it asks for site rays, and a site ray
is not plain (`hasSiteRay_keepRays_notPlain`). -/
theorem admissibleAt_erasePlain_iff : AdmissibleAt C w (erasePlain Φ) ↔ AdmissibleAt C w Φ := by
  constructor
  · intro h
    exact ⟨fun π hπ => And.intro hπ (hasSiteRay_keepRays_notPlain.mp (h.complete π hπ).2),
      fun π hπ hr => h.rightSigns π hπ (hasSiteRay_keepRays_notPlain.mpr hr)⟩
  · intro h
    exact ⟨fun π hπ => And.intro hπ (hasSiteRay_keepRays_notPlain.mpr (h.complete π hπ).2),
      fun π hπ hr => h.rightSigns π hπ (hasSiteRay_keepRays_notPlain.mp hr)⟩

/-- **Nor does being an arrow** (`placed_erasePlain_iff`). -/
theorem isArrow_erasePlain_iff : IsArrow Θ (erasePlain Φ) ↔ IsArrow Θ Φ :=
  ⟨fun h => ⟨h.apart, (placed_erasePlain_iff Θ Φ).mpr h.mem⟩,
    fun h => ⟨h.apart, (placed_erasePlain_iff Θ Φ).mp h.mem⟩⟩

/-- **Nor being an admissible arrow.** -/
theorem isAdmissibleArrow_erasePlain_iff :
    IsAdmissibleArrow Θ (erasePlain Φ) ↔ IsAdmissibleArrow Θ Φ :=
  ⟨fun h => ⟨isArrow_erasePlain_iff.mp h.arrow,
      fun c hc => admissibleAt_erasePlain_iff.mp (h.admissible c hc)⟩,
    fun h => ⟨isArrow_erasePlain_iff.mpr h.arrow,
      fun c hc => admissibleAt_erasePlain_iff.mpr (h.admissible c hc)⟩⟩

end Admissibility

end TranscendentalSyntax.MLL.LocalisedStellar
