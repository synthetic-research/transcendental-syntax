import TranscendentalSyntax.SplittingTensor

/-!
# Eligible proof structures transferred to complete typed linkings

Preserving the stable vehicle and `CorrectMIX`: an observational representation at these two
observables, not an isomorphism of `ProofStructure` data, of positions or of switching graphs.
`correctMIX_eq` is basis-free, but its proof goes through #319's located-test characterisation
(#292's counting-classes linear pole), so the transferred syntactic iff is not proof-theoretically
independent of that bridge; a direct switching-graph correspondence through #216's names would be
the source-independent alternative, and is not given here.

The representation that #323's review (section 4) asked for in #58's C3 programme: #315's
`structureOf Γ L` places one axiom per pair of a linking `L` on `Γ`'s syntax trees, numbered in a
fixed way, and #323's, #325's and #327's results are stated for those structures only. Here a structure of
the library (`ProofStructure`), built in any way, is read as one of them. What is proved is about
the library's `ProofStructure`, `CorrectMIX` and `structureOf`; the semantic corollaries are a
reconstruction (#58's evidence label 6).

**Eligible.** A structure `p` that is well formed (the library's reading of ES2022 Def 4.1), cut-free, and well typed by some
`label` with the conclusions labelled `Γ` (`p.conclusions.map label = Γ`). Its positions may be any
`Fin n`, numbered in any order, with positions that are not live, and its links in any order.

**The linking of a structure** (`ProofStructure.linkingOf`). Each axiom `(u, v)` of `p` gives the
pair of #216's names of its ends, `(nameOf u, nameOf v)`, the end labelled by a positive atom first
(`orientPositive`); in the axioms' order. `ProofStructure.axiomLinking` keeps each axiom's own
orientation.
- **It is a linking of `⊢ Γ`** (`ProofStructure.isLinking_linkingOf`): the names of the axioms' ends
  are a permutation of the leaves of `Γ`. They are distinct, since each live position is the target
  of one link only and #216's names are injective on live positions; each names a leaf, since an
  axiom's end is labelled by an atom (#314's `nameOf_isVertex`); and each leaf names a live position
  (#216's `exists_name?_of_isVertex`) that no tensor or par link concludes, since its label is
  atomic, so an axiom's end.
- **It joins dual atoms of `Γ`** (`ProofStructure.joinsDual_linkingOf`), by the typing.

**The representation.**
- **The vehicle** (`ProofStructure.stableVehicle_eq_axiomLinking`): `p`'s stable vehicle (#294) is
  `linkingVehicle (axiomLinking p)`, an equality: each axiom's end has the address site of its name.
  So it presents `linkingVehicle (linkingOf p label)`
  (`ProofStructure.stableVehicle_presentationEquivalent`), the pairs being reoriented.
- **Correctness** (`ProofStructure.correctMIX_eq`): `p.CorrectMIX = (structureOf Γ (linkingOf p
  label)).CorrectMIX`. Both sides are, by #319's `correctMIX_iff_orthogonalLinearAt_leafSites` and
  `correctMIX_iff_orthogonalLinearAt_of_linking`, the same condition on one vehicle: orthogonality
  (#292's `O_L`) to every located switching test of `⊢ Γ`, at `Γ`'s leaf sites. That condition is
  on constellations, with no basis and no behaviour; but the equality is not proved by an
  isomorphism of switching graphs, which is not constructed here.

**Consequences.**
- **Derivations** (syntax, no basis; `ProofStructure.correctMIX_of_linkEquiv`,
  `ProofStructure.exists_derivation_of_correctMIX`, `ProofStructure.correctMIX_iff_derivable`):
  #325's correctness of derivations and #327's sequentialisation for all of cut-free MLL+MIX,
  for `p`. An eligible structure with nonempty conclusions `Γ` is `CorrectMIX` exactly when its
  linking is that of a cut-free MLL+MIX derivation of `⊢ Γ`, up to the orientation and the order of
  its pairs. (Only the transfer `correctMIX_eq` goes through constellations, as said above.)
- **Membership** (a reconstruction, #58's evidence label 6: in #292's linear base at the stable
  sites, counting classes, on the library's ray-injective execution, which ES2022 Def 2.16 does not
  ask for, over #302's located bases realising every atomic axiom). With #321's soundness, `p`'s
  stable vehicle lies in `⟦⊢ Γ⟧` when its linking is a derivation's
  (`LocatedBasis.stableVehicle_mem_of_linkEquiv`), so whenever `p` is `CorrectMIX` with nonempty
  conclusions (`LocatedBasis.stableVehicle_mem_of_correctMIX`). Over a basis that also meets #307's
  atomic test condition, membership is correctness and derivability
  (`LocatedBasis.stableVehicle_mem_iff_correctMIX`, `LocatedBasis.stableVehicle_mem_iff_derivable`).

**Not claimed.** ES2022 Thms 4.25 and 4.26 (certifiability) and Figure 24's translation:
`structureOf Γ L` is #315's structure, not shown to be the figure's. MLL without MIX
(connectedness); structures with cuts; the empty sequent (`Γ = []`); an isomorphism of
`ProofStructure`s between `p` and `structureOf Γ (linkingOf p label)` (the two transfer facts above
are what is proved); ES2022 Thm 6.7 as printed.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

namespace ProofStructure

variable {n : Nat} (p : ProofStructure n)

/-- **An axiom with its positive end first**: reversed when its first end is labelled by a
negative atom. -/
def orientPositive (label : Fin n → Formula) (e : Edge n) : Edge n :=
  match label e.1 with
  | .negAtom _ => (e.2, e.1)
  | _ => e

/-- **The names of an edge's ends** (#216). -/
noncomputable def namePair (e : Edge n) : SequentVertex × SequentVertex :=
  (p.nameOf e.1, p.nameOf e.2)

/-- **The axioms' names**: each axiom as the pair of the names of its ends, in its own
orientation, in the axioms' order. -/
noncomputable def axiomLinking : Links := p.axioms.map p.namePair

/-- **The linking of a structure**: each axiom as the pair of the names of its ends, the end
labelled by a positive atom first, in the axioms' order. -/
noncomputable def linkingOf (label : Fin n → Formula) : Links :=
  (p.axioms.map (orientPositive label)).map p.namePair

variable {p}

theorem orientPositive_cases (label : Fin n → Formula) (e : Edge n) :
    orientPositive label e = e ∨ orientPositive label e = (e.2, e.1) := by
  unfold orientPositive
  split
  · exact .inr rfl
  · exact .inl rfl

/-- **The linking reorients the axioms' names.** -/
theorem reorient_linkingOf (label : Fin n → Formula) :
    Reorient p.axiomLinking (p.linkingOf label) := by
  unfold axiomLinking linkingOf
  induction p.axioms with
  | nil => exact .nil
  | cons e es ih =>
      refine .cons ?_ ih
      rcases orientPositive_cases label e with h | h <;> rw [h]
      · exact .inl rfl
      · exact .inr rfl

/-- **The ends of the linking are the names of the axioms' ends.** -/
theorem ends_linkingOf_perm (label : Fin n → Formula) :
    ((p.linkingOf label).flatMap fun e => [e.1, e.2]).Perm (p.axiomEnds.map p.nameOf) := by
  unfold linkingOf axiomEnds
  induction p.axioms with
  | nil => exact .nil
  | cons e es ih =>
      simp only [List.map_cons, List.flatMap_cons, List.map_append]
      refine List.Perm.append ?_ ih
      rcases orientPositive_cases label e with h | h <;> rw [h]
      · exact .refl _
      · exact .swap _ _ _

variable (hwf : p.WellFormed = true) {label : Fin n → Formula} (hty : p.WellTyped label = true)

theorem mem_axiomEnds {v : Fin n} : v ∈ p.axiomEnds ↔ ∃ e ∈ p.axioms, v = e.1 ∨ v = e.2 := by
  unfold axiomEnds
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]

include hwf in
/-- **Each position is the end of one axiom at most, once.** -/
theorem axiomEnds_nodup : p.axiomEnds.Nodup := by
  refine List.nodup_iff_count_of_mem.mpr fun v hv => ?_
  have hc := (counts_of_live hwf (live_of_mem_axiomEnds hwf hv)).1
  have hpos := List.count_pos_iff.mpr hv
  rw [introCount_eq_sum, sum_map_endCount] at hc
  unfold axiomEnds at hpos ⊢
  omega

include hwf hty in
/-- **An axiom's end has an address, and is named by it.** -/
theorem address_of_mem_axiomEnds {v : Fin n} (hv : v ∈ p.axiomEnds) :
    ∃ c π, p.address? v = some (c, π) ∧ p.nameOf v = (p.conclusions.idxOf c, π) := by
  have hs := name?_isSome hwf hty (live_of_mem_axiomEnds hwf hv)
  unfold name? at hs
  simp only [Option.isSome_map] at hs
  obtain ⟨⟨c, π⟩, hc⟩ := Option.isSome_iff_exists.mp hs
  have ha : p.address? v = some (c, π) := by
    unfold address?
    rw [isAtom_of_mem_axiomEnds hv]
    exact hc
  exact ⟨c, π, ha, nameOf_eq (name?_of_address ha)⟩

include hwf hty in
/-- **The stable star of an axiom is the link star of its ends' names.** -/
theorem stableAxiomStar?_eq {e : Edge n} (he : e ∈ p.axioms) :
    p.stableAxiomStar? e = some (linkStar (p.nameOf e.1) (p.nameOf e.2)) := by
  obtain ⟨c₁, π₁, h₁, n₁⟩ := address_of_mem_axiomEnds hwf hty (mem_axiomEnds.mpr ⟨e, he, .inl rfl⟩)
  obtain ⟨c₂, π₂, h₂, n₂⟩ := address_of_mem_axiomEnds hwf hty (mem_axiomEnds.mpr ⟨e, he, .inr rfl⟩)
  simp only [stableAxiomStar?, h₁, h₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
    n₁, n₂]
  rfl

include hwf hty in
/-- **The stable vehicle of an eligible structure is the vehicle of its axioms' names**: an
equality, in the axioms' order and orientation. -/
theorem stableVehicle_eq_axiomLinking : p.stableVehicle? = some (linkingVehicle p.axiomLinking) := by
  have h := EtaStructure.mapM_map_some (h := fun e => e) (f := p.stableAxiomStar?)
    (g := fun e => linkStar (p.nameOf e.1) (p.nameOf e.2)) p.axioms
    (fun e he => stableAxiomStar?_eq hwf hty he)
  rw [List.map_id'] at h
  unfold stableVehicle?
  rw [h]
  simp only [Option.map_some, linkingVehicle, axiomLinking, List.map_map]
  rfl

include hwf hty in
/-- **The stable vehicle presents the vehicle of the linking.** -/
theorem stableVehicle_presentationEquivalent {V : RawConstellation signature}
    (hV : p.stableVehicle? = some V) : V.PresentationEquivalent (linkingVehicle (p.linkingOf label)) := by
  rw [stableVehicle_eq_axiomLinking hwf hty, Option.some.injEq] at hV
  subst hV
  exact (reorient_linkingOf label).presentationEquivalent

variable (hcut : p.cuts = []) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)

include hty in
theorem wellTyped_axiom {e : Edge n} (he : e ∈ p.axioms) :
    (label e.1).IsAtomic = true ∧ label e.2 = (label e.1).dual := by
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  exact hty.1.1.1 e he

include hwf hcut hty hΓ in
/-- **The names of the axioms' ends are the leaves of `Γ`.** -/
theorem mem_names_iff {x : SequentVertex} :
    x ∈ p.axiomEnds.map p.nameOf ↔ x ∈ leafVertices Γ 0 := by
  rw [mem_leafVertices_iff]
  constructor
  · intro hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
    exact ⟨label v, nameOf_isVertex hwf hcut hty hΓ (live_of_mem_axiomEnds hwf hv),
      isAtomic_label_of_isAtom hty (isAtom_of_mem_axiomEnds hv)⟩
  · rintro ⟨C, hx, hC⟩
    obtain ⟨v, hv, hname, hlab⟩ := exists_name?_of_isVertex hwf hty hΓ hx
    refine List.mem_map.mpr ⟨v, ?_, nameOf_eq hname⟩
    cases hi : p.introducer? v with
    | none =>
        have ha := isAtom_of_introducer?_eq_none hwf hv hi
        unfold IsAtom at ha
        obtain ⟨e, he, hve⟩ := List.any_eq_true.mp ha
        simp only [Bool.or_eq_true, beq_iff_eq] at hve
        refine mem_axiomEnds.mpr ⟨e, he, ?_⟩
        rcases hve with h | h
        · exact .inl h.symm
        · exact .inr h.symm
    | some l =>
        obtain ⟨hl, hlp⟩ := introducer?_spec hi
        simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
        rcases List.mem_append.mp hl with hl | hl
        · have := hty.1.1.2 l hl
          rw [hlp, hlab] at this
          subst this
          cases hC
        · have := hty.1.2 l hl
          rw [hlp, hlab] at this
          subst this
          cases hC

include hwf hcut hty hΓ in
/-- **The linking of an eligible structure is a linking of `⊢ Γ`**: the names of its axioms' ends
are a permutation of the leaves of `Γ`. -/
theorem isLinking_linkingOf : IsLinking Γ (p.linkingOf label) := by
  refine (ends_linkingOf_perm label).trans ((List.perm_ext_iff_of_nodup ?_
    (leafVertices_nodup Γ 0)).mpr fun x => mem_names_iff hwf hty hcut hΓ)
  exact nodup_map_of_inj' (axiomEnds_nodup hwf) fun u hu v hv h =>
    nameOf_inj hwf hcut hty (live_of_mem_axiomEnds hwf hu) (live_of_mem_axiomEnds hwf hv) h
where
  nodup_map_of_inj' {l : List (Fin n)} (hl : l.Nodup) {f : Fin n → SequentVertex}
      (hf : ∀ u ∈ l, ∀ v ∈ l, f u = f v → u = v) : (l.map f).Nodup :=
    List.pairwise_map.mpr (hl.imp_of_mem fun hu hv hne e => hne (hf _ hu _ hv e))

include hwf hcut hty hΓ in
/-- **The linking of an eligible structure joins dual atoms of `Γ`**, its positive end first. -/
theorem joinsDual_linkingOf : JoinsDual Γ (p.linkingOf label) := by
  intro f hf
  unfold linkingOf at hf
  rw [List.map_map] at hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
  obtain ⟨hat, hdual⟩ := wellTyped_axiom hty he
  have hl := ((wellFormed_iff p).mp hwf).2.1 e he
  have v₁ := nameOf_isVertex hwf hcut hty hΓ hl.1
  have v₂ := nameOf_isVertex hwf hcut hty hΓ hl.2
  simp only [Function.comp_apply, orientPositive]
  split
  · rename_i i h
    rw [h] at hdual v₁
    rw [hdual] at v₂
    exact ⟨.atom i, v₂, rfl, v₁⟩
  · rw [hdual] at v₂
    exact ⟨label e.1, v₁, hat, v₂⟩

variable {V : RawConstellation signature} (hV : p.stableVehicle? = some V)

include hwf hcut hty hΓ hV in
/-- **An eligible structure is `CorrectMIX` exactly when the structure of its linking is**
(`structureOf Γ (linkingOf p label)`, #315). Both are orthogonality of the vehicle to every
located switching test of `⊢ Γ` at `Γ`'s leaf sites (#319): a condition on constellations, with no
basis or behaviour, through which the equality is proved; no isomorphism of switching graphs is
constructed. -/
theorem correctMIX_eq :
    p.CorrectMIX = (structureOf Γ (p.linkingOf label)).CorrectMIX := by
  rw [Bool.eq_iff_iff, correctMIX_iff_orthogonalLinearAt_leafSites hwf hcut hty hΓ hV,
    correctMIX_iff_orthogonalLinearAt_of_linking (isLinking_linkingOf hwf hty hcut hΓ)
      (stableVehicle_presentationEquivalent hwf hty hV)]

/-! ## Derivations -/

include hwf hcut hty hΓ hV in
/-- **A structure whose linking is a derivation's is `CorrectMIX`**: if the linking of an eligible
structure is that of a cut-free MLL+MIX derivation of `⊢ Γ`, up to the orientation and the order
of its pairs, the structure is `CorrectMIX` (#325, transferred by `correctMIX_eq`). -/
theorem correctMIX_of_linkEquiv (d : Derivation Γ) (hdL : LinkEquiv d.linking (p.linkingOf label)) :
    p.CorrectMIX = true := by
  rw [correctMIX_eq hwf hty hcut hΓ hV]
  exact d.correctMIX_of_linkEquiv (isLinking_linkingOf hwf hty hcut hΓ)
    (joinsDual_linkingOf hwf hty hcut hΓ) hdL

include hwf hcut hty hΓ hV in
/-- **Sequentialisation of eligible structures**: an eligible `CorrectMIX` structure with
nonempty conclusions `Γ` has its linking from a cut-free MLL+MIX derivation of `⊢ Γ`, up to the
orientation and the order of its pairs. #327's `exists_derivation_of_correctMIX`, for all
formulas, transferred by `correctMIX_eq`. -/
theorem exists_derivation_of_correctMIX (hne : Γ ≠ []) (hc : p.CorrectMIX = true) :
    ∃ d : Derivation Γ, LinkEquiv d.linking (p.linkingOf label) :=
  MLL.exists_derivation_of_correctMIX hne (isLinking_linkingOf hwf hty hcut hΓ)
    (joinsDual_linkingOf hwf hty hcut hΓ) (by rw [← correctMIX_eq hwf hty hcut hΓ hV]; exact hc)

include hwf hcut hty hΓ hV in
/-- **The eligible `CorrectMIX` structures are those whose linking is derivable**, for nonempty
`Γ`: on the syntax, with #325's correctness of derivations and #327's sequentialisation,
transferred by `correctMIX_eq`. -/
theorem correctMIX_iff_derivable (hne : Γ ≠ []) :
    p.CorrectMIX = true ↔ ∃ d : Derivation Γ, LinkEquiv d.linking (p.linkingOf label) :=
  ⟨exists_derivation_of_correctMIX hwf hty hcut hΓ hV hne,
    fun ⟨d, hdL⟩ => correctMIX_of_linkEquiv hwf hty hcut hΓ hV d hdL⟩

end ProofStructure

/-! ## Membership in the located linear semantics -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)
  (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle)
  {n : Nat} {p : ProofStructure n} (hwf : p.WellFormed = true) (hcut : p.cuts = [])
  {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
  (hΓ : p.conclusions.map label = Γ) {V : RawConstellation signature}
  (hV : p.stableVehicle? = some V)

include hwf hty hV in
/-- **Membership does not see the representation**: the stable vehicle of an eligible structure
lies in `⟦⊢ Γ⟧` exactly when the vehicle of its linking does (presentation, #311's
`EtaStructure.carrier_congr`). -/
theorem stableVehicle_mem_iff_linkingVehicle :
    (Ω.sequent Γ).carrier V ↔ (Ω.sequent Γ).carrier (linkingVehicle (p.linkingOf label)) :=
  let ⟨e⟩ := ProofStructure.stableVehicle_presentationEquivalent hwf hty hV
  EtaStructure.carrier_congr baseUniverse_linearBase _ e

include hax hwf hty hV in
/-- **Soundness for an eligible structure whose linking is a derivation's** (a reconstruction,
#58's evidence label 6: linear base, stable sites, counting classes, ray-injective execution): over
a located basis of the linear base that realises every atomic axiom, if the linking of an eligible
structure is that of a cut-free MLL+MIX derivation of `⊢ Γ`, up to the orientation and the order of
its pairs, its stable vehicle lies in `⟦⊢ Γ⟧`. By #321's soundness, and presentation. -/
theorem stableVehicle_mem_of_linkEquiv (d : Derivation Γ)
    (hdL : LinkEquiv d.linking (p.linkingOf label)) : (Ω.sequent Γ).carrier V := by
  obtain ⟨e⟩ := linkingVehicle_presentationEquivalent hdL
  exact (Ω.stableVehicle_mem_iff_linkingVehicle hwf hty hV).mpr
    ((EtaStructure.carrier_congr baseUniverse_linearBase _ e).mp (Ω.vehicle_mem hax d))

include hax hwf hcut hty hΓ hV in
/-- **Soundness for every eligible `CorrectMIX` structure** (a reconstruction, as above): over a
located basis of the linear base that realises every atomic axiom, the stable vehicle of an
eligible `CorrectMIX` structure with nonempty conclusions `Γ` lies in `⟦⊢ Γ⟧`. By #327's
sequentialisation and #321's soundness, through the representation. -/
theorem stableVehicle_mem_of_correctMIX (hne : Γ ≠ []) (hc : p.CorrectMIX = true) :
    (Ω.sequent Γ).carrier V :=
  let ⟨d, hdL⟩ := ProofStructure.exists_derivation_of_correctMIX hwf hty hcut hΓ hV hne hc
  Ω.stableVehicle_mem_of_linkEquiv hax hwf hty hV d hdL

include hax hwf hcut hty hΓ hV in
/-- **Membership is correctness for eligible structures** (a reconstruction, as above): over a
located basis of the linear base that realises every atomic axiom and meets #307's atomic test
condition, the stable vehicle of an eligible structure with nonempty conclusions `Γ` lies in
`⟦⊢ Γ⟧` exactly when the structure is `CorrectMIX`. #327's
`LocatedBasis.linkingVehicle_mem_iff_correctMIX`, through the representation. -/
theorem stableVehicle_mem_iff_correctMIX (hΩ : Ω.AtomicTestCondition) (hne : Γ ≠ []) :
    (Ω.sequent Γ).carrier V ↔ p.CorrectMIX = true := by
  rw [Ω.stableVehicle_mem_iff_linkingVehicle hwf hty hV,
    Ω.linkingVehicle_mem_iff_correctMIX hΩ hax hne (ProofStructure.isLinking_linkingOf hwf hty hcut hΓ)
      (ProofStructure.joinsDual_linkingOf hwf hty hcut hΓ),
    ← ProofStructure.correctMIX_eq hwf hty hcut hΓ hV]

include hax hwf hcut hty hΓ hV in
/-- **Membership is derivability for eligible structures** (a reconstruction, as above), over a
basis as in `stableVehicle_mem_iff_correctMIX`: the stable vehicle of an eligible structure with
nonempty conclusions `Γ` lies in `⟦⊢ Γ⟧` exactly when its linking is that of a cut-free MLL+MIX
derivation of `⊢ Γ`, up to the orientation and the order of its pairs. -/
theorem stableVehicle_mem_iff_derivable (hΩ : Ω.AtomicTestCondition) (hne : Γ ≠ []) :
    (Ω.sequent Γ).carrier V ↔ ∃ d : Derivation Γ, LinkEquiv d.linking (p.linkingOf label) :=
  (Ω.stableVehicle_mem_iff_correctMIX hax hwf hcut hty hΓ hV hΩ hne).trans
    (ProofStructure.correctMIX_iff_derivable hwf hty hcut hΓ hV hne)

end LocatedBasis

end TranscendentalSyntax.MLL
