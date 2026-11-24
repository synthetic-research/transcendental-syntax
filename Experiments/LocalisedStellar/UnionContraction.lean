import Experiments.LocalisedStellar.ForestContraction
import Experiments.LocalisedStellar.SiteColours
import TranscendentalSyntax.DependencyContractionLift

/-!
# The localised stellar model: contracting a forest beside a context

How the links of a union `R ⊎ u` become those of its partial execution, in the localised stellar
model ((V0) in #58, C3). `R` is a solvable forest for the colours of the sites of `L₁`, and the
context `u` has no ray of them: `R` is executed for these colours and `u` is left alone. Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022
as printed; (c) stays the established reconstruction in the main library.

**Notation**, here and in the modules that use this one. `Fr = R.freeRayExecution (siteColours L₁)`
is the main library's free-ray presentation of the execution of `R` for the colours of `L₁`: one
star per class, with the class's free rays uninstantiated. `Ψ = contracted hMGU R (siteColours L₁)`
is the contracted constellation (`LocalisedStellar.ForestContraction`): the same stars, with the
free rays under the classes' principal solutions.

**What it proves.**
- *Included links* (over any signature and colours). When every link of `Φ` is a link of `Φ'` at the
  same references, at most one partner per ray passes from `Φ'` to `Φ`
  (`atMostOnePartner_of_linkedRefs`). If also `Φ` has a ray wherever `Φ'` has one, every star of `Φ`
  reaches every star, and `Φ'` is acyclic, then the links are the same
  (`linkedRefs_of_connected_of_acyclic`).
- *`R ⊎ u` contracts to `Fr ⊎ u`* (`unionContraction`), in the sense of the main library's
  `Contraction`, with the colours of `L₁` internal. A ray with no colour of `L₁` goes to its
  reference in `Fr ⊎ u` (`unionRef`), and a star to the star of its class (`unionIndex`). Every link
  of `Fr ⊎ u` lifts (`unionContraction_lifts`), and each class is connected
  (`unionContraction_connected`), so acyclicity is the same on both sides:
  ```lean
  theorem dependencyAcyclic_freeRayExecution_union_iff :
      DependencyAcyclic (R.disjointUnion u) selectStable ↔
        DependencyAcyclic ((R.freeRayExecution (siteColours L₁)).disjointUnion u) selectStable
  ```
  At most one partner per ray and reach pass both ways (`atMostOnePartner_freeRayExecution_union`,
  `atMostOnePartner_of_freeRayExecution_union`, `linkReach_freeRayExecution_union`,
  `linkReach_of_freeRayExecution_union`).
- *`Ψ ⊎ u` has instances of the rays of `Fr ⊎ u`*: the same stars, and plain instances at the same
  references (`contracted_union_isSome_iff`, `contracted_union_rayRef_of_freeRayExecution`,
  `freeRayExecution_union_rayRef_of_contracted`). So every link of `Ψ ⊎ u` is a link of `Fr ⊎ u`
  (`freeRayExecution_union_linkedRefs_of_contracted`). The converse is not proved here: a link is
  lost when the instances of its rays do not unify. `LocalisedStellar.ForestExecution` has
  conditions under which none is lost.
- *Location.* `Ψ` is located where `R` is (`contracted_located`), and its rays with a colour of `L₁`
  have no partner in `Ψ ⊎ u` (`leftover_not_dual`), whatever the links of `R`.
- *Principal instances.* A ray of `R ⊎ u` with no colour of `L₁` has, at its reference in `Ψ ⊎ u`,
  its instance under `unionSubst`: the principal substitution of its star for a star of `R`, the
  identity for a star of `u` (`contracted_union_rayRef_unionRef`).

**The proof** (#58 issuecomment-7124715434, §3, and issuecomment-7127004433). The links for the
colours of `L₁` are inside `R`; the others join free rays of `R` and rays of `u`. A free ray of `R`
has one place in `Fr`, at the code of its star's class (`freeRayRef_inj`, `exists_freeRayRef`),
which gives the maps of the contraction, and a link of `Fr ⊎ u` at a ray of `L₁` would be a link of
`R` at a free ray. The main library's `Contraction.dependencyAcyclic_iff` gives the acyclicity. For
the included links, a link of `Φ'` missing from `Φ`, closed by a path of `Φ` between its ends, would
be a cycle of `Φ'` (the main library's `DependencyAcyclic.not_linkReach_of_omitted_link`).

**Its contract here** (stated in full in `LocalisedStellar.Core`).
- Item 1 [H3]: the correct saturated classes of the library's ray-injective execution, through
  `LocalisedStellar.ForestContraction`, and the dependency graph for `selectStable`, its acyclicity
  and its reach.
- Item 2 [H4]: located rays and their links, through `LocalisedStellar.SiteColours`.
No universe, orthogonality, behaviour or test enters. Most general unifiers (`hMGU`) are used where
`Ψ` is mentioned, so not in the contraction of `R ⊎ u` to `Fr ⊎ u`.

**Changes from the research proofs.** The statements are those of the probes, with these renamings:
`rayRef_disjointUnion_even`, `rayRef_disjointUnion_odd`, `rayRef_disjointUnion_of_even`,
`rayRef_disjointUnion_of_odd`, `isSome_disjointUnion_of_even` and `isSome_disjointUnion_of_odd` (the
probe's `rayRef_union_even`, `rayRef_union_odd`, `rayRef_union_of_even`, `rayRef_union_of_odd`,
`isSome_union_of_even` and `isSome_union_of_odd`), `classRef`, `classIndex`, `unionRef` and
`unionIndex` (`refR`, `starR`, `refF` and `starOcc`), with their lemmas,
`rayRef_left_of_siteColours` (`internal_even`), `internallyJoined_of_linkReach`
(`internallyJoined_of_reach`), `unionContraction`, `unionContraction_lifts` and
`unionContraction_connected` (`contraction`, `lifts` and `connected`),
`exists_ref_of_freeRayExecution_union` (`exists_origin`),
`dependencyAcyclic_freeRayExecution_union_iff` (`acyclic_iff`),
`atMostOnePartner_freeRayExecution_union` and `atMostOnePartner_of_freeRayExecution_union`
(`hc_atMostOnePartner` and `f_atMostOnePartner`), `linkReach_freeRayExecution_union` and
`linkReach_of_freeRayExecution_union` (`hc_linkReach` and `f_linkReach`),
`linkReach_of_unionIndex_eq` (`linkReach_of_starOcc`),
`contracted_union_rayRef_of_freeRayExecution`, `freeRayExecution_union_rayRef_of_contracted`,
`freeRayExecution_union_linkedRefs_of_contracted` and `contracted_union_isSome_iff`
(`g_rayRef_of_hc`, `hc_rayRef_of_g`, `hc_linkedRefs_of_g` and `isSome_g_iff`), `leftover_not_dual`
(`leftover_noPartner`), `unionSubst` and `plainTerm_unionSubst` (`thetaF` and `thetaF_plain`), and
`contracted_union_rayRef_unionRef` (`g_rayRef_refF`). The probe's `starF`, which is `unionIndex` at
the star of a reference, is written out, in `unionContraction`, `unionContraction_connected` and
`unionRef_of_external`. `unionSubst` is defined from `principalSubst`, which the probe's `thetaF`
repeats, and `unionSubst_of_even` and `unionSubst_of_odd` replace `thetaF_even` and `thetaF_odd`.

**Scope.** Located constellations of `LocalisedStellar.Core`, under the library's ray-injective
execution. Not ES2022 as printed, and no equivalence with ES2022's semantics is claimed.

**Not here.** That the one class of `R ⊎ u` is kept by `Ψ ⊎ u`, and comes back from it:
`LocalisedStellar.ForestExecution`. Statements of the research probe
`Probe/TreeExecutionContraction.lean`, and of `Probe/TreeExecutionStructure.lean` for the location
and the leftover rays (branch `research/c3-v0-formula-associativity`, unchanged).
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Unions, by reference -/

section Union

variable {σ : Signature} {Φ Φ' : RawConstellation σ}

/-- The rays of a union at an even star. -/
theorem rayRef_disjointUnion_even (i p : Nat) :
    (Φ.disjointUnion Φ').rayRef (2 * i) p = Φ.rayRef i p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left (by omega), show 2 * i / 2 = i by omega]

/-- The rays of a union at an odd star. -/
theorem rayRef_disjointUnion_odd (i p : Nat) :
    (Φ.disjointUnion Φ').rayRef (2 * i + 1) p = Φ'.rayRef i p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega),
    show (2 * i + 1) / 2 = i by omega]

/-- The rays of a union at an even star, by its half. -/
theorem rayRef_disjointUnion_of_even {k p : Nat} (h : k % 2 = 0) :
    (Φ.disjointUnion Φ').rayRef k p = Φ.rayRef (k / 2) p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_left h]

/-- And at an odd star. -/
theorem rayRef_disjointUnion_of_odd {k p : Nat} (h : k % 2 = 1) :
    (Φ.disjointUnion Φ').rayRef k p = Φ'.rayRef (k / 2) p := by
  rw [RawConstellation.rayRef_disjointUnion, ite_eq_right (by omega)]

/-- The even stars of a union are those of its left side. -/
theorem isSome_disjointUnion_of_even {k : Nat} (h : k % 2 = 0) :
    ((Φ.disjointUnion Φ') k).isSome = (Φ (k / 2)).isSome := by
  rw [RawConstellation.disjointUnion_of_even _ _ h]

/-- And the odd ones those of its right side. -/
theorem isSome_disjointUnion_of_odd {k : Nat} (h : k % 2 = 1) :
    ((Φ.disjointUnion Φ') k).isSome = (Φ' (k / 2)).isSome := by
  rw [RawConstellation.disjointUnion_of_odd _ _ h]

/-- **The left side of a union with bounded support has bounded support.** -/
theorem supportBelow_left {N : Nat} (h : (Φ.disjointUnion Φ').SupportBelow N) : Φ.SupportBelow N :=
  fun i hi => by
    have := h (2 * i) (by rwa [RawConstellation.disjointUnion_even])
    omega

end Union

/-! ## Constellations with the same links -/

section SameLinks

variable {σ : Signature} {Φ Φ' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **Links included at the same references give at most one partner back.** -/
theorem atMostOnePartner_of_linkedRefs (h : ∀ a b, Φ.LinkedRefs S a b → Φ'.LinkedRefs S a b)
    (hΦ' : Φ'.AtMostOnePartner S) : Φ.AtMostOnePartner S := by
  rw [RawConstellation.atMostOnePartner_iff_linked] at hΦ' ⊢
  exact fun a b c hb hc => hΦ' a b c (h a b hb) (h a c hc)

/-- **No lost link, from connectivity and acyclicity.** If every link of `Φ` is a link of an
acyclic `Φ'` at the same references, `Φ` has a ray wherever `Φ'` has one, and every two stars of `Φ`
reach each other, then every link of `Φ'` is a link of `Φ`: a link of `Φ'` missing from `Φ`, closed
by a path of `Φ` between its ends, would be a cycle of `Φ'` (the main library's
`DependencyAcyclic.not_linkReach_of_omitted_link`), or a loop. -/
theorem linkedRefs_of_connected_of_acyclic (hsub : ∀ a b, Φ.LinkedRefs S a b → Φ'.LinkedRefs S a b)
    (href : ∀ (a : Nat × Nat) (x : Term σ), Φ'.rayRef a.1 a.2 = some x →
      ∃ y, Φ.rayRef a.1 a.2 = some y)
    (hacyc : DependencyAcyclic Φ' S)
    (hconn : ∀ i j, (Φ i).isSome → (Φ j).isSome → Φ.LinkReach S i j) :
    ∀ a b, Φ'.LinkedRefs S a b → Φ.LinkedRefs S a b := by
  rintro a b ⟨x, y, ha, hb, hd⟩
  refine Classical.byContradiction fun hnot => ?_
  by_cases hab : a.1 = b.1
  · obtain ⟨t, ht, ht'⟩ := DependencyDart.exists_of_linked ha hb hd
    exact hacyc t t (.single t) (by
      show t.headRef.1 = t.tailRef.1
      rw [ht, ht', hab])
  · obtain ⟨x', hx'⟩ := href a x ha
    obtain ⟨y', hy'⟩ := href b y hb
    refine DependencyAcyclic.not_linkReach_of_omitted_link hacyc
      (fun a₀ b₀ v w ha₀ hb₀ hd₀ => hsub a₀ b₀ ⟨v, w, ha₀, hb₀, hd₀⟩) ha hb hd hab ?_
      (hconn a.1 b.1 (RawConstellation.isSome_of_rayRef hx')
        (RawConstellation.isSome_of_rayRef hy'))
    intro a₀ b₀ v w ha₀ hb₀ hd₀
    refine ⟨fun ⟨e₁, e₂⟩ => hnot ?_, fun ⟨e₁, e₂⟩ => hnot ?_⟩
    · subst e₁ e₂
      exact ⟨v, w, ha₀, hb₀, hd₀⟩
    · subst e₁ e₂
      exact ⟨w, v, hb₀, ha₀, hd₀.symm⟩

end SameLinks

/-! ## The maps of the contraction -/

section Maps

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop} {N : Nat}

open Classical in
/-- **The reference of a free ray in the free-ray presentation**: at the code of its class, at its
free port. (The reference itself for another ray, unused.) -/
noncomputable def classRef (R : RawConstellation σ) (B : Bool → Nat → Prop) (a : Nat × Nat) :
    Nat × Nat :=
  if h : ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
      (q : Fin (freePortCount d)), freeRayRef d q = a then
    ((Classical.choose h).val.val.natCode, (Classical.choose (Classical.choose_spec h)).val)
  else a

/-- **The star of the free-ray presentation for a star of `R`**: the code of its class. -/
noncomputable def classIndex (H : SolvableForest R B N) (i : Nat) : Nat :=
  if h : (R i).isSome then (forestClass H ⟨i, h⟩).val.val.natCode else 0

/-- **The reference in `Fr ⊎ u` of a reference of `R ⊎ u`**, for the free-ray presentation `Fr` of
`R`: a free ray of `R` goes to its free ray, and a ray of `u` stays. -/
noncomputable def unionRef (R : RawConstellation σ) (B : Bool → Nat → Prop) (a : Nat × Nat) :
    Nat × Nat :=
  if a.1 % 2 = 0 then (2 * (classRef R B (a.1 / 2, a.2)).1, (classRef R B (a.1 / 2, a.2)).2) else a

/-- **The star of `Fr ⊎ u` for a star of `R ⊎ u`.** -/
noncomputable def unionIndex (H : SolvableForest R B N) (i : Nat) : Nat :=
  if i % 2 = 0 then 2 * classIndex H (i / 2) else i

variable (H : SolvableForest R B N)

include H in
theorem classRef_freeRayRef (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
    (q : Fin (freePortCount d)) : classRef R B (freeRayRef d q) = (d.val.val.natCode, q.val) := by
  have h : ∃ (d' : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B)
      (q' : Fin (freePortCount d')), freeRayRef d' q' = freeRayRef d q := ⟨d, q, rfl⟩
  unfold classRef
  rw [dite_eq_left h]
  obtain ⟨e₁, e₂⟩ := freeRayRef_inj H (Classical.choose_spec (Classical.choose_spec h))
  exact Prod.ext (congrArg (fun d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) B =>
    d.val.val.natCode) e₁) e₂

theorem classIndex_eq (o : R.Occurrence) :
    classIndex H o.val = (forestClass H o).val.val.natCode := by
  unfold classIndex
  rw [dite_eq_left o.property]

/-- **A ray of `R` with no partner is the ray of the free-ray presentation at its reference there**,
at the code of its star's class. -/
theorem classRef_of_free {a : Nat × Nat} {x : Term σ} (hx : R.rayRef a.1 a.2 = some x)
    (hno : ∀ (b : Nat × Nat) (y : Term σ), R.rayRef b.1 b.2 = some y → ¬ Dual B x y) :
    (classRef R B a).1 = classIndex H a.1 ∧
      (R.freeRayExecution B).rayRef (classRef R B a).1 (classRef R B a).2 = some x := by
  obtain ⟨q, hq⟩ := exists_freeRayRef H hx hno
  rw [← hq, classRef_freeRayRef H]
  refine ⟨(classIndex_eq H ⟨_, RawConstellation.isSome_of_rayRef hx⟩).symm.trans
    (congrArg (classIndex H) (congrArg Prod.fst hq).symm), ?_⟩
  rw [freeRayExecution_rayRef_iff]
  refine ⟨_, q, rfl, rfl, ?_⟩
  have := rayRef_freeRayRef (forestClass H ⟨a.1, RawConstellation.isSome_of_rayRef hx⟩) q
  rw [hq, hx] at this
  exact Option.some.inj this

end Maps

/-! ## `R ⊎ u` contracts to `Fr ⊎ u` -/

section Contraction

variable {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}
  (H : SolvableForest R (siteColours L₁) N) (hR : Located L R) (hu : Located L' u)
  (hu₁ : u.NoSelectedRay (siteColours L₁))

/-- **A ray of `R ⊎ u` with no colour of `L₁` is at its reference in `Fr ⊎ u`, at its star.** -/
theorem unionRef_of_external {a : Nat × Nat} {v : Term signature}
    (ha : (R.disjointUnion u).rayRef a.1 a.2 = some v)
    (hvI : ¬ HasSelectedColour (siteColours L₁) v) :
    (unionRef R (siteColours L₁) a).1 = unionIndex H a.1 ∧
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u).rayRef
        (unionRef R (siteColours L₁) a).1 (unionRef R (siteColours L₁) a).2 = some v := by
  unfold unionRef unionIndex
  rcases Nat.mod_two_eq_zero_or_one a.1 with h | h
  · rw [ite_eq_left h, ite_eq_left h]
    rw [rayRef_disjointUnion_of_even h] at ha
    obtain ⟨e₁, e₂⟩ := classRef_of_free H (a := (a.1 / 2, a.2)) ha fun b y _ hd => hvI hd.1
    refine ⟨by rw [e₁], ?_⟩
    rw [rayRef_disjointUnion_even]
    exact e₂
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact ⟨rfl, by rw [rayRef_disjointUnion_of_odd h] at ha ⊢; exact ha⟩

include hu₁ in
/-- **A ray of `R ⊎ u` with a colour of `L₁` is a ray of `R`.** -/
theorem rayRef_left_of_siteColours {a : Nat × Nat} {v : Term signature}
    (ha : (R.disjointUnion u).rayRef a.1 a.2 = some v)
    (hv : HasSelectedColour (siteColours L₁) v) :
    a.1 % 2 = 0 ∧ R.rayRef (a.1 / 2) a.2 = some v := by
  rw [RawConstellation.rayRef_disjointUnion] at ha
  split at ha
  · exact ⟨by assumption, ha⟩
  · exact absurd hv (not_hasSelectedColour_of_noSelectedRay hu₁ ha)

/-- **Reach for the colours of `L₁` in `R` is internal joining in `R ⊎ u`.** -/
theorem internallyJoined_of_linkReach {i j : Nat} (h : R.LinkReach (siteColours L₁) i j) :
    InternallyJoined (R.disjointUnion u) selectStable (siteColours L₁) (2 * i) (2 * j) := by
  induction h with
  | refl => exact .refl _
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      refine ih.trans (.single ⟨(2 * j, r.index.val), (2 * k, s.index.val), r.value, s.value, rfl,
        rfl, ?_, ?_, Dual.mono (siteColours_le_selectStable L₁) hd, hd.1⟩)
      · rw [rayRef_disjointUnion_even]; exact r.rayRef_eq
      · rw [rayRef_disjointUnion_even]; exact s.rayRef_eq

include hR hu hu₁ in
/-- **`R ⊎ u` contracts to `Fr ⊎ u`**: the main library's `Contraction`, with the colours of `L₁`
internal. -/
theorem unionContraction :
    Contraction (R.disjointUnion u) selectStable (siteColours L₁)
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u) selectStable
      (unionRef R (siteColours L₁)) (fun a => unionIndex H a.1) where
  closed a b v w ha hb hd hv :=
    siteColours_closed (Located.disjointUnion hR hu _ _ _ ha) (Located.disjointUnion hR hu _ _ _ hb)
      hd hv
  internal_acyclic := DependencyAcyclic.disjointUnion H.acyclic hu₁
  link a b v w ha hb hd hvI := by
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw => hvI
      (siteColours_closed (Located.disjointUnion hR hu _ _ _ hb)
        (Located.disjointUnion hR hu _ _ _ ha) hd.symm hw)
    exact ⟨v, w, (unionRef_of_external H ha hvI).2, (unionRef_of_external H hb hwI).2, hd⟩
  star a v ha _ hvI := (unionRef_of_external H ha hvI).1
  same a b v w _ _ _ _ hab := by
    show unionIndex H a.1 = unionIndex H b.1
    rw [hab]
  inside a b v w ha hb hd hv := by
    have hw := siteColours_closed (Located.disjointUnion hR hu _ _ _ ha)
      (Located.disjointUnion hR hu _ _ _ hb) hd hv
    obtain ⟨ea, ha'⟩ := rayRef_left_of_siteColours hu₁ ha hv
    obtain ⟨eb, hb'⟩ := rayRef_left_of_siteColours hu₁ hb hw
    have hreach : R.LinkReach (siteColours L₁) (a.1 / 2) (b.1 / 2) :=
      RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef (a := (a.1 / 2, a.2))
        (b := (b.1 / 2, b.2)) ha' hb' ⟨hv, hw, hd.2.2⟩)
    have hcl := (forestClass_eq_iff H ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha'⟩
      ⟨b.1 / 2, RawConstellation.isSome_of_rayRef hb'⟩).mpr hreach
    show unionIndex H a.1 = unionIndex H b.1
    unfold unionIndex
    rw [ite_eq_left ea, ite_eq_left eb,
      classIndex_eq H ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha'⟩,
      classIndex_eq H ⟨b.1 / 2, RawConstellation.isSome_of_rayRef hb'⟩, hcl]
  inj a b a₀ b₀ v w v₀ w₀ ha hb _ _ _ _ hvI hwI heq := by
    unfold unionRef at heq
    rcases Nat.mod_two_eq_zero_or_one a.1 with h | h <;>
      rcases Nat.mod_two_eq_zero_or_one b.1 with h' | h'
    · rw [ite_eq_left h, ite_eq_left h'] at heq
      rw [rayRef_disjointUnion_of_even h] at ha
      rw [rayRef_disjointUnion_of_even h'] at hb
      obtain ⟨q, hq⟩ := exists_freeRayRef H (a := (a.1 / 2, a.2)) ha fun _ _ _ hd => hvI hd.1
      obtain ⟨q', hq'⟩ := exists_freeRayRef H (a := (b.1 / 2, b.2)) hb fun _ _ _ hd => hwI hd.1
      have e : classRef R (siteColours L₁) (a.1 / 2, a.2) =
          classRef R (siteColours L₁) (b.1 / 2, b.2) := by
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext (by omega) heq.2
      rw [← hq, ← hq', classRef_freeRayRef H, classRef_freeRayRef H] at e
      simp only [Prod.mk.injEq] at e
      have ed := RayInjectiveCorrectSaturatedDiagram.natCode_injective e.1
      generalize hda : forestClass H ⟨a.1 / 2, RawConstellation.isSome_of_rayRef ha⟩ = da
        at q hq ed e
      generalize hdb : forestClass H ⟨b.1 / 2, RawConstellation.isSome_of_rayRef hb⟩ = db
        at q' hq' ed e
      subst ed
      have eq : q = q' := Fin.ext e.2
      subst eq
      have := hq.symm.trans hq'
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (by omega) this.2
    · rw [ite_eq_left h, ite_eq_right (by omega)] at heq
      have := congrArg Prod.fst heq
      simp only at this
      omega
    · rw [ite_eq_right (by omega), ite_eq_left h'] at heq
      have := congrArg Prod.fst heq
      simp only at this
      omega
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at heq
      exact heq

include H in
/-- **The rays of `Fr ⊎ u` come from rays of `R ⊎ u`**, at the references that `unionRef` sends to
them, those at even stars from free rays of `R`. -/
theorem exists_ref_of_freeRayExecution_union {c : Nat × Nat} {x : Term signature}
    (hc : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).rayRef c.1 c.2 = some x) :
    ∃ a : Nat × Nat, (R.disjointUnion u).rayRef a.1 a.2 = some x ∧
      unionRef R (siteColours L₁) a = c ∧
      (c.1 % 2 = 0 → a.1 % 2 = 0 ∧ ∃ (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R)
        (siteColours L₁)) (q : Fin (freePortCount d)), freeRayRef d q = (a.1 / 2, a.2)) := by
  rcases Nat.mod_two_eq_zero_or_one c.1 with h | h
  · rw [rayRef_disjointUnion_of_even h] at hc
    obtain ⟨d, q, hd, hq, rfl⟩ := freeRayExecution_rayRef_iff.mp hc
    refine ⟨(2 * (freeRayRef d q).1, (freeRayRef d q).2), ?_, ?_, fun _ => ⟨by omega, d, q, ?_⟩⟩
    · rw [rayRef_disjointUnion_even]
      exact rayRef_freeRayRef d q
    · unfold unionRef
      rw [ite_eq_left (by simp), show 2 * (freeRayRef d q).1 / 2 = (freeRayRef d q).1 by omega]
      rw [show ((freeRayRef d q).1, (freeRayRef d q).2) = freeRayRef d q from rfl,
        classRef_freeRayRef H]
      exact Prod.ext (by simp only; omega) hq
    · simp only [show 2 * (freeRayRef d q).1 / 2 = (freeRayRef d q).1 by omega]
  · refine ⟨c, ?_, ?_, fun h' => absurd h' (by omega)⟩
    · rw [rayRef_disjointUnion_of_odd h] at hc ⊢
      exact hc
    · unfold unionRef
      rw [ite_eq_right (by omega)]

include H hR hu hu₁ in
/-- **Every link of `Fr ⊎ u` lifts** to a link of `R ⊎ u` between rays with no colour of `L₁`: its
rays are free rays of `R` or rays of `u`, and a ray of `L₁` among them would have no partner. -/
theorem unionContraction_lifts :
    Contraction.Lifts (R.disjointUnion u) selectStable (siteColours L₁)
      ((R.freeRayExecution (siteColours L₁)).disjointUnion u) selectStable
      (unionRef R (siteColours L₁)) := by
  intro a' b' v' w' ha' hb' hd'
  obtain ⟨a, ha, hfa, hea⟩ := exists_ref_of_freeRayExecution_union H ha'
  obtain ⟨b, hb, hfb, heb⟩ := exists_ref_of_freeRayExecution_union H hb'
  refine ⟨a, b, v', w', ha, hb, hd', fun hv => ?_, hfa, hfb⟩
  have hw := siteColours_closed (Located.disjointUnion hR hu _ _ _ ha)
    (Located.disjointUnion hR hu _ _ _ hb) hd' hv
  obtain ⟨ea, ha₂⟩ := rayRef_left_of_siteColours hu₁ ha hv
  obtain ⟨eb, hb₂⟩ := rayRef_left_of_siteColours hu₁ hb hw
  have ea' : a'.1 % 2 = 0 := by
    rw [← hfa]; unfold unionRef; rw [ite_eq_left ea]; simp only; omega
  obtain ⟨-, d, q, hq⟩ := hea ea'
  have ha₃ : R.rayRef (freeRayRef d q).1 (freeRayRef d q).2 = some v' := by
    rw [hq]
    exact ha₂
  exact not_dual_freeRayRef d q ha₃ (b := (b.1 / 2, b.2)) hb₂ ⟨hv, hw, hd'.2.2⟩

/-- **Each class is connected**: two rays whose stars go to one star of `Fr ⊎ u` are at stars joined
by internal links. -/
theorem unionContraction_connected :
    Contraction.Connected (R.disjointUnion u) selectStable (siteColours L₁)
      (fun a => unionIndex H a.1) := by
  intro a b v w ha hb _ _ _ _ hc
  have hc : unionIndex H a.1 = unionIndex H b.1 := hc
  unfold unionIndex at hc
  rcases Nat.mod_two_eq_zero_or_one a.1 with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one b.1 with h' | h'
  · rw [ite_eq_left h, ite_eq_left h'] at hc
    rw [rayRef_disjointUnion_of_even h] at ha
    rw [rayRef_disjointUnion_of_even h'] at hb
    have hc' : classIndex H (a.1 / 2) = classIndex H (b.1 / 2) := by omega
    rw [classIndex_eq H ⟨_, RawConstellation.isSome_of_rayRef ha⟩,
      classIndex_eq H ⟨_, RawConstellation.isSome_of_rayRef hb⟩] at hc'
    have hreach := (forestClass_eq_iff H _ _).mp
      (RayInjectiveCorrectSaturatedDiagram.natCode_injective hc')
    have := internallyJoined_of_linkReach (u := u) hreach
    rwa [show 2 * (a.1 / 2) = a.1 by omega, show 2 * (b.1 / 2) = b.1 by omega] at this
  · rw [ite_eq_left h, ite_eq_right (by omega)] at hc
    omega
  · rw [ite_eq_right (by omega), ite_eq_left h'] at hc
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at hc
    rw [hc]
    exact .refl _

include H hR hu hu₁ in
/-- **`R ⊎ u` is acyclic exactly when `Fr ⊎ u` is** (the main library's
`Contraction.dependencyAcyclic_iff`). -/
theorem dependencyAcyclic_freeRayExecution_union_iff :
    DependencyAcyclic (R.disjointUnion u) selectStable ↔
      DependencyAcyclic ((R.freeRayExecution (siteColours L₁)).disjointUnion u) selectStable :=
  (unionContraction H hR hu hu₁).dependencyAcyclic_iff (unionContraction_lifts H hR hu hu₁)
    (unionContraction_connected H)

/-! ### Partners and reach along the contraction -/

include H hR hu hu₁ in
/-- **At most one partner passes from `R ⊎ u` to `Fr ⊎ u`**: two partners of a ray of `Fr ⊎ u`
lift to two partners of one ray of `R ⊎ u` (`Contraction.inj`). -/
theorem atMostOnePartner_freeRayExecution_union
    (h : (R.disjointUnion u).AtMostOnePartner selectStable) :
    ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner selectStable := by
  have C := unionContraction H hR hu hu₁
  have hl := unionContraction_lifts H hR hu hu₁
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hd hd'
  obtain ⟨a₁, b₁, v₁, w₁, ha₁, hb₁, hd₁, hI₁, hfa₁, hfb₁⟩ := hl _ _ _ _ ha hb hd
  obtain ⟨a₂, c₂, v₂, w₂, ha₂, hc₂, hd₂, hI₂, hfa₂, hfc₂⟩ := hl _ _ _ _ ha hc hd'
  have e : a₁ = a₂ := C.inj a₁ a₂ b₁ c₂ v₁ v₂ w₁ w₂ ha₁ ha₂ hb₁ hc₂ hd₁ hd₂ hI₁ hI₂
    (hfa₁.trans hfa₂.symm)
  subst e
  have ev : v₂ = v₁ := Option.some.inj (ha₂.symm.trans ha₁)
  subst ev
  rw [← hfb₁, ← hfc₂, h a₁ b₁ c₂ v₂ w₁ w₂ ha₁ hb₁ hc₂ hd₁ hd₂]

include H hR hu hu₁ in
/-- **At most one partner passes back from `Fr ⊎ u` to `R ⊎ u`**, with at most one partner of `R`
for the colours of `L₁`: a ray of `L₁` has its partners in `R`, by links for `L₁`; another ray's
partners go to partners of its image, and distinct rays with partners go to distinct rays. -/
theorem atMostOnePartner_of_freeRayExecution_union
    (h : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).AtMostOnePartner selectStable) :
    (R.disjointUnion u).AtMostOnePartner selectStable := by
  have C := unionContraction H hR hu hu₁
  rw [RawConstellation.atMostOnePartner_iff_refs] at h ⊢
  intro a b c v w w' ha hb hc hd hd'
  by_cases hvI : HasSelectedColour (siteColours L₁) v
  · have hw := C.closed _ _ _ _ ha hb hd hvI
    have hw' := C.closed _ _ _ _ ha hc hd' hvI
    obtain ⟨ea, ha₂⟩ := rayRef_left_of_siteColours hu₁ ha hvI
    obtain ⟨eb, hb₂⟩ := rayRef_left_of_siteColours hu₁ hb hw
    obtain ⟨ec, hc₂⟩ := rayRef_left_of_siteColours hu₁ hc hw'
    have e := (RawConstellation.atMostOnePartner_iff_refs.mp H.partner) (a.1 / 2, a.2)
      (b.1 / 2, b.2) (c.1 / 2, c.2) v w w' ha₂ hb₂ hc₂ ⟨hvI, hw, hd.2.2⟩ ⟨hvI, hw', hd'.2.2⟩
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  · obtain ⟨v₁, w₁, ha₁, hb₁, hd₁⟩ := C.link _ _ _ _ ha hb hd hvI
    obtain ⟨v₂, w₂, ha₂, hc₁, hd₂⟩ := C.link _ _ _ _ ha hc hd' hvI
    have ev : v₂ = v₁ := Option.some.inj (ha₂.symm.trans ha₁)
    subst ev
    have e := h _ _ _ v₂ w₁ w₂ ha₁ hb₁ hc₁ hd₁ hd₂
    have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
      hvI (C.closed _ _ _ _ hb ha hd.symm hw)
    have hwI' : ¬ HasSelectedColour (siteColours L₁) w' := fun hw =>
      hvI (C.closed _ _ _ _ hc ha hd'.symm hw)
    exact C.inj b c a a w w' v v hb hc ha ha hd.symm hd'.symm hwI hwI' e

/-- The star for an even star of `R ⊎ u`. -/
theorem unionIndex_even (i : Nat) (h : ((R.disjointUnion u) (2 * i)).isSome) :
    unionIndex H (2 * i) = 2 * (forestClass H
      ⟨i, by rwa [RawConstellation.disjointUnion_even] at h⟩).val.val.natCode := by
  unfold unionIndex
  rw [ite_eq_left (by omega), show 2 * i / 2 = i by omega,
    classIndex_eq H ⟨i, by rwa [RawConstellation.disjointUnion_even] at h⟩]

include hR hu hu₁ in
/-- **Reach passes from `R ⊎ u` to `Fr ⊎ u`**: a link for `L₁` stays at one star, another link goes
to a link. -/
theorem linkReach_freeRayExecution_union {i j : Nat}
    (h : (R.disjointUnion u).LinkReach selectStable i j) :
    ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkReach selectStable
      (unionIndex H i) (unionIndex H j) := by
  have C := unionContraction H hR hu hu₁
  induction h with
  | refl => exact .refl
  | @tail j k _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      by_cases hvI : HasSelectedColour (siteColours L₁) r.value
      · have := C.inside (j, r.index.val) (k, s.index.val) _ _ r.rayRef_eq s.rayRef_eq hd hvI
        have e : unionIndex H j = unionIndex H k := this
        rw [← e]
        exact ih
      · obtain ⟨v', w', ha, hb, hd'⟩ := C.link (j, r.index.val) (k, s.index.val) _ _ r.rayRef_eq
          s.rayRef_eq hd hvI
        have hsa := C.star (j, r.index.val) _ r.rayRef_eq hd.1 hvI
        have hwI : ¬ HasSelectedColour (siteColours L₁) s.value := fun hw =>
          hvI (C.closed (k, s.index.val) (j, r.index.val) _ _ s.rayRef_eq r.rayRef_eq hd.symm hw)
        have hsb := C.star (k, s.index.val) _ s.rayRef_eq hd.2.1 hwI
        have hl := RawConstellation.linked_of_rayRef ha hb hd'
        rw [hsa, hsb] at hl
        exact ih.tail hl

/-- **Stars of `R ⊎ u` with one star of `Fr ⊎ u` reach each other.** -/
theorem linkReach_of_unionIndex_eq {i j : Nat} (hi : ((R.disjointUnion u) i).isSome)
    (hj : ((R.disjointUnion u) j).isSome) (h : unionIndex H i = unionIndex H j) :
    (R.disjointUnion u).LinkReach selectStable i j := by
  unfold unionIndex at h
  rcases Nat.mod_two_eq_zero_or_one i with ei | ei <;>
    rcases Nat.mod_two_eq_zero_or_one j with ej | ej
  · rw [ite_eq_left ei, ite_eq_left ej] at h
    rw [isSome_disjointUnion_of_even ei] at hi
    rw [isSome_disjointUnion_of_even ej] at hj
    have h' : classIndex H (i / 2) = classIndex H (j / 2) := by omega
    rw [classIndex_eq H ⟨_, hi⟩, classIndex_eq H ⟨_, hj⟩] at h'
    have hreach := (forestClass_eq_iff H _ _).mp
      (RayInjectiveCorrectSaturatedDiagram.natCode_injective h')
    have := internallyJoined_of_linkReach (u := u) hreach
    rw [show 2 * (i / 2) = i by omega, show 2 * (j / 2) = j by omega] at this
    exact InternallyJoined.linkReach this
  · rw [ite_eq_left ei, ite_eq_right (by omega)] at h
    omega
  · rw [ite_eq_right (by omega), ite_eq_left ej] at h
    omega
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)] at h
    rw [h]
    exact .refl

include hR hu hu₁ in
/-- **Reach passes back from `Fr ⊎ u` to `R ⊎ u`**: each link of `Fr ⊎ u` lifts to a link of
`R ⊎ u` between stars that go to its two stars, and the stars that go to one star reach each
other. -/
theorem linkReach_of_freeRayExecution_union {k k' : Nat}
    (h : ((R.freeRayExecution (siteColours L₁)).disjointUnion u).LinkReach selectStable k k')
    {i j : Nat} (hi : ((R.disjointUnion u) i).isSome) (hj : ((R.disjointUnion u) j).isSome)
    (hik : unionIndex H i = k) (hjk : unionIndex H j = k') :
    (R.disjointUnion u).LinkReach selectStable i j := by
  have C := unionContraction H hR hu hu₁
  induction h generalizing j with
  | refl => exact linkReach_of_unionIndex_eq H hi hj (hik.trans hjk.symm)
  | @tail m n _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      obtain ⟨a, b, v, w, ha, hb, hd', hvI, hfa, hfb⟩ :=
        unionContraction_lifts H hR hu hu₁ (m, r.index.val) (n, s.index.val) _ _ r.rayRef_eq
          s.rayRef_eq hd
      have hwI : ¬ HasSelectedColour (siteColours L₁) w := fun hw =>
        hvI (C.closed _ _ _ _ hb ha hd'.symm hw)
      have hsa : unionIndex H a.1 = m := by
        have := C.star a v ha hd'.1 hvI
        rw [hfa] at this
        exact this.symm
      have hsb : unionIndex H b.1 = n := by
        have := C.star b w hb hd'.2.1 hwI
        rw [hfb] at this
        exact this.symm
      have h₁ := ih (RawConstellation.isSome_of_rayRef ha) hsa
      have h₂ : (R.disjointUnion u).LinkReach selectStable a.1 b.1 :=
        RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef ha hb hd')
      exact (h₁.trans h₂).trans (linkReach_of_unionIndex_eq H
        (RawConstellation.isSome_of_rayRef hb) hj (hsb.trans hjk.symm))

/-- **The stars of `Fr ⊎ u` are those of `R ⊎ u`, contracted.** -/
theorem exists_unionIndex_eq {k : Nat}
    (hk : (((R.freeRayExecution (siteColours L₁)).disjointUnion u) k).isSome) :
    ∃ i, ((R.disjointUnion u) i).isSome ∧ unionIndex H i = k := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [isSome_disjointUnion_of_even e] at hk
    have hcode : ∃ d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw R) (siteColours L₁),
        d.val.val.natCode = k / 2 := by
      refine Classical.byContradiction fun hne => ?_
      rw [show R.freeRayExecution (siteColours L₁) (k / 2) = none from
        ofFamily_eq_none fun d hd => hne ⟨d, hd⟩] at hk
      cases hk
    obtain ⟨d, hd⟩ := hcode
    obtain ⟨o, rfl⟩ := exists_eq_forestClass H d
    have ho : ((R.disjointUnion u) (2 * o.val)).isSome := by
      rw [RawConstellation.disjointUnion_even]; exact o.property
    refine ⟨2 * o.val, ho, ?_⟩
    rw [unionIndex_even H o.val ho]
    show 2 * (forestClass H o).val.val.natCode = k
    omega
  · refine ⟨k, by rw [isSome_disjointUnion_of_odd e] at hk ⊢; exact hk, ?_⟩
    unfold unionIndex
    rw [ite_eq_right (by omega)]

/-- **A star of `R ⊎ u` goes to a star of `Fr ⊎ u`.** -/
theorem isSome_unionIndex {i : Nat} (hi : ((R.disjointUnion u) i).isSome) :
    (((R.freeRayExecution (siteColours L₁)).disjointUnion u) (unionIndex H i)).isSome := by
  rcases Nat.mod_two_eq_zero_or_one i with e | e
  · obtain ⟨i', rfl⟩ : ∃ i', i = 2 * i' := ⟨i / 2, by omega⟩
    rw [unionIndex_even H i' hi, RawConstellation.disjointUnion_even, freeRayExecution_code]
    rfl
  · unfold unionIndex
    rw [ite_eq_right (by omega)]
    rw [isSome_disjointUnion_of_odd e] at hi ⊢
    exact hi

end Contraction

/-! ## `Ψ ⊎ u` against `Fr ⊎ u` -/

section Instances

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {B : Bool → Nat → Prop} {R u : RawConstellation signature}

/-- **At each ray of `Fr ⊎ u`, `Ψ ⊎ u` has a plain instance of it.** -/
theorem contracted_union_rayRef_of_freeRayExecution {a : Nat × Nat} {x : Term signature}
    (h : ((R.freeRayExecution B).disjointUnion u).rayRef a.1 a.2 = some x) :
    ∃ α : Nat → Term signature, (∀ z, PlainTerm (α z)) ∧
      ((contracted hMGU R B).disjointUnion u).rayRef a.1 a.2 = some (Term.subst α x) := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at h
    exact contracted_rayRef_of_freeRayExecution hMGU h
  · rename_i e
    rw [ite_eq_right e] at h
    exact ⟨Term.var, fun z => PlainTerm.var z, by rw [Term.subst_var]; exact h⟩

/-- **Each ray of `Ψ ⊎ u` is a plain instance of the ray of `Fr ⊎ u` at its reference.** -/
theorem freeRayExecution_union_rayRef_of_contracted {a : Nat × Nat} {y : Term signature}
    (h : ((contracted hMGU R B).disjointUnion u).rayRef a.1 a.2 = some y) :
    ∃ (x : Term signature) (α : Nat → Term signature), (∀ z, PlainTerm (α z)) ∧
      ((R.freeRayExecution B).disjointUnion u).rayRef a.1 a.2 = some x ∧ y = Term.subst α x := by
  rw [RawConstellation.rayRef_disjointUnion] at h ⊢
  split
  · rename_i e
    rw [ite_eq_left e] at h
    exact freeRayExecution_rayRef_of_contracted hMGU h
  · rename_i e
    rw [ite_eq_right e] at h
    exact ⟨y, Term.var, fun z => PlainTerm.var z, h, (Term.subst_var y).symm⟩

/-- **Every link of `Ψ ⊎ u` is a link of `Fr ⊎ u`**, at the same references: instances that unify
have originals that unify. -/
theorem freeRayExecution_union_linkedRefs_of_contracted {a b : Nat × Nat}
    (h : ((contracted hMGU R B).disjointUnion u).LinkedRefs selectStable a b) :
    ((R.freeRayExecution B).disjointUnion u).LinkedRefs selectStable a b := by
  obtain ⟨v, w, ha, hb, hd⟩ := h
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRayExecution_union_rayRef_of_contracted hMGU ha
  obtain ⟨y, β, hβ, hy, rfl⟩ := freeRayExecution_union_rayRef_of_contracted hMGU hb
  exact ⟨x, y, hx, hy, dual_of_subst_plain hα hβ hd⟩

/-- **`Ψ ⊎ u` and `Fr ⊎ u` have the same stars.** -/
theorem contracted_union_isSome_iff (k : Nat) :
    (((contracted hMGU R B).disjointUnion u) k).isSome ↔
      (((R.freeRayExecution B).disjointUnion u) k).isSome := by
  rcases Nat.mod_two_eq_zero_or_one k with e | e
  · rw [isSome_disjointUnion_of_even e, isSome_disjointUnion_of_even e]
    exact ofFamily_isSome_iff.trans ofFamily_isSome_iff.symm
  · rw [isSome_disjointUnion_of_odd e, isSome_disjointUnion_of_odd e]

end Instances

/-! ## Location, and the leftover rays -/

section Located

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The contracted constellation is located where `R` is**: its rays are plain instances of rays
of `R`. -/
theorem contracted_located {B : Bool → Nat → Prop} {L : StableSite → Prop}
    {R : RawConstellation signature} (hR : Located L R) : Located L (contracted hMGU R B) := by
  intro k p y hy
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRayExecution_rayRef_of_contracted hMGU hy
  obtain ⟨d, q, -, -, rfl⟩ := freeRayExecution_rayRef_iff.mp hx
  exact LocatedRay.subst_plain (hR _ _ _ (rayRef_freeRayRef d q)) hα

/-- **The leftover rays of `L₁` have no partner beside `u`**, for `selectStable`: a ray of the
contracted constellation with a colour of `L₁` has none in its union with `u`. It is a plain
instance of a free ray of `R` with that colour; a partner would be at the same site, so an instance
of a free ray of `R` too (`u` has no ray of `L₁`), and the two free rays of `R` would be linked. No
hypothesis on the links of `R` is needed. -/
theorem leftover_not_dual {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature}
    (hR : Located L R) (hu : Located L' u)
    (hu₁ : u.NoSelectedRay (siteColours L₁)) {a b : Nat × Nat} {y w : Term signature}
    (ha : ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef a.1 a.2 = some y)
    (hb : ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef b.1 b.2 = some w)
    (hy : HasSelectedColour (siteColours L₁) y) : ¬ Dual selectStable y w := by
  intro hd
  have hloc := Located.disjointUnion (contracted_located hMGU (B := siteColours L₁) hR) hu
  have hw := siteColours_closed (hloc _ _ _ ha) (hloc _ _ _ hb) hd hy
  have even : ∀ {c : Nat × Nat} {z : Term signature},
      ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef c.1 c.2 = some z →
      HasSelectedColour (siteColours L₁) z →
      (contracted hMGU R (siteColours L₁)).rayRef (c.1 / 2) c.2 = some z := by
    intro c z hc hz
    rw [RawConstellation.rayRef_disjointUnion] at hc
    split at hc
    · exact hc
    · exact absurd hz (not_hasSelectedColour_of_noSelectedRay hu₁ hc)
  obtain ⟨x, α, hα, hx, rfl⟩ := freeRayExecution_rayRef_of_contracted hMGU (even ha hy)
  obtain ⟨z, β, hβ, hz, rfl⟩ := freeRayExecution_rayRef_of_contracted hMGU (even hb hw)
  obtain ⟨d, q, -, -, rfl⟩ := freeRayExecution_rayRef_iff.mp hx
  obtain ⟨d', q', -, -, rfl⟩ := freeRayExecution_rayRef_iff.mp hz
  exact not_dual_freeRayRef d q (rayRef_freeRayRef d q) (rayRef_freeRayRef d' q')
    ⟨HasSelectedColour.of_subst_plain hα hy, HasSelectedColour.of_subst_plain hβ hw,
      (dual_of_subst_plain hα hβ hd).2.2⟩

end Located

/-! ## The principal substitutions of the stars of `R ⊎ u` -/

section Substitution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L L' : StableSite → Prop} {R u : RawConstellation signature} {N : Nat}
  (H : SolvableForest R (siteColours L₁) N)

/-- **The substitution of a star of `R ⊎ u`**: the principal substitution of a star of `R`, the
identity for a star of `u`. -/
noncomputable def unionSubst (i : Nat) : Nat → Term signature :=
  if i % 2 = 0 then principalSubst hMGU H (i / 2) else Term.var

theorem unionSubst_of_even {i : Nat} (h : i % 2 = 0) :
    unionSubst hMGU H i = principalSubst hMGU H (i / 2) := by
  unfold unionSubst
  rw [ite_eq_left h]

theorem unionSubst_of_odd {i : Nat} (h : i % 2 = 1) : unionSubst hMGU H i = Term.var := by
  unfold unionSubst
  rw [ite_eq_right (by omega)]

theorem plainTerm_unionSubst (i z : Nat) : PlainTerm (unionSubst hMGU H i z) := by
  unfold unionSubst
  split
  · exact plainTerm_principalSubst hMGU H _ _
  · exact PlainTerm.var z

/-- **A ray of `R ⊎ u` with no colour of `L₁` has, in `Ψ ⊎ u`, its principal instance at its
reference there.** -/
theorem contracted_union_rayRef_unionRef {a : Nat × Nat} {v : Term signature}
    (ha : (R.disjointUnion u).rayRef a.1 a.2 = some v)
    (hvI : ¬ HasSelectedColour (siteColours L₁) v) :
    ((contracted hMGU R (siteColours L₁)).disjointUnion u).rayRef (unionRef R (siteColours L₁) a).1
      (unionRef R (siteColours L₁) a).2 = some (Term.subst (unionSubst hMGU H a.1) v) := by
  unfold unionRef
  rcases Nat.mod_two_eq_zero_or_one a.1 with h | h
  · rw [ite_eq_left h, unionSubst_of_even hMGU H h]
    rw [rayRef_disjointUnion_of_even h] at ha
    obtain ⟨d, q, hq, -, hy⟩ := contracted_rayRef_of_free hMGU H (a := (a.1 / 2, a.2)) ha
      fun _ _ _ hd => hvI hd.1
    rw [← hq, classRef_freeRayRef H, rayRef_disjointUnion_even]
    exact hy
  · rw [ite_eq_right (by omega), unionSubst_of_odd hMGU H h, Term.subst_var]
    rw [rayRef_disjointUnion_of_odd h] at ha ⊢
    exact ha

end Substitution

end TranscendentalSyntax.MLL.LocalisedStellar
