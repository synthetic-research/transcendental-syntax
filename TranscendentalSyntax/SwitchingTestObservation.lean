import TranscendentalSyntax.SwitchingTestExecution
import TranscendentalSyntax.LocatedStrictMLL
import TranscendentalSyntax.RootsOrthogonality

/-!
# Erasing the roots up to presentation, and the verdict beside the vehicle after executing the test

#335's two follow-ups in #58's C3 programme. A reconstruction (#58's evidence label 6) following
thesis v2 §68.6's pre-executed compact tests; not ES2022 Prop 5.7, which compares tests through a
constellation of adapters, and not Lemma 5.2 as printed. On the library's ray-injective execution
(`rayInjectiveExecutionRaw`), which ES2022 Def 2.16 does not ask for, under `hMGU`, counting
classes, up to equivalence of presentations; nothing here is about sets of entries.

**1. Erasing the roots respects equivalence of presentations** (`keepSites_presentationEquivalent`).
If `Φ` and `Ψ` are equivalent presentations, so are `keepSites Φ` and `keepSites Ψ`. The three
changes of presentation are handled explicitly: the occurrences are matched by the same bijection;
at each, the bijection of rays makes the renamed list of rays of one star a permutation of the
list of the other (`List.ofFn_comp_perm`); removing the rays of no site colour keeps the
permutation, since renaming keeps colours (`sited_rename`); and the permuted lists give the
bijection of the remaining rays (`RawStar.nonempty_variantMap_of_perm`, through #223's
`List.Perm.exists_indexBijection`), after the same renaming of variables
(`starKeepSites_variantMap`). No existing lemma gave this: #292's `eraseUnlinked` colour-erases rays
in place rather than removing them, and the presentation lemmas of `Behaviours` concern
orthogonality. With #335's `stableTest_execution` and `rootedTest_keepSites`:
`(keepSites (Ex_A Φ')).PresentationEquivalent (switchingTest Γ ϕ)` for every eligible structure
(well formed, well typed, cut-free, conclusions `Γ`) and every switching `ϕ`
(`ProofStructure.keepSites_execution`), the statement #335's review kept apart from #335.

**2. Executing the test first keeps the verdict: a verdict agreement, not a pre-execution lemma.**
For an eligible structure with stable vehicle `V`, a switching `ϕ` and the stable source test
`Φ' = stableTest? (switchingOf ϕ)`:
- `V ⊎ Φ'` passes #292's `O_L` at the sites the structure uses (addresses and positions, since `Φ'`
  has position rays) exactly when `V ⊎ Ex_A(Φ')` passes it at the leaf sites of `Γ`
  (`ProofStructure.orthogonalLinearAt_stableTest_iff_execution`);
- `V ⊎ Φ'` has exactly one correct saturated class at the site colours exactly when
  `V ⊎ Ex_A(Φ')` does (`ProofStructure.singleClass_stableTest_iff_execution`, #337's
  `SingleClass`);
both with the roots of `Ex_A(Φ')` kept and with them erased (`keepSites`). The proof does not go
through execution. Each side is shown equivalent to the verdict of `V ⊎ Test(⊢ Γ)^ϕ`, that is, to
the switching graph of `p.switchingOf ϕ`:
- the source side by #294's stable correspondence (`stable_linearAt`, `finiteClasses_stable_iff`,
  `singleClass_stable_iff`) with #240's Cor 4.32 and #332's per-switching bridge, and #337's
  `switchingTest_singleClass_iff` (`orthogonalLinearAt_stableTest_iff`,
  `singleClass_stableTest_iff`);
- the executed side by #335: `Ex_A(Φ')` presents `rootedTest Γ ϕ`, and the roots change neither
  verdict (`orthogonalLinearAt_rootedTest_iff`, `singleClass_rootedTest_iff`).
In graph form (`orthogonalLinearAt_execution_iff_not_hasCycle`, `singleClass_execution_iff_tree`):
`V ⊎ Ex_A(Φ')` passes `O_L` exactly when the switching graph has no cycle, and has one class
exactly when there is a live position and the switching graph is a forest and connected: the
counting-classes reading, in this reconstruction, of thesis §68.21's first two points for
`Φ^ax ⊎ Ex(Φ_S^φ)`.

**The roots, and which partner of `V`.** A root `q_{(k, ε)}(X)` has no site colour and is last in
its star, so `rootedTest Γ ϕ` and `switchingTest Γ ϕ` have the same occurrences and the same rays
with a site colour at the same references (`RawConstellation.SelectedRaysAgree`,
`switchingTest_selectedRaysAgree`). Support, partners, locations, links, cycles and components are
read on those rays, so beside any `V` the two give the same `O_L` verdict and, for an eligible `V`,
the same one-class verdict. Either is a right partner for these verdicts; `Ex_A(Φ')` itself is the
rooted one, so the corollary is stated for it as it is, and again after `keepSites`. The roots would
matter on sets of entries (a closed component's entry keeps its root) and for §68.21's third point
(normalising into the star of the uncoloured rays), neither of which is treated here.

**What is not claimed.**
- A pre-execution lemma in the style of ES2022 Lemma 3.17 or 5.2: no correspondence of the classes
  or entries of `V ⊎ Φ'` and `V ⊎ Ex_A(Φ')` is proved, only the agreement of the two verdicts.
- ES2022 Prop 5.7 (adapters) and Lemma 5.2 as printed; thesis §68.21 as printed (the thesis's
  execution, its third point).
- Sets of entries; tests with cuts.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Permuted rays -/

section Permuted

/-- **Reindexing a list of rays by a bijection permutes it.** -/
theorem List.ofFn_comp_perm {α : Type} {n m : Nat} (e : IndexBijection (Fin n) (Fin m))
    (g : Fin m → α) : (List.ofFn (g ∘ e.forward)).Perm (List.ofFn g) := by
  have h₁ : List.ofFn (g ∘ e.forward) = ((List.finRange n).map e.forward).map g := by
    rw [List.map_map, List.finRange, List.map_ofFn]; rfl
  have h₂ : List.ofFn g = (List.finRange m).map g := by
    rw [List.finRange, List.map_ofFn]; rfl
  rw [h₁, h₂]
  refine List.Perm.map g ((List.perm_ext_iff_of_nodup ?_ (List.nodup_finRange m)).mpr fun y => ?_)
  · exact List.pairwise_map.mpr ((List.nodup_finRange n).imp fun h he => h (e.forward_injective he))
  · simp only [List.mem_map, List.mem_finRange, true_and, iff_true]
    exact ⟨e.backward y, e.rightInv y⟩

/-- **Stars whose lists of rays are permutations of one another are variants**, as data: a
bijection of their rays and no renaming. -/
theorem RawStar.nonempty_variantMap_of_perm {a b : RawStar σ}
    (h : (List.ofFn a.2).Perm (List.ofFn b.2)) : Nonempty (a.VariantMap b) := by
  obtain ⟨π, hπ⟩ := List.Perm.exists_indexBijection h
  have ha : (List.ofFn a.2).length = a.1 := List.length_ofFn
  have hb : (List.ofFn b.2).length = b.1 := List.length_ofFn
  refine ⟨⟨⟨fun i => Fin.cast hb (π.forward (Fin.cast ha.symm i)),
    fun j => Fin.cast ha (π.backward (Fin.cast hb.symm j)), fun i => ?_, fun j => ?_⟩,
    VariablePermutation.identity, fun i => ?_⟩⟩
  · simp [π.leftInv]
  · simp [π.rightInv]
  · have := hπ (Fin.cast ha.symm i)
    simp only [List.get_eq_getElem, List.getElem_ofFn] at this
    exact (Term.rename_id _).trans this

end Permuted

/-! ## Rays of no selected colour are inert -/

section SelectedRays

variable {X Y X' Y' : RawConstellation σ} {S : Bool → Nat → Prop}

/-- **`X` and `Y` agree on their rays with a colour of `S`**: they have the same occurrences, and a
ray of either with a colour of `S` is the ray of the other at the same star and position. They may
differ in rays of no colour of `S`, which no link for `S` reaches. -/
structure RawConstellation.SelectedRaysAgree (S : Bool → Nat → Prop) (X Y : RawConstellation σ) :
    Prop where
  occurs : ∀ k, (X k).isSome = (Y k).isSome
  left : ∀ {i t : Nat} {v : Term σ}, X.rayRef i t = some v → HasSelectedColour S v →
    Y.rayRef i t = some v
  right : ∀ {i t : Nat} {v : Term σ}, Y.rayRef i t = some v → HasSelectedColour S v →
    X.rayRef i t = some v

namespace RawConstellation.SelectedRaysAgree

theorem refl (X : RawConstellation σ) : X.SelectedRaysAgree S X :=
  ⟨fun _ => rfl, fun h _ => h, fun h _ => h⟩

theorem symm (h : X.SelectedRaysAgree S Y) : Y.SelectedRaysAgree S X :=
  ⟨fun k => (h.occurs k).symm, h.right, h.left⟩

theorem disjointUnion (h : X.SelectedRaysAgree S Y) (h' : X'.SelectedRaysAgree S Y') :
    (X.disjointUnion X').SelectedRaysAgree S (Y.disjointUnion Y') where
  occurs k := by
    unfold RawConstellation.disjointUnion
    split
    · exact h.occurs _
    · exact h'.occurs _
  left {i t v} hv hs := by
    rw [RawConstellation.rayRef_disjointUnion] at hv ⊢
    by_cases hi : i % 2 = 0 <;> simp only [hi, ↓reduceIte] at hv ⊢
    · exact h.left hv hs
    · exact h'.left hv hs
  right {i t v} hv hs := by
    rw [RawConstellation.rayRef_disjointUnion] at hv ⊢
    by_cases hi : i % 2 = 0 <;> simp only [hi, ↓reduceIte] at hv ⊢
    · exact h.right hv hs
    · exact h'.right hv hs

/-- **The links are the same.** -/
theorem linkedRefs (h : X.SelectedRaysAgree S Y) :
    ∀ (a b : Nat × Nat) (v w : Term σ), X.rayRef a.1 a.2 = some v → X.rayRef b.1 b.2 = some w →
      Dual S v w →
        ∃ v' w', Y.rayRef a.1 a.2 = some v' ∧ Y.rayRef b.1 b.2 = some w' ∧ Dual S v' w' :=
  fun _ _ v w ha hb hd => ⟨v, w, h.left ha hd.1, h.left hb hd.2.1, hd⟩

/-- **A selected ray of `Y` is a ray of `X`**, at the same star and position. -/
theorem ray (h : X.SelectedRaysAgree S Y) {i : Nat} (r : IndexedRay Y i)
    (hr : HasSelectedColour S r.value) :
    ∃ r' : IndexedRay X i, r'.index.val = r.index.val ∧ r'.value = r.value :=
  RawConstellation.exists_ray_of_rayRef (h.right r.rayRef_eq hr)

theorem supportBelow {N : Nat} (h : X.SelectedRaysAgree S Y) (hX : X.SupportBelow N) :
    Y.SupportBelow N :=
  fun i hi => hX i ((h.occurs i).trans hi)

theorem nonempty (h : X.SelectedRaysAgree S Y) (hX : Nonempty X.Occurrence) :
    Nonempty Y.Occurrence :=
  let ⟨o⟩ := hX
  ⟨⟨o.val, (h.occurs o.val).symm.trans o.property⟩⟩

theorem dependencyAcyclic (h : X.SelectedRaysAgree S Y) (hX : DependencyAcyclic X S) :
    DependencyAcyclic Y S :=
  DependencyAcyclic.of_linkedRefs h.symm.linkedRefs hX

theorem atMostOnePartner (h : X.SelectedRaysAgree S Y) (hX : X.AtMostOnePartner S) :
    Y.AtMostOnePartner S := by
  intro i j j' r s s' hs hs'
  obtain ⟨r₀, -, hr₀⟩ := h.ray r hs.1
  obtain ⟨s₀, hs₀i, hs₀⟩ := h.ray s hs.2.1
  obtain ⟨s₀', hs₀i', hs₀'⟩ := h.ray s' hs'.2.1
  obtain ⟨hj, hk⟩ := hX r₀ s₀ s₀' (by rw [hr₀, hs₀]; exact hs) (by rw [hr₀, hs₀']; exact hs')
  exact ⟨hj, hs₀i.symm.trans (hk.trans hs₀i')⟩

theorem renamingLinked (h : X.SelectedRaysAgree S Y) (hX : X.RenamingLinked S) :
    Y.RenamingLinked S := by
  intro i j s s' hd
  obtain ⟨s₀, -, hs₀⟩ := h.ray s hd.1
  obtain ⟨s₀', -, hs₀'⟩ := h.ray s' hd.2.1
  rw [← hs₀, ← hs₀']
  exact hX s₀ s₀' (by rw [hs₀, hs₀']; exact hd)

theorem locatedAt {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    (h : X.SelectedRaysAgree S Y) (hX : Λ.LocatedAt L S X) : Λ.LocatedAt L S Y := by
  intro i r hr
  obtain ⟨r₀, -, hr₀⟩ := h.ray r hr
  rw [← hr₀]
  exact hX r₀ (by rw [hr₀]; exact hr)

/-- **Membership of `𝒰_L` is the same**: support, partners and locations are read on selected
rays, and with them finitely many classes is acyclicity, which is read on links. -/
theorem linearAt {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    (h : X.SelectedRaysAgree S Y) (hX : Λ.LinearAt S L X) : Λ.LinearAt S L Y := by
  obtain ⟨⟨⟨N, hN⟩, hone, hf⟩, hl⟩ := hX
  have hlY : Λ.LocatedAt L S Y := h.locatedAt hl
  have honeY : Y.AtMostOnePartner S := h.atMostOnePartner hone
  have hacyc := (hone.finiteClasses_iff_dependencyAcyclic hN
    (Locations.LocatedAt.renamingLinked hl)).mp hf
  exact ⟨⟨⟨N, h.supportBelow hN⟩, honeY,
    (honeY.finiteClasses_iff_dependencyAcyclic (h.supportBelow hN)
      (Locations.LocatedAt.renamingLinked hlY)).mpr (h.dependencyAcyclic hacyc)⟩, hlY⟩

theorem linearAt_iff {Loc : Type} {Λ : Locations σ Loc} {L : Loc → Prop}
    (h : X.SelectedRaysAgree S Y) : Λ.LinearAt S L X ↔ Λ.LinearAt S L Y :=
  ⟨h.linearAt, h.symm.linearAt⟩

/-- **One class in one exactly when in the other**, with at most one partner: one class is one
component with no cycle (#337's `AtMostOnePartner.singleClass_iff`), and components and cycles are
read on links. -/
theorem singleClass {N : Nat} (h : X.SelectedRaysAgree S Y) (hN : X.SupportBelow N)
    (hone : X.AtMostOnePartner S) (hlink : X.RenamingLinked S) (hX : X.SingleClass S) :
    Y.SingleClass S := by
  have hacyc := hone.dependencyAcyclic_of_singleClass hN hlink hX
  obtain ⟨hne, hreach⟩ := (hone.singleClass_iff hN hlink hacyc).mp hX
  have honeY : Y.AtMostOnePartner S := h.atMostOnePartner hone
  have hlinkY : Y.RenamingLinked S := h.renamingLinked hlink
  refine (honeY.singleClass_iff (h.supportBelow hN) hlinkY
    (h.dependencyAcyclic hacyc)).mpr ⟨h.nonempty hne, fun o o' => ?_⟩
  exact (hreach ⟨o.val, (h.occurs o.val).trans o.property⟩
    ⟨o'.val, (h.occurs o'.val).trans o'.property⟩).of_linkedRefs h.linkedRefs

end RawConstellation.SelectedRaysAgree

/-- **A ray of no selected colour added at the end of a one-star constellation.** -/
theorem selectedRaysAgree_ofList_append {l : List (Term σ)} {r : Term σ}
    (hr : ¬ HasSelectedColour S r) :
    (RawConstellation.ofList [listStar l]).SelectedRaysAgree S
      (RawConstellation.ofList [listStar (l ++ [r])]) where
  occurs k := by cases k <;> rfl
  left {i t v} hv _ := by
    rw [rayRef_ofList_listStar] at hv ⊢
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hv ⊢
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1]
      exact hv
    · simp only [hi, ↓reduceIte] at hv
      cases hv
  right {i t v} hv hs := by
    rw [rayRef_ofList_listStar] at hv ⊢
    by_cases hi : i = 0
    · simp only [hi, ↓reduceIte] at hv ⊢
      by_cases ht : t < l.length
      · rw [List.getElem?_append_left ht] at hv
        exact hv
      · rw [List.getElem?_append_right (by omega), List.getElem?_singleton] at hv
        split at hv
        · obtain rfl := Option.some.inj hv
          exact absurd hs hr
        · cases hv
    · simp only [hi, ↓reduceIte] at hv
      cases hv

end SelectedRays

/-- **`𝒰_L` does not see the presentation.** -/
theorem Locations.linearAt_congr {Loc : Type} {Λ : Locations σ Loc} {S : Bool → Nat → Prop}
    {L : Loc → Prop} {X Y : RawConstellation σ} (e : X.PresentationEquiv Y) :
    Λ.LinearAt S L X ↔ Λ.LinearAt S L Y :=
  ⟨fun h => ⟨((baseUniverse_linearConstellations S).congr e).mp h.1,
      Locations.LocatedAt.of_presentationEquiv e h.2⟩,
    fun h => ⟨((baseUniverse_linearConstellations S).congr e).mpr h.1,
      Locations.LocatedAt.of_presentationEquiv e.symm h.2⟩⟩

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Erasing the roots respects equivalence of presentations -/

section KeepSites

/-- **Renaming keeps whether a ray has a site colour.** -/
theorem sited_rename (ρ : Nat → Nat) (t : Term signature) : sited (Term.rename ρ t) = sited t := by
  unfold sited
  rw [show HasSelectedColour selectStable (Term.rename ρ t) = HasSelectedColour selectStable t from
    propext (hasSelectedColour_rename _ _ _)]

/-- **Removing the unsited rays of variant stars gives variant stars**: the bijection of rays
restricts to the sited rays, which a renaming keeps (`sited_rename`), and the renaming is kept. -/
theorem starKeepSites_variantMap {a b : RawStar signature} (f : a.VariantMap b) :
    Nonempty ((starKeepSites a).VariantMap (starKeepSites b)) := by
  let ρ := f.permutation.forward
  let l := (List.ofFn a.2).filter sited
  have hb : (List.ofFn b.2).Perm ((List.ofFn a.2).map (Term.rename ρ)) := by
    rw [List.map_ofFn]
    have : (Term.rename ρ ∘ a.2) = b.2 ∘ f.rays.forward := funext f.maps
    rw [this]
    exact (List.ofFn_comp_perm f.rays b.2).symm
  have hfilter : ((List.ofFn a.2).map (Term.rename ρ)).filter sited = l.map (Term.rename ρ) := by
    rw [List.filter_map]
    congr 1
    exact List.filter_congr fun t _ => sited_rename ρ t
  have hperm : (List.ofFn (renameRawStar f.permutation (listStar l)).2).Perm
      (List.ofFn (starKeepSites b).2) := by
    have e₁ : List.ofFn (renameRawStar f.permutation (listStar l)).2 = l.map (Term.rename ρ) := by
      change List.ofFn (fun i => Term.rename ρ ((listStar l).2 i)) = _
      conv => rhs; rw [← List.ofFn_getElem (xs := l)]
      rw [List.map_ofFn]
      rfl
    have e₂ : List.ofFn (starKeepSites b).2 = (List.ofFn b.2).filter sited := List.ofFn_getElem
    rw [e₁, e₂, ← hfilter]
    exact (hb.filter sited).symm
  obtain ⟨g⟩ := RawStar.nonempty_variantMap_of_perm hperm
  exact ⟨(RawStar.VariantMap.rename f.permutation (listStar l)).trans g⟩

theorem keepSites_isSome (Φ : RawConstellation signature) (i : Nat) :
    (keepSites Φ i).isSome = (Φ i).isSome :=
  Option.isSome_map

theorem keepSites_starAt (Φ : RawConstellation signature) (o : (keepSites Φ).Occurrence) :
    (keepSites Φ).starAt o =
      starKeepSites (Φ.starAt ⟨o.val, (keepSites_isSome Φ o.val).symm.trans o.property⟩) :=
  Option.get_map

/-- **Erasing the roots respects equivalence of presentations**: if `Φ` and `Ψ` are equivalent
presentations, so are `keepSites Φ` and `keepSites Ψ`. The occurrences are those of `Φ` and `Ψ`,
matched by the same bijection; at each, the bijection of rays restricts to the rays with a site
colour, and the renaming of variables is the same, since renaming keeps colours. -/
theorem keepSites_presentationEquivalent {Φ Ψ : RawConstellation signature}
    (h : Φ.PresentationEquivalent Ψ) : (keepSites Φ).PresentationEquivalent (keepSites Ψ) := by
  obtain ⟨e⟩ := h
  let toΦ : (keepSites Φ).Occurrence → Φ.Occurrence := fun o =>
    ⟨o.val, (keepSites_isSome Φ o.val).symm.trans o.property⟩
  let ofΦ : Φ.Occurrence → (keepSites Φ).Occurrence := fun o =>
    ⟨o.val, (keepSites_isSome Φ o.val).trans o.property⟩
  let toΨ : (keepSites Ψ).Occurrence → Ψ.Occurrence := fun o =>
    ⟨o.val, (keepSites_isSome Ψ o.val).symm.trans o.property⟩
  let ofΨ : Ψ.Occurrence → (keepSites Ψ).Occurrence := fun o =>
    ⟨o.val, (keepSites_isSome Ψ o.val).trans o.property⟩
  let occ : IndexBijection (keepSites Φ).Occurrence (keepSites Ψ).Occurrence :=
    { forward := fun o => ofΨ (e.occurrence.forward (toΦ o))
      backward := fun o => ofΦ (e.occurrence.backward (toΨ o))
      leftInv := fun o => by
        have h := congrArg Subtype.val (e.occurrence.leftInv (toΦ o))
        exact Subtype.ext h
      rightInv := fun o => by
        have h := congrArg Subtype.val (e.occurrence.rightInv (toΨ o))
        exact Subtype.ext h }
  have hstar : ∀ o, Nonempty (((keepSites Φ).starAt o).VariantMap
      ((keepSites Ψ).starAt (occ.forward o))) := fun o => by
    rw [keepSites_starAt, keepSites_starAt]
    exact starKeepSites_variantMap (e.star (toΦ o))
  exact ⟨⟨occ, fun o => Classical.choice (hstar o)⟩⟩

/-- **The located test is the pre-executed stable test with its roots erased, up to presentation**:
for an eligible structure and a switching `ϕ`, removing the rays of no site colour from the
execution `Ex_A(stableTest? (switchingOf ϕ))` along the position-site colours gives a presentation
of #307's `switchingTest Γ ϕ`. #335's `stableTest_execution` with `keepSites_presentationEquivalent`
and #335's `rootedTest_keepSites`. -/
theorem ProofStructure.keepSites_execution {n : Nat} {p : ProofStructure n}
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (ϕ : Switching) {Φ' : RawConstellation signature}
    (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ') :
    (keepSites (rayInjectiveExecutionRaw hMGU Φ' selectPosition)).PresentationEquivalent
      (switchingTest Γ ϕ) :=
  rootedTest_keepSites Γ ϕ ▸ keepSites_presentationEquivalent
    (ProofStructure.stableTest_execution hMGU hwf hcut hty hΓ ϕ hΦ')

/-- **The stable test exists, and its execution with the roots erased presents the located test**,
for every switching. -/
theorem ProofStructure.exists_keepSites_execution {n : Nat} {p : ProofStructure n}
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
    (ϕ : Switching) :
    ∃ Φ', p.stableTest? (p.switchingOf ϕ) = some Φ' ∧
      (keepSites (rayInjectiveExecutionRaw hMGU Φ' selectPosition)).PresentationEquivalent
        (switchingTest Γ ϕ) := by
  obtain ⟨Φ', hΦ', -⟩ := ProofStructure.exists_stableTest_execution hMGU hwf hcut hty hΓ ϕ
  exact ⟨Φ', hΦ', ProofStructure.keepSites_execution hMGU hwf hcut hty hΓ ϕ hΦ'⟩

end KeepSites

/-! ## The roots under the located pole -/

section Roots

/-- **The located test and the rooted test agree on their rays with a site colour**: the roots
`q_{(k, ε)}(X)`, added at the end of the root stars, have none. -/
theorem rootedConclusionsTest_selectedRaysAgree (ϕ : Switching) : ∀ L : List (Formula × Nat),
    (conclusionsTest ϕ L).SelectedRaysAgree selectStable (rootedConclusionsTest ϕ L)
  | [] => .refl _
  | (_, _) :: L =>
      (((selectedRaysAgree_ofList_append (not_selected_vertexTerm _)).disjointUnion
        (.refl _)).disjointUnion (rootedConclusionsTest_selectedRaysAgree ϕ L))

theorem switchingTest_selectedRaysAgree (Γ : List Formula) (ϕ : Switching) :
    (switchingTest Γ ϕ).SelectedRaysAgree selectStable (rootedTest Γ ϕ) :=
  rootedConclusionsTest_selectedRaysAgree ϕ _

/-- **`O_L` does not see the presentation of its right side.** -/
theorem orthogonalLinearAt_congr_right {L : StableSite → Prop} {X Y Y' : RawConstellation signature}
    (e : Y.PresentationEquiv Y') :
    stableLocations.OrthogonalLinearAt selectStable L X Y ↔
      stableLocations.OrthogonalLinearAt selectStable L X Y' :=
  Locations.linearAt_congr ((RawConstellation.PresentationEquiv.refl X).disjointUnion e)

/-- **The roots do not change `O_L`**: for any `V`, `V` is orthogonal (`O_L`, at the leaf sites)
to the rooted test exactly when it is to the located test. The roots have no site colour, so they
are linked to nothing and located nowhere, and `O_L` counts classes. -/
theorem orthogonalLinearAt_rootedTest_iff (Γ : List Formula) (ϕ : Switching)
    (V : RawConstellation signature) :
    stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (rootedTest Γ ϕ) ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ) :=
  (((RawConstellation.SelectedRaysAgree.refl V).disjointUnion
    (switchingTest_selectedRaysAgree Γ ϕ)).linearAt_iff).symm

end Roots

/-! ## The observation corollary -/

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

section Observation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (hwf : p.WellFormed = true) (hcut : p.cuts = []) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) {Γ : List Formula} (hΓ : p.conclusions.map label = Γ)
  {V : RawConstellation signature} (hV : p.stableVehicle? = some V) (ϕ : Switching)
  {Φ' : RawConstellation signature} (hΦ' : p.stableTest? (p.switchingOf ϕ) = some Φ')

include hwf hcut hty hΓ hV in
/-- **The roots do not change one class**: `V ⊎ rootedTest Γ ϕ` has exactly one class exactly when
`V ⊎ Test(⊢ Γ)^ϕ` does, counting classes. -/
theorem singleClass_rootedTest_iff :
    (V.disjointUnion (rootedTest Γ ϕ)).SingleClass selectStable ↔
      (V.disjointUnion (switchingTest Γ ϕ)).SingleClass selectStable := by
  have h := (RawConstellation.SelectedRaysAgree.refl V).disjointUnion
    (switchingTest_selectedRaysAgree Γ ϕ)
  obtain ⟨_, hNV⟩ := stableVehicle_supportBelow hV
  obtain ⟨_, hNT⟩ := conclusionsTest_supportBelow ϕ (LocatedBasis.indexed Γ 0)
  have hN : (V.disjointUnion (switchingTest Γ ϕ)).SupportBelow _ := hNV.disjointUnion hNT
  have hone : (V.disjointUnion (switchingTest Γ ϕ)).AtMostOnePartner selectStable :=
    union_atMostOnePartner hwf hcut hty hΓ hV ϕ
  have hlink : (V.disjointUnion (switchingTest Γ ϕ)).RenamingLinked selectStable :=
    Locations.LocatedAt.renamingLinked (Locations.LocatedAt.disjointUnion
      (stableVehicle_linearAt hwf hcut hty hΓ hV).2 (switchingTest_linearAt Γ ϕ).2)
  exact ⟨h.symm.singleClass (h.supportBelow hN) (h.atMostOnePartner hone) (h.renamingLinked hlink),
    h.singleClass hN hone hlink⟩

include hwf hcut hty hΓ hΦ' in
/-- **A star of the stable test or vehicle gives a live position.** -/
theorem live_ne_nil_of_stableUnion {k : Nat} (hk : ((V.disjointUnion Φ') k).isSome)
    (hV : p.stableVehicle? = some V) : p.live ≠ [] := by
  by_cases he : k % 2 = 0
  · have hk' : (V (k / 2)).isSome := by simpa [RawConstellation.disjointUnion, he] using hk
    refine (nonempty_switchingTest_iff hwf hcut hty hΓ hV ϕ).mp
      ⟨⟨2 * (k / 2), ?_⟩⟩
    simpa [RawConstellation.disjointUnion] using hk'
  · have hk' : (Φ' (k / 2)).isSome := by simpa [RawConstellation.disjointUnion, he] using hk
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk'
    have hvert : ∃ x C, IsVertex Γ x C := by
      cases stableTest_sourceStar hwf hcut hty hΓ ϕ hΦ' hs with
      | atom hx => obtain ⟨C, hC, -⟩ := hx; exact ⟨_, C, hC⟩
      | tensor hx => exact ⟨_, _, hx⟩
      | parKept hx => exact ⟨_, _, hx⟩
      | parCut hx => exact ⟨_, _, hx⟩
      | @conclusion k B hB => exact ⟨(k, []), B, B, hB, by cases B <;> rfl⟩
    obtain ⟨x, C, hx⟩ := hvert
    obtain ⟨v, hv, -⟩ := exists_name?_of_isVertex hwf hty hΓ hx
    exact List.ne_nil_of_mem hv

include hwf hcut hty hΓ hV hΦ' in
/-- **The source side, `O_L`**: the stable vehicle `V` beside the stable source test `Φ'`, at the
sites the structure uses (addresses and positions), passes `O_L` exactly when `V` beside the located
test does at the leaf sites. Both are the switching graph's acyclicity: #294's `stable_linearAt`
and `finiteClasses_stable_iff` with #240's Cor 4.32 on one side, #332's per-switching bridge on the
other. -/
theorem orthogonalLinearAt_stableTest_iff :
    stableLocations.OrthogonalLinearAt selectStable p.UsesSite V Φ' ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ) := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  have hnamed := named_of_wellTyped hwf hty
  rw [← orthogonalFinClasses_iff_orthogonalLinearAt hwf hcut hty hΓ hV ϕ hΦ hΨ]
  change stableLocations.LinearAt selectStable p.UsesSite (V.disjointUnion Φ') ↔ _
  rw [Locations.linearAt_congr (RawConstellation.disjointUnion_comm V Φ')]
  exact ⟨fun h => (finiteClasses_stable_iff hwf hcut hnamed hΦ hΨ hΦ' hV).mpr h.1.2.2,
    fun h => stable_linearAt hwf hcut hnamed hΦ hΨ hΦ' hV
      ((forest_iff_orthogonalFinClasses hwf hcut hΦ hΨ).mpr h)⟩

include hwf hcut hty hΓ hV hΦ' in
/-- **The source side, one class**: `V ⊎ Φ'` has exactly one class, at the site colours, exactly
when `V ⊎ Test(⊢ Γ)^ϕ` does. Both are the switching graph's being a tree with a live position:
#294's `singleClass_stable_iff` with #240's Cor 4.32 (second point) on one side, #337's
`switchingTest_singleClass_iff` on the other. -/
theorem singleClass_stableTest_iff :
    (V.disjointUnion Φ').SingleClass selectStable ↔
      (V.disjointUnion (switchingTest Γ ϕ)).SingleClass selectStable := by
  obtain ⟨Φ, hΦ⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (switchingOf_length ϕ))
  obtain ⟨Ψ, hΨ⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
  have hnamed := named_of_wellTyped hwf hty
  have e := RawConstellation.disjointUnion_comm V Φ'
  have h₁ : (V.disjointUnion Φ').SingleClass selectStable ↔ OrthogonalOneClasses selectCT Φ Ψ :=
    ⟨fun h => (singleClass_stable_iff hwf hcut hnamed hΦ hΨ hΦ' hV).mpr (h.of_presentationEquiv e),
      fun h => ((singleClass_stable_iff hwf hcut hnamed hΦ hΨ hΦ' hV).mp h).of_presentationEquiv
        e.symm⟩
  rw [h₁, switchingTest_singleClass_iff hwf hcut hty hΓ hV ϕ]
  by_cases hlive : p.live = []
  · refine ⟨fun h => absurd hlive ?_, fun h => absurd hlive h.1⟩
    obtain ⟨⟨k, hk⟩⟩ := (((singleClass_stable_iff hwf hcut hnamed hΦ hΨ hΦ' hV).mp
      h).of_presentationEquiv e.symm).nonempty
    exact live_ne_nil_of_stableUnion hwf hcut hty hΓ ϕ hΦ' hk hV
  · rw [← forest_connected_iff_orthogonalOneClasses hwf hcut hΦ hΨ hlive]
    exact ⟨fun h => ⟨hlive, h⟩, fun h => h.2⟩

include hwf hcut hty hΓ hΦ' in
/-- **The executed side, `O_L`**: `V` beside `Ex_A(Φ')` passes `O_L` at the leaf sites exactly when
`V` beside the located test does. `Ex_A(Φ')` presents the rooted test (#335), and the roots do not
change `O_L` (`orthogonalLinearAt_rootedTest_iff`). -/
theorem orthogonalLinearAt_execution_iff :
    stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V
        (rayInjectiveExecutionRaw hMGU Φ' selectPosition) ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ) := by
  obtain ⟨e⟩ := stableTest_execution hMGU hwf hcut hty hΓ ϕ hΦ'
  exact (orthogonalLinearAt_congr_right e).trans (orthogonalLinearAt_rootedTest_iff Γ ϕ V)

include hwf hcut hty hΓ hΦ' in
/-- **The executed side with the roots erased, `O_L`**: by `keepSites_execution`. -/
theorem orthogonalLinearAt_keepSites_execution_iff :
    stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V
        (keepSites (rayInjectiveExecutionRaw hMGU Φ' selectPosition)) ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V (switchingTest Γ ϕ) := by
  obtain ⟨e⟩ := keepSites_execution hMGU hwf hcut hty hΓ ϕ hΦ'
  exact orthogonalLinearAt_congr_right e

include hwf hcut hty hΓ hV hΦ' in
/-- **The executed side, one class**: `V ⊎ Ex_A(Φ')` has exactly one class exactly when
`V ⊎ Test(⊢ Γ)^ϕ` does. -/
theorem singleClass_execution_iff :
    (V.disjointUnion (rayInjectiveExecutionRaw hMGU Φ' selectPosition)).SingleClass selectStable ↔
      (V.disjointUnion (switchingTest Γ ϕ)).SingleClass selectStable := by
  obtain ⟨e⟩ := stableTest_execution hMGU hwf hcut hty hΓ ϕ hΦ'
  have f := (RawConstellation.PresentationEquiv.refl V).disjointUnion e
  exact ⟨fun h => (singleClass_rootedTest_iff hwf hcut hty hΓ hV ϕ).mp (h.of_presentationEquiv f),
    fun h => ((singleClass_rootedTest_iff hwf hcut hty hΓ hV ϕ).mpr h).of_presentationEquiv f.symm⟩

include hwf hcut hty hΓ hΦ' in
/-- **The executed side with the roots erased, one class.** -/
theorem singleClass_keepSites_execution_iff :
    (V.disjointUnion (keepSites (rayInjectiveExecutionRaw hMGU Φ' selectPosition))).SingleClass
        selectStable ↔
      (V.disjointUnion (switchingTest Γ ϕ)).SingleClass selectStable := by
  obtain ⟨e⟩ := keepSites_execution hMGU hwf hcut hty hΓ ϕ hΦ'
  have f := (RawConstellation.PresentationEquiv.refl V).disjointUnion e
  exact ⟨fun h => h.of_presentationEquiv f, fun h => h.of_presentationEquiv f.symm⟩

include hwf hcut hty hΓ hV hΦ' in
/-- **Executing the test first keeps the `O_L` verdict** (a verdict agreement in the reconstruction
following thesis §68.6, counting classes, under `hMGU`): for an eligible structure with stable vehicle `V`, a switching `ϕ` and
the stable source test `Φ'`, `V ⊎ Φ'` lies in `𝒰_L` at the sites the structure uses exactly when
`V ⊎ Ex_A(Φ')` lies in `𝒰_L` at the leaf sites, with the roots kept; and exactly when it does with
them erased. Not a pre-execution lemma: both sides are shown equivalent to `V ⊎ Test(⊢ Γ)^ϕ`'s
verdict, that is, to the acyclicity of the switching graph. -/
theorem orthogonalLinearAt_stableTest_iff_execution :
    (stableLocations.OrthogonalLinearAt selectStable p.UsesSite V Φ' ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V
        (rayInjectiveExecutionRaw hMGU Φ' selectPosition)) ∧
    (stableLocations.OrthogonalLinearAt selectStable p.UsesSite V Φ' ↔
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V
        (keepSites (rayInjectiveExecutionRaw hMGU Φ' selectPosition))) :=
  ⟨(orthogonalLinearAt_stableTest_iff hwf hcut hty hΓ hV ϕ hΦ').trans
      (orthogonalLinearAt_execution_iff hMGU hwf hcut hty hΓ ϕ hΦ').symm,
    (orthogonalLinearAt_stableTest_iff hwf hcut hty hΓ hV ϕ hΦ').trans
      (orthogonalLinearAt_keepSites_execution_iff hMGU hwf hcut hty hΓ ϕ hΦ').symm⟩

include hwf hcut hty hΓ hV hΦ' in
/-- **Executing the test first keeps the one-class verdict**: `V ⊎ Φ'` has exactly one class
exactly when `V ⊎ Ex_A(Φ')` does, with the roots kept, and exactly when it does with them erased.
A verdict agreement, not a pre-execution lemma: each side is shown equivalent to
`V ⊎ Test(⊢ Γ)^ϕ`'s one class, that is, to the switching graph's being a tree with a live
position. -/
theorem singleClass_stableTest_iff_execution :
    ((V.disjointUnion Φ').SingleClass selectStable ↔
      (V.disjointUnion (rayInjectiveExecutionRaw hMGU Φ' selectPosition)).SingleClass
        selectStable) ∧
    ((V.disjointUnion Φ').SingleClass selectStable ↔
      (V.disjointUnion (keepSites (rayInjectiveExecutionRaw hMGU Φ' selectPosition))).SingleClass
        selectStable) :=
  ⟨(singleClass_stableTest_iff hwf hcut hty hΓ hV ϕ hΦ').trans
      (singleClass_execution_iff hMGU hwf hcut hty hΓ hV ϕ hΦ').symm,
    (singleClass_stableTest_iff hwf hcut hty hΓ hV ϕ hΦ').trans
      (singleClass_keepSites_execution_iff hMGU hwf hcut hty hΓ ϕ hΦ').symm⟩

include hwf hcut hty hΓ hV hΦ' in
/-- **The pre-executed test beside the vehicle, acyclicity** (thesis §68.21's first point, read
counting classes with `O_L` for `|Ex(Φ)| < ∞`): `V ⊎ Ex_A(Φ')` passes `O_L` at the leaf sites
exactly when the switching graph of `p.switchingOf ϕ` has no cycle. From
`orthogonalLinearAt_execution_iff` and #332's `switchingTest_acyclic_iff_not_hasCycle`. -/
theorem orthogonalLinearAt_execution_iff_not_hasCycle :
    stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) V
        (rayInjectiveExecutionRaw hMGU Φ' selectPosition) ↔
      ¬ (p.switching (p.switchingOf ϕ)).HasCycle := by
  rw [orthogonalLinearAt_execution_iff hMGU hwf hcut hty hΓ ϕ hΦ',
    Locations.orthogonalLinearAt_iff_dependencyAcyclic (stableVehicle_linearAt hwf hcut hty hΓ hV)
      (switchingTest_linearAt Γ ϕ),
    ← switchingTest_acyclic_iff_not_hasCycle hwf hcut hty hΓ hV ϕ]
  exact ⟨fun h => h.2, fun h => ⟨union_atMostOnePartner hwf hcut hty hΓ hV ϕ, h⟩⟩

include hwf hcut hty hΓ hV hΦ' in
/-- **The pre-executed test beside the vehicle, one class** (thesis §68.21's second point, read
counting classes for `|Ex(Φ)| = 1`): `V ⊎ Ex_A(Φ')` has exactly one class exactly when the
structure has a live position and the switching graph of `p.switchingOf ϕ` is a forest and
connected. From `singleClass_execution_iff` and #337's `switchingTest_singleClass_iff`. -/
theorem singleClass_execution_iff_tree :
    (V.disjointUnion (rayInjectiveExecutionRaw hMGU Φ' selectPosition)).SingleClass selectStable ↔
      p.live ≠ [] ∧ (p.switching (p.switchingOf ϕ)).forest = true ∧
        (p.switching (p.switchingOf ϕ)).connected = true :=
  (singleClass_execution_iff hMGU hwf hcut hty hΓ hV ϕ hΦ').trans
    (switchingTest_singleClass_iff hwf hcut hty hΓ hV ϕ)

end Observation

end ProofStructure

end TranscendentalSyntax.MLL
