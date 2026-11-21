import TranscendentalSyntax.ComponentEntries
import TranscendentalSyntax.DerivationTransport
import TranscendentalSyntax.ExecutionIdempotence
import TranscendentalSyntax.LocatedStructuralCompleteness
import TranscendentalSyntax.ProofStructureTestClasses

/-!
# Located cut elimination: the cut composite of two linkings executes to their composition

#58's C3 programme, follow-up 1 of the C3 cut study. A reconstruction (#58's evidence label 6) of
ES2022 Thm 4.19 ("For an MLL+MIX proof-net R of normal form S, we have Ex(Φ^comp_R) = Φ^ax_S") and
thesis v2 §67.10 ("AEx(Φ^comp_R) ≃_S Φ^ax_S") **at the located level, counting classes, up to
presentation**: on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for,
under `hMGU`, at #294's stable sites, in #292's linear base, with #312's cut wiring `K_A`
(`cutWiring`, a leafwise elaboration motivated by ES2022 Def 4.17, not a proved translation of it).
The level is that of linkings: the premises are vehicles of linkings, not proof structures.

**The statement** (`exists_composesThrough_execution`; at `⊢ Γ, Δ`, `sequent_cutElimination`). Let
`L₁` pair the leaves of `Γ` and `A` (with `A` at the index `k`) and `L₂` those of `A^⊥` and `Δ`
(with `A^⊥` at `m`), each leaf once, and `V₁ = linkingVehicle L₁`, `V₂ = linkingVehicle L₂`. If
`V₁ ⊎ K_A ⊎ V₂` has finitely many classes, then there is a composed linking `L` of the leaves of
`Γ, Δ` (`ComposesThrough`) with `Ex(V₁ ⊎ K_A ⊎ V₂) ≃ linkingVehicle L`: an equivalence of
presentations, one star for each correct saturated class, multiplicities included.
- **The composed linking** (`ComposesThrough`) is defined by contraction: the composite's stars,
  taken two at a time at the two signs of one site, `[w, x] + [x̄, z] ↦ [w, z]`, contract to `L`'s
  link stars. Each pair of `L` is so the two ends of a path through `A`'s and `A^⊥`'s leaves.
  Every composed linking gives the execution (`ComposesThrough.execution`), so any two have
  equivalent vehicles; that they are equal up to order is not proved.
- **The hypothesis.** Finitely many classes is the absence of a cycle in the composite's dependency
  graph (`finiteClasses_compose_iff`, #292). That graph is the atom/cut graph of the study (axiom
  links, and one cut edge per leaf of `A`), since `K_A` is leafwise. With a cycle there are
  infinitely many classes, so the main theorem yields no composed linking (that no `ComposesThrough`
  witness exists at all is not proved): the 2-cycle, two stars at the same two sites
  with opposite signs (`not_finiteClasses_of_parallel`), and every list that contracts to one with
  infinitely many classes (`PairReduces.not_finiteClasses`), as in `LocatedCutEliminationExamples`.

**The route.** It holds for any list of binary stars at distinct signed sites with finitely many
classes (`exists_execution_ofPairs`): its execution is a linkless list of stars whose signed sites
are the list's free ends. One contraction keeps the execution (`PairStep.execution`): by #292's
invariance for the colour-separated linear pair (the two stars, the rest), and because the two stars
alone execute to the star of their other ends (`twoStar_execution`), one tree component whose
entry is its two free rays (#335's `ComponentEntries`). It also keeps distinct sites, finitely many
classes (`RawConstellation.FiniteClasses.iff_of_executionEquivalent`) and the free ends. A
contraction exists while a site carries both signs: the two stars are distinct, since a star
joining the two signs of a site is a loop (`not_dependencyAcyclic_of_loop`), and their outer ends
are at distinct sites, or the two stars are a 2-cycle. The study proposed applying
`ComponentEntries` once to the whole composite, its components being paths; the induction on
contractions reaches the same statement with `ComponentEntries` used on two stars at a time.

**What this is not.**
- Not thesis §67.10's `≃_S` as printed (§67.7: a bijection of stars keeping their sizes and the
  matchability of rays); the relation here is an equivalence of presentations, at the stable
  sites, and the content executed is `V₁ ⊎ K_A ⊎ V₂`, not Def 4.17's `Φ^comp` coloured `±c`.
- Not sets of entries: there a cycle's classes collapse to the one entry `[]`
  (`CyclicCoversExamples.loop_singleEntry`), so a stuck cut looks like an empty normal form. The
  sets reading of Thm 4.19 on `ProofStructure`s is `ProofStructureCutElimination` and #343's
  `ProofStructureCutNormalForm`.
- Not ES2022 Thm 6.12 and not thesis §70.5; not Thm 6.7 with cut.

**Not proved.** The structure level: that the normal form of #343's `exists_cutFree` for a
structure with cuts has the composed linking as its axioms, which needs #294's address/site bridge;
that correct premises give finitely many classes; membership of `linkingVehicle L` in `⟦⊢ Γ, Δ⟧`
through #330 and that `L` is the linking of a derivation (located Thm 6.7 with cut); the verdict of
the composite against located tests; premises that are not linking vehicles.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## Signed sites and lists of binary stars -/

section Sites

/-- **The opposite signed site**: the same site, the other sign. -/
def siteOpposite (y : SignedSite) : SignedSite := (!y.1, y.2)

@[simp] theorem siteOpposite_snd (y : SignedSite) : (siteOpposite y).2 = y.2 := rfl

@[simp] theorem siteOpposite_siteOpposite (y : SignedSite) : siteOpposite (siteOpposite y) = y := by
  obtain ⟨b, ℓ⟩ := y
  simp [siteOpposite]

theorem siteOpposite_ne (y : SignedSite) : siteOpposite y ≠ y := by
  obtain ⟨b, ℓ⟩ := y
  cases b <;> simp [siteOpposite]

theorem siteOpposite_inj {y y' : SignedSite} (h : siteOpposite y = siteOpposite y') : y = y' := by
  rw [← siteOpposite_siteOpposite y, h, siteOpposite_siteOpposite]

/-- **Two signed sites at one site are equal or opposite.** -/
theorem eq_or_eq_siteOpposite {y y' : SignedSite} (h : y.2 = y'.2) :
    y = y' ∨ y = siteOpposite y' := by
  obtain ⟨b, ℓ⟩ := y
  obtain ⟨b', ℓ'⟩ := y'
  simp only at h
  subst h
  cases b <;> cases b' <;> simp [siteOpposite]

theorem signedRay_injective {y y' : SignedSite} (h : signedRay y = signedRay y') : y = y' := by
  obtain ⟨h₁, h₂⟩ := stableRay_inj h
  exact Prod.ext h₁ h₂

theorem dual_signedRay_iff' {x y : SignedSite} :
    Dual selectStable (signedRay x) (signedRay y) ↔ y = siteOpposite x :=
  dual_signedRay_iff

/-- **The pair `e` is `(a, b)` up to orientation.** -/
def SamePair (e : SignedSite × SignedSite) (a b : SignedSite) : Prop := e = (a, b) ∨ e = (b, a)

/-- The ray at the reference `(i, t)` of a list of binary stars, with `t < 2`. -/
theorem rayRef_ofPairs_lt {l : List (SignedSite × SignedSite)} {i t : Nat} {v : Term signature}
    (h : (ofPairs l).rayRef i t = some v) :
    t < 2 ∧ ∃ y, (pairEnds l)[2 * i + t]? = some y ∧ v = signedRay y := by
  rw [rayRef_ofPairs] at h
  by_cases ht : t < 2
  · rw [ite_eq_left_iff.mpr fun h' => absurd ht h'] at h
    obtain ⟨y, hy, hv⟩ := Option.map_eq_some_iff.mp h
    exact ⟨ht, y, hy, hv.symm⟩
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' ht] at h
    cases h

/-- **The reference of an indexed ray, in the list of signed sites.** -/
theorem ray_ofPairs' {l : List (SignedSite × SignedSite)} {i : Nat} (r : IndexedRay (ofPairs l) i) :
    r.index.val < 2 ∧ ∃ y, (pairEnds l)[2 * i + r.index.val]? = some y ∧ r.value = signedRay y :=
  rayRef_ofPairs_lt r.rayRef_eq

/-- **A signed site of the list at the reference `p`** gives the ray at `(p / 2, p % 2)`. -/
theorem rayRef_ofPairs_of_getElem? {l : List (SignedSite × SignedSite)} {p : Nat} {y : SignedSite}
    (h : (pairEnds l)[p]? = some y) : (ofPairs l).rayRef (p / 2) (p % 2) = some (signedRay y) := by
  rw [rayRef_ofPairs, ite_eq_left_iff.mpr fun h' => absurd (Nat.mod_lt _ (by decide)) h',
    show 2 * (p / 2) + p % 2 = p by omega, h]
  rfl

private theorem getElem?_inj {l : List SignedSite} (h : l.Nodup) {p q : Nat} {x : SignedSite}
    (hp : l[p]? = some x) (hq : l[q]? = some x) : p = q := by
  obtain ⟨hp', -⟩ := List.getElem?_eq_some_iff.mp hp
  exact h.eq_of_getElem?_eq hp' (hp.trans hq.symm)

/-- **With distinct signed sites, a ray's value determines its star and position.** -/
theorem ofPairs_ray_inj {l : List (SignedSite × SignedSite)} (h : (pairEnds l).Nodup) {i j : Nat}
    (r : IndexedRay (ofPairs l) i) (s : IndexedRay (ofPairs l) j) (e : r.value = s.value) :
    i = j ∧ r.index.val = s.index.val := by
  obtain ⟨hr, y, hy, hv⟩ := ray_ofPairs' r
  obtain ⟨hs, y', hy', hv'⟩ := ray_ofPairs' s
  obtain rfl := signedRay_injective (hv.symm.trans (e.trans hv'))
  have := getElem?_inj h hy hy'
  omega

/-- **The ray of a signed site's position**, as an indexed ray. -/
theorem exists_ray_ofPairs {l : List (SignedSite × SignedSite)} {i t : Nat} {y : SignedSite}
    (ht : t < 2) (h : (pairEnds l)[2 * i + t]? = some y) :
    ∃ r : IndexedRay (ofPairs l) i, r.index.val = t ∧ r.value = signedRay y := by
  have hr : (ofPairs l).rayRef i t = some (signedRay y) := by
    rw [rayRef_ofPairs, ite_eq_left_iff.mpr fun h' => absurd ht h', h]
    rfl
  exact RawConstellation.exists_ray_of_rayRef hr

theorem pairEnds_eq_flatMap : ∀ l : List (SignedSite × SignedSite),
    pairEnds l = l.flatMap fun e => [e.1, e.2]
  | [] => rfl
  | e :: l => by simp [pairEnds, pairEnds_eq_flatMap l]

theorem pairEnds_perm {l l' : List (SignedSite × SignedSite)} (h : l.Perm l') :
    (pairEnds l).Perm (pairEnds l') := by
  rw [pairEnds_eq_flatMap, pairEnds_eq_flatMap]
  exact h.flatMap_right _

/-- **The ends of a mapped list**, first components then second ones, up to order. -/
theorem pairEnds_map_perm {α : Type} (f : α → SignedSite × SignedSite) :
    ∀ l : List α, (pairEnds (l.map f)).Perm (l.map (fun u => (f u).1) ++ l.map (fun u => (f u).2))
  | [] => .refl _
  | u :: l => by
      simp only [List.map_cons, pairEnds, List.cons_append]
      refine ((pairEnds_map_perm f l).cons _ |>.trans ?_).cons _
      exact (List.perm_middle).symm

/-- **The swap of one star** does not change the constellation, up to presentation. -/
theorem ofPairs_swap_head (e : SignedSite × SignedSite) (l : List (SignedSite × SignedSite)) :
    (ofPairs (e :: l)).PresentationEquivalent (ofPairs ((e.2, e.1) :: l)) := by
  unfold ofPairs
  simp only [List.map_cons]
  obtain ⟨e₁⟩ := (⟨ofList_moveToEnd [] (l.map pairStar)
    (binaryStar_swap (signedRay e.1) (signedRay e.2))⟩ :
      (RawConstellation.ofList ([] ++ pairStar e :: l.map pairStar)).PresentationEquivalent
        (RawConstellation.ofList ([] ++ l.map pairStar ++ [pairStar (e.2, e.1)])))
  obtain ⟨e₂⟩ := RawConstellation.ofList_perm
    (List.perm_append_singleton (pairStar (e.2, e.1)) (l.map pairStar))
  exact ⟨e₁.trans e₂⟩

theorem ofPairs_samePair_head {e : SignedSite × SignedSite} {a b : SignedSite} (h : SamePair e a b)
    (l : List (SignedSite × SignedSite)) :
    (ofPairs (e :: l)).PresentationEquivalent (ofPairs ((a, b) :: l)) := by
  rcases h with rfl | rfl
  · exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  · exact ofPairs_swap_head _ l

end Sites

/-! ## The colours of the links of a list of binary stars -/

section Links

variable {l : List (SignedSite × SignedSite)}

private theorem hasSelected_stableRay {A : Bool → Nat → Prop} {p : Bool} {ℓ : StableSite} :
    HasSelectedColour A (stableRay p ℓ) ↔ A p ℓ.colour :=
  ⟨fun h => h.elim id fun ⟨_, h⟩ => h.elim, Or.inl⟩

theorem colourName_signedRay (y : SignedSite) : (signedRay y).colourName = some y.2.colour := rfl

/-- **The colour of a site is a colour of a link** of the list exactly when the list has both
signed sites of that site. -/
theorem linksColour_ofPairs_iff {ℓ : StableSite} :
    (ofPairs l).LinksColour selectStable ℓ.colour ↔
      ∃ a ∈ pairEnds l, siteOpposite a ∈ pairEnds l ∧ a.2 = ℓ := by
  constructor
  · rintro ⟨i, j, u, v, hd, hc⟩
    obtain ⟨a, ha, hu⟩ := ray_mem_ofPairs u
    obtain ⟨b, hb, hv⟩ := ray_mem_ofPairs v
    rw [hu, hv, dual_signedRay_iff'] at hd
    subst hd
    rw [hu, colourName_signedRay, Option.some.injEq] at hc
    exact ⟨a, ha, hb, StableSite.colour_injective hc⟩
  · rintro ⟨a, ha, hb, rfl⟩
    obtain ⟨i, u, hu⟩ := ray_of_mem_pairEnds ha
    obtain ⟨j, v, hv⟩ := ray_of_mem_pairEnds hb
    exact ⟨i, j, u, v, by rw [hu, hv]; exact dual_signedRay_iff'.mpr rfl,
      by rw [hu]; rfl⟩

/-- **A signed ray has a colour of a link** exactly when its site carries a link of the list. -/
theorem hasSelected_innerColours_iff {y : SignedSite} :
    HasSelectedColour ((ofPairs l).innerColours selectStable) (signedRay y) ↔
      ∃ a ∈ pairEnds l, siteOpposite a ∈ pairEnds l ∧ a.2 = y.2 := by
  rw [hasSelected_stableRay]
  exact ⟨fun h => linksColour_ofPairs_iff.mp h.2,
    fun h => ⟨⟨y.2, rfl⟩, linksColour_ofPairs_iff.mpr h⟩⟩

end Links

/-! ## Two stars joined at one site -/

section TwoStar

variable {w x z : SignedSite}

/-- **Two stars joined at the site of `x`**: `[w, x] + [x̄, z]`. -/
def twoStar (w x z : SignedSite) : List (SignedSite × SignedSite) :=
  [(w, x), (siteOpposite x, z)]

theorem pairEnds_twoStar : pairEnds (twoStar w x z) = [w, x, siteOpposite x, z] := rfl

/-- **The rays of the two stars.** -/
theorem twoStar_ray {i : Nat} (r : IndexedRay (ofPairs (twoStar w x z)) i) :
    (i = 0 ∧ r.index.val = 0 ∧ r.value = signedRay w) ∨
      (i = 0 ∧ r.index.val = 1 ∧ r.value = signedRay x) ∨
      (i = 1 ∧ r.index.val = 0 ∧ r.value = signedRay (siteOpposite x)) ∨
      (i = 1 ∧ r.index.val = 1 ∧ r.value = signedRay z) := by
  obtain ⟨ht, y, hy, hv⟩ := ray_ofPairs' r
  have hlt : 2 * i + r.index.val < 4 := by
    have := (List.getElem?_eq_some_iff.mp hy).1
    simpa [pairEnds_twoStar] using this
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    rcases (by omega : r.index.val = 0 ∨ r.index.val = 1) with h | h <;>
    rw [h, pairEnds_twoStar] at hy <;> simp at hy <;> subst hy <;> simp [h, hv]

variable (hnd : (pairEnds (twoStar w x z)).Nodup) (hwz : w.2 ≠ z.2)
include hnd hwz

/-- **The one link is at the site of `x`.** -/
theorem twoStar_link {a : SignedSite} (ha : a ∈ pairEnds (twoStar w x z))
    (hb : siteOpposite a ∈ pairEnds (twoStar w x z)) : a.2 = x.2 := by
  rw [pairEnds_twoStar] at hnd ha hb
  simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
    not_false_eq_true, List.nodup_nil, and_true] at hnd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  obtain ⟨⟨h₁, h₂, h₃⟩, ⟨h₄, h₅⟩, h₆⟩ := hnd
  rcases ha with rfl | rfl | rfl | rfl
  · rcases hb with e | e | e | e
    · exact absurd e (siteOpposite_ne _)
    · exact (h₂ (by rw [← e, siteOpposite_siteOpposite])).elim
    · exact absurd (siteOpposite_inj e) h₁
    · exact absurd (congrArg Prod.snd e) hwz
  · rfl
  · rfl
  · rcases hb with e | e | e | e
    · exact absurd (congrArg Prod.snd e).symm hwz
    · exact (h₆ (by rw [← e, siteOpposite_siteOpposite])).elim
    · exact absurd (siteOpposite_inj e).symm h₅
    · exact absurd e (siteOpposite_ne _)

/-- **The rays with a colour of a link** are those at the site of `x`. -/
theorem twoStar_selected_iff {y : SignedSite} :
    HasSelectedColour ((ofPairs (twoStar w x z)).innerColours selectStable) (signedRay y) ↔
      y.2 = x.2 := by
  rw [hasSelected_innerColours_iff]
  constructor
  · rintro ⟨a, ha, hb, e⟩
    exact e.symm.trans (twoStar_link hnd hwz ha hb)
  · intro e
    refine ⟨x, by simp [pairEnds_twoStar], by simp [pairEnds_twoStar], e.symm⟩

omit hwz in
theorem twoStar_w_ne : w.2 ≠ x.2 := fun e => by
  rw [pairEnds_twoStar] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases eq_or_eq_siteOpposite e with h | h
  · exact hnd.1.1 h
  · exact hnd.1.2.1 h

omit hwz in
theorem twoStar_z_ne : z.2 ≠ x.2 := fun e => by
  rw [pairEnds_twoStar] at hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  rcases eq_or_eq_siteOpposite e with h | h
  · exact hnd.2.1.2.1 h.symm
  · exact hnd.2.2.1.1 h.symm


variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **Two stars joined at one site execute to the star of their other ends**:
`Ex([w, x] + [x̄, z]) ≃ [w, z]`, counting classes, for distinct signed sites with `w` and `z` at
distinct sites. The one link is at `x`'s site; for the colours of the links the composite is one
tree component, whose entry is its two free rays (#335's `ComponentEntries`), and those colours
select the same links as all the site colours. -/
theorem twoStar_execution :
    (rayInjectiveExecutionRaw hMGU (ofPairs (twoStar w x z)) selectStable).PresentationEquivalent
      (ofPairs [(w, z)]) := by
  let Φ := ofPairs (twoStar w x z)
  let B := Φ.innerColours selectStable
  have hloc : stableLocations.LocatedAt (fun _ => True) selectStable Φ :=
    locatedAt_ofPairs fun _ _ => trivial
  have hup : Φ.UniquePartners B :=
    Locations.ColourSeparated.uniquePartners stableLocations_colourSeparated (objective_ofPairs _)
      hloc (atMostOnePartner_ofPairs hnd) (fun _ _ h => h.1)
      (RawConstellation.opClosed_innerColours selectStable_opClosed) (fun _ _ h => h.2)
  have hE : Φ.EqualLinked B := RawConstellation.RenamingLinked.equalLinked (oneVariable_ofPairs _)
    (Locations.LocatedAt.renamingLinked
      (Locations.LocatedAt.monoSelection (B := B) (fun _ _ h => h.1) hloc))
  have hsel : ∀ y ∈ pairEnds (twoStar w x z), HasSelectedColour B (signedRay y) ↔ y.2 = x.2 :=
    fun _ _ => twoStar_selected_iff hnd hwz
  have hw : ¬ HasSelectedColour B (signedRay w) := fun h =>
    twoStar_w_ne hnd ((hsel w (by simp [pairEnds_twoStar])).mp h)
  have hz : ¬ HasSelectedColour B (signedRay z) := fun h =>
    twoStar_z_ne hnd ((hsel z (by simp [pairEnds_twoStar])).mp h)
  have hx : HasSelectedColour B (signedRay x) := (hsel x (by simp [pairEnds_twoStar])).mpr rfl
  have hx' : HasSelectedColour B (signedRay (siteOpposite x)) :=
    (hsel _ (by simp [pairEnds_twoStar])).mpr rfl
  have hone : ∀ i, Φ.AtMostOneSelected B i := by
    intro i r s hr hs
    rcases twoStar_ray r with ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ | ⟨rfl, h₁, h₂⟩ <;>
      rcases twoStar_ray s with ⟨h, h₃, h₄⟩ | ⟨h, h₃, h₄⟩ | ⟨h, h₃, h₄⟩ | ⟨h, h₃, h₄⟩ <;>
      first
        | omega
        | (rw [h₂] at hr; exact absurd hr hw)
        | (rw [h₂] at hr; exact absurd hr hz)
        | (rw [h₄] at hs; exact absurd hs hw)
        | (rw [h₄] at hs; exact absurd hs hz)
  have hacyc : DependencyAcyclic Φ B :=
    RawConstellation.UniquePartners.dependencyAcyclic hup fun _ => .inl (hone _)
  obtain ⟨r₁, hr₁, hv₁⟩ := exists_ray_ofPairs (l := twoStar w x z) (i := 0) (t := 1)
    (by decide) rfl
  obtain ⟨r₂, hr₂, hv₂⟩ := exists_ray_ofPairs (l := twoStar w x z) (i := 1) (t := 0)
    (by decide) rfl
  obtain ⟨rw₀, hrw, hvw⟩ := exists_ray_ofPairs (l := twoStar w x z) (i := 0) (t := 0)
    (by decide) rfl
  obtain ⟨rz₀, hrz, hvz⟩ := exists_ray_ofPairs (l := twoStar w x z) (i := 1) (t := 1)
    (by decide) rfl
  have hlinked : Φ.Linked B 0 1 := ⟨r₁, r₂, by
    rw [hv₁, hv₂]
    exact dual_stableRay_iff.mpr ⟨hasSelected_stableRay.mp hx, hasSelected_stableRay.mp hx',
      by simp [siteOpposite], rfl⟩⟩
  have hT : ∀ j : (ofPairs [(w, z)]).Occurrence, j.val = 0 := fun j => by
    have := RawConstellation.ofList_isSome_iff.mp j.property
    simp at this
    exact this
  have hstar : ∀ j : (ofPairs [(w, z)]).Occurrence,
      (ofPairs [(w, z)]).starAt j = pairStar (w, z) := fun j =>
    starAt_of_eq_some (by rw [hT j]; rfl)
  have hwz' : w ≠ z := fun e => hwz (congrArg Prod.snd e)
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquivalent_ofFibres hMGU (N := 2)
    (T := ofPairs [(w, z)]) (supportBelow_ofPairs _) hup hE (oneVariable_ofPairs _) hacyc
    (fun _ => 0) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ => ⟨0, rfl⟩) (fun j => (hT j).symm)
    (fun o => by
      have ho := RawConstellation.ofList_isSome_iff.mp o.property
      simp only [twoStar, List.map_cons, List.map_nil, List.length_cons, List.length_nil] at ho
      rcases (by omega : o.val = 0 ∨ o.val = 1) with h | h <;> rw [h]
      · exact .refl
      · exact RawConstellation.LinkReach.refl.tail hlinked)
    (fun j => by
      have hs := hstar j
      generalize (ofPairs [(w, z)]).starAt j = st at hs ⊢
      subst hs
      intro ⟨k, hk⟩ ⟨k', hk'⟩ e
      have hk₂ : k < 2 := hk
      have hk₂' : k' < 2 := hk'
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
        rcases (by omega : k' = 0 ∨ k' = 1) with rfl | rfl
      · rfl
      · exact absurd (signedRay_injective e) hwz'
      · exact absurd (signedRay_injective e).symm hwz'
      · rfl)
    (fun j i r _ hr => by
      have hs := hstar j
      generalize (ofPairs [(w, z)]).starAt j = st at hs ⊢
      subst hs
      rcases twoStar_ray r with ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> rw [h] at hr ⊢
      · exact ⟨⟨0, Nat.zero_lt_two⟩, rfl⟩
      · exact absurd hx hr
      · exact absurd hx' hr
      · exact ⟨⟨1, Nat.one_lt_two⟩, rfl⟩)
    (fun j k => by
      have hs := hstar j
      generalize (ofPairs [(w, z)]).starAt j = st at hs k ⊢
      subst hs
      obtain ⟨k, hk⟩ := k
      have hk₂ : k < 2 := hk
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact ⟨0, rw₀, (hT j).symm, by rw [hvw]; exact hw, hvw⟩
      · exact ⟨1, rz₀, (hT j).symm, by rw [hvz]; exact hz, hvz⟩)
    (fun i i' r r' _ _ _ e => ofPairs_ray_inj hnd r r' e)
  exact ⟨(rayInjectiveExecutionRaw_reselect hMGU
    (RawConstellation.Objective.sameLinks_innerColours (objective_ofPairs _))).trans e₁⟩

end TwoStar

/-! ## Contracting a list of binary stars -/

section Contraction

/-- **One contraction**: two stars joined at a site, `[w, x]` and `[x̄, z]`, each in either
orientation, become `[w, z]`. -/
inductive PairStep : List (SignedSite × SignedSite) → List (SignedSite × SignedSite) → Prop
  | contract {l rest : List (SignedSite × SignedSite)} {e₁ e₂ : SignedSite × SignedSite}
      {w x z : SignedSite} (hp : l.Perm (e₁ :: e₂ :: rest)) (h₁ : SamePair e₁ w x)
      (h₂ : SamePair e₂ (siteOpposite x) z) : PairStep l ((w, z) :: rest)

/-- **Contractions in sequence.** -/
inductive PairReduces : List (SignedSite × SignedSite) → List (SignedSite × SignedSite) → Prop
  | refl (l : List (SignedSite × SignedSite)) : PairReduces l l
  | step {l l' E : List (SignedSite × SignedSite)} : PairStep l l' → PairReduces l' E →
      PairReduces l E

/-- **No link is left**: no site carries both signs. -/
def Linkless (l : List (SignedSite × SignedSite)) : Prop :=
  ∀ y ∈ pairEnds l, siteOpposite y ∉ pairEnds l

/-- **The free ends**: the signed sites whose opposite is not in the list. -/
def freeEnds (l : List (SignedSite × SignedSite)) : List SignedSite :=
  (pairEnds l).filter fun y => siteOpposite y ∉ pairEnds l

theorem mem_freeEnds {l : List (SignedSite × SignedSite)} {y : SignedSite} :
    y ∈ freeEnds l ↔ y ∈ pairEnds l ∧ siteOpposite y ∉ pairEnds l := by
  simp [freeEnds]

theorem freeEnds_nodup {l : List (SignedSite × SignedSite)} (h : (pairEnds l).Nodup) :
    (freeEnds l).Nodup :=
  h.filter _

theorem freeEnds_of_linkless {l : List (SignedSite × SignedSite)} (h : Linkless l) :
    freeEnds l = pairEnds l :=
  List.filter_eq_self.mpr fun y hy => by simpa using h y hy

theorem ofPairs_perm {l l' : List (SignedSite × SignedSite)} (h : l.Perm l') :
    (ofPairs l).PresentationEquivalent (ofPairs l') :=
  RawConstellation.ofList_perm (h.map _)

theorem pairEnds_samePair {e : SignedSite × SignedSite} {a b : SignedSite} (h : SamePair e a b)
    (l : List (SignedSite × SignedSite)) :
    (pairEnds (e :: l)).Perm (pairEnds ((a, b) :: l)) := by
  rcases h with rfl | rfl
  · exact .refl _
  · exact .swap _ _ _

/-- The star at `i` has its signed sites at `2 i` and `2 i + 1`. -/
theorem getElem?_pairEnds :
    ∀ (l : List (SignedSite × SignedSite)) (i : Nat) (e : SignedSite × SignedSite),
    l[i]? = some e → (pairEnds l)[2 * i]? = some e.1 ∧ (pairEnds l)[2 * i + 1]? = some e.2
  | [], _, _, h => by simp at h
  | e' :: l, 0, e, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl⟩
  | e' :: l, i + 1, e, h => by
      simp only [List.getElem?_cons_succ] at h
      obtain ⟨h₁, h₂⟩ := getElem?_pairEnds l i e h
      refine ⟨?_, ?_⟩
      · rw [show 2 * (i + 1) = 2 * i + 1 + 1 by omega]
        simpa [pairEnds] using h₁
      · rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega]
        simpa [pairEnds] using h₂

/-- **A star joining the two signs of one site is a loop**: the dependency graph has a cycle. -/
theorem not_dependencyAcyclic_of_loop {l : List (SignedSite × SignedSite)}
    {e : SignedSite × SignedSite} (he : e ∈ l) (h : e.2 = siteOpposite e.1) :
    ¬ DependencyAcyclic (ofPairs l) selectStable := fun hac => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  obtain ⟨h₁, h₂⟩ := getElem?_pairEnds l i _ (List.getElem?_eq_getElem hi)
  have r₁ : (ofPairs l).rayRef i 0 = some (signedRay l[i].1) := by
    rw [rayRef_ofPairs, ite_eq_left_iff.mpr fun h' => absurd (by decide) h', Nat.add_zero, h₁]
    rfl
  have r₂ : (ofPairs l).rayRef i 1 = some (signedRay l[i].2) := by
    rw [rayRef_ofPairs, ite_eq_left_iff.mpr fun h' => absurd (by decide) h', h₂]
    rfl
  obtain ⟨d, e₁, e₂⟩ := DependencyDart.exists_of_linked (a := (i, 0)) (b := (i, 1)) r₁ r₂
    (dual_signedRay_iff'.mpr h)
  exact hac d d (.single d) ((congrArg Prod.fst e₂).trans (congrArg Prod.fst e₁).symm)

/-- **Finitely many classes is acyclicity**, for distinct signed sites (#292). -/
theorem finiteClasses_ofPairs_iff {l : List (SignedSite × SignedSite)} (h : (pairEnds l).Nodup) :
    (ofPairs l).FiniteClasses selectStable ↔ DependencyAcyclic (ofPairs l) selectStable :=
  RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic (supportBelow_ofPairs _)
    (atMostOnePartner_ofPairs h)
    (Locations.LocatedAt.renamingLinked (locatedAt_ofPairs (L := fun _ => True) fun _ _ => trivial))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **With no link, the execution is the list itself.** -/
theorem execution_of_linkless {l : List (SignedSite × SignedSite)} (h : Linkless l) :
    (rayInjectiveExecutionRaw hMGU (ofPairs l) selectStable).PresentationEquivalent (ofPairs l) :=
  ⟨rayInjectiveExecutionRaw_unlinked hMGU fun d => by
    obtain ⟨a, ha, hu⟩ := ray_mem_ofPairs d.left
    obtain ⟨b, hb, hv⟩ := ray_mem_ofPairs d.right
    have hd := d.dual
    rw [hu, hv, dual_signedRay_iff'] at hd
    subst hd
    exact h a ha hb⟩

/-- **One contraction keeps the execution**, counting classes, and keeps distinct signed sites and
finitely many classes. By #292's execution invariance for the pair (the two stars, the rest), and
`twoStar_execution` on the two stars. A cycle through the two stars is excluded by finitely many
classes. -/
theorem PairStep.execution {l l' : List (SignedSite × SignedSite)} (h : PairStep l l')
    (hnd : (pairEnds l).Nodup) (hf : (ofPairs l).FiniteClasses selectStable) :
    (pairEnds l').Nodup ∧ (ofPairs l').FiniteClasses selectStable ∧
      (rayInjectiveExecutionRaw hMGU (ofPairs l) selectStable).PresentationEquivalent
        (rayInjectiveExecutionRaw hMGU (ofPairs l') selectStable) := by
  obtain ⟨hp, h₁, h₂⟩ := h
  rename_i rest e₁ e₂ w x z
  -- the two stars first, oriented
  have e₀ : (ofPairs l).PresentationEquivalent (ofPairs (twoStar w x z ++ rest)) := by
    obtain ⟨a⟩ := ofPairs_perm hp
    obtain ⟨b⟩ := ofPairs_samePair_head h₁ (e₂ :: rest)
    obtain ⟨c⟩ := ofPairs_perm (List.Perm.swap e₂ (w, x) rest)
    obtain ⟨d⟩ := ofPairs_samePair_head h₂ ((w, x) :: rest)
    obtain ⟨f⟩ := ofPairs_perm (List.Perm.swap (w, x) (siteOpposite x, z) rest)
    exact ⟨a.trans (b.trans (c.trans (d.trans f)))⟩
  obtain ⟨e₀⟩ := e₀
  have hperm : (pairEnds l).Perm (pairEnds (twoStar w x z ++ rest)) := by
    refine (pairEnds_perm hp).trans ((pairEnds_samePair h₁ _).trans ?_)
    refine (pairEnds_perm (List.Perm.swap e₂ (w, x) rest)).trans ?_
    refine (pairEnds_samePair h₂ _).trans ?_
    exact pairEnds_perm (List.Perm.swap (w, x) (siteOpposite x, z) rest)
  have hnd₀ : (pairEnds (twoStar w x z ++ rest)).Nodup := hperm.nodup_iff.mp hnd
  have hf₀ := RawConstellation.FiniteClasses.of_presentationEquiv e₀ hf
  have hends : pairEnds (twoStar w x z ++ rest) = w :: x :: siteOpposite x :: z :: pairEnds rest :=
    rfl
  have hnd₂ : (pairEnds (twoStar w x z)).Nodup := by
    rw [hends] at hnd₀
    exact hnd₀.sublist (by simp [pairEnds_twoStar])
  -- the outer ends are at distinct sites, or the two stars make a cycle
  have hwz : w.2 ≠ z.2 := by
    intro e
    rcases eq_or_eq_siteOpposite e with rfl | hw
    · rw [hends] at hnd₀
      simp at hnd₀
    · refine absurd ((finiteClasses_ofPairs_iff hnd₀).mp hf₀) ?_
      exact not_dependencyAcyclic_of_parallel (i := 0) (j := 1) (p := 1) (q := 0) (q' := 1)
        (p' := 0) (by decide) (rayRef_ofPairs_of_getElem? (p := 1) rfl)
        (rayRef_ofPairs_of_getElem? (p := 2) rfl) (dual_signedRay_iff'.mpr rfl)
        (rayRef_ofPairs_of_getElem? (p := 3) rfl) (rayRef_ofPairs_of_getElem? (p := 0) rfl)
        (dual_signedRay_iff'.mpr hw)
  -- execution invariance for the pair (the two stars, the rest)
  let eU := ofPairsAppend (twoStar w x z) rest
  have hLP : stableLocations.LinearPair selectStable (fun _ => True) (ofPairs (twoStar w x z))
      (ofPairs rest) :=
    { opClosed := selectStable_opClosed
      separated := stableLocations_colourSeparated
      objective_left := objective_ofPairs _
      objective_right := objective_ofPairs _
      support := RawConstellation.SupportBelow.exists_of_presentationEquiv eU
        (supportBelow_ofPairs _)
      linear := RawConstellation.AtMostOnePartner.of_presentationEquiv eU
        (atMostOnePartner_ofPairs hnd₀)
      located := Locations.LocatedAt.of_presentationEquiv eU
        (locatedAt_ofPairs fun _ _ => trivial) }
  obtain ⟨inv⟩ := hLP.execution_presentationEquivalent hMGU
    (RawConstellation.FiniteClasses.of_presentationEquiv eU hf₀)
  obtain ⟨two⟩ := twoStar_execution hnd₂ hwz hMGU
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e₀
  obtain ⟨b⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) eU
  obtain ⟨c⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (two.disjointUnion (RawConstellation.PresentationEquiv.refl (ofPairs rest)))
  obtain ⟨d⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (ofPairsAppend [(w, z)] rest).symm
  have total : (rayInjectiveExecutionRaw hMGU (ofPairs l) selectStable).PresentationEquivalent
      (rayInjectiveExecutionRaw hMGU (ofPairs ((w, z) :: rest)) selectStable) :=
    ⟨a.trans (b.trans (inv.symm.trans (c.trans d)))⟩
  refine ⟨?_, (RawConstellation.FiniteClasses.iff_of_executionEquivalent hMGU total).mp hf, total⟩
  rw [hends] at hnd₀
  exact hnd₀.sublist (((List.Sublist.refl _).cons_cons z |>.cons _ |>.cons _).cons_cons w)

/-- **Contractions keep the free ends**, up to order. -/
theorem PairStep.freeEnds_perm {l l' : List (SignedSite × SignedSite)} (h : PairStep l l')
    (hnd : (pairEnds l).Nodup) (hnd' : (pairEnds l').Nodup) :
    (freeEnds l').Perm (freeEnds l) := by
  obtain ⟨hp, h₁, h₂⟩ := h
  rename_i rest e₁ e₂ w x z
  have hperm : (pairEnds l).Perm (w :: x :: siteOpposite x :: z :: pairEnds rest) := by
    refine (pairEnds_perm hp).trans ((pairEnds_samePair h₁ _).trans ?_)
    refine (pairEnds_perm (List.Perm.swap e₂ (w, x) rest)).trans ?_
    refine (pairEnds_samePair h₂ _).trans ?_
    exact pairEnds_perm (List.Perm.swap (w, x) (siteOpposite x, z) rest)
  have hnd₀ := hperm.nodup_iff.mp hnd
  refine (List.perm_ext_iff_of_nodup (freeEnds_nodup hnd') (freeEnds_nodup hnd)).mpr fun y => ?_
  rw [mem_freeEnds, mem_freeEnds, hperm.mem_iff, hperm.mem_iff]
  show y ∈ w :: z :: pairEnds rest ∧ siteOpposite y ∉ w :: z :: pairEnds rest ↔ _
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd₀
  obtain ⟨⟨hw₁, hw₂, -, -⟩, ⟨-, hxz, hx₂⟩, ⟨hxz', hx₃⟩, -, -⟩ := hnd₀
  simp only [List.mem_cons, not_or]
  constructor
  · rintro ⟨hy, hy₁, hy₂, hy₃⟩
    have hx : siteOpposite y ≠ x := by
      intro e
      have e' : y = siteOpposite x := by rw [← e, siteOpposite_siteOpposite]
      subst e'
      rcases hy with h | h | h
      · exact hw₂ h.symm
      · exact hxz' h
      · exact hx₃ h
    have hx' : siteOpposite y ≠ siteOpposite x := by
      intro e
      have e' := siteOpposite_inj e
      subst e'
      rcases hy with h | h | h
      · exact hw₁ h.symm
      · exact hxz h
      · exact hx₂ h
    refine ⟨?_, hy₁, hx, hx', hy₂, hy₃⟩
    rcases hy with h | h | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inl h)))
    · exact .inr (.inr (.inr (.inr h)))
  · rintro ⟨hy, hy₁, hy₂, hy₃, hy₄, hy₅⟩
    refine ⟨?_, hy₁, hy₄, hy₅⟩
    rcases hy with h | h | h | h | h
    · exact .inl h
    · exact (hy₃ (by rw [h])).elim
    · exact (hy₂ (by rw [h, siteOpposite_siteOpposite])).elim
    · exact .inr (.inl h)
    · exact .inr (.inr h)

/-- **Contractions to a linkless list compute the execution**: if `l` has distinct signed sites and
finitely many classes and contracts to a linkless `E`, then `Ex(l) ≃ E`, counting classes, and the
signed sites of `E` are the free ends of `l`. -/
theorem PairReduces.execution {l E : List (SignedSite × SignedSite)} (h : PairReduces l E)
    (hE : Linkless E) (hnd : (pairEnds l).Nodup) (hf : (ofPairs l).FiniteClasses selectStable) :
    (rayInjectiveExecutionRaw hMGU (ofPairs l) selectStable).PresentationEquivalent (ofPairs E) ∧
      (pairEnds E).Perm (freeEnds l) := by
  induction h with
  | refl l => exact ⟨execution_of_linkless hMGU hE, by rw [freeEnds_of_linkless hE]⟩
  | step hs _ ih =>
      obtain ⟨hnd', hf', ⟨e⟩⟩ := hs.execution hMGU hnd hf
      obtain ⟨⟨e'⟩, hp⟩ := ih hE hnd' hf'
      exact ⟨⟨e.trans e'⟩, hp.trans (hs.freeEnds_perm hnd hnd')⟩

omit hMGU in
/-- **Two signed sites of the list, each in a star.** -/
private theorem exists_samePair {l : List (SignedSite × SignedSite)} {y : SignedSite}
    (h : y ∈ pairEnds l) : ∃ e ∈ l, ∃ w, SamePair e w y := by
  obtain ⟨e, he, h | h⟩ := mem_pairEnds.mp h
  · exact ⟨e, he, e.2, .inr (by rw [h])⟩
  · exact ⟨e, he, e.1, .inl (by rw [h])⟩

include hMGU in
/-- **A contraction to a linkless list exists**, for distinct signed sites and finitely many
classes: while a site carries both signs, its two stars are distinct (a star joining them is a
loop) and contract. By induction on the number of stars. -/
theorem exists_pairReduces_linkless : ∀ (n : Nat) (l : List (SignedSite × SignedSite)),
    l.length = n → (pairEnds l).Nodup → (ofPairs l).FiniteClasses selectStable →
      ∃ E, PairReduces l E ∧ Linkless E := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro l hn hnd hf
  by_cases hL : Linkless l
  · exact ⟨l, .refl l, hL⟩
  simp only [Linkless, Classical.not_forall, Classical.not_not] at hL
  obtain ⟨y, hy, hy'⟩ := hL
  obtain ⟨e₁, he₁, w, h₁⟩ := exists_samePair hy
  obtain ⟨e₂, he₂, z', h₂⟩ := exists_samePair hy'
  have h₂' : SamePair e₂ (siteOpposite y) z' := h₂.symm
  have hac := (finiteClasses_ofPairs_iff hnd).mp hf
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    rcases h₁ with rfl | rfl <;> rcases h₂' with h | h <;> simp only [Prod.mk.injEq] at h
    · exact not_dependencyAcyclic_of_loop he₁ (show y = siteOpposite w by
        rw [h.1, siteOpposite_siteOpposite]) hac
    · exact siteOpposite_ne _ h.2.symm
    · exact siteOpposite_ne _ h.1.symm
    · exact not_dependencyAcyclic_of_loop he₁ (by rw [h.2]) hac
  have hp : l.Perm (e₁ :: e₂ :: (l.erase e₁).erase e₂) :=
    (List.perm_cons_erase he₁).trans
      ((List.perm_cons_erase (List.mem_erase_of_ne hne.symm |>.mpr he₂)).cons _)
  have hs : PairStep l ((w, z') :: (l.erase e₁).erase e₂) := .contract hp h₁ h₂'
  obtain ⟨hnd', hf', -⟩ := hs.execution hMGU hnd hf
  have hlen := hp.length_eq
  simp only [List.length_cons] at hlen
  obtain ⟨E, hE, hL⟩ := ih (((l.erase e₁).erase e₂).length + 1) (by omega)
    ((w, z') :: (l.erase e₁).erase e₂) rfl hnd' hf'
  exact ⟨E, .step hs hE, hL⟩

/-- **The execution of a list of binary stars at distinct signed sites, with finitely many
classes, is a linkless list of the composed paths**: `Ex(l) ≃ E`, counting classes, where `E`
comes from `l` by contractions, has no link, and has the free ends of `l` as its signed sites. -/
theorem exists_execution_ofPairs {l : List (SignedSite × SignedSite)} (hnd : (pairEnds l).Nodup)
    (hf : (ofPairs l).FiniteClasses selectStable) :
    ∃ E, PairReduces l E ∧ Linkless E ∧ (pairEnds E).Perm (freeEnds l) ∧
      (rayInjectiveExecutionRaw hMGU (ofPairs l) selectStable).PresentationEquivalent
        (ofPairs E) := by
  obtain ⟨E, hE, hL⟩ := exists_pairReduces_linkless hMGU _ l rfl hnd hf
  obtain ⟨he, hp⟩ := hE.execution hMGU hL hnd hf
  exact ⟨E, hE, hL, hp, he⟩

/-- **Two stars at the same two sites with opposite signs make a cycle** (the 2-cycle of ES2022
Example 4.21's vicious circle, generalised): then the list has infinitely many classes. -/
theorem not_finiteClasses_of_parallel {l : List (SignedSite × SignedSite)}
    (hnd : (pairEnds l).Nodup)
    {a b : SignedSite} (h₁ : (a, b) ∈ l) (h₂ : (siteOpposite a, siteOpposite b) ∈ l) :
    ¬ (ofPairs l).FiniteClasses selectStable := fun hf => by
  obtain ⟨i, hi, ei⟩ := List.getElem_of_mem h₁
  obtain ⟨j, hj, ej⟩ := List.getElem_of_mem h₂
  obtain ⟨ri₀, ri₁⟩ := getElem?_pairEnds l i _ ((List.getElem?_eq_getElem hi).trans (congrArg _ ei))
  obtain ⟨rj₀, rj₁⟩ := getElem?_pairEnds l j _ ((List.getElem?_eq_getElem hj).trans (congrArg _ ej))
  have r : ∀ {p t : Nat} {y : SignedSite}, t < 2 → (pairEnds l)[2 * p + t]? = some y →
      (ofPairs l).rayRef p t = some (signedRay y) := fun ht h => by
    rw [rayRef_ofPairs, ite_eq_left_iff.mpr fun h' => absurd ht h', h]
    rfl
  refine not_dependencyAcyclic_of_parallel (i := i) (j := j) (p := 0) (q := 0) (q' := 1) (p' := 1)
    (by decide) (r (by decide) ri₀) (r (by decide) rj₀) (dual_signedRay_iff'.mpr rfl)
    (r (by decide) rj₁) (r (by decide) ri₁) (dual_signedRay_iff'.mpr ?_)
    ((finiteClasses_ofPairs_iff hnd).mp hf)
  exact (siteOpposite_siteOpposite b).symm

include hMGU in
/-- **Contractions keep finitely many classes**, so a list that contracts to one with infinitely
many classes has infinitely many itself. -/
theorem PairReduces.not_finiteClasses {l E : List (SignedSite × SignedSite)} (h : PairReduces l E)
    (hnd : (pairEnds l).Nodup) (hE : ¬ (ofPairs E).FiniteClasses selectStable) :
    ¬ (ofPairs l).FiniteClasses selectStable := by
  induction h with
  | refl => exact hE
  | step hs _ ih =>
      intro hf
      obtain ⟨hnd', hf', -⟩ := hs.execution hMGU hnd hf
      exact ih hnd' hE hf'

end Contraction

/-! ## The cut composite of two linkings -/

section Linking

/-- The positive signed site at the address of `v`. -/
abbrev posSite (v : SequentVertex) : SignedSite := (true, .address v)

/-- The negative signed site at the address of `v`. -/
abbrev negSite (v : SequentVertex) : SignedSite := (false, .address v)

/-- **The cut composite `V₁ ⊎ K_A ⊎ V₂` as a list of binary stars**: the link stars of `L₁`, the
cut stars `[−(k, π), −(m, π)]` of `A`'s leaf routes (`cutWiring A k m`), and the link stars of
`L₂`. -/
def cutCompositePairs (L₁ : List (SequentVertex × SequentVertex)) (A : Formula) (k m : Nat)
    (L₂ : List (SequentVertex × SequentVertex)) : List (SignedSite × SignedSite) :=
  L₁.map linkPair ++ (A.leafRoutes.map (m, ·)).map (cutPairAt k) ++ L₂.map linkPair

/-- **The composed linking**: `L` composes `L₁` and `L₂` through the cut on `A` (`A` at the index
`k`, `A^⊥` at `m`) when the cut composite contracts to `L`'s link stars, each contraction joining
two stars at the two signs of one site. Each pair of `L` is the two ends of a path of the
atom/cut graph, which goes through `A`'s leaves. -/
def ComposesThrough (L₁ : List (SequentVertex × SequentVertex)) (A : Formula) (k m : Nat)
    (L₂ L : List (SequentVertex × SequentVertex)) : Prop :=
  PairReduces (cutCompositePairs L₁ A k m L₂) (L.map linkPair)

variable {L₁ L₂ : List (SequentVertex × SequentVertex)} {G D : List SequentVertex} {A : Formula}
  {k m : Nat}

/-- **The composite is the list's constellation**, up to presentation. -/
noncomputable def compose_presentationEquiv (L₁ : List (SequentVertex × SequentVertex))
    (A : Formula) (k m : Nat) (L₂ : List (SequentVertex × SequentVertex)) :
    (compose (linkingVehicle L₁) (cutWiring A k m) (linkingVehicle L₂)).PresentationEquiv
      (ofPairs (cutCompositePairs L₁ A k m L₂)) := by
  rw [linkingVehicle_eq_ofPairs, linkingVehicle_eq_ofPairs, cutWiring_eq_ofPairs]
  exact (((ofPairsAppend _ _).symm.disjointUnion (RawConstellation.PresentationEquiv.refl _)).trans
    (ofPairsAppend _ _).symm)

theorem pairEnds_cutCompositePairs (L₁ : List (SequentVertex × SequentVertex)) (A : Formula)
    (k m : Nat)
    (L₂ : List (SequentVertex × SequentVertex)) :
    pairEnds (cutCompositePairs L₁ A k m L₂) = (linkEnds L₁).map posSite ++
      pairEnds ((A.leafRoutes.map (m, ·)).map (cutPairAt k)) ++ (linkEnds L₂).map posSite := by
  rw [cutCompositePairs, pairEnds_append, pairEnds_append, pairEnds_map_linkPair,
    pairEnds_map_linkPair]

theorem pairEnds_cutStars_perm (A : Formula) (k m : Nat) :
    (pairEnds ((A.leafRoutes.map (m, ·)).map (cutPairAt k))).Perm
      ((A.leafRoutes.map (k, ·)).map negSite ++ (A.leafRoutes.map (m, ·)).map negSite) := by
  refine (pairEnds_map_perm _ _).trans ?_
  simp only [List.map_map]
  exact .refl _

/-- **A link star list has no link**: all its rays are positive. -/
theorem linkless_linkPairs (L : List (SequentVertex × SequentVertex)) :
    Linkless (L.map linkPair) := by
  intro y hy hy'
  rw [pairEnds_map_linkPair] at hy hy'
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
  obtain ⟨_, -, h⟩ := List.mem_map.mp hy'
  cases congrArg Prod.fst h

/-- The vertex of a signed site's address. -/
def addressVertex (y : SignedSite) : SequentVertex :=
  match y.2 with
  | .address v => v
  | .position v => v

theorem linkEnds_map_addressVertex : ∀ E : List (SignedSite × SignedSite),
    linkEnds (E.map fun e => (addressVertex e.1, addressVertex e.2)) =
      (pairEnds E).map addressVertex
  | [] => rfl
  | e :: E => by
      have ih := linkEnds_map_addressVertex E
      simp only [List.map_cons, pairEnds, linkEnds, List.flatMap_cons] at ih ⊢
      rw [ih]
      rfl

variable (h₁ : (linkEnds L₁).Perm (G ++ A.leafRoutes.map (k, ·)))
  (h₂ : (linkEnds L₂).Perm (A.leafRoutes.map (m, ·) ++ D))
  (hnd : (G ++ A.leafRoutes.map (k, ·) ++ A.leafRoutes.map (m, ·) ++ D).Nodup)
include h₁ h₂ hnd

/-- **The signed sites of the cut composite are distinct.** -/
theorem cutCompositePairs_nodup : (pairEnds (cutCompositePairs L₁ A k m L₂)).Nodup := by
  rw [pairEnds_cutCompositePairs]
  have hpos : ∀ {l : List SequentVertex}, l.Nodup → (l.map posSite).Nodup :=
    fun h => nodup_map_of_inj (fun _ _ e => StableSite.address.inj (congrArg Prod.snd e)) h
  have hneg : ∀ {l : List SequentVertex}, l.Nodup → (l.map negSite).Nodup :=
    fun h => nodup_map_of_inj (fun _ _ e => StableSite.address.inj (congrArg Prod.snd e)) h
  simp only [List.nodup_append, List.append_assoc] at hnd
  obtain ⟨hG, ⟨hk, ⟨hm, hD, hmD⟩, hkmD⟩, hGkmD⟩ := hnd
  have hcut := (pairEnds_cutStars_perm A k m).nodup_iff.mpr (by
    rw [← List.map_append]
    exact hneg (List.nodup_append.mpr
      ⟨hk, hm, fun a ha b hb => hkmD a ha b (List.mem_append_left _ hb)⟩))
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨?_, hcut, ?_⟩, ?_, ?_⟩
  · refine hpos (h₁.nodup_iff.mpr (List.nodup_append.mpr ⟨hG, hk, fun a ha b hb =>
      hGkmD a ha b (List.mem_append_left _ hb)⟩))
  · intro a ha b hb e
    subst e
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := List.mem_append.mp
      ((pairEnds_cutStars_perm A k m).mem_iff.mp hb) |>.imp List.mem_map.mp List.mem_map.mp
    · cases congrArg Prod.fst h
    · cases congrArg Prod.fst h
  · exact hpos (h₂.nodup_iff.mpr (List.nodup_append.mpr ⟨hm, hD, hmD⟩))
  · intro a ha b hb e
    subst e
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    rcases List.mem_append.mp ha with ha | ha
    · obtain ⟨u, hu, e⟩ := List.mem_map.mp ha
      have huv : u = v := StableSite.address.inj (congrArg Prod.snd e)
      subst huv
      have hu' := h₁.mem_iff.mp hu
      have hv' := h₂.mem_iff.mp hv
      rcases List.mem_append.mp hu' with hu' | hu' <;> rcases List.mem_append.mp hv' with hv' | hv'
      · exact hGkmD u hu' u (List.mem_append_right _ (List.mem_append_left _ hv')) rfl
      · exact hGkmD u hu' u (List.mem_append_right _ (List.mem_append_right _ hv')) rfl
      · exact hkmD u hu' u (List.mem_append_left _ hv') rfl
      · exact hkmD u hu' u (List.mem_append_right _ hv') rfl
    · obtain ⟨_, _, h⟩ | ⟨_, _, h⟩ := List.mem_append.mp
        ((pairEnds_cutStars_perm A k m).mem_iff.mp ha) |>.imp List.mem_map.mp List.mem_map.mp
      · cases congrArg Prod.fst h
      · cases congrArg Prod.fst h

omit hnd in
theorem mem_pairEnds_cutCompositePairs {y : SignedSite} :
    y ∈ pairEnds (cutCompositePairs L₁ A k m L₂) ↔
      (∃ v, (v ∈ G ∨ v ∈ A.leafRoutes.map (k, ·) ∨ v ∈ A.leafRoutes.map (m, ·) ∨ v ∈ D) ∧
          y = posSite v) ∨
        (∃ v, (v ∈ A.leafRoutes.map (k, ·) ∨ v ∈ A.leafRoutes.map (m, ·)) ∧ y = negSite v) := by
  rw [pairEnds_cutCompositePairs, List.mem_append, List.mem_append,
    (pairEnds_cutStars_perm A k m).mem_iff,
    List.mem_append]
  constructor
  · rintro ((h | h | h) | h)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp (h₁.mem_iff.mp hv) with hv | hv
      · exact .inl ⟨v, .inl hv, rfl⟩
      · exact .inl ⟨v, .inr (.inl hv), rfl⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨v, .inl hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨v, .inr hv, rfl⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp (h₂.mem_iff.mp hv) with hv | hv
      · exact .inl ⟨v, .inr (.inr (.inl hv)), rfl⟩
      · exact .inl ⟨v, .inr (.inr (.inr hv)), rfl⟩
  · rintro (⟨v, hv | hv | hv | hv, rfl⟩ | ⟨v, hv | hv, rfl⟩)
    · exact .inl (.inl (List.mem_map_of_mem (h₁.mem_iff.mpr (List.mem_append_left _ hv))))
    · exact .inl (.inl (List.mem_map_of_mem (h₁.mem_iff.mpr (List.mem_append_right _ hv))))
    · exact .inr (List.mem_map_of_mem (h₂.mem_iff.mpr (List.mem_append_left _ hv)))
    · exact .inr (List.mem_map_of_mem (h₂.mem_iff.mpr (List.mem_append_right _ hv)))
    · exact .inl (.inr (.inl (List.mem_map_of_mem hv)))
    · exact .inl (.inr (.inr (List.mem_map_of_mem hv)))

/-- **The free ends of the cut composite are the leaves of `Γ` and `Δ`**, positive: the leaves of
`A` and `A^⊥` carry both signs. -/
theorem freeEnds_cutCompositePairs :
    (freeEnds (cutCompositePairs L₁ A k m L₂)).Perm ((G ++ D).map posSite) := by
  have hnd' := cutCompositePairs_nodup h₁ h₂ hnd
  simp only [List.nodup_append, List.append_assoc, List.mem_append] at hnd
  obtain ⟨hG, ⟨-, ⟨-, hD, hmD⟩, hkmD⟩, hGkmD⟩ := hnd
  have hGD : ((G ++ D).map posSite).Nodup :=
    nodup_map_of_inj (fun _ _ e => StableSite.address.inj (congrArg Prod.snd e))
      (List.nodup_append.mpr ⟨hG, hD, fun a ha b hb => hGkmD a ha b (.inr (.inr hb))⟩)
  refine (List.perm_ext_iff_of_nodup (freeEnds_nodup hnd') hGD).mpr fun y => ?_
  rw [mem_freeEnds, mem_pairEnds_cutCompositePairs h₁ h₂, mem_pairEnds_cutCompositePairs h₁ h₂,
    List.mem_map]
  constructor
  · rintro ⟨⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩, hno⟩
    · rcases hv with hv | hv | hv | hv
      · exact ⟨v, List.mem_append_left _ hv, rfl⟩
      · exact absurd (.inr ⟨v, .inl hv, rfl⟩) hno
      · exact absurd (.inr ⟨v, .inr hv, rfl⟩) hno
      · exact ⟨v, List.mem_append_right _ hv, rfl⟩
    · exact absurd (.inl ⟨v, hv.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h))),
        rfl⟩) hno
  · rintro ⟨v, hv, rfl⟩
    refine ⟨.inl ⟨v, (List.mem_append.mp hv).elim .inl (fun h => .inr (.inr (.inr h))), rfl⟩, ?_⟩
    rintro (⟨u, -, e⟩ | ⟨u, hu, e⟩)
    · cases congrArg Prod.fst e
    · have huv : v = u := StableSite.address.inj (congrArg Prod.snd e)
      subst huv
      rcases List.mem_append.mp hv with hv | hv <;> rcases hu with hu | hu
      · exact hGkmD v hv v (.inl hu) rfl
      · exact hGkmD v hv v (.inr (.inl hu)) rfl
      · exact hkmD v hu v (.inr hv) rfl
      · exact hmD v hu v hv rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **Every composed linking gives the composite's execution**: if `L` composes `L₁` and `L₂`
through the cut on `A` and the composite has finitely many classes, then
`Ex(V₁ ⊎ K_A ⊎ V₂) ≃ linkingVehicle L`, counting classes. So all composed linkings have
equivalent vehicles. -/
theorem ComposesThrough.execution {L : List (SequentVertex × SequentVertex)}
    (hL : ComposesThrough L₁ A k m L₂ L)
    (hf : (compose (linkingVehicle L₁) (cutWiring A k m) (linkingVehicle L₂)).FiniteClasses
      selectStable) :
    (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring A k m)
      (linkingVehicle L₂)) selectStable).PresentationEquivalent (linkingVehicle L) := by
  let e := compose_presentationEquiv L₁ A k m L₂
  obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e
  obtain ⟨⟨b⟩, -⟩ := PairReduces.execution hMGU hL (linkless_linkPairs L)
    (cutCompositePairs_nodup h₁ h₂ hnd)
    (RawConstellation.FiniteClasses.of_presentationEquiv e hf)
  rw [linkingVehicle_eq_ofPairs L]
  exact ⟨a.trans b⟩

include hMGU in
/-- **The located cut elimination, at the linking level** (a reconstruction of ES2022 Thm 4.19 /
thesis §67.10, counting classes, up to presentation; not `≃_S` as printed, not sets of entries):
for linkings `L₁` of `Γ, A` and `L₂`
of `A^⊥, Δ` at their leaf sites (`A` at the index `k`, `A^⊥` at `m`; `G` and `D` the leaves of
`Γ` and `Δ`), if the cut composite `V₁ ⊎ K_A ⊎ V₂` has finitely many classes, there is a composed
linking `L` of `Γ, Δ`'s leaves with `Ex(V₁ ⊎ K_A ⊎ V₂) ≃ linkingVehicle L`, counting classes, up
to presentation. -/
theorem exists_composesThrough_execution
    (hf : (compose (linkingVehicle L₁) (cutWiring A k m) (linkingVehicle L₂)).FiniteClasses
      selectStable) :
    ∃ L, ComposesThrough L₁ A k m L₂ L ∧ (linkEnds L).Perm (G ++ D) ∧
      (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring A k m)
        (linkingVehicle L₂)) selectStable).PresentationEquivalent (linkingVehicle L) := by
  let e := compose_presentationEquiv L₁ A k m L₂
  obtain ⟨E, hE, -, hp, ⟨ex⟩⟩ := exists_execution_ofPairs hMGU (cutCompositePairs_nodup h₁ h₂ hnd)
    (RawConstellation.FiniteClasses.of_presentationEquiv e hf)
  have hpE := hp.trans (freeEnds_cutCompositePairs h₁ h₂ hnd)
  have hpos : ∀ y ∈ pairEnds E, posSite (addressVertex y) = y := fun y hy => by
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp (hpE.mem_iff.mp hy)
    rfl
  let L := E.map fun e => (addressVertex e.1, addressVertex e.2)
  have hEq : L.map linkPair = E := by
    rw [List.map_map]
    refine (List.map_congr_left fun e he => ?_).trans (List.map_id E)
    show (posSite (addressVertex e.1), posSite (addressVertex e.2)) = e
    rw [hpos _ (mem_pairEnds.mpr ⟨e, he, .inl rfl⟩), hpos _ (mem_pairEnds.mpr ⟨e, he, .inr rfl⟩)]
  refine ⟨L, by unfold ComposesThrough; rw [hEq]; exact hE, ?_, ?_⟩
  · rw [linkEnds_map_addressVertex]
    have := hpE.map addressVertex
    rwa [List.map_map, show addressVertex ∘ posSite = id from rfl, List.map_id] at this
  · obtain ⟨a⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) e
    rw [linkingVehicle_eq_ofPairs L, hEq]
    exact ⟨a.trans ex⟩

/-- **Finitely many classes of the composite is the absence of a cycle** in its dependency graph,
which is the atom/cut graph: axiom links and leaf cuts. With a cycle the composite has infinitely
many classes (#292). -/
theorem finiteClasses_compose_iff :
    (compose (linkingVehicle L₁) (cutWiring A k m) (linkingVehicle L₂)).FiniteClasses
        selectStable ↔
      DependencyAcyclic (compose (linkingVehicle L₁) (cutWiring A k m) (linkingVehicle L₂))
        selectStable := by
  let e := (compose_presentationEquiv L₁ A k m L₂).symm
  have hnd' := cutCompositePairs_nodup h₁ h₂ hnd
  obtain ⟨N, hN⟩ := RawConstellation.SupportBelow.exists_of_presentationEquiv e
    (supportBelow_ofPairs _)
  exact RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN
    (RawConstellation.AtMostOnePartner.of_presentationEquiv e (atMostOnePartner_ofPairs hnd'))
    (Locations.LocatedAt.renamingLinked (Locations.LocatedAt.of_presentationEquiv e
      (locatedAt_ofPairs (L := fun _ => True) fun _ _ => trivial)))

end Linking

/-! ## At the sequent `⊢ Γ, Δ` -/

section Sequent

theorem leafVertices_append : ∀ (Γ Δ : List Formula) (m : Nat),
    leafVertices (Γ ++ Δ) m = leafVertices Γ m ++ leafVertices Δ (m + Γ.length)
  | [], Δ, m => by simp [leafVertices]
  | A :: Γ, Δ, m => by
      simp only [List.cons_append, leafVertices, leafVertices_append Γ Δ (m + 1),
        List.append_assoc, List.length_cons]
      rw [show m + 1 + Γ.length = m + (Γ.length + 1) by omega]

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The located cut elimination for `⊢ Γ, A` and `⊢ A^⊥, Δ`, counting classes** (a
reconstruction of ES2022 Thm 4.19 / thesis §67.10 at the located level, up to presentation). The
premises are relocated as #312 describes: `Γ` at the indices `0, …, |Γ| − 1`, `Δ` at
`|Γ|, …, |Γ| + |Δ| − 1`, `A` at `k = |Γ| + |Δ|` and `A^⊥` at `k + 1`. For a linking `L₁` of the
leaves of `Γ` and `A` and a linking `L₂` of those of `A^⊥` and `Δ`, if the cut composite
`V₁ ⊎ K_A ⊎ V₂` has finitely many classes (equivalently, no cycle in its atom/cut graph,
`finiteClasses_compose_iff`), then there is a linking `L` of `⊢ Γ, Δ`, composed of `L₁` and `L₂`
through `A`'s leaves, with `Ex(V₁ ⊎ K_A ⊎ V₂) ≃ linkingVehicle L`. -/
theorem sequent_cutElimination {Γ Δ : List Formula} {A : Formula}
    {L₁ L₂ : List (SequentVertex × SequentVertex)}
    (h₁ : (linkEnds L₁).Perm
      (leafVertices Γ 0 ++ A.leafRoutes.map (Γ.length + Δ.length, ·)))
    (h₂ : (linkEnds L₂).Perm
      (A.leafRoutes.map (Γ.length + Δ.length + 1, ·) ++ leafVertices Δ Γ.length))
    (hf : (compose (linkingVehicle L₁) (cutWiring A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1)) (linkingVehicle L₂)).FiniteClasses selectStable) :
    ∃ L, ComposesThrough L₁ A (Γ.length + Δ.length) (Γ.length + Δ.length + 1) L₂ L ∧
      IsLinking (Γ ++ Δ) L ∧
      (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring A (Γ.length + Δ.length)
        (Γ.length + Δ.length + 1)) (linkingVehicle L₂)) selectStable).PresentationEquivalent
        (linkingVehicle L) := by
  have hall := leafVertices_nodup (Γ ++ Δ ++ [A, A.dual]) 0
  rw [leafVertices_append, leafVertices_append] at hall
  simp only [leafVertices, routes_eq_leafRoutes, Formula.leafRoutes_dual, Nat.zero_add,
    List.length_append, List.append_nil] at hall
  have hnd : (leafVertices Γ 0 ++ A.leafRoutes.map (Γ.length + Δ.length, ·) ++
      A.leafRoutes.map (Γ.length + Δ.length + 1, ·) ++ leafVertices Δ Γ.length).Nodup := by
    refine (List.Perm.nodup_iff ?_).mp hall
    simp only [List.append_assoc]
    exact (List.perm_append_comm.trans
      (by simp only [List.append_assoc]; exact .refl _)).append_left _
  obtain ⟨L, hL, hends, hex⟩ := exists_composesThrough_execution h₁ h₂ hnd hMGU hf
  refine ⟨L, hL, ?_, hex⟩
  show (linkEnds L).Perm _
  rw [leafVertices_append, Nat.zero_add]
  exact hends

end Sequent

end TranscendentalSyntax.MLL
