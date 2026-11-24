import Probe.PolycategoryColourTests

/-!
# Probe (research only, #58 C3): the tensor sequent and its colour tests (P9 d′, step 1)

Track P. `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥` at the roots (`Θt i j`), with four leaves: `0l`, `0r` (`u₀`, `u₁`)
and `1`, `2` (`v₁`, `v₂`), of signs `+, +, −, −`. For every admissible arrow `Φ` there, for every
`i` and `j`. Every result is [Lean].

**The tests.** `placedTest Θ c` of `PolycategoryColourTests`: `blank = [X]` and one one-ray test
star for each leaf. With `tensorColour` (`l` at `0l` and `2`, `r` at `0r` and `1`) it is, written
out (`placedTest_tensor`), `[X] ⊎ [−0l(l)] ⊎ [−0r(r)] ⊎ [+1(r)] ⊎ [+2(l)]`. With `crossColour` (`l`
at `0l` and `1`) the colours of the two dual leaves are exchanged.

**The statements.**
- `tensor_sameErased_wires_iff`: `SameErased Φ (the wires 0l – 1, 0r – 2)` exactly when `Φ` passes
  the test of `tensorColour`; `tensor_sameErased_crossed_iff`: the same for the crossed linking
  `0l – 2`, `0r – 1` and `crossColour`.
- `tensor_definable_upToErased_iff`: there is a definable arrow `Φ'` with `SameErased Φ Φ'` exactly
  when `Φ` passes one of the two tests. The definable arrows over `Θt i j` are `~E` one of the two
  wires (`tensor_definable`).
- For `i ≠ j` the crossed wires are not an admissible arrow
  (`tensorSequent_crossed_isAdmissibleArrow_iff`), and the crossed test passes no admissible arrow
  (`crossColour_passes_iff`), so definability up to `~E` is the one test
  (`tensor_definable_upToErased_iff_of_ne`). The wires `0l – 1`, `0r – 2` are admissible for every
  `i` and `j` (`tensorSequent_wires_isAdmissibleArrow`); the crossed ones exactly when `i = j`.

**What is used.** The star partition enters through the members, not the test: with `tensorColour`
alone a star that holds both `0l` and `0r` would be in conflict (they have different colours), and
the star with `1` and `2` too. The two leaves of the tensor are in different stars of a member
(`tensor_not_same_star`): its star partition is orthogonal to a witness partition of the dual par
(`placed_starPartition_orth`), where the two are in one block (`tree_not_double`). The number of
stars is not used: every star of `Φ` holds two leaves in conflict, there are four leaves, and the
stars with `0l` and `0r` are distinct, so the star with `0l` takes the leaf `y` and the star with
`0r` the other one (`tensor_analysis`).

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; MLL without units;
this one sequent. No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open SitePartition (Part IsPart Tree Forest Dom single union fuse)
open ProbeResidual (erasePlain keepRays ofFn_listStar)

section Double

/-- **Two partitions whose tree has a double link are not orthogonal**: two sites in one block of
both are one site. -/
theorem tree_not_double {N : Nat} {W P : Part} (hW : IsPart W) (hP : IsPart P)
    (ht : SitePartition.Tree N W P) {x y : StableSite} (hne : x ≠ y) (hWxy : W x y) (hPxy : P x y)
    (hx : x.key < N) (hy : y.key < N) : False := by
  have hkey : x.key ≠ y.key := fun e => hne (StableSite.key_injective e)
  have ex : SitePartition.blockIndex W x = SitePartition.blockIndex W y :=
    SitePartition.blockIndex_eq hW hWxy
  have ey : SitePartition.blockIndex P x = SitePartition.blockIndex P y :=
    SitePartition.blockIndex_eq hP hPxy
  refine SitePartition.no_double ht.forest (i := 2 * SitePartition.blockIndex W x)
    (j := 2 * SitePartition.blockIndex P x + 1) (p := x.key) (q := y.key) (p' := x.key)
    (q' := y.key) (SitePartition.incidence_left (hW.left hWxy) hx)
    (SitePartition.incidence_right (hP.left hPxy) hx) (SitePartition.dual_site_stable x)
    (by rw [ex]; exact SitePartition.incidence_left (hW.right hWxy) hy)
    (by rw [ey]; exact SitePartition.incidence_right (hP.right hPxy) hy)
    (SitePartition.dual_site_stable y) hkey

end Double

/-! ## The tensor sequent -/

section Tensor

open ProbeFormulaAssociativity (placed_starPartition_orth DualWitFamily)

variable {i j : Nat} {Φ : RawConstellation signature}

/-- The placement of `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥` at the roots. -/
abbrev Θt (i j : Nat) : Placement :=
  rootPlacement [.tensor (.atom i) (.atom j), .negAtom i, .negAtom j] 0

/-- The four leaves: the children of `Xᵢ ⊗ Xⱼ`, and the two roots `Xᵢ^⊥` and `Xⱼ^⊥`. -/
abbrev u₀ : SequentVertex := (0, [.left])
abbrev u₁ : SequentVertex := (0, [.right])
abbrev v₁ : SequentVertex := (1, [])
abbrev v₂ : SequentVertex := (2, [])

theorem tensorLeaves : leafList (Θt i j) =
    [.address u₀, .address u₁, .address v₁, .address v₂] := rfl

theorem sign_u₀ : placedSign (Θt i j) (.address u₀) = true := rfl
theorem sign_u₁ : placedSign (Θt i j) (.address u₁) = true := rfl
theorem sign_v₁ : placedSign (Θt i j) (.address v₁) = false := rfl
theorem sign_v₂ : placedSign (Θt i j) (.address v₂) = false := rfl

/-- **The two leaves of the tensor are in different stars** of an admissible arrow: its star
partition is orthogonal to a witness partition of the dual par, where they are in one block. -/
theorem tensor_not_same_star (h : IsAdmissibleArrow (Θt i j) Φ) {k : Nat}
    (h₀ : HoldsSite Φ (placedSign (Θt i j)) k (.address u₀))
    (h₁ : HoldsSite Φ (placedSign (Θt i j)) k (.address u₁)) : False := by
  have hΘ := h.arrow.apart
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (Θt i j)
  obtain ⟨W₂, hW₂⟩ := ProbeFormulaAssociativity.exists_dualWitFamily
    (rootPlacement [.negAtom i, .negAtom j] 1)
  have hW : DualWitFamily (Θt i j) (union (fuse (single (.address u₀)) (single (.address u₁))
      (.address u₀) (.address u₁)) W₂) :=
    ⟨_, W₂, ⟨single (.address u₀), single (.address u₁), .address u₀, .address u₁, rfl, rfl,
      ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩, hW₂, rfl⟩
  have hu := placed_atMostOneRayPerSite hΘ h.arrow.mem
  refine tree_not_double (dualWitFamily_facts hW hΘ hN).1 (isPart_starPartition hu)
    (placed_starPartition_orth hΘ (List.cons_ne_nil _ _) hN h.arrow.mem _ hW)
    (x := .address u₀) (y := .address u₁) (fun e => by cases StableSite.address.inj e)
    (.inl (.inr (.inr (.inl ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩)))) ⟨k, h₀, h₁⟩
    (hN _ (mem_leafList.mp (by rw [tensorLeaves]; simp)))
    (hN _ (mem_leafList.mp (by rw [tensorLeaves]; simp)))

/-- **The two orders of the two dual leaves**, as the partner `y` of `0l` and `y'` of `0r`. -/
structure Partners (i j : Nat) (y y' : SequentVertex) : Prop where
  leaf : ∀ {ℓ : StableSite}, ℓ ∈ leafList (Θt i j) → ℓ = .address u₀ ∨ ℓ = .address u₁ ∨
    ℓ = .address y ∨ ℓ = .address y'
  mem : ∀ w ∈ [u₀, u₁, y, y'], StableSite.address w ∈ leafList (Θt i j)
  nodup : [u₀, u₁, y, y'].Nodup
  sign₀ : placedSign (Θt i j) (.address u₀) = true
  sign₁ : placedSign (Θt i j) (.address u₁) = true
  signy : placedSign (Θt i j) (.address y) = false
  signy' : placedSign (Θt i j) (.address y') = false

theorem partners_tl : Partners i j v₁ v₂ where
  leaf := fun h => by
    rw [tensorLeaves] at h
    simpa using h
  mem := by rw [tensorLeaves]; decide
  nodup := by decide
  sign₀ := rfl
  sign₁ := rfl
  signy := rfl
  signy' := rfl

theorem partners_xl : Partners i j v₂ v₁ where
  leaf := fun h => by
    rw [tensorLeaves] at h
    rcases List.mem_cons.mp h with h | h
    · exact .inl h
    · rcases List.mem_cons.mp h with h | h
      · exact .inr (.inl h)
      · rcases List.mem_cons.mp h with h | h
        · exact .inr (.inr (.inr h))
        · exact .inr (.inr (.inl (List.mem_singleton.mp h)))
  mem := by rw [tensorLeaves]; decide
  nodup := by decide
  sign₀ := rfl
  sign₁ := rfl
  signy := rfl
  signy' := rfl

/-- **What the test sees**: with the colours `l` at `0l` and `y'`, `r` at `0r` and `y`, an
admissible arrow that passes has the star `a` with `0l` and `y` and the star `b` with `0r` and
`y'`, each with a shared variable, and no other star. -/
theorem tensor_analysis (h : IsAdmissibleArrow (Θt i j) Φ) {y y' : SequentVertex}
    (hy : Partners i j y y') {c : StableSite → Branch} (hc₀ : c (.address u₀) = .left)
    (hcy : c (.address y) = .right) (hc₁ : c (.address u₁) = .right)
    (hcy' : c (.address y') = .left)
    (hC : ∀ k, (Φ k).isSome → ConflictAt (placedSign (Θt i j)) c Φ k) :
    ∃ a b p₀ q₀ p₁ q₁ x z, Φ.rayRef a p₀ = some (siteRay true (.address u₀) (.var x)) ∧
      Φ.rayRef a q₀ = some (siteRay false (.address y) (.var x)) ∧
      Φ.rayRef b p₁ = some (siteRay true (.address u₁) (.var z)) ∧
      Φ.rayRef b q₁ = some (siteRay false (.address y') (.var z)) ∧ a ≠ b ∧
      (∀ k, (Φ k).isSome → k = a ∨ k = b) ∧
      (∀ {p r}, Φ.rayRef a p = some r → ¬ PlainTerm r →
        (p = p₀ ∧ r = siteRay true (.address u₀) (.var x)) ∨
          (p = q₀ ∧ r = siteRay false (.address y) (.var x))) ∧
      (∀ {p r}, Φ.rayRef b p = some r → ¬ PlainTerm r →
        (p = p₁ ∧ r = siteRay true (.address u₁) (.var z)) ∨
          (p = q₁ ∧ r = siteRay false (.address y') (.var z))) := by
  have hΘ := h.arrow.apart
  have CS := admissible_colourSide hΘ h
  obtain ⟨a, pa, ta, ha⟩ := CS.held _ (hy.mem u₀ (by simp))
  obtain ⟨b, pb, tb, hb⟩ := CS.held _ (hy.mem u₁ (by simp))
  have hab : a ≠ b := fun e => tensor_not_same_star h (k := a) ⟨pa, ta, ha⟩ ⟨pb, tb, e ▸ hb⟩
  -- a star holds a leaf at most once, and two stars hold no leaf in common
  have holds : ∀ {k k' p p' : Nat} {ℓ : StableSite} {t t' : Term signature},
      Φ.rayRef k p = some (siteRay (placedSign (Θt i j) ℓ) ℓ t) →
        Φ.rayRef k' p' = some (siteRay (placedSign (Θt i j) ℓ) ℓ t') → k = k' := fun hr hr' =>
    congrArg Prod.fst (CS.unique hr hr')
  have leaf : ∀ {k p : Nat} {ℓ : StableSite} {t : Term signature},
      Φ.rayRef k p = some (siteRay (placedSign (Θt i j) ℓ) ℓ t) → ℓ ∈ leafList (Θt i j) := by
    intro k p ℓ t hr
    rcases CS.shape hr with hp | ⟨ℓ', t', hℓ', -, e⟩
    · exact absurd hp siteRay_not_plain
    · obtain ⟨-, rfl, -⟩ := siteRay_inj e
      exact hℓ'
  -- `a` does not hold `0r`, and `b` does not hold `0l`
  have noA : ∀ {p t}, Φ.rayRef a p ≠
      some (siteRay (placedSign (Θt i j) (.address u₁)) (.address u₁) t) :=
    fun {p t} hr => hab (holds hr hb)
  have noB : ∀ {p t}, Φ.rayRef b p ≠
      some (siteRay (placedSign (Θt i j) (.address u₀)) (.address u₀) t) :=
    fun {p t} hr => hab (holds ha hr)
  -- the conflict of `a` contains `y`, that of `b` contains `y'`
  have inA : ∃ x q, Φ.rayRef a q =
      some (siteRay (placedSign (Θt i j) (.address y)) (.address y) (.var x)) ∧
        ((∃ q', Φ.rayRef a q' =
          some (siteRay (placedSign (Θt i j) (.address u₀)) (.address u₀) (.var x))) ∨
            ∃ q', Φ.rayRef a q' =
              some (siteRay (placedSign (Θt i j) (.address y')) (.address y') (.var x))) := by
    obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hne⟩ := hC a (RawConstellation.isSome_of_rayRef ha)
    rcases hy.leaf (leaf hr) with rfl | rfl | rfl | rfl <;>
      rcases hy.leaf (leaf hr') with rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd (by rw [hc₀] : c (.address u₀) = c (.address u₀)) hne
      | exact (noA hr).elim
      | exact (noA hr').elim
      | exact (hne (by rw [hc₀, hcy'])).elim
      | exact ⟨x, p', hr', .inl ⟨p, hr⟩⟩
      | exact ⟨x, p, hr, .inl ⟨p', hr'⟩⟩
      | exact ⟨x, p', hr', .inr ⟨p, hr⟩⟩
      | exact ⟨x, p, hr, .inr ⟨p', hr'⟩⟩
      | exact (hne (by rw [hcy'])).elim
      | exact (hne rfl).elim
  have inB : ∃ z q, Φ.rayRef b q =
      some (siteRay (placedSign (Θt i j) (.address y')) (.address y') (.var z)) ∧
        ((∃ q', Φ.rayRef b q' =
          some (siteRay (placedSign (Θt i j) (.address u₁)) (.address u₁) (.var z))) ∨
            ∃ q', Φ.rayRef b q' =
              some (siteRay (placedSign (Θt i j) (.address y)) (.address y) (.var z))) := by
    obtain ⟨p, p', ℓ, ℓ', x, hr, hr', hne⟩ := hC b (RawConstellation.isSome_of_rayRef hb)
    rcases hy.leaf (leaf hr) with rfl | rfl | rfl | rfl <;>
      rcases hy.leaf (leaf hr') with rfl | rfl | rfl | rfl
    all_goals first
      | exact (noB hr).elim
      | exact (noB hr').elim
      | exact (hne rfl).elim
      | exact (hne (by rw [hc₁, hcy])).elim
      | exact (hne (by rw [hcy, hc₁])).elim
      | exact ⟨x, p', hr', .inl ⟨p, hr⟩⟩
      | exact ⟨x, p, hr, .inl ⟨p', hr'⟩⟩
      | exact ⟨x, p', hr', .inr ⟨p, hr⟩⟩
      | exact ⟨x, p, hr, .inr ⟨p', hr'⟩⟩
  obtain ⟨x, qy, hay, hau⟩ := inA
  obtain ⟨z, qy', hby', hbu⟩ := inB
  have ay : ∀ {p t}, Φ.rayRef b p ≠
      some (siteRay (placedSign (Θt i j) (.address y)) (.address y) t) :=
    fun {p t} hr => hab (holds hay hr)
  have by' : ∀ {p t}, Φ.rayRef a p ≠
      some (siteRay (placedSign (Θt i j) (.address y')) (.address y') t) :=
    fun {p t} hr => hab (holds hr hby')
  obtain ⟨pu, hau⟩ := hau.resolve_right (fun ⟨q', h'⟩ => by' h')
  obtain ⟨pu', hbu⟩ := hbu.resolve_right (fun ⟨q', h'⟩ => ay h')
  have hau₂ : Φ.rayRef a pu = some (siteRay true (.address u₀) (.var x)) := by
    rw [← hy.sign₀]; exact hau
  have hay₂ : Φ.rayRef a qy = some (siteRay false (.address y) (.var x)) := by
    rw [← hy.signy]; exact hay
  have hbu₂ : Φ.rayRef b pu' = some (siteRay true (.address u₁) (.var z)) := by
    rw [← hy.sign₁]; exact hbu
  have hby₂ : Φ.rayRef b qy' = some (siteRay false (.address y') (.var z)) := by
    rw [← hy.signy']; exact hby'
  refine ⟨a, b, pu, qy, pu', qy', x, z, hau₂, hay₂, hbu₂, hby₂, hab, fun k hk => ?_,
    fun {p r} hr hn => ?_, fun {p r} hr hn => ?_⟩
  · obtain ⟨p, p', ℓ, ℓ', x', hr, -, -⟩ := hC k hk
    rcases hy.leaf (leaf hr) with rfl | rfl | rfl | rfl
    · exact .inl (holds hr ha)
    · exact .inr (holds hr hb)
    · exact .inl (holds hr hay)
    · exact .inr (holds hr hby')
  · rcases CS.shape hr with hp | ⟨ℓ, t, hℓ, -, rfl⟩
    · exact absurd hp hn
    · rcases hy.leaf hℓ with rfl | rfl | rfl | rfl
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (CS.unique hr hau)
        exact .inl ⟨rfl, Option.some.inj (hr.symm.trans hau₂)⟩
      · exact absurd hr noA
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (CS.unique hr hay)
        exact .inr ⟨rfl, Option.some.inj (hr.symm.trans hay₂)⟩
      · exact absurd hr by'
  · rcases CS.shape hr with hp | ⟨ℓ, t, hℓ, -, rfl⟩
    · exact absurd hp hn
    · rcases hy.leaf hℓ with rfl | rfl | rfl | rfl
      · exact absurd hr noB
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (CS.unique hr hbu)
        exact .inl ⟨rfl, Option.some.inj (hr.symm.trans hbu₂)⟩
      · exact absurd hr ay
      · obtain ⟨-, rfl⟩ := Prod.mk.inj (CS.unique hr hby')
        exact .inr ⟨rfl, Option.some.inj (hr.symm.trans hby₂)⟩

/-- **Admissibility does not see the plain rays, up to the equality of arrows.** -/
theorem isAdmissibleArrow_sameErased {Θ : Placement} {Φ Φ' : RawConstellation signature}
    (e : SameErased Φ Φ') : IsAdmissibleArrow Θ Φ ↔ IsAdmissibleArrow Θ Φ' :=
  isAdmissibleArrow_erasePlain_iff.symm.trans
    ((IsAdmissibleArrow.congr e).trans isAdmissibleArrow_erasePlain_iff)

/-- **The arrow of two stars, with the two pairs of leaves, is `~E` the wires.** -/
theorem tensor_of_stars {Φ : RawConstellation signature} {y y' : SequentVertex}
    {a b p₀ q₀ p₁ q₁ x z : Nat}
    (ha₀ : Φ.rayRef a p₀ = some (siteRay true (.address u₀) (.var x)))
    (hay : Φ.rayRef a q₀ = some (siteRay false (.address y) (.var x)))
    (hb₁ : Φ.rayRef b p₁ = some (siteRay true (.address u₁) (.var z)))
    (hby : Φ.rayRef b q₁ = some (siteRay false (.address y') (.var z))) (hab : a ≠ b)
    (hall : ∀ k, (Φ k).isSome → k = a ∨ k = b)
    (hra : ∀ {p r}, Φ.rayRef a p = some r → ¬ PlainTerm r →
      (p = p₀ ∧ r = siteRay true (.address u₀) (.var x)) ∨
        (p = q₀ ∧ r = siteRay false (.address y) (.var x)))
    (hrb : ∀ {p r}, Φ.rayRef b p = some r → ¬ PlainTerm r →
      (p = p₁ ∧ r = siteRay true (.address u₁) (.var z)) ∨
        (p = q₁ ∧ r = siteRay false (.address y') (.var z))) :
    SameErased Φ (oneLinkingVehicle [(u₀, y), (u₁, y')]) := by
  obtain ⟨sa, hsa⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef ha₀)
  obtain ⟨sb, hsb⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hb₁)
  have variant : ∀ {k : Nat} {s : RawStar signature} {p p' : Nat} {u v : SequentVertex} {w : Nat},
      Φ k = some s → Φ.rayRef k p = some (siteRay true (.address u) (.var w)) →
        Φ.rayRef k p' = some (siteRay false (.address v) (.var w)) →
          (∀ {q r}, Φ.rayRef k q = some r → ¬ PlainTerm r →
            (q = p ∧ r = siteRay true (.address u) (.var w)) ∨
              (q = p' ∧ r = siteRay false (.address v) (.var w))) →
            Nonempty ((starKeep (fun t => ¬ PlainTerm t) s).VariantMap (oneLinkStar u v)) := by
    intro k s p p' u v w hs e₀ e₁ hal
    obtain ⟨g⟩ := starKeep_pair hs e₀ e₁ siteRay_not_plain siteRay_not_plain
      (fun e => by cases (siteRay_inj e).1) hal
    obtain ⟨g'⟩ := binaryStar_rename true false (.address u) (.address v) w
    exact ⟨g.trans g'⟩
  refine (sameErased_erasePlain Φ).trans (SameErased.of_equivalent ?_)
  refine presents_ofList [(a, oneLinkStar u₀ y), (b, oneLinkStar u₁ y')] (by simpa using hab)
    (fun k => ?_) (fun e he => ?_)
  · rw [keepRays_isSome]
    constructor
    · intro hk
      rcases hall k hk with rfl | rfl <;> simp
    · intro hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact RawConstellation.isSome_of_rayRef ha₀
      · rw [List.mem_singleton.mp hk]
        exact RawConstellation.isSome_of_rayRef hb₁
  · rcases List.mem_cons.mp he with rfl | he
    · refine ⟨_, ?_, variant hsa ha₀ hay hra⟩
      show keepRays _ _ _ = _
      rw [keepRays_apply, hsa]
      rfl
    · rw [List.mem_singleton.mp he]
      refine ⟨_, ?_, variant hsb hb₁ hby hrb⟩
      show keepRays _ _ _ = _
      rw [keepRays_apply, hsb]
      rfl

/-- **An admissible arrow that passes the test is `~E` the wires.** -/
theorem tensor_sameErased (h : IsAdmissibleArrow (Θt i j) Φ) {y y' : SequentVertex}
    (hy : Partners i j y y') {c : StableSite → Branch} (hc₀ : c (.address u₀) = .left)
    (hcy : c (.address y) = .right) (hc₁ : c (.address u₁) = .right)
    (hcy' : c (.address y') = .left)
    (hC : ∀ k, (Φ k).isSome → ConflictAt (placedSign (Θt i j)) c Φ k) :
    SameErased Φ (oneLinkingVehicle [(u₀, y), (u₁, y')]) := by
  obtain ⟨a, b, p₀, q₀, p₁, q₁, x, z, ha₀, hay, hb₁, hby, hab, hall, hra, hrb⟩ :=
    tensor_analysis h hy hc₀ hcy hc₁ hcy' hC
  exact tensor_of_stars ha₀ hay hb₁ hby hab hall hra hrb

/-- The rays of the vehicle of two links. -/
theorem pairVehicle_rayRef {u v u' v' : SequentVertex} {k p : Nat} {r : Term signature}
    (hr : (oneLinkingVehicle [(u, v), (u', v')]).rayRef k p = some r) :
    (k = 0 ∧ ((p = 0 ∧ r = siteRay true (.address u) X) ∨
        (p = 1 ∧ r = siteRay false (.address v) X))) ∨
      (k = 1 ∧ ((p = 0 ∧ r = siteRay true (.address u') X) ∨
        (p = 1 ∧ r = siteRay false (.address v') X))) := by
  match k with
  | 0 =>
      have hs : oneLinkingVehicle [(u, v), (u', v')] 0 = some (oneLinkStar u v) := rfl
      exact .inl ⟨rfl, rayRef_binary hs hr⟩
  | 1 =>
      have hs : oneLinkingVehicle [(u, v), (u', v')] 1 = some (oneLinkStar u' v') := rfl
      exact .inr ⟨rfl, rayRef_binary hs hr⟩
  | k + 2 => 
      have hs : oneLinkingVehicle [(u, v), (u', v')] (k + 2) = none := rfl
      simp [RawConstellation.rayRef, hs] at hr

/-- **The wires of `0l – y`, `0r – y'` pass the test.** -/
theorem tensor_wires_orthogonal {y y' : SequentVertex} (hy : Partners i j y y')
    {c : StableSite → Branch} (hc₀ : c (.address u₀) = .left) (hcy : c (.address y) = .right)
    (hc₁ : c (.address u₁) = .right) (hcy' : c (.address y') = .left)
    (hV : IsAdmissibleArrow (Θt i j) (oneLinkingVehicle [(u₀, y), (u₁, y')])) :
    Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) c)
      (oneLinkingVehicle [(u₀, y), (u₁, y')]) := by
  rw [orthogonal_placedTest_iff hV.arrow.apart hV]
  refine ⟨fun k p ℓ t hr => ?_, fun k hk => ?_⟩
  · have ht : t = X := by
      rcases pairVehicle_rayRef hr with ⟨-, (⟨-, e⟩ | ⟨-, e⟩)⟩ | ⟨-, (⟨-, e⟩ | ⟨-, e⟩)⟩ <;>
        exact (siteRay_inj e).2.2
    rw [ht]
    exact (unifiable_X _).symm
  · have hk' : k = 0 ∨ k = 1 := by
      match k with
      | 0 => exact .inl rfl
      | 1 => exact .inr rfl
      | k + 2 => simp [oneLinkingVehicle_apply] at hk
    rcases hk' with rfl | rfl
    · refine ⟨0, 1, .address u₀, .address y, 0, ?_, ?_, by rw [hc₀, hcy]; decide⟩
      · rw [hy.sign₀]
        exact rayRef_binary_zero (show oneLinkingVehicle [(u₀, y), (u₁, y')] 0 =
          some (binaryStar (siteRay true (.address u₀) X) (siteRay false (.address y) X)) from rfl)
      · rw [hy.signy]
        exact rayRef_binary_one (show oneLinkingVehicle [(u₀, y), (u₁, y')] 0 =
          some (binaryStar (siteRay true (.address u₀) X) (siteRay false (.address y) X)) from rfl)
    · refine ⟨0, 1, .address u₁, .address y', 0, ?_, ?_, by rw [hc₁, hcy']; decide⟩
      · rw [hy.sign₁]
        exact rayRef_binary_zero (show oneLinkingVehicle [(u₀, y), (u₁, y')] 1 =
          some (binaryStar (siteRay true (.address u₁) X) (siteRay false (.address y') X)) from rfl)
      · rw [hy.signy']
        exact rayRef_binary_one (show oneLinkingVehicle [(u₀, y), (u₁, y')] 1 =
          some (binaryStar (siteRay true (.address u₁) X) (siteRay false (.address y') X)) from rfl)

/-- **The tensor sequent, one linking.** For an admissible arrow over `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥`,
`Φ ~E` the wires of `0l – y`, `0r – y'` exactly when it passes the test with the colours `l` at `0l`
and `y'` and `r` at `0r` and `y`. -/
theorem tensor_sameErased_iff (h : IsAdmissibleArrow (Θt i j) Φ) {y y' : SequentVertex}
    (hy : Partners i j y y') {c : StableSite → Branch} (hc₀ : c (.address u₀) = .left)
    (hcy : c (.address y) = .right) (hc₁ : c (.address u₁) = .right)
    (hcy' : c (.address y') = .left) :
    SameErased Φ (oneLinkingVehicle [(u₀, y), (u₁, y')]) ↔
      Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) c) Φ := by
  constructor
  · intro e
    rw [orthogonal_sameErased_iff e]
    exact tensor_wires_orthogonal hy hc₀ hcy hc₁ hcy' ((isAdmissibleArrow_sameErased e).mp h)
  · intro hT
    exact tensor_sameErased h hy hc₀ hcy hc₁ hcy'
      ((orthogonal_placedTest_iff h.arrow.apart h).mp hT).2

/-- The colours of the test of `0l – 1`, `0r – 2`: `l` at `0l` and `2`, `r` at `0r` and `1`. -/
def tensorColour : StableSite → Branch := fun ℓ =>
  if ℓ = .address u₀ ∨ ℓ = .address v₂ then .left else .right

/-- The colours of the test of the crossed linking `0l – 2`, `0r – 1`: `l` at `0l` and `1`. -/
def crossColour : StableSite → Branch := fun ℓ =>
  if ℓ = .address u₀ ∨ ℓ = .address v₁ then .left else .right

/-- **The wires of `0l – 1`, `0r – 2`**, for every `i` and `j`. -/
theorem tensor_sameErased_wires_iff (h : IsAdmissibleArrow (Θt i j) Φ) :
    SameErased Φ (oneLinkingVehicle [(u₀, v₁), (u₁, v₂)]) ↔
      Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) tensorColour) Φ :=
  tensor_sameErased_iff h partners_tl rfl rfl rfl rfl

/-- **The wires of the crossed linking `0l – 2`, `0r – 1`**. -/
theorem tensor_sameErased_crossed_iff (h : IsAdmissibleArrow (Θt i j) Φ) :
    SameErased Φ (oneLinkingVehicle [(u₀, v₂), (u₁, v₁)]) ↔
      Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) crossColour) Φ :=
  tensor_sameErased_iff h partners_xl rfl rfl rfl rfl

/-- **The rays of a wire-shaped star with a positive ray**: the ray, and one negative ray with the
same variable. -/
theorem wire_partner {Φ : RawConstellation signature} (hw : ProbeDerivations.WireShaped Φ)
    {k p : Nat} {ℓ : StableSite} {t : Term signature}
    (hr : Φ.rayRef k p = some (siteRay true ℓ t)) :
    ∃ x ℓ' p', t = .var x ∧ Φ.rayRef k p' = some (siteRay false ℓ' (.var x)) ∧
      ∀ {q r}, Φ.rayRef k q = some r → (q = p ∧ r = siteRay true ℓ (.var x)) ∨
        (q = p' ∧ r = siteRay false ℓ' (.var x)) := by
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (RawConstellation.isSome_of_rayRef hr)
  obtain ⟨b, ℓ₀, ℓ₁, x, rfl⟩ := hw k s hs
  rcases rayRef_binary hs hr with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · obtain ⟨rfl, rfl, rfl⟩ := siteRay_inj e
    exact ⟨x, ℓ₁, 1, rfl, rayRef_binary_one hs, fun hq => by
      rcases rayRef_binary hs hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨hb, rfl, rfl⟩ := siteRay_inj e
    obtain rfl : b = false := by
      cases b with
      | false => rfl
      | true => exact absurd hb (by decide)
    exact ⟨x, ℓ₀, 0, rfl, rayRef_binary_zero hs, fun hq => by
      rcases rayRef_binary hs hq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩⟩

/-- **A definable arrow over the tensor sequent is `~E` one of the two wires**: its star with `0l`
has its negative ray at `1` or `2`, and the star with `0r` has the other one. -/
theorem tensor_definable (h : IsDefinableArrow (Θt i j) Φ) :
    SameErased Φ (oneLinkingVehicle [(u₀, v₁), (u₁, v₂)]) ∨
      SameErased Φ (oneLinkingVehicle [(u₀, v₂), (u₁, v₁)]) := by
  have hΘ := h.admissible.arrow.apart
  have CS := admissible_colourSide hΘ h.admissible
  -- the sign of a site ray is the members' sign
  have sgn : ∀ {k p : Nat} {b : Bool} {ℓ : StableSite} {t : Term signature},
      Φ.rayRef k p = some (siteRay b ℓ t) → b = placedSign (Θt i j) ℓ ∧ ℓ ∈ leafList (Θt i j) :=
    fun {k p b ℓ t} hr => by
      obtain ⟨hb, hℓ⟩ := sign_of_admissible hΘ h.admissible hr
      exact ⟨hb, mem_leafList.mpr hℓ⟩
  obtain ⟨a, pa, ta, ha⟩ := CS.held _ (partners_tl.mem u₀ (by simp))
  obtain ⟨b, pb, tb, hb⟩ := CS.held _ (partners_tl.mem u₁ (by simp))
  rw [sign_u₀] at ha
  rw [sign_u₁] at hb
  have hab : a ≠ b := fun e => tensor_not_same_star h.admissible (k := a)
    ⟨pa, ta, by rw [sign_u₀]; exact ha⟩ ⟨pb, tb, by rw [sign_u₁, e]; exact hb⟩
  obtain ⟨x, wa, qa, rfl, haw, hra⟩ := wire_partner h.wires ha
  obtain ⟨z, wb, qb, rfl, hbw, hrb⟩ := wire_partner h.wires hb
  -- the partners are negative leaves
  have neg : ∀ {k p : Nat} {ℓ : StableSite} {w : Nat},
      Φ.rayRef k p = some (siteRay false ℓ (.var w)) →
        ℓ = .address v₁ ∨ ℓ = .address v₂ := fun {k p ℓ w} hr => by
    obtain ⟨hb, hℓ⟩ := sgn hr
    rcases partners_tl.leaf (i := i) (j := j) hℓ with rfl | rfl | rfl | rfl
    · rw [sign_u₀] at hb; exact absurd hb (by decide)
    · rw [sign_u₁] at hb; exact absurd hb (by decide)
    · exact .inl rfl
    · exact .inr rfl
  have pos : ∀ {k p : Nat} {ℓ : StableSite} {w : Nat},
      Φ.rayRef k p = some (siteRay true ℓ (.var w)) →
        ℓ = .address u₀ ∨ ℓ = .address u₁ := fun {k p ℓ w} hr => by
    obtain ⟨hb, hℓ⟩ := sgn hr
    rcases partners_tl.leaf (i := i) (j := j) hℓ with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
    · rw [sign_v₁] at hb; exact absurd hb (by decide)
    · rw [sign_v₂] at hb; exact absurd hb (by decide)
  -- every star is `a` or `b`: a wire-shaped star has a positive ray
  have hall : ∀ k, (Φ k).isSome → k = a ∨ k = b := by
    intro k hk
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨b₀, ℓ₀, ℓ₁, w, rfl⟩ := h.wires k s hs
    have hp : ∃ p ℓ, Φ.rayRef k p = some (siteRay true ℓ (.var w)) := by
      cases b₀ with
      | true => exact ⟨0, ℓ₀, rayRef_binary_zero hs⟩
      | false => exact ⟨1, ℓ₁, rayRef_binary_one hs⟩
    obtain ⟨p, ℓ, hr⟩ := hp
    rcases pos hr with rfl | rfl
    · left
      exact congrArg Prod.fst (CS.unique (by rw [sign_u₀]; exact hr) (by rw [sign_u₀]; exact ha))
    · right
      exact congrArg Prod.fst (CS.unique (by rw [sign_u₁]; exact hr) (by rw [sign_u₁]; exact hb))
  have hne : wa ≠ wb := fun e => by
    subst e
    have hs := (sgn haw).1
    exact hab (congrArg Prod.fst (CS.unique (by rw [← hs]; exact haw) (by rw [← hs]; exact hbw)))
  rcases neg haw with rfl | rfl <;> rcases neg hbw with rfl | rfl
  · exact absurd rfl hne
  · exact .inl (tensor_of_stars ha haw hb hbw hab hall (fun hr _ => hra hr) (fun hr _ => hrb hr))
  · exact .inr (tensor_of_stars ha haw hb hbw hab hall (fun hr _ => hra hr) (fun hr _ => hrb hr))
  · exact absurd rfl hne

/-- **The vehicle of links is wire-shaped**, so a definable arrow when it is admissible. -/
theorem vehicle_definable {L : Links} (h : IsAdmissibleArrow (Θt i j) (oneLinkingVehicle L)) :
    IsDefinableArrow (Θt i j) (oneLinkingVehicle L) :=
  ⟨h, ProbeDerivations.wireShaped_of_vehicle ⟨RawConstellation.PresentationEquiv.refl _⟩⟩

/-- **Definable up to `~E`, at the tensor sequent.** For an admissible arrow `Φ` over
`⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥` at the roots, for every `i` and `j`, there is a definable arrow `Φ'` there
with `Φ ~E Φ'` exactly when `Φ` passes the test of one of the two linkings. -/
theorem tensor_definable_upToErased_iff (h : IsAdmissibleArrow (Θt i j) Φ) :
    (∃ Φ', IsDefinableArrow (Θt i j) Φ' ∧ SameErased Φ Φ') ↔
      Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) tensorColour) Φ ∨
        Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) crossColour) Φ := by
  rw [← tensor_sameErased_wires_iff h, ← tensor_sameErased_crossed_iff h]
  constructor
  · rintro ⟨Φ', hd, e⟩
    rcases tensor_definable hd with e' | e'
    · exact .inl (e.trans e')
    · exact .inr (e.trans e')
  · rintro (e | e)
    · exact ⟨_, vehicle_definable ((isAdmissibleArrow_sameErased e).mp h), e⟩
    · exact ⟨_, vehicle_definable ((isAdmissibleArrow_sameErased e).mp h), e⟩

/-! ### The two wires are admissible -/

/-- The site rays of the vehicle of two links. -/
theorem pairVehicle_hasSiteRay {u v u' v' : SequentVertex} {s : Bool} {ℓ : StableSite} :
    ProbeFrozenCut.HasSiteRay (oneLinkingVehicle [(u, v), (u', v')]) s ℓ ↔
      (s = true ∧ (ℓ = .address u ∨ ℓ = .address u')) ∨
        (s = false ∧ (ℓ = .address v ∨ ℓ = .address v')) := by
  constructor
  · rintro ⟨k, p, t, hr⟩
    rcases pairVehicle_rayRef hr with ⟨-, (⟨-, e⟩ | ⟨-, e⟩)⟩ | ⟨-, (⟨-, e⟩ | ⟨-, e⟩)⟩ <;>
      obtain ⟨rfl, rfl, -⟩ := siteRay_inj e
    · exact .inl ⟨rfl, .inl rfl⟩
    · exact .inr ⟨rfl, .inl rfl⟩
    · exact .inl ⟨rfl, .inr rfl⟩
    · exact .inr ⟨rfl, .inr rfl⟩
  · rintro (⟨rfl, (rfl | rfl)⟩ | ⟨rfl, (rfl | rfl)⟩)
    · exact ⟨0, 0, X, rayRef_binary_zero (Φ := oneLinkingVehicle [(u, v), (u', v')]) (k := 0)
        (t := siteRay true (.address u) X) (u := siteRay false (.address v) X) rfl⟩
    · exact ⟨1, 0, X, rayRef_binary_zero (Φ := oneLinkingVehicle [(u, v), (u', v')]) (k := 1)
        (t := siteRay true (.address u') X) (u := siteRay false (.address v') X) rfl⟩
    · exact ⟨0, 1, X, rayRef_binary_one (Φ := oneLinkingVehicle [(u, v), (u', v')]) (k := 0)
        (t := siteRay true (.address u) X) (u := siteRay false (.address v) X) rfl⟩
    · exact ⟨1, 1, X, rayRef_binary_one (Φ := oneLinkingVehicle [(u, v), (u', v')]) (k := 1)
        (t := siteRay true (.address u') X) (u := siteRay false (.address v') X) rfl⟩

/-- **A vehicle of two links at the leaves, that is a member, is an admissible arrow.** -/
theorem pairVehicle_isAdmissibleArrow {y y' : SequentVertex} (hy : Partners i j y y')
    (hm : sequent [.tensor (.atom i) (.atom j), .negAtom i, .negAtom j]
      (oneLinkingVehicle [(u₀, y), (u₁, y')])) :
    IsAdmissibleArrow (Θt i j) (oneLinkingVehicle [(u₀, y), (u₁, y')]) := by
  refine ⟨⟨rootPlacement_apart _ 0, hm⟩, fun c hc => ?_⟩
  have hn : u₀ ≠ u₁ ∧ u₀ ≠ y ∧ u₀ ≠ y' ∧ u₁ ≠ y ∧ u₁ ≠ y' ∧ y ≠ y' := by
    have := hy.nodup
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, and_true, not_false_eq_true] at this
    exact ⟨this.1.1, this.1.2.1, this.1.2.2, this.2.1.1, this.2.1.2, this.2.2⟩
  have hall : ∀ ℓ, ℓ ∈ leafList (Θt i j) → ∀ s : Bool,
      (ProbeFrozenCut.HasSiteRay (oneLinkingVehicle [(u₀, y), (u₁, y')]) s ℓ ↔
        s = placedSign (Θt i j) ℓ) := by
    intro ℓ hℓ s
    rw [pairVehicle_hasSiteRay]
    rcases hy.leaf hℓ with rfl | rfl | rfl | rfl
    · rw [hy.sign₀]
      simp [StableSite.address.injEq, hn.2.1, hn.2.2.1]
    · rw [hy.sign₁]
      simp [StableSite.address.injEq, hn.2.2.2.1, hn.2.2.2.2.1]
    · rw [hy.signy]
      simp [StableSite.address.injEq, hn.2.1.symm, hn.2.2.2.1.symm]
    · rw [hy.signy']
      simp [StableSite.address.injEq, hn.2.2.1.symm, hn.2.2.2.2.1.symm]
  refine (ProbeFrozenCut.admissibleAt_iff_leafSign).mpr fun ℓ hℓ s => ?_
  have hmem : ℓ ∈ leafList (Θt i j) := mem_leafList.mpr ⟨c, hc, hℓ⟩
  rw [hall ℓ hmem s, placedSign_eq_leafSign (rootPlacement_apart _ 0) hc hℓ]

/-- The derivation of `⊢ Xᵢ ⊗ Xⱼ, Xᵢ^⊥, Xⱼ^⊥`, and the one with the two dual leaves exchanged, when
`i = j`. -/
def tensorDerivation (i j : Nat) :
    Derivation [.tensor (.atom i) (.atom j), .negAtom i, .negAtom j] :=
  Derivation.tensor (Γ := [.negAtom i]) (Δ := [.negAtom j]) (.ax i) (.ax j)

def crossedDerivation (i : Nat) :
    Derivation [.tensor (.atom i) (.atom i), .negAtom i, .negAtom i] :=
  Derivation.exch [.tensor (.atom i) (.atom i)] (tensorDerivation i i)

/-- **The wires of `0l – 1`, `0r – 2` are an admissible arrow**, for every `i` and `j`. -/
theorem tensorSequent_wires_isAdmissibleArrow (i j : Nat) :
    IsAdmissibleArrow (Θt i j) (oneLinkingVehicle [(u₀, v₁), (u₁, v₂)]) :=
  pairVehicle_isAdmissibleArrow partners_tl
    (oneVehicle_mem_sequent (tensorDerivation i j) (by unfold tensorDerivation; trivial))

/-- **The wires of the crossed linking are admissible exactly when `i = j`**: for `i ≠ j` they are
not a member, as the linking does not join dual atoms. -/
theorem tensorSequent_crossed_isAdmissibleArrow_iff (i j : Nat) :
    IsAdmissibleArrow (Θt i j) (oneLinkingVehicle [(u₀, v₂), (u₁, v₁)]) ↔ i = j := by
  constructor
  · intro h
    have hd : ProofLikeStructure.JoinsDual [.tensor (.atom i) (.atom j), .negAtom i, .negAtom j]
        [(u₀, v₂), (u₁, v₁)] := by
      have e : ProofLikeStructure.leafVertices
          [.tensor (.atom i) (.atom j), .negAtom i, .negAtom j] 0 =
            [(0, [.left]), (0, [.right]), (1, []), (2, [])] := rfl
      refine joinsDual_of_mem_sequent (L := [(u₀, v₂), (u₁, v₁)])
        (by unfold IsLinking; rw [e]; decide) (fun e he => ?_) h.arrow.mem
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨⟨i, _, rfl, rfl⟩, j, _, rfl, rfl⟩
      · rw [List.mem_singleton.mp he]
        exact ⟨⟨j, _, rfl, rfl⟩, i, _, rfl, rfl⟩
    obtain ⟨C, ⟨B, hB, hC⟩, -, ⟨B', hB', hC'⟩⟩ := hd (u₀, v₂) List.mem_cons_self
    cases hB
    cases hB'
    cases hC
    cases hC'
    rfl
  · rintro rfl
    exact pairVehicle_isAdmissibleArrow partners_xl
      (oneVehicle_mem_sequent (crossedDerivation i) (by
        unfold crossedDerivation tensorDerivation
        trivial))

/-- **The test of the linking `0l – 1`, `0r – 2`**, written out: a star of its own, and one one-ray
test star for each leaf, with the colours `l` at `0l` and `2` and `r` at `0r` and `1`. -/
theorem placedTest_tensor (i j : Nat) : placedTest (Θt i j) tensorColour =
    blank.disjointUnion (RawConstellation.ofList
      [unaryStar (siteRay false (.address u₀) (branchTerm .left)),
        unaryStar (siteRay false (.address u₁) (branchTerm .right)),
        unaryStar (siteRay true (.address v₁) (branchTerm .right)),
        unaryStar (siteRay true (.address v₂) (branchTerm .left))]) := rfl

/-- **For `i ≠ j`, the crossed test passes no admissible arrow**; for `i = j`, it passes the wires
of the crossed linking. -/
theorem crossColour_passes_iff (i j : Nat) :
    (∃ Φ, IsAdmissibleArrow (Θt i j) Φ ∧
      Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) crossColour) Φ) ↔ i = j := by
  constructor
  · rintro ⟨Φ, h, hT⟩
    have e := (tensor_sameErased_crossed_iff h).mpr hT
    exact (tensorSequent_crossed_isAdmissibleArrow_iff i j).mp
      ((isAdmissibleArrow_sameErased e).mp h)
  · rintro rfl
    have h := (tensorSequent_crossed_isAdmissibleArrow_iff i i).mpr rfl
    exact ⟨_, h, (tensor_sameErased_crossed_iff h).mp (SameErased.refl _)⟩

/-- **So for `i ≠ j` definability up to `~E` is the one test.** -/
theorem tensor_definable_upToErased_iff_of_ne (h : IsAdmissibleArrow (Θt i j) Φ) (hij : i ≠ j) :
    (∃ Φ', IsDefinableArrow (Θt i j) Φ' ∧ SameErased Φ Φ') ↔
      Orthogonal (placedSites (Θt i j)) (placedTest (Θt i j) tensorColour) Φ := by
  rw [tensor_definable_upToErased_iff h]
  refine ⟨fun hT => hT.elim id fun hT => absurd ((crossColour_passes_iff i j).mp ⟨Φ, h, hT⟩) hij,
    .inl⟩

end Tensor

end TranscendentalSyntax.MLL.ProbeMultiplicative
