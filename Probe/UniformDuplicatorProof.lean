import Probe.DuplicatorLinks
import Probe.PermutationCount

/-!
# Research probe (#58, C3): the proof of Theorem N2

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. Agent N's proof (N's final report, §1.3),
with `Probe.ClassLinearity` for Lemma CL.

**The core** (`n2_core`). Let `a` and `b` be admissible members of `⊢ A` at `w`, duplicated
separately by `d`, with at most one partner and bounded support in `U_a = a ⊎ K ⊎ d`. Then
`a ~E b`. Nothing is asked of `U_b = b ⊎ K ⊎ d`. N's six steps become:
- **the matching** (`exists_copyMatching`): `~E` matches the classes of `U_a` one to one with the
  relocated copies `ρ₁s` and `ρ₂s` of the stars `s` of `a` (`copyStar`);
- **common stars** (`Common`): a star of `a` with a star of `b` `~E` to it; such twins are unique
  (`twin_unique`), and they carry the same signed sites;
- **rigid classes** (`Rigid`): a class all of whose stars of `a` are common. A rigid class of `U_a`
  has a class of `U_b` with a `~E` frozen entry (`rigid_transfer`). The stars of its component (by
  CL in `U_a`), with the stars of `a` replaced by their twins, form a part of `U_b`; the two parts
  are `~E` (claim 1 of the proof), and the second is closed under the links of `U_b` (claim 2), by
  the partners of the members and of the wiring (`member_partner`, `member_dual_wire`). So their
  frozen executions are `~E` (`erasedEquivalent_frozenExecution`), and their classes are classes of
  `U_a` and of `U_b` (`exists_class_restrict`, `exists_class_unrestrict`);
- **so a rigid class is matched to a copy of a common star** (`rigid_common`): the copies of two
  relocations are never `~E`, and copies by one are `~E` only if the stars are;
- **the count** (in `n2_core`): a class that is not rigid has a vertex at a star of `a` that is not
  common, a different one for each class (`unique_class_at`); the two copies of each star that is
  not common are matched to classes that are not rigid; so `2j ≤ j` (`false_of_injective_double`),
  and every star is common;
- **twins everywhere** give `a ~E b` (`erasedEquivalent_of_allCommon`).

The general form follows with `supportBelow_compose`: as N states it, with at most one partner in
`U_a` only (`theoremN2GeneralOneUnion`), and with it in `U_b` too (`theoremN2General`). The special
form is `Probe.UniformDuplicatorSpecial`.
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

open SourceStellar LocalisedStellar

/-! ## Counting -/

section Counting

theorem nodup_filterMap {α β : Type} {f : α → Option β}
    (hinj : ∀ a a' b, f a = some b → f a' = some b → a = a') :
    ∀ {l : List α}, l.Nodup → (l.filterMap f).Nodup
  | [], _ => List.nodup_nil
  | a :: l, h => by
      obtain ⟨ha, hl⟩ := List.nodup_cons.mp h
      cases hfa : f a with
      | none =>
          simp only [List.filterMap_cons, hfa]
          exact nodup_filterMap hinj hl
      | some b =>
          simp only [List.filterMap_cons, hfa]
          refine List.nodup_cons.mpr ⟨fun hb => ?_, nodup_filterMap hinj hl⟩
          obtain ⟨a', ha', hfa'⟩ := List.mem_filterMap.mp hb
          exact ha (hinj a' a b hfa' hfa ▸ ha')

theorem split_double {n m : Nat} (hm : m < 2 * n) :
    m = (if m < n then 0 else n) + m % n := by
  by_cases h : m < n
  · simp only [h, ↓reduceIte, Nat.mod_eq_of_lt h]; omega
  · simp only [h, ↓reduceIte]
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **A finite type into which two copies of itself inject is empty.** -/
theorem false_of_injective_double {X : Type} {L : List X} (hL : ∀ x, x ∈ L) (hnd : L.Nodup)
    {g : Bool × X → X} (hg : Function.Injective g) (x₀ : X) : False := by
  have hn : 0 < L.length := List.length_pos_of_mem (hL x₀)
  obtain ⟨ι, hι⟩ := exists_injective_fin_of_mem L
  let e : Fin L.length → X := fun k => L[k]
  have he : Function.Injective e := fun k k' h => Fin.ext ((List.Nodup.getElem_inj hnd).mp h)
  let F : Fin (2 * L.length) → Fin L.length := fun k =>
    ι ⟨g (decide (k.val < L.length), e ⟨k.val % L.length, Nat.mod_lt _ hn⟩), hL _⟩
  have hF : Function.Injective F := by
    intro k k' h
    have h1 := hg (congrArg Subtype.val (hι h))
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    have h4 : k.val % L.length = k'.val % L.length := congrArg Fin.val (he h3)
    have h5 : (k.val < L.length) ↔ (k'.val < L.length) := by
      simpa using h2
    apply Fin.ext
    rw [split_double k.isLt, split_double k'.isLt, h4]
    by_cases hk : k.val < L.length
    · simp only [hk, h5.mp hk, ↓reduceIte]
    · have hk' : ¬ k'.val < L.length := fun h => hk (h5.mpr h)
      simp only [hk, hk', ↓reduceIte]
  have := SourceStellar.fin_le_of_injective F hF
  omega

/-- **The occurrences of a constellation of bounded support, without repetition.** -/
theorem exists_nodup_occurrences {Φ : RawConstellation signature} {M : Nat}
    (h : Φ.SupportBelow M) : ∃ L : List Φ.Occurrence, (∀ o, o ∈ L) ∧ L.Nodup := by
  refine ⟨(List.range M).filterMap fun i => if hi : (Φ i).isSome then some ⟨i, hi⟩ else none,
    fun o => ?_, nodup_filterMap (fun i i' o hi hi' => ?_) List.nodup_range⟩
  · refine List.mem_filterMap.mpr ⟨o.val, List.mem_range.mpr (h o.val o.property), ?_⟩
    simp [o.property]
  · by_cases h₁ : (Φ i).isSome <;> by_cases h₂ : (Φ i').isSome <;> simp_all
    rw [← hi] at hi'
    exact (congrArg Subtype.val hi').symm

/-- **And of a part of them.** -/
theorem exists_nodup_subtype {Φ : RawConstellation signature} {M : Nat} (h : Φ.SupportBelow M)
    (P : Φ.Occurrence → Prop) : ∃ L : List {o // P o}, (∀ o, o ∈ L) ∧ L.Nodup := by
  classical
  obtain ⟨L, hL, hnd⟩ := exists_nodup_occurrences h
  refine ⟨L.filterMap fun o => if ho : P o then some ⟨o, ho⟩ else none, fun o => ?_,
    nodup_filterMap (fun o o' p hp hp' => ?_) hnd⟩
  · exact List.mem_filterMap.mpr ⟨o.val, hL _, by simp [o.property]⟩
  · by_cases h₁ : P o <;> by_cases h₂ : P o' <;> simp_all
    rw [← hp] at hp'
    exact (congrArg Subtype.val hp').symm

end Counting

/-! ## Members: the stars hold sites, and their rays are located -/

section Members

variable {A : Formula} {w : SequentVertex} {x : RawConstellation signature}

/-- **Every star of an admissible member holds a leaf**, with the members' sign. -/
theorem member_holds (hx : IsAdmissibleArrow [(A, w)] x) (o : x.Occurrence) :
    ∃ π ∈ A.leafRoutes, ∃ p t, PlainTerm t ∧
      x.rayRef o.val p = some (siteRay (!isNegativeRoute A π) (leafAt w π) t) := by
  obtain ⟨ℓ, p, t, h⟩ := placed_holdsSite (List.pairwise_singleton _ _) (List.cons_ne_nil _ _)
    hx.arrow.mem o.property
  rcases member_ray hx h with hp | ⟨π, hπ, t', ht', e⟩
  · exact absurd hp siteRay_not_plain
  · exact ⟨π, hπ, p, t', ht', e ▸ h⟩

theorem member_located (hx : IsAdmissibleArrow [(A, w)] x) (o : x.Occurrence) :
    ∀ v ∈ List.ofFn (x.starAt o).2, LocatedRay (formulaSites A w) v := fun v hv => by
  obtain ⟨p, hp⟩ := (mem_rays_iff o).mp hv
  refine (hx.arrow.mem.1.2 o.val p v hp).mono fun ℓ hℓ => ?_
  rw [placedSites_cons] at hℓ
  rcases hℓ with hℓ | ⟨c, hc, -⟩
  · exact hℓ
  · cases hc

/-- **The ray of a star of an admissible member at a leaf, with the members' sign**, as a ray of the
star. -/
theorem member_mem_rays {o : x.Occurrence} {p : Nat} {v : Term signature}
    (h : x.rayRef o.val p = some v) : v ∈ List.ofFn (x.starAt o).2 :=
  (mem_rays_iff o).mpr ⟨p, h⟩

end Members

/-! ## Relocated copies of the stars -/

section Copies

variable (ρ₁ ρ₂ : SiteRelocation) (x : RawConstellation signature)

/-- **The copy of a star of `x`**, relocated by `ρ₁` (`true`) or `ρ₂` (`false`). -/
noncomputable abbrev copyStar (c : Bool × x.Occurrence) : RawStar signature :=
  (x.starAt c.2).mapRays (if c.1 then ρ₁ else ρ₂).ray

/-- **The two copies** `ρ₁x ⊎ ρ₂x`. -/
noncomputable abbrev copies : RawConstellation signature :=
  (ρ₁.relocate x).disjointUnion (ρ₂.relocate x)

theorem copies_isSome (k : Nat) : ((copies ρ₁ ρ₂ x) k).isSome = (x (k / 2)).isSome := by
  simp only [copies, RawConstellation.disjointUnion, SiteRelocation.relocate,
    RawConstellation.mapRays]
  split <;> simp

/-- **The occurrences of the two copies.** -/
noncomputable def copyOccurrences : IndexBijection (copies ρ₁ ρ₂ x).Occurrence (Bool × x.Occurrence) where
  forward y := (decide (y.val % 2 = 0), ⟨y.val / 2, (copies_isSome ρ₁ ρ₂ x y.val).symm.trans y.property⟩)
  backward c := ⟨2 * c.2.val + (if c.1 then 0 else 1), by
    rw [copies_isSome]
    have : (2 * c.2.val + (if c.1 then 0 else 1)) / 2 = c.2.val := by split <;> omega
    rw [this]
    exact c.2.property⟩
  leftInv y := by
    apply Subtype.ext
    show 2 * (y.val / 2) + (if decide (y.val % 2 = 0) = true then 0 else 1) = y.val
    by_cases h : y.val % 2 = 0 <;> simp [h] <;> omega
  rightInv c := by
    obtain ⟨s, o⟩ := c
    refine Prod.ext ?_ (Subtype.ext ?_)
    · cases s
      · show decide ((2 * o.val + 1) % 2 = 0) = false
        simp only [decide_eq_false_iff_not]; omega
      · show decide ((2 * o.val + 0) % 2 = 0) = true
        simp only [decide_eq_true_eq]; omega
    · cases s
      · show (2 * o.val + 1) / 2 = o.val; omega
      · show (2 * o.val + 0) / 2 = o.val; omega

theorem copies_starAt (y : (copies ρ₁ ρ₂ x).Occurrence) :
    (copies ρ₁ ρ₂ x).starAt y = copyStar ρ₁ ρ₂ x ((copyOccurrences ρ₁ ρ₂ x).forward y) := by
  have h1 : some ((copies ρ₁ ρ₂ x).starAt y) = (copies ρ₁ ρ₂ x) y.val := Option.some_get _
  have h3 : x (y.val / 2) = some (x.starAt ⟨y.val / 2, (copies_isSome ρ₁ ρ₂ x y.val).symm.trans
      y.property⟩) := (Option.some_get _).symm
  have h2 : (copies ρ₁ ρ₂ x) y.val = (x (y.val / 2)).map
      (RawStar.mapRays (if decide (y.val % 2 = 0) then ρ₁ else ρ₂).ray) := by
    simp only [copies, RawConstellation.disjointUnion, SiteRelocation.relocate,
      RawConstellation.mapRays]
    by_cases h : y.val % 2 = 0 <;> simp [h]
  rw [h2, h3] at h1
  exact Option.some.inj h1

/-- **`~E` with the two copies matches the classes with the copies**, one to one. -/
theorem exists_copyMatching (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) {U : RawConstellation signature}
    (h : ErasedEquivalent (frozenExecution hMGU L U) (copies ρ₁ ρ₂ x)) :
    ∃ β : IndexBijection (Cls U) (Bool × x.Occurrence),
      ∀ c, EStar (frozenEntry hMGU L c) (copyStar ρ₁ ρ₂ x (β.forward c)) := by
  obtain ⟨b₀, hb₀⟩ := erasedEquivalent_iff_stars.mp h
  refine ⟨((frozenClasses hMGU L U).symm.trans b₀).trans (copyOccurrences ρ₁ ρ₂ x), fun c => ?_⟩
  have h₁ := frozenExecution_starAt hMGU L U ((frozenClasses hMGU L U).backward c)
  rw [(frozenClasses hMGU L U).rightInv] at h₁
  have h₂ := hb₀ ((frozenClasses hMGU L U).backward c)
  rw [copies_starAt] at h₂
  exact h₁.symm.trans h₂

end Copies

/-! ## Common stars and twins -/

section Twins

variable {A : Formula} {w : SequentVertex} {a b : RawConstellation signature}

/-- **A star of `a` is common** when a star of `b` is `~E` to it. -/
def Common (a b : RawConstellation signature) (o : a.Occurrence) : Prop :=
  ∃ o' : b.Occurrence, EStar (a.starAt o) (b.starAt o')

/-- **One star of `b` is `~E` to at most one star of `a`.** -/
theorem twin_unique (ha : IsAdmissibleArrow [(A, w)] a) {o₁ o₂ : a.Occurrence}
    {o' : b.Occurrence} (h₁ : EStar (a.starAt o₁) (b.starAt o'))
    (h₂ : EStar (a.starAt o₂) (b.starAt o')) : o₁ = o₂ := by
  obtain ⟨π, hπ, p, t, -, hr⟩ := member_holds ha o₁
  obtain ⟨t', ht'⟩ := h₁.signedSite (member_mem_rays hr)
  obtain ⟨t'', ht''⟩ := h₂.symm.signedSite ht'
  obtain ⟨p'', hp''⟩ := (mem_rays_iff o₂).mp ht''
  exact Subtype.ext (congrArg Prod.fst (member_ray_unique ha hπ hr hp''))

/-- **The payload of a member's ray is plain.** -/
theorem member_payload (ha : IsAdmissibleArrow [(A, w)] a) {i p : Nat} {b' : Bool}
    {ℓ : StableSite} {t : Term signature} (h : a.rayRef i p = some (siteRay b' ℓ t)) :
    PlainTerm t := by
  rcases member_ray ha h with hp | ⟨π, -, t', ht', e⟩
  · exact absurd hp siteRay_not_plain
  · rw [(siteRay_inj e).2.2]; exact ht'

/-- **Twins everywhere give `a ~E b`**: the twin map is a bijection of the stars. -/
theorem erasedEquivalent_of_allCommon (ha : IsAdmissibleArrow [(A, w)] a)
    (hb : IsAdmissibleArrow [(A, w)] b) (h : ∀ o, Common a b o) : ErasedEquivalent a b := by
  classical
  let tw : a.Occurrence → b.Occurrence := fun o => Classical.choose (h o)
  have htw : ∀ o, EStar (a.starAt o) (b.starAt (tw o)) := fun o => Classical.choose_spec (h o)
  have hinj : ∀ o₁ o₂, tw o₁ = tw o₂ → o₁ = o₂ := fun o₁ o₂ e =>
    twin_unique ha (htw o₁) (e ▸ htw o₂)
  have hsurj : ∀ o', ∃ o, tw o = o' := fun o' => by
    obtain ⟨π, hπ, p, t, -, hr⟩ := member_holds hb o'
    obtain ⟨i₀, p₀, t₀, hp₀⟩ := member_covers ha hπ
    let o : a.Occurrence := ⟨i₀, by
      have := RawConstellation.isSome_of_rayRef hp₀
      exact this⟩
    obtain ⟨t', ht'⟩ := (htw o).signedSite (member_mem_rays (o := o) hp₀)
    obtain ⟨p', hp'⟩ := (mem_rays_iff (tw o)).mp ht'
    exact ⟨o, Subtype.ext (congrArg Prod.fst (member_ray_unique hb hπ hp' hr))⟩
  refine erasedEquivalent_iff_stars.mpr ⟨⟨tw, fun o' => Classical.choose (hsurj o'),
    fun o => hinj _ _ (Classical.choose_spec (hsurj (tw o))),
    fun o' => Classical.choose_spec (hsurj o')⟩, htw⟩

end Twins

/-! ## Rigid classes -/

section Rigid

variable {A : Formula} {w w' : SequentVertex} {Δ : Placement} {d a b : RawConstellation signature}

theorem EStar.of_eq {s s' : RawStar signature} (h : s = s') : EStar s s' := by
  rw [h]
  exact EStar.refl _

theorem starAt_eq_of {Φ Ψ : RawConstellation signature} (o : Φ.Occurrence) (o' : Ψ.Occurrence)
    (h : Φ o.val = Ψ o'.val) : Φ.starAt o = Ψ.starAt o' := by
  have h1 : some (Φ.starAt o) = Φ o.val := Option.some_get _
  have h2 : some (Ψ.starAt o') = Ψ o'.val := Option.some_get _
  exact Option.some.inj (h1.trans (h.trans h2.symm))

theorem compose_off (K : RawConstellation signature) {j : Nat} (h : j % 4 ≠ 0) :
    compose b K d j = compose a K d j := by
  rcases index_cases j with ⟨i, rfl⟩ | ⟨k, rfl⟩ | ⟨m, rfl⟩
  · exact absurd (by show 2 * (2 * i) % 4 = 0; omega) h
  · rw [compose_iK, compose_iK]
  · rw [compose_iD, compose_iD]

theorem rayRef_off (K : RawConstellation signature) {j : Nat} (h : j % 4 ≠ 0) (p : Nat) :
    (compose b K d).rayRef j p = (compose a K d).rayRef j p := by
  unfold RawConstellation.rayRef
  rw [compose_off K h]

/-- **A class is rigid** when every star of `a` at which it has a vertex is common. -/
def Rigid (a b : RawConstellation signature) {U : RawConstellation signature} (c : Cls U) : Prop :=
  ∀ (i : Nat) (hi : (a i).isSome), c.HasVertexAt (iA i) → Common a b ⟨i, hi⟩

/-- **A rigid class of `U_a` has a class of `U_b` with a `~E` frozen entry.** -/
theorem rigid_transfer (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d)
    (ha : IsAdmissibleArrow [(A, w)] a) (hb : IsAdmissibleArrow [(A, w)] b)
    {N : Nat} (hNa : (compose a (wiring A w w') d).SupportBelow N)
    (honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable)
    (hfa : (compose a (wiring A w w') d).FiniteClasses selectStable)
    (c : Cls (compose a (wiring A w w') d)) (hrigid : Rigid a b c) :
    ∃ c' : Cls (compose b (wiring A w w') d),
      EStar (frozenEntry hMGU L c) (frozenEntry hMGU L c') := by
  classical
  -- a vertex of the class, and the stars of its component (CL)
  obtain ⟨o₀, ho₀⟩ : ∃ o, c.HasVertexAt o :=
    ⟨_, presentedDiagramOver c.onRaw, c.onRaw_class, ⟨0, c.onRaw.connected.1⟩, rfl⟩
  obtain ⟨-, hstars, -, -⟩ :=
    SourceStellar.R00Obstructions.classLinearity_atMostOnePartner hNa honea hfa c ho₀
  let V := (compose a (wiring A w w') d).component selectStable N o₀
  have hV : ∀ j, c.HasVertexAt j ↔ j ∈ V := hstars
  have hVS : ∀ j ∈ V, ((compose a (wiring A w w') d) j).isSome := fun j hj =>
    (RawConstellation.mem_component.mp hj).2.1
  have hVc : LinkClosed (compose a (wiring A w w') d) V := fun {i j} hi hl => by
    obtain ⟨-, -, hreach⟩ := RawConstellation.mem_component.mp hi
    obtain ⟨r, s, hrs⟩ := hl
    have hjS : ((compose a (wiring A w w') d) j).isSome := s.occurrence.property
    exact RawConstellation.mem_component.mpr ⟨hNa j hjS, hjS, .tail hreach ⟨r, s, hrs⟩⟩
  -- the twins of the stars of `a` in `V`
  have hcommon : ∀ i (hi : (a i).isSome), iA i ∈ V → Common a b ⟨i, hi⟩ :=
    fun i hi h => hrigid i hi ((hV _).mpr h)
  let tw : Nat → Nat := fun i =>
    if h : ∃ hi : (a i).isSome, Common a b ⟨i, hi⟩ then (Classical.choose h.choose_spec).val else i
  have htw : ∀ i (hi : (a i).isSome), Common a b ⟨i, hi⟩ →
      ∃ hb' : (b (tw i)).isSome, EStar (a.starAt ⟨i, hi⟩) (b.starAt ⟨tw i, hb'⟩) := by
    intro i hi hc
    have h : ∃ hi : (a i).isSome, Common a b ⟨i, hi⟩ := ⟨hi, hc⟩
    have e : tw i = (Classical.choose h.choose_spec).val := by simp only [tw, h, ↓reduceDIte]
    refine ⟨e ▸ (Classical.choose h.choose_spec).property, ?_⟩
    have := Classical.choose_spec h.choose_spec
    have e1 : (⟨tw i, e ▸ (Classical.choose h.choose_spec).property⟩ : b.Occurrence) =
        Classical.choose h.choose_spec := Subtype.ext e
    rw [e1]
    exact this
  have haV : ∀ i, iA i ∈ V → (a i).isSome := fun i h => by
    have := hVS _ h
    rwa [compose_iA] at this
  let φ : Nat → Nat := fun j => if j % 4 = 0 then iA (tw (j / 4)) else j
  have hφA : ∀ i, φ (iA i) = iA (tw i) := fun i => by
    show (if 2 * (2 * i) % 4 = 0 then iA (tw (2 * (2 * i) / 4)) else 2 * (2 * i)) = _
    simp only [show 2 * (2 * i) % 4 = 0 by omega, ↓reduceIte, show 2 * (2 * i) / 4 = i by omega]
  have hφo : ∀ j, j % 4 ≠ 0 → φ j = j := fun j h => by
    show (if j % 4 = 0 then iA (tw (j / 4)) else j) = j
    simp only [h, ↓reduceIte]
  let V' := V.map φ
  -- `φ` is injective on `V`
  have hφinj : ∀ j₁ ∈ V, ∀ j₂ ∈ V, φ j₁ = φ j₂ → j₁ = j₂ := by
    intro j₁ h₁ j₂ h₂ e
    by_cases e₁ : j₁ % 4 = 0 <;> by_cases e₂ : j₂ % 4 = 0
    · obtain ⟨i₁, rfl⟩ : ∃ i, j₁ = iA i := ⟨j₁ / 4, by show j₁ = 2 * (2 * (j₁ / 4)); omega⟩
      obtain ⟨i₂, rfl⟩ : ∃ i, j₂ = iA i := ⟨j₂ / 4, by show j₂ = 2 * (2 * (j₂ / 4)); omega⟩
      rw [hφA, hφA] at e
      have e' : tw i₁ = tw i₂ := by
        have : 2 * (2 * tw i₁) = 2 * (2 * tw i₂) := e
        omega
      obtain ⟨hb₁, t₁⟩ := htw i₁ (haV i₁ h₁) (hcommon i₁ (haV i₁ h₁) h₁)
      obtain ⟨hb₂, t₂⟩ := htw i₂ (haV i₂ h₂) (hcommon i₂ (haV i₂ h₂) h₂)
      have hb₂' : (b (tw i₁)).isSome := e' ▸ hb₂
      have t₂' : EStar (a.starAt ⟨i₂, haV i₂ h₂⟩) (b.starAt ⟨tw i₁, hb₂'⟩) := by
        have e2 : (⟨tw i₁, hb₂'⟩ : b.Occurrence) = ⟨tw i₂, hb₂⟩ := Subtype.ext e'
        rw [e2]
        exact t₂
      have := twin_unique ha t₁ t₂'
      exact congrArg (fun i => iA i) (congrArg Subtype.val this)
    · obtain ⟨i₁, rfl⟩ : ∃ i, j₁ = iA i := ⟨j₁ / 4, by show j₁ = 2 * (2 * (j₁ / 4)); omega⟩
      rw [hφA, hφo j₂ e₂] at e
      exact absurd (e ▸ (by show 2 * (2 * tw i₁) % 4 = 0; omega)) e₂
    · obtain ⟨i₂, rfl⟩ : ∃ i, j₂ = iA i := ⟨j₂ / 4, by show j₂ = 2 * (2 * (j₂ / 4)); omega⟩
      rw [hφo j₁ e₁, hφA] at e
      exact absurd (e.symm ▸ (by show 2 * (2 * tw i₂) % 4 = 0; omega)) e₁
    · rwa [hφo j₁ e₁, hφo j₂ e₂] at e
  -- the image of a star of `V` is a star of `U_b`
  have hφS : ∀ j ∈ V, ((compose b (wiring A w w') d) (φ j)).isSome ∧
      ((compose b (wiring A w w') d).restrict V' (φ j)) = (compose b (wiring A w w') d) (φ j) := by
    intro j hj
    refine ⟨?_, RawConstellation.restrict_of_mem (List.mem_map_of_mem hj)⟩
    by_cases e : j % 4 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, j = iA i := ⟨j / 4, by show j = 2 * (2 * (j / 4)); omega⟩
      rw [hφA, compose_iA]
      exact (htw i (haV i hj) (hcommon i (haV i hj) hj)).1
    · rw [hφo j e, compose_off _ e]
      exact hVS j hj
  have hresA : ∀ j ∈ V, ((compose a (wiring A w w') d).restrict V j) =
      (compose a (wiring A w w') d) j := fun j hj => RawConstellation.restrict_of_mem hj
  have hmemV : ∀ j, ((compose a (wiring A w w') d).restrict V j).isSome → j ∈ V := fun j h =>
    Classical.byContradiction fun hn => by simp [RawConstellation.restrict, hn] at h
  have hmemV' : ∀ j, ((compose b (wiring A w w') d).restrict V' j).isSome → j ∈ V' := fun j h =>
    Classical.byContradiction fun hn => by simp [RawConstellation.restrict, hn] at h
  -- claim 1: the two parts are `~E`
  have claim1 : ErasedEquivalent ((compose a (wiring A w w') d).restrict V)
      ((compose b (wiring A w w') d).restrict V') := by
    let fw : ((compose a (wiring A w w') d).restrict V).Occurrence →
        ((compose b (wiring A w w') d).restrict V').Occurrence := fun o =>
      ⟨φ o.val, by
        rw [(hφS o.val (hmemV _ o.property)).2]
        exact (hφS o.val (hmemV _ o.property)).1⟩
    have hpre : ∀ o' : ((compose b (wiring A w w') d).restrict V').Occurrence,
        ∃ j, j ∈ V ∧ φ j = o'.val := fun o' => List.mem_map.mp (hmemV' _ o'.property)
    let bw : ((compose b (wiring A w w') d).restrict V').Occurrence →
        ((compose a (wiring A w w') d).restrict V).Occurrence := fun o' =>
      ⟨Classical.choose (hpre o'), by
        rw [hresA _ (Classical.choose_spec (hpre o')).1]
        exact hVS _ (Classical.choose_spec (hpre o')).1⟩
    refine erasedEquivalent_iff_stars.mpr ⟨⟨fw, bw, fun o => ?_, fun o' => ?_⟩, fun o => ?_⟩
    · apply Subtype.ext
      exact hφinj _ (Classical.choose_spec (hpre (fw o))).1 _ (hmemV _ o.property)
        (Classical.choose_spec (hpre (fw o))).2
    · exact Subtype.ext (Classical.choose_spec (hpre o')).2
    · have hj := hmemV _ o.property
      by_cases e : o.val % 4 = 0
      · obtain ⟨i, hi⟩ : ∃ i, o.val = iA i := ⟨o.val / 4, by show o.val = 2 * (2 * (o.val / 4)); omega⟩
        have hai := haV i (hi ▸ hj)
        obtain ⟨hb', htwin⟩ := htw i hai (hcommon i hai (hi ▸ hj))
        rw [starAt_eq_of o ⟨i, hai⟩ (by rw [hresA _ hj, hi, compose_iA]),
          starAt_eq_of (fw o) ⟨tw i, hb'⟩ (by
            show ((compose b (wiring A w w') d).restrict V') (φ o.val) = b (tw i)
            rw [(hφS o.val hj).2, hi, hφA, compose_iA])]
        exact htwin
      · rw [starAt_eq_of o (fw o) (by
          show _ = ((compose b (wiring A w w') d).restrict V') (φ o.val)
          rw [(hφS o.val hj).2, hφo _ e, compose_off _ e, hresA _ hj])]
        exact EStar.refl _
  -- claim 2: the image is closed under the links of `U_b`
  have claim2 : LinkClosed (compose b (wiring A w w') d) V' := by
    intro j' k hj' hl
    obtain ⟨j, hjV, rfl⟩ := List.mem_map.mp hj'
    obtain ⟨r, s, hrs⟩ := hl
    have hr := r.rayRef_eq
    have hs := s.rayRef_eq
    generalize r.index.val = p at hr
    generalize r.value = u at hr hrs
    generalize s.index.val = q at hs
    generalize s.value = v at hs hrs
    by_cases e : j % 4 = 0
    · obtain ⟨i, rfl⟩ : ∃ i, j = iA i := ⟨j / 4, by show j = 2 * (2 * (j / 4)); omega⟩
      rw [hφA, rayRef_iA] at hr
      obtain ⟨π, hπ, k₀, t, rfl, rfl, -, rfl, rfl⟩ := member_partner hap hd hb hr hs hrs
      have hai := haV i hjV
      obtain ⟨hb', htwin⟩ := htw i hai (hcommon i hai hjV)
      obtain ⟨t₀, ht₀⟩ := htwin.symm.signedSite ((mem_rays_iff ⟨tw i, hb'⟩).mpr ⟨p, hr⟩)
      obtain ⟨p₀, hp₀⟩ := (mem_rays_iff ⟨i, hai⟩).mp ht₀
      have hdual := member_dual_wire (A := A) (w := w) (π := π) (member_payload ha hp₀)
      rw [rayRef_iK] at hs
      obtain ⟨r₀, -, hr₀⟩ := RawConstellation.exists_ray_of_rayRef
        (by rw [rayRef_iA]; exact hp₀ : (compose a (wiring A w w') d).rayRef (iA i) p₀ = _)
      obtain ⟨s₀, -, hs₀⟩ := RawConstellation.exists_ray_of_rayRef
        (by rw [rayRef_iK]; exact hs : (compose a (wiring A w w') d).rayRef (iK k₀) 0 = _)
      have hk := hVc hjV ⟨r₀, s₀, by rw [hr₀, hs₀]; exact hdual⟩
      exact List.mem_map.mpr ⟨iK k₀, hk, hφo _ (by show 2 * (2 * k₀ + 1) % 4 ≠ 0; omega)⟩
    · rw [hφo j e] at hr
      by_cases ek : k % 4 = 0
      · obtain ⟨m, rfl⟩ : ∃ m, k = iA m := ⟨k / 4, by show k = 2 * (2 * (k / 4)); omega⟩
        rw [rayRef_iA] at hs
        obtain ⟨π, hπ, k₀, t, rfl, -, -, rfl, rfl⟩ := member_partner hap hd hb hs hr hrs.symm
        obtain ⟨i₀, p₀, t₀, hp₀⟩ := member_covers ha hπ
        have hdual := member_dual_wire (A := A) (w := w) (π := π) (member_payload ha hp₀)
        rw [rayRef_off _ e] at hr
        obtain ⟨r₀, -, hr₀⟩ := RawConstellation.exists_ray_of_rayRef hr
        obtain ⟨s₀, -, hs₀⟩ := RawConstellation.exists_ray_of_rayRef
          (by rw [rayRef_iA]; exact hp₀ : (compose a (wiring A w w') d).rayRef (iA i₀) p₀ = _)
        have hi₀V := hVc hjV ⟨r₀, s₀, by rw [hr₀, hs₀]; exact hdual.symm⟩
        have hai₀ := haV i₀ hi₀V
        obtain ⟨hb', htwin⟩ := htw i₀ hai₀ (hcommon i₀ hai₀ hi₀V)
        obtain ⟨t', ht'⟩ := htwin.signedSite ((mem_rays_iff ⟨i₀, hai₀⟩).mpr ⟨p₀, hp₀⟩)
        obtain ⟨p', hp'⟩ := (mem_rays_iff ⟨tw i₀, hb'⟩).mp ht'
        have hm : tw i₀ = m := congrArg Prod.fst (member_ray_unique hb hπ hp' hs)
        exact List.mem_map.mpr ⟨iA i₀, hi₀V, by rw [hφA, hm]⟩
      · rw [rayRef_off _ e] at hr
        rw [rayRef_off _ ek] at hs
        obtain ⟨r₀, -, hr₀⟩ := RawConstellation.exists_ray_of_rayRef hr
        obtain ⟨s₀, -, hs₀⟩ := RawConstellation.exists_ray_of_rayRef hs
        have hk := hVc hjV ⟨r₀, s₀, by rw [hr₀, hs₀]; exact hrs⟩
        exact List.mem_map.mpr ⟨k, hk, hφo k ek⟩
  -- the classes: `c`, in the part, across to the part of `U_b`, and back to `U_b`
  obtain ⟨c₁, hc₁⟩ := exists_class_restrict hMGU hNa hVc c ho₀ ((hV o₀).mp ho₀)
  obtain ⟨β₁, hβ₁⟩ := erasedEquivalent_iff_stars.mp (erasedEquivalent_frozenExecution hMGU L claim1)
  let o₁ := (frozenClasses hMGU L ((compose a (wiring A w w') d).restrict V)).backward c₁
  obtain ⟨c', hc'⟩ := exists_class_unrestrict hMGU claim2
    ((frozenClasses hMGU L ((compose b (wiring A w w') d).restrict V')).forward (β₁.forward o₁))
  refine ⟨c', ?_⟩
  have h₁ := frozenExecution_starAt hMGU L _ o₁
  rw [(frozenClasses hMGU L _).rightInv] at h₁
  have h₂ := frozenExecution_starAt hMGU L _ (β₁.forward o₁)
  exact (EStar.of_eq (frozenEntry_eq hMGU L hc₁.symm)).trans
    (((h₁.symm.trans (hβ₁ o₁)).trans h₂).trans (EStar.of_eq (frozenEntry_eq hMGU L hc').symm))

end Rigid

/-! ## The core of N2 -/

section Core

variable {A : Formula} {w w' v₁ v₂ : SequentVertex} {Δ : Placement}
  {d a b : RawConstellation signature} {ρ₁ ρ₂ : SiteRelocation}

/-- **The copies of the two relocations are at apart sites.** -/
theorem relocations_apart (hρ₁ : MovesPlacement ρ₁ [(A, w)] [(A, v₁)])
    (hρ₂ : MovesPlacement ρ₂ [(A, w)] [(A, v₂)]) (hv : MLL.Apart (Below v₁) (Below v₂)) :
    ∀ ℓ ℓ', formulaSites A w ℓ → formulaSites A w ℓ' → ρ₁.map ℓ ≠ ρ₂.map ℓ' := by
  intro ℓ ℓ' hℓ hℓ' e
  have h₁ : placedSites [(A, v₁)] (ρ₁.map ℓ) := by
    rw [← hρ₁.imageSites]
    exact ⟨ℓ, by rw [placedSites_cons]; exact .inl hℓ, rfl⟩
  have h₂ : placedSites [(A, v₂)] (ρ₂.map ℓ') := by
    rw [← hρ₂.imageSites]
    exact ⟨ℓ', by rw [placedSites_cons]; exact .inl hℓ', rfl⟩
  rw [placedSites_cons] at h₁ h₂
  rcases h₁ with h₁ | ⟨c, hc, -⟩
  · rcases h₂ with h₂ | ⟨c, hc, -⟩
    · exact hv _ (formulaSites_below A v₁ h₁) (e ▸ formulaSites_below A v₂ h₂)
    · cases hc
  · cases hc

/-- **A rigid class is matched to a copy of a common star.** -/
theorem rigid_common (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (L : StableSite → Prop) (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d)
    (ha : IsAdmissibleArrow [(A, w)] a) (hb : IsAdmissibleArrow [(A, w)] b)
    (hapart : ∀ ℓ ℓ', formulaSites A w ℓ → formulaSites A w ℓ' → ρ₁.map ℓ ≠ ρ₂.map ℓ')
    {N : Nat} (hNa : (compose a (wiring A w w') d).SupportBelow N)
    (honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable)
    (hfa : (compose a (wiring A w w') d).FiniteClasses selectStable)
    (βa : IndexBijection (Cls (compose a (wiring A w w') d)) (Bool × a.Occurrence))
    (hβa : ∀ c, EStar (frozenEntry hMGU L c) (copyStar ρ₁ ρ₂ a (βa.forward c)))
    (βb : IndexBijection (Cls (compose b (wiring A w w') d)) (Bool × b.Occurrence))
    (hβb : ∀ c, EStar (frozenEntry hMGU L c) (copyStar ρ₁ ρ₂ b (βb.forward c)))
    (c : Cls (compose a (wiring A w w') d)) (hrigid : Rigid a b c) :
    Common a b (βa.forward c).2 := by
  obtain ⟨c', hc'⟩ := rigid_transfer hMGU L hap hd ha hb hNa honea hfa c hrigid
  have h := ((hβa c).symm.trans hc').trans (hβb c')
  generalize βa.forward c = x at h ⊢
  generalize βb.forward c' = y at h
  obtain ⟨s, o⟩ := x
  obtain ⟨s', o'⟩ := y
  obtain ⟨π, -, p, t, -, hr⟩ := member_holds ha o
  have hsite : ∃ b' ℓ t', siteRay b' ℓ t' ∈ List.ofFn (a.starAt o).2 :=
    ⟨_, _, _, member_mem_rays hr⟩
  cases s <;> cases s'
  · exact ⟨o', EStar.of_relocate (member_located ha o) (member_located hb o') h⟩
  · exact (EStar.relocate_ne (member_located ha o) (member_located hb o') hsite
      (fun ℓ ℓ' hℓ hℓ' e => hapart ℓ' ℓ hℓ' hℓ e.symm) h).elim
  · exact (EStar.relocate_ne (member_located ha o) (member_located hb o') hsite hapart h).elim
  · exact ⟨o', EStar.of_relocate (member_located ha o) (member_located hb o') h⟩

/-- **The core of Theorem N2.** Two admissible members `a` and `b` of `⊢ A` at `w`, duplicated
separately by `d`, are `~E` when `U_a` has at most one partner and bounded support. Nothing is asked
of `U_b`: CL is used in `U_a` only, and the twin image of a rigid component is closed under the
links of `U_b` by the structure of the members and the wiring (`rigid_transfer`). -/
theorem n2_core (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hap : PlacedApart ((A, w) :: (A, w') :: Δ))
    (hd : Located (placedSites ((A.dual, w') :: Δ)) d)
    (hρ₁ : MovesPlacement ρ₁ [(A, w)] [(A, v₁)]) (hρ₂ : MovesPlacement ρ₂ [(A, w)] [(A, v₂)])
    (hv : MLL.Apart (Below v₁) (Below v₂))
    (ha : IsAdmissibleArrow [(A, w)] a) (hb : IsAdmissibleArrow [(A, w)] b)
    {N : Nat} (hNa : (compose a (wiring A w w') d).SupportBelow N)
    (honea : (compose a (wiring A w w') d).AtMostOnePartner selectStable)
    (hda : DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d a)
    (hdb : DuplicatesSeparately hMGU A w w' ρ₁ ρ₂ d b) : ErasedEquivalent a b := by
  classical
  let L := sitesUnion (formulaSites A w) (formulaSites A w')
  have hfa := finiteClasses_of_duplicatesSeparately hMGU ha hda
  obtain ⟨βa, hβa⟩ := exists_copyMatching ρ₁ ρ₂ a hMGU L hda
  obtain ⟨βb, hβb⟩ := exists_copyMatching ρ₁ ρ₂ b hMGU L hdb
  have hapart := relocations_apart hρ₁ hρ₂ hv
  refine erasedEquivalent_of_allCommon ha hb fun o₀ => Classical.byContradiction fun hno₀ => ?_
  -- the stars that are not common, and two of their copies in each class that is not rigid
  let X := {o : a.Occurrence // ¬ Common a b o}
  have hnr : ∀ (s : Bool) (x : X), ¬ Rigid a b (βa.backward (s, x.val)) := fun s x hr => by
    have := rigid_common hMGU L hap hd ha hb hapart hNa honea hfa βa hβa βb hβb _ hr
    rw [βa.rightInv] at this
    exact x.property this
  have hpick : ∀ (s : Bool) (x : X), ∃ i, ∃ hi : (a i).isSome,
      (βa.backward (s, x.val)).HasVertexAt (iA i) ∧ ¬ Common a b ⟨i, hi⟩ := fun s x =>
    Classical.byContradiction fun hn => hnr s x fun i hi hv' =>
      Classical.byContradiction fun hc => hn ⟨i, hi, hv', hc⟩
  let g : Bool × X → X := fun sx =>
    ⟨⟨Classical.choose (hpick sx.1 sx.2), (Classical.choose_spec (hpick sx.1 sx.2)).choose⟩,
      (Classical.choose_spec (hpick sx.1 sx.2)).choose_spec.2⟩
  have hg : Function.Injective g := by
    intro sx sx' e
    have e' : Classical.choose (hpick sx.1 sx.2) = Classical.choose (hpick sx'.1 sx'.2) :=
      congrArg (fun z : X => z.val.val) e
    have h₁ := (Classical.choose_spec (hpick sx.1 sx.2)).choose_spec.1
    have h₂ := (Classical.choose_spec (hpick sx'.1 sx'.2)).choose_spec.1
    rw [e'] at h₁
    have hc := SourceStellar.R00Obstructions.unique_class_at hNa honea hfa h₂ h₁
    have := congrArg βa.forward hc
    rw [βa.rightInv, βa.rightInv] at this
    obtain ⟨s, x⟩ := sx
    obtain ⟨s', x'⟩ := sx'
    obtain ⟨hs, hx⟩ := Prod.mk.inj this
    exact Prod.ext hs (Subtype.ext hx)
  obtain ⟨M, hM⟩ := ha.arrow.mem.1.1.1
  obtain ⟨Lx, hLx, hnd⟩ := exists_nodup_subtype hM fun o => ¬ Common a b o
  exact false_of_injective_double hLx hnd hg ⟨o₀, hno₀⟩

end Core

/-! ## Theorem N2, the general form -/

section General

theorem supportBelow_disjointUnion {Φ Ψ : RawConstellation signature} {N M : Nat}
    (hΦ : Φ.SupportBelow N) (hΨ : Ψ.SupportBelow M) :
    (Φ.disjointUnion Ψ).SupportBelow (2 * (N + M) + 1) := by
  intro k hk
  unfold RawConstellation.disjointUnion at hk
  split at hk
  · have := hΦ _ hk
    omega
  · have := hΨ _ hk
    omega

theorem supportBelow_wiring (A : Formula) (w w' : SequentVertex) :
    (wiring A w w').SupportBelow (cutWirePairs A w w').length := by
  intro k hk
  have h : ((cutWirePairs A w w').map pairStar)[k]?.isSome = true := hk
  rw [List.getElem?_map] at h
  cases e : (cutWirePairs A w w')[k]? with
  | none => rw [e] at h; cases h
  | some x => exact (List.getElem?_eq_some_iff.mp e).1

/-- **The union has bounded support** when `d` has. -/
theorem supportBelow_compose {A : Formula} {w w' : SequentVertex} {a d : RawConstellation signature}
    (ha : IsAdmissibleArrow [(A, w)] a) {M : Nat} (hd : d.SupportBelow M) :
    ∃ N, (compose a (wiring A w w') d).SupportBelow N := by
  obtain ⟨Ma, hMa⟩ := ha.arrow.mem.1.1.1
  exact ⟨_, supportBelow_disjointUnion (supportBelow_disjointUnion hMa (supportBelow_wiring A w w'))
    hd⟩

/-- **Theorem N2, the general form as N states it**, proved: at most one partner in `U_a` and
bounded support of `d` are enough. -/
theorem theoremN2GeneralOneUnion : TheoremN2GeneralOneUnion := by
  intro hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd hdS hρ₁ hρ₂ hv a b ha hb honea hda hdb
  obtain ⟨M, hM⟩ := hdS
  obtain ⟨N, hN⟩ := supportBelow_compose (w' := w') ha hM
  exact n2_core hMGU hap hd hρ₁ hρ₂ hv ha hb hN honea hda hdb

/-- **Theorem N2, the general form**, proved: the hypothesis on `U_b` is not used. -/
theorem theoremN2General : TheoremN2General := by
  intro hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd hdS hρ₁ hρ₂ hv a b ha hb honea _ hda hdb
  exact theoremN2GeneralOneUnion hMGU A w w' v₁ v₂ Δ d ρ₁ ρ₂ hap hd hdS hρ₁ hρ₂ hv a b ha hb honea
    hda hdb

end General

end TranscendentalSyntax.MLL.R00Obstructions
