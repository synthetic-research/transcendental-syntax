import Experiments.CaseTyped.ArrowRelations

/-!
# R_c⁺: constellations with one input and several outputs, and their joint relations (D1-d)

(Header to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## The shape and the joint relation -/

/-- **The shape of a constellation with one input `i` and the outputs `os`** (support; ledger
S0.sequent; DT report §1.8, l. 270, the composites' stars `[+i(π_k), −o₀(t_k), −o₁(t_k)]`): every
site ray is a `+` ray at `i` or a `−` ray at a site of `os`, every star holds one of each, and no
star holds two rays of one sign at one site. Its other rays are pads. `ArrowShape i o` is the shape
with the one output `o` (`ArrowShape.jointShape`). -/
structure JointShape (i : StableSite) (os : List StableSite) (Φ : RawConstellation signature) :
    Prop where
  /-- The site rays: `+` at the input, `−` at an output. -/
  sign : ∀ {k p : Nat} {c : Bool} {ℓ : StableSite} {u : Term signature},
    Φ.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) → (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ ∈ os)
  /-- An input ray in every star. -/
  input : ∀ k, Occurs Φ k → ∃ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π)
  /-- A ray at every output in every star. -/
  output : ∀ k, Occurs Φ k → ∀ o ∈ os, ∃ p t,
    Φ.rayRef k p = some (LocalisedStellar.siteRay false o t)
  /-- One ray of each signed site in each star. -/
  uniq : ∀ {k p p' : Nat} {c : Bool} {ℓ : StableSite} {u u' : Term signature},
    Φ.rayRef k p = some (LocalisedStellar.siteRay c ℓ u) →
    Φ.rayRef k p' = some (LocalisedStellar.siteRay c ℓ u') → p = p'

/-- **A single-leaf arrow has the shape with one output** (support; ledger S0.sequent). -/
theorem ArrowShape.jointShape {i o : StableSite} {f : RawConstellation signature}
    (hf : ArrowShape i o f) : JointShape i [o] f where
  sign h := (hf.sign h).imp id fun ⟨hc, hℓ⟩ => ⟨hc, List.mem_singleton.mpr hℓ⟩
  input := hf.input
  output k hk o' ho' := by
    rw [List.mem_singleton] at ho'
    subst ho'
    exact hf.output k hk
  uniq := hf.uniq

variable (S) in
/-- **A sorted closed instance of a star at its signed sites** (support; ledger S0.sequent): a sort
context typing the star, and a closed sorted substitution sending its input payload to `v 0` and
its payload at the `n`-th output to `v (n + 1)`. -/
def StarJointRel (L : Location S) (i : StableSite) (os : List StableSite) (s : RawStar signature)
    (v : Nat → Term signature) : Prop :=
  ∃ Γ : SortCtx S, (∀ j, RayTyped S L Γ (s.2 j)) ∧ ∃ σ, ClosedSorted S Γ σ ∧
    (∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst σ π = v 0) ∧
    ∀ (n : Nat) (hn : n < os.length) j t,
      s.2 j = LocalisedStellar.siteRay false (os[n]'hn) t → Term.subst σ t = v (n + 1)

variable (S) in
/-- **The joint relation of a constellation with one input and several outputs** (support; ledger
S0.sequent; DT report §1.8, ll. 270–275: `R_{δ∘f}(c) = Δ(R_f(c))`, `R_{(f⅋f)∘δ}(c) = R_f(c)²`;
DT/GC record 7236434619 §1, D1-d): the tuples `v` of closed values, `v 0` at the input and
`v (n + 1)` at the `n`-th output, that a star realises under a closed sorted substitution. With one
output it is `ArrowRel` (`jointRel_singleton_iff`). -/
def JointRel (L : Location S) (i : StableSite) (os : List StableSite)
    (Φ : RawConstellation signature) (v : Nat → Term signature) : Prop :=
  ∃ k s, Φ k = some s ∧ StarJointRel S L i os s v

/-- **The values `x` at the input and `y` at every output** (support; ledger S0.sequent): a tuple
of `R_f` as a tuple of the joint relation with one output. -/
def pairValues (x y : Term signature) : Nat → Term signature
  | 0 => x
  | _ + 1 => y

section Relation

variable {L : Location S} {i : StableSite} {os : List StableSite} {Φ : RawConstellation signature}

/-- **The payload of a ray of a constellation of the shape is fixed by its sign and its site**
(support; ledger S0.sequent): one star holds one ray of each signed site. -/
theorem JointShape.payload_eq (hf : JointShape i os Φ) {k p p' : Nat} {b : Bool}
    {ℓ : StableSite} {u u' : Term signature}
    (h : Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u))
    (h' : Φ.rayRef k p' = some (LocalisedStellar.siteRay b ℓ u')) : u = u' := by
  have e : Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u') := by
    rw [hf.uniq h h']
    exact h'
  exact (LocalisedStellar.siteRay_inj (Option.some.inj (h.symm.trans e))).2.2

/-- **With one output, the joint relation is the arrow's relation** (support; ledger S0.sequent):
D1-d's relation generalises D1-b's. -/
theorem jointRel_singleton_iff {o : StableSite} (hf : ArrowShape i o Φ) (v : Nat → Term signature) :
    JointRel S L i [o] Φ v ↔ ArrowRel S L i o Φ (v 0) (v 1) := by
  constructor
  · rintro ⟨k, s, hs, Γ, hΓ, σ, hσ, hin, hout⟩
    have hk : Occurs Φ k := by
      unfold Occurs
      rw [hs]
      rfl
    obtain ⟨p, π, hp⟩ := hf.input k hk
    obtain ⟨q, t, hq⟩ := hf.output k hk
    obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs p).symm.trans hp)
    obtain ⟨q', hq', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs q).symm.trans hq)
    exact ⟨k, s, Γ, hs, hΓ, p', q', π, t, hp', hq', σ, hσ, hin p' π hp',
      hout 0 (by simp) q' t hq'⟩
  · rintro ⟨k, s, Γ, hs, hΓ, p, q, π, t, hp, hq, σ, hσ, hπ, ht⟩
    have hk₀ : Φ.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
    have hk₁ : Φ.rayRef k q.val = some (LocalisedStellar.siteRay false o t) := by
      rw [rayRef_eq_rayAt hs, starRayAt_val, hq]
    refine ⟨k, s, hs, Γ, hΓ, σ, hσ, fun j π' hj => ?_, fun n hn j t' hj => ?_⟩
    · have h' : Φ.rayRef k j.val = some (LocalisedStellar.siteRay true i π') := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
      rw [hf.payload_eq h' hk₀, hπ]
    · have hn0 : n = 0 := by simp at hn; exact hn
      subst hn0
      have h' : Φ.rayRef k j.val = some (LocalisedStellar.siteRay false o t') := by
        rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
        rfl
      rw [hf.payload_eq h' hk₁, ht]

/-- **The shape, star by star** (support; ledger S0.sequent): every site ray of the star is a `+`
ray at `i` or a `−` ray at a site of `os`, the star holds one of each, and one ray of each signed
site. -/
structure StarShape (i : StableSite) (os : List StableSite) (s : RawStar signature) : Prop where
  /-- The site rays: `+` at the input, `−` at an output. -/
  sign : ∀ {j : Fin s.1} {c : Bool} {ℓ : StableSite} {u : Term signature},
    s.2 j = LocalisedStellar.siteRay c ℓ u → (c = true ∧ ℓ = i) ∨ (c = false ∧ ℓ ∈ os)
  /-- An input ray. -/
  input : ∃ (j : Fin s.1) (π : Term signature), s.2 j = LocalisedStellar.siteRay true i π
  /-- A ray at every output. -/
  output : ∀ o ∈ os, ∃ (j : Fin s.1) (t : Term signature),
    s.2 j = LocalisedStellar.siteRay false o t
  /-- One ray of each signed site. -/
  uniq : ∀ {j j' : Fin s.1} {c : Bool} {ℓ : StableSite} {u u' : Term signature},
    s.2 j = LocalisedStellar.siteRay c ℓ u → s.2 j' = LocalisedStellar.siteRay c ℓ u' → j = j'

/-- **A constellation whose stars have the shape has it** (support; ledger S0.sequent). -/
theorem JointShape.of_starShape (h : ∀ k s, Φ k = some s → StarShape i os s) :
    JointShape i os Φ where
  sign {k p c ℓ u} hr := by
    cases hk : Φ k with
    | none =>
        unfold RawConstellation.rayRef at hr
        rw [hk] at hr
        cases hr
    | some s =>
        rw [rayRef_eq_rayAt hk] at hr
        obtain ⟨j, hj, -⟩ := exists_of_starRayAt hr
        exact (h k s hk).sign hj
  input k hk := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨j, π, hj⟩ := (h k s hs).input
    exact ⟨j.val, π, by rw [rayRef_eq_rayAt hs, starRayAt_val, hj]⟩
  output k hk o ho := by
    obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
    obtain ⟨j, t, hj⟩ := (h k s hs).output o ho
    exact ⟨j.val, t, by rw [rayRef_eq_rayAt hs, starRayAt_val, hj]⟩
  uniq {k p p' c ℓ u u'} hr hr' := by
    cases hk : Φ k with
    | none =>
        unfold RawConstellation.rayRef at hr
        rw [hk] at hr
        cases hr
    | some s =>
        rw [rayRef_eq_rayAt hk] at hr hr'
        obtain ⟨j, hj, rfl⟩ := exists_of_starRayAt hr
        obtain ⟨j', hj', rfl⟩ := exists_of_starRayAt hr'
        rw [(h k s hk).uniq hj hj']

/-- **The shape is kept by variants** (support; ledger S0.sequent): a reindexing of the rays and a
permutation of the variables keep each ray's sign and site. -/
theorem StarShape.variant {s s' : RawStar signature} (h : StarShape i os s) (hv : s.Variant s') :
    StarShape i os s' := by
  obtain ⟨π, ρ, hρ⟩ := hv
  have back : ∀ j', s'.2 j' = Term.rename ρ.forward (s.2 (π.backward j')) := fun j' => by
    rw [hρ, π.rightInv]
  refine ⟨fun {j' c ℓ u} hj' => ?_, ?_, fun o ho => ?_, fun {j₁ j₂ c ℓ u₁ u₂} h₁ h₂ => ?_⟩
  · rw [back] at hj'
    exact h.sign (eq_siteRay_of_rename hj')
  · obtain ⟨j, π₀, hj⟩ := h.input
    refine ⟨π.forward j, Term.rename ρ.forward π₀, ?_⟩
    rw [← hρ, hj, LocalisedStellar.rename_siteRay]
  · obtain ⟨j, t, hj⟩ := h.output o ho
    refine ⟨π.forward j, Term.rename ρ.forward t, ?_⟩
    rw [← hρ, hj, LocalisedStellar.rename_siteRay]
  · rw [back] at h₁ h₂
    have e := h.uniq (eq_siteRay_of_rename h₁) (eq_siteRay_of_rename h₂)
    rw [← π.rightInv j₁, ← π.rightInv j₂, e]

variable (S) in
/-- **A star's joint tuples are kept by variants** (support; ledger S0.sequent): the sort context
and the closed substitution are renamed with the variables. -/
theorem StarJointRel.variant {s s' : RawStar signature} (hv : s.Variant s')
    {v : Nat → Term signature} (h : StarJointRel S L i os s v) : StarJointRel S L i os s' v := by
  obtain ⟨π, ρ, hρ⟩ := hv
  obtain ⟨Γ, hΓ, σ, hσ, hin, hout⟩ := h
  have back : ∀ j', s'.2 j' = Term.rename ρ.forward (s.2 (π.backward j')) := fun j' => by
    rw [hρ, π.rightInv]
  have hsub' : ∀ u : Term signature,
      Term.subst (fun z => σ (ρ.backward z)) u = Term.subst σ (Term.rename ρ.backward u) :=
    fun u => (Term.subst_rename u ρ.backward σ).symm
  refine ⟨fun z => Γ (ρ.backward z), fun j' => ?_, fun z => σ (ρ.backward z),
    fun z s₀ hz => hσ _ s₀ hz, fun j' π' hj' => ?_, fun n hn j' t hj' => ?_⟩
  · rw [back]
    exact (hΓ _).rename ρ
  · rw [back] at hj'
    rw [hsub']
    exact hin _ _ (eq_siteRay_of_rename hj')
  · rw [back] at hj'
    rw [hsub']
    exact hout n hn _ _ (eq_siteRay_of_rename hj')

/-- **Two stars of the shape have even profiles** (support; ledger S0.H3c; B10's even split): each
holds one ray at each signed site of the shape, so matching rays by their signed site is a
bijection of their site rays. The matching ray is taken by `Classical.choose`. -/
theorem StarShape.evenProfiles {s s' : RawStar signature} (h : StarShape i os s)
    (h' : StarShape i os s') : EvenProfiles s s' := by
  have key : ∀ {s s' : RawStar signature}, StarShape i os s → StarShape i os s' →
      ∀ q : {p : Fin s.1 // IsSiteRayPos s p}, ∃ q' : {p' : Fin s'.1 // IsSiteRayPos s' p'},
        ∀ b ℓ, SiteRayAt s q.1 b ℓ ↔ SiteRayAt s' q'.1 b ℓ := by
    intro s s' h h' q
    obtain ⟨b, ℓ, t, ht⟩ := q.2
    have match_of : ∀ (j' : Fin s'.1) (t' : Term signature),
        s'.2 j' = LocalisedStellar.siteRay b ℓ t' →
          ∃ q' : {p' : Fin s'.1 // IsSiteRayPos s' p'},
            ∀ b' ℓ', SiteRayAt s q.1 b' ℓ' ↔ SiteRayAt s' q'.1 b' ℓ' := by
      intro j' t' hj'
      refine ⟨⟨j', b, ℓ, t', hj'⟩, fun b' ℓ' => ⟨fun ⟨u, hu⟩ => ?_, fun ⟨u, hu⟩ => ?_⟩⟩
      · rw [ht] at hu
        obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hu
        exact ⟨t', hj'⟩
      · rw [hj'] at hu
        obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj hu
        exact ⟨t, ht⟩
    rcases h.sign ht with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · obtain ⟨j', π', hj'⟩ := h'.input
      exact match_of j' π' hj'
    · obtain ⟨j', t', hj'⟩ := h'.output ℓ hℓ
      exact match_of j' t' hj'
  have back : ∀ {s s' : RawStar signature}, StarShape i os s →
      ∀ (q : {p : Fin s.1 // IsSiteRayPos s p}) (q' : {p' : Fin s'.1 // IsSiteRayPos s' p'})
        (q'' : {p : Fin s.1 // IsSiteRayPos s p}),
        (∀ b ℓ, SiteRayAt s q.1 b ℓ ↔ SiteRayAt s' q'.1 b ℓ) →
        (∀ b ℓ, SiteRayAt s' q'.1 b ℓ ↔ SiteRayAt s q''.1 b ℓ) → q'' = q := by
    intro s s' h q q' q'' h₁ h₂
    obtain ⟨b, ℓ, t, ht⟩ := q.2
    obtain ⟨u, hu⟩ := (h₂ b ℓ).mp ((h₁ b ℓ).mp ⟨t, ht⟩)
    exact Subtype.ext (h.uniq hu ht)
  refine ⟨⟨fun q => Classical.choose (key h h' q), fun q' => Classical.choose (key h' h q'),
    fun q => back h q _ _ (Classical.choose_spec (key h h' q)) (Classical.choose_spec (key h' h _)),
    fun q' => back h' q' _ _ (Classical.choose_spec (key h' h q'))
      (Classical.choose_spec (key h h' _))⟩, fun q b ℓ => Classical.choose_spec (key h h' q) b ℓ⟩

variable (S) in
/-- **A closed sorted substitution of a star of the shape gives a tuple of its joint relation**
(support; ledger S0.sequent): its images of the input payload and of the outputs' payloads. -/
theorem StarShape.exists_starJointRel {s : RawStar signature} (h : StarShape i os s)
    {Γ : SortCtx S} (hΓ : ∀ j, RayTyped S L Γ (s.2 j)) {σ : Nat → Term signature}
    (hσ : ClosedSorted S Γ σ) :
    ∃ v : Nat → Term signature, StarJointRel S L i os s v ∧
      ∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst σ π = v 0 := by
  obtain ⟨j₀, π₀, hj₀⟩ := h.input
  obtain ⟨tf, htf⟩ := exists_fin_family (P := fun (n : Fin os.length) (t : Term signature) =>
      ∃ j, s.2 j = LocalisedStellar.siteRay false (os.get n) t)
    fun n => let ⟨j, t, hj⟩ := h.output _ (List.get_mem os n); ⟨t, j, hj⟩
  let v : Nat → Term signature := fun n => match n with
    | 0 => Term.subst σ π₀
    | n + 1 => if hn : n < os.length then Term.subst σ (tf ⟨n, hn⟩) else .var 0
  have hin : ∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst σ π = v 0 :=
    fun j π hj => by
      obtain rfl := h.uniq hj hj₀
      rw [hj] at hj₀
      rw [(LocalisedStellar.siteRay_inj hj₀).2.2]
  refine ⟨v, ⟨Γ, hΓ, σ, hσ, hin, fun n hn j t hj => ?_⟩, hin⟩
  show Term.subst σ t = if hn' : n < os.length then Term.subst σ (tf ⟨n, hn'⟩) else .var 0
  rw [dite_eq_left hn]
  obtain ⟨j', hj'⟩ := htf ⟨n, hn⟩
  obtain rfl := h.uniq hj hj'
  rw [hj] at hj'
  rw [(LocalisedStellar.siteRay_inj hj').2.2]

end Relation

/-! ## Two constellations of the shape against one test: the correspondence of their tuples -/

section Correspondence

variable {L : Location S} {i : StableSite} {os : List StableSite}
  {f g T : RawConstellation signature}

/-- **A ray of the correspondence, with its two payloads** (support; ledger S0.duality): on the
members' side two plain payloads at a case-typed site, on the test's side one payload. -/
theorem jointPortRel_payload (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hfT : Typed S L f) (hgT : Typed S L g) {n n' p p' : Nat}
    (hs : arrowStarRel f g n n') (hp : arrowPortRel f g T n n' p p') :
    ∃ (b : Bool) (ℓ : StableSite) (t t' : Term signature),
      (pairUnion f T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t) ∧
      (pairUnion g T).rayRef n' p' = some (LocalisedStellar.siteRay b ℓ t') ∧
      (t' = t ∨ (PlainTerm t ∧ PlainTerm t' ∧ L.IsCaseTyped ℓ)) := by
  obtain ⟨b, ℓ, t, t', h, h', hodd⟩ := hp
  refine ⟨b, ℓ, t, t', h, h', ?_⟩
  rcases hs with ⟨hn, hn', -, -⟩ | ⟨hn, rfl⟩
  · rw [rayRef_pairUnion, ite_eq_left hn] at h
    rw [rayRef_pairUnion, ite_eq_left hn'] at h'
    refine .inr ⟨plainTerm_of_typed_rayRef hfT h, plainTerm_of_typed_rayRef hgT h', ?_⟩
    rcases hf.sign h with ⟨-, rfl⟩ | ⟨-, hℓ⟩
    · exact hcti
    · exact hcto ℓ hℓ
  · obtain rfl := hodd hn
    rw [rayRef_congr (pairUnion_odd_congr (M' := f) hn), h] at h'
    exact .inl (LocalisedStellar.siteRay_inj (Option.some.inj h')).2.2.symm

/-- **Partners correspond** (support; ledger S0.duality): the rays of the shape are at case-typed
sites, where partners depend on signs and sites only. -/
theorem partnerC_jointCorr_iff (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hfT : Typed S L f) (hgT : Typed S L g)
    {k k' j j' p p' q q' : Nat} (hk : arrowStarRel f g k k') (hj : arrowStarRel f g j j')
    (hp : arrowPortRel f g T k k' p p') (hq : arrowPortRel f g T j j' q q') :
    PartnerC L (pairUnion f T) k p j q ↔ PartnerC L (pairUnion g T) k' p' j' q' := by
  obtain ⟨b, ℓ, t, t', h₁, h₁', ht⟩ := jointPortRel_payload hcti hcto hf hfT hgT hk hp
  obtain ⟨c, m, u, u', h₂, h₂', hu⟩ := jointPortRel_payload hcti hcto hf hfT hgT hj hq
  rw [partnerC_iff_dualC h₁ h₂, partnerC_iff_dualC h₁' h₂']
  exact dualC_siteRay_congr_iff ht hu

/-- **At most one ray stands for a ray** (support; ledger S0.sequent). -/
theorem jointPortRel_functional (hg : JointShape i os g) {n n' p p₁ p₂ : Nat}
    (hs : arrowStarRel f g n n') (h₁ : arrowPortRel f g T n n' p p₁)
    (h₂ : arrowPortRel f g T n n' p p₂) : p₁ = p₂ := by
  obtain ⟨b, ℓ, t, t₁, hr, hr₁, ho₁⟩ := h₁
  obtain ⟨b', ℓ', t', t₂, hr', hr₂, ho₂⟩ := h₂
  rcases hs with ⟨-, hn', -, -⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [rayRef_pairUnion, ite_eq_left hn'] at hr₁ hr₂
    exact hg.uniq hr₁ hr₂
  · exact (ho₁ hn).trans (ho₂ hn).symm

/-- **A ray stands for at most one ray** (support; ledger S0.sequent). -/
theorem jointPortRel_injective (hf : JointShape i os f) {n n' p₁ p₂ p' : Nat}
    (hs : arrowStarRel f g n n') (h₁ : arrowPortRel f g T n n' p₁ p')
    (h₂ : arrowPortRel f g T n n' p₂ p') : p₁ = p₂ := by
  obtain ⟨b, ℓ, t₁, t, hr₁, hr, ho₁⟩ := h₁
  obtain ⟨b', ℓ', t₂, t', hr₂, hr', ho₂⟩ := h₂
  rcases hs with ⟨hn, -, -, -⟩ | ⟨hn, -⟩
  · rw [hr] at hr'
    obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hr')
    rw [rayRef_pairUnion, ite_eq_left hn] at hr₁ hr₂
    exact hf.uniq hr₁ hr₂
  · exact (ho₁ hn).symm.trans (ho₂ hn)

/-- **A star of the shape holds a ray at each signed site that another one does** (support; ledger
S0.sequent). -/
theorem JointShape.exists_siteRay (hf : JointShape i os f) (hg : JointShape i os g) {k k' p : Nat}
    (hk' : Occurs g k') {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : f.rayRef k p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ p' t', g.rayRef k' p' = some (LocalisedStellar.siteRay b ℓ t') := by
  rcases hf.sign h with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
  · exact hg.input k' hk'
  · exact hg.output k' hk' ℓ hℓ

/-- **Every site ray has a ray standing for it** (support; ledger S0.sequent). -/
theorem jointPortRel_total (hf : JointShape i os f) (hg : JointShape i os g) {n n' p : Nat}
    (hs : arrowStarRel f g n n') {b : Bool} {ℓ : StableSite} {t : Term signature}
    (hr : (pairUnion f T).rayRef n p = some (LocalisedStellar.siteRay b ℓ t)) :
    ∃ p', arrowPortRel f g T n n' p p' := by
  rcases hs with ⟨hn, hn', -, hocc⟩ | ⟨hn, rfl⟩
  · have hr₀ := hr
    rw [rayRef_pairUnion, ite_eq_left hn] at hr₀
    obtain ⟨p', t', hp'⟩ := hf.exists_siteRay hg hocc hr₀
    refine ⟨p', b, ℓ, t, t', hr, ?_, fun h => absurd h (by omega)⟩
    rw [rayRef_pairUnion, ite_eq_left hn']
    exact hp'
  · refine ⟨p, b, ℓ, t, t, hr, ?_, fun _ => rfl⟩
    rw [rayRef_congr (pairUnion_odd_congr (M' := f) hn)]
    exact hr

/-- **Every site ray stands for a ray** (support; ledger S0.sequent). -/
theorem jointPortRel_total' (hf : JointShape i os f) (hg : JointShape i os g) {n n' p' : Nat}
    (hs : arrowStarRel f g n n') {b : Bool} {ℓ : StableSite} {t' : Term signature}
    (hr : (pairUnion g T).rayRef n' p' = some (LocalisedStellar.siteRay b ℓ t')) :
    ∃ p, arrowPortRel f g T n n' p p' := by
  rcases hs with ⟨hn, hn', hocc, -⟩ | ⟨hn, rfl⟩
  · have hr₀ := hr
    rw [rayRef_pairUnion, ite_eq_left hn'] at hr₀
    obtain ⟨p, t, hp⟩ := hg.exists_siteRay hf hocc hr₀
    refine ⟨p, b, ℓ, t, t', ?_, hr, fun h => absurd h (by omega)⟩
    rw [rayRef_pairUnion, ite_eq_left hn]
    exact hp
  · refine ⟨p', b, ℓ, t', t', ?_, hr, fun _ => rfl⟩
    rw [rayRef_congr (pairUnion_odd_congr (M' := g) hn)]
    exact hr

/-- **A ray has a partner iff the ray standing for it has one** (support; ledger S0.duality). -/
theorem hasPartner_jointCorr_iff (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hg : JointShape i os g) (hfT : Typed S L f) (hgT : Typed S L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀') {k k' p p' : Nat}
    (hk : arrowStarRel f g k k') (hp : arrowPortRel f g T k k' p p') :
    HasPartner L (pairUnion f T) k p ↔ HasPartner L (pairUnion g T) k' p' := by
  constructor
  · rintro ⟨j, q, hP⟩
    obtain ⟨b, ℓ, u, hy⟩ := hP.symm.siteRay
    obtain ⟨j', hj⟩ := arrowStarRel_exists hg₀ (RawConstellation.isSome_of_rayRef hy)
    obtain ⟨q', hq⟩ := jointPortRel_total hf hg hj hy
    exact ⟨j', q', (partnerC_jointCorr_iff hcti hcto hf hfT hgT hk hj hp hq).mp hP⟩
  · rintro ⟨j', q', hP⟩
    obtain ⟨b, ℓ, u, hy⟩ := hP.symm.siteRay
    obtain ⟨j, hj⟩ := arrowStarRel_exists' hf₀ (RawConstellation.isSome_of_rayRef hy)
    obtain ⟨q, hq⟩ := jointPortRel_total' hf hg hj hy
    exact ⟨j, q, (partnerC_jointCorr_iff hcti hcto hf hfT hgT hk hj hp hq).mpr hP⟩

/-! ### The skeleton's labels -/

/-- **The alternatives of a constellation of the shape are at its input** (support; ledger
S0.H3c): its only `+` rays are there. -/
theorem eq_of_isAlternative_joint (hf : JointShape i os f) {k : Nat} {d : StableSite}
    (h : IsAlternative L f k d) : d = i := by
  obtain ⟨-, ⟨p, u, hp⟩, -⟩ := h
  rcases hf.sign hp with ⟨-, rfl⟩ | ⟨h1, -⟩
  · rfl
  · cases h1

/-- **With a second star, a star of the shape is an alternative at its input** (support; ledger
S0.H3c), against any test. -/
theorem altIn_joint_of_ne (hcti : L.IsCaseTyped i) (hf : JointShape i os f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) : AltIn L f T (2 * k) i := by
  obtain ⟨p, π, hp⟩ := hf.input k hk
  obtain ⟨p', π', hp'⟩ := hf.input k' hk'
  exact altIn_member.mpr ⟨hcti, ⟨p, π, hp⟩, k', hne, ⟨p', π', hp'⟩⟩

/-- **With a second star, a star of the shape has its split's label** (support; ledger S0.psh). -/
theorem vertexLabelOf_joint_of_ne (hcti : L.IsCaseTyped i) (hf : JointShape i os f) {k k' : Nat}
    (hk : Occurs f k) (hk' : Occurs f k') (hne : k' ≠ k) {lab : VertexLabel} :
    VertexLabelOf L f T (2 * k) lab ↔ lab = .alt false i := by
  have halt := altIn_joint_of_ne (T := T) hcti hf hk hk' hne
  constructor
  · rintro (⟨d, hd, rfl⟩ | ⟨hn, rfl⟩)
    · rw [sideOf_two_mul, eq_of_isAlternative_joint hf (altIn_member.mp hd)]
    · exact absurd ⟨i, halt⟩ hn
  · rintro rfl
    exact .inl ⟨i, halt, by rw [sideOf_two_mul]⟩

/-- **The stars of the shape share one label** (support; ledger S0.psh): its split at the input, or
its one star. -/
theorem sameVertexLabel_joint (hcti : L.IsCaseTyped i) (hf : JointShape i os f) {k₁ k₂ : Nat}
    (h₁ : Occurs f k₁) (h₂ : Occurs f k₂) : SameVertexLabel L f T (2 * k₁) (2 * k₂) := by
  intro lab
  by_cases h : k₁ = k₂
  · subst h
    exact Iff.rfl
  · rw [vertexLabelOf_joint_of_ne hcti hf h₁ h₂ (Ne.symm h),
      vertexLabelOf_joint_of_ne hcti hf h₂ h₁ h]

/-- **Two rays of the shape share an end label iff they have one sign and one site** (support;
ledger S0.psh): bundles when there are two stars or more, positions when there is one, and one
star has one ray of each signed site. -/
theorem sameEndLabel_joint_iff (hcti : L.IsCaseTyped i) (hf : JointShape i os f)
    {k₁ k₂ p q : Nat} (h₁ : Occurs f k₁) (h₂ : Occurs f k₂) {b c : Bool} {ℓ m : StableSite}
    {t u : Term signature} (hp : f.rayRef k₁ p = some (LocalisedStellar.siteRay b ℓ t))
    (hq : f.rayRef k₂ q = some (LocalisedStellar.siteRay c m u)) :
    SameEndLabel L f T (2 * k₁) p (2 * k₂) q ↔ b = c ∧ ℓ = m := by
  have hp' : (pairUnion f T).rayRef (2 * k₁) p = some (LocalisedStellar.siteRay b ℓ t) :=
    (rayRef_pairUnion_even f T k₁ p).trans hp
  have hq' : (pairUnion f T).rayRef (2 * k₂) q = some (LocalisedStellar.siteRay c m u) :=
    (rayRef_pairUnion_even f T k₂ q).trans hq
  by_cases h : k₁ = k₂
  · subst h
    constructor
    · intro hs
      by_cases hbl : b = c ∧ ℓ = m
      · exact hbl
      · exfalso
        have hpq : p ≠ q := by
          rintro rfl
          rw [hp] at hq
          obtain ⟨h1, h2, -⟩ := LocalisedStellar.siteRay_inj (Option.some.inj hq)
          exact hbl ⟨h1, h2⟩
        have hnalt : ¬ ∃ d, AltIn L f T (2 * k₁) d := by
          rintro ⟨d, hd⟩
          have he := (endLabelOf_of_altIn hd hq').mp
            ((hs _).mp ((endLabelOf_of_altIn hd hp').mpr rfl))
          injection he with hℓ hb
          exact hbl ⟨hb, hℓ⟩
        rcases (hs _).mp (.inr ⟨hnalt, rfl⟩) with ⟨hd, -⟩ | ⟨-, he⟩
        · exact hnalt hd
        · injection he with he
          exact hpq he
    · rintro ⟨rfl, rfl⟩
      obtain rfl := hf.uniq hp hq
      exact fun _ => Iff.rfl
  · have ha₁ := altIn_joint_of_ne (T := T) hcti hf h₁ h₂ (Ne.symm h)
    have ha₂ := altIn_joint_of_ne (T := T) hcti hf h₂ h₁ h
    constructor
    · intro hs
      have he := (endLabelOf_of_altIn ha₂ hq').mp
        ((hs _).mp ((endLabelOf_of_altIn ha₁ hp').mpr rfl))
      injection he with hℓ hb
      exact ⟨hb, hℓ⟩
    · rintro ⟨rfl, rfl⟩ lab
      rw [endLabelOf_of_altIn ha₁ hp', endLabelOf_of_altIn ha₂ hq']

/-- **Skeleton vertices correspond** (support; ledger S0.psh): the stars of the shape share one
label on both sides, a test's star keeps its own, and the two sides never meet. -/
theorem sameVertexLabel_jointCorr_iff (hcti : L.IsCaseTyped i) (hf : JointShape i os f)
    (hg : JointShape i os g) {k k' j j' : Nat} (hk : arrowStarRel f g k k')
    (hj : arrowStarRel f g j j') :
    SameVertexLabel L f T k j ↔ SameVertexLabel L g T k' j' := by
  rcases hk with ⟨hk0, hk0', hkf, hkg⟩ | ⟨hk1, rfl⟩ <;>
    rcases hj with ⟨hj0, hj0', hjf, hjg⟩ | ⟨hj1, rfl⟩
  · rw [show k = 2 * (k / 2) by omega, show j = 2 * (j / 2) by omega,
      show k' = 2 * (k' / 2) by omega, show j' = 2 * (j' / 2) by omega]
    exact iff_of_true (sameVertexLabel_joint hcti hf hkf hjf)
      (sameVertexLabel_joint hcti hg hkg hjg)
  · exact iff_of_false (not_sameVertexLabel_of_mod hk0 hj1) (not_sameVertexLabel_of_mod hk0' hj1)
  · exact iff_of_false (fun h => not_sameVertexLabel_of_mod hj0 hk1 fun lab => (h lab).symm)
      (fun h => not_sameVertexLabel_of_mod hj0' hk1 fun lab => (h lab).symm)
  · exact forall_congr' fun _ =>
      iff_congr (vertexLabelOf_odd_congr hk1) (vertexLabelOf_odd_congr hj1)

/-- **Within one skeleton vertex, keys correspond** (support; ledger S0.psh): the rays standing for
each other have one sign and one site, which is all the shape's end labels record. -/
theorem sameEndLabel_jointCorr_iff (hcti : L.IsCaseTyped i) (hf : JointShape i os f)
    (hg : JointShape i os g) {k k' j j' p p' q q' : Nat} (hk : arrowStarRel f g k k')
    (hj : arrowStarRel f g j j') (hkj : SameVertexLabel L f T k j)
    (hp : arrowPortRel f g T k k' p p') (hq : arrowPortRel f g T j j' q q') :
    SameEndLabel L f T k p j q ↔ SameEndLabel L g T k' p' j' q' := by
  obtain ⟨b, ℓ, t, t', h₁, h₁', hp₁⟩ := hp
  obtain ⟨c, m, u, u', h₂, h₂', hq₁⟩ := hq
  rcases hk with ⟨hk0, hk0', hkf, hkg⟩ | ⟨hk1, rfl⟩ <;>
    rcases hj with ⟨hj0, hj0', hjf, hjg⟩ | ⟨hj1, rfl⟩
  · rw [rayRef_pairUnion, ite_eq_left hk0] at h₁
    rw [rayRef_pairUnion, ite_eq_left hj0] at h₂
    rw [rayRef_pairUnion, ite_eq_left hk0'] at h₁'
    rw [rayRef_pairUnion, ite_eq_left hj0'] at h₂'
    rw [show k = 2 * (k / 2) by omega, show j = 2 * (j / 2) by omega,
      show k' = 2 * (k' / 2) by omega, show j' = 2 * (j' / 2) by omega,
      sameEndLabel_joint_iff hcti hf hkf hjf h₁ h₂, sameEndLabel_joint_iff hcti hg hkg hjg h₁' h₂']
  · exact absurd hkj (not_sameVertexLabel_of_mod hk0 hj1)
  · exact absurd (fun lab => (hkj lab).symm) (not_sameVertexLabel_of_mod hj0 hk1)
  · obtain rfl := hp₁ hk1
    obtain rfl := hq₁ hj1
    exact forall_congr' fun _ => iff_congr (endLabelOf_odd_congr hk1) (endLabelOf_odd_congr hj1)

/-! ### Ground port relations -/

/-- **A sorted ground instance of a star gives a tuple of its joint relation** (support; ledger
S0.sequent): the instance's payloads at the input and at each output. -/
theorem starJointRel_of_starGround {Φ : RawConstellation signature} (hf : JointShape i os Φ)
    {k : Nat} {s : RawStar signature} (hs : Φ k = some s) {ζ : Nat → Term signature}
    (hz : StarGround L s ζ) :
    ∃ v : Nat → Term signature, StarJointRel S L i os s v ∧
      (∀ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π) → Term.subst ζ π = v 0) ∧
      ∀ (n : Nat) (hn : n < os.length) p t,
        Φ.rayRef k p = some (LocalisedStellar.siteRay false (os[n]'hn) t) →
          Term.subst ζ t = v (n + 1) := by
  have hk : Occurs Φ k := by
    unfold Occurs
    rw [hs]
    rfl
  obtain ⟨p₀, π₀, hp₀⟩ := hf.input k hk
  obtain ⟨tf, htf⟩ := exists_fin_family (P := fun (n : Fin os.length) (t : Term signature) =>
      ∃ p, Φ.rayRef k p = some (LocalisedStellar.siteRay false (os.get n) t))
    fun n => let ⟨p, t, hp⟩ := hf.output k hk _ (List.get_mem os n); ⟨t, p, hp⟩
  let v : Nat → Term signature := fun n => match n with
    | 0 => Term.subst ζ π₀
    | n + 1 => if hn : n < os.length then Term.subst ζ (tf ⟨n, hn⟩) else .var 0
  have hin : ∀ p π, Φ.rayRef k p = some (LocalisedStellar.siteRay true i π) →
      Term.subst ζ π = v 0 := fun p π hp => by
    show Term.subst ζ π = Term.subst ζ π₀
    rw [hf.payload_eq hp hp₀]
  have hout : ∀ (n : Nat) (hn : n < os.length) p t,
      Φ.rayRef k p = some (LocalisedStellar.siteRay false (os[n]'hn) t) →
        Term.subst ζ t = v (n + 1) := fun n hn p t hp => by
    show Term.subst ζ t = if hn' : n < os.length then Term.subst ζ (tf ⟨n, hn'⟩) else .var 0
    rw [dite_eq_left hn]
    obtain ⟨p', hp'⟩ := htf ⟨n, hn⟩
    rw [hf.payload_eq hp hp']
  obtain ⟨Γ, hΓ, hcl, -⟩ := hz
  refine ⟨v, ⟨Γ, hΓ, ζ, hcl, fun j π hj => hin j.val π ?_, fun n hn j t hj => hout n hn j.val t ?_⟩,
    hin, hout⟩
  · rw [rayRef_eq_rayAt hs, starRayAt_val, hj]
  · rw [rayRef_eq_rayAt hs, starRayAt_val, hj]

/-- **A tuple of a star's joint relation is a sorted ground instance of it** (support; ledger
S0.sequent): the closed sorted substitution, extended to the R00 variables, which the payloads at
the case-typed input and outputs do not have. -/
theorem exists_starGround_of_starJointRel (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) {s : RawStar signature} {v : Nat → Term signature}
    (h : StarJointRel S L i os s v) :
    ∃ ζ, StarGround L s ζ ∧
      (∀ j π, s.2 j = LocalisedStellar.siteRay true i π → Term.subst ζ π = v 0) ∧
      ∀ (n : Nat) (hn : n < os.length) j t,
        s.2 j = LocalisedStellar.siteRay false (os[n]'hn) t → Term.subst ζ t = v (n + 1) := by
  obtain ⟨Γ, hΓ, σ, hσ, hin, hout⟩ := h
  obtain ⟨ζ, hζ, hag⟩ := exists_starGround_of_closedSorted hΓ hσ
  have hsorted : ∀ {ℓ : StableSite} {b : Bool} {u : Term signature}, L.IsCaseTyped ℓ →
      RayTyped S L Γ (LocalisedStellar.siteRay b ℓ u) → Term.subst ζ u = Term.subst σ u := by
    intro ℓ b u hct hr
    obtain ⟨τ, -, hτ⟩ := hct
    rcases payload_of_rayTyped hr with ⟨τ', -, hu⟩ | ⟨hn, -⟩
    · refine Term.subst_congr_hasVar _ _ fun z hz => hag z ?_
      obtain ⟨s', hs', -⟩ := InTWith.exists_of_hasVar hu hz
      rw [hs']
      rfl
    · rw [hτ] at hn
      cases hn
  refine ⟨ζ, hζ, fun j π hj => ?_, fun n hn j t hj => ?_⟩
  · rw [hsorted hcti (hj ▸ hΓ j), hin j π hj]
  · rw [hsorted (hcto _ (List.getElem_mem hn)) (hj ▸ hΓ j), hout n hn j t hj]

/-- **A ground tuple of a star is one of a star of a constellation with a larger joint relation**
(support; ledger S0.psh; DT report §1.5, step 4, "the count depends on f only through Graph(f)",
with several outputs): the tuple's payloads at the input and the outputs are a tuple of the first
constellation's joint relation (`starJointRel_of_starGround`), so of the second's, which some star
of it realises (`exists_starGround_of_starJointRel`), with the same ground site rays. -/
theorem groundPortRel_joint_transfer (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    {Φ Ψ : RawConstellation signature} (hΦ : JointShape i os Φ) (hΨ : JointShape i os Ψ)
    (hΦT : Typed S L Φ) (hΨT : Typed S L Ψ)
    (hR : ∀ v, JointRel S L i os Φ v → JointRel S L i os Ψ v) {k : Nat}
    {gt : Nat → Term signature} (h : GroundPortRel L (pairUnion Φ T) (2 * k) gt) :
    ∃ k' gt', Occurs Ψ k' ∧ GroundPortRel L (pairUnion Ψ T) (2 * k') gt' ∧
      ∀ p p' b ℓ u u', Φ.rayRef k p = some (LocalisedStellar.siteRay b ℓ u) →
        Ψ.rayRef k' p' = some (LocalisedStellar.siteRay b ℓ u') → gt' p' = gt p := by
  obtain ⟨s, ζ, hs, hz, hgt⟩ := h
  rw [pairUnion_member] at hs
  obtain ⟨v, hv, hin, hout⟩ := starJointRel_of_starGround hΦ hs hz
  obtain ⟨k', s', hs', hv'⟩ := hR v ⟨k, s, hs, hv⟩
  obtain ⟨ζ', hz', hin', hout'⟩ := exists_starGround_of_starJointRel hcti hcto hv'
  have hk' : Occurs Ψ k' := by
    unfold Occurs
    rw [hs']
    rfl
  have rayOf : ∀ {p' r'}, Ψ.rayRef k' p' = some r' → ∃ j, s'.2 j = r' := fun hr => by
    rw [rayRef_eq_rayAt hs'] at hr
    obtain ⟨j, hj, -⟩ := exists_of_starRayAt hr
    exact ⟨j, hj⟩
  refine ⟨k', groundRays (pairUnion Ψ T) (2 * k') ζ', hk',
    ⟨s', ζ', (pairUnion_member Ψ T k').trans hs', hz', fun p r hr => groundRays_of_rayRef hr⟩, ?_⟩
  intro p p' b ℓ u u' hp hp'
  rw [groundRays_of_rayRef ((rayRef_pairUnion_even Ψ T k' p').trans hp'),
    hgt p _ ((rayRef_pairUnion_even Φ T k p).trans hp),
    LocalisedStellar.subst_underlying_siteRay _ _ _ (plainTerm_of_typed_rayRef hΨT hp'),
    LocalisedStellar.subst_underlying_siteRay _ _ _ (plainTerm_of_typed_rayRef hΦT hp)]
  have key : Term.subst ζ' u' = Term.subst ζ u := by
    obtain ⟨j', hj'⟩ := rayOf hp'
    rcases hΦ.sign hp with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩
    · rw [hin' j' u' hj', hin p u hp]
    · obtain ⟨n, hn, rfl⟩ := List.mem_iff_getElem.mp hℓ
      rw [hout' n hn j' u' hj', hout n hn p u hp]
  rw [key]

end Correspondence

/-! ## RIT for two constellations of the shape with one joint relation (D1-d, (⇐)) -/

section SameRelation

variable {L : Location S} {i : StableSite} {os : List StableSite} {f g : RawConstellation signature}

/-- **The relational correspondence between `f ⊎ T` and `g ⊎ T`** (support; ledger S0.psh; plan
§3, D-2's route with several outputs; DT report §1.5, steps 1–4): for two constellations of the
shape with one joint relation, every star of `f` stands for every star of `g`, every star of the
test `T` for itself, and rays stand for each other when they have one sign and one site
(`arrowStarRel`, `arrowPortRel`). The ground port relations correspond because the joint relations
are equal (`groundPortRel_joint_transfer`). Nothing is asked of `T`. -/
def jointCorrespondence (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hg : JointShape i os g) (hfT : Typed S L f) (hgT : Typed S L g)
    {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ v, JointRel S L i os f v → JointRel S L i os g v)
    (hgf : ∀ v, JointRel S L i os g v → JointRel S L i os f v)
    (T : RawConstellation signature) : RelationalCorrespondence L f T g T where
  star := arrowStarRel f g
  port := arrowPortRel f g T
  port_siteRay _ := fun ⟨b, ℓ, t, t', h, h', _⟩ => ⟨b, ℓ, t, t', h, h'⟩
  port_functional := jointPortRel_functional hg
  port_injective := jointPortRel_injective hf
  port_total hs := fun ⟨_, _, hP⟩ =>
    let ⟨_, _, _, hr⟩ := hP.siteRay
    jointPortRel_total hf hg hs hr
  port_total' hs := fun ⟨_, _, hP⟩ =>
    let ⟨_, _, _, hr⟩ := hP.siteRay
    jointPortRel_total' hf hg hs hr
  partners := hasPartner_jointCorr_iff hcti hcto hf hg hfT hgT hf₀ hg₀
  ground_forth n gt h := by
    rcases Nat.mod_two_eq_zero_or_one n with hn | hn
    · have h' : GroundPortRel L (pairUnion f T) (2 * (n / 2)) gt := by
        rwa [show 2 * (n / 2) = n by omega]
      obtain ⟨k', gt', hk', hgr, hm⟩ :=
        groundPortRel_joint_transfer hcti hcto hf hg hfT hgT hfg h'
      have hocc : Occurs f (n / 2) := by
        obtain ⟨s, -, hs, -⟩ := h
        have ho : Occurs (pairUnion f T) n := by
          unfold Occurs
          rw [hs]
          rfl
        rcases occurs_pairUnion_cases ho with ⟨-, h0⟩ | ⟨h1, -⟩
        · exact h0
        · exact absurd h1 (by omega)
      refine ⟨2 * k', gt', .inl ⟨hn, by omega, hocc, by rwa [show 2 * k' / 2 = k' by omega]⟩,
        hgr, fun p p' hp => ?_⟩
      obtain ⟨b, ℓ, u, u', h₁, h₂, -⟩ := hp
      rw [rayRef_pairUnion, ite_eq_left hn] at h₁
      rw [rayRef_pairUnion_even] at h₂
      exact hm p p' b ℓ u u' h₁ h₂
    · refine ⟨n, gt, .inr ⟨hn, rfl⟩, (groundPortRel_congr (pairUnion_odd_congr hn)).mp h,
        fun p p' hp => ?_⟩
      obtain ⟨-, -, -, -, -, -, he⟩ := hp
      rw [he hn]
  ground_back n' gt' h := by
    rcases Nat.mod_two_eq_zero_or_one n' with hn | hn
    · have h' : GroundPortRel L (pairUnion g T) (2 * (n' / 2)) gt' := by
        rwa [show 2 * (n' / 2) = n' by omega]
      obtain ⟨k, gt, hk, hfr, hm⟩ := groundPortRel_joint_transfer hcti hcto hg hf hgT hfT hgf h'
      have hocc : Occurs g (n' / 2) := by
        obtain ⟨s, -, hs, -⟩ := h
        have ho : Occurs (pairUnion g T) n' := by
          unfold Occurs
          rw [hs]
          rfl
        rcases occurs_pairUnion_cases ho with ⟨-, h0⟩ | ⟨h1, -⟩
        · exact h0
        · exact absurd h1 (by omega)
      refine ⟨2 * k, gt, .inl ⟨by omega, hn, by rwa [show 2 * k / 2 = k by omega], hocc⟩,
        hfr, fun p p' hp => ?_⟩
      obtain ⟨b, ℓ, u, u', h₁, h₂, -⟩ := hp
      rw [rayRef_pairUnion_even] at h₁
      rw [rayRef_pairUnion, ite_eq_left hn] at h₂
      exact (hm p' p b ℓ u' u h₂ h₁).symm
    · refine ⟨n', gt', .inr ⟨hn, rfl⟩, (groundPortRel_congr (pairUnion_odd_congr hn)).mp h,
        fun p p' hp => ?_⟩
      obtain ⟨-, -, -, -, -, -, he⟩ := hp
      rw [he hn]
  vertexLabel := sameVertexLabel_jointCorr_iff hcti hf hg
  endLabel hk hj hkj hp hq := sameEndLabel_jointCorr_iff hcti hf hg hk hj hkj hp hq

/-- **H3_c against a test does not depend on the joint relation's constellation** (support; ledger
S0.H3c; DT report §1.5, step 1, with several outputs): H3_c transfers along the correspondence
(`RelationalCorrespondence.h3c`), whose target's splits are `g`'s, well-shaped, and the test's. -/
theorem h3c_of_jointRel (hcti : L.IsCaseTyped i) (hcto : ∀ o ∈ os, L.IsCaseTyped o)
    (hf : JointShape i os f) (hg : JointShape i os g) (hfT : Typed S L f) (hgT : Typed S L g)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ v, JointRel S L i os f v → JointRel S L i os g v)
    (hgf : ∀ v, JointRel S L i os g v → JointRel S L i os f v)
    {T : RawConstellation signature} (h : H3c L f T) : H3c L g T :=
  (jointCorrespondence hcti hcto hf hg hfT hgT hf₀ hg₀ hfg hgf T).h3c
    (fun _ hn' => arrowStarRel_exists' hf₀ hn')
    (fun hk hj hp hq => partnerC_jointCorr_iff hcti hcto hf hfT hgT hk hj hp hq) h hgs
    h.splitsTest

/-- **Two constellations of the shape with one joint relation pass the same tests, forwards, with a
sort oracle** (support; ledger S0.psh): RIT along the correspondence
(`RelationalCorrespondence.psh_of_oracle`), the target pair in `𝒰_c` by `h3c_of_jointRel`. Every
correct saturated diagram moves over its own graph, cyclic ones included. -/
theorem psh_of_jointRel (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os f) (hg : JointShape i os g)
    (hfT : Typed S L f) (hgU : UniverseOne L g) (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat}
    (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hfg : ∀ v, JointRel S L i os f v → JointRel S L i os g v)
    (hgf : ∀ v, JointRel S L i os g v → JointRel S L i os f v)
    {T : RawConstellation signature} (h : PSh L f T) : PSh L g T := by
  have hU := h.1.core
  exact (jointCorrespondence hcti hcto hf hg hfT hgU.1 hf₀ hg₀ hfg hgf T).psh_of_oracle O
    ⟨hgU, hU.test, h3c_of_jointRel hcti hcto hf hg hfT hgU.1 hgs hf₀ hg₀ hfg hgf hU.h3c⟩ h

/-- **D1-d, (⇐): two constellations of the shape with one joint relation pass the same tests**
(generated; ledger G1.eqc, given S0.*; DT report §1.5, step 4, with several outputs; plan §3,
D-2's route): against every test, interface or not, at every location where the input and the
outputs are case-typed. -/
theorem psh_iff_of_jointRel (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os f) (hg : JointShape i os g)
    (hfU : UniverseOne L f) (hgU : UniverseOne L g) (hfs : SplitsWellShaped L f)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hR : ∀ v, JointRel S L i os f v ↔ JointRel S L i os g v)
    (T : RawConstellation signature) : PSh L f T ↔ PSh L g T :=
  ⟨psh_of_jointRel O hcti hcto hf hg hfU.1 hgU hgs hf₀ hg₀ (fun v => (hR v).mp)
      (fun v => (hR v).mpr),
    psh_of_jointRel O hcti hcto hg hf hgU.1 hfU hfs hg₀ hf₀ (fun v => (hR v).mpr)
      (fun v => (hR v).mp)⟩

/-- **D1-d, (⇐), as `≃_c`** (generated; ledger G1.eqc, given S0.*): two constellations of the shape
with one joint relation are `≃_c` at any location where the input and the outputs are case-typed. -/
theorem equivC_of_jointRel (O : SortOracle S) (hcti : L.IsCaseTyped i)
    (hcto : ∀ o ∈ os, L.IsCaseTyped o) (hf : JointShape i os f) (hg : JointShape i os g)
    (hfU : UniverseOne L f) (hgU : UniverseOne L g) (hfs : SplitsWellShaped L f)
    (hgs : SplitsWellShaped L g) {k₀ k₀' : Nat} (hf₀ : Occurs f k₀) (hg₀ : Occurs g k₀')
    (hR : ∀ v, JointRel S L i os f v ↔ JointRel S L i os g v) : EquivC L f g :=
  fun T _ => psh_iff_of_jointRel O hcti hcto hf hg hfU hgU hfs hgs hf₀ hg₀ hR T

end SameRelation

/-! ## Joint probes: a point at the input and a consumer at each output -/

/-- **The consumers at the outputs** (support; ledger S0.interface): `[+os[n](w n)]`, one star for
each output. -/
def outputConsumers (os : List StableSite) (w : Nat → Term signature) :
    RawConstellation signature :=
  RawConstellation.ofList (List.ofFn fun n : Fin os.length =>
    unaryStar (LocalisedStellar.siteRay true (os.get n) (w n.val)))

/-- **The joint probe of a tuple** (support; ledger S0.interface; DT report §1.5, step 5, the graph
probes, with several outputs; the review of #488: "probes at all three sites"): the point
`[−i(v 0)]` at the input and one consumer `[+os[n](v (n + 1))]` at each output. In
`Φ ⊎ jointProbe i os v` the point is at `1` and the `n`-th consumer at `4n + 3`. -/
def jointProbe (i : StableSite) (os : List StableSite) (v : Nat → Term signature) :
    RawConstellation signature :=
  (point i (v 0)).disjointUnion (outputConsumers os fun n => v (n + 1))

section Probes

variable {L : Location S} {i : StableSite} {os : List StableSite} {Φ : RawConstellation signature}
  {v : Nat → Term signature}

/-- **The `m`-th consumer at the outputs** (support; ledger S0.pres). -/
theorem outputConsumers_apply (os : List StableSite) (w : Nat → Term signature) (m : Nat) :
    outputConsumers os w m = if hm : m < os.length then
      some (unaryStar (LocalisedStellar.siteRay true (os[m]'hm) (w m))) else none := by
  unfold outputConsumers RawConstellation.ofList
  by_cases hm : m < os.length
  · rw [dite_eq_left hm, List.getElem?_eq_getElem (by simpa using hm), List.getElem_ofFn]
    rfl
  · rw [dite_eq_right hm, List.getElem?_eq_none (by simp; omega)]

/-- **The stars of the consumers at the outputs** (support; ledger S0.pres). -/
theorem occurs_outputConsumers {w : Nat → Term signature} {m : Nat} :
    Occurs (outputConsumers os w) m ↔ m < os.length := by
  unfold Occurs
  rw [outputConsumers_apply]
  by_cases hm : m < os.length
  · rw [dite_eq_left hm]
    exact iff_of_true rfl hm
  · rw [dite_eq_right hm]
    exact iff_of_false (by simp) hm

/-- **The rays of the consumers at the outputs** (support; ledger S0.pres). -/
theorem rayRef_outputConsumers {w : Nat → Term signature} {m p : Nat} {r : Term signature}
    (h : (outputConsumers os w).rayRef m p = some r) :
    p = 0 ∧ ∃ hm : m < os.length, r = LocalisedStellar.siteRay true (os[m]'hm) (w m) := by
  have hm : m < os.length := occurs_outputConsumers.mp (RawConstellation.isSome_of_rayRef h)
  have hs : outputConsumers os w m =
      some (unaryStar (LocalisedStellar.siteRay true (os[m]'hm) (w m))) := by
    rw [outputConsumers_apply, dite_eq_left hm]
  rw [LocalisedStellar.rayRef_of_some hs] at h
  split at h
  · rename_i hp
    have hp' : p = 0 := by
      have : p < 1 := hp
      omega
    exact ⟨hp', hm, (Option.some.inj h).symm⟩
  · cases h

/-- **The ray of the `m`-th consumer** (support; ledger S0.pres). -/
theorem rayRef_outputConsumers_of_lt {w : Nat → Term signature} {m : Nat} (hm : m < os.length) :
    (outputConsumers os w).rayRef m 0 =
      some (LocalisedStellar.siteRay true (os[m]'hm) (w m)) := by
  have hs : outputConsumers os w m =
      some (unaryStar (LocalisedStellar.siteRay true (os[m]'hm) (w m))) := by
    rw [outputConsumers_apply, dite_eq_left hm]
  rw [LocalisedStellar.rayRef_of_some hs]
  rfl

/-- **The rays of `Φ ⊎ jointProbe i os v`** (support; ledger S0.pres): `Φ`'s at the even stars,
the point's at `(1, 0)`, and the `m`-th consumer's at `(4m + 3, 0)`. -/
theorem rayRef_jointPair {n p : Nat} {r : Term signature}
    (h : (pairUnion Φ (jointProbe i os v)).rayRef n p = some r) :
    (n % 2 = 0 ∧ Φ.rayRef (n / 2) p = some r) ∨
      (n = 1 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i (v 0)) ∨
      ∃ m, n = 4 * m + 3 ∧ p = 0 ∧ ∃ hm : m < os.length,
        r = LocalisedStellar.siteRay true (os[m]'hm) (v (m + 1)) := by
  rw [rayRef_pairUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    rcases LocalisedStellar.rayRef_oneRay_union h with ⟨h0, rfl, rfl⟩ | ⟨hm, h1⟩
    · exact .inr (.inl ⟨by omega, rfl, rfl⟩)
    · obtain ⟨rfl, hm', rfl⟩ := rayRef_outputConsumers h1
      exact .inr (.inr ⟨n / 2 / 2, by omega, rfl, hm', rfl⟩)

/-- **The point's ray, at `(1, 0)`** (support; ledger S0.pres). -/
theorem rayRef_jointPair_point :
    (pairUnion Φ (jointProbe i os v)).rayRef 1 0 =
      some (LocalisedStellar.siteRay false i (v 0)) :=
  (rayRef_pairUnion_odd Φ _ 0 0).trans LocalisedStellar.rayRef_oneRay_union_zero

/-- **The `m`-th consumer's ray, at `(4m + 3, 0)`** (support; ledger S0.pres). -/
theorem rayRef_jointPair_consumer {m : Nat} (hm : m < os.length) :
    (pairUnion Φ (jointProbe i os v)).rayRef (4 * m + 3) 0 =
      some (LocalisedStellar.siteRay true (os[m]'hm) (v (m + 1))) := by
  rw [show 4 * m + 3 = 2 * (2 * m + 1) + 1 by omega, rayRef_pairUnion_odd, jointProbe,
    LocalisedStellar.rayRef_oneRay_union_odd]
  exact rayRef_outputConsumers_of_lt hm

/-- **The stars of `Φ ⊎ jointProbe i os v`** (support; ledger S0.pres). -/
theorem occurs_jointPair {n : Nat} (h : Occurs (pairUnion Φ (jointProbe i os v)) n) :
    (n % 2 = 0 ∧ Occurs Φ (n / 2)) ∨ n = 1 ∨ ∃ m, n = 4 * m + 3 ∧ m < os.length := by
  rcases occurs_pairUnion_cases h with h0 | ⟨hn, h1⟩
  · exact .inl h0
  · rcases occurs_pairUnion_cases h1 with ⟨hm, h2⟩ | ⟨hm, h2⟩
    · have := RawConstellation.ofList_isSome_iff.mp h2
      simp only [List.length_singleton] at this
      exact .inr (.inl (by omega))
    · exact .inr (.inr ⟨n / 2 / 2, by omega, occurs_outputConsumers.mp h2⟩)

/-- **The partners of `Φ ⊎ jointProbe i os v`** (support; ledger S0.duality), for `Φ` of the shape
at pairwise distinct sites: an input ray of `Φ` and the point's ray, or a ray of `Φ` at the `m`-th
output and the `m`-th consumer's ray, each way round. -/
theorem partnerC_jointPair (hsites : (i :: os).Nodup) (hf : JointShape i os Φ) {n p n' q : Nat}
    (h : PartnerC L (pairUnion Φ (jointProbe i os v)) n p n' q) :
    (n % 2 = 0 ∧ (∃ π, Φ.rayRef (n / 2) p = some (LocalisedStellar.siteRay true i π)) ∧
        n' = 1 ∧ q = 0) ∨
      (n = 1 ∧ p = 0 ∧ n' % 2 = 0 ∧
        ∃ π, Φ.rayRef (n' / 2) q = some (LocalisedStellar.siteRay true i π)) ∨
      (n % 2 = 0 ∧ ∃ m, ∃ hm : m < os.length,
        (∃ t, Φ.rayRef (n / 2) p = some (LocalisedStellar.siteRay false (os[m]'hm) t)) ∧
          n' = 4 * m + 3 ∧ q = 0) ∨
      (∃ m, ∃ hm : m < os.length, n = 4 * m + 3 ∧ p = 0 ∧ n' % 2 = 0 ∧
        ∃ t, Φ.rayRef (n' / 2) q = some (LocalisedStellar.siteRay false (os[m]'hm) t)) := by
  have hio : i ∉ os := (List.nodup_cons.mp hsites).1
  have hnd : os.Nodup := (List.nodup_cons.mp hsites).2
  obtain ⟨xr, yr, hx, hy, c, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
  rcases rayRef_jointPair hx with ⟨hn, hx'⟩ | ⟨rfl, rfl, he⟩ | ⟨m, rfl, rfl, hm, he⟩ <;>
    rcases rayRef_jointPair hy with ⟨hn', hy'⟩ | ⟨rfl, rfl, he'⟩ | ⟨m', rfl, rfl, hm', he'⟩
  · exfalso
    rcases hf.sign hx' with ⟨rfl, rfl⟩ | ⟨rfl, hℓ⟩ <;>
      rcases hf.sign hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
    · exact hio h2
    · exact hio (h2 ▸ hℓ)
    · cases h1
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = true := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inl ⟨hn, ⟨t, hx'⟩, rfl, rfl⟩
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = false := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inr (.inr (.inl ⟨hn, m', hm', ⟨t, hx'⟩, rfl, rfl⟩))
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inl ⟨rfl, rfl, hn', u, hy'⟩)
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2
  · obtain ⟨-, h1, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨-, h2, -⟩ := LocalisedStellar.siteRay_inj he'
    exact absurd (h1 ▸ h2 ▸ List.getElem_mem hm') hio
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inr (.inr (.inr ⟨m, hm, rfl, rfl, hn', u, hy'⟩))
  · obtain ⟨-, h1, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨-, h2, -⟩ := LocalisedStellar.siteRay_inj he'
    exact absurd (h2 ▸ h1 ▸ List.getElem_mem hm) hio
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2

/-- **The input ray of a star of `Φ` and the point's ray are partners** (support; ledger
S0.duality). -/
theorem partnerC_jointPair_input (hct : L.IsCaseTyped i) (hv0 : PlainTerm (v 0)) {k p : Nat}
    {π : Term signature} (h : Φ.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (hπ : PlainTerm π) : PartnerC L (pairUnion Φ (jointProbe i os v)) (2 * k) p 1 0 :=
  ⟨_, _, (rayRef_pairUnion_even Φ _ k p).trans h, rayRef_jointPair_point, true, i, π, v 0, rfl, rfl,
    hπ, hv0, .inl hct⟩

/-- **A ray of a star of `Φ` at the `m`-th output and the `m`-th consumer's ray are partners**
(support; ledger S0.duality). -/
theorem partnerC_jointPair_output {m : Nat} (hm : m < os.length) (hct : L.IsCaseTyped (os[m]'hm))
    (hvm : PlainTerm (v (m + 1))) {k p : Nat} {t : Term signature}
    (h : Φ.rayRef k p = some (LocalisedStellar.siteRay false (os[m]'hm) t)) (ht : PlainTerm t) :
    PartnerC L (pairUnion Φ (jointProbe i os v)) (2 * k) p (4 * m + 3) 0 :=
  ⟨_, _, (rayRef_pairUnion_even Φ _ k p).trans h, rayRef_jointPair_consumer hm, false, _, t, _, rfl,
    rfl, ht, hvm, .inl hct⟩

/-- **The rays of the probe** (support; ledger S0.pres): the point's at `0`, the consumers' at the
odd stars. -/
theorem rayRef_jointProbe {m p : Nat} {r : Term signature}
    (h : (jointProbe i os v).rayRef m p = some r) :
    (m = 0 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i (v 0)) ∨
      (m % 2 = 1 ∧ p = 0 ∧ ∃ hm : m / 2 < os.length,
        r = LocalisedStellar.siteRay true (os[m / 2]'hm) (v (m / 2 + 1))) := by
  rcases LocalisedStellar.rayRef_oneRay_union h with h0 | ⟨hm, h1⟩
  · exact .inl h0
  · obtain ⟨rfl, hlt, rfl⟩ := rayRef_outputConsumers h1
    exact .inr ⟨hm, rfl, hlt, rfl⟩

/-- **The probe's `+` rays are its consumers'** (support; ledger S0.H3c). -/
theorem holdsPlusAt_jointProbe {m : Nat} {d : StableSite} :
    HoldsPlusAt (jointProbe i os v) m d ↔
      m % 2 = 1 ∧ ∃ hm : m / 2 < os.length, d = os[m / 2]'hm := by
  constructor
  · rintro ⟨p, u, h⟩
    rcases rayRef_jointProbe h with ⟨-, -, he⟩ | ⟨hm, -, hlt, he⟩
    · cases (LocalisedStellar.siteRay_inj he).1
    · exact ⟨hm, hlt, (LocalisedStellar.siteRay_inj he).2.1⟩
  · rintro ⟨hm, hlt, rfl⟩
    have e : 2 * (m / 2) + 1 = m := by omega
    have h := LocalisedStellar.rayRef_oneRay_union_odd (c := false) (ℓ := i) (s := v 0)
      (Φ := outputConsumers os fun n => v (n + 1)) (m / 2) 0
    rw [e] at h
    exact ⟨0, _, h.trans (rayRef_outputConsumers_of_lt hlt)⟩

/-- **The probe has no split** (support; ledger S0.H3c): its consumers are at distinct sites. -/
theorem not_isAlternative_jointProbe (hnd : os.Nodup) {m : Nat} {d : StableSite} :
    ¬ IsAlternative L (jointProbe i os v) m d := by
  rintro ⟨-, hm, m', hne, hm'⟩
  obtain ⟨h1, hlt, rfl⟩ := holdsPlusAt_jointProbe.mp hm
  obtain ⟨h1', hlt', he⟩ := holdsPlusAt_jointProbe.mp hm'
  have := (List.Nodup.getElem_inj hnd).mp he
  omega

/-- **The probe's splits are well-shaped** (support; ledger S0.H3c): it has none. -/
theorem splitsWellShaped_jointProbe (hnd : os.Nodup) :
    SplitsWellShaped L (jointProbe i os v) where
  oneGuard _ _ h := absurd h (not_isAlternative_jointProbe hnd)
  disjoint _ _ _ h := absurd h (not_isAlternative_jointProbe hnd)
  oneSplit _ _ _ h := absurd h (not_isAlternative_jointProbe hnd)
  even _ _ _ _ _ h := absurd h (not_isAlternative_jointProbe hnd)

/-- **A star of the probe is no alternative** (support; ledger S0.H3c). -/
theorem not_altIn_jointPair_odd (hnd : os.Nodup) {n : Nat} (hn : n % 2 = 1) (d : StableSite) :
    ¬ AltIn L Φ (jointProbe i os v) n d := by
  rintro (⟨h0, -⟩ | ⟨-, h⟩)
  · omega
  · exact not_isAlternative_jointProbe hnd h

/-- **One split per star of the pair** (support; ledger S0.H3c). -/
theorem oneSplit_jointPair (hnd : os.Nodup) (hfs : SplitsWellShaped L Φ) :
    OneSplit L Φ (jointProbe i os v) := by
  rintro k d d' (⟨-, hd⟩ | ⟨-, hd⟩) (⟨-, hd'⟩ | ⟨-, hd'⟩)
  · exact hfs.oneSplit _ _ _ hd hd'
  · exact absurd hd' (not_isAlternative_jointProbe hnd)
  · exact absurd hd (not_isAlternative_jointProbe hnd)
  · exact absurd hd (not_isAlternative_jointProbe hnd)

/-- **H3_c holds on the pair** (support; ledger S0.H3c): `Φ`'s splits and the probe's (none) are
well-shaped; the partners of the rays of one key are one probe ray, or rays of `Φ` at one signed
site, which share their labels; and no ray has two partners in one star. -/
theorem h3c_jointPair (hsites : (i :: os).Nodup) (hcti : L.IsCaseTyped i)
    (hf : JointShape i os Φ) (hfs : SplitsWellShaped L Φ) : H3c L Φ (jointProbe i os v) := by
  have hio : i ∉ os := (List.nodup_cons.mp hsites).1
  have hnd : os.Nodup := (List.nodup_cons.mp hsites).2
  have hs := oneSplit_jointPair (L := L) (i := i) (Φ := Φ) (v := v) hnd hfs
  refine ⟨hfs, splitsWellShaped_jointProbe hnd, ?_, ?_⟩
  · intro k p k' p' j q j' q' K K₁ K₂ hK hK' hP hP' hK₁ hK₂
    suffices hl : SameVertexLabel L Φ (jointProbe i os v) j j' ∧
        SameEndLabel L Φ (jointProbe i os v) j q j' q' from
      skelOf_unique hs (skelOf_of_sameLabels hK₁ hl.1 hl.2) hK₂
    obtain ⟨x, y, hx, hy, b, ℓ, t, u, rfl, rfl, -, -, -⟩ := hP
    obtain ⟨x', y', hx', hy', b', ℓ', t', u', rfl, rfl, -, -, -⟩ := hP'
    obtain ⟨rfl, rfl⟩ := sign_site_eq_of_skelOf hK hK' hx hx'
    rcases rayRef_jointPair hy with ⟨hj, hy₁⟩ | ⟨rfl, rfl, he⟩ | ⟨m, rfl, rfl, hm, he⟩ <;>
      rcases rayRef_jointPair hy' with ⟨hj', hy₁'⟩ | ⟨rfl, rfl, he'⟩ | ⟨m', rfl, rfl, hm', he'⟩
    · have hjo : Occurs Φ (j / 2) := RawConstellation.isSome_of_rayRef hy₁
      have hjo' : Occurs Φ (j' / 2) := RawConstellation.isSome_of_rayRef hy₁'
      rw [show j = 2 * (j / 2) by omega, show j' = 2 * (j' / 2) by omega]
      exact ⟨sameVertexLabel_joint hcti hf hjo hjo',
        (sameEndLabel_joint_iff hcti hf hjo hjo' hy₁ hy₁').mpr ⟨rfl, rfl⟩⟩
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb, hℓ] at hy₁
      rcases hf.sign hy₁ with ⟨h1, -⟩ | ⟨-, h2⟩
      · cases h1
      · exact hio h2
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb, hℓ] at hy₁
      rcases hf.sign hy₁ with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hio (h2 ▸ List.getElem_mem hm')
      · cases h1
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hb, hℓ] at hy₁'
      rcases hf.sign hy₁' with ⟨h1, -⟩ | ⟨-, h2⟩
      · cases h1
      · exact hio h2
    · exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
    · exfalso
      obtain ⟨hb, -, -⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨hb', -, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb] at hb'
      cases hb'
    · exfalso
      obtain ⟨hb, hℓ, -⟩ := LocalisedStellar.siteRay_inj he
      rw [hb, hℓ] at hy₁'
      rcases hf.sign hy₁' with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact hio (h2 ▸ List.getElem_mem hm)
      · cases h1
    · exfalso
      obtain ⟨hb, -, -⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨hb', -, -⟩ := LocalisedStellar.siteRay_inj he'
      rw [hb] at hb'
      cases hb'
    · obtain ⟨-, hℓ, -⟩ := LocalisedStellar.siteRay_inj he
      obtain ⟨-, hℓ', -⟩ := LocalisedStellar.siteRay_inj he'
      have hmm : m = m' := (List.Nodup.getElem_inj hnd).mp (hℓ.symm.trans hℓ')
      subst hmm
      exact ⟨fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  · intro k p j q q' h h'
    obtain ⟨x, y, hx, hy, b, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
    obtain ⟨x', y', hx', hy', hxy'⟩ := h'
    rw [hx] at hx'
    obtain rfl := Option.some.inj hx'
    obtain ⟨u', rfl, -, -, -⟩ := hxy'.of_siteRay rfl
    rcases rayRef_jointPair hy with ⟨hj, hy₁⟩ | ⟨hj, hq, -⟩ | ⟨m, hj, hq, -⟩ <;>
      rcases rayRef_jointPair hy' with ⟨hj', hy₁'⟩ | ⟨hj', hq', -⟩ | ⟨m', hj', hq', -⟩
    · exact hf.uniq hy₁ hy₁'
    all_goals omega

end Probes

/-! ## A skeleton shaped like a star is a forest -/

section StarForest

variable {L : Location S} {M T : RawConstellation signature}

/-- **A skeleton whose links all join a centre vertex to leaves, each leaf with one linked key
linked once, is a forest** (support; ledger S0.H3c): a walk that does not go back reaches a leaf
and must stop there, so it cannot close. -/
theorem skeletonForest_of_star {V₀ : VertexLabel}
    (hcenter : ∀ K K', SkelLink L M T K K' →
      (K.vertex = V₀ ∧ K'.vertex ≠ V₀) ∨ (K.vertex ≠ V₀ ∧ K'.vertex = V₀))
    (hleaf : ∀ K K' K'' K''', SkelLink L M T K K' → SkelLink L M T K'' K''' →
      K.vertex ≠ V₀ → K''.vertex = K.vertex → K'' = K ∧ K''' = K') :
    SkeletonForest L M T := by
  intro V ds hw
  match ds, hw with
  | [d], hw =>
      obtain ⟨hl, h1, h2⟩ := hw
      rcases hcenter _ _ hl with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact e2 (h2.trans (h1.symm.trans e1))
      · exact e1 (h1.trans (h2.symm.trans e2))
  | [(A, B), (A', B')], hw =>
      obtain ⟨hl, h1, hv, hb, hl', -, h2⟩ := hw
      by_cases hB : B.vertex = V₀
      · have hA : A.vertex ≠ V₀ := by
          rcases hcenter _ _ hl with ⟨e1, e2⟩ | ⟨e1, -⟩
          · exact absurd hB e2
          · exact e1
        obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl (hl'.symm) hA (h2.trans h1.symm)
        exact hb (Prod.ext e₂ e₁)
      · obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl.symm hl' hB hv
        exact hb (Prod.ext e₁ e₂)
  | (A, B) :: (A', B') :: (A'', B'') :: ds, hw =>
      obtain ⟨hl, -, hv, hb, hl', -, hv', hb', hrest⟩ := hw
      have hl'' : SkelLink L M T A'' B'' := by
        cases ds with
        | nil => exact hrest.1
        | cons _ _ => exact hrest.1
      by_cases hB : B.vertex = V₀
      · have hB' : B'.vertex ≠ V₀ := by
          rcases hcenter _ _ hl' with ⟨-, e2⟩ | ⟨e1, -⟩
          · exact e2
          · exact absurd (hv.trans hB) e1
        obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl'.symm hl'' hB' hv'
        exact hb' (Prod.ext e₁ e₂)
      · obtain ⟨e₁, e₂⟩ := hleaf _ _ _ _ hl.symm hl' hB hv
        exact hb (Prod.ext e₁ e₂)

end StarForest

end TranscendentalSyntax.MLL.CaseTyped
