import Experiments.CaseTyped.ProductCopyLaw

/-!
# R_c⁺: the copy law on the nose and up to erasure (VDT's R1 and R2)

(Module docstring: to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Terms, rays and stars -/

/-- **A coloured site ray is one ray up to site only with itself** (support; ledger S0.interface):
`~ps` forgets the sites of plain rays only. -/
theorem eq_of_sameRayUpToSite_siteRay {c : Bool} {ℓ : StableSite} {w x : Term signature}
    (h : LocalisedStellar.SameRayUpToSite (LocalisedStellar.siteRay c ℓ w) x) :
    x = LocalisedStellar.siteRay c ℓ w := by
  rcases h with h | ⟨ℓ₁, ℓ₂, u, hu, h₁, -⟩
  · exact h.symm
  · exact absurd (h₁ ▸ LocalisedStellar.plainTerm_unaryApp hu) LocalisedStellar.siteRay_not_plain

/-- **Two stars of one shape whose rays are all site rays, with payloads matched by a permutation of
the variables, are variants** (support; ledger S0.pres): the rays matched by their signed site. -/
theorem variant_of_starShape_sites {i : StableSite} {os : List StableSite}
    {s s' : RawStar signature} (h : StarShape i os s) (h' : StarShape i os s')
    (hsite : ∀ j, IsSiteRayPos s j) (hsite' : ∀ j, IsSiteRayPos s' j) (ν : VariablePermutation)
    (hpay : ∀ j j' c ℓ w w', s.2 j = LocalisedStellar.siteRay c ℓ w →
      s'.2 j' = LocalisedStellar.siteRay c ℓ w' → Term.rename ν.forward w = w') :
    s.Variant s' := by
  obtain ⟨e, he⟩ := h.evenProfiles h'
  refine ⟨⟨fun j => (e.forward ⟨j, hsite j⟩).1, fun j' => (e.backward ⟨j', hsite' j'⟩).1,
    fun j => ?_, fun j' => ?_⟩, ν, fun j => ?_⟩
  · show (e.backward ⟨(e.forward ⟨j, hsite j⟩).1, hsite' _⟩).1 = j
    rw [show (⟨(e.forward ⟨j, hsite j⟩).1, hsite' _⟩ : {p // IsSiteRayPos s' p}) =
      e.forward ⟨j, hsite j⟩ from rfl, e.leftInv]
  · show (e.forward ⟨(e.backward ⟨j', hsite' j'⟩).1, hsite _⟩).1 = j'
    rw [show (⟨(e.backward ⟨j', hsite' j'⟩).1, hsite _⟩ : {p // IsSiteRayPos s p}) =
      e.backward ⟨j', hsite' j'⟩ from rfl, e.rightInv]
  · obtain ⟨c, ℓ, w, hw⟩ := hsite j
    obtain ⟨w', hw'⟩ := (he ⟨j, hsite j⟩ c ℓ).mp ⟨w, hw⟩
    show Term.rename ν.forward (s.2 j) = s'.2 (e.forward ⟨j, hsite j⟩).1
    rw [hw, hw', LocalisedStellar.rename_siteRay, hpay _ _ c ℓ w w' hw hw']

/-- **Matched rays of `~ps` carry renamed payloads at each signed site** (support; ledger
S0.interface): a ray `±ℓ(w)` of the first star is matched to the second star's ray at `(±, ℓ)`, whose
payload is `w` renamed. -/
theorem payload_of_sameRayUpToSite {i : StableSite} {os : List StableSite}
    {s s' : RawStar signature} (h' : StarShape i os s') {π : Fin s.1 → Fin s'.1} {ν : Nat → Nat}
    (hπ : ∀ j, LocalisedStellar.SameRayUpToSite (Term.rename ν (s.2 j)) (s'.2 (π j)))
    {j : Fin s.1} {c : Bool} {ℓ : StableSite} {w : Term signature}
    (hj : s.2 j = LocalisedStellar.siteRay c ℓ w) {j' : Fin s'.1} {w' : Term signature}
    (hj' : s'.2 j' = LocalisedStellar.siteRay c ℓ w') : w' = Term.rename ν w := by
  have h1 := hπ j
  rw [hj, LocalisedStellar.rename_siteRay] at h1
  have h2 := eq_of_sameRayUpToSite_siteRay h1
  rw [h'.uniq h2 hj'] at h2
  exact (LocalisedStellar.siteRay_inj (hj'.symm.trans h2)).2.2

/-! ## Stars up to the sites of their plain rays -/

/-- **Variants stay variants with the sites of plain rays forgotten** (support; ledger
S0.interface). -/
theorem variant_mapRays_forgetSite {e e' : RawStar signature} (h : e.Variant e') :
    (e.mapRays LocalisedStellar.forgetSite).Variant (e'.mapRays LocalisedStellar.forgetSite) := by
  obtain ⟨π, ν, hν⟩ := h
  refine ⟨π, ν, fun i => ?_⟩
  exact (LocalisedStellar.rename_forgetSite ν.forward (e.2 i)).trans
    (congrArg LocalisedStellar.forgetSite (hν i))

/-- **A ray whose site, if plain, is forgotten is a coloured site ray only if it was one** (support;
ledger S0.interface). -/
theorem eq_siteRay_of_forgetSite {y w : Term signature} {c : Bool} {ℓ : StableSite}
    (h : LocalisedStellar.forgetSite y = LocalisedStellar.siteRay c ℓ w) :
    y = LocalisedStellar.siteRay c ℓ w := by
  by_cases hp : PlainTerm y
  · have := LocalisedStellar.plainTerm_forgetSite_iff.mpr hp
    rw [h] at this
    exact absurd this LocalisedStellar.siteRay_not_plain
  · rwa [LocalisedStellar.forgetSite_of_not_plain hp] at h

/-- **Under a variant of the forgotten stars, a site ray goes to a site ray of its signed site, its
payload renamed** (support; ledger S0.interface). -/
theorem siteRay_of_forgotten_variant {e e' : RawStar signature}
    {π : IndexBijection (Fin e.1) (Fin e'.1)} {ν : VariablePermutation}
    (hν : ∀ i, Term.rename ν.forward (LocalisedStellar.forgetSite (e.2 i)) =
      LocalisedStellar.forgetSite (e'.2 (π.forward i)))
    {i : Fin e.1} {c : Bool} {ℓ : StableSite} {w : Term signature}
    (hi : e.2 i = LocalisedStellar.siteRay c ℓ w) :
    e'.2 (π.forward i) = LocalisedStellar.siteRay c ℓ (Term.rename ν.forward w) := by
  have h := hν i
  rw [hi, LocalisedStellar.forgetSite_of_not_plain LocalisedStellar.siteRay_not_plain,
    LocalisedStellar.rename_siteRay] at h
  exact eq_siteRay_of_forgetSite h.symm

/-- **A ray of a star with some rays kept is a ray of the star that is kept** (support; ledger
S0.interface). -/
theorem starKeep_ray {P : Term signature → Prop} {s : RawStar signature}
    (j : Fin (LocalisedStellar.starKeep P s).1) :
    ∃ i, (LocalisedStellar.starKeep P s).2 j = s.2 i ∧ P (s.2 i) := by
  classical
  have h : (LocalisedStellar.starKeep P s).2 j ∈
      (List.ofFn s.2).filter fun t => decide (P t) := List.getElem_mem _
  obtain ⟨hmem, hP⟩ := List.mem_filter.mp h
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
  exact ⟨i, hi.symm, by rw [hi]; exact of_decide_eq_true hP⟩

/-- **A kept ray of a star is a ray of the star with some rays kept** (support; ledger
S0.interface). -/
theorem exists_starKeep_ray {P : Term signature → Prop} {s : RawStar signature} {i : Fin s.1}
    (hi : P (s.2 i)) : ∃ j, (LocalisedStellar.starKeep P s).2 j = s.2 i := by
  classical
  have h : s.2 i ∈ (List.ofFn s.2).filter fun t => decide (P t) :=
    List.mem_filter.mpr ⟨List.mem_ofFn.mpr ⟨i, rfl⟩, decide_eq_true hi⟩
  obtain ⟨j, hj, hji⟩ := List.mem_iff_getElem.mp h
  exact ⟨⟨j, hj⟩, hji⟩

/-! ## Counting free ports -/

/-- **The number of free ports, from their vertices and positions listed once each** (support;
ledger S0.exec). -/
theorem LinkDiagram.length_freePorts_eq {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (L : List (Fin δ.graph.vertexCount × Nat)) (hL : L.Nodup)
    (hmem : ∀ v p, (∃ q ∈ δ.freePorts, q.1 = v ∧ q.2.val = p) ↔ (v, p) ∈ L) :
    δ.freePorts.length = L.length := by
  have hnd : (δ.freePorts.map fun q => (q.1, q.2.val)).Nodup :=
    List.Pairwise.map _ (fun q q' hne h => hne (δ.port_ext (congrArg Prod.fst h)
      (congrArg Prod.snd h))) δ.nodup_freePorts
  have hperm : (δ.freePorts.map fun q => (q.1, q.2.val)).Perm L :=
    (List.perm_ext_iff_of_nodup hnd hL).mpr fun x => by
      rw [List.mem_map]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact (hmem q.1 q.2.val).mp ⟨q, hq, rfl, rfl⟩
      · intro hx
        obtain ⟨q, hq, h1, h2⟩ := (hmem x.1 x.2).mpr hx
        exact ⟨q, hq, Prod.ext h1 h2⟩
  rw [← hperm.length_eq, List.length_map]

/-- **The size of an output star is its number of free ports** (support; ledger S0.exec). -/
theorem LinkDiagram.outputStar_size {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    (Lcut : StableSite → Prop) : (δ.outputStar u Lcut).1 = δ.freePorts.length :=
  List.length_map _

/-- **Positions but one, at one vertex, listed once each** (support; no ledger item). -/
theorem nodup_pairsBut {α : Type} (v : α) (n q : Nat) :
    (((List.range n).erase q).map fun p => (v, p)).Nodup :=
  List.Pairwise.map _ (fun _ _ hab h => hab (Prod.mk.inj h).2) (List.nodup_range.erase q)

theorem mem_pairsBut {α : Type} {v w : α} {n q p : Nat} :
    (w, p) ∈ ((List.range n).erase q).map (fun p => (v, p)) ↔ w = v ∧ p ≠ q ∧ p < n := by
  rw [List.mem_map]
  constructor
  · rintro ⟨p', hp', he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    rw [List.nodup_range.mem_erase_iff, List.mem_range] at hp'
    exact ⟨rfl, hp'⟩
  · rintro ⟨rfl, hpq, hpn⟩
    exact ⟨p, List.nodup_range.mem_erase_iff.mpr ⟨hpq, List.mem_range.mpr hpn⟩, rfl⟩

theorem length_pairsBut {α : Type} (v : α) {n q : Nat} (hq : q < n) :
    (((List.range n).erase q).map fun p => (v, p)).length = n - 1 := by
  rw [List.length_map, List.length_erase_of_mem (List.mem_range.mpr hq), List.length_range]

/-- **A position below a star's size has a ray** (support; no ledger item). -/
theorem rayRef_of_lt {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (hs : Φ k = some s) {p : Nat} (hp : p < s.1) : Φ.rayRef k p = some (s.2 ⟨p, hp⟩) := by
  rw [rayRef_eq_rayAt hs]
  exact starRayAt_val s ⟨p, hp⟩

theorem lt_of_rayRef {Φ : RawConstellation signature} {k : Nat} {s : RawStar signature}
    (hs : Φ k = some s) {p : Nat} {x : Term signature} (h : Φ.rayRef k p = some x) : p < s.1 := by
  rw [rayRef_eq_rayAt hs] at h
  obtain ⟨i, -, rfl⟩ := exists_of_starRayAt h
  exact i.isLt

/-- **A ray at a vertex's star gives a port** (support; ledger S0.exec). -/
theorem LinkDiagram.exists_port_of_rayRef {X : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram X R) (v : Fin δ.graph.vertexCount) {p : Nat} {x : Term signature}
    (h : X.rayRef (δ.map.vertex v) p = some x) :
    ∃ i : Fin (δ.starAt v).1, i.val = p ∧ (δ.starAt v).2 i = x := by
  rw [rayRef_eq_rayAt (Option.some_get (δ.map.vertexDefined v)).symm] at h
  obtain ⟨i, hi, hip⟩ := exists_of_starRayAt h
  exact ⟨i, hip, hi⟩

end TranscendentalSyntax.MLL.CaseTyped
