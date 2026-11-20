import TranscendentalSyntax.DerivationTransport
import TranscendentalSyntax.LinearCutTransport
import TranscendentalSyntax.LocatedDenotationalCut

/-!
# The located denotational cut for derivation-generated inputs, with `Δ` empty

#58's C3 programme, after #322's review (sections 1 and 5): #322's conditional cut
`cut_mem_of_transport` with every hypothesis discharged for actual derivation-generated premises.
A reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's linear base (finite
support, at most one partner for each ray, finitely many correct saturated classes; the
counting-classes reading), over #302's located bases. No source item states it.

**The theorem** (`LocatedBasis.cut_mem_of_derivations`). Let `Ω` be a located basis of the linear
base that is flip-closed (#317) and realises every atomic axiom (#303). Let `d'` be a cut-free
MLL+MIX derivation of `⊢ A, Γ` (#321's `Derivation`), placed at `(A, (k, ε)) :: Θ_Γ`, a placement
at pairwise apart addresses whose `Γ` addresses avoid the index `m`, and `P` its links' vehicle;
let `d` be a cut-free derivation of `⊢ A^⊥` (so `Δ` is empty), `Q` its vehicle placed at
`(m, ε)`, `k ≠ m`, and `K_A = cutWiring A k m`. Then `Ex(P ⊎ K_A ⊎ Q)` lies in `⟦Θ_Γ⟧`, the
interpretation of `Γ` at its placed addresses. At the roots (`cut_mem_of_derivations_root`): `P`
the vehicle of `d'`, `A` at `(0, ε)`, `Γ` at `(1, ε)`, …, and `m` past `Γ`'s indices.

**The hypotheses of #322's theorem, discharged.**
- *Membership of the left premise*: #321's `links_mem` at the placement.
- *Transported membership*: `DerivationTransport`'s `LocatedBasis.transport_mem` (flip-closure,
  the multi-star transport and placement-parametric soundness).
- *Objectivity and one variable*: every star is a binary star of rays `±ℓ(X)` (`ofPairs`).
- *Location*: `K_A ⊎ Q` is at the interface sites (`interfaceSites`), apart from `Γ`'s.
- *Finite support and at most one partner*: `P ⊎ K_A ⊎ Q` is one list of binary stars whose signed
  sites are pairwise distinct: `P`'s ends are the placement's leaves, positive, each once
  (`placedLeaves_nodup`); `Q`'s are `A^⊥`'s leaves at `m`, positive; `K_A`'s are negative.
- *Consumption of `A`'s sites and the interface*: each positive leaf of `A` at `k` meets its cut
  star, each cut star meets `P` at `k` and `Q` at `m`.
No correctness or acyclicity of the cut structure is assumed: `cut_mem_of_transport` asks for none,
its finiteness of classes coming from the membership of `P` and of the transport.

**What is not claimed.** `Δ` non-empty (not attempted); arbitrary members of `⟦⊢ A, Γ⟧` or
`⟦A^⊥⟧` in place of derivation vehicles; `⟦⊢ Γ⟧` at the root indices `0, 1, …`, as no reindexing
from `Γ`'s placed addresses is proved; freezing's hypotheses are those of #322's argument (`op`-closed
selection, colour-separated locations, objective one-variable inputs), met here, not removed. Not
cut elimination, not a syntactic cut rule with a reduction, not `Ex(flip R) ≃ flip(Ex R)` in
general, and not ES2022 Thm 6.12 or Thm 4.19.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## The leaves of a placement -/

section Leaves

/-- **The leaves of a placement at pairwise apart addresses are distinct.** -/
theorem placedLeaves_nodup : ∀ {Θ : Placement}, PlacedApart Θ → (placedLeaves Θ).Nodup
  | [], _ => List.nodup_nil
  | (C, w) :: Θ, h => by
      have hs : placedLeaves ((C, w) :: Θ) =
          (routes C).map (fun π => (w.1, w.2 ++ π)) ++ placedLeaves Θ := by
        simp [placedLeaves]
      rw [hs]
      refine List.nodup_append.mpr ⟨?_, placedLeaves_nodup h.tail, ?_⟩
      · rw [routes_eq_leafRoutes]
        exact List.Pairwise.map _ (fun _ _ hne e => hne (List.append_cancel_left (Prod.mk.inj e).2))
          (Formula.leafRoutes_nodup C)
      · intro x hx y hy e
        subst e
        obtain ⟨π, -, rfl⟩ := List.mem_map.mp hx
        obtain ⟨c, hc, hy⟩ := List.mem_flatMap.mp hy
        obtain ⟨π', -, e⟩ := List.mem_map.mp hy
        exact h.head c hc (.address (w.1, w.2 ++ π)) ⟨π, rfl⟩ ⟨π', by rw [← e]⟩

/-- **A leaf of a placement is below one of its addresses.** -/
theorem below_of_mem_placedLeaves {Θ : Placement} {x : SequentVertex} (h : x ∈ placedLeaves Θ) :
    ∃ c ∈ Θ, Below c.2 (.address x) := by
  obtain ⟨c, hc, hx⟩ := List.mem_flatMap.mp h
  obtain ⟨π, -, rfl⟩ := List.mem_map.mp hx
  exact ⟨c, hc, π, rfl⟩

/-- **An address apart from `(k, ε)` has another index.** -/
theorem index_ne_of_apart {k : Nat} {w : SequentVertex} (h : MLL.Apart (Below (k, [])) (Below w)) :
    w.1 ≠ k := fun e => h (.address w) ⟨w.2, by rw [← e]; simp⟩ (below_self w)

end Leaves

/-! ## The cut stars as pairs -/

section CutPairs

theorem mem_pairEnds_cutPairs {k : Nat} {us : List SequentVertex} {x : SignedSite} :
    x ∈ pairEnds (us.map (cutPairAt k)) ↔
      ∃ u ∈ us, x = (false, .address (k, u.2)) ∨ x = (false, .address u) := by
  rw [mem_pairEnds]
  constructor
  · rintro ⟨e, he, hx⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
    exact ⟨u, hu, hx⟩
  · rintro ⟨u, hu, hx⟩
    exact ⟨cutPairAt k u, List.mem_map_of_mem hu, hx⟩

/-- **The cut stars of distinct leaves at `m` have distinct ends**, for `k ≠ m`. -/
theorem pairEnds_cutPairs_nodup {k m : Nat} (hkm : k ≠ m) :
    ∀ {us : List SequentVertex}, (∀ u ∈ us, u.1 = m) → us.Nodup →
      (pairEnds (us.map (cutPairAt k))).Nodup
  | [], _, _ => List.nodup_nil
  | u :: us, hm, hnd => by
      obtain ⟨hu, hnd⟩ := List.nodup_cons.mp hnd
      have hmu := hm u List.mem_cons_self
      have hms : ∀ u ∈ us, u.1 = m := fun u' h => hm u' (List.mem_cons_of_mem _ h)
      have hrest := pairEnds_cutPairs_nodup hkm hms hnd
      have fresh : ∀ (x : SignedSite), (x.2 = .address (k, u.2) ∨ x.2 = .address u) →
          x ∉ pairEnds (us.map (cutPairAt k)) := fun x hx hmem => by
        obtain ⟨u', hu', hx'⟩ := mem_pairEnds_cutPairs.mp hmem
        have h' : x.2 = .address (k, u'.2) ∨ x.2 = .address u' :=
          hx'.elim (fun e => .inl (by rw [e])) (fun e => .inr (by rw [e]))
        exact hu (vertex_eq_of_site hkm hmu (hms u' hu') hx h' ▸ hu')
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨fresh _ (.inr rfl), hrest⟩⟩
      refine List.not_mem_cons_of_ne_of_not_mem ?_ (fresh _ (.inl rfl))
      intro e
      have := (congrArg Prod.fst (StableSite.address.inj (congrArg Prod.snd e))).trans hmu
      exact hkm this

end CutPairs

/-! ## The cut, `Δ` empty -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

namespace LocatedBasis

variable {Ω : LocatedBasis linearBase}

/-- **The located denotational cut for derivation-generated inputs, `Δ` empty** (a reconstruction,
linear base, counting classes, ray-injective execution under `hMGU`). Over a flip-closed located
basis of the linear base realising every atomic axiom: for `d'` a cut-free derivation of `⊢ A, Γ`
placed at `(A, (k, ε)) :: Θ_Γ` (pairwise apart, `Γ`'s addresses not at the index `m`), `d` one of
`⊢ A^⊥` placed at `(m, ε)` and `k ≠ m`, `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦Θ_Γ⟧`, by #322's
`cut_mem_of_transport` with each of its hypotheses proved for these inputs. -/
theorem cut_mem_of_derivations (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {A : Formula}
    {Γ : List Formula} (d' : Derivation (A :: Γ)) (ΘΓ : Placement) (hΓ : ΘΓ.map Prod.fst = Γ)
    {k m : Nat} (hkm : k ≠ m) (hΘ : PlacedApart ((A, (k, [])) :: ΘΓ))
    (hm : ∀ c ∈ ΘΓ, c.2.1 ≠ m) (d : Derivation [A.dual]) :
    (Ω.placed ΘΓ hΘ.tail).carrier (rayInjectiveExecutionRaw hMGU
      ((linkingVehicle (d'.links ((A, (k, [])) :: ΘΓ))).disjointUnion
        ((cutWiring A k m).disjointUnion (linkingVehicle (d.links [(A.dual, (m, []))]))))
      selectStable) := by
  -- The three lists of binary stars.
  let LP := d'.links ((A, (k, [])) :: ΘΓ)
  let LQ := d.links [(A.dual, (m, []))]
  let lK := (A.leafRoutes.map (m, ·)).map (cutPairAt k)
  have hLP : (linkEnds LP).Perm (placedLeaves ((A, (k, [])) :: ΘΓ)) :=
    links_ends d' _ (by simp [hΓ])
  have hLQ : (linkEnds LQ).Perm (A.leafRoutes.map (m, ·)) := linkEnds_perm_leaves d m
  have hleaves : placedLeaves ((A, (k, [])) :: ΘΓ) =
      A.leafRoutes.map (k, ·) ++ placedLeaves ΘΓ := by
    simp [placedLeaves, routes_eq_leafRoutes]
  -- The leaves of `Γ` are at neither `k` nor `m`.
  have hΓidx : ∀ x ∈ placedLeaves ΘΓ, x.1 ≠ k ∧ x.1 ≠ m := fun x hx => by
    obtain ⟨c, hc, hb⟩ := below_of_mem_placedLeaves hx
    have hi : x.1 = c.2.1 := index_of_below hb
    exact ⟨hi ▸ index_ne_of_apart (hΘ.head c hc), hi ▸ hm c hc⟩
  have hPidx : ∀ x ∈ linkEnds LP, x.1 ≠ m := fun x hx => by
    have hx := hLP.subset hx
    rw [hleaves] at hx
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨π, -, rfl⟩ := List.mem_map.mp hx
      exact hkm
    · exact (hΓidx x hx).2
  have hQidx : ∀ y ∈ linkEnds LQ, ∃ π ∈ A.leafRoutes, y = (m, π) := fun y hy => by
    obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp (hLQ.subset hy)
    exact ⟨π, hπ, rfl⟩
  let pos : SequentVertex → SignedSite := fun u => (true, .address u)
  have pos_inj : ∀ {u v : SequentVertex}, pos u = pos v → u = v := fun e =>
    StableSite.address.inj (congrArg Prod.snd e)
  -- The composite as one list.
  let all := LP.map linkPair ++ (lK ++ LQ.map linkPair)
  have hends : pairEnds all =
      (linkEnds LP).map pos ++ (pairEnds lK ++ (linkEnds LQ).map pos) := by
    simp only [all, pairEnds_append, pairEnds_map_linkPair]
    rfl
  have eAll : (ofPairs all).PresentationEquiv
      ((linkingVehicle LP).disjointUnion
        ((cutWiring A k m).disjointUnion (linkingVehicle LQ))) := by
    rw [linkingVehicle_eq_ofPairs, linkingVehicle_eq_ofPairs, cutWiring_eq_ofPairs]
    exact (ofPairsAppend _ _).trans
      ((RawConstellation.PresentationEquiv.refl _).disjointUnion (ofPairsAppend _ _))
  have hmK : ∀ u ∈ A.leafRoutes.map (m, ·), u.1 = m := fun u hu => by
    obtain ⟨π, -, rfl⟩ := List.mem_map.mp hu
    rfl
  have hndK : (pairEnds lK).Nodup := pairEnds_cutPairs_nodup hkm hmK
    (List.Pairwise.map _ (fun _ _ hne e => hne (Prod.mk.inj e).2) (Formula.leafRoutes_nodup A))
  have hndP : ((linkEnds LP).map pos).Nodup :=
    List.Pairwise.map _ (fun _ _ hne e => hne (pos_inj e))
      (hLP.nodup_iff.mpr (placedLeaves_nodup hΘ))
  have hndQ : ((linkEnds LQ).map pos).Nodup :=
    List.Pairwise.map _ (fun _ _ hne e => hne (pos_inj e))
      (hLQ.nodup_iff.mpr (List.Pairwise.map _ (fun _ _ hne e => hne (Prod.mk.inj e).2)
        (Formula.leafRoutes_nodup A)))
  have sign_K : ∀ x ∈ pairEnds lK, x.1 = false := fun x hx => by
    obtain ⟨u, -, hx⟩ := mem_pairEnds_cutPairs.mp hx
    rcases hx with rfl | rfl <;> rfl
  have hnd : (pairEnds all).Nodup := by
    rw [hends]
    refine List.nodup_append.mpr ⟨hndP, List.nodup_append.mpr ⟨hndK, hndQ, ?_⟩, ?_⟩
    · intro x hx y hy e
      subst e
      obtain ⟨u, -, rfl⟩ := List.mem_map.mp hy
      simpa using sign_K _ hx
    · intro x hx y hy e
      subst e
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp hy with hy | hy
      · simpa using sign_K _ hy
      · obtain ⟨v, hv, e⟩ := List.mem_map.mp hy
        obtain ⟨π, -, rfl⟩ := hQidx v hv
        exact hPidx u hu (congrArg Prod.fst (pos_inj e).symm)
  -- The hypotheses of the contextual-test argument.
  have hAG : MLL.Apart (Ω.interp A (k, [])).sites (Ω.placed ΘΓ hΘ.tail).sites :=
    Ω.interp_apart_placed hΘ.tail hΘ.head
  have hP : ((Ω.interp A (k, [])).par (Ω.placed ΘΓ hΘ.tail) hAG).carrier (linkingVehicle LP) :=
    Ω.links_mem (fun i => (Ω.axiomVehicle_mem_iff i).mp (hax i)) d' _ (by simp [hΓ]) hΘ
  have hRloc : stableLocations.LocatedAt (interfaceSites A k m) selectStable
      ((cutWiring A k m).disjointUnion (linkingVehicle LQ)) := by
    rw [cutWiring_eq_ofPairs, linkingVehicle_eq_ofPairs]
    refine Locations.LocatedAt.disjointUnion (locatedAt_ofPairs fun x hx => ?_)
      (locatedAt_ofPairs fun x hx => ?_)
    · obtain ⟨u, hu, hx⟩ := mem_pairEnds_cutPairs.mp hx
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu
      exact ⟨π, hπ, hx.elim (fun e => .inl (by rw [e])) (fun e => .inr (by rw [e]))⟩
    · rw [pairEnds_map_linkPair] at hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨π, hπ, rfl⟩ := hQidx y hy
      exact ⟨π, hπ, .inr rfl⟩
  have hGM : MLL.Apart (Ω.placed ΘΓ hΘ.tail).sites (interfaceSites A k m) := by
    rintro ℓ hG ⟨π, -, hℓ⟩
    obtain ⟨c, hc, hb⟩ := Ω.placed_sites hΘ.tail hG
    have hi := index_of_below hb
    rcases hℓ with rfl | rfl
    · exact index_ne_of_apart (hΘ.head c hc) hi.symm
    · exact hm c hc hi.symm
  have hcons : Consumes (ofPairs all)
      (sitesUnion (Ω.interp A (k, [])).sites (interfaceSites A k m)) := by
    refine consumes_ofPairs fun x hx hC => ?_
    rw [hends] at hx ⊢
    -- Partners in `K_A`, in `P` at `A`'s leaves, in `Q`.
    have inK : ∀ {π : List Branch}, π ∈ A.leafRoutes → (false, StableSite.address (k, π)) ∈ pairEnds lK ∧
        (false, StableSite.address (m, π)) ∈ pairEnds lK := fun hπ =>
      ⟨mem_pairEnds_cutPairs.mpr ⟨(m, _), List.mem_map_of_mem hπ, .inl rfl⟩,
        mem_pairEnds_cutPairs.mpr ⟨(m, _), List.mem_map_of_mem hπ, .inr rfl⟩⟩
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      have hu' := hLP.subset hu
      rw [hleaves] at hu'
      have hk : u.1 = k := by
        rcases hC with hC | ⟨π, -, hℓ⟩
        · exact index_of_below (Ω.interp_below A (k, []) hC)
        · rcases hℓ with hℓ | hℓ
          · exact congrArg Prod.fst (StableSite.address.inj hℓ)
          · exact absurd (congrArg Prod.fst (StableSite.address.inj hℓ)) (hPidx u hu)
      rcases List.mem_append.mp hu' with hu' | hu'
      · obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu'
        exact List.mem_append_right _ (List.mem_append_left _ (inK hπ).1)
      · exact absurd hk (hΓidx u hu').1
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨u, hu, hx⟩ := mem_pairEnds_cutPairs.mp hx
        obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu
        rcases hx with rfl | rfl
        · refine List.mem_append_left _ (List.mem_map.mpr ⟨(k, π), hLP.symm.subset ?_, rfl⟩)
          rw [hleaves]
          exact List.mem_append_left _ (List.mem_map_of_mem hπ)
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨(m, π), hLQ.symm.subset (List.mem_map_of_mem hπ), rfl⟩))
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
        obtain ⟨π, hπ, rfl⟩ := hQidx y hy
        exact List.mem_append_right _ (List.mem_append_left _ (inK hπ).2)
  refine cut_mem_of_transport hMGU hAG hP ?_ ?_ ?_ hRloc hGM ?_ ?_ ?_ ?_
  · rw [linkingVehicle_eq_ofPairs]
    exact objective_ofPairs _
  · rw [cutWiring_eq_ofPairs, linkingVehicle_eq_ofPairs]
    exact RawConstellation.Objective.disjointUnion (objective_ofPairs _) (objective_ofPairs _)
  · rw [linkingVehicle_eq_ofPairs, linkingVehicle_eq_ofPairs, cutWiring_eq_ofPairs]
    exact oneVariable_disjointUnion (oneVariable_ofPairs _)
      (oneVariable_disjointUnion (oneVariable_ofPairs _) (oneVariable_ofPairs _))
  · exact RawConstellation.SupportBelow.exists_of_presentationEquiv eAll (supportBelow_ofPairs _)
  · exact RawConstellation.AtMostOnePartner.of_presentationEquiv eAll (atMostOnePartner_ofPairs hnd)
  · exact Consumes.of_presentationEquiv eAll hcons
  · exact transport_mem hMGU hflip hax A hkm d

/-- **At the roots.** For a derivation `d'` of `⊢ A, Γ` at its root placement (`A` at `(0, ε)`,
`Γ` at `(1, ε)`, …: its vehicle `d'.vehicle`), and `Q` the vehicle of a derivation of `⊢ A^⊥`
placed at `(m, ε)` with `m` past `Γ`'s indices, `Ex(P ⊎ K_A ⊎ Q)` lies in the interpretation of
`Γ` with its formulas at the indices `1, 2, …` (#302's `conclusions` of `Γ` indexed from `1`). Not
`⟦⊢ Γ⟧`, which puts `Γ` at `0, 1, …`: no reindexing is proved. -/
theorem cut_mem_of_derivations_root (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {A : Formula}
    {Γ : List Formula} (d' : Derivation (A :: Γ)) {m : Nat} (hm : Γ.length < m)
    (d : Derivation [A.dual]) :
    (Ω.conclusions (indexed Γ 1) (nodup_indexed Γ 1)).carrier (rayInjectiveExecutionRaw hMGU
      (d'.vehicle.disjointUnion
        ((cutWiring A 0 m).disjointUnion (linkingVehicle (d.links [(A.dual, (m, []))]))))
      selectStable) := by
  have hm' : ∀ c ∈ rootPlacement Γ 1, c.2.1 ≠ m := fun c hc => by
    obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 1 hc
    have hj' : j < Γ.length := (List.getElem?_eq_some_iff.mp hj).1
    rw [e]
    show 1 + j ≠ m
    omega
  have h := cut_mem_of_derivations hMGU hflip hax d' (rootPlacement Γ 1) (map_fst_rootPlacement Γ 1)
    (k := 0) (by omega) (rootPlacement_apart (A :: Γ) 0) hm' d
  rw [Ω.placed_rootPlacement] at h
  exact h

end LocatedBasis

end Cut

end TranscendentalSyntax.MLL
