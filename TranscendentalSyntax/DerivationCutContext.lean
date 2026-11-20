import TranscendentalSyntax.ContextualCut
import TranscendentalSyntax.DerivationCutReindex
import TranscendentalSyntax.LeafAdequacy
import TranscendentalSyntax.ProofStructureTensorPar

/-!
# The located denotational cut for derivation-generated inputs, with a non-empty `Δ`

#58's C3 programme, the gate that #326's review (section 2) sets. A reconstruction (#58's evidence
label 6), on the library's ray-injective execution, which ES2022 Def 2.16 does not ask for, under
`hMGU`, at #294's stable sites, in #292's linear base (counting classes), over #302's located
bases that are flip-closed (#317) and realise every atomic axiom (#303). `K_A` is #312's
`cutWiring`, a leafwise elaboration motivated by ES2022 Def 4.17, not a proved translation of it.
No source item states these results.

**The theorem** (`LocatedBasis.cut_mem_of_derivations_context`). Let `d'` be a cut-free MLL+MIX
derivation of `⊢ A, Γ` (#321's `Derivation`) and `d` one of `⊢ A^⊥, Δ`, placed at
`(A, (k, ε)) :: Θ_Γ` and `(A^⊥, (m, ε)) :: Θ_Δ`, all these addresses pairwise apart, and `P`, `Q`
their links' vehicles. Then `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦Θ_Γ, Θ_Δ⟧`, the interpretation of `Γ, Δ` at
their placed addresses. `Δ` may be empty or not, and so may `Γ`. At the root indices of
`⊢ Γ, Δ` (`LocatedBasis.cut_mem_of_derivations_context_sequent`): `Γ` at `0, …`, `Δ` after it,
`A` at `n = |Γ| + |Δ|` and `A^⊥` at `n + 1`, `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦⊢ Γ, Δ⟧`, by placing the premises
there, as #326 does for `Δ` empty; no relocation of an execution is used.

**The proof.** `ContextualCut.cut_mem_of_three`, with its hypotheses proved for these inputs:
- `P ∈ ⟦A⟧_k ⅋ ⟦Θ_Γ⟧` and `Q ∈ ⟦A^⊥⟧_m ⅋ ⟦Θ_Δ⟧`: #321's placement-parametric soundness;
- **`K_A ∈ ⟦A⟧_k^⊥ ⅋ ⟦A⟧_m`** (`LocatedBasis.cutWiring_mem`): `K_A` is the flip of the
  η-expanded identity `ξ_{A^⊥}` at `(k, ε)` and `(m, ε)`, up to presentation
  (`cutWiring_presentationEquivalent`), which lies in `⟦A^⊥⟧_k ⅋ ⟦A⟧_m` by #306 and stays there
  by #317's flip-closure;
- objectivity and one variable: every star is a binary star of rays `±ℓ(X)`;
- at most one partner, and the consumption of both interfaces: the signed sites of
  `P ⊎ K_A ⊎ Q` are pairwise distinct (the leaves of all the placed formulas are), `P`'s and
  `Q`'s positive and `K_A`'s negative, each leaf of `A` at `k` and at `m` met by its cut star.

**What changed from the plan in `docs/located-linear-semantics.md`.** No `Δ`-transport: `Q` is not
moved through `K_A`, and neither `Ex(K_A ⊎ Q)` with `Δ` rays nor flip-closure at `A`'s sites only
is used. Test management is #320's freezing on one-variable inputs only, with the tests replaced by
their one-variable forms (`universeAt_iff_of_oneVariableForm_eq`), by a theorem about every test,
and partnerless rays erased by a theorem that keeps `𝒰_L` (`universeAt_eraseFree_iff`).

**What is not claimed.** Arbitrary members of `⟦A, Γ⟧` or `⟦A^⊥, Δ⟧` in place of derivation
vehicles (#317's counterexample stands for those); bases that are not flip-closed or do not
realise every atomic axiom; the execution itself, beyond its membership: not
`Ex(σR) ≃ σ(Ex R)`, not `Ex(flip R) ≃ flip(Ex R)`, no normal form. Not ES2022 Thm 6.12 or
Thm 4.19, not a syntactic cut rule, and not cut elimination.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## The cut wiring as a flipped identity -/

section Wiring

/-- The cut star of a leaf route `π`, between the leaves `w·π` and `w'·π`. -/
def leafCutStar (w w' : SequentVertex) (π : List Branch) : RawStar signature :=
  cutStar (.address (w.1, w.2 ++ π)) (.address (w'.1, w'.2 ++ π))

theorem leafCutStar_nil (w w' : SequentVertex) :
    leafCutStar w w' [] = cutStar (.address w) (.address w') := by
  simp [leafCutStar]

theorem leafCutStar_cons (w w' : SequentVertex) (b : Branch) (π : List Branch) :
    leafCutStar w w' (b :: π) = leafCutStar (child w b) (child w' b) π := by
  simp [leafCutStar, child]

theorem map_leafCutStar (w w' : SequentVertex) (la lb : List (List Branch)) :
    (la.map (List.cons .left) ++ lb.map (List.cons .right)).map (leafCutStar w w') =
      la.map (leafCutStar (child w .left) (child w' .left)) ++
        lb.map (leafCutStar (child w .right) (child w' .right)) := by
  simp only [List.map_append, List.map_map]
  congr 1 <;> exact List.map_congr_left fun π _ => leafCutStar_cons _ _ _ π

/-- **The flip of a link vehicle is a cut star.** -/
theorem flip_linkVehicle (w w' : SequentVertex) :
    flip (linkVehicle w w') = RawConstellation.ofList [cutStar (.address w) (.address w')] := by
  unfold MLL.flip flipAt linkVehicle
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [RawStar.mapRays _ (binaryStar _ _)] = _
  rw [mapRays_binaryStar, flipRay_stableRay_of_mem (M := fun _ => True) trivial,
    flipRay_stableRay_of_mem (M := fun _ => True) trivial]
  rfl

/-- **The flipped η-expansion of `B` is the cut wiring of its leaves**: `flip ξ_B` at `w`, `w'`
has one star `[−(w·π)(X), −(w'·π)(X)]` per leaf route `π` of `B`, up to equivalence of
presentations (the order of each star's two rays, which `ξ_B` sets by the leaf's polarity). -/
theorem flip_etaVehicle : ∀ (B : Formula) (w w' : SequentVertex),
    (flip (etaVehicle B w w')).PresentationEquivalent
      (RawConstellation.ofList (B.leafRoutes.map (leafCutStar w w')))
  | .atom _, w, w' => by
      show (flip (linkVehicle w w')).PresentationEquivalent _
      rw [flip_linkVehicle]
      simp only [Formula.leafRoutes, List.map_cons, List.map_nil, leafCutStar_nil]
      exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | .negAtom _, w, w' => by
      show (flip (linkVehicle w' w)).PresentationEquivalent _
      rw [flip_linkVehicle]
      simp only [Formula.leafRoutes, List.map_cons, List.map_nil, leafCutStar_nil]
      exact ⟨ofList_moveToEnd [] [] (binaryStar_swap _ _)⟩
  | .tensor a b, w, w' => by
      obtain ⟨ea⟩ := flip_etaVehicle a (child w .left) (child w' .left)
      obtain ⟨eb⟩ := flip_etaVehicle b (child w .right) (child w' .right)
      rw [show (Formula.tensor a b).leafRoutes =
          a.leafRoutes.map (List.cons .left) ++ b.leafRoutes.map (List.cons .right) from rfl,
        map_leafCutStar]
      show (flipAt _ (RawConstellation.disjointUnion _ _)).PresentationEquivalent _
      rw [flipAt_disjointUnion]
      exact ⟨(ea.disjointUnion eb).trans (RawConstellation.ofListAppend _ _).symm⟩
  | .par a b, w, w' => by
      obtain ⟨ea⟩ := flip_etaVehicle a (child w .left) (child w' .left)
      obtain ⟨eb⟩ := flip_etaVehicle b (child w .right) (child w' .right)
      rw [show (Formula.par a b).leafRoutes =
          a.leafRoutes.map (List.cons .left) ++ b.leafRoutes.map (List.cons .right) from rfl,
        map_leafCutStar]
      show (flipAt _ (RawConstellation.disjointUnion _ _)).PresentationEquivalent _
      rw [flipAt_disjointUnion]
      exact ⟨(ea.disjointUnion eb).trans (RawConstellation.ofListAppend _ _).symm⟩

/-- **`K_A` is the flipped η-expansion of `A^⊥`** at `(k, ε)` and `(m, ε)`, up to equivalence of
presentations. -/
theorem cutWiring_presentationEquivalent (A : Formula) (k m : Nat) :
    (flip (etaVehicle A.dual (k, []) (m, []))).PresentationEquivalent (cutWiring A k m) := by
  have h := flip_etaVehicle A.dual (k, []) (m, [])
  rw [Formula.leafRoutes_dual] at h
  have e : A.leafRoutes.map (leafCutStar (k, []) (m, [])) =
      A.leafRoutes.map fun π => cutStar (.address (k, π)) (.address (m, π)) :=
    List.map_congr_left fun π _ => by simp [leafCutStar]
  rw [e] at h
  exact h

namespace LocatedBasis

variable {Ω : LocatedBasis linearBase}

/-- **The cut wiring is a member of `⟦A⟧^⊥ ⅋ ⟦A⟧`**, at `(k, ε)` and `(m, ε)`, `k ≠ m`, over a
flip-closed located basis of the linear base realising every atomic axiom: #306's η-expansion puts
`ξ_{A^⊥}` in `⟦A^⊥⟧_k ⅋ ⟦A⟧_m`, #317's flip-closure keeps its flip there, and that flip is `K_A`
up to presentation (`cutWiring_presentationEquivalent`). So `K_A` is the identity of `⟦A⟧`, read
as a member: it is not assumed to be one. -/
theorem cutWiring_mem (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (A : Formula) {k m : Nat}
    (hkm : k ≠ m) :
    ((Ω.interp A (k, [])).neg.par (Ω.interp A (m, []))
      (Ω.interp_apart_of_index hkm A A)).carrier (cutWiring A k m) := by
  have hξ := Ω.etaVehicle_mem_par A.dual A.dual (k, []) (m, []) hkm
    (Ω.leafAdequate_of_root (fun i => (Ω.axiomVehicle_mem_iff i).mp (hax i)) A.dual _ _ hkm)
  have hfl := (interp_flipClosed hflip A.dual (k, [])).parAt
    (interp_flipClosed hflip A.dual.dual (m, [])) _ hξ
  have e : (Ω.interp A.dual (k, [])).par (Ω.interp A.dual.dual (m, []))
        (Ω.interp_apart_of_index hkm A.dual A.dual.dual) =
      (Ω.interp A (k, [])).neg.par (Ω.interp A (m, [])) (Ω.interp_apart_of_index hkm A A) :=
    IndexedBehaviour.par_congr (Ω.interp_dual baseUniverse_linearBase A _)
      (by rw [Formula.dual_dual]) _ _
  obtain ⟨eK⟩ := cutWiring_presentationEquivalent A k m
  exact IndexedBehaviour.carrier_of_presentationEquiv baseUniverse_linearBase _ eK (e ▸ hfl)

end LocatedBasis

end Wiring

/-! ## The cut with a context on both sides -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

namespace LocatedBasis

variable {Ω : LocatedBasis linearBase}

/-- **The located denotational cut for derivation-generated inputs, `Δ` arbitrary** (a
reconstruction, linear base, counting classes, ray-injective execution under `hMGU`). Over a
flip-closed located basis of the linear base realising every atomic axiom: let `d'` be a
cut-free derivation of `⊢ A, Γ` placed at `(A, (k, ε)) :: Θ_Γ`, `d` one of `⊢ A^⊥, Δ` placed at
`(A^⊥, (m, ε)) :: Θ_Δ`, all these addresses pairwise apart, `P` and `Q` their links' vehicles and
`K_A = cutWiring A k m`. Then `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦Θ_Γ, Θ_Δ⟧`, the interpretation of `Γ, Δ` at
their placed addresses (`Δ` empty or not). By `cut_mem_of_three`: `P ∈ ⟦A⟧_k ⅋ ⟦Θ_Γ⟧` and
`Q ∈ ⟦A^⊥⟧_m ⅋ ⟦Θ_Δ⟧` (#321's `links_mem`), `K_A ∈ ⟦A⟧_k^⊥ ⅋ ⟦A⟧_m` (`cutWiring_mem`); every
star is a binary star of rays `±ℓ(X)`, and the signed sites of `P ⊎ K_A ⊎ Q` are pairwise
distinct, which gives at most one partner and the consumption of `A`'s two interfaces. -/
theorem cut_mem_of_derivations_context (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {A : Formula}
    {Γ Δ : List Formula} (d' : Derivation (A :: Γ)) (d : Derivation (A.dual :: Δ))
    (ΘΓ ΘΔ : Placement) (hΓ : ΘΓ.map Prod.fst = Γ) (hΔ : ΘΔ.map Prod.fst = Δ) {k m : Nat}
    (hΘ : PlacedApart ((A, (k, [])) :: (A.dual, (m, [])) :: (ΘΓ ++ ΘΔ))) :
    (Ω.placed (ΘΓ ++ ΘΔ) hΘ.tail.tail).carrier (rayInjectiveExecutionRaw hMGU
      ((linkingVehicle (d'.links ((A, (k, [])) :: ΘΓ))).disjointUnion
        ((cutWiring A k m).disjointUnion (linkingVehicle (d.links ((A.dual, (m, [])) :: ΘΔ)))))
      selectStable) := by
  -- The placements.
  have hΘP : PlacedApart ((A, (k, [])) :: ΘΓ) :=
    hΘ.sublist ((List.sublist_append_left ΘΓ ΘΔ).cons _ |>.cons_cons _)
  have hΘQ : PlacedApart ((A.dual, (m, [])) :: ΘΔ) :=
    hΘ.sublist (((List.sublist_append_right ΘΓ ΘΔ).cons_cons _).cons _)
  have hΘΓ : PlacedApart ΘΓ := hΘP.tail
  have hΘΔ : PlacedApart ΘΔ := hΘQ.tail
  have hkm : k ≠ m := fun e => index_ne_of_apart (hΘ.head _ List.mem_cons_self) e.symm
  have hΓk : ∀ c ∈ ΘΓ, c.2.1 ≠ k ∧ c.2.1 ≠ m := fun c hc =>
    ⟨index_ne_of_apart (hΘ.head c (List.mem_cons_of_mem _ (List.mem_append_left _ hc))),
      index_ne_of_apart (hΘ.tail.head c (List.mem_append_left _ hc))⟩
  have hΔk : ∀ c ∈ ΘΔ, c.2.1 ≠ k ∧ c.2.1 ≠ m := fun c hc =>
    ⟨index_ne_of_apart (hΘ.head c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))),
      index_ne_of_apart (hΘ.tail.head c (List.mem_append_right _ hc))⟩
  -- The three lists of binary stars.
  let LP := d'.links ((A, (k, [])) :: ΘΓ)
  let LQ := d.links ((A.dual, (m, [])) :: ΘΔ)
  let lK := (A.leafRoutes.map (m, ·)).map (cutPairAt k)
  have hLP : (linkEnds LP).Perm (A.leafRoutes.map (k, ·) ++ placedLeaves ΘΓ) := by
    have h := links_ends d' ((A, (k, [])) :: ΘΓ) (by simp [hΓ])
    simpa [placedLeaves, routes_eq_leafRoutes] using h
  have hLQ : (linkEnds LQ).Perm (A.leafRoutes.map (m, ·) ++ placedLeaves ΘΔ) := by
    have h := links_ends d ((A.dual, (m, [])) :: ΘΔ) (by simp [hΔ])
    simpa [placedLeaves, routes_eq_leafRoutes, Formula.leafRoutes_dual] using h
  have hall : (placedLeaves ((A, (k, [])) :: (A.dual, (m, [])) :: (ΘΓ ++ ΘΔ))).Nodup :=
    placedLeaves_nodup hΘ
  have hPQ : (linkEnds LP ++ linkEnds LQ).Nodup := by
    refine ((hLP.append hLQ).trans ?_).nodup_iff.mpr hall
    have e : placedLeaves ((A, (k, [])) :: (A.dual, (m, [])) :: (ΘΓ ++ ΘΔ)) =
        A.leafRoutes.map (k, ·) ++ (A.leafRoutes.map (m, ·) ++
          (placedLeaves ΘΓ ++ placedLeaves ΘΔ)) := by
      simp [placedLeaves, routes_eq_leafRoutes, Formula.leafRoutes_dual]
    rw [e, List.append_assoc]
    refine List.Perm.append_left _ ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm
  obtain ⟨hndP₀, hndQ₀, hdisj⟩ := List.nodup_append.mp hPQ
  let pos : SequentVertex → SignedSite := fun u => (true, .address u)
  have pos_inj : ∀ {u v : SequentVertex}, pos u = pos v → u = v := fun e =>
    StableSite.address.inj (congrArg Prod.snd e)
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
  have ePK : (ofPairs (LP.map linkPair ++ lK)).PresentationEquiv
      ((linkingVehicle LP).disjointUnion (cutWiring A k m)) := by
    rw [linkingVehicle_eq_ofPairs, cutWiring_eq_ofPairs]
    exact ofPairsAppend _ _
  have hmK : ∀ u ∈ A.leafRoutes.map (m, ·), u.1 = m := fun u hu => by
    obtain ⟨π, -, rfl⟩ := List.mem_map.mp hu
    rfl
  have hndK : (pairEnds lK).Nodup := pairEnds_cutPairs_nodup hkm hmK
    (List.Pairwise.map _ (fun _ _ hne e => hne (Prod.mk.inj e).2) (Formula.leafRoutes_nodup A))
  have hndP : ((linkEnds LP).map pos).Nodup :=
    List.Pairwise.map _ (fun _ _ hne e => hne (pos_inj e)) hndP₀
  have hndQ : ((linkEnds LQ).map pos).Nodup :=
    List.Pairwise.map _ (fun _ _ hne e => hne (pos_inj e)) hndQ₀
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
        exact hdisj u hu v hv (pos_inj e).symm
  have hndPK : (pairEnds (LP.map linkPair ++ lK)).Nodup := by
    rw [hends] at hnd
    rw [pairEnds_append, pairEnds_map_linkPair]
    exact hnd.sublist (by rw [← List.append_assoc]; exact List.sublist_append_left _ _)
  -- The behaviours.
  let C₁ := Ω.interp A (k, [])
  let C₂ := Ω.interp A (m, [])
  let G := Ω.placed ΘΓ hΘΓ
  let D := Ω.placed ΘΔ hΘΔ
  have h₁₂ : MLL.Apart C₁.sites C₂.sites := Ω.interp_apart_of_index hkm A A
  have h₁G : MLL.Apart C₁.sites G.sites := Ω.interp_apart_placed hΘΓ hΘP.head
  have h₁D : MLL.Apart C₁.sites D.sites := Ω.interp_apart_placed hΘΔ fun c hc =>
    hΘ.head c (List.mem_cons_of_mem _ (List.mem_append_right _ hc))
  have h₂G : MLL.Apart C₂.sites G.sites := Ω.interp_apart_placed hΘΓ fun c hc =>
    hΘ.tail.head c (List.mem_append_left _ hc)
  have h₂D : MLL.Apart C₂.sites D.sites := Ω.interp_apart_placed hΘΔ hΘQ.head
  have hGD : MLL.Apart G.sites D.sites :=
    Ω.placed_apart hΘΓ hΘΔ (List.pairwise_append.mp hΘ.tail.tail).2.2
  have hadeq := fun i => (Ω.axiomVehicle_mem_iff i).mp (hax i)
  have hP : (C₁.par G h₁G).carrier (linkingVehicle LP) :=
    Ω.links_mem hadeq d' _ (by simp [hΓ]) hΘP
  have hQ : (C₂.neg.par D h₂D).carrier (linkingVehicle LQ) := by
    have h := Ω.links_mem hadeq d _ (by simp [hΔ]) hΘQ
    have e : Ω.placed ((A.dual, (m, [])) :: ΘΔ) hΘQ = C₂.neg.par D h₂D :=
      IndexedBehaviour.par_congr (Ω.interp_dual baseUniverse_linearBase A _) rfl
        (Ω.interp_apart_placed hΘΔ hΘQ.head) h₂D
    rw [e] at h
    exact h
  have hK : (C₁.neg.par C₂ h₁₂).carrier (cutWiring A k m) := cutWiring_mem hflip hax A hkm
  -- The side conditions.
  have hconsAll : Consumes (ofPairs all) (sitesUnion C₁.sites C₂.sites) := by
    refine consumes_ofPairs fun x hx hC => ?_
    rw [hends] at hx ⊢
    have inK : ∀ {π : List Branch}, π ∈ A.leafRoutes →
        (false, StableSite.address (k, π)) ∈ pairEnds lK ∧
          (false, StableSite.address (m, π)) ∈ pairEnds lK := fun hπ =>
      ⟨mem_pairEnds_cutPairs.mpr ⟨(m, _), List.mem_map_of_mem hπ, .inl rfl⟩,
        mem_pairEnds_cutPairs.mpr ⟨(m, _), List.mem_map_of_mem hπ, .inr rfl⟩⟩
    have idx : ∀ {u : SequentVertex}, sitesUnion C₁.sites C₂.sites (.address u) →
        u.1 = k ∨ u.1 = m := fun h => h.elim
      (fun h => .inl (index_of_below (Ω.interp_below A (k, []) h)))
      (fun h => .inr (index_of_below (Ω.interp_below A (m, []) h)))
    rcases List.mem_append.mp hx with hx | hx
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      rcases List.mem_append.mp (hLP.subset hu) with hu' | hu'
      · obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu'
        exact List.mem_append_right _ (List.mem_append_left _ (inK hπ).1)
      · obtain ⟨c, hc, hb⟩ := below_of_mem_placedLeaves hu'
        have hi : u.1 = c.2.1 := index_of_below hb
        rcases idx hC with h | h
        · exact absurd (hi ▸ h) (hΓk c hc).1
        · exact absurd (hi ▸ h) (hΓk c hc).2
    · rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨u, hu, hx⟩ := mem_pairEnds_cutPairs.mp hx
        obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu
        rcases hx with rfl | rfl
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨(k, π), hLP.symm.subset
            (List.mem_append_left _ (List.mem_map_of_mem hπ)), rfl⟩)
        · exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_map.mpr ⟨(m, π), hLQ.symm.subset
              (List.mem_append_left _ (List.mem_map_of_mem hπ)), rfl⟩))
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hx
        rcases List.mem_append.mp (hLQ.subset hv) with hv' | hv'
        · obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hv'
          exact List.mem_append_right _ (List.mem_append_left _ (inK hπ).2)
        · obtain ⟨c, hc, hb⟩ := below_of_mem_placedLeaves hv'
          have hi : v.1 = c.2.1 := index_of_below hb
          rcases idx hC with h | h
          · exact absurd (hi ▸ h) (hΔk c hc).1
          · exact absurd (hi ▸ h) (hΔk c hc).2
  have eAssoc := RawConstellation.disjointUnion_assoc (linkingVehicle LP) (cutWiring A k m)
    (linkingVehicle LQ)
  have hU : (((linkingVehicle LP).disjointUnion (cutWiring A k m)).disjointUnion
      (linkingVehicle LQ)).OneVariable := by
    rw [linkingVehicle_eq_ofPairs, linkingVehicle_eq_ofPairs, cutWiring_eq_ofPairs]
    exact oneVariable_disjointUnion (oneVariable_disjointUnion (oneVariable_ofPairs _)
      (oneVariable_ofPairs _)) (oneVariable_ofPairs _)
  have hres := cut_mem_of_three hMGU h₁₂ h₁G h₁D h₂G h₂D hGD hP hK hQ
    (by rw [linkingVehicle_eq_ofPairs]; exact objective_ofPairs _)
    (by rw [cutWiring_eq_ofPairs]; exact objective_ofPairs _)
    (by rw [linkingVehicle_eq_ofPairs]; exact objective_ofPairs _)
    (by rw [cutWiring_eq_ofPairs]; exact oneVariable_ofPairs _) hU
    (RawConstellation.AtMostOnePartner.of_presentationEquiv ePK (atMostOnePartner_ofPairs hndPK))
    (RawConstellation.AtMostOnePartner.of_presentationEquiv (eAll.trans eAssoc.symm)
      (atMostOnePartner_ofPairs hnd))
    (Consumes.of_presentationEquiv (eAll.trans eAssoc.symm) hconsAll)
  have e : Ω.placed (ΘΓ ++ ΘΔ) hΘ.tail.tail = D.par G fun ℓ h h' => hGD ℓ h' h :=
    (Ω.placed_append ΘΓ ΘΔ _ hΘΓ hΘΔ).trans (IndexedBehaviour.par_comm baseUniverse_linearBase _ _ _)
  rw [e]
  obtain ⟨eEx⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable) eAssoc
  exact IndexedBehaviour.carrier_of_presentationEquiv baseUniverse_linearBase _ eEx hres

end LocatedBasis

end Cut

/-! ## At the root indices of `⊢ Γ, Δ` -/

section Canonical

/-- **The root placement of `Γ ++ Δ`** is that of `Γ` followed by that of `Δ`, shifted. -/
theorem rootPlacement_append : ∀ (Γ Δ : List Formula) (j : Nat),
    rootPlacement (Γ ++ Δ) j = rootPlacement Γ j ++ rootPlacement Δ (j + Γ.length)
  | [], Δ, j => by simp [rootPlacement]
  | A :: Γ, Δ, j => by
      simp only [List.cons_append, rootPlacement, rootPlacement_append Γ Δ (j + 1),
        List.length_cons, List.cons.injEq, true_and]
      congr 2
      omega

/-- Addresses past the root placement are apart from it. -/
theorem apart_rootPlacement {Γ : List Formula} {j : Nat} (hj : Γ.length ≤ j) :
    ∀ c ∈ rootPlacement Γ 0, MLL.Apart (Below (j, [])) (Below c.2) := fun c hc ℓ h₁ h₂ => by
  have hlt := rootPlacement_index_lt hc
  have e := (index_of_below h₁).symm.trans (index_of_below h₂)
  simp only at e
  omega

/-- **`A` at `n` and `A^⊥` at `n + 1`, past the root placement of `Γ`**, are pairwise apart. -/
theorem placedApart_past_two (A B : Formula) (Γ : List Formula) :
    PlacedApart ((A, (Γ.length, [])) :: (B, (Γ.length + 1, [])) :: rootPlacement Γ 0) := by
  refine List.pairwise_cons.mpr ⟨fun c hc => ?_, List.pairwise_cons.mpr
    ⟨apart_rootPlacement (Nat.le_succ _), rootPlacement_apart Γ 0⟩⟩
  rcases List.mem_cons.mp hc with rfl | hc
  · intro ℓ h₁ h₂
    have e := (index_of_below h₁).symm.trans (index_of_below h₂)
    simp only at e
    omega
  · exact apart_rootPlacement (Nat.le_refl _) c hc

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

namespace LocatedBasis

variable {Ω : LocatedBasis linearBase}

/-- **The cut with a context on both sides, in the sequent `⊢ Γ, Δ`** (a reconstruction, linear
base, counting classes, ray-injective execution under `hMGU`). Over a flip-closed located basis
of the linear base realising every atomic axiom: for `d'` a cut-free derivation of `⊢ A, Γ` and
`d` one of `⊢ A^⊥, Δ`, with `Γ` at the indices `0, …, |Γ| − 1`, `Δ` at `|Γ|, …, n − 1`, `A` at
`n = |Γ| + |Δ|` and `A^⊥` at `n + 1`: `Ex(P ⊎ K_A(n, n+1) ⊎ Q) ∈ ⟦⊢ Γ, Δ⟧`. The premises are
placed directly at the root indices of `⊢ Γ, Δ` (#326's `cut_mem_of_derivations_sequent` for
`Δ` empty, by the same re-placement); no relocation of an execution is used. -/
theorem cut_mem_of_derivations_context_sequent (hflip : Ω.FlipClosed)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {A : Formula}
    {Γ Δ : List Formula} (d' : Derivation (A :: Γ)) (d : Derivation (A.dual :: Δ)) :
    (Ω.sequent (Γ ++ Δ)).carrier (rayInjectiveExecutionRaw hMGU
      ((linkingVehicle (d'.links ((A, (Γ.length + Δ.length, [])) :: rootPlacement Γ 0))).disjointUnion
        ((cutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)).disjointUnion
          (linkingVehicle (d.links ((A.dual, (Γ.length + Δ.length + 1, [])) ::
            rootPlacement Δ Γ.length)))))
      selectStable) := by
  have hroot := rootPlacement_append Γ Δ 0
  rw [Nat.zero_add] at hroot
  have hΘ : PlacedApart ((A, (Γ.length + Δ.length, [])) :: (A.dual, (Γ.length + Δ.length + 1, [])) ::
      (rootPlacement Γ 0 ++ rootPlacement Δ Γ.length)) := by
    rw [← hroot, show Γ.length + Δ.length = (Γ ++ Δ).length by simp]
    exact placedApart_past_two A A.dual (Γ ++ Δ)
  have h := cut_mem_of_derivations_context hMGU hflip hax d' d (rootPlacement Γ 0)
    (rootPlacement Δ Γ.length) (map_fst_rootPlacement Γ 0) (map_fst_rootPlacement Δ _) hΘ
  rw [Ω.placed_congr hroot.symm _ (rootPlacement_apart (Γ ++ Δ) 0), ← sequent_eq_placed] at h
  exact h

end LocatedBasis

end Canonical

end TranscendentalSyntax.MLL
