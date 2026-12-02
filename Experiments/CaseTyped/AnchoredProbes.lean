import Experiments.CaseTyped.ArrowRelations

/-!
# R_c⁺: anchored input probes (HD4a, HD4b)

(Docstring to come.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## HD4a: a malformed member split fails every test -/

section NoGo

variable {L : Location S}

/-- **A member whose splits are not well-shaped fails every test** (support; ledger S0.H3c; HD4a,
7327782545). -/
theorem not_psh_of_not_splitsWellShaped {M T : RawConstellation signature}
    (h : ¬ SplitsWellShaped L M) : ¬ PSh L M T :=
  fun hp => h hp.1.core.h3c.splitsMember

/-- **Restricting the tests does not help** (support; ledger S0.H3c; HD4a). -/
theorem forall_psh_iff_of_not_splitsWellShaped {M : RawConstellation signature}
    (h : ¬ SplitsWellShaped L M) (P : PreBehaviour signature) :
    (∀ T, P T → PSh L M T) ↔ ∀ T, ¬ P T :=
  ⟨fun hall T hT => not_psh_of_not_splitsWellShaped h (hall T hT), fun hno T hT => (hno T hT).elim⟩

/-- **Two members with malformed splits are `≃_c`** (generated; ledger G1.eqc; HD4a). -/
theorem equivC_of_not_splitsWellShaped {f g : RawConstellation signature}
    (hf : ¬ SplitsWellShaped L f) (hg : ¬ SplitsWellShaped L g) : EquivC L f g :=
  fun _ _ => iff_of_false (not_psh_of_not_splitsWellShaped hf) (not_psh_of_not_splitsWellShaped hg)

end NoGo

/-! ## HD4b: the stars whose guard admits an input, and the anchoring clause -/

variable (S) in
/-- **Star `k` of `M` admits the closed input `x` at `i`** (HD4b's `K_M(x)`). -/
def AdmitsInput (L : Location S) (i : StableSite) (M : RawConstellation signature)
    (x : Term signature) (k : Nat) : Prop :=
  ∃ s Γ p π, M k = some s ∧ (∀ j, RayTyped S L Γ (s.2 j)) ∧
    s.2 p = LocalisedStellar.siteRay true i π ∧ InstanceSet S Γ π x

/-- **Exhaustiveness is admission at every closed input** (support). -/
theorem exhaustiveAt_iff_admitsInput {L : Location S} {i : StableSite} {τ : CaseSort S.Base}
    {M : RawConstellation signature} :
    ExhaustiveAt S L i τ M ↔ ∀ a, IsValue S τ a → ∃ k, AdmitsInput S L i M a k :=
  Iff.rfl

/-- **A diagram of `M ⊎ T` anchored at the star `k` of `M`** (HD4b's anchoring clause). -/
def LinkDiagram.AnchoredAt {M T : RawConstellation signature} {R : LinkRelation}
    (δ : LinkDiagram (pairUnion M T) R) (i : StableSite) (k : Nat) : Prop :=
  ∃ (e : Fin δ.graph.edgeCount) (b : Bool) (π : Term signature),
    δ.map.vertex (δ.map.endPort e b).vertex = 1 ∧
      δ.map.vertex (δ.map.endPort e (!b)).vertex = 2 * k ∧
      M.rayRef k (δ.map.endPort e (!b)).position = some (LocalisedStellar.siteRay true i π)

section Probe

variable {L : Location S} {i o : StableSite} {M : RawConstellation signature}
  {x : Term signature}

/-- **The rays of `M ⊎ [−i(x)]`** (support). -/
theorem rayRef_probeUnion {n p : Nat} {r : Term signature}
    (h : (pairUnion M (point i x)).rayRef n p = some r) :
    (n % 2 = 0 ∧ M.rayRef (n / 2) p = some r) ∨
      (n = 1 ∧ p = 0 ∧ r = LocalisedStellar.siteRay false i x) := by
  rw [rayRef_pairUnion] at h
  by_cases hn : n % 2 = 0
  · rw [ite_eq_left hn] at h
    exact .inl ⟨hn, h⟩
  · rw [ite_eq_right hn] at h
    obtain ⟨h0, rfl, rfl⟩ := LocalisedStellar.oneRay_rayRef h
    exact .inr ⟨by omega, rfl, rfl⟩

/-- **The point's ray, at `(1, 0)`** (support). -/
theorem rayRef_probeUnion_point :
    (pairUnion M (point i x)).rayRef 1 0 = some (LocalisedStellar.siteRay false i x) :=
  (rayRef_pairUnion_odd M _ 0 0).trans rfl

/-- **The stars of `M ⊎ [−i(x)]`** (support). -/
theorem occurs_probeUnion {n : Nat} (h : Occurs (pairUnion M (point i x)) n) :
    (n % 2 = 0 ∧ Occurs M (n / 2)) ∨ n = 1 := by
  rcases occurs_pairUnion_cases h with h0 | ⟨hn, h1⟩
  · exact .inl h0
  · have := RawConstellation.ofList_isSome_iff.mp h1
    simp only [List.length_singleton] at this
    exact .inr (by omega)

/-- **The partners of `M ⊎ [−i(x)]`** (support). -/
theorem partnerC_probeUnion (hio : i ≠ o) (hM : ArrowShape i o M) {n p m q : Nat}
    (h : PartnerC L (pairUnion M (point i x)) n p m q) :
    (n = 1 ∧ p = 0 ∧ m % 2 = 0 ∧
        ∃ π, M.rayRef (m / 2) q = some (LocalisedStellar.siteRay true i π)) ∨
      (m = 1 ∧ q = 0 ∧ n % 2 = 0 ∧
        ∃ π, M.rayRef (n / 2) p = some (LocalisedStellar.siteRay true i π)) := by
  obtain ⟨xr, yr, hx, hy, c, ℓ, t, u, rfl, rfl, -, -, -⟩ := h
  rcases rayRef_probeUnion hx with ⟨hn, hx'⟩ | ⟨rfl, rfl, he⟩ <;>
    rcases rayRef_probeUnion hy with ⟨hm, hy'⟩ | ⟨rfl, rfl, he'⟩
  · exfalso
    rcases hM.sign hx' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hM.sign hy' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1
    · exact hio h2
    · exact hio h2.symm
    · cases h1
  · obtain ⟨h1, rfl, -⟩ := LocalisedStellar.siteRay_inj he'
    have hc : c = true := by cases c <;> first | rfl | cases h1
    subst hc
    exact .inr ⟨rfl, rfl, hn, t, hx'⟩
  · obtain ⟨rfl, rfl, -⟩ := LocalisedStellar.siteRay_inj he
    exact .inl ⟨rfl, rfl, hm, u, hy'⟩
  · obtain ⟨h1, -, -⟩ := LocalisedStellar.siteRay_inj he
    obtain ⟨h2, -, -⟩ := LocalisedStellar.siteRay_inj he'
    subst h1
    cases h2

/-- **The point's ray is a partner of every input ray** (support). -/
theorem partnerC_probeUnion_input (hct : L.IsCaseTyped i) (hx : PlainTerm x) {k p : Nat}
    {π : Term signature} (h : M.rayRef k p = some (LocalisedStellar.siteRay true i π))
    (hπ : PlainTerm π) : PartnerC L (pairUnion M (point i x)) (2 * k) p 1 0 :=
  ⟨_, _, (rayRef_pairUnion_even M _ k p).trans h, rayRef_probeUnion_point, true, i, π, x, rfl, rfl,
    hπ, hx, .inl hct⟩

/-- **An edge end of a diagram of `M ⊎ [−i(x)]`** (support). -/
theorem LinkDiagram.probe_end (hio : i ≠ o) (hM : ArrowShape i o M)
    (δ : PairDiagram L M (point i x)) (e : Fin δ.graph.edgeCount) (b : Bool) :
    (δ.map.vertex (δ.map.endPort e b).vertex = 1 ∧ (δ.map.endPort e b).position = 0) ∨
      (δ.map.vertex (δ.map.endPort e b).vertex % 2 = 0 ∧
        ∃ π, M.rayRef (δ.map.vertex (δ.map.endPort e b).vertex / 2) (δ.map.endPort e b).position =
          some (LocalisedStellar.siteRay true i π)) := by
  rcases partnerC_probeUnion hio hM (δ.partnerC_endPort e b) with ⟨h1, h0, -⟩ | ⟨-, -, hn, hπ⟩
  · exact .inl ⟨h1, h0⟩
  · exact .inr ⟨hn, hπ⟩

/-- **Each vertex of a diagram of `M ⊎ [−i(x)]` meets at most one edge** (support). -/
theorem LinkDiagram.uniqueIncidentEdge_probe (hio : i ≠ o) (hM : ArrowShape i o M)
    (δ : PairDiagram L M (point i x)) : δ.graph.UniqueIncidentEdge := by
  intro v e f he hf
  have hend : ∀ g : Fin δ.graph.edgeCount, (δ.graph.source g = v ∨ δ.graph.target g = v) →
      ∃ c, (δ.map.endPort g c).vertex = v := by
    rintro g (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨b, hb⟩ := hend e he
  obtain ⟨c, hc⟩ := hend f hf
  have hpos : (δ.map.endPort e b).position = (δ.map.endPort f c).position := by
    rcases δ.probe_end hio hM e b with ⟨h1, h0⟩ | ⟨h1, π, hπ⟩ <;>
      rcases δ.probe_end hio hM f c with ⟨h1', h0'⟩ | ⟨h1', π', hπ'⟩
    · rw [h0, h0']
    · rw [hb] at h1
      rw [hc] at h1'
      omega
    · rw [hb] at h1
      rw [hc] at h1'
      omega
    · rw [hb] at hπ
      rw [hc] at hπ'
      exact hM.uniq hπ hπ'
  exact (δ.rayInjective e f b c (rayPort_ext (hb.trans hc.symm) hpos)).1

/-- **Two distinct indices that exhaust `Fin n`** (support): then `n = 2`. -/
theorem eq_two_of_exhaust {n : Nat} {u w : Fin n} (huw : u ≠ w) (h : ∀ v, v = u ∨ v = w) :
    n = 2 := by
  let e := IndexBijection.ofTwo u w huw h
  have h₁ := fin_le_of_injective e.forward fun a b hab => by
    rw [← e.leftInv a, ← e.leftInv b, hab]
  have h₂ := fin_le_of_injective e.backward fun a b hab => by
    rw [← e.rightInv a, ← e.rightInv b, hab]
  omega

/-- **The anchoring edge of an anchored diagram, and what it fixes** (support; HD4b): it is the
diagram's only edge, its two ends are the diagram's only vertices, the point's end is at the point's
one ray, and the star's end at its input ray. -/
theorem LinkDiagram.AnchoredAt.exists_edge (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ : PairDiagram L M (point i x)} {k : Nat} (h : δ.AnchoredAt i k) :
    ∃ (e : Fin δ.graph.edgeCount) (b : Bool) (π : Term signature), (∀ f, f = e) ∧
      (∀ v, v = (δ.map.endPort e b).vertex ∨ v = (δ.map.endPort e (!b)).vertex) ∧
      δ.map.vertex (δ.map.endPort e b).vertex = 1 ∧ (δ.map.endPort e b).position = 0 ∧
      δ.map.vertex (δ.map.endPort e (!b)).vertex = 2 * k ∧
      M.rayRef k (δ.map.endPort e (!b)).position = some (LocalisedStellar.siteRay true i π) := by
  obtain ⟨e, b, π, h1, h2, hπ⟩ := h
  have hu := δ.uniqueIncidentEdge_probe hio hM
  refine ⟨e, b, π, fun f => δ.connected.edge_eq_of_uniqueIncidentEdge hu e f, fun v => ?_, h1, ?_,
    h2, hπ⟩
  · rcases δ.connected.vertex_endpoint_of_uniqueIncidentEdge hu e v with h | h <;> cases b
    · exact .inl h
    · exact .inr h
    · exact .inr h
    · exact .inl h
  · rcases δ.probe_end hio hM e b with ⟨-, h0⟩ | ⟨hev, -⟩
    · exact h0
    · rw [h1] at hev
      exact absurd hev (by decide)

/-- **An anchored diagram is one edge between the point and its star** (support; HD4b): two
vertices, one edge, and every vertex at the point or at the star. -/
theorem LinkDiagram.AnchoredAt.shape (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ : PairDiagram L M (point i x)} {k : Nat} (h : δ.AnchoredAt i k) :
    δ.graph.vertexCount = 2 ∧ δ.graph.edgeCount = 1 ∧
      ∀ v, δ.map.vertex v = 1 ∨ δ.map.vertex v = 2 * k := by
  obtain ⟨e, b, π, he, hends, h1, -, h2, -⟩ := h.exists_edge hio hM
  have hne : (δ.map.endPort e b).vertex ≠ (δ.map.endPort e (!b)).vertex := fun h => by
    rw [h, h2] at h1
    omega
  refine ⟨eq_two_of_exhaust hne hends, ?_, fun v => ?_⟩
  · have hpos : 0 < δ.graph.edgeCount := e.pos
    rcases Nat.lt_or_ge δ.graph.edgeCount 2 with hlt | hge
    · omega
    · exact absurd (congrArg Fin.val ((he ⟨0, by omega⟩).trans (he ⟨1, by omega⟩).symm))
        (by simp)
  · rcases hends v with rfl | rfl
    · exact .inl h1
    · exact .inr h2

/-- **HD4b (1): a star that admits the input anchors a correct saturated diagram of two vertices**
(support; HD4b): the point and the star, linked at the star's input ray. -/
theorem exists_anchoredAt_of_admitsInput (hio : i ≠ o) (hcti : L.IsCaseTyped i)
    (hM : ArrowShape i o M) (hx : PlainTerm x) (hxg : Term.Ground x) {k : Nat}
    (h : AdmitsInput S L i M x k) :
    ∃ δ : PairDiagram L M (point i x), δ.CorrectSaturated ∧ δ.AnchoredAt i k ∧
      δ.graph.vertexCount = 2 ∧ δ.graph.edgeCount = 1 := by
  obtain ⟨s, Γ, p, π, hs, hΓ, hp, σ, -, hσπ⟩ := h
  have hπp : PlainTerm π := by
    have hr := hΓ p
    rw [hp] at hr
    rcases payload_of_rayTyped hr with ⟨τ, -, hin⟩ | ⟨-, hr00⟩
    · exact InTWith.plainTerm hin
    · exact hr00.1
  have hpk : M.rayRef k p.val = some (LocalisedStellar.siteRay true i π) := by
    rw [rayRef_eq_rayAt hs, starRayAt_val, hp]
  obtain ⟨r₁, hr₁i, hr₁v⟩ := RawConstellation.exists_ray_of_rayRef
    (rayRef_probeUnion_point (M := M) (i := i) (x := x))
  obtain ⟨r₂, hr₂i, hr₂v⟩ := RawConstellation.exists_ray_of_rayRef
    ((rayRef_pairUnion_even M (point i x) k p.val).trans hpk)
  have hlink : DualC L r₁.value r₂.value := by
    rw [hr₁v, hr₂v]
    exact ⟨false, i, x, π, rfl, rfl, hx, hπp, .inl hcti⟩
  let δ := LinkDiagram.ofLink r₁ r₂ hlink
  refine ⟨δ, ⟨?_, ?_⟩, ⟨⟨0, Nat.one_pos⟩, false, π, rfl, rfl, ?_⟩, rfl, rfl⟩
  · refine δ.correct_of_solves (ξ := fun _ => σ) fun e => ?_
    refine (δ.edgeHolds_iff_payloads (e := e) hr₁v hr₂v hx hπp).mpr ?_
    rw [LocalisedStellar.subst_eq_self_of_ground hxg, hσπ]
  · rintro ⟨v, pos⟩ hl
    obtain ⟨j, q, hP⟩ := hasPartner_of_linkable hl
    rcases fin_two_eq_zero_or_one v with rfl | rfl
    · change PartnerC L _ 1 pos j q at hP
      rcases partnerC_probeUnion hio hM hP with ⟨-, rfl, -⟩ | ⟨-, -, h0, -⟩
      · exact ⟨⟨0, Nat.one_pos⟩, false, rayPort_ext rfl hr₁i⟩
      · exact absurd h0 (by decide)
    · change PartnerC L _ (2 * k) pos j q at hP
      rcases partnerC_probeUnion hio hM hP with ⟨h1, -⟩ | ⟨-, -, -, π', hπ'⟩
      · omega
      · rw [show 2 * k / 2 = k by omega] at hπ'
        exact ⟨⟨0, Nat.one_pos⟩, true, rayPort_ext rfl (hr₂i.trans (hM.uniq hpk hπ'))⟩
  · show M.rayRef k r₂.index.val = _
    rw [hr₂i]
    exact hpk

/-- **HD4b (2), the guard: the star of a correct anchored diagram admits the input** (support;
HD4b; F1): a sorted ground solution (`groundCorrect_of_correct`) sends the star's input payload to
the point's closed payload, with a sort context typing the star. -/
theorem admitsInput_of_anchoredAt (O : SortOracle S) (hMT : Typed S L M)
    (hpT : Typed S L (point i x)) (hx : PlainTerm x) (hxg : Term.Ground x)
    {δ : PairDiagram L M (point i x)} (hδ : δ.Correct) {k : Nat} (h : δ.AnchoredAt i k) :
    AdmitsInput S L i M x k := by
  obtain ⟨e, b, π, h1, h2, hπ⟩ := h
  obtain ⟨ξ, hξ⟩ := δ.groundCorrect_of_correct O (δ.starTyped_of_typed (typed_pairUnion hMT hpT))
    (LinkDiagram.siteEdges_of_dualC δ) hδ
  obtain ⟨Γ, hΓ, hcl, -⟩ := hξ.sorted (δ.map.endPort e (!b)).vertex
  have hs : M k = some (δ.starAt (δ.map.endPort e (!b)).vertex) := by
    have e' : pairUnion M (point i x) (δ.map.vertex (δ.map.endPort e (!b)).vertex) = M k := by
      rw [h2, pairUnion_member]
    exact e'.symm.trans (Option.some_get _).symm
  have hX₀ : (pairUnion M (point i x)).rayRef (δ.map.vertex (δ.map.endPort e (!b)).vertex)
      (δ.map.endPort e (!b)).position = some (LocalisedStellar.siteRay true i π) := by
    rw [h2, rayRef_pairUnion_even]
    exact hπ
  have hX₁ : (pairUnion M (point i x)).rayRef (δ.map.vertex (δ.map.endPort e (!!b)).vertex)
      (δ.map.endPort e (!!b)).position = some (LocalisedStellar.siteRay false i x) := by
    have hr := δ.rayRef_endPort e (!!b)
    rw [Bool.not_not] at hr ⊢
    rcases rayRef_probeUnion hr with ⟨hev, -⟩ | ⟨-, -, he⟩
    · rw [h1] at hev
      exact absurd hev (by decide)
    · rw [hr, he]
  have heq := LinkDiagram.subst_eq_of_endPort hξ.solves (e := e) (b := !b)
    (v := (δ.map.endPort e (!b)).vertex) (p := (δ.map.endPort e (!b)).position) rfl hX₀
    (plainTerm_of_typed_rayRef hMT hπ) hX₁ hx
  rw [LocalisedStellar.subst_eq_self_of_ground hxg] at heq
  obtain ⟨p', hp', -⟩ := exists_of_starRayAt ((rayRef_eq_rayAt hs _).symm.trans hπ)
  exact ⟨_, Γ, p', π, hs, hΓ, hp', _, hcl, heq⟩

/-- **HD4b (2), the class: two diagrams anchored at one star are isomorphic** (support; HD4b): each
is one edge between the point and the star, at the point's one ray and the star's one input ray
(`ArrowShape.uniq`), so the vertex bijection that keeps the point and the star, and the bijection of
the two edges, keep star labels and ports. No correctness is used. -/
theorem isoRel_of_anchoredAt (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ ε : PairDiagram L M (point i x)} {k : Nat} (hδ : δ.AnchoredAt i k)
    (hε : ε.AnchoredAt i k) : δ.IsoRel ε := by
  obtain ⟨e, b, π, hedge, hcov, h1, h0, h2, hπ⟩ := hδ.exists_edge hio hM
  obtain ⟨e', b', π', hedge', hcov', h1', h0', h2', hπ'⟩ := hε.exists_edge hio hM
  have hpos := hM.uniq hπ hπ'
  have h21 : ¬ δ.map.vertex (δ.map.endPort e (!b)).vertex = 1 := by rw [h2]; omega
  have h21' : ¬ ε.map.vertex (ε.map.endPort e' (!b')).vertex = 1 := by rw [h2']; omega
  have hlab : ∀ v, δ.map.vertex v = 1 → v = (δ.map.endPort e b).vertex := fun v hv => by
    rcases hcov v with h | h
    · exact h
    · rw [h] at hv
      exact absurd hv h21
  have hnot : ∀ v, ¬ δ.map.vertex v = 1 → v = (δ.map.endPort e (!b)).vertex := fun v hv => by
    rcases hcov v with h | h
    · rw [h] at hv
      exact absurd h1 hv
    · exact h
  have hlab' : ∀ v, ε.map.vertex v = 1 → v = (ε.map.endPort e' b').vertex := fun v hv => by
    rcases hcov' v with h | h
    · exact h
    · rw [h] at hv
      exact absurd hv h21'
  have hnot' : ∀ v, ¬ ε.map.vertex v = 1 → v = (ε.map.endPort e' (!b')).vertex := fun v hv => by
    rcases hcov' v with h | h
    · rw [h] at hv
      exact absurd h1' hv
    · exact h
  let V : IndexBijection (Fin δ.graph.vertexCount) (Fin ε.graph.vertexCount) :=
    { forward := fun v => if δ.map.vertex v = 1 then (ε.map.endPort e' b').vertex
        else (ε.map.endPort e' (!b')).vertex
      backward := fun v => if ε.map.vertex v = 1 then (δ.map.endPort e b).vertex
        else (δ.map.endPort e (!b)).vertex
      leftInv := fun v => by
        by_cases hv : δ.map.vertex v = 1
        · rw [ite_eq_left hv, ite_eq_left h1']
          exact (hlab v hv).symm
        · rw [ite_eq_right hv, ite_eq_right h21']
          exact (hnot v hv).symm
      rightInv := fun v => by
        by_cases hv : ε.map.vertex v = 1
        · rw [ite_eq_left hv, ite_eq_left h1]
          exact (hlab' v hv).symm
        · rw [ite_eq_right hv, ite_eq_right h21]
          exact (hnot' v hv).symm }
  let E : IndexBijection (Fin δ.graph.edgeCount) (Fin ε.graph.edgeCount) :=
    { forward := fun _ => e'
      backward := fun _ => e
      leftInv := fun f => (hedge f).symm
      rightInv := fun f => (hedge' f).symm }
  have hVu : V.forward (δ.map.endPort e b).vertex = (ε.map.endPort e' b').vertex :=
    ite_eq_left h1
  have hVw : V.forward (δ.map.endPort e (!b)).vertex = (ε.map.endPort e' (!b')).vertex :=
    ite_eq_right h21
  have hbm : mapRayPort V (δ.map.endPort e b) = ε.map.endPort e' b' :=
    rayPort_ext hVu (h0.trans h0'.symm)
  have hnbm : mapRayPort V (δ.map.endPort e (!b)) = ε.map.endPort e' (!b') :=
    rayPort_ext hVw hpos
  refine ⟨{ vertex := V, edge := E, starLabel := fun v => ?_, rayLink := fun f => ?_ }⟩
  · by_cases hv : δ.map.vertex v = 1
    · rw [hv]
      show 1 = ε.map.vertex (if δ.map.vertex v = 1 then _ else _)
      rw [ite_eq_left hv, h1']
    · rw [hnot v hv, hVw, h2, h2']
  · obtain rfl := hedge f
    show SameUndirectedLink (mapRayPort V (δ.map.endPort f false))
      (mapRayPort V (δ.map.endPort f true)) (ε.map.endPort e' false) (ε.map.endPort e' true)
    cases b <;> cases b'
    · exact .inl ⟨hbm, hnbm⟩
    · exact .inr ⟨hbm, hnbm⟩
    · exact .inr ⟨hnbm, hbm⟩
    · exact .inl ⟨hnbm, hbm⟩

/-- **HD4b (3): diagrams anchored at distinct stars are not isomorphic** (support; HD4b): an
isomorphism keeps star labels, and the vertices of an anchored diagram are at the point, `1`, and
at its star. -/
theorem eq_of_isoRel_anchoredAt (hio : i ≠ o) (hM : ArrowShape i o M)
    {δ ε : PairDiagram L M (point i x)} {k k' : Nat} (hδ : δ.AnchoredAt i k)
    (hε : ε.AnchoredAt i k') (h : δ.IsoRel ε) : k = k' := by
  obtain ⟨iso⟩ := h
  obtain ⟨e, b, π, -, -, -, -, h2, -⟩ := hδ.exists_edge hio hM
  have hl := iso.starLabel (δ.map.endPort e (!b)).vertex
  rw [h2] at hl
  rcases (hε.shape hio hM).2.2 (iso.vertex.forward (δ.map.endPort e (!b)).vertex) with h | h <;>
    rw [h] at hl <;> omega

end Probe

end TranscendentalSyntax.MLL.CaseTyped
