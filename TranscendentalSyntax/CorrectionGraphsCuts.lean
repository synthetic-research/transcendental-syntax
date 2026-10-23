import TranscendentalSyntax.CorrectionGraphs
import TranscendentalSyntax.ProofStructureTestCuts

/-!
# Correction graphs and the structural realisation of tests

ES2022 Lemma 4.28 (structural realisation), `D[+t.Φ^ax_S ⊎ Φ_S^{test(ϕ)}] ≃ S^ϕ`, for a
well-formed proof-structure, with or without cuts, whose test and vehicle are constructed, with
the colours `{±c} ∪ {±t}`. Def 4.23's correctness hypergraph keeps a cut's hyperedge as an edge
between its two premises, and so does the library's switching graph (`ProofStructure.switching`,
whose edges are the axioms, the kept premise edges and the cuts,
`ProofStructure.switching_edges_cuts`). Def 4.27 adds to the test a cut star
`[−c.p←e(X), −c.p→e(X)]` for each cut (`cutStar`, in #198's `ProofStructure.test?`). The proof
reads the union through `CorrectionGraphs`' keys.

- **The union with `g·X`.** A cut star's ray `−c.p_v(X)` is linked to `+c.p_v(g·X)` by
  instantiating its own variable, so the union is not renaming-linked (#236). Putting `g·X` for
  `X` in the cut stars' rays (`gRay`, `ProofStructure.gUnion`) makes every selected ray a key's
  ray (`ProofStructure.gUnion_ray_keyed`), a cut star's rays carrying the keys `c false u` and
  `c false w` (`ProofStructure.gUnion_star_cases`). It keeps the pattern of links
  (`RawConstellation.LinkPattern`, `ProofStructure.gUnion_linkPattern`): the same occurrences,
  as many rays at each, and rays dual in one exactly when they are in the other. So the
  dependency graph's acyclicity and connectivity transfer (`DependencyAcyclic.linkPattern_iff`,
  `RawConstellation.LinkConnected.linkPattern_iff`). Without cuts the union with `g·X` is the
  union (`ProofStructure.gUnion_of_cuts_eq_nil`).
- **Keys.** With the cut stars' keys (`ProofStructure.starKeysCuts`), each key in use is carried
  by exactly one ray of the union with `g·X` (`ProofStructure.gUnion_key_unique`,
  `ProofStructure.gUnion_carries_of_keyInUse`): #236 counts a cut's end as a use of its premise.
- **The correspondence.** A traversal of an edge of `S^ϕ` has a key at the vertex it leaves
  (`ProofStructure.incKeyCuts`): the negative `t`-key of an axiom's end; `−c.p_u` at a link's
  conclusion, along the edge to a premise `u` that the switching keeps
  (`ProofStructure.PremiseEdge`), and `+c.p_u` at `u`; and the positive `c`-key of its tail along
  a cut's edge (`ProofStructure.cutDart`). Different traversals have different keys
  (`ProofStructure.incKeyCuts_inj`): a cut's end is no premise of a link, and no two cuts share an
  end (`ProofStructure.cutEnd_inj`). A traversal's key is carried by the star of the vertex it
  leaves, the star of that vertex's positive `c`-key (`ProofStructure.gUnion_carries_incKey`). So
  the dependency graph is `S^ϕ` with each axiom's edge passing through its vehicle star and each
  cut's edge through its cut star, and leaves added: the conclusions' stars and the par links'
  detached premises.
- **From `S^ϕ` to the dependency graph**
  (`ProofStructure.exists_dependencyWalk_of_walk_gUnion`): a non-backtracking walk lifts, an edge
  to a premise as one link, and an axiom or a cut as two links through its vehicle or cut star. So
  a cycle of `S^ϕ` gives a closed non-backtracking walk of the dependency graph
  (`ProofStructure.exists_dependencyCycle_of_hasCycle_withCuts`), as the proof of Thm 4.31 uses.
- **From the dependency graph to `S^ϕ`**
  (`ProofStructure.forest_eq_false_of_dependencyWalk_gUnion`): a closed non-backtracking walk is
  cut to a cycle (`DependencyWalk.exists_dartCycle`), whose stars are each left and entered by
  rays of two different keys (`ProofStructure.cycle_two_keys_gUnion`), the keys of two traversals
  of `S^ϕ`. So the positions whose stars lie on the cycle have degree at least two among
  themselves, and the forest check fails.
- **Lemma 4.28**: `DependencyAcyclic` exactly when `S^ϕ` is a forest
  (`ProofStructure.dependencyAcyclic_iff_forest_withCuts`,
  `ProofStructure.dependencyAcyclic_iff_not_hasCycle_withCuts`), and the dependency graph is
  connected (`RawConstellation.LinkConnected`) exactly when `S^ϕ` is
  (`ProofStructure.linkConnected_iff_connected_withCuts`).
- **The criterion through the tests**, for a well-formed, well-typed structure:
  `CorrectMIX` exactly when every test's dependency graph beside the vehicle is acyclic
  (`ProofStructure.correctMIX_iff_dependencyAcyclic_withCuts`), and `CorrectMLL` exactly when
  the structure has a live position and every such graph is acyclic and connected
  (`ProofStructure.correctMLL_iff_dependency_withCuts`, through `SwitchingGraphWalks`'
  `ProofStructure.correctMLL_iff`).
- **Without cuts**, #234's statements are the case `p.cuts = []` of these:
  `ProofStructure.dependencyAcyclic_iff_forest`,
  `ProofStructure.dependencyAcyclic_iff_not_hasCycle`,
  `ProofStructure.exists_dependencyCycle_of_hasCycle`,
  `ProofStructure.linkConnected_iff_connected`, `ProofStructure.correctMIX_iff_dependencyAcyclic`,
  `ProofStructure.correctMIX_connected_iff` and `ProofStructure.correctMLL_iff_dependency`.

Scope: ES2022 Defs 4.22–4.27 and Lemma 4.28, for well-formed structures, with the library's
tests and switching graphs; `CorrectMLL` and `CorrectMIX` already range over switching graphs with
the cuts' edges, as Def 4.23's do. Lemma 4.28's `≃` is not stated as an isomorphism of graphs:
the correspondence gives its two consequences, acyclicity and connectivity, each an exact
equivalence. The union with `g·X` is a device of the proof, not a constellation of the sources: it
has the union's links but not their solutions. Def 4.24's certifiability, a labelling making `S` a
proof-net, is reached only through the criterion: Thms 4.25 and 4.26, which ES2022 cites, are not
proved. On the well-typed structures assumed here, `CorrectMIX` and `CorrectMLL` stand for
MLL+MIX- and MLL-certifiability. On untyped structures they do not: Thms 4.25 and 4.26, read for
unlabelled structures, fail with cuts (`CertifiabilityExamples.untypedCorrect`, `Calibration`,
#250). Thm 4.31 is `ProofStructureTestUnionCuts`'. New implementation mathematics.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Constellations with the same links -/

section LinkPattern

variable {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}

/-- Two raw constellations **have the same pattern of links**, for the selections `S` on `R`
and `S'` on `R'`: the same occurrences with the same number of rays, and rays at the same
positions dual in one exactly when they are in the other. This is a link-for-link
correspondence (`RawConstellation.LinkCorrespondence`) without its clause on the links'
solutions, which the dependency graph does not see. -/
structure RawConstellation.LinkPattern (R R' : RawConstellation σ) (S S' : Bool → Nat → Prop) :
    Prop where
  /-- The same occurrences, with the same number of rays at each. -/
  shape : ∀ i, (R i).map Sigma.fst = (R' i).map Sigma.fst
  /-- The same links. -/
  dual_iff : ∀ {i j : Nat} (r : IndexedRay R i) (s : IndexedRay R j) (r' : IndexedRay R' i)
    (s' : IndexedRay R' j), r.index.val = r'.index.val → s.index.val = s'.index.val →
    (Dual S r.value s.value ↔ Dual S' r'.value s'.value)

/-- **A link-for-link correspondence has the same pattern of links.** -/
theorem RawConstellation.LinkCorrespondence.linkPattern (h : R.LinkCorrespondence R' S S') :
    R.LinkPattern R' S S' :=
  ⟨h.shape, h.dual_iff⟩

/-- **The relation is symmetric.** -/
theorem RawConstellation.LinkPattern.symm (h : R.LinkPattern R' S S') : R'.LinkPattern R S' S where
  shape i := (h.shape i).symm
  dual_iff r' s' r s hr hs := (h.dual_iff r s r' s' hr.symm hs.symm).symm

/-- A **dependency edge, across** a pattern of links: the rays at the same positions. -/
def DependencyEdge.acrossPattern (h : R.LinkPattern R' S S') (d : DependencyEdge R S) :
    DependencyEdge R' S' where
  source := d.source
  target := d.target
  left := d.left.across h.shape
  right := d.right.across h.shape
  dual := (h.dual_iff d.left d.right _ _ rfl rfl).mp d.dual

/-- A traversal of a link, across a pattern of links. -/
def DependencyDart.acrossPattern (h : R.LinkPattern R' S S') (t : DependencyDart R S) :
    DependencyDart R' S' :=
  ⟨t.link.acrossPattern h, t.reverse⟩

/-- **A non-backtracking walk, across a pattern of links, is one**, through the same stars by
the same ray positions. -/
theorem DependencyWalk.acrossPattern (h : R.LinkPattern R' S S') {t l : DependencyDart R S}
    (w : DependencyWalk t l) : DependencyWalk (t.acrossPattern h) (l.acrossPattern h) := by
  induction w with
  | single => exact .single _
  | @cons t u _ chain forward _ ih =>
      exact DependencyWalk.cons (t := t.acrossPattern h) (u := u.acrossPattern h) chain forward ih

/-- **Acyclicity is reflected by a pattern of links.** -/
theorem DependencyAcyclic.of_linkPattern (h : R.LinkPattern R' S S')
    (hacyc : DependencyAcyclic R' S') : DependencyAcyclic R S :=
  fun _ _ w => hacyc _ _ (w.acrossPattern h)

/-- **Constellations with the same pattern of links are acyclic together.** -/
theorem DependencyAcyclic.linkPattern_iff (h : R.LinkPattern R' S S') :
    DependencyAcyclic R S ↔ DependencyAcyclic R' S' :=
  ⟨DependencyAcyclic.of_linkPattern h.symm, DependencyAcyclic.of_linkPattern h⟩

/-- **Linked stars stay linked** across a pattern of links. -/
theorem RawConstellation.Linked.of_linkPattern (h : R.LinkPattern R' S S') {i j : Nat}
    (hl : R.Linked S i j) : R'.Linked S' i j := by
  obtain ⟨r, s, hd⟩ := hl
  exact ⟨r.across h.shape, s.across h.shape, (h.dual_iff r s _ _ rfl rfl).mp hd⟩

/-- **Reachability through links is kept** across a pattern of links. -/
theorem RawConstellation.LinkReach.of_linkPattern (h : R.LinkPattern R' S S') {o j : Nat}
    (hr : R.LinkReach S o j) : R'.LinkReach S' o j := by
  induction hr with
  | refl => exact .refl
  | tail _ hl ih => exact .tail ih (hl.of_linkPattern h)

end LinkPattern

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Connectivity across a pattern of links -/

/-- **Connectivity is kept** across a pattern of links: the occurrences are the same. -/
theorem _root_.TranscendentalSyntax.SourceStellar.RawConstellation.LinkConnected.of_linkPattern
    {R R' : RawConstellation signature} {S S' : Bool → Nat → Prop} (h : R.LinkPattern R' S S')
    (hc : R.LinkConnected S) : R'.LinkConnected S' := by
  intro i j hi hj
  have hocc : ∀ k, (R' k).isSome → (R k).isSome := fun k hk =>
    RawConstellation.occurs_of_shape (fun m => (h.shape m).symm) hk
  exact (hc i j (hocc i hi) (hocc j hj)).of_linkPattern h

/-- **Constellations with the same pattern of links are connected together.** -/
theorem _root_.TranscendentalSyntax.SourceStellar.RawConstellation.LinkConnected.linkPattern_iff
    {R R' : RawConstellation signature} {S S' : Bool → Nat → Prop} (h : R.LinkPattern R' S S') :
    R.LinkConnected S ↔ R'.LinkConnected S' :=
  ⟨RawConstellation.LinkConnected.of_linkPattern h,
    RawConstellation.LinkConnected.of_linkPattern h.symm⟩

/-! ## Cut stars with `g·X` -/

open Classical in
/-- **A cut star's ray with `g·X`**: `gRay` sends a cut star's `−c.p_v(X)` to `−c.p_v(g·X)`
and fixes every other term. Mapped by `gRay`, a cut star `[−c.p_u(X), −c.p_w(X)]` becomes
`[−c.p_u(g·X), −c.p_w(g·X)]`, whose rays are the keys' rays of #234's correspondence. -/
noncomputable def gRay (t : Term signature) : Term signature :=
  if h : ∃ v : Fin n, t = coloured false (located v X) then
    coloured false (located (Classical.choose h) gX)
  else t

theorem gRay_X (v : Fin n) :
    gRay (n := n) (coloured false (located v X)) = coloured false (located v gX) := by
  unfold gRay
  have h : ∃ w : Fin n, coloured false (located v X) = coloured false (located w X) := ⟨v, rfl⟩
  rw [dite_eq_left h]
  exact congrArg (fun w => coloured false (located w gX))
    (located_eq_located (colouredWith_inj (Classical.choose_spec h)).2.2).symm

theorem gRay_of_not {t : Term signature} (h : ¬ ∃ v : Fin n, t = coloured false (located v X)) :
    gRay (n := n) t = t := by
  unfold gRay
  exact dite_eq_right h

/-- **`gRay` keeps the key of a ray**: #203's key of the mapped ray is #236's key of the ray. -/
theorem cKey_gRay (t : Term signature) : cKey (n := n) (gRay (n := n) t) = testKey (n := n) t := by
  by_cases h : ∃ v : Fin n, t = coloured false (located v X)
  · obtain ⟨v, rfl⟩ := h
    rw [gRay_X, cKey_coloured, testKey_X]
  · rw [gRay_of_not h]
    unfold testKey
    rw [dite_eq_right h]

/-- **The keys of a mapped star are the star's keys.** -/
theorem keysOfStar_mapRays_gRay (s : RawStar signature) :
    keysOfStar (n := n) (s.mapRays (gRay (n := n))) = testKeysOfStar (n := n) s := by
  unfold keysOfStar testKeysOfStar RawStar.mapRays
  exact congrArg (fun f => (List.finRange s.1).filterMap f) (funext fun k => cKey_gRay (s.2 k))

/-- **The keys of a mapped list of stars are the list's keys.** -/
theorem keyList_map_gRay (L : List (RawStar signature)) :
    keyList (n := n) (L.map (RawStar.mapRays (gRay (n := n)))) = testKeyList (n := n) L := by
  induction L with
  | nil => rfl
  | cons s L ih =>
      unfold keyList testKeyList at *
      rw [List.map_cons, List.flatMap_cons, List.flatMap_cons, ih, keysOfStar_mapRays_gRay]

/-- Mapping the rays of `[t, u]`. -/
private theorem binaryStar_mapRays (f : Term signature → Term signature) (t u : Term signature) :
    (binaryStar t u).mapRays f = binaryStar (f t) (f u) :=
  congrArg (Sigma.mk 2) (funext fun k => by
    show f (if k.val = 0 then t else u) = if k.val = 0 then f t else f u
    by_cases h : k.val = 0 <;> simp [h])

/-- Mapping the rays of `[t, u, w]`. -/
private theorem ternaryStar_mapRays (f : Term signature → Term signature) (t u w : Term signature) :
    (ternaryStar t u w).mapRays f = ternaryStar (f t) (f u) (f w) :=
  congrArg (Sigma.mk 3) (funext fun k => by
    show f (if k.val = 0 then t else if k.val = 1 then u else w) =
      if k.val = 0 then f t else if k.val = 1 then f u else f w
    by_cases h0 : k.val = 0 <;> by_cases h1 : k.val = 1 <;> simp [h0, h1])

/-- Mapping the ray of `[t]`. -/
private theorem unaryStar_mapRays (f : Term signature → Term signature) (t : Term signature) :
    (unaryStar t).mapRays f = unaryStar (f t) := rfl

/-- `gRay` fixes `±c.p_v(g·X)`. -/
theorem gRay_gX (b : Bool) (v : Fin n) :
    gRay (n := n) (coloured b (located v gX)) = coloured b (located v gX) :=
  gRay_of_not fun ⟨_, hw⟩ => coloured_gX_ne_X hw

/-- `gRay` fixes a plain `p_v(X)`. -/
theorem gRay_located_X (v : Fin n) : gRay (n := n) (located v X) = located v X := by
  apply gRay_of_not
  rintro ⟨w, hw⟩
  unfold coloured colouredWith located at hw
  injection hw with hh
  cases hh

namespace ProofStructure

variable {p : ProofStructure n}

/-- **`gRay` fixes the ray of a key**: a key's ray is `±c.p_v(g·X)` or a `t`-ray. -/
theorem gRay_keyRay (κ : RayKey n) : gRay (n := n) (p.keyRay κ) = p.keyRay κ := by
  apply gRay_of_not
  rintro ⟨w, hw⟩
  cases κ with
  | c b v => exact coloured_gX_ne_X hw
  | t b a =>
      cases ha : p.address? a with
      | none =>
          simp only [keyRay, ha] at hw
          exact absurd (colouredWith_inj hw).2.1 (by decide)
      | some cπ =>
          obtain ⟨c, π⟩ := cπ
          rw [keyRay_t ha] at hw
          exact absurd (colouredWith_inj hw).2.1 (by decide)

/-- The **union with `g·X` in its cut stars**: `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S` with every cut
star's `−c.p_v(X)` replaced by `−c.p_v(g·X)` (`gRay`). It has the same pattern of links as
the union (`ProofStructure.gUnion_linkPattern`), and its rays are the keys' rays of #234. -/
noncomputable def gUnion (_p : ProofStructure n) (R V : RawConstellation signature) :
    RawConstellation signature :=
  (R.disjointUnion V).mapRays (gRay (n := n))

/-- The star of a cut, mapped: `[−c.p_u(g·X), −c.p_w(g·X)]`, the rays of the keys `c false u`
and `c false w`. -/
theorem cutStar_mapRays_gRay (e : Edge n) :
    (cutStar e).mapRays (gRay (n := n)) =
      binaryStar (p.keyRay (.c false e.1)) (p.keyRay (.c false e.2)) := by
  unfold cutStar
  rw [binaryStar_mapRays, gRay_X, gRay_X]
  rfl

private theorem length_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {M : List β}, L.mapM f = some M → M.length = L.length
  | [], M, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      rfl
  | a :: L, M, h => by
      rw [List.mapM_cons] at h
      cases hfa : f a with
      | none => simp [hfa] at h
      | some b =>
          cases hrest : L.mapM f with
          | none => simp [hfa, hrest] at h
          | some bs =>
              have h' : b :: bs = M := by simpa [hfa, hrest] using h
              subst h'
              simp [length_of_mapM hrest]

private theorem exists_of_mapM_getElem? {α β : Type} {f : α → Option β} {L : List α}
    {M : List β} (h : L.mapM f = some M) {m : Nat} {b : β} (hb : M[m]? = some b) :
    ∃ (hm : m < L.length), f L[m] = some b := by
  have hm : m < L.length := by
    rw [← length_of_mapM h]
    exact (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b', hb', hf⟩ := List.mapM_getElem? h (List.getElem?_eq_getElem hm)
  rw [hb] at hb'
  cases hb'
  exact ⟨hm, hf⟩

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **The stars of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S` with `g·X` in its cut stars, by their keys**
(Def 4.27 and §4.3): an atom's star `[−t.addr_S(v, X), +c.p_v(g·X)]`, a tensor link's
`[−c.p_u(g·X), −c.p_w(g·X), +c.p_v(g·X)]`, a switched par link's star `[−c.p_u(g·X), +c.p_v(g·X)]`
on its kept premise `u` and `[−c.p_w(g·X)]` on the other, a conclusion's `[−c.p_v(g·X), p_v(X)]`,
for each cut `e` the star `[−c.p_{e⃖}(g·X), −c.p_{e⃗}(g·X)]`, and, at the odd index `2j + 1`, the
`j`-th axiom's vehicle star `[+t.addr_S(e⃖, X), +t.addr_S(e⃗, X)]`. -/
theorem gUnion_star_cases (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {k : Nat} {st : RawStar signature} (h : p.gUnion R V k = some st) :
    k % 2 = 0 ∧ ((∃ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? v).isSome ∧
        st = binaryStar (p.keyRay (.t false v)) (p.keyRay (.c true v))) ∨
      (∃ l ∈ p.tensors, st = ternaryStar (p.keyRay (.c false l.left))
        (p.keyRay (.c false l.right)) (p.keyRay (.c true l.principal))) ∨
      (∃ l b, (l, b) ∈ p.pars.zip choices ∧
        st = binaryStar (p.keyRay (.c false (l.chosen b))) (p.keyRay (.c true l.principal))) ∨
      (∃ l b, (l, b) ∈ p.pars.zip choices ∧ st = unaryStar (p.keyRay (.c false (l.detached b)))) ∨
      (∃ v ∈ p.conclusions, st = binaryStar (p.keyRay (.c false v)) (located v X)) ∨
      (∃ e ∈ p.cuts, st = binaryStar (p.keyRay (.c false e.1)) (p.keyRay (.c false e.2)))) ∨
      (∃ (j : Nat) (hj : j < p.axioms.length), k = 2 * j + 1 ∧
        (p.address? p.axioms[j].1).isSome ∧ (p.address? p.axioms[j].2).isSome ∧
        st = binaryStar (p.keyRay (.t true p.axioms[j].1)) (p.keyRay (.t true p.axioms[j].2))) := by
  unfold gUnion RawConstellation.mapRays at h
  cases h₀ : (R.disjointUnion V) k with
  | none => simp [h₀] at h
  | some st₀ =>
  rw [h₀, Option.map_some, Option.some.injEq] at h
  subst h
  unfold RawConstellation.disjointUnion at h₀
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h₀
    refine .inl ⟨hk, ?_⟩
    obtain ⟨-, atoms, hatoms, rfl⟩ := test?_stars hR
    have hst := List.mem_of_getElem? h₀
    simp only [List.mem_append] at hst
    rcases hst with (((hst | hst) | hst) | hst) | hst
    · obtain ⟨v, hv, hvst⟩ := List.exists_of_mapM_eq_some hatoms st₀ hst
      obtain ⟨hva, rfl⟩ := atomTestStar?_eq hvst
      refine .inl ⟨v, hv, hva, ?_⟩
      rw [binaryStar_mapRays, gRay_keyRay, gRay_keyRay]
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hst
      refine .inr (.inl ⟨l, hl, ?_⟩)
      exact (ternaryStar_mapRays _ _ _ _).trans (by rw [gRay_gX, gRay_gX, gRay_gX]; rfl)
    · obtain ⟨⟨l, b⟩, hlb, hst⟩ := List.mem_flatMap.mp hst
      unfold parTestStars at hst
      cases b
      · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
          or_false] at hst
        rcases hst with rfl | rfl
        · refine .inr (.inr (.inl ⟨l, false, hlb, ?_⟩))
          exact (binaryStar_mapRays _ _ _).trans (by rw [gRay_gX, gRay_gX]; rfl)
        · refine .inr (.inr (.inr (.inl ⟨l, false, hlb, ?_⟩)))
          exact (unaryStar_mapRays _ _).trans (by rw [gRay_gX]; rfl)
      · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl
        · refine .inr (.inr (.inr (.inl ⟨l, true, hlb, ?_⟩)))
          exact (unaryStar_mapRays _ _).trans (by rw [gRay_gX]; rfl)
        · refine .inr (.inr (.inl ⟨l, true, hlb, ?_⟩))
          exact (binaryStar_mapRays _ _ _).trans (by rw [gRay_gX, gRay_gX]; rfl)
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hst
      refine .inr (.inr (.inr (.inr (.inl ⟨v, hv, ?_⟩))))
      exact (binaryStar_mapRays _ _ _).trans (by rw [gRay_gX, gRay_located_X]; rfl)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hst
      exact .inr (.inr (.inr (.inr (.inr ⟨e, he, cutStar_mapRays_gRay e⟩))))
  · rw [ite_eq_right hk] at h₀
    obtain ⟨Vs, hVs, rfl⟩ := testVehicle?_stars hV
    obtain ⟨hj, hst⟩ := exists_of_mapM_getElem? hVs h₀
    obtain ⟨h₁, h₂, rfl⟩ := axiomStarWith?_t_eq hst
    refine .inr ⟨k / 2, hj, by omega, h₁, h₂, ?_⟩
    rw [binaryStar_mapRays, gRay_keyRay, gRay_keyRay]

end Union

/-! ## The keys of the stars, cuts allowed -/

/-- **The keys of the stars of the union with `g·X` in its cut stars**: `CorrectionGraphs`'
`ProofStructure.starKeys`, and, for each cut, its star's `[−c, −c]`. -/
def starKeysCuts (p : ProofStructure n) (choices : List Bool) : List (List (RayKey n)) :=
  p.starKeys choices ++ p.cuts.map (fun e => [.c false e.1, .c false e.2])

theorem mem_starKeysCuts {choices : List Bool} {ks : List (RayKey n)} :
    ks ∈ p.starKeysCuts choices ↔
      ks ∈ p.starKeys choices ∨ ∃ e ∈ p.cuts, ks = [.c false e.1, .c false e.2] := by
  unfold starKeysCuts
  rw [List.mem_append]
  constructor
  · rintro (h | h)
    · exact .inl h
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact .inr ⟨e, he, rfl⟩
  · rintro (h | ⟨e, he, rfl⟩)
    · exact .inl h
    · exact .inr (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- **A star with a positive `c`-key is its position's**, cuts allowed: a cut star has none. -/
theorem starKeysCuts_c_true {choices : List Bool} {ks : List (RayKey n)} {v : Fin n}
    {κ : RayKey n} (hks : ks ∈ p.starKeysCuts choices) (hv : .c true v ∈ ks) (hκ : κ ∈ ks) :
    κ = .c true v ∨ κ = .t false v ∨ ∃ u, p.PremiseEdge choices v u ∧ κ = .c false u := by
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, -, rfl⟩
  · exact starKeys_c_true hks hv hκ
  · simp at hv

/-- **A star with a negative `c`-key and another key** is that of the link the position is a
kept premise of, or the star of the cut it is an end of. -/
theorem starKeysCuts_c_false {choices : List Bool} {ks : List (RayKey n)} {v : Fin n}
    {κ : RayKey n} (hks : ks ∈ p.starKeysCuts choices) (hv : .c false v ∈ ks) (hκ : κ ∈ ks)
    (hne : κ ≠ .c false v) :
    (∃ w, p.PremiseEdge choices w v ∧ .c true w ∈ ks) ∨
      ∃ e ∈ p.cuts, ks = [.c false e.1, .c false e.2] := by
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, he, rfl⟩
  · exact .inl (starKeys_c_false hks hv hκ hne)
  · exact .inr ⟨e, he, rfl⟩

/-- **A star with a positive `t`-key is an axiom's vehicle star**, cuts allowed. -/
theorem starKeysCuts_t_true {choices : List Bool} {ks : List (RayKey n)} {v : Fin n}
    (hks : ks ∈ p.starKeysCuts choices) (hv : .t true v ∈ ks) :
    ∃ e ∈ p.axioms, ks = [.t true e.1, .t true e.2] := by
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, -, rfl⟩
  · exact starKeys_t_true hks hv
  · simp at hv

/-- **A star with a negative `t`-key is its atom's**, cuts allowed. -/
theorem starKeysCuts_t_false {choices : List Bool} {ks : List (RayKey n)} {v : Fin n}
    (hks : ks ∈ p.starKeysCuts choices) (hv : .t false v ∈ ks) : .c true v ∈ ks := by
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, -, rfl⟩
  · exact starKeys_t_false hks hv
  · simp at hv

/-- **A star with two keys has a positive `c`-key, or is a vehicle star or a cut star.** -/
theorem starKeysCuts_two {choices : List Bool} {ks : List (RayKey n)} {κ κ' : RayKey n}
    (hks : ks ∈ p.starKeysCuts choices) (hκ : κ ∈ ks) (hκ' : κ' ∈ ks) (hne : κ ≠ κ') :
    (∃ v, .c true v ∈ ks) ∨ (∃ e ∈ p.axioms, ks = [.t true e.1, .t true e.2]) ∨
      ∃ e ∈ p.cuts, ks = [.c false e.1, .c false e.2] := by
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, he, rfl⟩
  · rcases starKeys_two hks hκ hκ' hne with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · exact .inr (.inr ⟨e, he, rfl⟩)

/-- The ends of a cut are live. -/
theorem live_of_mem_cuts (hwf : p.WellFormed = true) {e : Edge n} (he : e ∈ p.cuts) :
    e.1 ∈ p.live ∧ e.2 ∈ p.live := by
  obtain ⟨-, -, -, hcut, -⟩ := (wellFormed_iff p).mp hwf
  exact ⟨(hcut e he).1, (hcut e he).2.1⟩

/-- **The keys of the stars are in use**, cuts allowed. -/
theorem keyInUse_of_mem_starKeysCuts (hwf : p.WellFormed = true) {choices : List Bool}
    (hends : ∀ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? v).isSome)
    {ks : List (RayKey n)} {κ : RayKey n} (hks : ks ∈ p.starKeysCuts choices) (hκ : κ ∈ ks) :
    p.KeyInUse κ := by
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, he, rfl⟩
  · exact keyInUse_of_mem_starKeys hwf hends hks hκ
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact (live_of_mem_cuts hwf he).1
    · exact (live_of_mem_cuts hwf he).2

/-- `±c.u` has its colour selected for `{±c} ∪ {±t}`. -/
theorem hasSelectedColour_c' (b : Bool) (u : Term signature) :
    HasSelectedColour selectCT (coloured b u) :=
  Or.inl (Or.inl rfl)

/-- **A key's ray has its colour selected** for `{±c} ∪ {±t}`. -/
theorem keyRay_selected (κ : RayKey n) : HasSelectedColour selectCT (p.keyRay κ) := by
  cases κ with
  | c b v => exact hasSelectedColour_c' b _
  | t b a =>
      cases ha : p.address? a with
      | none =>
          simp only [keyRay, ha]
          exact Or.inl (Or.inr rfl)
      | some cπ =>
          obtain ⟨c, π⟩ := cπ
          rw [keyRay_t ha]
          exact Or.inl (Or.inr rfl)

/-! ## The stars of the union with `g·X` in its cut stars, by their keys -/

theorem binaryStar_index_cases {t u : Term signature} (i : Fin (binaryStar t u).1) :
    (i.val = 0 ∧ (binaryStar t u).2 i = t) ∨ (i.val = 1 ∧ (binaryStar t u).2 i = u) := by
  have hi : i.val < 2 := i.isLt
  change (i.val = 0 ∧ (if i.val = 0 then t else u) = t) ∨
    (i.val = 1 ∧ (if i.val = 0 then t else u) = u)
  by_cases h : i.val = 0
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨by omega, ite_eq_right h⟩

theorem ternaryStar_index_cases {t u w : Term signature} (i : Fin (ternaryStar t u w).1) :
    (i.val = 0 ∧ (ternaryStar t u w).2 i = t) ∨ (i.val = 1 ∧ (ternaryStar t u w).2 i = u) ∨
      (i.val = 2 ∧ (ternaryStar t u w).2 i = w) := by
  have hi : i.val < 3 := i.isLt
  change (i.val = 0 ∧ (if i.val = 0 then t else if i.val = 1 then u else w) = t) ∨
    (i.val = 1 ∧ (if i.val = 0 then t else if i.val = 1 then u else w) = u) ∨
    (i.val = 2 ∧ (if i.val = 0 then t else if i.val = 1 then u else w) = w)
  by_cases h0 : i.val = 0
  · exact .inl ⟨h0, ite_eq_left h0⟩
  · rw [ite_eq_right h0]
    by_cases h1 : i.val = 1
    · exact .inr (.inl ⟨h1, ite_eq_left h1⟩)
    · exact .inr (.inr ⟨by omega, ite_eq_right h1⟩)

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **Each star of the union with `g·X` in its cut stars is one of `starKeysCuts`**: each of
its rays is the ray of one of the list's keys, or plain, and each of the list's keys has its
ray in the star. -/
theorem gUnion_star_keys (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {k : Nat} {st : RawStar signature} (h : p.gUnion R V k = some st) :
    ∃ ks ∈ p.starKeysCuts choices,
      (∀ i : Fin st.1, (∃ κ ∈ ks, st.2 i = p.keyRay κ) ∨ PlainTerm (st.2 i)) ∧
        ∀ κ ∈ ks, ∃ i : Fin st.1, st.2 i = p.keyRay κ := by
  have hbin : ∀ (κ₁ κ₂ : RayKey n) (ks : List (RayKey n)), ks = [κ₁, κ₂] →
      ks ∈ p.starKeysCuts choices →
      ∃ ks ∈ p.starKeysCuts choices,
        (∀ i : Fin (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)).1,
          (∃ κ ∈ ks, (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)).2 i = p.keyRay κ) ∨
            PlainTerm ((binaryStar (p.keyRay κ₁) (p.keyRay κ₂)).2 i)) ∧
        ∀ κ ∈ ks, ∃ i : Fin (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)).1,
          (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)).2 i = p.keyRay κ := by
    rintro κ₁ κ₂ ks rfl hks
    refine ⟨_, hks, fun i => .inl ?_, fun κ hκ => ?_⟩
    · rcases binaryStar_index_cases i with ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · exact ⟨⟨0, (by decide : 0 < 2)⟩, rfl⟩
      · exact ⟨⟨1, (by decide : 1 < 2)⟩, rfl⟩
  rcases gUnion_star_cases hR hV h with ⟨-, ⟨v, hv, -, rfl⟩ | ⟨l, hl, rfl⟩ |
      ⟨l, b, hlb, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩⟩ | ⟨j, hj, -, -, -, rfl⟩
  · exact hbin _ _ _ rfl (mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr (.inl ⟨v, hv, rfl⟩))))
  · refine ⟨_, mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr (.inr (.inl ⟨l, hl, rfl⟩)))),
      fun i => .inl ?_, fun κ hκ => ?_⟩
    · rcases ternaryStar_index_cases i with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl | rfl
      · exact ⟨⟨0, (by decide : 0 < 3)⟩, rfl⟩
      · exact ⟨⟨1, (by decide : 1 < 3)⟩, rfl⟩
      · exact ⟨⟨2, (by decide : 2 < 3)⟩, rfl⟩
  · exact hbin _ _ _ rfl
      (mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr (.inr (.inr (.inl ⟨l, b, hlb, rfl⟩))))))
  · refine ⟨_, mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr
      (.inr (.inr (.inr (.inl ⟨l, b, hlb, rfl⟩)))))),
      fun i => .inl ⟨_, List.mem_singleton_self _, rfl⟩, fun κ hκ => ?_⟩
    rw [List.mem_singleton] at hκ
    subst hκ
    exact ⟨⟨0, (by decide : 0 < 1)⟩, rfl⟩
  · refine ⟨_, mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr
      (.inr (.inr (.inr (.inr (.inl ⟨v, hv, rfl⟩))))))), fun i => ?_, fun κ hκ => ?_⟩
    · rcases binaryStar_index_cases i with ⟨-, h⟩ | ⟨-, h⟩
      · exact .inl ⟨_, List.mem_singleton_self _, h⟩
      · rw [h]
        exact .inr (plainTerm_located v plainTerm_X)
    · rw [List.mem_singleton] at hκ
      subst hκ
      exact ⟨⟨0, (by decide : 0 < 2)⟩, rfl⟩
  · exact hbin _ _ _ rfl (mem_starKeysCuts.mpr (.inr ⟨e, he, rfl⟩))
  · exact hbin _ _ _ rfl (mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr
      (.inr (.inr (.inr (.inr (.inr ⟨p.axioms[j], List.getElem_mem hj, rfl⟩))))))))

/-- The even part of the union with `g·X` is the test with `g·X`. -/
theorem gUnion_even (k : Nat) (hk : k % 2 = 0) :
    p.gUnion R V k = (R.mapRays (gRay (n := n))) (k / 2) := by
  unfold gUnion RawConstellation.mapRays RawConstellation.disjointUnion
  rw [ite_eq_left hk]

/-- The odd part of the union with `g·X` is the vehicle, its rays mapped. -/
theorem gUnion_odd (k : Nat) (hk : ¬ k % 2 = 0) :
    p.gUnion R V k = (V.mapRays (gRay (n := n))) (k / 2) := by
  unfold gUnion RawConstellation.mapRays RawConstellation.disjointUnion
  rw [ite_eq_right hk]

/-- **A ray of the union with `g·X` with a `c`-key is a ray of the test with `g·X`**, at the
same position. -/
theorem gUnion_ray_c (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (p.gUnion R V) k) {b : Bool}
    {v : Fin n} (hv : v ∈ p.live) (hr : r.value = p.keyRay (.c b v)) :
    k % 2 = 0 ∧ ∃ r₀ : IndexedRay (R.mapRays (gRay (n := n))) (k / 2),
      r₀.index.val = r.index.val ∧ r₀.value = r.value := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  have hk : k % 2 = 0 := by
    rcases gUnion_star_cases hR hV r.found with ⟨hk', -⟩ | ⟨j, hj, hkj, -, -, hst⟩
    · exact hk'
    · exfalso
      obtain ⟨i, -, hrv⟩ := IndexedRay.exists_eq_of_found r (r.found.trans (congrArg some hst))
      have hκ : ∀ x : Bool, p.KeyInUse (.t true (axiomEnd p.axioms[j] x)) := fun x =>
        ⟨axiomEnd_mem_ends hj x, hends _ (axiomEnd_mem_ends hj x)⟩
      rcases binaryStar_index_cases i with ⟨-, hi⟩ | ⟨-, hi⟩
      · have := keyRay_inj hwf (hκ false) (κ' := .c b v) hv (hi.symm.trans (hrv.symm.trans hr))
        cases this
      · have := keyRay_inj hwf (hκ true) (κ' := .c b v) hv (hi.symm.trans (hrv.symm.trans hr))
        cases this
  refine ⟨hk, ⟨r.count, r.star, (gUnion_even k hk).symm.trans r.found, r.index⟩, rfl, rfl⟩

/-- The keys of the stars, by kind, are in use. -/
private theorem keyInUse_kinds (hwf : p.WellFormed = true) :
    (∀ l ∈ p.tensors, ∀ b, p.KeyInUse (.c b l.left) ∧ p.KeyInUse (.c b l.right) ∧
        p.KeyInUse (.c b l.principal)) ∧
      (∀ l b, (l, b) ∈ p.pars.zip choices → ∀ b', p.KeyInUse (.c b' (l.chosen b)) ∧
        p.KeyInUse (.c b' (l.detached b)) ∧ p.KeyInUse (.c b' l.principal)) ∧
      (∀ v ∈ p.conclusions, ∀ b, p.KeyInUse (.c b v)) ∧
      (∀ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), ∀ b, p.KeyInUse (.c b v)) ∧
      (∀ e ∈ p.cuts, ∀ b, p.KeyInUse (.c b e.1) ∧ p.KeyInUse (.c b e.2)) := by
  obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  refine ⟨fun l hl _ => ?_, fun l b hlb _ => ?_, fun v hv _ => (List.mem_filter.mp hv).1,
    fun v hv _ => ?_, fun e he _ => live_of_mem_cuts hwf he⟩
  · have h := hlk l (List.mem_append_left _ hl)
    exact ⟨h.2.1, h.2.2, h.1⟩
  · have h := hlk l (List.mem_append_right _ (List.of_mem_zip hlb).1)
    unfold BinaryLink.chosen BinaryLink.detached
    cases b
    · exact ⟨h.2.1, h.2.2, h.1⟩
    · exact ⟨h.2.2, h.2.1, h.1⟩
  · obtain ⟨e, he, hev⟩ := exists_axiom_of_mem_ends hv
    exact mem_live_of_mem_axioms hwf he hev

/-- **A negative `t`-ray of the union with `g·X` is at position `0` of its atom's star**,
which carries the atom's positive `c`-key too. -/
theorem gUnion_ray_t_false (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (p.gUnion R V) k) {a : Fin n}
    (ha : p.KeyInUse (.t false a)) (hr : r.value = p.keyRay (.t false a)) :
    r.index.val = 0 ∧ ∃ r₁ : IndexedRay (p.gUnion R V) k, r₁.value = p.keyRay (.c true a) := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨hT, hP, hC, hA, hX⟩ := keyInUse_kinds (choices := choices) hwf
  have hne : ∀ {κ : RayKey n}, p.KeyInUse κ → (∀ x, κ ≠ .t false x) →
      p.keyRay κ ≠ p.keyRay (.t false a) := fun hκ hκt h =>
    hκt a (keyRay_inj hwf hκ ha h)
  rcases gUnion_star_cases hR hV r.found with
    ⟨-, ⟨v, hv, hva, hst⟩ | ⟨l, hl, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨v, hv, hst⟩ |
      ⟨e, he, hst⟩⟩ | ⟨j, hj, -, -, -, hst⟩ <;>
    obtain ⟨i, hi, hrv⟩ := IndexedRay.exists_eq_of_found r (r.found.trans (congrArg some hst))
  · rcases binaryStar_index_cases i with ⟨h0, hi'⟩ | ⟨-, hi'⟩
    · have hva' := keyRay_inj hwf (κ := .t false v) ⟨hv, hva⟩ ha
        (hi'.symm.trans (hrv.symm.trans hr))
      cases hva'
      exact ⟨hi.trans h0, ⟨2, _, r.found.trans (congrArg some hst), ⟨1, by decide⟩⟩, rfl⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hA v hv true) (by simp))
  · rcases ternaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).2.1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl true).2.2 (by simp))
  · rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb true).2.2 (by simp))
  · exact absurd (hrv.symm.trans hr) (hne (hP l b hlb false).2.1 (by simp))
  · rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hC v hv false) (by simp))
    · have hplain : PlainTerm (p.keyRay (.t false a)) := by
        rw [← hr, hrv, hi']
        exact plainTerm_located v plainTerm_X
      exact absurd hplain (not_plainTerm_keyRay _)
  · rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hX e he false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hX e he false).2 (by simp))
  · have hκ : ∀ x : Bool, p.KeyInUse (.t true (axiomEnd p.axioms[j] x)) := fun x =>
      ⟨axiomEnd_mem_ends hj x, hends _ (axiomEnd_mem_ends hj x)⟩
    rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hκ false) (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hκ true) (by simp))

/-- **A positive `t`-ray of the union with `g·X` is in the vehicle star of its atom's axiom**,
at the atom's end. -/
theorem gUnion_ray_t_true (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (p.gUnion R V) k) {a : Fin n}
    (ha : p.KeyInUse (.t true a)) (hr : r.value = p.keyRay (.t true a)) :
    ∃ (j : Nat) (hj : j < p.axioms.length) (x : Bool), k = 2 * j + 1 ∧
      r.index.val = (if x then 1 else 0) ∧ axiomEnd p.axioms[j] x = a := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨hT, hP, hC, hA, hX⟩ := keyInUse_kinds (choices := choices) hwf
  have hne : ∀ {κ : RayKey n}, p.KeyInUse κ → (∀ x, κ ≠ .t true x) →
      p.keyRay κ ≠ p.keyRay (.t true a) := fun hκ hκt h =>
    hκt a (keyRay_inj hwf hκ ha h)
  rcases gUnion_star_cases hR hV r.found with
    ⟨-, ⟨v, hv, hva, hst⟩ | ⟨l, hl, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨v, hv, hst⟩ |
      ⟨e, he, hst⟩⟩ | ⟨j, hj, hk, -, -, hst⟩ <;>
    obtain ⟨i, hi, hrv⟩ := IndexedRay.exists_eq_of_found r (r.found.trans (congrArg some hst))
  · rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr))
        (hne (κ := .t false v) ⟨hv, hva⟩ (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hA v hv true) (by simp))
  · rcases ternaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).2.1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl true).2.2 (by simp))
  · rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb true).2.2 (by simp))
  · exact absurd (hrv.symm.trans hr) (hne (hP l b hlb false).2.1 (by simp))
  · rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hC v hv false) (by simp))
    · have hplain : PlainTerm (p.keyRay (.t true a)) := by
        rw [← hr, hrv, hi']
        exact plainTerm_located v plainTerm_X
      exact absurd hplain (not_plainTerm_keyRay _)
  · rcases binaryStar_index_cases i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hX e he false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hX e he false).2 (by simp))
  · have hκ : ∀ x : Bool, p.KeyInUse (.t true (axiomEnd p.axioms[j] x)) := fun x =>
      ⟨axiomEnd_mem_ends hj x, hends _ (axiomEnd_mem_ends hj x)⟩
    rcases binaryStar_index_cases i with ⟨h0, hi'⟩ | ⟨h1, hi'⟩
    · have := keyRay_inj hwf (hκ false) ha (hi'.symm.trans (hrv.symm.trans hr))
      cases this
      exact ⟨j, hj, false, hk, hi.trans h0, rfl⟩
    · have := keyRay_inj hwf (hκ true) ha (hi'.symm.trans (hrv.symm.trans hr))
      cases this
      exact ⟨j, hj, true, hk, hi.trans h1, rfl⟩

/-- **Each key in use is carried by at most one ray of the union with `g·X`**, cuts allowed.
For `c`-keys this is #236's count of keys of a test with cuts, which `gRay` keeps; a `t`-key's
ray is at a fixed place of its atom's star or of its axiom's vehicle star. -/
theorem gUnion_key_unique (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {κ : RayKey n} (hκ : p.KeyInUse κ) {k k' : Nat}
    (r : IndexedRay (p.gUnion R V) k) (r' : IndexedRay (p.gUnion R V) k')
    (hr : r.value = p.keyRay κ) (hr' : r'.value = p.keyRay κ) :
    k = k' ∧ r.index.val = r'.index.val := by
  have hc : ∀ {b : Bool} {v : Fin n} {k k' : Nat} (r : IndexedRay (p.gUnion R V) k)
      (r' : IndexedRay (p.gUnion R V) k'), v ∈ p.live → r.value = p.keyRay (.c b v) →
        r'.value = p.keyRay (.c b v) → k = k' ∧ r.index.val = r'.index.val := by
    intro b v k k' r r' hv hr hr'
    obtain ⟨hk, r₀, hr₀i, hr₀v⟩ := gUnion_ray_c hwf hR hV r hv hr
    obtain ⟨hk', r₀', hr₀i', hr₀v'⟩ := gUnion_ray_c hwf hR hV r' hv hr'
    obtain ⟨hlen, atoms, hatoms, hRL⟩ := test?_stars hR
    have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
    subst hRL'
    have hmap := RawConstellation.mapRays_ofList (gRay (n := n)) (testStars p choices atoms)
    let r₁ : IndexedRay (RawConstellation.ofList ((testStars p choices atoms).map
        (RawStar.mapRays (gRay (n := n))))) (k / 2) :=
      ⟨r₀.count, r₀.star, (congrFun hmap (k / 2)).symm.trans r₀.found, r₀.index⟩
    let r₁' : IndexedRay (RawConstellation.ofList ((testStars p choices atoms).map
        (RawStar.mapRays (gRay (n := n))))) (k' / 2) :=
      ⟨r₀'.count, r₀'.star, (congrFun hmap (k' / 2)).symm.trans r₀'.found, r₀'.index⟩
    have hkey : cKey (n := n) r₁.value = some (b, v) := by
      show cKey r₀.value = _
      rw [hr₀v, hr]
      exact cKey_coloured b v
    have hkey' : cKey (n := n) r₁'.value = some (b, v) := by
      show cKey r₀'.value = _
      rw [hr₀v', hr']
      exact cKey_coloured b v
    have hle : (keyList (n := n) ((testStars p choices atoms).map
        (RawStar.mapRays (gRay (n := n))))).count (b, v) ≤ 1 := by
      rw [keyList_map_gRay]
      exact count_testKeyList_test_le hwf hlen hatoms (b, v)
    obtain ⟨h1, h2⟩ := ofList_key_unique hle r₁ r₁' hkey hkey'
    have h2' : r₀.index.val = r₀'.index.val := h2
    exact ⟨by omega, by omega⟩
  cases κ with
  | c b v => exact hc r r' hκ hr hr'
  | t b a =>
      cases b with
      | false =>
          obtain ⟨h0, r₁, hr₁⟩ := gUnion_ray_t_false hwf hR hV r hκ hr
          obtain ⟨h0', r₁', hr₁'⟩ := gUnion_ray_t_false hwf hR hV r' hκ hr'
          have hlive : a ∈ p.live := by
            obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends hκ.1
            exact mem_live_of_mem_axioms hwf he hea
          exact ⟨(hc r₁ r₁' hlive hr₁ hr₁').1, h0.trans h0'.symm⟩
      | true =>
          obtain ⟨j, hj, x, hk, hi, hja⟩ := gUnion_ray_t_true hwf hR hV r hκ hr
          obtain ⟨j', hj', x', hk', hi', hja'⟩ := gUnion_ray_t_true hwf hR hV r' hκ hr'
          obtain ⟨rfl, rfl⟩ := axiomEnd_inj hwf hj hj' (hja.trans hja'.symm)
          exact ⟨hk.trans hk'.symm, hi.trans hi'.symm⟩

/-- **A star of the union with `g·X` carries exactly the keys of one list of
`starKeysCuts`.** -/
theorem gUnion_keys_iff (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} {st : RawStar signature}
    (h : p.gUnion R V k = some st) :
    ∃ ks ∈ p.starKeysCuts choices, ∀ κ, p.KeyInUse κ →
      ((∃ r : IndexedRay (p.gUnion R V) k, r.value = p.keyRay κ) ↔ κ ∈ ks) := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨ks, hks, hrays, hkeys⟩ := gUnion_star_keys hR hV h
  refine ⟨ks, hks, fun κ hκ => ⟨fun ⟨r, hr⟩ => ?_, fun hmem => ?_⟩⟩
  · obtain ⟨i, -, hri⟩ := IndexedRay.exists_eq_of_found r h
    rcases hrays i with ⟨κ', hκ', hi⟩ | hplain
    · rw [keyRay_inj hwf hκ (keyInUse_of_mem_starKeysCuts hwf hends hks hκ')
        (hr.symm.trans (hri.trans hi))]
      exact hκ'
    · rw [← hri, hr] at hplain
      exact absurd hplain (not_plainTerm_keyRay κ)
  · obtain ⟨i, hi⟩ := hkeys κ hmem
    exact ⟨⟨st.1, st.2, h, i⟩, hi⟩

/-- A star of the test is a star of the union with `g·X`, mapped. -/
private theorem exists_gUnion_of_mem_test {st : RawStar signature}
    {atoms : List (RawStar signature)}
    (hRL : R = RawConstellation.ofList (testStars p choices atoms))
    (hst : st ∈ testStars p choices atoms) :
    ∃ k, p.gUnion R V k = some (st.mapRays (gRay (n := n))) := by
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hst
  refine ⟨2 * m, ?_⟩
  rw [gUnion_even (2 * m) (by omega), Nat.mul_div_cancel_left m (by decide), hRL,
    RawConstellation.mapRays_ofList]
  show (List.map (RawStar.mapRays gRay) (testStars p choices atoms))[m]? = _
  rw [List.getElem?_map, hm]
  rfl

/-- **Every list of `starKeysCuts` is the keys of a star of the union with `g·X`.** -/
theorem gUnion_exists_star (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {ks : List (RayKey n)} (hks : ks ∈ p.starKeysCuts choices) :
    ∃ k, ∀ κ ∈ ks, ∃ r : IndexedRay (p.gUnion R V) k, r.value = p.keyRay κ := by
  obtain ⟨hlen, atoms, hatoms, hRL⟩ := test?_stars hR
  have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
  have hmem : ∀ {st}, st ∈ atoms ∨ st ∈ p.tensors.map tensorTestStar ∨
      st ∈ (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) ∨
      st ∈ p.conclusions.map conclusionTestStar ∨ st ∈ p.cuts.map cutStar →
        st ∈ testStars p choices atoms := by
    intro st h
    unfold testStars
    simp only [List.mem_append]
    rcases h with h | h | h | h | h
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
    · exact .inr h
  have hbin : ∀ {k : Nat} {κ₁ κ₂ : RayKey n},
      p.gUnion R V k = some (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)) →
        ∀ κ ∈ [κ₁, κ₂], ∃ r : IndexedRay (p.gUnion R V) k, r.value = p.keyRay κ := by
    intro k κ₁ κ₂ hk κ hκ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact ⟨⟨2, _, hk, ⟨0, by decide⟩⟩, rfl⟩
    · exact ⟨⟨2, _, hk, ⟨1, by decide⟩⟩, rfl⟩
  have hmap2 : ∀ κ₁ κ₂ : RayKey n, (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)).mapRays
      (gRay (n := n)) = binaryStar (p.keyRay κ₁) (p.keyRay κ₂) := fun κ₁ κ₂ => by
    rw [binaryStar_mapRays, gRay_keyRay, gRay_keyRay]
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, he, rfl⟩
  · rcases mem_starKeys.mp hks with ⟨v, hv, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ |
        ⟨l, b, hlb, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
    · obtain ⟨st, hst⟩ := List.exists_of_mapM_mem hatoms hv
      obtain ⟨k, hk⟩ := exists_gUnion_of_mem_test (V := V) hRL'
        (hmem (.inl (List.mem_mapM_of_mem hatoms hv hst)))
      rw [(atomTestStar?_eq hst).2, hmap2] at hk
      exact ⟨k, hbin hk⟩
    · obtain ⟨k, hk⟩ := exists_gUnion_of_mem_test (V := V) hRL'
        (hmem (.inr (.inl (List.mem_map.mpr ⟨l, hl, rfl⟩))))
      have hk' : p.gUnion R V k = some (ternaryStar (p.keyRay (.c false l.left))
          (p.keyRay (.c false l.right)) (p.keyRay (.c true l.principal))) := by
        rw [hk]
        exact congrArg some ((ternaryStar_mapRays _ _ _ _).trans (by
          rw [gRay_gX, gRay_gX, gRay_gX]; rfl))
      refine ⟨k, fun κ hκ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl | rfl
      · exact ⟨⟨3, _, hk', ⟨0, by decide⟩⟩, rfl⟩
      · exact ⟨⟨3, _, hk', ⟨1, by decide⟩⟩, rfl⟩
      · exact ⟨⟨3, _, hk', ⟨2, by decide⟩⟩, rfl⟩
    · have hst : binaryStar (p.keyRay (.c false (l.chosen b))) (p.keyRay (.c true l.principal)) ∈
          (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) := by
        refine List.mem_flatMap.mpr ⟨(l, b), hlb, ?_⟩
        unfold parTestStars BinaryLink.chosen
        cases b <;> simp [keyRay_c]
      obtain ⟨k, hk⟩ := exists_gUnion_of_mem_test (V := V) hRL' (hmem (.inr (.inr (.inl hst))))
      rw [hmap2] at hk
      exact ⟨k, hbin hk⟩
    · have hst : unaryStar (p.keyRay (.c false (l.detached b))) ∈
          (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) := by
        refine List.mem_flatMap.mpr ⟨(l, b), hlb, ?_⟩
        unfold parTestStars BinaryLink.detached
        cases b <;> simp [keyRay_c]
      obtain ⟨k, hk⟩ := exists_gUnion_of_mem_test (V := V) hRL' (hmem (.inr (.inr (.inl hst))))
      rw [unaryStar_mapRays, gRay_keyRay] at hk
      refine ⟨k, fun κ hκ => ?_⟩
      rw [List.mem_singleton] at hκ
      subst hκ
      exact ⟨⟨1, _, hk, ⟨0, by decide⟩⟩, rfl⟩
    · obtain ⟨k, hk⟩ := exists_gUnion_of_mem_test (V := V) hRL'
        (hmem (.inr (.inr (.inr (.inl (List.mem_map.mpr ⟨v, hv, rfl⟩))))))
      have hk' : p.gUnion R V k = some (binaryStar (p.keyRay (.c false v)) (located v X)) := by
        rw [hk]
        exact congrArg some ((binaryStar_mapRays _ _ _).trans (by
          rw [gRay_gX, gRay_located_X]; rfl))
      refine ⟨k, fun κ hκ => ?_⟩
      rw [List.mem_singleton] at hκ
      subst hκ
      exact ⟨⟨2, _, hk', ⟨0, by decide⟩⟩, rfl⟩
    · obtain ⟨Vs, hVs, rfl⟩ := testVehicle?_stars hV
      obtain ⟨st, hst⟩ := List.exists_of_mapM_mem hVs he
      obtain ⟨m, hm⟩ := List.getElem?_of_mem (List.mem_mapM_of_mem hVs he hst)
      have hk : p.gUnion R (RawConstellation.ofList Vs) (2 * m + 1) =
          some (st.mapRays (gRay (n := n))) := by
        rw [gUnion_odd (2 * m + 1) (by omega), RawConstellation.mapRays_ofList]
        show (List.map (RawStar.mapRays gRay) Vs)[(2 * m + 1) / 2]? = _
        rw [show (2 * m + 1) / 2 = m by omega, List.getElem?_map, hm]
        rfl
      rw [(axiomStarWith?_t_eq hst).2.2, hmap2] at hk
      exact ⟨_, hbin hk⟩
  · obtain ⟨k, hk⟩ := exists_gUnion_of_mem_test (V := V) hRL'
      (hmem (.inr (.inr (.inr (.inr (List.mem_map.mpr ⟨e, he, rfl⟩))))))
    rw [cutStar_mapRays_gRay] at hk
    exact ⟨k, hbin hk⟩

/-- A selected ray of the union with `g·X` is the ray of a key in use. -/
theorem gUnion_ray_keyed (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (r : IndexedRay (p.gUnion R V) k)
    (hsel : HasSelectedColour selectCT r.value) :
    ∃ κ, p.KeyInUse κ ∧ r.value = p.keyRay κ := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨ks, hks, hrays, -⟩ := gUnion_star_keys hR hV r.found
  rcases hrays r.index with ⟨κ, hκ, hi⟩ | hplain
  · exact ⟨κ, keyInUse_of_mem_starKeysCuts hwf hends hks hκ, hi⟩
  · exact absurd hsel (PlainTerm.not_hasSelectedColour hplain)

/-- **A traversal of a link of the union with `g·X` leaves by the ray of a key and arrives by
the ray of its complement.** -/
theorem gUnion_dart_keys (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) (t : DependencyDart (p.gUnion R V) selectCT) :
    ∃ κ, p.KeyInUse κ ∧ t.tailRay.2.value = p.keyRay κ ∧ t.headRay.2.value = p.keyRay κ.comp := by
  have hd := t.rays_dual
  obtain ⟨κ, hκ, hκv⟩ := gUnion_ray_keyed hwf hR hV t.tailRay.2 hd.1
  obtain ⟨κ', hκ', hκ'v⟩ := gUnion_ray_keyed hwf hR hV t.headRay.2 hd.2.1
  rw [hκv, hκ'v] at hd
  have := eq_comp_of_dual_keyRay hwf hκ hκ' hd
  subst this
  exact ⟨κ, hκ, hκv, hκ'v⟩

/-- **Leaving by the ray one arrived by is traversing back**, in the union with `g·X`: every
ray has one partner. -/
theorem gUnion_reverses (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {t u : DependencyDart (p.gUnion R V) selectCT}
    (hc : u.tail = t.head) (hp : u.tailPosition = t.headPosition) : t.Reverses u := by
  obtain ⟨κ, hκ, ht, ht'⟩ := gUnion_dart_keys hwf hR hV t
  obtain ⟨κ', hκ', hu, hu'⟩ := gUnion_dart_keys hwf hR hV u
  have hsame : u.tailRay.2.value = t.headRay.2.value :=
    IndexedRay.value_eq_of_eq (by rw [← DependencyDart.tail_eq, ← DependencyDart.head_eq, hc]) _ _
      (by rw [← DependencyDart.tailPosition_eq, ← DependencyDart.headPosition_eq, hp])
  have hκκ : κ' = κ.comp := keyRay_inj hwf hκ' hκ.comp (hu.symm.trans (hsame.trans ht'))
  subst hκκ
  rw [RayKey.comp_comp] at hu'
  obtain ⟨h1, h2⟩ := gUnion_key_unique hwf hR hV hκ u.headRay.2 t.tailRay.2 hu' ht
  refine ⟨hc, hp, ?_, ?_⟩
  · rw [DependencyDart.head_eq, DependencyDart.tail_eq]
    exact h1
  · rw [DependencyDart.headPosition_eq, DependencyDart.tailPosition_eq]
    exact h2

end Union

/-! ## The edges of a switching graph, cuts allowed -/

/-- The edges a switching keeps from the tensor and par links: in the switching graph they come
after the axioms and before the cuts. -/
def keptEdges (p : ProofStructure n) (choices : List Bool) : List (Edge n) :=
  p.tensors.flatMap (fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
    (p.pars.zip choices).map (fun lb => (lb.1.principal, lb.1.chosen lb.2))

theorem switching_edges_cuts (choices : List Bool) :
    (p.switching choices).edges = p.axioms ++ (p.keptEdges choices ++ p.cuts) :=
  switching_edges choices

theorem length_switching_edges (choices : List Bool) :
    (p.switching choices).edges.length =
      p.axioms.length + (p.keptEdges choices).length + p.cuts.length := by
  rw [switching_edges_cuts]
  simp only [List.length_append]
  omega

/-- The edges after the axioms and before the cuts are the kept premise edges. -/
theorem switching_edges_getElem_kept (choices : List Bool) {m : Nat}
    (hm : m < (p.switching choices).edges.length) (hle : p.axioms.length ≤ m)
    (hlt : m < p.axioms.length + (p.keptEdges choices).length) :
    (p.switching choices).edges[m] = (p.keptEdges choices)[m - p.axioms.length]'(by omega) := by
  simp only [switching_edges_cuts]
  rw [List.getElem_append_right hle, List.getElem_append_left]

/-- The last edges are the cuts. -/
theorem switching_edges_getElem_cut (choices : List Bool) {m : Nat}
    (hm : m < (p.switching choices).edges.length)
    (hle : p.axioms.length + (p.keptEdges choices).length ≤ m) :
    (p.switching choices).edges[m] =
      p.cuts[m - p.axioms.length - (p.keptEdges choices).length]'(by
        have := length_switching_edges (p := p) choices
        omega) := by
  simp only [switching_edges_cuts]
  rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]

/-- **The kept premise edges are the premise edges.** -/
theorem mem_keptEdges {choices : List Bool} {w u : Fin n} :
    (w, u) ∈ p.keptEdges choices ↔ p.PremiseEdge choices w u := by
  unfold keptEdges
  constructor
  · intro hmem
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨l, hl, rfl, .inl rfl⟩
      · exact .inl ⟨l, hl, rfl, .inr rfl⟩
    · obtain ⟨⟨l, b⟩, hlb, h⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨l, b, hlb, rfl, rfl⟩
  · rintro (⟨l, hl, rfl, rfl | rfl⟩ | ⟨l, b, hlb, rfl, rfl⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(l, b), hlb, rfl⟩)

/-- **The edges of a switching graph after the axioms and before the cuts are its premise
edges**, cuts allowed. -/
theorem premiseEdge_iff_cuts {choices : List Bool} {w u : Fin n} :
    p.PremiseEdge choices w u ↔ ∃ (m : Nat) (hm : m < (p.switching choices).edges.length),
      p.axioms.length ≤ m ∧ m < p.axioms.length + (p.keptEdges choices).length ∧
        (p.switching choices).edges[m] = (w, u) := by
  have hlen := length_switching_edges (p := p) choices
  constructor
  · intro h
    obtain ⟨i, hi, hiwu⟩ := List.getElem_of_mem (mem_keptEdges.mpr h)
    refine ⟨p.axioms.length + i, by omega, Nat.le_add_right _ _, by omega, ?_⟩
    rw [switching_edges_getElem_kept choices _ (Nat.le_add_right _ _) (by omega)]
    simp only [Nat.add_sub_cancel_left]
    exact hiwu
  · rintro ⟨m, hm, hle, hlt, hmwu⟩
    rw [switching_edges_getElem_kept choices hm hle hlt] at hmwu
    exact mem_keptEdges.mp (hmwu ▸ List.getElem_mem _)

/-- A premise edge joins its ends in the switching graph, cuts allowed. -/
theorem PremiseEdge.reach_cuts {choices : List Bool} {w u : Fin n}
    (h : p.PremiseEdge choices w u) : (p.switching choices).Reach w u := by
  obtain ⟨m, hm, -, -, hmwu⟩ := premiseEdge_iff_cuts.mp h
  have := SwitchingGraph.Reach.single (g := p.switching choices) (⟨m, hm⟩, false)
  rwa [SwitchingGraph.tail_false, SwitchingGraph.head_false, hmwu] at this

/-- The traversal of the `j`-th cut from its end `x`. -/
def cutDart (p : ProofStructure n) (choices : List Bool) {j : Nat} (hj : j < p.cuts.length)
    (x : Bool) : (p.switching choices).Dart :=
  (⟨p.axioms.length + (p.keptEdges choices).length + j, by
    rw [length_switching_edges]; omega⟩, x)

theorem cutDart_edge {choices : List Bool} {j : Nat} (hj : j < p.cuts.length) (x : Bool) :
    (p.switching choices).edges[(p.cutDart choices hj x).1] = p.cuts[j] := by
  have key : ∀ (m : Nat) (hm : m < (p.switching choices).edges.length),
      m = p.axioms.length + (p.keptEdges choices).length + j →
        (p.switching choices).edges[m] = p.cuts[j] := by
    intro m hm hmj
    rw [switching_edges_getElem_cut choices hm (by omega)]
    congr 1
    omega
  rw [Fin.getElem_fin]
  exact key _ _ rfl

theorem tail_cutDart {choices : List Bool} {j : Nat} (hj : j < p.cuts.length) (x : Bool) :
    (p.switching choices).tail (p.cutDart choices hj x) = axiomEnd p.cuts[j] x := by
  have he := cutDart_edge (p := p) (choices := choices) hj x
  unfold axiomEnd
  cases x
  · show (p.switching choices).tail (_, false) = _
    rw [SwitchingGraph.tail_false]
    exact congrArg Prod.fst he
  · show (p.switching choices).tail (_, true) = _
    rw [SwitchingGraph.tail_true]
    exact congrArg Prod.snd he

theorem head_cutDart {choices : List Bool} {j : Nat} (hj : j < p.cuts.length) (x : Bool) :
    (p.switching choices).head (p.cutDart choices hj x) = axiomEnd p.cuts[j] (!x) := by
  have he := cutDart_edge (p := p) (choices := choices) hj x
  unfold axiomEnd
  cases x
  · show (p.switching choices).head (_, false) = _
    rw [SwitchingGraph.head_false]
    exact congrArg Prod.snd he
  · show (p.switching choices).head (_, true) = _
    rw [SwitchingGraph.head_true]
    exact congrArg Prod.fst he

theorem cutDart_reverse {choices : List Bool} {j : Nat} (hj : j < p.cuts.length) (x : Bool) :
    (p.switching choices).reverse (p.cutDart choices hj x) = p.cutDart choices hj (!x) := rfl

/-- A cut joins its ends in every switching graph. -/
theorem reach_of_mem_cuts {choices : List Bool} {e : Edge n} (he : e ∈ p.cuts) :
    (p.switching choices).Reach e.1 e.2 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have := SwitchingGraph.Reach.single (g := p.switching choices) (p.cutDart choices hj false)
  rwa [tail_cutDart, head_cutDart] at this

/-- An edge of a switching graph is an axiom, a kept premise edge or a cut, by its index. -/
theorem edge_cases_withCuts {choices : List Bool} (d : (p.switching choices).Dart) :
    d.1.val < p.axioms.length ∨
      (p.axioms.length ≤ d.1.val ∧ d.1.val < p.axioms.length + (p.keptEdges choices).length) ∨
      ∃ (j : Nat) (hj : j < p.cuts.length) (x : Bool), d = p.cutDart choices hj x := by
  by_cases h₁ : d.1.val < p.axioms.length
  · exact .inl h₁
  · by_cases h₂ : d.1.val < p.axioms.length + (p.keptEdges choices).length
    · exact .inr (.inl ⟨Nat.le_of_not_lt h₁, h₂⟩)
    · refine .inr (.inr ⟨d.1.val - p.axioms.length - (p.keptEdges choices).length, ?_, d.2, ?_⟩)
      · have := d.1.isLt
        have hlen := length_switching_edges (p := p) choices
        omega
      · obtain ⟨⟨m, hm⟩, x⟩ := d
        have h₂' : ¬ m < p.axioms.length + (p.keptEdges choices).length := h₂
        unfold cutDart
        congr 2
        show m = p.axioms.length + (p.keptEdges choices).length +
          (m - p.axioms.length - (p.keptEdges choices).length)
        omega

/-! ## The ends of the cuts -/

/-- How often a position is used: as a premise of a tensor or par link, and as an end of a
cut. -/
theorem useCount_eq_withCuts (v : Fin n) : p.useCount v =
    ((p.tensors ++ p.pars).map (fun l => (if l.left = v then 1 else 0) +
      (if l.right = v then 1 else 0))).sum + (p.cuts.flatMap fun e => [e.1, e.2]).count v := by
  unfold useCount
  rw [foldl_links, foldl_ends]
  omega

/-- **Each end of a cut is the end of one cut, once.** -/
theorem nodup_cut_ends (hwf : p.WellFormed = true) :
    (p.cuts.flatMap fun e => [e.1, e.2]).Nodup := by
  rw [List.nodup_iff_count]
  intro v
  by_cases hv : v ∈ p.live
  · have h1 := (((wellFormed_iff p).mp hwf).2.2.2.2 v hv).2
    rw [useCount_eq_withCuts] at h1
    omega
  · rw [List.count_eq_zero.mpr]
    · omega
    · intro hmem
      obtain ⟨e, he, hev⟩ := List.mem_flatMap.mp hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
      rcases hev with rfl | rfl
      · exact hv (live_of_mem_cuts hwf he).1
      · exact hv (live_of_mem_cuts hwf he).2

/-- **A position is one end of one cut.** -/
theorem cutEnd_inj (hwf : p.WellFormed = true) {j j' : Nat} (hj : j < p.cuts.length)
    (hj' : j' < p.cuts.length) {x x' : Bool}
    (h : axiomEnd p.cuts[j] x = axiomEnd p.cuts[j'] x') : j = j' ∧ x = x' :=
  axiomEnd_inj_of_nodup (nodup_cut_ends hwf) hj hj' h

/-- An end of a cut is in the list of cut ends. -/
theorem cutEnd_mem {j : Nat} (hj : j < p.cuts.length) (x : Bool) :
    axiomEnd p.cuts[j] x ∈ p.cuts.flatMap fun e => [e.1, e.2] :=
  axiomEnd_mem_flatMap hj x

/-- An end of a cut is live. -/
theorem cutEnd_live (hwf : p.WellFormed = true) {j : Nat} (hj : j < p.cuts.length) (x : Bool) :
    axiomEnd p.cuts[j] x ∈ p.live := by
  unfold axiomEnd
  cases x
  · exact (live_of_mem_cuts hwf (List.getElem_mem hj)).1
  · exact (live_of_mem_cuts hwf (List.getElem_mem hj)).2

/-- **A kept premise is no end of a cut**: a position is used at most once. -/
theorem not_premise_of_cutEnd (hwf : p.WellFormed = true) {choices : List Bool} {w u : Fin n}
    (h : p.PremiseEdge choices w u) (hu : u ∈ p.cuts.flatMap fun e => [e.1, e.2]) : False := by
  have hlive := (h.live hwf).2
  have h1 := (((wellFormed_iff p).mp hwf).2.2.2.2 u hlive).2
  rw [useCount_eq_withCuts] at h1
  have hc : 0 < (p.cuts.flatMap fun e => [e.1, e.2]).count u := List.count_pos_iff.mpr hu
  have hl : 0 < ((p.tensors ++ p.pars).map (fun l => (if l.left = u then 1 else 0) +
      (if l.right = u then 1 else 0))).sum := by
    have hmem : ∃ l ∈ p.tensors ++ p.pars, l.left = u ∨ l.right = u := by
      rcases h with ⟨l, hl, -, hlu⟩ | ⟨l, b, hlb, -, hlu⟩
      · exact ⟨l, List.mem_append_left _ hl, hlu⟩
      · refine ⟨l, List.mem_append_right _ (List.of_mem_zip hlb).1, ?_⟩
        unfold BinaryLink.chosen at hlu
        cases b
        · exact .inl hlu
        · exact .inr hlu
    obtain ⟨l, hl, hlu⟩ := hmem
    have hpos : 0 < (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0) := by
      rcases hlu with h | h
      · have : (if l.left = u then 1 else 0) = 1 := by simp [h]
        omega
      · have : (if l.right = u then 1 else 0) = 1 := by simp [h]
        omega
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hl
    exact Nat.lt_of_lt_of_le hpos (le_sum_map_of_getElem? (g := fun l : BinaryLink n =>
      (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0)) hi)
  omega

/-! ## The keys of traversals of `S^ϕ`, cuts allowed -/

/-- **The key of a traversal of an edge of `S^ϕ`**, at the vertex it leaves: the negative
`t`-key of an axiom's end; along the edge from a link's conclusion to a premise `u` it keeps,
`−c.p_u` at the conclusion and `+c.p_u` at `u`; and the positive `c`-key of the vertex it leaves
for a cut, whose star links to the cut star. These are the rays of ES2022 Lemma 4.28's
correspondence, "a correspondence between `v, u₁, …, u_k` and rays of `e☀`". -/
def incKeyCuts (p : ProofStructure n) (choices : List Bool) (d : (p.switching choices).Dart) :
    RayKey n :=
  if d.1.val < p.axioms.length then .t false ((p.switching choices).tail d)
  else if d.1.val < p.axioms.length + (p.keptEdges choices).length then
    .c d.2 ((p.switching choices).edges[d.1]).2
  else .c true ((p.switching choices).tail d)

theorem incKeyCuts_of_lt {choices : List Bool} {d : (p.switching choices).Dart}
    (h : d.1.val < p.axioms.length) :
    p.incKeyCuts choices d = .t false ((p.switching choices).tail d) := by
  simp [incKeyCuts, h]

theorem incKeyCuts_of_kept {choices : List Bool} {d : (p.switching choices).Dart}
    (hle : p.axioms.length ≤ d.1.val)
    (hlt : d.1.val < p.axioms.length + (p.keptEdges choices).length) :
    p.incKeyCuts choices d = .c d.2 ((p.switching choices).edges[d.1]).2 := by
  simp [incKeyCuts, Nat.not_lt.mpr hle, hlt]

theorem incKeyCuts_cutDart {choices : List Bool} {j : Nat} (hj : j < p.cuts.length) (x : Bool) :
    p.incKeyCuts choices (p.cutDart choices hj x) = .c true (axiomEnd p.cuts[j] x) := by
  have h₁ : ¬ (p.cutDart choices hj x).1.val < p.axioms.length := by
    show ¬ p.axioms.length + (p.keptEdges choices).length + j < p.axioms.length
    omega
  have h₂ : ¬ (p.cutDart choices hj x).1.val < p.axioms.length + (p.keptEdges choices).length := by
    show ¬ p.axioms.length + (p.keptEdges choices).length + j <
      p.axioms.length + (p.keptEdges choices).length
    omega
  simp only [incKeyCuts, h₁, h₂, ↓reduceIte, tail_cutDart]

theorem incKeyCuts_axiomDart {choices : List Bool} {j : Nat} (hj : j < p.axioms.length)
    (x : Bool) :
    p.incKeyCuts choices (p.axiomDart choices hj x) = .t false (axiomEnd p.axioms[j] x) := by
  rw [incKeyCuts_of_lt (by exact hj), tail_axiomDart]

/-- The traversals along a premise edge, from its conclusion (`false`) or its premise (`true`),
cuts allowed. -/
theorem exists_premiseDart_cuts {choices : List Bool} {w u : Fin n}
    (h : p.PremiseEdge choices w u) (b : Bool) :
    ∃ d : (p.switching choices).Dart, (p.switching choices).tail d = (if b then u else w) ∧
      (p.switching choices).head d = (if b then w else u) ∧ p.incKeyCuts choices d = .c b u := by
  obtain ⟨m, hm, hle, hlt, hmwu⟩ := premiseEdge_iff_cuts.mp h
  refine ⟨(⟨m, hm⟩, b), ?_, ?_, ?_⟩
  · cases b
    · rw [SwitchingGraph.tail_false, hmwu]
      rfl
    · rw [SwitchingGraph.tail_true, hmwu]
      rfl
  · cases b
    · rw [SwitchingGraph.head_false, hmwu]
      rfl
    · rw [SwitchingGraph.head_true, hmwu]
      rfl
  · rw [incKeyCuts_of_kept hle hlt]
    have : (p.switching choices).edges[(⟨m, hm⟩ : Fin _)] = (w, u) := hmwu
    rw [this]

/-- The key of a traversal is in use, cuts allowed. -/
theorem keyInUse_incKeyCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {R : RawConstellation signature} (hR : p.test? choices = some R)
    (d : (p.switching choices).Dart) : p.KeyInUse (p.incKeyCuts choices d) := by
  rcases edge_cases_withCuts d with hd | ⟨hle, hlt⟩ | ⟨j, hj, x, rfl⟩
  · rw [incKeyCuts_of_lt hd]
    obtain ⟨j, b⟩ := d
    have hda : ((⟨j, b⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd b := rfl
    rw [hda, tail_axiomDart]
    exact ⟨axiomEnd_mem_ends hd b, address?_isSome_of_test? hR (axiomEnd_mem_ends hd b)⟩
  · rw [incKeyCuts_of_kept hle hlt]
    exact (PremiseEdge.live hwf (premiseEdge_iff_cuts.mpr
      ⟨d.1.val, d.1.isLt, hle, hlt, rfl⟩)).2
  · rw [incKeyCuts_cutDart]
    exact cutEnd_live hwf hj x

/-- A switching keeps a position as a premise at most as often as the links have it as one. -/
private theorem count_chosen_le (u : Fin n) : ∀ (ls : List (BinaryLink n)) (cs : List Bool),
    ((ls.zip cs).map (fun lb => lb.1.chosen lb.2)).count u ≤
      (ls.map (fun l => (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0))).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | l :: ls, b :: cs => by
      have := count_chosen_le u ls cs
      simp only [List.zip_cons_cons, List.map_cons, List.count_cons, List.sum_cons]
      have hhead : (if (l.chosen b == u) = true then 1 else 0) ≤
          (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0) := by
        unfold BinaryLink.chosen
        cases b <;> by_cases h1 : l.left = u <;> by_cases h2 : l.right = u <;> simp [h1, h2]
      omega

private theorem count_flatMap_premises (u : Fin n) : ∀ ls : List (BinaryLink n),
    (ls.flatMap fun l => [l.left, l.right]).count u =
      (ls.map (fun l => (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0))).sum
  | [] => by simp
  | l :: ls => by
      rw [List.flatMap_cons, List.count_append, count_flatMap_premises u ls]
      simp only [List.map_cons, List.sum_cons, List.count_cons, List.count_nil]
      by_cases h1 : l.left = u <;> by_cases h2 : l.right = u <;> simp [h1, h2]

/-- **A switching keeps each position as a premise at most once**, cuts allowed. -/
theorem nodup_kept_premises_cuts (hwf : p.WellFormed = true) (choices : List Bool) :
    ((p.keptEdges choices).map Prod.snd).Nodup := by
  rw [List.nodup_iff_count]
  intro u
  have hmap : (p.keptEdges choices).map Prod.snd =
      (p.tensors.flatMap fun l => [l.left, l.right]) ++
        (p.pars.zip choices).map (fun lb => lb.1.chosen lb.2) := by
    unfold keptEdges
    simp only [List.map_append, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.count_append, count_flatMap_premises]
  have hle := count_chosen_le u p.pars choices
  have huse := useCount_eq_withCuts (p := p) u
  rw [List.map_append, List.sum_append] at huse
  by_cases hu : u ∈ p.live
  · have := (((wellFormed_iff p).mp hwf).2.2.2.2 u hu).2
    omega
  · have hlinks : ((p.tensors ++ p.pars).map (fun l => (if l.left = u then 1 else 0) +
        (if l.right = u then 1 else 0))).sum = 0 := by
      apply Nat.eq_zero_of_not_pos
      intro hpos
      obtain ⟨l, hl, hxpos⟩ := exists_of_sum_pos hpos
      obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
      have h := hlk l hl
      by_cases h1 : l.left = u
      · exact hu (h1 ▸ h.2.1)
      · by_cases h2 : l.right = u
        · exact hu (h2 ▸ h.2.2)
        · simp [h1, h2] at hxpos
    rw [List.map_append, List.sum_append] at hlinks
    omega

/-- **Two kept premise edges with one premise are one edge.** -/
theorem eq_of_kept_premise_eq (hwf : p.WellFormed = true) {choices : List Bool} {m m' : Nat}
    (hm : m < (p.switching choices).edges.length) (hm' : m' < (p.switching choices).edges.length)
    (hle : p.axioms.length ≤ m) (hlt : m < p.axioms.length + (p.keptEdges choices).length)
    (hle' : p.axioms.length ≤ m') (hlt' : m' < p.axioms.length + (p.keptEdges choices).length)
    (h : ((p.switching choices).edges[m]).2 = ((p.switching choices).edges[m']).2) : m = m' := by
  rw [switching_edges_getElem_kept choices hm hle hlt,
    switching_edges_getElem_kept choices hm' hle' hlt'] at h
  have h' : ((p.keptEdges choices).map Prod.snd)[m - p.axioms.length]'(by simp; omega) =
      ((p.keptEdges choices).map Prod.snd)[m' - p.axioms.length]'(by simp; omega) := by
    simp only [List.getElem_map]
    exact h
  have := ((nodup_kept_premises_cuts hwf choices).getElem_inj).mp h'
  omega

/-- **Different traversals of `S^ϕ` have different keys**, cuts allowed. -/
theorem incKeyCuts_inj (hwf : p.WellFormed = true) {choices : List Bool}
    {d d' : (p.switching choices).Dart} (h : p.incKeyCuts choices d = p.incKeyCuts choices d') :
    d = d' := by
  -- the positive `c`-key of a kept premise edge's traversal from its premise
  have hkept : ∀ {d : (p.switching choices).Dart}, p.axioms.length ≤ d.1.val →
      d.1.val < p.axioms.length + (p.keptEdges choices).length →
        p.PremiseEdge choices ((p.switching choices).edges[d.1]).1
          ((p.switching choices).edges[d.1]).2 := fun {d} hle hlt =>
    premiseEdge_iff_cuts.mpr ⟨d.1.val, d.1.isLt, hle, hlt, rfl⟩
  rcases edge_cases_withCuts d with hd | ⟨hle, hlt⟩ | ⟨j, hj, x, rfl⟩ <;>
    rcases edge_cases_withCuts d' with hd' | ⟨hle', hlt'⟩ | ⟨j', hj', x', rfl⟩
  · rw [incKeyCuts_of_lt hd, incKeyCuts_of_lt hd'] at h
    have ht := RayKey.t.inj h |>.2
    obtain ⟨⟨j, hj⟩, b⟩ := d
    obtain ⟨⟨j', hj'⟩, b'⟩ := d'
    have hda : ((⟨⟨j, hj⟩, b⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd b := rfl
    have hda' : ((⟨⟨j', hj'⟩, b'⟩ : (p.switching choices).Dart)) =
      p.axiomDart choices hd' b' := rfl
    rw [hda, hda', tail_axiomDart, tail_axiomDart] at ht
    obtain ⟨rfl, rfl⟩ := axiomEnd_inj hwf hd hd' ht
    rfl
  · rw [incKeyCuts_of_lt hd, incKeyCuts_of_kept hle' hlt'] at h
    cases h
  · rw [incKeyCuts_of_lt hd, incKeyCuts_cutDart] at h
    cases h
  · rw [incKeyCuts_of_kept hle hlt, incKeyCuts_of_lt hd'] at h
    cases h
  · rw [incKeyCuts_of_kept hle hlt, incKeyCuts_of_kept hle' hlt'] at h
    obtain ⟨hb, hu⟩ := RayKey.c.inj h
    obtain ⟨⟨m, hm⟩, b⟩ := d
    obtain ⟨⟨m', hm'⟩, b'⟩ := d'
    simp only at hb hle hlt hle' hlt'
    subst hb
    obtain rfl := eq_of_kept_premise_eq hwf hm hm' hle hlt hle' hlt' hu
    rfl
  · rw [incKeyCuts_of_kept hle hlt, incKeyCuts_cutDart] at h
    obtain ⟨hb, hu⟩ := RayKey.c.inj h
    exact (not_premise_of_cutEnd hwf (hkept hle hlt) (hu ▸ cutEnd_mem hj' x')).elim
  · rw [incKeyCuts_cutDart, incKeyCuts_of_lt hd'] at h
    cases h
  · rw [incKeyCuts_cutDart, incKeyCuts_of_kept hle' hlt'] at h
    obtain ⟨hb, hu⟩ := RayKey.c.inj h
    exact (not_premise_of_cutEnd hwf (hkept hle' hlt') (hu.symm ▸ cutEnd_mem hj x)).elim
  · rw [incKeyCuts_cutDart, incKeyCuts_cutDart] at h
    obtain ⟨rfl, rfl⟩ := cutEnd_inj hwf hj hj' (RayKey.c.inj h).2
    rfl

/-- The key of a traversal of a kept premise edge, traversed back, is its complement. -/
theorem incKeyCuts_reverse_of_kept {choices : List Bool} {d : (p.switching choices).Dart}
    (hle : p.axioms.length ≤ d.1.val)
    (hlt : d.1.val < p.axioms.length + (p.keptEdges choices).length) :
    p.incKeyCuts choices ((p.switching choices).reverse d) = (p.incKeyCuts choices d).comp := by
  rw [incKeyCuts_of_kept hle hlt, incKeyCuts_of_kept (d := (p.switching choices).reverse d) hle hlt]
  rfl

/-! ## Carrying keys, cuts allowed -/

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **The keys a star of the union with `g·X` carries are a list of `starKeysCuts`.** -/
theorem gUnion_keys_of_carries (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} {κ : RayKey n} (h : p.Carries (p.gUnion R V) k κ) :
    ∃ ks ∈ p.starKeysCuts choices, ∀ κ', p.KeyInUse κ' →
      (p.Carries (p.gUnion R V) k κ' ↔ κ' ∈ ks) := by
  obtain ⟨r, -⟩ := h
  exact gUnion_keys_iff hwf hR hV r.found

/-- **Every key in use is carried by a star of the union with `g·X`.** -/
theorem gUnion_carries_of_keyInUse (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {κ : RayKey n} (hκ : p.KeyInUse κ) :
    ∃ k, p.Carries (p.gUnion R V) k κ := by
  cases κ with
  | c b v =>
      obtain ⟨hlen, atoms, hatoms, hRL⟩ := test?_stars hR
      have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
      have hmem : (b, v) ∈ keyList (n := n) ((testStars p choices atoms).map
          (RawStar.mapRays (gRay (n := n)))) := by
        rw [keyList_map_gRay]
        exact List.count_pos_iff.mp
          (by rw [count_testKeyList_test_live hwf hlen hatoms hκ b]; decide)
      obtain ⟨j, r₀, hr₀⟩ := ofList_key_exists hmem
      have hfound : p.gUnion R V (2 * j) = some ⟨r₀.count, r₀.star⟩ := by
        rw [gUnion_even (2 * j) (by omega), Nat.mul_div_cancel_left j (by decide), hRL',
          RawConstellation.mapRays_ofList]
        exact r₀.found
      exact ⟨2 * j, ⟨r₀.count, r₀.star, hfound, r₀.index⟩, hr₀⟩
  | t b a =>
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends hκ.1
      cases b with
      | false =>
          obtain ⟨k, hk⟩ := gUnion_exists_star hR hV (ks := [.t false a, .c true a])
            (mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr (.inl ⟨a, hκ.1, rfl⟩))))
          exact ⟨k, hk _ (by simp)⟩
      | true =>
          obtain ⟨k, hk⟩ := gUnion_exists_star hR hV (ks := [.t true e.1, .t true e.2])
            (mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr
              (.inr (.inr (.inr (.inr (.inr ⟨e, he, rfl⟩))))))))
          refine ⟨k, hk _ ?_⟩
          rcases hea with rfl | rfl <;> simp

/-- **One star carries a key of a traversal of `S^ϕ` and the positive `c`-key of the vertex it
leaves**, cuts allowed: an atom's star, the star of the link whose conclusion it is, or, for a
cut, the star of the vertex itself. -/
theorem gUnion_carries_incKey (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {d : (p.switching choices).Dart} {k : Nat}
    (hk : p.Carries (p.gUnion R V) k (p.incKeyCuts choices d)) :
    p.Carries (p.gUnion R V) k (.c true ((p.switching choices).tail d)) := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  rcases edge_cases_withCuts d with hd | ⟨hle, hlt⟩ | ⟨j, hj, x, rfl⟩
  · rw [incKeyCuts_of_lt hd] at hk
    obtain ⟨j, b⟩ := d
    have hda : ((⟨j, b⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd b := rfl
    rw [hda, tail_axiomDart] at hk ⊢
    have hκ : p.KeyInUse (.t false (axiomEnd p.axioms[j.val] b)) :=
      ⟨axiomEnd_mem_ends hd b, hends _ (axiomEnd_mem_ends hd b)⟩
    have hlive : axiomEnd p.axioms[j.val] b ∈ p.live := by
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends hκ.1
      exact mem_live_of_mem_axioms hwf he hea
    obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hk
    exact (hiff (.c true _) hlive).mpr (starKeysCuts_t_false hks ((hiff _ hκ).mp hk))
  · rw [incKeyCuts_of_kept hle hlt] at hk
    obtain ⟨⟨m, hm⟩, b⟩ := d
    cases b with
    | true =>
        rw [SwitchingGraph.tail_true]
        exact hk
    | false =>
        rw [SwitchingGraph.tail_false]
        have hpe : p.PremiseEdge choices (p.switching choices).edges[m].1
            (p.switching choices).edges[m].2 := premiseEdge_iff_cuts.mpr ⟨m, hm, hle, hlt, rfl⟩
        obtain ⟨ks, hks, hu, hw⟩ : ∃ ks ∈ p.starKeysCuts choices,
            RayKey.c false (p.switching choices).edges[m].2 ∈ ks ∧
              RayKey.c true (p.switching choices).edges[m].1 ∈ ks := by
          rcases hpe with ⟨l, hl, hlw, hlu | hlu⟩ | ⟨l, b', hlb, hlw, hlu⟩
          · exact ⟨_, mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr (.inr (.inl ⟨l, hl, rfl⟩)))),
              by simp [hlu], by simp [hlw]⟩
          · exact ⟨_, mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr (.inr (.inl ⟨l, hl, rfl⟩)))),
              by simp [hlu], by simp [hlw]⟩
          · exact ⟨_, mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr
              (.inr (.inr (.inl ⟨l, b', hlb, rfl⟩))))), by simp [hlu], by simp [hlw]⟩
        obtain ⟨k', hk'⟩ := gUnion_exists_star hR hV hks
        obtain ⟨r, hr⟩ := hk
        obtain ⟨r', hr'⟩ := hk' _ hu
        have hlive := hpe.live hwf
        obtain ⟨rfl, -⟩ := gUnion_key_unique hwf hR hV (κ := .c false _) hlive.2 r r' hr hr'
        exact hk' _ hw
  · rw [incKeyCuts_cutDart] at hk
    rw [tail_cutDart]
    exact hk

/-! ## From walks of `S^ϕ` to walks of the dependency graph, cuts allowed -/

/-- **A traversal of `S^ϕ` lifts to a walk of the dependency graph of the union with `g·X`**,
leaving by the ray of its key and arriving by the ray of its reverse's key: one link for a kept
premise edge, two links through the vehicle star for an axiom, and two links through the cut
star for a cut. -/
theorem exists_dependencyWalk_of_dart_gUnion (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (d : (p.switching choices).Dart) :
    ∃ t l : DependencyDart (p.gUnion R V) selectCT, DependencyWalk t l ∧
      t.tailRay.2.value = p.keyRay (p.incKeyCuts choices d) ∧
        l.headRay.2.value = p.keyRay (p.incKeyCuts choices ((p.switching choices).reverse d)) := by
  rcases edge_cases_withCuts d with hd | ⟨hle, hlt⟩ | ⟨j, hj, x, rfl⟩
  · obtain ⟨j, x⟩ := d
    have hda : ((⟨j, x⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd x := rfl
    rw [hda, axiomDart_reverse, incKeyCuts_axiomDart, incKeyCuts_axiomDart]
    have hκ : ∀ (y b : Bool), p.KeyInUse (.t b (axiomEnd p.axioms[j.val] y)) := fun y _ =>
      ⟨axiomEnd_mem_ends hd y, address?_isSome_of_test? hR (axiomEnd_mem_ends hd y)⟩
    obtain ⟨kV, hkV⟩ := gUnion_exists_star hR hV
      (ks := [.t true p.axioms[j.val].1, .t true p.axioms[j.val].2])
      (mem_starKeysCuts.mpr (.inl (mem_starKeys.mpr
        (.inr (.inr (.inr (.inr (.inr ⟨_, List.getElem_mem hd, rfl⟩))))))))
    have hvt : ∀ y : Bool, ∃ r : IndexedRay (p.gUnion R V) kV,
        r.value = p.keyRay (.t true (axiomEnd p.axioms[j.val] y)) := by
      intro y
      apply hkV
      cases y <;> simp [axiomEnd]
    obtain ⟨r₂, hr₂⟩ := hvt x
    obtain ⟨r₃, hr₃⟩ := hvt (!x)
    obtain ⟨k₁, r₁, hr₁⟩ := gUnion_carries_of_keyInUse hwf hR hV (hκ x false)
    obtain ⟨k₄, r₄, hr₄⟩ := gUnion_carries_of_keyInUse hwf hR hV (hκ (!x) false)
    let e₁ : DependencyEdge (p.gUnion R V) selectCT :=
      ⟨k₁, kV, r₁, r₂, by rw [hr₁, hr₂]; exact dual_keyRay_comp (hκ x false)⟩
    let e₂ : DependencyEdge (p.gUnion R V) selectCT :=
      ⟨kV, k₄, r₃, r₄, by rw [hr₃, hr₄]; exact dual_keyRay_comp (hκ (!x) true)⟩
    refine ⟨⟨e₁, false⟩, ⟨e₂, false⟩, .cons rfl ?_ (.single _), hr₁, hr₄⟩
    rintro ⟨-, hp, -, -⟩
    have hv := IndexedRay.value_eq_of_position r₃ r₂ hp
    rw [hr₃, hr₂] at hv
    have hk := keyRay_inj hwf (hκ (!x) true) (hκ x true) hv
    obtain ⟨-, hx⟩ := axiomEnd_inj hwf hd hd (RayKey.t.inj hk).2
    cases x <;> simp at hx
  · rw [incKeyCuts_reverse_of_kept hle hlt]
    have hκ := keyInUse_incKeyCuts hwf hR d
    obtain ⟨k₁, r₁, hr₁⟩ := gUnion_carries_of_keyInUse hwf hR hV hκ
    obtain ⟨k₂, r₂, hr₂⟩ := gUnion_carries_of_keyInUse hwf hR hV hκ.comp
    exact ⟨⟨⟨k₁, k₂, r₁, r₂, by rw [hr₁, hr₂]; exact dual_keyRay_comp hκ⟩, false⟩, _, .single _,
      hr₁, hr₂⟩
  · rw [cutDart_reverse, incKeyCuts_cutDart, incKeyCuts_cutDart]
    have hκ : ∀ (y b : Bool), p.KeyInUse (.c b (axiomEnd p.cuts[j] y)) := fun y _ =>
      cutEnd_live hwf hj y
    obtain ⟨kC, hkC⟩ := gUnion_exists_star hR hV
      (ks := [.c false p.cuts[j].1, .c false p.cuts[j].2])
      (mem_starKeysCuts.mpr (.inr ⟨_, List.getElem_mem hj, rfl⟩))
    have hct : ∀ y : Bool, ∃ r : IndexedRay (p.gUnion R V) kC,
        r.value = p.keyRay (.c false (axiomEnd p.cuts[j] y)) := by
      intro y
      apply hkC
      cases y <;> simp [axiomEnd]
    obtain ⟨r₂, hr₂⟩ := hct x
    obtain ⟨r₃, hr₃⟩ := hct (!x)
    obtain ⟨k₁, r₁, hr₁⟩ := gUnion_carries_of_keyInUse hwf hR hV (hκ x true)
    obtain ⟨k₄, r₄, hr₄⟩ := gUnion_carries_of_keyInUse hwf hR hV (hκ (!x) true)
    let e₁ : DependencyEdge (p.gUnion R V) selectCT :=
      ⟨k₁, kC, r₁, r₂, by rw [hr₁, hr₂]; exact dual_keyRay_comp (hκ x true)⟩
    let e₂ : DependencyEdge (p.gUnion R V) selectCT :=
      ⟨kC, k₄, r₃, r₄, by rw [hr₃, hr₄]; exact dual_keyRay_comp (hκ (!x) false)⟩
    refine ⟨⟨e₁, false⟩, ⟨e₂, false⟩, .cons rfl ?_ (.single _), hr₁, hr₄⟩
    rintro ⟨-, hp, -, -⟩
    have hv := IndexedRay.value_eq_of_position r₃ r₂ hp
    rw [hr₃, hr₂] at hv
    have hk := keyRay_inj hwf (hκ (!x) false) (hκ x false) hv
    obtain ⟨-, hx⟩ := cutEnd_inj hwf hj hj (RayKey.c.inj hk).2
    cases x <;> simp at hx

/-- **A non-backtracking walk of `S^ϕ` lifts to one of the dependency graph of the union with
`g·X`**, cuts allowed. -/
theorem exists_dependencyWalk_of_walk_gUnion (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {d l : (p.switching choices).Dart} (h : (p.switching choices).Walk d l) :
    ∃ t l' : DependencyDart (p.gUnion R V) selectCT, DependencyWalk t l' ∧
      t.tailRay.2.value = p.keyRay (p.incKeyCuts choices d) ∧
        l'.headRay.2.value = p.keyRay (p.incKeyCuts choices ((p.switching choices).reverse l)) := by
  induction h with
  | single d => exact exists_dependencyWalk_of_dart_gUnion hwf hR hV d
  | @cons d d' l chain forward _ ih =>
      obtain ⟨t₀, l₀, hw₀, ht₀, hl₀⟩ := exists_dependencyWalk_of_dart_gUnion hwf hR hV d
      obtain ⟨t', l'', hw', ht', hl''⟩ := ih
      have hκ' := keyInUse_incKeyCuts hwf hR d'
      have hκr := keyInUse_incKeyCuts hwf hR ((p.switching choices).reverse d)
      have hc₁ := gUnion_carries_incKey hwf hR hV (carries_of_eq t'.tail_eq.symm _ ht')
      have hc₂ := gUnion_carries_incKey hwf hR hV (carries_of_eq l₀.head_eq.symm _ hl₀)
      rw [SwitchingGraph.tail_reverse, ← chain] at hc₂
      obtain ⟨r₁, hr₁⟩ := hc₁
      obtain ⟨r₂, hr₂⟩ := hc₂
      have hlive : (p.switching choices).tail d' ∈ p.live :=
        SwitchingGraph.tail_mem_of_edgesScoped (switching_edgesScoped hwf choices) d'
      obtain ⟨hjoin, -⟩ := gUnion_key_unique hwf hR hV (κ := .c true _) hlive r₁ r₂ hr₁ hr₂
      refine ⟨t₀, l'', hw₀.append hw' hjoin ?_, ht₀, hl''⟩
      rintro ⟨-, hp, -, -⟩
      have hv := IndexedRay.value_eq_of_eq
        (by rw [← DependencyDart.tail_eq, ← DependencyDart.head_eq, hjoin]) t'.tailRay.2
        l₀.headRay.2
        (by rw [← DependencyDart.tailPosition_eq, ← DependencyDart.headPosition_eq, hp])
      rw [ht', hl₀] at hv
      exact forward (incKeyCuts_inj hwf (keyRay_inj hwf hκ' hκr hv))

/-- **A cycle of `S^ϕ` lifts to a closed non-backtracking walk of the dependency graph of the
union with `g·X`**, cuts allowed. -/
theorem exists_dependencyCycle_of_hasCycle_gUnion (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h : (p.switching choices).HasCycle) :
    ∃ t l : DependencyDart (p.gUnion R V) selectCT, DependencyWalk t l ∧ l.head = t.tail := by
  obtain ⟨d, l, hw, hcl⟩ := h
  obtain ⟨t, l', hw', ht, hl'⟩ := exists_dependencyWalk_of_walk_gUnion hwf hR hV hw
  have hc₁ := gUnion_carries_incKey hwf hR hV (carries_of_eq t.tail_eq.symm _ ht)
  have hc₂ := gUnion_carries_incKey hwf hR hV (carries_of_eq l'.head_eq.symm _ hl')
  rw [SwitchingGraph.tail_reverse, hcl] at hc₂
  obtain ⟨r₁, hr₁⟩ := hc₁
  obtain ⟨r₂, hr₂⟩ := hc₂
  have hlive : (p.switching choices).tail d ∈ p.live :=
    SwitchingGraph.tail_mem_of_edgesScoped (switching_edgesScoped hwf choices) d
  exact ⟨t, l', hw', (gUnion_key_unique hwf hR hV (κ := .c true _) hlive r₂ r₁ hr₂ hr₁).1⟩

/-! ## From cycles of the dependency graph to cycles of `S^ϕ`, cuts allowed -/

/-- **Around a cycle of the dependency graph of the union with `g·X`, each star is left and
entered by rays of two different keys**, whose complements are carried by stars of the
cycle. -/
theorem cycle_two_keys_gUnion (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V)
    {cs : List (DependencyDart (p.gUnion R V) selectCT)}
    (hcs : DartCycle DependencyDart.tail DependencyDart.head DependencyDart.Reverses cs)
    {x : DependencyDart (p.gUnion R V) selectCT} (hx : x ∈ cs) :
    ∃ κ₁ κ₂ : RayKey n, κ₁ ≠ κ₂ ∧ p.KeyInUse κ₁ ∧ p.KeyInUse κ₂ ∧
      p.Carries (p.gUnion R V) x.tail κ₁ ∧ p.Carries (p.gUnion R V) x.tail κ₂ ∧
      (∃ y ∈ cs, p.Carries (p.gUnion R V) y.tail κ₁.comp) ∧
      (∃ y ∈ cs, p.Carries (p.gUnion R V) y.tail κ₂.comp) := by
  obtain ⟨⟨y, hy, hyx, hrev⟩, ⟨z, hz, hzx⟩⟩ := hcs.pred_succ hx
  obtain ⟨κ, hκ, hxt, hxh⟩ := gUnion_dart_keys hwf hR hV x
  obtain ⟨κy, hκy, hyt, hyh⟩ := gUnion_dart_keys hwf hR hV y
  refine ⟨κ, κy.comp, fun h => ?_, hκ, hκy.comp,
    carries_of_eq x.tail_eq.symm _ hxt, carries_of_eq (y.head_eq.symm.trans hyx) _ hyh,
    ⟨z, hz, carries_of_eq (x.head_eq.symm.trans hzx.symm) _ hxh⟩,
    ⟨y, hy, carries_of_eq y.tail_eq.symm _ (by rw [RayKey.comp_comp]; exact hyt)⟩⟩
  subst h
  obtain ⟨h1, h2⟩ := gUnion_key_unique hwf hR hV hκ x.tailRay.2 y.headRay.2 hxt hyh
  exact hrev (gUnion_reverses hwf hR hV hyx.symm
    (by rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq]; exact h2))

/-- **A cycle of the dependency graph of the union with `g·X` makes `S^ϕ` fail the forest
check**, cuts allowed: the positions whose star lies on the cycle form a nonempty set in which
each has degree at least two. A cut star on the cycle is passed through by the rays of both
its keys, as a vehicle star is, so it joins the cut's two ends. -/
theorem forest_eq_false_of_dependencyWalk_gUnion (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {t l : DependencyDart (p.gUnion R V) selectCT} (hw : DependencyWalk t l)
    (hcl : l.head = t.tail) : (p.switching choices).forest = false := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨cs, hcs⟩ := hw.exists_dartCycle hcl
  classical
  let Φ := p.gUnion R V
  let s := p.live.filter (fun v => decide (∃ x ∈ cs, p.Carries Φ x.tail (.c true v)))
  have hs_mem : ∀ v, v ∈ s ↔ v ∈ p.live ∧ ∃ x ∈ cs, p.Carries Φ x.tail (.c true v) := by
    intro v
    simp only [s, List.mem_filter, decide_eq_true_eq]
  have hs_of_c : ∀ y ∈ cs, ∀ {w : Fin n}, w ∈ p.live → p.Carries Φ y.tail (.c true w) → w ∈ s :=
    fun y hy w hw hc => (hs_mem w).mpr ⟨hw, y, hy, hc⟩
  have hs_of_t : ∀ y ∈ cs, ∀ {a : Fin n}, p.KeyInUse (.t false a) →
      p.Carries Φ y.tail (.t false a) → a ∈ s := by
    intro y hy a ha hc
    obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hc
    have hlive : a ∈ p.live := by
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends ha.1
      exact mem_live_of_mem_axioms hwf he hea
    exact hs_of_c y hy hlive ((hiff (.c true a) hlive).mpr
      (starKeysCuts_t_false hks ((hiff _ ha).mp hc)))
  -- a star of the cycle with exactly two keys: the complements of both are carried around it
  have hboth : ∀ y ∈ cs, ∀ {κa κb : RayKey n} {ks : List (RayKey n)}, ks = [κa, κb] → κa ≠ κb →
      (∀ κ', p.KeyInUse κ' → (p.Carries Φ y.tail κ' ↔ κ' ∈ ks)) →
        (∃ z ∈ cs, p.Carries Φ z.tail κa.comp) ∧ (∃ z ∈ cs, p.Carries Φ z.tail κb.comp) := by
    intro y hy κa κb ks hks hab hiff
    obtain ⟨κ₁, κ₂, hne, hκ₁, hκ₂, hr₁, hr₂, hc₁, hc₂⟩ := cycle_two_keys_gUnion hwf hR hV hcs hy
    have hm₁ := (hiff _ hκ₁).mp hr₁
    have hm₂ := (hiff _ hκ₂).mp hr₂
    rw [hks] at hm₁ hm₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
    rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
    · exact absurd rfl hne
    · exact ⟨hc₁, hc₂⟩
    · exact ⟨hc₂, hc₁⟩
    · exact absurd rfl hne
  -- the vehicle star of a cycle carries both keys of its axiom, so both complements
  have hveh : ∀ y ∈ cs, ∀ {j : Nat} (hj : j < p.axioms.length) (x : Bool),
      p.Carries Φ y.tail (.t true (axiomEnd p.axioms[j] x)) →
        axiomEnd p.axioms[j] (!x) ∈ s := by
    intro y hy j hj x hc
    have hκ : ∀ x', p.KeyInUse (.t true (axiomEnd p.axioms[j] x')) := fun x' =>
      ⟨axiomEnd_mem_ends hj x', hends _ (axiomEnd_mem_ends hj x')⟩
    obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hc
    obtain ⟨e, he, hkse⟩ := starKeysCuts_t_true hks ((hiff _ (hκ x)).mp hc)
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem he
    have hx := (hiff _ (hκ x)).mp hc
    rw [hkse] at hx
    obtain ⟨x', hx'⟩ : ∃ x', axiomEnd p.axioms[j] x = axiomEnd p.axioms[j'] x' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, RayKey.t.injEq, true_and] at hx
      rcases hx with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨rfl, rfl⟩ := axiomEnd_inj hwf hj hj' hx'
    have hne : RayKey.t true p.axioms[j].1 ≠ RayKey.t true p.axioms[j].2 := by
      intro h
      have := axiomEnd_inj hwf hj hj (x := false) (x' := true) (RayKey.t.inj h).2
      simp at this
    obtain ⟨⟨z₁, hz₁, hc₁⟩, ⟨z₂, hz₂, hc₂⟩⟩ := hboth y hy hkse hne hiff
    cases x
    · exact hs_of_t z₂ hz₂ (hκ true).comp hc₂
    · exact hs_of_t z₁ hz₁ (hκ false).comp hc₁
  -- the cut star of a cycle carries both keys of its cut, so both ends are in `s`
  have hcutS : ∀ y ∈ cs, ∀ {e : Edge n} {ks : List (RayKey n)}, e ∈ p.cuts →
      ks = [.c false e.1, .c false e.2] →
      (∀ κ', p.KeyInUse κ' → (p.Carries Φ y.tail κ' ↔ κ' ∈ ks)) → e.1 ∈ s ∧ e.2 ∈ s := by
    intro y hy e ks he hks hiff
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hne : RayKey.c false p.cuts[j].1 ≠ RayKey.c false p.cuts[j].2 := by
      intro h
      have := cutEnd_inj hwf hj hj (x := false) (x' := true) (RayKey.c.inj h).2
      simp at this
    obtain ⟨⟨z₁, hz₁, hc₁⟩, ⟨z₂, hz₂, hc₂⟩⟩ := hboth y hy hks hne hiff
    exact ⟨hs_of_c z₁ hz₁ (live_of_mem_cuts hwf (List.getElem_mem hj)).1 hc₁,
      hs_of_c z₂ hz₂ (live_of_mem_cuts hwf (List.getElem_mem hj)).2 hc₂⟩
  -- each position of `s` is left by two traversals inside `s`
  have hdeg : ∀ v ∈ s, 2 ≤ (p.switching choices).degreeIn s v := by
    intro v hv
    obtain ⟨hvlive, x, hx, hKv⟩ := (hs_mem v).mp hv
    obtain ⟨κ₁, κ₂, hne, hκ₁, hκ₂, hr₁, hr₂, hc₁, hc₂⟩ :=
      cycle_two_keys_gUnion hwf hR hV hcs hx
    obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hKv
    have hcv : RayKey.c true v ∈ ks := (hiff (.c true v) hvlive).mp hKv
    have hdart : ∀ κ, p.KeyInUse κ → p.Carries Φ x.tail κ →
        (∃ y ∈ cs, p.Carries Φ y.tail κ.comp) →
          ∃ d : (p.switching choices).Dart, (p.switching choices).tail d = v ∧
            p.incKeyCuts choices d = κ ∧ (p.switching choices).head d ∈ s := by
      rintro κ hκ hrκ ⟨y, hy, hcy⟩
      rcases starKeysCuts_c_true hks hcv ((hiff _ hκ).mp hrκ) with rfl | rfl | ⟨u, hvu, rfl⟩
      · obtain ⟨κ₁', κ₂', hne', hκ₁', hκ₂', hr₁', hr₂', -, -⟩ :=
          cycle_two_keys_gUnion hwf hR hV hcs hy
        obtain ⟨ks', hks', hiff'⟩ := gUnion_keys_of_carries hwf hR hV hcy
        have hcf : RayKey.c false v ∈ ks' := (hiff' (.c false v) hvlive).mp hcy
        obtain ⟨κ', hκ'm, hκ'ne⟩ : ∃ κ' ∈ ks', κ' ≠ .c false v := by
          by_cases h₁ : κ₁' = .c false v
          · exact ⟨κ₂', (hiff' _ hκ₂').mp hr₂', fun h₂ => hne' (h₁.trans h₂.symm)⟩
          · exact ⟨κ₁', (hiff' _ hκ₁').mp hr₁', h₁⟩
        rcases starKeysCuts_c_false hks' hcf hκ'm hκ'ne with ⟨w, hwv, hcw⟩ | ⟨e, he, hkse⟩
        · obtain ⟨d, htl, hhd, hkey⟩ := exists_premiseDart_cuts hwv true
          simp only [ite_true] at htl hhd
          refine ⟨d, htl, hkey, ?_⟩
          rw [hhd]
          exact hs_of_c y hy (hwv.live hwf).1 ((hiff' (.c true w) (hwv.live hwf).1).mpr hcw)
        · -- the complement's star is the star of the cut that `v` is an end of
          have hends' := hcutS y hy he hkse hiff'
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
          have hvmem : RayKey.c false v ∈ [RayKey.c false p.cuts[j].1, .c false p.cuts[j].2] :=
            hkse ▸ hcf
          obtain ⟨x', hx'⟩ : ∃ x', axiomEnd p.cuts[j] x' = v := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, RayKey.c.injEq, true_and]
              at hvmem
            rcases hvmem with h | h
            · exact ⟨false, h.symm⟩
            · exact ⟨true, h.symm⟩
          refine ⟨p.cutDart choices hj x', by rw [tail_cutDart, hx'],
            by rw [incKeyCuts_cutDart, hx'], ?_⟩
          rw [head_cutDart]
          cases x'
          · exact hends'.2
          · exact hends'.1
      · obtain ⟨j, hj, x', hjx⟩ := exists_axiomEnd hκ.1
        refine ⟨p.axiomDart choices hj x', by rw [tail_axiomDart, hjx],
          by rw [incKeyCuts_axiomDart, hjx], ?_⟩
        rw [head_axiomDart]
        exact hveh y hy hj x' (by rw [hjx]; exact hcy)
      · obtain ⟨d, htl, hhd, hkey⟩ := exists_premiseDart_cuts hvu false
        simp only [Bool.false_eq_true, ite_false] at htl hhd
        refine ⟨d, htl, hkey, ?_⟩
        rw [hhd]
        exact hs_of_c y hy (hvu.live hwf).2 hcy
    obtain ⟨d₁, ht₁, hk₁, hh₁⟩ := hdart κ₁ hκ₁ hr₁ hc₁
    obtain ⟨d₂, ht₂, hk₂, hh₂⟩ := hdart κ₂ hκ₂ hr₂ hc₂
    have hd : d₁ ≠ d₂ := fun h => hne (hk₁.symm.trans (h ▸ hk₂))
    exact SwitchingGraph.two_le_degreeIn hd ht₁ ht₂
      ⟨List.contains_iff_mem.mpr (ht₁ ▸ hv), List.contains_iff_mem.mpr hh₁⟩
      ⟨List.contains_iff_mem.mpr (ht₂ ▸ hv), List.contains_iff_mem.mpr hh₂⟩
  -- the set is nonempty
  have hne : s ≠ [] := by
    obtain ⟨hcs0, -⟩ := id hcs
    obtain ⟨κ₁, κ₂, hne, hκ₁, hκ₂, hr₁, hr₂, hc₁, -⟩ :=
      cycle_two_keys_gUnion hwf hR hV hcs (List.head_mem hcs0)
    obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hr₁
    rcases starKeysCuts_two hks ((hiff _ hκ₁).mp hr₁) ((hiff _ hκ₂).mp hr₂) hne with
      ⟨v, hcv⟩ | ⟨e, -, hks'⟩ | ⟨e, he, hks'⟩
    · have hvlive : v ∈ p.live := keyInUse_of_mem_starKeysCuts hwf hends hks hcv
      exact List.ne_nil_of_mem
        (hs_of_c _ (List.head_mem hcs0) hvlive ((hiff (.c true v) hvlive).mpr hcv))
    · have hm₁ := (hiff _ hκ₁).mp hr₁
      rw [hks'] at hm₁
      obtain ⟨y, hy, hcy⟩ := hc₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁
      rcases hm₁ with rfl | rfl
      · exact List.ne_nil_of_mem (hs_of_t y hy hκ₁.comp hcy)
      · exact List.ne_nil_of_mem (hs_of_t y hy hκ₁.comp hcy)
    · exact List.ne_nil_of_mem (hcutS _ (List.head_mem hcs0) he hks' hiff).1
  -- so the forest check fails at `s`
  cases hf : (p.switching choices).forest
  · rfl
  · exfalso
    unfold SwitchingGraph.forest at hf
    rw [Bool.and_eq_true, List.all_eq_true] at hf
    have := hf.2 s (SwitchingGraph.mem_allSubsets_of_sublist List.filter_sublist)
    rw [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at this
    rcases this with h | ⟨v, hv, h⟩
    · exact hne h
    · have h₁ := hdeg v hv
      have h₂ := of_decide_eq_true h
      omega

/-- **Lemma 4.28 for acyclicity, for the union with `g·X`, cuts allowed.** -/
theorem dependencyAcyclic_iff_forest_gUnion (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    DependencyAcyclic (p.gUnion R V) selectCT ↔ (p.switching choices).forest = true := by
  constructor
  · intro hac
    refine (p.switching choices).forest_eq_true_iff.mpr ⟨switching_edgesScoped hwf choices,
      fun hcyc => ?_⟩
    obtain ⟨t, l, hw, hcl⟩ := exists_dependencyCycle_of_hasCycle_gUnion hwf hR hV hcyc
    exact hac t l hw hcl
  · intro hf t l hw hcl
    rw [forest_eq_false_of_dependencyWalk_gUnion hwf hR hV hw hcl] at hf
    cases hf

end Union

/-! ## Connectivity, cuts allowed -/

/-- **The keys of one star are at positions joined in the switching graph**, cuts allowed: a
cut star's keys are at the cut's ends. -/
theorem starKeysCuts_reach {choices : List Bool} {ks : List (RayKey n)} {κ κ' : RayKey n}
    (hks : ks ∈ p.starKeysCuts choices) (hκ : κ ∈ ks) (hκ' : κ' ∈ ks) :
    (p.switching choices).Reach κ.pos κ'.pos := by
  suffices h : ∃ w, ∀ κ ∈ ks, (p.switching choices).Reach w κ.pos by
    obtain ⟨w, hw⟩ := h
    exact (hw κ hκ).symm.trans (hw κ' hκ')
  rcases mem_starKeysCuts.mp hks with hks | ⟨e, he, rfl⟩
  · rcases mem_starKeys.mp hks with ⟨v, -, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ |
        ⟨l, b, -, rfl⟩ | ⟨v, -, rfl⟩ | ⟨e, he, rfl⟩
    · refine ⟨v, fun κ hκ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl <;> exact .refl v
    · refine ⟨l.principal, fun κ hκ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl | rfl
      · exact PremiseEdge.reach_cuts (.inl ⟨l, hl, rfl, .inl rfl⟩)
      · exact PremiseEdge.reach_cuts (.inl ⟨l, hl, rfl, .inr rfl⟩)
      · exact .refl _
    · refine ⟨l.principal, fun κ hκ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · exact PremiseEdge.reach_cuts (.inr ⟨l, b, hlb, rfl, rfl⟩)
      · exact .refl _
    · refine ⟨l.detached b, fun κ hκ => ?_⟩
      simp only [List.mem_singleton] at hκ
      subst hκ
      exact .refl _
    · refine ⟨v, fun κ hκ => ?_⟩
      simp only [List.mem_singleton] at hκ
      subst hκ
      exact .refl _
    · refine ⟨e.1, fun κ hκ => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · exact .refl _
      · exact reach_of_mem_axioms he
  · refine ⟨e.1, fun κ hκ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact .refl _
    · exact reach_of_mem_cuts he

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **Every star of the union with `g·X` carries a key.** -/
theorem gUnion_exists_key (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} (hk : ((p.gUnion R V) k).isSome) :
    ∃ κ, p.KeyInUse κ ∧ p.Carries (p.gUnion R V) k κ := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨ks, hks, -, hkeys⟩ := gUnion_star_keys hR hV hst
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ∈ ks := by
    rcases mem_starKeysCuts.mp hks with hks | ⟨_, -, rfl⟩
    · rcases mem_starKeys.mp hks with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
          ⟨_, _, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact ⟨_, List.mem_cons_self⟩
    · exact ⟨_, List.mem_cons_self⟩
  obtain ⟨i, hi⟩ := hkeys κ hκ
  exact ⟨κ, keyInUse_of_mem_starKeysCuts hwf hends hks hκ, ⟨st.1, st.2, hst, i⟩, hi⟩

/-- **Stars of the union with `g·X` joined through links carry keys at positions joined in
`S^ϕ`.** -/
theorem gUnion_linkReach_reach (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k k' : Nat}
    (h : (p.gUnion R V).LinkReach selectCT k k') {κ : RayKey n} (hκ : p.KeyInUse κ)
    (hk : p.Carries (p.gUnion R V) k κ) :
    ∀ κ', p.KeyInUse κ' → p.Carries (p.gUnion R V) k' κ' →
      (p.switching choices).Reach κ.pos κ'.pos := by
  induction h with
  | refl =>
      intro κ' hκ' hk'
      obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hk
      exact starKeysCuts_reach hks ((hiff _ hκ).mp hk) ((hiff _ hκ').mp hk')
  | @tail j k' _ hl ih =>
      intro κ' hκ' hk'
      obtain ⟨r, r', hd⟩ := hl
      obtain ⟨κ₀, hκ₀, hr⟩ := gUnion_ray_keyed hwf hR hV r hd.1
      obtain ⟨κ₁, hκ₁, hr'⟩ := gUnion_ray_keyed hwf hR hV r' hd.2.1
      rw [hr, hr'] at hd
      obtain rfl := eq_comp_of_dual_keyRay hwf hκ₀ hκ₁ hd
      refine (ih κ₀ hκ₀ ⟨r, hr⟩).trans ?_
      rw [← RayKey.pos_comp κ₀]
      obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hk'
      exact starKeysCuts_reach hks ((hiff _ hκ₁).mp ⟨r', hr'⟩) ((hiff _ hκ').mp hk')

/-- **Each star of the union with `g·X` is joined to the star of the positive `c`-key at the
position of any key it carries.** -/
theorem gUnion_linkReach_intro (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k k₀ : Nat} {κ : RayKey n}
    (hκ : p.KeyInUse κ) (hk : p.Carries (p.gUnion R V) k κ)
    (hk₀ : p.Carries (p.gUnion R V) k₀ (.c true κ.pos)) :
    (p.gUnion R V).LinkReach selectCT k k₀ := by
  have hlive := hκ.pos_live hwf
  have hsame : ∀ {k' : Nat}, p.Carries (p.gUnion R V) k' (.c true κ.pos) →
      (p.gUnion R V).LinkReach selectCT k' k₀ := by
    intro k' ⟨r', hr'⟩
    obtain ⟨r₀, hr₀⟩ := hk₀
    obtain ⟨rfl, -⟩ := gUnion_key_unique hwf hR hV (κ := .c true κ.pos) hlive r' r₀ hr' hr₀
    exact .refl
  have hcomp : ∀ {κ' : RayKey n} {k' : Nat}, p.KeyInUse κ' →
      p.Carries (p.gUnion R V) k' κ' →
        ∃ k'', p.Carries (p.gUnion R V) k'' κ'.comp ∧
          (p.gUnion R V).LinkReach selectCT k' k'' := by
    intro κ' k' hκ' ⟨r', hr'⟩
    obtain ⟨k'', r'', hr''⟩ := gUnion_carries_of_keyInUse hwf hR hV hκ'.comp
    refine ⟨k'', ⟨r'', hr''⟩, .single ⟨r', r'', ?_⟩⟩
    rw [hr', hr'']
    exact dual_keyRay_comp hκ'
  cases κ with
  | c b v =>
      cases b with
      | true => exact hsame hk
      | false =>
          obtain ⟨k'', hk'', h⟩ := hcomp hκ hk
          exact h.trans (hsame hk'')
  | t b a =>
      cases b with
      | false =>
          obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hk
          exact hsame ((hiff (.c true a) hlive).mpr (starKeysCuts_t_false hks ((hiff _ hκ).mp hk)))
      | true =>
          obtain ⟨k'', hk'', h⟩ := hcomp hκ hk
          obtain ⟨ks, hks, hiff⟩ := gUnion_keys_of_carries hwf hR hV hk''
          exact h.trans (hsame ((hiff (.c true a) hlive).mpr
            (starKeysCuts_t_false hks ((hiff _ hκ.comp).mp hk''))))

/-- **Positions joined in `S^ϕ` have their stars joined through links in the union with
`g·X`.** -/
theorem gUnion_reach_linkReach (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {u w : Fin n}
    (h : (p.switching choices).Reach u w) (hu : u ∈ p.live) {k k' : Nat}
    (hk : p.Carries (p.gUnion R V) k (.c true u))
    (hk' : p.Carries (p.gUnion R V) k' (.c true w)) :
    (p.gUnion R V).LinkReach selectCT k k' := by
  induction h generalizing k with
  | refl v =>
      obtain ⟨r, hr⟩ := hk
      obtain ⟨r', hr'⟩ := hk'
      obtain ⟨rfl, -⟩ := gUnion_key_unique hwf hR hV (κ := .c true v) hu r r' hr hr'
      exact .refl
  | step d _ ih =>
      obtain ⟨t, l, hw, ht, hl⟩ := exists_dependencyWalk_of_dart_gUnion hwf hR hV d
      have hc₁ := gUnion_carries_incKey hwf hR hV (carries_of_eq t.tail_eq.symm _ ht)
      have hc₂ := gUnion_carries_incKey hwf hR hV (carries_of_eq l.head_eq.symm _ hl)
      rw [SwitchingGraph.tail_reverse] at hc₂
      obtain ⟨r, hr⟩ := hk
      obtain ⟨r₁, hr₁⟩ := hc₁
      obtain ⟨rfl, -⟩ := gUnion_key_unique hwf hR hV (κ := .c true _) hu r r₁ hr hr₁
      exact hw.linkReach.trans (ih (SwitchingGraph.head_mem_of_edgesScoped
        (switching_edgesScoped hwf choices) d) hc₂ hk')

/-- **Lemma 4.28 for connectivity, for the union with `g·X`, cuts allowed.** -/
theorem linkConnected_iff_connected_gUnion (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (p.gUnion R V).LinkConnected selectCT ↔ (p.switching choices).connected = true := by
  rw [SwitchingGraph.connected_eq_true_iff (switching_edgesScoped hwf choices)]
  constructor
  · intro h u hu w hw
    obtain ⟨k, hk⟩ := gUnion_carries_of_keyInUse hwf hR hV (κ := .c true u) hu
    obtain ⟨k', hk'⟩ := gUnion_carries_of_keyInUse hwf hR hV (κ := .c true w) hw
    have hks : ((p.gUnion R V) k).isSome := by
      obtain ⟨r, -⟩ := hk
      rw [r.found]
      rfl
    have hks' : ((p.gUnion R V) k').isSome := by
      obtain ⟨r, -⟩ := hk'
      rw [r.found]
      rfl
    exact gUnion_linkReach_reach hwf hR hV (h k k' hks hks') (κ := .c true u) hu hk
      (.c true w) hw hk'
  · intro h i j hi hj
    obtain ⟨κ, hκ, hiκ⟩ := gUnion_exists_key hwf hR hV hi
    obtain ⟨κ', hκ', hjκ'⟩ := gUnion_exists_key hwf hR hV hj
    obtain ⟨k₀, hk₀⟩ := gUnion_carries_of_keyInUse hwf hR hV
      (κ := .c true κ.pos) (hκ.pos_live hwf)
    obtain ⟨k₀', hk₀'⟩ := gUnion_carries_of_keyInUse hwf hR hV
      (κ := .c true κ'.pos) (hκ'.pos_live hwf)
    exact (gUnion_linkReach_intro hwf hR hV hκ hiκ hk₀).trans
      ((gUnion_reach_linkReach hwf hR hV (h _ (hκ.pos_live hwf) _ (hκ'.pos_live hwf))
        (hκ.pos_live hwf) hk₀ hk₀').trans
        (gUnion_linkReach_intro hwf hR hV hκ' hjκ' hk₀').symm)

end Union

/-! ## The union and the union with `g·X` have the same links -/

/-- **Dual rays with colours at their heads and plain arguments have opposite polarities of one
colour.** -/
theorem colouredWith_dual_plain {A : Bool → Nat → Prop} {k k' : Colour} {b b' : Bool}
    {u u' : Term signature} (hu : PlainTerm u) (hu' : PlainTerm u')
    (h : Dual A (colouredWith k b u) (colouredWith k' b' u')) : b = !b' ∧ k = k' := by
  rw [colouredWith_eq_colouredBy, colouredWith_eq_colouredBy, dual_colouredBy_iff hu hu'] at h
  obtain ⟨-, -, hb, hk, -⟩ := h
  refine ⟨hb, ?_⟩
  cases k <;> cases k' <;> first | rfl | exact absurd hk (by decide)

/-- **A key's ray of the form `±c.p_v(g·X)` is the key `c ± v`'s.** -/
theorem keyRay_eq_coloured {κ : RayKey n} (hκ : p.KeyInUse κ) {b : Bool} {v : Fin n}
    (h : p.keyRay κ = coloured b (located v gX)) : κ = .c b v := by
  cases κ with
  | c b' w =>
      obtain ⟨hb, hw⟩ := coloured_located_inj h
      rw [hb, hw]
  | t b' a =>
      obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
      rw [keyRay_t hcπ] at h
      exact absurd (colouredWith_inj h).2.1 (by decide)

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **A cut star's ray and its `g·X` form are linked to the same rays** of the union: exactly
to `+c.p_v(g·X)`. Here `t` is the value of a ray of the union that is no cut star's ray, so a
ray of the union with `g·X` too. -/
theorem dual_cutRay_iff (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {j : Nat} (s' : IndexedRay (p.gUnion R V) j) {v : Fin n}
    (hv : v ∈ p.live) :
    Dual selectCT (coloured false (located v X)) s'.value ↔
      Dual selectCT (coloured false (located v gX)) s'.value := by
  have hplainX : PlainTerm (located v X : Term signature) := plainTerm_located v plainTerm_X
  have hplaingX : PlainTerm (located v gX : Term signature) := plainTerm_located v plainTerm_gX
  constructor
  · intro h
    obtain ⟨κ, hκ, hs⟩ := gUnion_ray_keyed hwf hR hV s' h.2.1
    rw [hs] at h ⊢
    cases κ with
    | c b w =>
        rw [keyRay_c] at h
        have hC : Dual selectC (coloured false (located v X)) (coloured b (located w gX)) :=
          ⟨Or.inl rfl, Or.inl rfl, h.2.2⟩
        obtain ⟨hb, hw⟩ := eq_not_of_dual_located hC
        simp only [Bool.not_false] at hb
        subst hb hw
        exact dual_keyRay_comp (κ := .c false w) hv
    | t b a =>
        obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
        rw [keyRay_t hcπ] at h
        exact absurd (colouredWith_dual_plain hplainX
          (plainTerm_located c (plainTerm_pathTerm π)) h).2 (by decide)
  · intro h
    obtain ⟨κ, hκ, hs⟩ := gUnion_ray_keyed hwf hR hV s' h.2.1
    rw [hs] at h ⊢
    have hc := eq_comp_of_dual_keyRay hwf (κ := .c false v) hv hκ (by rw [keyRay_c]; exact h)
    subst hc
    exact (dual_X_c v).mono fun _ _ h => Or.inl h

/-- **The union and the union with `g·X` have the same pattern of links** for
`{±c} ∪ {±t}`: `gRay` changes only cut stars' rays, and a cut star's `−c.p_v(X)` and its
`−c.p_v(g·X)` are linked to the same ray, `+c.p_v(g·X)`. So the two have the same dependency
graph (`DependencyAcyclic.linkPattern_iff`, `RawConstellation.LinkConnected.linkPattern_iff`). -/
theorem gUnion_linkPattern (hwf : p.WellFormed = true) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).LinkPattern (p.gUnion R V) selectCT selectCT where
  shape i := RawConstellation.mapRays_shape (gRay (n := n)) (R.disjointUnion V) i
  dual_iff := by
    intro i j r s r' s' hr hs
    have hr' : r'.value = gRay (n := n) r.value := RawConstellation.mapRays_value r' r hr.symm
    have hs' : s'.value = gRay (n := n) s.value := RawConstellation.mapRays_value s' s hs.symm
    -- a cut star's ray of the union is at a live position
    have hcutlive : ∀ {m : Nat} (x : IndexedRay (R.disjointUnion V) m)
        (x' : IndexedRay (p.gUnion R V) m), x'.value = gRay (n := n) x.value →
          ∀ {w : Fin n}, x.value = coloured false (located w X) → w ∈ p.live := by
      intro m x x' hx' w hw
      rw [hw, gRay_X] at hx'
      have hsel : HasSelectedColour selectCT x'.value := by
        rw [hx']
        exact hasSelectedColour_c' false _
      obtain ⟨κ, hκ, hκv⟩ := gUnion_ray_keyed hwf hR hV x' hsel
      have := keyRay_eq_coloured hκ (hκv.symm.trans hx')
      subst this
      exact hκ
    by_cases ha : ∃ v : Fin n, r.value = coloured false (located v X)
    · obtain ⟨v, hva⟩ := ha
      have hv := hcutlive r r' hr' hva
      by_cases hb : ∃ w : Fin n, s.value = coloured false (located w X)
      · obtain ⟨w, hwb⟩ := hb
        rw [hr', hs', hva, hwb, gRay_X, gRay_X]
        constructor
        · intro h
          exact absurd (colouredWith_dual_plain (plainTerm_located v plainTerm_X)
            (plainTerm_located w plainTerm_X) h).1 (by decide)
        · intro h
          exact absurd (colouredWith_dual_plain (plainTerm_located v plainTerm_gX)
            (plainTerm_located w plainTerm_gX) h).1 (by decide)
      · rw [hr', hva, gRay_X]
        have hss : s.value = s'.value := by rw [hs', gRay_of_not hb]
        rw [hss]
        exact dual_cutRay_iff hwf hR hV s' hv
    · by_cases hb : ∃ w : Fin n, s.value = coloured false (located w X)
      · obtain ⟨w, hwb⟩ := hb
        have hw := hcutlive s s' hs' hwb
        rw [hs', hwb, gRay_X]
        have hrr : r.value = r'.value := by rw [hr', gRay_of_not ha]
        rw [hrr]
        exact ⟨fun h => (dual_cutRay_iff hwf hR hV r' hw).mp h.symm |>.symm,
          fun h => ((dual_cutRay_iff hwf hR hV r' hw).mpr h.symm).symm⟩
      · rw [hr', hs', gRay_of_not ha, gRay_of_not hb]

/-- **Without cuts, the union with `g·X` is the union**: no ray of a cut-free test
(`ProofStructure.test?_cutFreeRay`) or of the vehicle is a cut star's ray, so `gRay` fixes every
ray. -/
theorem gUnion_of_cuts_eq_nil (hcut : p.cuts = []) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) : p.gUnion R V = R.disjointUnion V := by
  obtain ⟨L, rfl, hL⟩ := test?_cutFreeRay hcut hR
  unfold gUnion
  rw [RawConstellation.mapRays_disjointUnion]
  congr 1 <;> refine RawConstellation.mapRays_eq_self fun r => gRay_of_not ?_ <;>
    rintro ⟨v, hv⟩
  · exact (hL _ (List.mem_of_getElem? r.found) r.index).not_cutRay
      (show CutRay r.value by rw [hv]; exact cutRay_X v)
  · exact testVehicle?_not_cutRay hV r (hv ▸ cutRay_X v)

/-! ## Lemma 4.28, cuts allowed -/

/-- **ES2022 Lemma 4.28, for acyclicity, cuts allowed**: for a well-formed structure whose test
and vehicle are constructed, and a switching, the dependency graph of
`Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`, cut stars included, for `{±c} ∪ {±t}`, is acyclic exactly when
the switching graph `S^ϕ`, with its cut edges, is a forest. -/
theorem dependencyAcyclic_iff_forest_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ↔ (p.switching choices).forest = true :=
  (DependencyAcyclic.linkPattern_iff (gUnion_linkPattern hwf hR hV)).trans
    (dependencyAcyclic_iff_forest_gUnion hwf hR hV)

/-- **Lemma 4.28 for acyclicity, cuts allowed, in terms of cycles.** -/
theorem dependencyAcyclic_iff_not_hasCycle_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ↔ ¬ (p.switching choices).HasCycle := by
  rw [dependencyAcyclic_iff_forest_withCuts hwf hR hV, SwitchingGraph.forest_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨switching_edgesScoped hwf choices, h⟩⟩

/-- **A cycle of `S^ϕ` gives a closed non-backtracking walk of the union's dependency graph**,
cuts allowed (the direction of Lemma 4.28 that #231's covers need). -/
theorem exists_dependencyCycle_of_hasCycle_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h : (p.switching choices).HasCycle) :
    ∃ t l : DependencyDart (R.disjointUnion V) selectCT, DependencyWalk t l ∧ l.head = t.tail := by
  obtain ⟨t, l, hw, hcl⟩ := exists_dependencyCycle_of_hasCycle_gUnion hwf hR hV h
  exact ⟨_, _, hw.acrossPattern (gUnion_linkPattern hwf hR hV).symm, hcl⟩

/-- **ES2022 Lemma 4.28, for connectivity, cuts allowed**: the dependency graph of the test
beside its vehicle, cut stars included, is connected exactly when `S^ϕ`, with its cut edges, is
connected. -/
theorem linkConnected_iff_connected_withCuts (hwf : p.WellFormed = true)
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).LinkConnected selectCT ↔ (p.switching choices).connected = true :=
  (RawConstellation.LinkConnected.linkPattern_iff (gUnion_linkPattern hwf hR hV)).trans
    (linkConnected_iff_connected_gUnion hwf hR hV)

end Union

/-! ## The criterion through the tests, cuts allowed -/

/-- **Correctness for MLL+MIX through the tests, cuts allowed**: a well-formed, well-typed
structure passes the MLL+MIX criterion (`CorrectMIX`) exactly when, for every switching, the
dependency graph of its test, cut stars included, beside its vehicle is acyclic. -/
theorem correctMIX_iff_dependencyAcyclic_withCuts (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMIX = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V →
        DependencyAcyclic (R.disjointUnion V) selectCT := by
  unfold CorrectMIX
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨-, h⟩ choices R V hR hV
    exact (dependencyAcyclic_iff_forest_withCuts hwf hR hV).mpr
      (h choices (mem_allChoices.mpr (test?_stars hR).1))
  · intro h
    refine ⟨hwf, fun c hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (mem_allChoices.mp hc))
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (dependencyAcyclic_iff_forest_withCuts hwf hR hV).mp (h c R V hR hV)

/-- **Correctness for MLL through the tests, cuts allowed**: a well-formed, well-typed
structure passes the MLL criterion (`CorrectMLL`) exactly when it has a live position and, for
every switching, the dependency graph of its test, cut stars included, beside its vehicle is
acyclic and connected. -/
theorem correctMLL_iff_dependency_withCuts (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V →
          DependencyAcyclic (R.disjointUnion V) selectCT ∧
            (R.disjointUnion V).LinkConnected selectCT := by
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, hne, h⟩
    refine ⟨hne, fun choices R V hR hV => ?_⟩
    have hc := h choices (test?_stars hR).1
    exact ⟨(dependencyAcyclic_iff_forest_withCuts hwf hR hV).mpr hc.1,
      (linkConnected_iff_connected_withCuts hwf hR hV).mpr hc.2⟩
  · rintro ⟨hne, h⟩
    refine ⟨hwf, hne, fun c hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc)
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact ⟨(dependencyAcyclic_iff_forest_withCuts hwf hR hV).mp (h c R V hR hV).1,
      (linkConnected_iff_connected_withCuts hwf hR hV).mp (h c R V hR hV).2⟩

/-! ## Without cuts

#234's statements for cut-free structures are the case `p.cuts = []` of those above. -/

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **A cycle of `S^ϕ` lifts to a closed non-backtracking walk of the dependency graph of the
union**, for a cut-free structure: the case `p.cuts = []` of
`exists_dependencyCycle_of_hasCycle_withCuts`. -/
theorem exists_dependencyCycle_of_hasCycle (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h : (p.switching choices).HasCycle) :
    ∃ t l : DependencyDart (R.disjointUnion V) selectCT, DependencyWalk t l ∧ l.head = t.tail :=
  exists_dependencyCycle_of_hasCycle_withCuts hwf hR hV h

/-- **ES2022 Lemma 4.28, for acyclicity**: for a well-formed cut-free structure and a switching,
the dependency graph of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`, for the colours `{±c} ∪ {±t}`, is acyclic
exactly when the switching graph `S^ϕ` passes the library's forest check
(`SwitchingGraph.forest`, that is, has no cycle: `SwitchingGraph.forest_eq_true_iff`). The case
`p.cuts = []` of `dependencyAcyclic_iff_forest_withCuts`. -/
theorem dependencyAcyclic_iff_forest (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ↔ (p.switching choices).forest = true :=
  dependencyAcyclic_iff_forest_withCuts hwf hR hV

/-- **Lemma 4.28 for acyclicity, in terms of cycles**: the dependency graph is acyclic exactly
when `S^ϕ` has no cycle. -/
theorem dependencyAcyclic_iff_not_hasCycle (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ↔ ¬ (p.switching choices).HasCycle :=
  dependencyAcyclic_iff_not_hasCycle_withCuts hwf hR hV

/-- **ES2022 Lemma 4.28, for connectivity**: for a well-formed cut-free structure and a
switching, the dependency graph of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`, for the colours `{±c} ∪ {±t}`,
is connected exactly when the switching graph `S^ϕ` passes the library's connectivity check
(`SwitchingGraph.connected`, that is, any two live positions are joined:
`SwitchingGraph.connected_eq_true_iff`). The case `p.cuts = []` of
`linkConnected_iff_connected_withCuts`. -/
theorem linkConnected_iff_connected (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).LinkConnected selectCT ↔ (p.switching choices).connected = true :=
  linkConnected_iff_connected_withCuts hwf hR hV

end Union

/-- **Correctness for MLL+MIX through the tests** (the condition of ES2022 Thm 4.25, read
through Lemma 4.28): a well-formed, well-typed, cut-free structure passes the library's MLL+MIX
criterion (`CorrectMIX`, every switching graph a forest) exactly when, for every switching, the
dependency graph of its test beside its vehicle is acyclic. The case `p.cuts = []` of
`correctMIX_iff_dependencyAcyclic_withCuts`. -/
theorem correctMIX_iff_dependencyAcyclic (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMIX = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V →
        DependencyAcyclic (R.disjointUnion V) selectCT :=
  correctMIX_iff_dependencyAcyclic_withCuts hwf hty

/-- **Correctness for MLL, in the form of ES2022 Thm 4.26, through the tests**: a well-formed,
well-typed, cut-free structure is correct for MLL+MIX with every switching graph connected
exactly when, for every switching, the dependency graph of its test beside its vehicle is
acyclic and connected. -/
theorem correctMIX_connected_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    (p.CorrectMIX = true ∧ ∀ choices : List Bool, choices.length = p.pars.length →
        (p.switching choices).connected = true) ↔
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V →
          DependencyAcyclic (R.disjointUnion V) selectCT ∧
            (R.disjointUnion V).LinkConnected selectCT := by
  rw [correctMIX_iff_dependencyAcyclic hwf hcut hty]
  constructor
  · rintro ⟨hac, hcon⟩ choices R V hR hV
    exact ⟨hac choices R V hR hV, (linkConnected_iff_connected_withCuts hwf hR hV).mpr
      (hcon choices (test?_stars hR).1)⟩
  · intro h
    refine ⟨fun choices R V hR hV => (h choices R V hR hV).1, fun choices hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc)
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (linkConnected_iff_connected_withCuts hwf hR hV).mp (h choices R V hR hV).2

/-- **Correctness for MLL through the tests** (the condition of ES2022 Thm 4.26, read through
Lemma 4.28): a well-formed, well-typed, cut-free structure passes the library's MLL criterion
(`CorrectMLL`, every switching graph a tree) exactly when it has a live position and, for every
switching, the dependency graph of its test beside its vehicle is acyclic and connected. The
case `p.cuts = []` of `correctMLL_iff_dependency_withCuts`. -/
theorem correctMLL_iff_dependency (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V →
          DependencyAcyclic (R.disjointUnion V) selectCT ∧
            (R.disjointUnion V).LinkConnected selectCT :=
  correctMLL_iff_dependency_withCuts hwf hty

end ProofStructure

end TranscendentalSyntax.MLL
