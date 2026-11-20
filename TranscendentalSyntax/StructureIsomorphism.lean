import TranscendentalSyntax.NamedSwitchingGraphs

/-!
# Isomorphisms of proof structures

The first step of #58's C3 track (b) (the source-correspondence scoping note, section 3, "PR 1"):
an isomorphism of the library's `ProofStructure`s, its invariance, and the literal representation
that #328's review asked for, an isomorphism between an eligible structure and #315's
`structureOf Γ (p.linkingOf label)`. Everything here is about the library's `ProofStructure`,
`WellFormed`, `WellTyped`, `CorrectMIX`, `CorrectMLL` and `structureOf`, syntactically: no
constellation, execution, behaviour, orthogonality, stable vehicle or basis is used.

**The reading** (`ProofStructure.IsoVia f p q`). An isomorphism of structures with unoriented
axioms and cuts, positions up to a bijection of the live ones: `f : Fin n → Fin m` is injective on
the live positions of `p` and maps them onto those of `q`, up to order; it maps the axioms and the
cuts of `p` onto those of `q`, each pair in either orientation and the pairs in any order
(`UnorientedPerm`), and the tensor and par links of `p` onto those of `q`, in any order. Positions
that are not live are not constrained. ES2022 §4.1 says that "only location matters", and its
Def B.4 defines isomorphisms of (multi)graphs, but it defines none of proof structures, which are
directed hypergraphs (Def 4.1); so this is a reading, not a source definition.

**Invariance** (`ProofStructure.IsoVia.wellFormed`, `IsoVia.correctMIX_eq`, `IsoVia.correctMLL_eq`,
`IsoVia.wellTyped_comp`, `IsoVia.wellTyped_eq`, `IsoVia.conclusions_perm`). For a well-formed `p`,
`q` is well formed, the conclusions correspond, and `q` is `CorrectMIX` (`CorrectMLL`) exactly
when `p` is. The switchings correspond through the permutation of the par links
(`exists_zip_perm`); for matched choices the switching graphs' edges correspond along `f`, up to
orientation and order (`IsoVia.switching_edges`); and acyclicity and connectivity are read on the
edges mapped injectively into named vertices (`SwitchingGraph.not_hasCycle_iff_multiForest`,
`SwitchingGraph.reach_iff_joined`, the argument of #331's `not_hasCycle_iff` and
`connected_iff_spans` for any map injective on the vertices). The typing needs no well-formedness:
`q` is well typed by a labelling exactly when `p` is by its pullback along `f`. Well-formedness is
preserved, not reflected: `IsoVia` does not constrain positions that are not live, so a structure
with an axiom at a position that is not live can be isomorphic to a well-formed one
(`StructureIsomorphismExamples.junk_wellFormed`, `Calibration`).

**The representation.** For an eligible `p` (well formed, cut-free, well typed by `label`, with
`p.conclusions.map label = Γ`), `p` is isomorphic to `structureOf Γ (p.linkingOf label)` along
`ProofStructure.namePos`, which sends a live position to the position of its #216 name in `⊢ Γ`'s
layout, and the labels match: `seqLabel Γ (namePos v) = label v` on live positions
(`ProofStructure.isoVia_structureOf`). It is assembled from a general statement: two eligible
structures for one `Γ` whose axioms' names agree up to orientation and order are isomorphic along
any map that keeps the names of the live positions (`ProofStructure.isoVia_of_names`), since a
tensor or par link is determined by the name of its conclusion. The names of `structureOf Γ L` are
computed for every vertex of `⊢ Γ`, not only the leaves (`ProofLikeStructure.nameOf_vertexPos`).

**Linkings up to orientation and order.** If `LinkEquiv L L'`, then `structureOf Γ L` and
`structureOf Γ L'` are isomorphic along the identity, with no hypothesis on `L` and `L'`
(`ProofLikeStructure.isoVia_id_of_linkEquiv`).

**Corollaries, as a check.** #331's `correctMLL_eq` and `correctMIX_eq_of_names` (and #328's
`correctMIX_eq`) re-derived from the isomorphism: `ProofStructure.correctMLL_eq_of_iso`,
`ProofStructure.correctMIX_eq_of_iso`.

**Not claimed.** ES2022's Figure 24 (the translation of sequent proofs), Def 4.24
(certifiability) and Thms 4.25 and 4.26, nor that `structureOf Γ L` is Figure 24's translation;
an isomorphism that also matches positions that are not live; structures with cuts in the
representation (the invariance results allow cuts); the converse of `IsoVia.wellFormed`.
-/

namespace TranscendentalSyntax.MLL

open ProofLikeStructure

/-! ## Lists of pairs up to the orientation and the order of their pairs -/

/-- **The pairs of `B` are those of `A`, in order, each in either orientation**: the library's
`Reorient`, for pairs of any type. -/
inductive Reoriented {α : Type} : List (α × α) → List (α × α) → Prop
  | nil : Reoriented [] []
  | cons {e e' : α × α} {A B : List (α × α)} (h : e' = e ∨ e' = (e.2, e.1))
      (rest : Reoriented A B) : Reoriented (e :: A) (e' :: B)

/-- **`A` and `B` are the same list of unordered pairs**: up to the orientation of each pair and
the order of the pairs. -/
def UnorientedPerm {α : Type} (A B : List (α × α)) : Prop :=
  ∃ C, Reoriented A C ∧ C.Perm B

namespace Reoriented

variable {α β : Type}

theorem refl : ∀ A : List (α × α), Reoriented A A
  | [] => .nil
  | _ :: A => .cons (.inl rfl) (refl A)

theorem append {A B A' B' : List (α × α)} (h : Reoriented A A') (h' : Reoriented B B') :
    Reoriented (A ++ B) (A' ++ B') := by
  induction h with
  | nil => exact h'
  | cons he _ ih => exact .cons he ih

theorem map (g : α → β) {A B : List (α × α)} (h : Reoriented A B) :
    Reoriented (A.map (Prod.map g g)) (B.map (Prod.map g g)) := by
  induction h with
  | nil => exact .nil
  | cons he _ ih =>
      refine .cons ?_ ih
      rcases he with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl

theorem mem {A B : List (α × α)} (h : Reoriented A B) {e' : α × α} (he : e' ∈ B) :
    ∃ e ∈ A, e' = e ∨ e' = (e.2, e.1) := by
  induction h with
  | nil => cases he
  | cons hee _ ih =>
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, List.mem_cons_self, hee⟩
      · obtain ⟨e, he, h⟩ := ih he
        exact ⟨e, List.mem_cons_of_mem _ he, h⟩

theorem mem_left {A B : List (α × α)} (h : Reoriented A B) {e : α × α} (he : e ∈ A) :
    ∃ e' ∈ B, e' = e ∨ e' = (e.2, e.1) := by
  induction h with
  | nil => cases he
  | cons hee _ ih =>
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, List.mem_cons_self, hee⟩
      · obtain ⟨e', he', h⟩ := ih he
        exact ⟨e', List.mem_cons_of_mem _ he', h⟩

theorem sum_eq {A B : List (α × α)} (h : Reoriented A B) (F : α × α → Nat)
    (hF : ∀ e, F (e.2, e.1) = F e) : (A.map F).sum = (B.map F).sum := by
  induction h with
  | nil => rfl
  | cons hee _ ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rcases hee with rfl | rfl
      · rfl
      · rw [hF]

theorem length_eq {A B : List (α × α)} (h : Reoriented A B) : A.length = B.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem ends_perm {A B : List (α × α)} (h : Reoriented A B) :
    (A.flatMap fun e => [e.1, e.2]).Perm (B.flatMap fun e => [e.1, e.2]) := by
  induction h with
  | nil => exact .nil
  | cons hee _ ih =>
      simp only [List.flatMap_cons]
      refine List.Perm.append ?_ ih
      rcases hee with rfl | rfl
      · exact .refl _
      · exact .swap _ _ _

theorem reorient {A B : Links} (h : Reoriented A B) : Reorient A B := by
  induction h with
  | nil => exact .nil
  | cons hee _ ih => exact .cons hee ih

end Reoriented

namespace UnorientedPerm

variable {α β : Type}

theorem refl (A : List (α × α)) : UnorientedPerm A A := ⟨A, .refl A, .refl A⟩

theorem of_perm {A B : List (α × α)} (h : A.Perm B) : UnorientedPerm A B := ⟨A, .refl A, h⟩

theorem append {A B A' B' : List (α × α)} (h : UnorientedPerm A A') (h' : UnorientedPerm B B') :
    UnorientedPerm (A ++ B) (A' ++ B') :=
  let ⟨C, hC, hp⟩ := h
  let ⟨C', hC', hp'⟩ := h'
  ⟨C ++ C', hC.append hC', hp.append hp'⟩

theorem map (g : α → β) {A B : List (α × α)} (h : UnorientedPerm A B) :
    UnorientedPerm (A.map (Prod.map g g)) (B.map (Prod.map g g)) :=
  let ⟨C, hC, hp⟩ := h
  ⟨C.map (Prod.map g g), hC.map g, hp.map _⟩

/-- An entry of `B` is an entry of `A`, in one orientation or the other. -/
theorem mem {A B : List (α × α)} (h : UnorientedPerm A B) {e' : α × α} (he : e' ∈ B) :
    ∃ e ∈ A, e' = e ∨ e' = (e.2, e.1) :=
  let ⟨_, hC, hp⟩ := h
  hC.mem (hp.mem_iff.mpr he)

/-- An entry of `A` is an entry of `B`, in one orientation or the other. -/
theorem mem_left {A B : List (α × α)} (h : UnorientedPerm A B) {e : α × α} (he : e ∈ A) :
    ∃ e' ∈ B, e' = e ∨ e' = (e.2, e.1) :=
  let ⟨_, hC, hp⟩ := h
  let ⟨e', he', h⟩ := hC.mem_left he
  ⟨e', hp.mem_iff.mp he', h⟩

theorem sum_eq {A B : List (α × α)} (h : UnorientedPerm A B) (F : α × α → Nat)
    (hF : ∀ e, F (e.2, e.1) = F e) : (A.map F).sum = (B.map F).sum :=
  let ⟨_, hC, hp⟩ := h
  (hC.sum_eq F hF).trans (hp.map F).sum_nat

theorem length_eq {A B : List (α × α)} (h : UnorientedPerm A B) : A.length = B.length :=
  let ⟨_, hC, hp⟩ := h
  hC.length_eq.trans hp.length_eq

theorem all_eq {A B : List (α × α)} (h : UnorientedPerm A B) (P : α × α → Bool)
    (hP : ∀ e, P (e.2, e.1) = P e) : A.all P = B.all P := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  constructor
  · intro hA e' he'
    obtain ⟨e, he, rfl | rfl⟩ := h.mem he'
    · exact hA _ he
    · rw [hP]; exact hA _ he
  · intro hB e he
    obtain ⟨e', he', rfl | rfl⟩ := h.mem_left he
    · exact hB _ he'
    · rw [← hP]; exact hB _ he'

/-- **On linkings, it is `LinkEquiv`.** -/
theorem linkEquiv {A B : Links} (h : UnorientedPerm A B) : LinkEquiv A B :=
  let ⟨C, hC, hp⟩ := h
  ⟨C, hC.reorient, hp⟩

theorem of_linkEquiv {A B : Links} (h : LinkEquiv A B) : UnorientedPerm A B := by
  obtain ⟨C, hC, hp⟩ := h
  refine ⟨C, ?_, hp⟩
  clear hp
  induction hC with
  | nil => exact .nil
  | cons hee _ ih => exact .cons hee ih

/-- **A list whose ends are distinct, each entry of which is in `B` in one orientation or the
other, and no shorter than `B`, is `B` up to orientation and order.** -/
theorem of_ends_nodup {A B : List (α × α)}
    (hnd : (A.flatMap fun e => [e.1, e.2]).Nodup) (hmem : ∀ e ∈ A, e ∈ B ∨ (e.2, e.1) ∈ B)
    (hlen : B.length ≤ A.length) : UnorientedPerm A B := by
  classical
  let g : α × α → α × α := fun e => if e ∈ B then e else (e.2, e.1)
  have hr : Reoriented A (A.map g) := by
    clear hmem hlen hnd
    induction A with
    | nil => exact .nil
    | cons e A ih =>
        refine .cons ?_ ih
        by_cases he : e ∈ B
        · exact .inl (by simp only [g, he, ite_true])
        · exact .inr (by simp only [g, he, ite_false])
  refine ⟨A.map g, hr, perm_of_nodup_subset ?_ ?_ ?_⟩
  · exact nodup_of_nodup_ends (hr.ends_perm.nodup_iff.mp hnd)
  · intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    by_cases h : e ∈ B
    · simp only [g, h, ite_true]
    · simp only [g, h, ite_false]; exact (hmem e he).resolve_left h
  · simpa using hlen

end UnorientedPerm

/-- **A multigraph forest is one up to the orientation and the order of its edges.** -/
theorem multiForest_iff_of_linkEquiv {E E' : Links} (h : LinkEquiv E E') :
    MultiForest E ↔ MultiForest E' := by
  obtain ⟨C, hr, hp⟩ := h
  exact ⟨fun hE => (MultiForest.reorient hr hE).perm hp,
    fun hE' => MultiForest.reorient hr.symm (hE'.perm hp.symm)⟩

/-- **Paths along edges are paths up to the orientation and the order of the edges.** -/
theorem joined_of_unorientedPerm {E E' : Links} (h : UnorientedPerm E E') {x y : SequentVertex}
    (hj : Joined E x y) : Joined E' x y :=
  hj.mono_either fun a b hab => by
    obtain ⟨e', he', he⟩ := h.mem_left hab
    rcases he with rfl | rfl
    · exact .inl he'
    · exact .inr he'

theorem joined_of_unorientedPerm' {E E' : Links} (h : UnorientedPerm E E') {x y : SequentVertex}
    (hj : Joined E' x y) : Joined E x y :=
  hj.mono_either fun a b hab => by
    obtain ⟨e, he, he'⟩ := h.mem hab
    rcases he' with he' | he'
    · rw [← he'] at he; exact .inl he
    · have : e = (b, a) := by rw [Prod.ext_iff] at he' ⊢; exact ⟨he'.2.symm, he'.1.symm⟩
      rw [this] at he
      exact .inr he

/-! ## Choices of premises along a permutation of the par links -/

/-- **A choice of premises for a list of par links is one for any permutation of it**, the pairs
of a link and its choice permuted alike. -/
theorem exists_zip_perm {α : Type} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∀ c₁ : List Bool, c₁.length = l₁.length →
      ∃ c₂ : List Bool, c₂.length = l₂.length ∧ (l₁.zip c₁).Perm (l₂.zip c₂) := by
  induction h with
  | nil => intro c₁ _; exact ⟨[], rfl, by simp⟩
  | cons x _ ih =>
      intro c₁ hc
      match c₁, hc with
      | b :: c, hc =>
          obtain ⟨c₂, hl, hp⟩ := ih c (by simpa using hc)
          exact ⟨b :: c₂, by simp [hl], by simpa using hp.cons (x, b)⟩
  | swap x y l =>
      intro c₁ hc
      match c₁, hc with
      | b₁ :: b₂ :: c, hc =>
          exact ⟨b₂ :: b₁ :: c, by simpa using hc, by simpa using List.Perm.swap (x, b₂) (y, b₁) _⟩
  | trans _ _ ih₁ ih₂ =>
      intro c₁ hc
      obtain ⟨c₂, hl₂, hp₂⟩ := ih₁ c₁ hc
      obtain ⟨c₃, hl₃, hp₃⟩ := ih₂ c₂ hl₂
      exact ⟨c₃, hl₃, hp₂.trans hp₃⟩

/-! ## Switching graphs as named graphs, along a map of their vertices -/

namespace SwitchingGraph

variable {n : Nat} (g : SwitchingGraph n) (h : Fin n → SequentVertex)

theorem ends_mem_of_edgesScoped (hsc : g.edgesScoped = true) {a : Edge n} (ha : a ∈ g.edges) :
    a.1 ∈ g.vertices ∧ a.2 ∈ g.vertices := by
  have := List.all_eq_true.mp hsc a ha
  simp only [Bool.and_eq_true, List.contains_iff_mem] at this
  exact this

/-- **A switching graph has no cycle exactly when its edges, mapped along a map of its vertices
that is injective on them, make a multigraph forest.** -/
theorem not_hasCycle_iff_multiForest (hsc : g.edgesScoped = true)
    (hinj : ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, h u = h v → u = v) :
    ¬ g.HasCycle ↔ MultiForest (g.edges.map (Prod.map h h)) := by
  let M := g.edges.map (Prod.map h h)
  constructor
  · intro hno e he hc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    have hj' : j < g.edges.length := by simpa using hj
    have hsplit := erase_getElem_perm M hj
    have lift : ∀ {x y}, Conn (fun x y => (x, y) ∈ M.erase M[j]) x y →
        ∀ u ∈ g.vertices, h u = x → ∃ v ∈ g.vertices, h v = y ∧ Conn (g.AvoidAdj j) u v := by
      intro x y hc
      induction hc with
      | refl x => exact fun u hu hux => ⟨u, hu, hux, .refl u⟩
      | @fwd x y z hxy _ ih =>
          intro u hu hux
          obtain ⟨i, hi, hij, hie⟩ := exists_index_of_mem_take_drop (hsplit.mem_iff.mp hxy)
          have hi' : i < g.edges.length := by simpa [M] using hi
          have hie' : Prod.map h h g.edges[i] = (x, y) := by simpa [M] using hie
          have lb := g.ends_mem_of_edgesScoped hsc (List.getElem_mem hi')
          have hu' := hinj _ lb.1 _ hu ((congrArg Prod.fst hie').trans hux.symm)
          obtain ⟨v, hv, hvz, hcv⟩ := ih _ lb.2 (congrArg Prod.snd hie')
          exact ⟨v, hv, hvz, .fwd ⟨i, hi', hij, by rw [← hu']⟩ hcv⟩
      | @bwd x y z hxy _ ih =>
          intro u hu hux
          obtain ⟨i, hi, hij, hie⟩ := exists_index_of_mem_take_drop (hsplit.mem_iff.mp hxy)
          have hi' : i < g.edges.length := by simpa [M] using hi
          have hie' : Prod.map h h g.edges[i] = (y, x) := by simpa [M] using hie
          have lb := g.ends_mem_of_edgesScoped hsc (List.getElem_mem hi')
          have hu' := hinj _ lb.2 _ hu ((congrArg Prod.snd hie').trans hux.symm)
          obtain ⟨v, hv, hvz, hcv⟩ := ih _ lb.1 (congrArg Prod.fst hie')
          exact ⟨v, hv, hvz, .bwd ⟨i, hi', hij, by rw [← hu']⟩ hcv⟩
    have hMj : M[j] = Prod.map h h g.edges[j] := List.getElem_map ..
    have lj := g.ends_mem_of_edgesScoped hsc (List.getElem_mem hj')
    obtain ⟨v, hv, hvn, hcv⟩ := lift hc _ lj.1 (by rw [hMj]; rfl)
    have : v = (g.edges[j]).2 := hinj _ hv _ lj.2 (by rw [hvn, hMj]; rfl)
    subst this
    exact hno (hasCycle_of_avoid hj' hcv.symm)
  · intro hM hcyc
    obtain ⟨j, hj, hconn⟩ := hcyc.exists_avoid
    have hj' : j < M.length := by simpa [M] using hj
    have hsplit := erase_getElem_perm M hj'
    refine hM (M[j]) (List.getElem_mem hj') ?_
    have hc := hconn.map (r := h)
      (E' := fun x y => (x, y) ∈ M.erase M[j]) fun x y hxy => by
        obtain ⟨i, hi, hij, hie⟩ := hxy
        left
        refine hsplit.mem_iff.mpr ?_
        have hi' : i < M.length := by simpa [M] using hi
        have := getElem_mem_take_append_drop M hi' hij
        rwa [List.getElem_map, hie] at this
    simpa [M, List.getElem_map] using hc

/-- **Two vertices are joined in a switching graph exactly when their images are joined by the
mapped edges**, along a map injective on the vertices. -/
theorem reach_iff_joined (hsc : g.edgesScoped = true)
    (hinj : ∀ u ∈ g.vertices, ∀ v ∈ g.vertices, h u = h v → u = v) {u v : Fin n}
    (hu : u ∈ g.vertices) (hv : v ∈ g.vertices) :
    g.Reach u v ↔ Joined (g.edges.map (Prod.map h h)) (h u) (h v) := by
  constructor
  · intro hr
    clear hu hv
    induction hr with
    | refl => exact .refl _
    | step d _ ih =>
        obtain ⟨i, b⟩ := d
        have he : Prod.map h h g.edges[i] ∈ g.edges.map (Prod.map h h) :=
          List.mem_map_of_mem (List.getElem_mem i.isLt)
        refine Conn.trans ?_ ih
        cases b
        · exact Conn.single he
        · exact Conn.single' he
  · intro hj
    have lift : ∀ {x y}, Joined (g.edges.map (Prod.map h h)) x y →
        ∀ a ∈ g.vertices, h a = x → ∃ b ∈ g.vertices, h b = y ∧ g.Reach a b := by
      intro x y hxy
      induction hxy with
      | refl x => exact fun a ha hax => ⟨a, ha, hax, .refl a⟩
      | fwd e _ ih =>
          intro a ha hax
          obtain ⟨k, hk, hke⟩ := List.mem_map.mp e
          have lk := g.ends_mem_of_edgesScoped hsc hk
          have e₁ := hinj _ lk.1 _ ha ((congrArg Prod.fst hke).trans hax.symm)
          obtain ⟨b, hb, hbn, hr⟩ := ih k.2 lk.2 (congrArg Prod.snd hke)
          exact ⟨b, hb, hbn, (e₁ ▸ Reach.of_mem hk).trans hr⟩
      | bwd e _ ih =>
          intro a ha hax
          obtain ⟨k, hk, hke⟩ := List.mem_map.mp e
          have lk := g.ends_mem_of_edgesScoped hsc hk
          have e₂ := hinj _ lk.2 _ ha ((congrArg Prod.snd hke).trans hax.symm)
          obtain ⟨b, hb, hbn, hr⟩ := ih k.1 lk.1 (congrArg Prod.fst hke)
          exact ⟨b, hb, hbn, (e₂ ▸ (Reach.of_mem hk).symm).trans hr⟩
    obtain ⟨b, hb, hbn, hr⟩ := lift hj u hu rfl
    rwa [hinj _ hb _ hv hbn] at hr

end SwitchingGraph

/-! ## The isomorphism -/

/-- **A tensor or par link with its positions mapped.** -/
def BinaryLink.map {n m : Nat} (f : Fin n → Fin m) (l : BinaryLink n) : BinaryLink m :=
  ⟨f l.principal, f l.left, f l.right⟩

namespace ProofStructure

variable {n m : Nat}

theorem endCount_swap (v : Fin m) (e : Edge m) : endCount v (e.2, e.1) = endCount v e := by
  simp only [endCount]
  omega

theorem all_eq_of_perm {α : Type} {A B : List α} (h : A.Perm B) (P : α → Bool) : A.all P = B.all P := by
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun hA b hb => hA b (h.mem_iff.mpr hb), fun hB a ha => hB a (h.mem_iff.mp ha)⟩

theorem all_congr_mem {α : Type} {P Q : α → Bool} : ∀ {A : List α}, (∀ a ∈ A, P a = Q a) →
    A.all P = A.all Q
  | [], _ => rfl
  | a :: A, h => by
      simp only [List.all_cons, h a List.mem_cons_self,
        all_congr_mem fun b hb => h b (List.mem_cons_of_mem _ hb)]

/-- The typing of an axiom does not depend on its orientation. -/
theorem axiomCheck_swap (x y : Formula) :
    (y.IsAtomic && x == y.dual) = (x.IsAtomic && y == x.dual) := by
  cases x <;> cases y <;>
    simp only [Formula.IsAtomic, Formula.dual, Bool.true_and, Bool.false_and] <;>
    exact Bool.eq_iff_iff.mpr ⟨fun h => by simp_all, fun h => by simp_all⟩

/-- The typing of a cut does not depend on its orientation. -/
theorem cutCheck_swap (x y : Formula) : (x == y.dual) = (y == x.dual) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [Formula.dual_dual]
  · rintro rfl; rw [Formula.dual_dual]

/-- A labelling that agrees on the live positions of a well-formed structure types it alike. -/
theorem wellTyped_congr {p : ProofStructure n} (hwf : p.WellFormed = true) {ℓ ℓ' : Fin n → Formula}
    (hl : ∀ v ∈ p.live, ℓ v = ℓ' v) : p.WellTyped ℓ = p.WellTyped ℓ' := by
  obtain ⟨-, hax, hlk, hcut, -⟩ := (wellFormed_iff p).mp hwf
  unfold WellTyped
  congr 1
  · congr 1
    · congr 1
      · exact all_congr_mem fun e he => by rw [hl _ (hax e he).1, hl _ (hax e he).2]
      · exact all_congr_mem fun l hl' => by
          have := hlk l (List.mem_append_left _ hl')
          rw [hl _ this.1, hl _ this.2.1, hl _ this.2.2]
    · exact all_congr_mem fun l hl' => by
        have := hlk l (List.mem_append_right _ hl')
        rw [hl _ this.1, hl _ this.2.1, hl _ this.2.2]
  · exact all_congr_mem fun e he => by rw [hl _ (hcut e he).1, hl _ (hcut e he).2.1]

/-- A position as a vertex of a sequent, injectively: a device to read a switching graph on
positions as a named graph. -/
def asVertex (v : Fin m) : SequentVertex := (v.val, [])

theorem asVertex_inj {u v : Fin m} (h : asVertex u = asVertex v) : u = v :=
  Fin.ext (congrArg Prod.fst h)

/-- A sum over links mapped along `f`, link by link. -/
theorem sum_map_links {f : Fin n → Fin m} {live : List (Fin n)} {ls : List (BinaryLink n)}
    {ls' : List (BinaryLink m)} (hls : (ls.map (BinaryLink.map f)).Perm ls')
    (F : Fin m → BinaryLink m → Nat) (G : Fin n → BinaryLink n → Nat)
    (hF : ∀ l ∈ ls, ∀ v ∈ live, F (f v) (l.map f) = G v l) {v : Fin n} (hv : v ∈ live) :
    (ls'.map (F (f v))).sum = (ls.map (G v)).sum := by
  rw [← (hls.map (F (f v))).sum_nat, List.map_map]
  congr 1
  exact List.map_congr_left fun l hl' => hF l hl' v hv

/-- **`f` is an isomorphism of `p` onto `q`**: injective on the live positions of `p`, which it
maps onto those of `q`, up to order; and it maps the axioms and the cuts of `p` onto those of
`q`, up to the orientation of each pair and their order, and the tensor and par links of `p`
onto those of `q`, up to their order. Positions that are not live are not constrained. 

A live-structure isomorphism witnessed by an ambient map: `f` is total on `Fin n` but constrained
only on live positions, so `∃ f, IsoVia f p q` is not a symmetric relation on raw carriers (two
structures with no live position, at `Fin 0` and `Fin 1`, are related one way only). Inverse or
symmetry statements need the live subtypes, or hypotheses on the carriers; and `WellFormed` is
preserved from a well-formed source but not reflected (`StructureIsomorphismExamples.junk_isoVia`).
-/
structure IsoVia (f : Fin n → Fin m) (p : ProofStructure n) (q : ProofStructure m) : Prop where
  inj : ∀ u ∈ p.live, ∀ v ∈ p.live, f u = f v → u = v
  live : (p.live.map f).Perm q.live
  axioms : UnorientedPerm (p.axioms.map (Prod.map f f)) q.axioms
  tensors : (p.tensors.map (BinaryLink.map f)).Perm q.tensors
  pars : (p.pars.map (BinaryLink.map f)).Perm q.pars
  cuts : UnorientedPerm (p.cuts.map (Prod.map f f)) q.cuts

namespace IsoVia

variable {f : Fin n → Fin m} {p : ProofStructure n} {q : ProofStructure m} (h : IsoVia f p q)
include h

theorem mem_live {v : Fin n} (hv : v ∈ p.live) : f v ∈ q.live :=
  h.live.mem_iff.mp (List.mem_map_of_mem hv)

theorem exists_live {w : Fin m} (hw : w ∈ q.live) : ∃ v ∈ p.live, f v = w :=
  List.mem_map.mp (h.live.mem_iff.mpr hw)

theorem eq_iff {u v : Fin n} (hu : u ∈ p.live) (hv : v ∈ p.live) : f u = f v ↔ u = v :=
  ⟨h.inj u hu v hv, congrArg f⟩

theorem mem_tensors {l : BinaryLink m} (hl : l ∈ q.tensors) :
    ∃ l' ∈ p.tensors, l = l'.map f :=
  let ⟨l', hl', e⟩ := List.mem_map.mp (h.tensors.mem_iff.mpr hl)
  ⟨l', hl', e.symm⟩

theorem mem_pars {l : BinaryLink m} (hl : l ∈ q.pars) : ∃ l' ∈ p.pars, l = l'.map f :=
  let ⟨l', hl', e⟩ := List.mem_map.mp (h.pars.mem_iff.mpr hl)
  ⟨l', hl', e.symm⟩

/-! ### Counting at a position -/

variable (hwf : p.WellFormed = true)
include hwf

omit hwf in
theorem endCount_map {e : Edge n} (he : e.1 ∈ p.live ∧ e.2 ∈ p.live) {v : Fin n}
    (hv : v ∈ p.live) : endCount (f v) (Prod.map f f e) = endCount v e := by
  simp only [endCount, Prod.map_fst, Prod.map_snd, h.eq_iff he.1 hv, h.eq_iff he.2 hv]

theorem principalCount_map {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) {v : Fin n}
    (hv : v ∈ p.live) : principalCount (f v) (l.map f) = principalCount v l := by
  have := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
  simp only [principalCount, BinaryLink.map, h.eq_iff this hv]

theorem premiseCount_map {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) {v : Fin n}
    (hv : v ∈ p.live) : premiseCount (f v) (l.map f) = premiseCount v l := by
  have := ((wellFormed_iff p).mp hwf).2.2.1 l hl
  simp only [premiseCount, BinaryLink.map, h.eq_iff this.2.1 hv, h.eq_iff this.2.2 hv]

omit hwf in
theorem sum_edges {es : List (Edge n)} {es' : List (Edge m)}
    (hes : UnorientedPerm (es.map (Prod.map f f)) es') (hl : ∀ e ∈ es, e.1 ∈ p.live ∧ e.2 ∈ p.live)
    {v : Fin n} (hv : v ∈ p.live) : (es'.map (endCount (f v))).sum = (es.map (endCount v)).sum := by
  rw [← hes.sum_eq _ (endCount_swap (f v)), List.map_map]
  congr 1
  exact List.map_congr_left fun e he => h.endCount_map (hl e he) hv

theorem introCount_map {v : Fin n} (hv : v ∈ p.live) : q.introCount (f v) = p.introCount v := by
  obtain ⟨-, hax, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  rw [introCount_eq_sum, introCount_eq_sum,
    h.sum_edges h.axioms hax hv,
    sum_map_links h.tensors _ _
      (fun l hl v hv => h.principalCount_map hwf (List.mem_append_left _ hl) hv) hv,
    sum_map_links h.pars _ _
      (fun l hl v hv => h.principalCount_map hwf (List.mem_append_right _ hl) hv) hv]

theorem useCount_map {v : Fin n} (hv : v ∈ p.live) : q.useCount (f v) = p.useCount v := by
  obtain ⟨-, -, hlk, hcut, -⟩ := (wellFormed_iff p).mp hwf
  rw [useCount_eq_sum, useCount_eq_sum,
    sum_map_links (by rw [List.map_append]; exact h.tensors.append h.pars) _ _
      (fun l hl v hv => h.premiseCount_map hwf hl hv) hv,
    h.sum_edges h.cuts (fun e he => ⟨(hcut e he).1, (hcut e he).2.1⟩) hv]

/-! ### Links at a position -/

theorem isAtom_map {v : Fin n} (hv : v ∈ p.live) : q.IsAtom (f v) = p.IsAtom v := by
  obtain ⟨-, hax, -, -, -⟩ := (wellFormed_iff p).mp hwf
  rw [Bool.eq_iff_iff, isAtom_iff, isAtom_iff]
  constructor
  · rintro ⟨e', he', hev⟩
    obtain ⟨a, ha, hea⟩ := h.axioms.mem he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have hl := hax e he
    refine ⟨e, he, ?_⟩
    rcases hea with rfl | rfl
    · rcases hev with hev | hev
      · exact .inl ((h.eq_iff hl.1 hv).mp hev)
      · exact .inr ((h.eq_iff hl.2 hv).mp hev)
    · rcases hev with hev | hev
      · exact .inr ((h.eq_iff hl.2 hv).mp hev)
      · exact .inl ((h.eq_iff hl.1 hv).mp hev)
  · rintro ⟨e, he, hev⟩
    obtain ⟨e', he', hee⟩ := h.axioms.mem_left (List.mem_map_of_mem (f := Prod.map f f) he)
    refine ⟨e', he', ?_⟩
    rcases hee with rfl | rfl
    · rcases hev with rfl | rfl
      · exact .inl rfl
      · exact .inr rfl
    · rcases hev with rfl | rfl
      · exact .inr rfl
      · exact .inl rfl

theorem isTensorConclusion_map {v : Fin n} (hv : v ∈ p.live) :
    q.IsTensorConclusion (f v) = p.IsTensorConclusion v := by
  obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  rw [Bool.eq_iff_iff, isTensorConclusion_iff, isTensorConclusion_iff]
  constructor
  · rintro ⟨l', hl', hv'⟩
    obtain ⟨l, hl, rfl⟩ := h.mem_tensors hl'
    exact ⟨l, hl, (h.eq_iff (hlk l (List.mem_append_left _ hl)).1 hv).mp hv'⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.map f, h.tensors.mem_iff.mp (List.mem_map_of_mem hl), rfl⟩

theorem isParConclusion_map {v : Fin n} (hv : v ∈ p.live) :
    q.IsParConclusion (f v) = p.IsParConclusion v := by
  obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  rw [Bool.eq_iff_iff, isParConclusion_iff, isParConclusion_iff]
  constructor
  · rintro ⟨l', hl', hv'⟩
    obtain ⟨l, hl, rfl⟩ := h.mem_pars hl'
    exact ⟨l, hl, (h.eq_iff (hlk l (List.mem_append_right _ hl)).1 hv).mp hv'⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨l.map f, h.pars.mem_iff.mp (List.mem_map_of_mem hl), rfl⟩

/-! ### Well-formedness -/

/-- **An isomorphism preserves well-formedness** (the library's reading of ES2022 Def 4.1). -/
theorem wellFormed : q.WellFormed = true := by
  obtain ⟨hnd, hax, hlk, hcut, hcnt⟩ := (wellFormed_iff p).mp hwf
  refine (wellFormed_iff q).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact h.live.nodup_iff.mp (nodup_map_on hnd h.inj)
  · intro e' he'
    obtain ⟨a, ha, hea⟩ := h.axioms.mem he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    have := hax e he
    rcases hea with rfl | rfl
    · exact ⟨h.mem_live this.1, h.mem_live this.2⟩
    · exact ⟨h.mem_live this.2, h.mem_live this.1⟩
  · intro l' hl'
    obtain ⟨l, hl, rfl⟩ : ∃ l ∈ p.tensors ++ p.pars, l' = l.map f := by
      rcases List.mem_append.mp hl' with hl' | hl'
      · obtain ⟨l, hl, e⟩ := h.mem_tensors hl'
        exact ⟨l, List.mem_append_left _ hl, e⟩
      · obtain ⟨l, hl, e⟩ := h.mem_pars hl'
        exact ⟨l, List.mem_append_right _ hl, e⟩
    have := hlk l hl
    exact ⟨h.mem_live this.1, h.mem_live this.2.1, h.mem_live this.2.2⟩
  · intro e' he'
    obtain ⟨a, ha, hea⟩ := h.cuts.mem he'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
    obtain ⟨h₁, h₂, hk⟩ := hcut e he
    rw [← h.isParConclusion_map hwf h₁, ← h.isParConclusion_map hwf h₂,
      ← h.isTensorConclusion_map hwf h₁, ← h.isTensorConclusion_map hwf h₂,
      ← h.isAtom_map hwf h₁, ← h.isAtom_map hwf h₂] at hk
    rcases hea with rfl | rfl
    · exact ⟨h.mem_live h₁, h.mem_live h₂, hk⟩
    · refine ⟨h.mem_live h₂, h.mem_live h₁, ?_⟩
      rcases hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
      · exact .inr (.inl ⟨b, a⟩)
      · exact .inl ⟨b, a⟩
      · exact .inr (.inr ⟨b, a⟩)
  · intro w hw
    obtain ⟨v, hv, rfl⟩ := h.exists_live hw
    rw [h.introCount_map hwf hv, h.useCount_map hwf hv]
    exact hcnt v hv

/-- **The conclusions correspond**, up to order. -/
theorem conclusions_perm : (p.conclusions.map f).Perm q.conclusions := by
  unfold conclusions
  have e : p.live.filter (fun v => q.useCount (f v) == 0) =
      p.live.filter (fun v => p.useCount v == 0) :=
    List.filter_congr fun v hv => by rw [h.useCount_map hwf hv]
  rw [← e]
  have := h.live.filter (fun w => q.useCount w == 0)
  rw [List.filter_map] at this
  exact this

/-! ### Switching graphs -/

omit hwf in
/-- **The switching graphs correspond**: for choices of premises matched along the permutation of
the par links, the edges of `q`'s switching graph are those of `p`'s, mapped by `f`, up to the
orientation and the order of the edges. -/
theorem switching_edges {c c' : List Bool}
    (hz : ((p.pars.map (BinaryLink.map f)).zip c).Perm (q.pars.zip c')) :
    UnorientedPerm ((p.switching c).edges.map (Prod.map f f)) (q.switching c').edges := by
  simp only [switching, List.map_append]
  refine ((h.axioms.append (.of_perm ?_)).append (.of_perm ?_)).append h.cuts
  · have e : (p.tensors.flatMap fun l => [(l.principal, l.left), (l.principal, l.right)]).map
        (Prod.map f f) = (p.tensors.map (BinaryLink.map f)).flatMap
          fun l => [(l.principal, l.left), (l.principal, l.right)] := by
      simp [List.map_flatMap, List.flatMap_map, BinaryLink.map]
    rw [e]
    exact h.tensors.flatMap_right _
  · rw [List.zip_map_left] at hz
    rw [List.map_map]
    refine List.Perm.trans (.of_eq ?_) (hz.map _)
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    obtain ⟨l, b⟩ := x
    cases b <;> rfl

/-! ### Correctness -/

theorem not_hasCycle_iff {c c' : List Bool}
    (hz : ((p.pars.map (BinaryLink.map f)).zip c).Perm (q.pars.zip c')) :
    ¬ (p.switching c).HasCycle ↔ ¬ (q.switching c').HasCycle := by
  have hwq := h.wellFormed hwf
  have hu := ((h.switching_edges hz).map asVertex).linkEquiv
  rw [List.map_map, Prod.map_comp_map] at hu
  rw [(p.switching c).not_hasCycle_iff_multiForest (asVertex ∘ f) (switching_edgesScoped hwf c)
      (fun u hu v hv e => h.inj u hu v hv (asVertex_inj e)),
    (q.switching c').not_hasCycle_iff_multiForest asVertex (switching_edgesScoped hwq c')
      (fun _ _ _ _ e => asVertex_inj e)]
  exact multiForest_iff_of_linkEquiv hu

theorem connected_iff {c c' : List Bool}
    (hz : ((p.pars.map (BinaryLink.map f)).zip c).Perm (q.pars.zip c')) :
    (p.switching c).connected = true ↔ (q.switching c').connected = true := by
  have hwq := h.wellFormed hwf
  have hu := (h.switching_edges hz).map asVertex
  rw [List.map_map, Prod.map_comp_map] at hu
  have hscp := switching_edgesScoped hwf c
  have hscq := switching_edgesScoped hwq c'
  have injp : ∀ u ∈ (p.switching c).vertices, ∀ v ∈ (p.switching c).vertices,
      (asVertex ∘ f) u = (asVertex ∘ f) v → u = v := fun u hu v hv e => h.inj u hu v hv (asVertex_inj e)
  have injq : ∀ u ∈ (q.switching c').vertices, ∀ v ∈ (q.switching c').vertices,
      asVertex u = asVertex v → u = v := fun _ _ _ _ e => asVertex_inj e
  rw [SwitchingGraph.connected_eq_true_iff hscp, SwitchingGraph.connected_eq_true_iff hscq]
  constructor
  · intro hc w hw w' hw'
    obtain ⟨u, hu', rfl⟩ := h.exists_live hw
    obtain ⟨v, hv', rfl⟩ := h.exists_live hw'
    refine ((q.switching c').reach_iff_joined asVertex hscq injq hw hw').mpr ?_
    exact joined_of_unorientedPerm hu
      (((p.switching c).reach_iff_joined (asVertex ∘ f) hscp injp hu' hv').mp (hc u hu' v hv'))
  · intro hc u hu' v hv'
    refine ((p.switching c).reach_iff_joined (asVertex ∘ f) hscp injp hu' hv').mpr ?_
    exact joined_of_unorientedPerm' hu
      (((q.switching c').reach_iff_joined asVertex hscq injq (h.mem_live hu') (h.mem_live hv')).mp
        (hc _ (h.mem_live hu') _ (h.mem_live hv')))

theorem forest_iff {c c' : List Bool}
    (hz : ((p.pars.map (BinaryLink.map f)).zip c).Perm (q.pars.zip c')) :
    (p.switching c).forest = true ↔ (q.switching c').forest = true := by
  rw [SwitchingGraph.forest_eq_true_iff, SwitchingGraph.forest_eq_true_iff,
    eq_true (switching_edgesScoped hwf c), eq_true (switching_edgesScoped (h.wellFormed hwf) c'),
    true_and, true_and]
  exact h.not_hasCycle_iff hwf hz

/-- **An isomorphism preserves `CorrectMIX`** (every switching graph a forest): for a well-formed
`p`, `q` is `CorrectMIX` exactly when `p` is. -/
theorem correctMIX_eq : q.CorrectMIX = p.CorrectMIX := by
  have hwq := h.wellFormed hwf
  rw [Bool.eq_iff_iff, correctMIX_iff, correctMIX_iff]
  constructor
  · rintro ⟨-, hq⟩
    refine ⟨hwf, fun c hc => ?_⟩
    obtain ⟨c', hc', hz⟩ := exists_zip_perm h.pars c (by simp [hc])
    exact (h.not_hasCycle_iff hwf hz).mpr (hq c' hc')
  · rintro ⟨-, hp⟩
    refine ⟨hwq, fun c' hc' => ?_⟩
    obtain ⟨c, hc, hz⟩ := exists_zip_perm h.pars.symm c' hc'
    exact (h.not_hasCycle_iff hwf hz.symm).mp (hp c (by simpa using hc))

/-- **An isomorphism preserves `CorrectMLL`** (every switching graph a tree): for a well-formed
`p`, `q` is `CorrectMLL` exactly when `p` is. -/
theorem correctMLL_eq : q.CorrectMLL = p.CorrectMLL := by
  have hwq := h.wellFormed hwf
  have hne : q.live ≠ [] ↔ p.live ≠ [] := by
    simp only [ne_eq, ← List.length_eq_zero_iff, ← h.live.length_eq, List.length_map]
  rw [Bool.eq_iff_iff, correctMLL_iff, correctMLL_iff, hne]
  constructor
  · rintro ⟨-, hne', hq⟩
    refine ⟨hwf, hne', fun c hc => ?_⟩
    obtain ⟨c', hc', hz⟩ := exists_zip_perm h.pars c (by simp [hc])
    exact ⟨(h.forest_iff hwf hz).mpr (hq c' hc').1, (h.connected_iff hwf hz).mpr (hq c' hc').2⟩
  · rintro ⟨-, hne', hp⟩
    refine ⟨hwq, hne', fun c' hc' => ?_⟩
    obtain ⟨c, hc, hz⟩ := exists_zip_perm h.pars.symm c' hc'
    have := hp c (by simpa using hc)
    exact ⟨(h.forest_iff hwf hz.symm).mp this.1, (h.connected_iff hwf hz.symm).mp this.2⟩

/-! ### Typing -/

omit hwf in
/-- **The typing along an isomorphism**: `q` is well typed by a labelling exactly when `p` is by
its pullback along `f`. -/
theorem wellTyped_comp (label : Fin m → Formula) : q.WellTyped label = p.WellTyped (label ∘ f) := by
  unfold WellTyped
  rw [← h.axioms.all_eq _ fun e => axiomCheck_swap _ _, ← all_eq_of_perm h.tensors,
    ← all_eq_of_perm h.pars, ← h.cuts.all_eq _ fun e => cutCheck_swap _ _,
    List.all_map, List.all_map, List.all_map, List.all_map]
  rfl

/-- **The typing of a labelled isomorphism**: if `label'` labels each `f v` as `label` labels
the live position `v`, `q` is well typed by `label'` exactly when `p` is by `label`. -/
theorem wellTyped_eq {label : Fin n → Formula} {label' : Fin m → Formula}
    (hl : ∀ v ∈ p.live, label' (f v) = label v) : q.WellTyped label' = p.WellTyped label := by
  rw [h.wellTyped_comp label']
  exact wellTyped_congr hwf hl

/-- **The conclusions are labelled alike**, up to order. -/
theorem conclusions_label_perm {label : Fin n → Formula} {label' : Fin m → Formula}
    (hl : ∀ v ∈ p.live, label' (f v) = label v) :
    (p.conclusions.map label).Perm (q.conclusions.map label') := by
  have e : p.conclusions.map label = (p.conclusions.map f).map label' := by
    rw [List.map_map]
    exact List.map_congr_left fun v hv => (hl v (List.mem_filter.mp hv).1).symm
  rw [e]
  exact (h.conclusions_perm hwf).map _

end IsoVia

/-! ## Eligible structures, through #216's names -/

section Eligible

variable {p : ProofStructure n} {label : Fin n → Formula} {Γ : List Formula}

/-- In a well-formed structure, no two tensor or par links conclude at one position. -/
theorem principals_nodup (hwf : p.WellFormed = true) :
    ((p.tensors ++ p.pars).map (·.principal)).Nodup := by
  obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  refine List.nodup_iff_count.mpr fun a => ?_
  by_cases ha : a ∈ (p.tensors ++ p.pars).map (·.principal)
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    have hc := (counts_of_live hwf (hlk l hl).1).1
    rw [introCount_eq_sum] at hc
    rw [← sum_map_ite_eq, List.map_map]
    have e : ((fun w => if w = l.principal then 1 else 0) ∘ fun l' : BinaryLink n => l'.principal) =
        principalCount l.principal := rfl
    rw [e, List.map_append, List.sum_append]
    omega
  · rw [List.count_eq_zero.mpr ha]
    omega

theorem tensors_nodup (hwf : p.WellFormed = true) : p.tensors.Nodup := by
  have := principals_nodup hwf
  rw [List.map_append] at this
  exact List.Pairwise.of_map _ (fun _ _ h e => h (congrArg _ e)) (List.nodup_append.mp this).1

theorem pars_nodup (hwf : p.WellFormed = true) : p.pars.Nodup := by
  have := principals_nodup hwf
  rw [List.map_append] at this
  exact List.Pairwise.of_map _ (fun _ _ h e => h (congrArg _ e)) (List.nodup_append.mp this).2.1

/-- Two vertices of `⊢ Γ` with one name carry one formula. -/
theorem isVertex_unique {x : SequentVertex} {C D : Formula} (hC : IsVertex Γ x C)
    (hD : IsVertex Γ x D) : C = D := by
  obtain ⟨B, hB, hBC⟩ := hC
  obtain ⟨B', hB', hBD⟩ := hD
  rw [hB, Option.some.injEq] at hB'
  subst hB'
  rw [hBC, Option.some.injEq] at hBD
  exact hBD

variable (hwf : p.WellFormed = true) (hty : p.WellTyped label = true) (hcut : p.cuts = [])
  (hΓ : p.conclusions.map label = Γ)

include hwf hty hcut hΓ in
/-- **A tensor link concludes at a ⊗ vertex**, named by #216's names. -/
theorem isVertex_tensor {l : BinaryLink n} (hl : l ∈ p.tensors) :
    IsVertex Γ (p.nameOf l.principal) (.tensor (label l.left) (label l.right)) := by
  have hv := nameOf_isVertex hwf hcut hty hΓ
    (((wellFormed_iff p).mp hwf).2.2.1 l (List.mem_append_left _ hl)).1
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  rwa [hty.1.1.2 l hl] at hv

include hwf hty hcut hΓ in
/-- **A par link concludes at a ⅋ vertex.** -/
theorem isVertex_par {l : BinaryLink n} (hl : l ∈ p.pars) :
    IsVertex Γ (p.nameOf l.principal) (.par (label l.left) (label l.right)) := by
  have hv := nameOf_isVertex hwf hcut hty hΓ
    (((wellFormed_iff p).mp hwf).2.2.1 l (List.mem_append_right _ hl)).1
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  rwa [hty.1.2 l hl] at hv

include hwf hty hΓ in
/-- **Each ⊗ vertex of `⊢ Γ` names the conclusion of a tensor link.** -/
theorem exists_tensor_of_isVertex {x : SequentVertex} {A B : Formula}
    (hx : IsVertex Γ x (.tensor A B)) : ∃ l ∈ p.tensors, p.nameOf l.principal = x := by
  obtain ⟨v, hv, hname, hlab⟩ := exists_name?_of_isVertex hwf hty hΓ hx
  cases hi : p.introducer? v with
  | none =>
      have := isAtomic_label_of_isAtom hty (isAtom_of_introducer?_eq_none hwf hv hi)
      rw [hlab] at this
      cases this
  | some l =>
      obtain ⟨hl, hlp⟩ := introducer?_spec hi
      simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
      rcases List.mem_append.mp hl with hl | hl
      · exact ⟨l, hl, by rw [hlp]; exact nameOf_eq hname⟩
      · have := hty.1.2 l hl
        rw [hlp, hlab] at this
        cases this

include hwf hty hΓ in
/-- **Each ⅋ vertex of `⊢ Γ` names the conclusion of a par link.** -/
theorem exists_par_of_isVertex {x : SequentVertex} {A B : Formula}
    (hx : IsVertex Γ x (.par A B)) : ∃ l ∈ p.pars, p.nameOf l.principal = x := by
  obtain ⟨v, hv, hname, hlab⟩ := exists_name?_of_isVertex hwf hty hΓ hx
  cases hi : p.introducer? v with
  | none =>
      have := isAtomic_label_of_isAtom hty (isAtom_of_introducer?_eq_none hwf hv hi)
      rw [hlab] at this
      cases this
  | some l =>
      obtain ⟨hl, hlp⟩ := introducer?_spec hi
      simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
      rcases List.mem_append.mp hl with hl | hl
      · have := hty.1.1.2 l hl
        rw [hlp, hlab] at this
        cases this
      · exact ⟨l, hl, by rw [hlp]; exact nameOf_eq hname⟩

variable {q : ProofStructure m} {label' : Fin m → Formula} (hwf' : q.WellFormed = true)
  (hty' : q.WellTyped label' = true) (hcut' : q.cuts = []) (hΓ' : q.conclusions.map label' = Γ)
  {f : Fin n → Fin m} (hF : ∀ v ∈ p.live, f v ∈ q.live ∧ q.nameOf (f v) = p.nameOf v)

include hwf hty hcut hΓ hwf' hty' hcut' hΓ' hF in
/-- **Links with one name are one, along a map that keeps the names.** -/
theorem link_eq_of_names {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) {l' : BinaryLink m}
    (hl' : l' ∈ q.tensors ++ q.pars) (hn : q.nameOf l'.principal = p.nameOf l.principal) :
    l' = l.map f := by
  have lp := ((wellFormed_iff p).mp hwf).2.2.1 l hl
  have lq := ((wellFormed_iff q).mp hwf').2.2.1 l' hl'
  have eq : ∀ {w : Fin m} {v : Fin n}, w ∈ q.live → v ∈ p.live → q.nameOf w = p.nameOf v →
      w = f v := fun hw hv e => nameOf_inj hwf' hcut' hty' hw (hF _ hv).1 (e.trans (hF _ hv).2.symm)
  have prem : ∀ b : Branch, q.nameOf (l'.premise b) = p.nameOf (l.premise b) := fun b => by
    rw [nameOf_premise hwf' hcut' hty' hΓ' hl' b, nameOf_premise hwf hcut hty hΓ hl b, hn]
  obtain ⟨a, b, c⟩ := l'
  simp only [BinaryLink.map, BinaryLink.mk.injEq]
  exact ⟨eq lq.1 lp.1 hn, eq lq.2.1 lp.2.1 (prem .left), eq lq.2.2 lp.2.2 (prem .right)⟩

include hwf hty hcut hΓ hwf' hty' hcut' hΓ' hF in
/-- **A map that keeps the names keeps the labels**: `label' (f v) = label v` on live positions. -/
theorem label_eq_of_names {v : Fin n} (hv : v ∈ p.live) : label' (f v) = label v := by
  have := nameOf_isVertex hwf' hcut' hty' hΓ' (hF v hv).1
  rw [(hF v hv).2] at this
  exact isVertex_unique this (nameOf_isVertex hwf hcut hty hΓ hv)

include hwf hty hcut hΓ hwf' hty' hcut' hΓ' hF in
/-- **Two eligible structures with the same axioms' names, up to orientation and order, are
isomorphic** along any map that keeps the names of the live positions (#216). -/
theorem isoVia_of_names (hL : LinkEquiv p.axiomLinking q.axiomLinking) : IsoVia f p q := by
  have inj : ∀ u ∈ p.live, ∀ v ∈ p.live, f u = f v → u = v := fun u hu v hv e =>
    nameOf_inj hwf hcut hty hu hv ((hF u hu).2.symm.trans ((congrArg q.nameOf e).trans (hF v hv).2))
  have eqv : ∀ {w : Fin m} {v : Fin n}, w ∈ q.live → v ∈ p.live → q.nameOf w = p.nameOf v →
      w = f v := fun hw hv e => nameOf_inj hwf' hcut' hty' hw (hF _ hv).1 (e.trans (hF _ hv).2.symm)
  obtain ⟨hnd, hax, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  obtain ⟨hnd', hax', -, -, -⟩ := (wellFormed_iff q).mp hwf'
  have hpr := principals_nodup hwf
  rw [List.map_append] at hpr
  have nd : ∀ {ls : List (BinaryLink n)}, (ls.map (·.principal)).Nodup →
      (∀ l ∈ ls, l.principal ∈ p.live) → (ls.map (BinaryLink.map f)).Nodup := fun {ls} hls hlive => by
    have : ((ls.map (BinaryLink.map f)).map (·.principal)).Nodup := by
      rw [List.map_map, show ((·.principal) ∘ BinaryLink.map f) = f ∘ (·.principal) from rfl,
        ← List.map_map]
      exact nodup_map_on hls fun a ha b hb e => by
        obtain ⟨la, hla, rfl⟩ := List.mem_map.mp ha
        obtain ⟨lb, hlb, rfl⟩ := List.mem_map.mp hb
        exact inj _ (hlive la hla) _ (hlive lb hlb) e
    exact List.Pairwise.of_map _ (fun _ _ h e => h (congrArg _ e)) this
  have link : ∀ {l : BinaryLink n}, l ∈ p.tensors ++ p.pars → ∀ {l' : BinaryLink m},
      l' ∈ q.tensors ++ q.pars → q.nameOf l'.principal = p.nameOf l.principal → l' = l.map f :=
    fun hl _ hl' hn => link_eq_of_names hwf hty hcut hΓ hwf' hty' hcut' hΓ' hF hl hl' hn
  refine ⟨inj, ?_, ?_, ?_, ?_, ?_⟩
  · refine (List.perm_ext_iff_of_nodup (nodup_map_on hnd inj) hnd').mpr fun w => ⟨fun hw => ?_, fun hw => ?_⟩
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact (hF v hv).1
    · obtain ⟨v, hv, hname, -⟩ := exists_name?_of_isVertex hwf hty hΓ
        (nameOf_isVertex hwf' hcut' hty' hΓ' hw)
      exact List.mem_map.mpr ⟨v, hv, (eqv hw hv (nameOf_eq hname).symm).symm⟩
  · refine UnorientedPerm.of_ends_nodup ?_ ?_ ?_
    · have e : ((p.axioms.map (Prod.map f f)).flatMap fun e => [e.1, e.2]) = p.axiomEnds.map f := by
        simp [axiomEnds, List.flatMap_map, List.map_flatMap]
      rw [e]
      exact nodup_map_on (axiomEnds_nodup hwf) fun u hu v hv =>
        inj u (live_of_mem_axiomEnds hwf hu) v (live_of_mem_axiomEnds hwf hv)
    · intro e he
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp he
      obtain ⟨e', he', hee⟩ :=
        (UnorientedPerm.of_linkEquiv hL).mem_left (List.mem_map_of_mem (f := p.namePair) ha)
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp he'
      have lb := hax' b hb
      have la := hax a ha
      rcases hee with hee | hee
      · left
        have : b = Prod.map f f a :=
          Prod.ext (eqv lb.1 la.1 (congrArg Prod.fst hee)) (eqv lb.2 la.2 (congrArg Prod.snd hee))
        rw [← this]
        exact hb
      · right
        have : b = ((Prod.map f f a).2, (Prod.map f f a).1) :=
          Prod.ext (eqv lb.1 la.2 (congrArg Prod.fst hee)) (eqv lb.2 la.1 (congrArg Prod.snd hee))
        rw [← this]
        exact hb
    · have := (UnorientedPerm.of_linkEquiv hL).length_eq
      simp only [axiomLinking, List.length_map] at this ⊢
      omega
  · refine (List.perm_ext_iff_of_nodup (nd (List.nodup_append.mp hpr).1
      fun l hl => (hlk l (List.mem_append_left _ hl)).1) (tensors_nodup hwf')).mpr
      fun l' => ⟨fun hl' => ?_, fun hl' => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨l'', hl'', hn⟩ := exists_tensor_of_isVertex hwf' hty' hΓ'
        (isVertex_tensor hwf hty hcut hΓ hl)
      rw [← link (List.mem_append_left _ hl) (List.mem_append_left _ hl'') hn]
      exact hl''
    · obtain ⟨l, hl, hn⟩ := exists_tensor_of_isVertex hwf hty hΓ
        (isVertex_tensor hwf' hty' hcut' hΓ' hl')
      rw [link (List.mem_append_left _ hl) (List.mem_append_left _ hl') hn.symm]
      exact List.mem_map_of_mem hl
  · refine (List.perm_ext_iff_of_nodup (nd (List.nodup_append.mp hpr).2.1
      fun l hl => (hlk l (List.mem_append_right _ hl)).1) (pars_nodup hwf')).mpr
      fun l' => ⟨fun hl' => ?_, fun hl' => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hl'
      obtain ⟨l'', hl'', hn⟩ := exists_par_of_isVertex hwf' hty' hΓ'
        (isVertex_par hwf hty hcut hΓ hl)
      rw [← link (List.mem_append_right _ hl) (List.mem_append_right _ hl'') hn]
      exact hl''
    · obtain ⟨l, hl, hn⟩ := exists_par_of_isVertex hwf hty hΓ
        (isVertex_par hwf' hty' hcut' hΓ' hl')
      rw [link (List.mem_append_right _ hl) (List.mem_append_right _ hl') hn.symm]
      exact List.mem_map_of_mem hl
  · simp only [hcut, hcut', List.map_nil]
    exact .refl _

end Eligible

end ProofStructure

/-! ## The names of the structure of a linking -/

namespace ProofLikeStructure

open EtaStructure

variable {Γ : List Formula} {L : Links}

theorem length_lt_of_at? : ∀ (A : Formula) (π : List Branch) {C : Formula}, A.at? π = some C →
    π.length < A.size
  | A, [], _, _ => by have := size_pos A; simpa using this
  | .atom _, _ :: _, _, h | .negAtom _, _ :: _, _, h => by cases h
  | .tensor a b, .left :: π, _, h | .par a b, .left :: π, _, h => by
      have := length_lt_of_at? a π h
      simp only [List.length_cons, Formula.size]
      omega
  | .tensor a b, .right :: π, _, h | .par a b, .right :: π, _, h => by
      have := length_lt_of_at? b π h
      simp only [List.length_cons, Formula.size]
      omega

/-- **A vertex's position is below `o + |Δ|`.** -/
theorem vertexPos_lt_of_at? : ∀ (Δ : List Formula) (m o : Nat) (x : SequentVertex) {B C : Formula},
    m ≤ x.1 → Δ[x.1 - m]? = some B → B.at? x.2 = some C → vertexPos Δ m o x < o + total Δ
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | A :: Δ, m, o, x, B, C, hm, hB, hx => by
      by_cases hk : x.1 = m
      · rw [hk, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        have := subAt_routePos.routePos_lt_of_at? A x.2 hx
        simp only [vertexPos, hk, ↓reduceIte, total]
        omega
      · rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ] at hB
        have := vertexPos_lt_of_at? Δ (m + 1) (o + A.size) x (by omega) hB hx
        simp only [vertexPos, hk, ↓reduceIte, total]
        omega

theorem exists_mem_routes : ∀ A : Formula, ∃ π, π ∈ routes A
  | .atom _ | .negAtom _ => ⟨[], by simp [routes]⟩
  | .tensor a _ | .par a _ => by
      obtain ⟨π, hπ⟩ := exists_mem_routes a
      exact ⟨.left :: π, List.mem_append_left _ (List.mem_map_of_mem hπ)⟩

variable (hL : IsLinking Γ L)
include hL

/-- **The climb from any vertex of a formula reaches its root along the vertex's route**:
`climb_route`, for every vertex, not only the leaves. -/
theorem climb_route_of_at? : ∀ (B : Formula) (o : Nat),
    (∀ l ∈ links 0 false B o, toLink Γ l ∈ (structureOf Γ L).tensors ++ (structureOf Γ L).pars) →
      ∀ (π : List Branch) {C : Formula}, B.at? π = some C → ∀ fuel path, π.length ≤ fuel →
        (structureOf Γ L).climb fuel (pos Γ (o + routePos B π)) path =
          (structureOf Γ L).climb (fuel - π.length) (pos Γ (o + B.size - 1)) (π ++ path)
  | B, o, _, [], _, _, fuel, path, _ => by
      have := size_pos B
      simp only [routePos_nil, List.length_nil, Nat.sub_zero, List.nil_append]
      rw [show o + (B.size - 1) = o + B.size - 1 by omega]
  | .atom _, _, _, _ :: _, _, h, _, _, _ | .negAtom _, _, _, _ :: _, _, h, _, _, _ => by cases h
  | .tensor a b, o, hK, .left :: ρ, C, hπ, fuel, path, hf
  | .par a b, o, hK, .left :: ρ, C, hπ, fuel, path, hf => by
      have hKa : ∀ l ∈ links 0 false a o, toLink Γ l ∈ (structureOf Γ L).tensors ++
          (structureOf Γ L).pars := fun l hl => hK l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_left _ hl))
      have hn := hK _ (by unfold links; exact List.mem_append_right _ (List.mem_singleton_self _))
      have hpleft := ProofStructure.parent?_premise (wellFormed hL) hn .left
      simp only [node, toLink, BinaryLink.premise, Nat.zero_add] at hpleft
      simp only [List.length_cons, routePos] at hf ⊢
      have hρ : a.at? ρ = some C := hπ
      rw [climb_route_of_at? a o hKa ρ hρ fuel path (by omega),
        show fuel - ρ.length = (fuel - (ρ.length + 1)) + 1 by omega, climb_step hpleft]
      simp only [Formula.size]
      rw [show o + (a.size + b.size + 1) - 1 = o + a.size + b.size by omega]
      rfl
  | .tensor a b, o, hK, .right :: ρ, C, hπ, fuel, path, hf
  | .par a b, o, hK, .right :: ρ, C, hπ, fuel, path, hf => by
      have hsa := size_pos a
      have hKb : ∀ l ∈ links 0 false b (o + a.size), toLink Γ l ∈ (structureOf Γ L).tensors ++
          (structureOf Γ L).pars := fun l hl => hK l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_right _ hl))
      have hn := hK _ (by unfold links; exact List.mem_append_right _ (List.mem_singleton_self _))
      have hpright := ProofStructure.parent?_premise (wellFormed hL) hn .right
      simp only [node, toLink, BinaryLink.premise, Nat.zero_add] at hpright
      simp only [List.length_cons, routePos] at hf ⊢
      have hρ : b.at? ρ = some C := hπ
      rw [← Nat.add_assoc, climb_route_of_at? b _ hKb ρ hρ fuel path (by omega),
        show fuel - ρ.length = (fuel - (ρ.length + 1)) + 1 by omega,
        show o + a.size + b.size - 1 = o + a.size + b.size - 1 from rfl, climb_step hpright]
      simp only [Formula.size]
      rw [show o + (a.size + b.size + 1) - 1 = o + a.size + b.size by omega]
      rfl

/-- **The climb from a vertex of `⊢ Γ` reaches the root of its formula along its route**:
`climb_leaf`, for every vertex. -/
theorem climb_of_at? : ∀ (Δ : List Formula) (m o : Nat),
    (∀ l ∈ seqLinks Δ o, toLink Γ l ∈ (structureOf Γ L).tensors ++ (structureOf Γ L).pars) →
      (∀ r ∈ roots Δ o, (structureOf Γ L).useCount (pos Γ r) = 0) → o + total Δ ≤ total Γ →
        ∀ (x : SequentVertex) {B C : Formula}, m ≤ x.1 → Δ[x.1 - m]? = some B →
          B.at? x.2 = some C →
            (structureOf Γ L).climb (total Γ + 1) (pos Γ (vertexPos Δ m o x)) [] =
              some (pos Γ (vertexPos Δ m o (x.1, [])), x.2)
  | [], _, _, _, _, _, _, _, _, _, h, _ => by simp at h
  | A :: Δ, m, o, hK, hR, hT, x, B, C, hm, hB, hx => by
      by_cases hk : x.1 = m
      · rw [hk, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        have := length_lt_of_at? A x.2 hx
        simp only [total] at hT
        simp only [vertexPos, hk, ↓reduceIte, routePos_nil]
        rw [climb_route_of_at? hL A o (fun l hl => hK l (List.mem_append_left _ hl)) x.2 hx _ []
            (by omega),
          climb_root (parent?_root (hR _ List.mem_cons_self)), List.append_nil,
          show o + (A.size - 1) = o + A.size - 1 by omega]
      · rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ] at hB
        simp only [vertexPos, hk, ↓reduceIte]
        simp only [total] at hT
        exact climb_of_at? Δ (m + 1) (o + A.size) (fun l hl => hK l (List.mem_append_right _ hl))
          (fun r hr => hR r (List.mem_cons_of_mem _ hr)) (by omega) x (by omega) hB hx

/-- **Each vertex of `⊢ Γ` names its own position** in the structure of a linking: the position
`vertexPos Γ 0 0 x` is named `x` (#216), for every vertex, not only the leaves (`nameOf_leaf`). -/
theorem nameOf_vertexPos {x : SequentVertex} {C : Formula} (hx : IsVertex Γ x C) :
    (structureOf Γ L).nameOf (pos Γ (vertexPos Γ 0 0 x)) = x := by
  obtain ⟨B, hB, hxB⟩ := hx
  obtain ⟨ρ, hρ⟩ := exists_mem_routes B
  obtain ⟨D, hD, hDa⟩ := at?_of_mem_routes B ρ hρ
  have hy : (x.1, ρ) ∈ leafVertices Γ 0 :=
    mem_leafVertices_of Γ 0 (x.1, ρ) (Nat.zero_le _) (by simpa using hB) hD hDa
  have hc := climb_of_at? hL Γ 0 0 (fun l hl => toLink_mem hl) (fun r hr => useCount_root hr)
    (by omega) x (Nat.zero_le _) (by simpa using hB) hxB
  refine ProofStructure.nameOf_eq ?_
  unfold ProofStructure.name?
  rw [hc, Option.map_some, conclusions_eq]
  have := idxOf_roots (Γ := Γ) Γ 0 0 (by omega) (x.1, ρ) hy
  simp only [Nat.sub_zero] at this
  rw [this]

omit hL in
/-- **Each vertex's position is live** in the structure of a linking. -/
theorem vertexPos_mem_live {x : SequentVertex} {C : Formula} (hx : IsVertex Γ x C) :
    pos Γ (vertexPos Γ 0 0 x) ∈ (structureOf Γ L).live := by
  obtain ⟨B, hB, hxB⟩ := hx
  exact mem_live (by simpa using vertexPos_lt_of_at? Γ 0 0 x (Nat.zero_le _) (by simpa using hB) hxB)

end ProofLikeStructure

/-! ## The representation, as an isomorphism -/

namespace ProofStructure

variable {n : Nat}

/-- **The position of the name of `v`** in #315's structure of a linking of `⊢ Γ`: #216's name
of `v`, a vertex of `⊢ Γ`, at its post-order number (`ProofLikeStructure.vertexPos`). -/
noncomputable def namePos (p : ProofStructure n) (Γ : List Formula) (v : Fin n) :
    Fin (total Γ + 1) :=
  pos Γ (vertexPos Γ 0 0 (p.nameOf v))

variable {p : ProofStructure n} (hwf : p.WellFormed = true) {label : Fin n → Formula}
  (hty : p.WellTyped label = true) (hcut : p.cuts = []) {Γ : List Formula}
  (hΓ : p.conclusions.map label = Γ)

include hwf hty hcut hΓ in
/-- **An eligible structure is isomorphic to the structure of its linking** (#328's
`linkingOf`), along `namePos`: an isomorphism of the library's `ProofStructure`s, with the axioms
and cuts unoriented and the positions up to a bijection of the live ones; and `namePos` carries
`label` to the labels of `⊢ Γ` (`ProofLikeStructure.seqLabel`) on the live positions. -/
theorem isoVia_structureOf :
    IsoVia (p.namePos Γ) p (structureOf Γ (p.linkingOf label)) ∧
      ∀ v ∈ p.live, seqLabel Γ (p.namePos Γ v) = label v := by
  have hL := isLinking_linkingOf hwf hty hcut hΓ
  have hd := joinsDual_linkingOf hwf hty hcut hΓ
  have hF : ∀ v ∈ p.live, p.namePos Γ v ∈ (structureOf Γ (p.linkingOf label)).live ∧
      (structureOf Γ (p.linkingOf label)).nameOf (p.namePos Γ v) = p.nameOf v := fun v hv =>
    ⟨vertexPos_mem_live (nameOf_isVertex hwf hcut hty hΓ hv),
      nameOf_vertexPos hL (nameOf_isVertex hwf hcut hty hΓ hv)⟩
  have hwf' := ProofLikeStructure.wellFormed hL
  have hty' := ProofLikeStructure.wellTyped hL rfl hd
  have hΓ' := conclusions_label (L := p.linkingOf label) (Γ := Γ) rfl
  refine ⟨isoVia_of_names hwf hty hcut hΓ hwf' hty' cuts_eq hΓ' hF ?_,
    fun v hv => label_eq_of_names hwf hty hcut hΓ hwf' hty' cuts_eq hΓ' hF hv⟩
  rw [axiomLinking_structureOf hL]
  exact ⟨_, reorient_linkingOf label, .refl _⟩

include hwf hty hcut hΓ in
/-- **`CorrectMLL` transfers along the isomorphism**: #331's `correctMLL_eq`, re-derived from
`isoVia_structureOf` and `IsoVia.correctMLL_eq`. -/
theorem correctMLL_eq_of_iso :
    p.CorrectMLL = (structureOf Γ (p.linkingOf label)).CorrectMLL :=
  ((isoVia_structureOf hwf hty hcut hΓ).1.correctMLL_eq hwf).symm

include hwf hty hcut hΓ in
/-- **`CorrectMIX` transfers along the isomorphism**: #331's `correctMIX_eq_of_names` (and #328's
`correctMIX_eq`), re-derived from `isoVia_structureOf` and `IsoVia.correctMIX_eq`. -/
theorem correctMIX_eq_of_iso :
    p.CorrectMIX = (structureOf Γ (p.linkingOf label)).CorrectMIX :=
  ((isoVia_structureOf hwf hty hcut hΓ).1.correctMIX_eq hwf).symm

end ProofStructure

/-! ## Linkings up to orientation and order -/

namespace ProofLikeStructure

/-- **Linkings equal up to the orientation and the order of their pairs give isomorphic
structures**, along the identity: the same positions and the same tensor and par links, with the
axioms permuted and reoriented. No hypothesis on the linkings is needed. -/
theorem isoVia_id_of_linkEquiv {Γ : List Formula} {L L' : Links} (h : LinkEquiv L L') :
    ProofStructure.IsoVia id (structureOf Γ L) (structureOf Γ L') := by
  have hm : ∀ ls : List (BinaryLink (total Γ + 1)), ls.map (BinaryLink.map id) = ls := fun ls => by
    rw [show BinaryLink.map (id : Fin (total Γ + 1) → Fin (total Γ + 1)) = id from rfl, List.map_id]
  refine ⟨fun _ _ _ _ e => e, by rw [List.map_id]; exact .refl _, ?_, by rw [hm]; exact .refl _,
    by rw [hm]; exact .refl _, .refl _⟩
  have e : ∀ M : Links, (structureOf Γ M).axioms =
      M.map (Prod.map (fun x => pos Γ (vertexPos Γ 0 0 x)) fun x => pos Γ (vertexPos Γ 0 0 x)) :=
    fun _ => rfl
  rw [show Prod.map (id : Fin (total Γ + 1) → Fin (total Γ + 1)) id = id from rfl, List.map_id,
    e, e]
  exact (UnorientedPerm.of_linkEquiv h).map _

theorem exists_isoVia_of_linkEquiv {Γ : List Formula} {L L' : Links} (h : LinkEquiv L L') :
    ∃ f, ProofStructure.IsoVia f (structureOf Γ L) (structureOf Γ L') :=
  ⟨id, isoVia_id_of_linkEquiv h⟩

end ProofLikeStructure

end TranscendentalSyntax.MLL
