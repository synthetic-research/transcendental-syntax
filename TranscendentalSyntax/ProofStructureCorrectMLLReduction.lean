import TranscendentalSyntax.ProofStructureCorrectReduction

/-!
# Correct MLL structures reach a correct MLL normal form

A reconstruction, not a printed theorem: ES2022 §4.2 states Thm 4.19 (p. 37) for proof-nets and
presupposes their normal forms. #346 (`ProofStructureCorrectReduction`) proves that cut steps
keep `CorrectMIX` and that a well-typed `CorrectMIX` structure reaches a cut-free normal form.
This module proves the MLL counterpart: cut steps keep `CorrectMLL`, so the normal form of a
well-typed `CorrectMLL` structure is again `CorrectMLL`.

`CorrectMLL` is read as `CorrectMIX`, a live position, and every switching graph connected
(`ProofStructure.correctMLL_iff_correctMIX`, from #240's `correctMLL_iff`); on named edges,
connectivity is `JoinedOn` (`ProofStructure.connected_iff_joinedOn`, through #333's
`SwitchingGraph.reach_iff_joined`). #346 gives the forest half, so only connectivity is new.

- **The ax/cut step keeps connectivity** (`JoinedOn.contract`): contracting the path
  `u – x – y – v` to the edge `u – v` keeps every two remaining vertices joined. Retracting `x`
  and `y` onto `u` maps a path of the structure to one of the reduct. A live position stays,
  since `u` is an end of the new axiom (`ProofStructure.correctMLL_reduceAxiom`).
- **The ⊗/⅋ step keeps connectivity** (`JoinedOn.tensorPar`): for every switching of the reduct,
  take the switching of the structure that chooses the right premise `d` of the par link, and
  retract the tensor `P` and the par `Q` onto the tensor's left premise `a`. The reduct's paths
  then only lack `a – b` and `a – d`. They are recovered because `c`, the par's left premise, is
  joined to `d` or `b` outside the new cuts: `a` is not joined to `c` there, as the reduct is a
  multigraph forest (#346's `MultiForest.tensorPar`). This needs the typing only through #346's
  forest half (`ProofStructure.correctMLL_reduceTensorPar`).
- **Both steps**: `CutStep.correctMLL`. With #343's termination and progress, a well-typed
  `CorrectMLL` structure reduces to a cut-free `CorrectMLL` one that keeps the typing and the
  conclusions (`exists_cutFree_of_correctMLL`).
- **ES2022 Thm 4.19 for every well-typed `CorrectMLL` structure, with an MLL normal form**
  (`executionEntries_cutElimination_of_correctMLL`): on sets of entries, for the library's
  ray-injective execution under `hMGU`, as #346's `executionEntries_cutElimination_of_correctMIX`.
- **The normal form sequentialises without MIX** (`exists_mixFree_derivation_normalForm_of_correctMLL`):
  with #329's and #331's MLL sequentialisation of eligible cut-free structures
  (`ProofStructure.correctMLL_iff_mixFree_derivable`), the normal form's axiom linking is that
  of a MIX-free cut-free derivation of the conclusions, up to orientation and order.

**Setting.** Sets of entries (`RawConstellation.starEntries`), for the library's ray-injective
execution under `hMGU`. The MLL proof-net hypothesis is read as `WellFormed` (Def 4.1),
`WellTyped` with atomic axioms, and `CorrectMLL` (the Danos–Regnier criterion on the library's
switching graphs: every one is a tree).

**Not claimed.**
- Thesis §67.10's structural equivalence `≃_S`, and Thm 4.19 counting classes: the result is on
  sets of entries.
- Confluence, and the syntactic uniqueness of normal forms.
- Anything about Figure 24 with cuts, so not that the translation of every MLL proof with cuts
  meets the hypothesis; nor a sequentialisation of structures with cuts.
- The converse direction: that a structure whose normal form is `CorrectMLL` is itself
  `CorrectMLL`.
-/

namespace TranscendentalSyntax.MLL

/-! ## Connected multigraphs under the two cut steps -/

/-- **Every two vertices of `V` are joined by edges of `E`**, each traversed either way. -/
def JoinedOn (V : List SequentVertex) (E : Links) : Prop :=
  ∀ x ∈ V, ∀ y ∈ V, Joined E x y

/-- **A path along a map**: if the images of the ends of every edge of `E` are joined in `E'`, so
are the images of any two vertices joined in `E`. -/
theorem Joined.map {E E' : Links} (φ : SequentVertex → SequentVertex)
    (hE : ∀ f ∈ E, Joined E' (φ f.1) (φ f.2)) {x y : SequentVertex} (h : Joined E x y) :
    Joined E' (φ x) (φ y) := by
  induction h with
  | refl x => exact .refl _
  | fwd e _ ih => exact (hE _ e).trans ih
  | bwd e _ ih => exact (hE _ e).symm.trans ih

namespace JoinedOn

/-- **Replacing each edge by a path** keeps every two vertices joined. -/
theorem of_edges {V : List SequentVertex} {E E' : Links} (hE : ∀ f ∈ E, Joined E' f.1 f.2)
    (h : JoinedOn V E) : JoinedOn V E' :=
  fun x hx y hy => Joined.of_edges hE (h x hx y hy)

/-- **A retraction onto fewer vertices**: a map fixing `V' ⊆ V` and sending the ends of every edge
of `E` to vertices joined in `E'` carries the connectivity of `V` in `E` to that of `V'` in `E'`. -/
theorem retract {V V' : List SequentVertex} {E E' : Links} (φ : SequentVertex → SequentVertex)
    (hφ : ∀ z ∈ V', φ z = z) (hsub : ∀ z ∈ V', z ∈ V)
    (hE : ∀ f ∈ E, Joined E' (φ f.1) (φ f.2)) (h : JoinedOn V E) : JoinedOn V' E' := by
  intro x hx y hy
  have := Joined.map φ hE (h x (hsub x hx) y (hsub y hy))
  rwa [hφ x hx, hφ y hy] at this

/-- **The ax/cut step keeps connectivity**, the connected analogue of `MultiForest.contract`: if
every two vertices of `V` are joined in `E`, and `E`'s edges are those of `N` and edges among
`u, x, y, v`, then removing `x` and `y` leaves every two vertices of `V'` joined in `N`, given the
new edge `u – v` in `N` and `N`'s edges on `V'`. -/
theorem contract {V V' : List SequentVertex} {E N : Links} {u x y v : SequentVertex}
    (h : JoinedOn V E) (huv : (u, v) ∈ N) (hN : ∀ f ∈ N, f.1 ∈ V' ∧ f.2 ∈ V')
    (hsub : ∀ z ∈ V', z ∈ V) (hx : x ∉ V') (hy : y ∉ V')
    (hE : ∀ f ∈ E, f ∈ N ∨ (f.1 ∈ [u, x, y, v] ∧ f.2 ∈ [u, x, y, v])) : JoinedOn V' N := by
  classical
  let φ : SequentVertex → SequentVertex := fun z => if z ∈ V' then z else u
  have hφ : ∀ z ∈ V', φ z = z := fun z hz => ite_eq_left hz
  have hend : ∀ z ∈ [u, x, y, v], Joined N u (φ z) := by
    intro z hz
    by_cases hzV : z ∈ V'
    · show Joined N u (if z ∈ V' then z else u)
      rw [ite_eq_left hzV]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      · exact .refl _
      · exact absurd hzV hx
      · exact absurd hzV hy
      · exact Conn.single huv
    · show Joined N u (if z ∈ V' then z else u)
      rw [ite_eq_right hzV]
      exact .refl _
  refine retract φ hφ hsub (fun f hf => ?_) h
  rcases hE f hf with hf | ⟨h₁, h₂⟩
  · rw [hφ _ (hN f hf).1, hφ _ (hN f hf).2]
    exact Conn.single hf
  · exact (hend _ h₁).symm.trans (hend _ h₂)

/-- **The ⊗/⅋ step keeps connectivity**, the connected analogue of `MultiForest.tensorPar`: if
every two vertices of `V` are joined in `E`, whose edges are those of `R` and edges among the
tensor `P`, the par `Q`, the tensor's premises `a`, `b` and the par's premise `d`, then removing
`P` and `Q` leaves every two vertices of `V'` joined by `R` and the new cuts `a – c`, `b – d`,
provided these make a multigraph forest on `V'`. -/
theorem tensorPar {V V' : List SequentVertex} {E R : Links} {P Q a b c d : SequentVertex}
    (h : JoinedOn V E) (hN : MultiForest ((a, c) :: (b, d) :: R))
    (hNV : ∀ f ∈ (a, c) :: (b, d) :: R, f.1 ∈ V' ∧ f.2 ∈ V')
    (hsub : ∀ z ∈ V', z ∈ V) (hP : P ∉ V') (hQ : Q ∉ V')
    (hE : ∀ f ∈ E, f ∈ R ∨ (f.1 ∈ [P, Q, a, b, d] ∧ f.2 ∈ [P, Q, a, b, d])) :
    JoinedOn V' ((a, c) :: (b, d) :: R) := by
  classical
  have ha := (hNV _ List.mem_cons_self).1
  have hc := (hNV _ List.mem_cons_self).2
  have hRV : ∀ f ∈ R, f.1 ∈ V' ∧ f.2 ∈ V' := fun f hf =>
    hNV f (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
  -- The forest half: `a` and `c` are not joined in `R`.
  have F : ¬ Joined R a c := fun j => hN (a, c) List.mem_cons_self (by
    rw [List.erase_cons_head]
    exact j.mono fun _ hm => List.mem_cons_of_mem _ hm)
  let φ : SequentVertex → SequentVertex := fun z => if z ∈ V' then z else a
  have hφ : ∀ z ∈ V', φ z = z := fun z hz => ite_eq_left hz
  have hend : ∀ z ∈ [P, Q, a, b, d], Joined ((a, b) :: (a, d) :: R) a (φ z) := by
    intro z hz
    by_cases hzV : z ∈ V'
    · show Joined _ a (if z ∈ V' then z else a)
      rw [ite_eq_left hzV]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact absurd hzV hP
      · exact absurd hzV hQ
      · exact .refl _
      · exact Conn.single List.mem_cons_self
      · exact Conn.single (List.mem_cons_of_mem _ List.mem_cons_self)
    · show Joined _ a (if z ∈ V' then z else a)
      rw [ite_eq_right hzV]
      exact .refl _
  have hE' : JoinedOn V' ((a, b) :: (a, d) :: R) := retract φ hφ hsub (fun f hf => by
    rcases hE f hf with hf | ⟨h₁, h₂⟩
    · rw [hφ _ (hRV f hf).1, hφ _ (hRV f hf).2]
      exact Conn.single (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))
    · exact (hend _ h₁).symm.trans (hend _ h₂)) h
  -- `c` is joined in `R` to `d` or to `b`.
  have key : Joined ((a, d) :: R) c a → Joined R c d := fun j => by
    rcases Joined.cons_cases j with j | ⟨j, -⟩ | ⟨j, -⟩
    · exact absurd j.symm F
    · exact absurd j.symm F
    · exact j
  have hcd : Joined R c d ∨ Joined R c b := by
    rcases Joined.cons_cases (hE' c hc a ha) with j | ⟨j, -⟩ | ⟨j, -⟩
    · exact .inl (key j)
    · exact .inl (key j)
    · rcases Joined.cons_cases j with j | ⟨j, -⟩ | ⟨j, -⟩
      · exact .inr j
      · exact absurd j.symm F
      · exact .inl j
  have hac : Joined ((a, c) :: (b, d) :: R) a c := Conn.single List.mem_cons_self
  have hbd : Joined ((a, c) :: (b, d) :: R) b d :=
    Conn.single (List.mem_cons_of_mem _ List.mem_cons_self)
  have lift : ∀ {x y}, Joined R x y → Joined ((a, c) :: (b, d) :: R) x y := fun j =>
    j.mono fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
  have hab : Joined ((a, c) :: (b, d) :: R) a b ∧ Joined ((a, c) :: (b, d) :: R) a d := by
    rcases hcd with j | j
    · exact ⟨(hac.trans (lift j)).trans hbd.symm, hac.trans (lift j)⟩
    · exact ⟨hac.trans (lift j), (hac.trans (lift j)).trans hbd⟩
  refine hE'.of_edges fun f hf => ?_
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hab.1
  rcases List.mem_cons.mp hf with rfl | hf
  · exact hab.2
  · exact lift (Conn.single hf)

end JoinedOn

/-! ## Switching graphs: connectivity on named edges -/

namespace ProofStructure

variable {n : Nat} {p q : ProofStructure n}

/-- The named edges of a well-formed structure's switching graph join its live positions. -/
theorem named_switching_live (hwf : p.WellFormed = true) (c : List Bool) :
    ∀ f ∈ named (p.switching c).edges,
      f.1 ∈ p.live.map asVertex ∧ f.2 ∈ p.live.map asVertex := by
  intro f hf
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
  have h := (List.all_eq_true.mp (switching_edgesScoped hwf c)) e he
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact ⟨List.mem_map.mpr ⟨_, h.1, rfl⟩, List.mem_map.mpr ⟨_, h.2, rfl⟩⟩

/-- **The connectivity check on named edges**: a well-formed structure's switching graph is
connected exactly when its edges, read as named edges, join any two live positions. -/
theorem connected_iff_joinedOn (hwf : p.WellFormed = true) (c : List Bool) :
    (p.switching c).connected = true ↔
      JoinedOn (p.live.map asVertex) (named (p.switching c).edges) := by
  have hsc := switching_edgesScoped hwf c
  have hinj : ∀ u ∈ (p.switching c).vertices, ∀ v ∈ (p.switching c).vertices,
      asVertex u = asVertex v → u = v := fun _ _ _ _ e => asVertex_inj e
  rw [SwitchingGraph.connected_eq_true_iff hsc]
  constructor
  · intro h x hx y hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hy
    exact ((p.switching c).reach_iff_joined asVertex hsc hinj hu hv).mp (h u hu v hv)
  · intro h u hu v hv
    exact ((p.switching c).reach_iff_joined asVertex hsc hinj hu hv).mpr
      (h _ (List.mem_map.mpr ⟨u, hu, rfl⟩) _ (List.mem_map.mpr ⟨v, hv, rfl⟩))

/-- **Correctness for MLL as correctness for MLL+MIX with connectivity**: `CorrectMIX`, a live
position, and the named edges of every switching graph joining any two live positions. -/
theorem correctMLL_iff_correctMIX : p.CorrectMLL = true ↔
    p.CorrectMIX = true ∧ p.live ≠ [] ∧ ∀ c : List Bool, c.length = p.pars.length →
      JoinedOn (p.live.map asVertex) (named (p.switching c).edges) := by
  have hmix : p.CorrectMIX = true ↔ p.WellFormed = true ∧
      ∀ c : List Bool, c.length = p.pars.length → (p.switching c).forest = true := by
    unfold CorrectMIX
    rw [Bool.and_eq_true, List.all_eq_true]
    exact and_congr_right fun _ => forall_congr' fun c => by rw [mem_allChoices]
  rw [correctMLL_iff, hmix]
  constructor
  · rintro ⟨hwf, hne, h⟩
    exact ⟨⟨hwf, fun c hc => (h c hc).1⟩, hne,
      fun c hc => (connected_iff_joinedOn hwf c).mp (h c hc).2⟩
  · rintro ⟨⟨hwf, hf⟩, hne, h⟩
    exact ⟨hwf, hne, fun c hc => ⟨hf c hc, (connected_iff_joinedOn hwf c).mpr (h c hc)⟩⟩

private theorem live_ne_nil (hwf : p.WellFormed = true) {c : List Bool} {e : Edge n}
    (he : e ∈ (p.switching c).edges) : p.live ≠ [] := by
  have h := (List.all_eq_true.mp (switching_edgesScoped hwf c)) e he
  simp only [Bool.and_eq_true, List.contains_iff_mem] at h
  exact List.ne_nil_of_mem h.1

private theorem not_mem_erase_erase {l : List (Fin n)} (hnd : l.Nodup) (x y : Fin n) :
    x ∉ (l.erase x).erase y ∧ y ∉ (l.erase x).erase y :=
  ⟨fun h => (hnd.mem_erase_iff.mp (List.mem_of_mem_erase h)).1 rfl,
    fun h => ((hnd.erase x).mem_erase_iff.mp h).1 rfl⟩

private theorem asVertex_not_mem {l : List (Fin n)} {x : Fin n} (h : x ∉ l) :
    asVertex x ∉ l.map asVertex := fun hm => by
  obtain ⟨z, hz, e⟩ := List.mem_map.mp hm
  exact h (asVertex_inj e ▸ hz)

private theorem map_erase_erase_sub (l : List (Fin n)) (x y : Fin n) :
    ∀ z ∈ ((l.erase x).erase y).map asVertex, z ∈ l.map asVertex := fun z hz => by
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
  exact List.mem_map.mpr ⟨w, List.mem_of_mem_erase (List.mem_of_mem_erase hw), rfl⟩

/-! ## The two steps keep `CorrectMLL` -/

/-- **The ax/cut step keeps `CorrectMLL`**, with no typing: #346's `correctMIX_reduceAxiom` gives
the forests, and in every switching graph contracting `u – x – y – v` to the new axiom `u – v`
keeps any two live positions joined (`JoinedOn.contract`); `u` stays live. -/
theorem correctMLL_reduceAxiom {x u y v : Fin n} (hwf : p.WellFormed = true)
    (hLeft : hasUndirectedEdge p.axioms x u = true) (hRight : hasUndirectedEdge p.axioms y v = true)
    (hCut : hasUndirectedEdge p.cuts x y = true) (hCircle : u ≠ y) (h : p.CorrectMLL = true) :
    (p.reduceAxiom x u y v).CorrectMLL = true := by
  obtain ⟨hmix, -, hcon⟩ := correctMLL_iff_correctMIX.mp h
  have hmix' := correctMIX_reduceAxiom hwf hLeft hRight hCut hCircle hmix
  have hwf' := wellFormed_of_correctMIX hmix'
  obtain ⟨r⟩ := AxiomCutRedex.exists hwf hLeft hRight hCut hCircle
  have hnd : p.live.Nodup := ((wellFormed_iff p).mp hwf).1
  have huv : ∀ c : List Bool, (u, v) ∈ ((p.reduceAxiom x u y v).switching c).edges := fun c => by
    show (u, v) ∈ (p.reduceAxiom x u y v).axioms ++ _ ++ _ ++ _
    rw [r.axioms_eq]
    simp
  refine correctMLL_iff_correctMIX.mpr ⟨hmix', live_ne_nil hwf' (huv []), fun c hc => ?_⟩
  refine JoinedOn.contract (u := asVertex u) (x := asVertex x) (y := asVertex y)
    (v := asVertex v) (hcon c hc) (List.mem_map.mpr ⟨_, huv c, rfl⟩)
    (named_switching_live hwf' c) (map_erase_erase_sub p.live x y)
    (asVertex_not_mem (not_mem_erase_erase hnd x y).1)
    (asVertex_not_mem (not_mem_erase_erase hnd x y).2) fun f hf => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
  have hcase : e ∈ ((p.reduceAxiom x u y v).switching c).edges ∨ e = r.e₁ ∨ e = r.e₂ ∨
      e = r.e₃ := by
    have he' : e ∈ p.axioms ∨ e ∈ p.tensors.flatMap (fun l =>
        [(l.principal, l.left), (l.principal, l.right)]) ∨
        e ∈ (p.pars.zip c).map (fun (l, right) =>
          if right then (l.principal, l.right) else (l.principal, l.left)) ∨ e ∈ p.cuts := by
      simpa only [switching, List.mem_append, or_assoc] using he
    have hred : ((p.reduceAxiom x u y v).switching c).edges =
        ((p.axioms.erase r.e₁).erase r.e₂ ++ [(u, v)]) ++
          p.tensors.flatMap (fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
          (p.pars.zip c).map (fun (l, right) =>
            if right then (l.principal, l.right) else (l.principal, l.left)) ++
          p.cuts.erase r.e₃ := by
      show (p.reduceAxiom x u y v).axioms ++ _ ++ _ ++ (p.reduceAxiom x u y v).cuts = _
      rw [r.axioms_eq, r.cuts_eq]
      rfl
    rw [hred]
    rcases he' with he | he | he | he
    · by_cases h₁ : e = r.e₁
      · exact .inr (.inl h₁)
      by_cases h₂ : e = r.e₂
      · exact .inr (.inr (.inl h₂))
      exact .inl (by simp [(List.mem_erase_of_ne h₂).mpr ((List.mem_erase_of_ne h₁).mpr he)])
    · exact .inl (by simp only [List.mem_append]; exact .inl (.inl (.inr he)))
    · exact .inl (by simp only [List.mem_append]; exact .inl (.inr he))
    · by_cases h₃ : e = r.e₃
      · exact .inr (.inr (.inr h₃))
      exact .inl (by simp only [List.mem_append]; exact .inr ((List.mem_erase_of_ne h₃).mpr he))
  rcases hcase with hm | rfl | rfl | rfl
  · exact .inl (List.mem_map.mpr ⟨_, hm, rfl⟩)
  · right
    rcases r.or₁ with e | e <;> simp [e]
  · right
    rcases r.or₂ with e | e <;> simp [e]
  · right
    rcases r.or₃ with e | e <;> simp [e]

/-- **The ⊗/⅋ step keeps `CorrectMLL`**, given the typing that keeps it well formed: #346's
`correctMIX_reduceTensorPar` gives the forests, and for every switching of the reduct, the
switching of the structure choosing the par link's right premise is connected, so the reduct's is
(`JoinedOn.tensorPar`); the tensor's left premise stays live. -/
theorem correctMLL_reduceTensorPar {t s : BinaryLink n} {label : Fin n → Formula}
    (hwf : p.WellFormed = true) (hty : p.WellTyped label = true) (hT : t ∈ p.tensors)
    (hP : s ∈ p.pars) (hCut : hasUndirectedEdge p.cuts t.principal s.principal = true)
    (h : p.CorrectMLL = true) : (p.reduceTensorPar t s).CorrectMLL = true := by
  obtain ⟨hmix, -, hcon⟩ := correctMLL_iff_correctMIX.mp h
  have hmix' := correctMIX_reduceTensorPar hwf hty hT hP hCut hmix
  obtain ⟨hwf', hmf'⟩ := correctMIX_iff_multiForest.mp hmix'
  have hnd : p.live.Nodup := ((wellFormed_iff p).mp hwf).1
  obtain ⟨C, hCm, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
  obtain ⟨A, B, hpars, hsA⟩ := List.eq_append_cons_of_mem hP
  have herase : p.pars.erase s = A ++ B := by
    rw [hpars, List.erase_append_right _ hsA, List.erase_cons_head]
  let pe : BinaryLink n × Bool → Edge n := fun (l, right) =>
    if right then (l.principal, l.right) else (l.principal, l.left)
  let tg : BinaryLink n → List (Edge n) := fun l => [(l.principal, l.left), (l.principal, l.right)]
  have hred : ∀ c : List Bool, ((p.reduceTensorPar t s).switching c).edges =
      p.axioms ++ (p.tensors.erase t).flatMap tg ++ ((p.pars.erase s).zip c).map pe ++
        (p.cuts.erase C ++ [(t.left, s.left), (t.right, s.right)]) := fun c => by
    show p.axioms ++ _ ++ _ ++ (eraseUndirectedEdge p.cuts t.principal s.principal ++ _) = _
    rw [hcuts]
    rfl
  have hnew : (t.left, s.left) ∈ ((p.reduceTensorPar t s).switching []).edges := by
    rw [hred]
    simp
  refine correctMLL_iff_correctMIX.mpr ⟨hmix', live_ne_nil hwf' hnew, fun c hc => ?_⟩
  have hcl : c.length = A.length + B.length := by
    rw [hc]
    show (p.pars.erase s).length = _
    rw [herase, List.length_append]
  let cA := c.take A.length
  let cB := c.drop A.length
  have hcA : cA.length = A.length := by simp only [cA, List.length_take]; omega
  have hcB : cB.length = B.length := by simp only [cB, List.length_drop]; omega
  have hz : (p.pars.zip (cA ++ true :: cB)).map pe =
      (A.zip cA).map pe ++ pe (s, true) :: (B.zip cB).map pe := by
    rw [hpars, List.zip_append hcA.symm]
    simp
  have hzq : ((p.pars.erase s).zip c).map pe = (A.zip cA).map pe ++ (B.zip cB).map pe := by
    rw [herase, ← List.take_append_drop A.length c, List.zip_append hcA.symm]
    simp [cA, cB]
  let Rest := p.axioms ++ (p.tensors.erase t).flatMap tg ++
    ((A.zip cA).map pe ++ (B.zip cB).map pe) ++ p.cuts.erase C
  have hperm : ((p.reduceTensorPar t s).switching c).edges.Perm
      ((t.left, s.left) :: (t.right, s.right) :: Rest) := by
    rw [hred, hzq]
    exact perm_append_two
  have hN : MultiForest ((asVertex t.left, asVertex s.left) ::
      (asVertex t.right, asVertex s.right) :: named Rest) := (hmf' c hc).perm (hperm.map _)
  have hJ := JoinedOn.tensorPar (P := asVertex t.principal) (Q := asVertex s.principal)
    (hcon (cA ++ true :: cB) (by rw [hpars]; simp [hcA, hcB])) hN
    (fun f hf => named_switching_live hwf' c f ((hperm.map _).mem_iff.mpr hf))
    (map_erase_erase_sub p.live t.principal s.principal)
    (asVertex_not_mem (not_mem_erase_erase hnd t.principal s.principal).1)
    (asVertex_not_mem (not_mem_erase_erase hnd t.principal s.principal).2) (fun f hf => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hf
      have he' : e ∈ p.axioms ∨ e ∈ p.tensors.flatMap tg ∨
          e ∈ (p.pars.zip (cA ++ true :: cB)).map pe ∨ e ∈ p.cuts := by
        simpa only [switching, List.mem_append, or_assoc] using he
      rw [hz] at he'
      have hcase : e ∈ Rest ∨ e ∈ [(t.principal, t.left), (t.principal, t.right),
          (s.principal, s.right), (t.principal, s.principal), (s.principal, t.principal)] := by
        rcases he' with he | he | he | he
        · exact .inl (by simp only [Rest, List.mem_append]; exact .inl (.inl (.inl he)))
        · obtain ⟨l, hl, hel⟩ := List.mem_flatMap.mp he
          by_cases hlt : l = t
          · subst hlt
            right
            simp only [tg, List.mem_cons, List.not_mem_nil, or_false] at hel
            rcases hel with rfl | rfl <;> simp
          · left
            simp only [Rest, List.mem_append]
            exact .inl (.inl (.inr (List.mem_flatMap.mpr
              ⟨l, (List.mem_erase_of_ne hlt).mpr hl, hel⟩)))
        · rcases List.mem_append.mp he with he | he
          · left
            simp only [Rest, List.mem_append]
            exact .inl (.inr (.inl he))
          rcases List.mem_cons.mp he with rfl | he
          · right
            simp [pe]
          · left
            simp only [Rest, List.mem_append]
            exact .inl (.inr (.inr he))
        · by_cases hC : e = C
          · subst hC
            right
            rcases hCo with rfl | rfl <;> simp
          · left
            simp only [Rest, List.mem_append]
            exact .inr ((List.mem_erase_of_ne hC).mpr he)
      rcases hcase with hm | hm
      · exact .inl (List.mem_map.mpr ⟨_, hm, rfl⟩)
      · right
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl <;> simp)
  exact hJ.of_edges fun f hf => Conn.single ((hperm.map _).mem_iff.mpr hf)

/-- **Cut steps keep `CorrectMLL`** (ES2022 Figure 21d, the library's `CutStep`), on well-typed
structures: the ⊗/⅋ step needs the typing to stay well formed, the ax/cut step does not. -/
theorem _root_.TranscendentalSyntax.MLL.CutStep.correctMLL {label : Fin n → Formula}
    (hs : CutStep p q) (hty : p.WellTyped label = true) (h : p.CorrectMLL = true) :
    q.CorrectMLL = true := by
  cases hs with
  | axiomCut x u y v hwf hLeft hRight hCut hCircle =>
      exact correctMLL_reduceAxiom hwf hLeft hRight hCut hCircle h
  | tensorPar t s hwf hTensor hPar hCut =>
      exact correctMLL_reduceTensorPar hwf hty hTensor hPar hCut h

end ProofStructure

/-! ## Correct MLL structures normalise to correct MLL structures -/

open SourceStellar ProofStructure

variable {n : Nat}

/-- **A correct MLL structure reduces to a correct cut-free MLL structure**: a well-typed (atomic
axioms) `CorrectMLL` structure reduces to a cut-free structure that is well formed, keeps the
typing and the conclusions in order, and is still `CorrectMLL`. -/
theorem exists_cutFree_of_correctMLL {R : ProofStructure n} {label : Fin n → Formula}
    (hty : R.WellTyped label = true) (hC : R.CorrectMLL = true) :
    ∃ S, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.WellFormed = true ∧
      S.WellTyped label = true ∧ S.CorrectMLL = true ∧ S.conclusions = R.conclusions := by
  obtain ⟨S, hRS, hS, htyS, hCS⟩ := exists_cutFree_of_invariant
    (I := fun p => p.WellTyped label = true ∧ p.CorrectMLL = true)
    (fun _ _ ⟨ht, hc⟩ hs => ⟨hs.wellTyped ht, hs.correctMLL ht hc⟩)
    (fun _ ⟨_, hc⟩ => ⟨wellFormed_of_correctMIX (correctMIX_of_correctMLL hc),
      noViciousCircle_of_correctMIX (correctMIX_of_correctMLL hc)⟩) ⟨hty, hC⟩
  exact ⟨S, hRS, hS, wellFormed_of_correctMIX (correctMIX_of_correctMLL hCS), htyS, hCS,
    hRS.conclusions⟩

/-- **The normal form of a correct MLL structure sequentialises without MIX**: for a well-typed
`CorrectMLL` structure with nonempty conclusions `Γ`, some cut-free `CorrectMLL` reduct has the
axiom linking of a MIX-free cut-free derivation of `⊢ Γ`, up to the orientation and the order of
its pairs (#329's and #331's `ProofStructure.correctMLL_iff_mixFree_derivable`). Not a
sequentialisation of the structure with its cuts. -/
theorem exists_mixFree_derivation_normalForm_of_correctMLL {R : ProofStructure n} {label : Fin n → Formula}
    {Γ : List Formula} (hty : R.WellTyped label = true) (hC : R.CorrectMLL = true)
    (hΓ : R.conclusions.map label = Γ) (hne : Γ ≠ []) :
    ∃ S, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.CorrectMLL = true ∧
      ∃ d : Derivation Γ, d.MixFree ∧ LinkEquiv d.linking (S.linkingOf label) := by
  obtain ⟨S, hRS, hS, hwfS, htyS, hCS, hc⟩ := exists_cutFree_of_correctMLL hty hC
  exact ⟨S, hRS, hS, hCS, (ProofStructure.correctMLL_iff_mixFree_derivable hwfS htyS hS
    (by rw [hc]; exact hΓ) hne).mp hCS⟩

section Execution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.19, `Ex(Φ^comp_R) = Φ^ax_S`, for every well-typed `CorrectMLL` structure,
with an MLL normal form**, as sets of entries, for the library's ray-injective execution under
`hMGU`. The source's hypothesis, an MLL proof-net, is read as well formed, well typed (atomic
axioms) and `CorrectMLL`. The computational content of `R` is constructed, `R` reduces to a
cut-free `S` that keeps the typing, the conclusions and `CorrectMLL`, and the entries of the
execution of `R`'s content for `{±c}` are the stars of `S`'s vehicle `+c.Φ^ax_S`. Not thesis
§67.10's `≃_S`, not counting classes, and no confluence. -/
theorem executionEntries_cutElimination_of_correctMLL {R : ProofStructure n}
    {label : Fin n → Formula} (hty : R.WellTyped label = true) (hC : R.CorrectMLL = true) :
    ∃ ΦR S V, R.computationalContent? = some ΦR ∧ CutStep.Reduces R S ∧ S.cuts = [] ∧
      S.WellTyped label = true ∧ S.CorrectMLL = true ∧ S.conclusions = R.conclusions ∧
      S.vehicle? = some V ∧ rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries := by
  have hwf := wellFormed_of_correctMIX (correctMIX_of_correctMLL hC)
  obtain ⟨ΦR, hΦ⟩ := Option.isSome_iff_exists.mp (computationalContent?_isSome_of_wellTyped hwf hty)
  obtain ⟨S, hRS, hS, -, htyS, hCS, hc⟩ := exists_cutFree_of_correctMLL hty hC
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU hΦ hRS hS
  exact ⟨ΦR, S, V, hΦ, hRS, hS, htyS, hCS, hc, hV, e⟩

end Execution

end TranscendentalSyntax.MLL
