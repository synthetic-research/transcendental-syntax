import TranscendentalSyntax.ProofStructureCutNormalForm
import TranscendentalSyntax.StructureIsomorphism

/-!
# Correct structures reach a cut-free normal form

ES2022 Thm 4.19 (p. 37) reads "for an MLL+MIX proof-net `R` of normal form `S`, we have
`Ex(Φ^comp_R) = Φ^ax_S`". #343 (`ProofStructureCutNormalForm`) constructs the normal form under
a condition on the cuts, `CutAcyclic`, rather than on correctness, and left
`CorrectMIX ⇒ CutAcyclic` open. This module proves it, so the source's hypothesis is now met in
the library's reading of an MLL+MIX proof-net: a well-formed, well-typed (atomic axioms)
`CorrectMIX` structure, with cuts.

**The route: steps keep correctness.** This is the standard argument for MLL+MIX, not a printed
theorem of ES2022, which presupposes normal forms.
- **Switching graphs as multigraph forests** (`ProofStructure.correctMIX_iff_multiForest`): a
  structure is `CorrectMIX` exactly when it is well formed and the edges of every switching
  graph, read as named edges, make #325's `MultiForest` (removing one copy of any edge
  disconnects its ends), through #333's `SwitchingGraph.not_hasCycle_iff_multiForest`.
- **No vicious circle** (`ProofStructure.noViciousCircle_of_correctMIX`): an axiom and a cut on
  the same two ends are two parallel edges of every switching graph.
- **The ax/cut step keeps `CorrectMIX`**, with no typing (`ProofStructure.correctMIX_reduceAxiom`):
  in every switching graph it contracts the path `u – x – y – v` of the two axioms and the cut to
  the new axiom `u – v` (`MultiForest.contract`).
- **The ⊗/⅋ step keeps `CorrectMIX`** (`ProofStructure.correctMIX_reduceTensorPar`), given the
  typing that keeps it well formed (#343's `reduceTensorPar_wellFormed`): a cycle through the new
  cuts `a – c` and `b – d` gives a cycle of the structure for one of the two choices at the par
  link, `Q – c` or `Q – d` (`MultiForest.tensorPar`). Both steps: `CutStep.correctMIX`.
- **Normal forms** (`exists_cutFree_of_correctMIX`): with #343's termination and progress
  (`exists_cutFree_of_invariant`), a well-typed `CorrectMIX` structure reduces to a cut-free
  one that keeps the typing, the conclusions in order, and `CorrectMIX`.
- **`CorrectMIX ⇒ CutAcyclic`** (`cutAcyclic_of_correctMIX`), from #343's
  `cutAcyclic_iff_exists_cutFree`. The converse fails: Figure 29's structure is `CutAcyclic` and
  not `CorrectMIX` (`CorrectNormalFormExamples`, `Calibration`).
- **ES2022 Thm 4.19 for every well-typed `CorrectMIX` structure**
  (`executionEntries_cutElimination_of_correctMIX`), with the normal form constructed, and the
  **normal form's vehicle exists and is unique on sets of entries**
  (`normalForm_starEntries_unique_of_correctMIX`), with no confluence.

**Setting.** Sets of entries (`RawConstellation.starEntries`), for the library's ray-injective
execution under `hMGU`, as for #214's and #343's Thm 4.19. The proof-net hypothesis is read as
`WellFormed` (Def 4.1), `WellTyped` with atomic axioms, and `CorrectMIX` (the Danos–Regnier
criterion with MIX on the library's switching graphs); ES2022 Thm 4.25 identifies this with
MLL+MIX-certifiability only in the cut-free typed form proved in #336 (`ProofStructure.thm4_25`).

**Not claimed.**
- Thesis §67.10's structural equivalence `≃_S`, and Thm 4.19 counting classes: the result is on
  sets of entries.
- Confluence, and the syntactic uniqueness of normal forms.
- Anything about Figure 24 with cuts (the translation of derivations with cuts), so not that the
  translation of every MLL+MIX proof with cuts meets the hypothesis; nor Thms 6.7 and 6.12 with
  cut, thesis §70.5, or any located statement.
- A separate statement for `CorrectMLL` here: it implies `CorrectMIX`
  (`ProofStructure.correctMIX_of_correctMLL`), so its structures are covered. That the normal form
  is again `CorrectMLL` is proved in `ProofStructureCorrectMLLReduction` (#349).
-/

namespace TranscendentalSyntax.MLL

/-! ## Multigraph forests under the two cut steps -/

namespace Joined

/-- **A path along a list with one more edge** either avoids it, or reaches one end of it, crosses
it, and goes on from the other end. -/
theorem cons_cases {f : SequentVertex × SequentVertex} {R : Links} {x y : SequentVertex}
    (h : Joined (f :: R) x y) :
    Joined R x y ∨ (Joined R x f.1 ∧ Joined R f.2 y) ∨ (Joined R x f.2 ∧ Joined R f.1 y) := by
  induction h with
  | refl x => exact .inl (.refl x)
  | @fwd x y z e _ ih =>
      rcases List.mem_cons.mp e with e | e
      · subst e
        rcases ih with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact .inr (.inl ⟨.refl _, h⟩)
        · exact .inr (.inl ⟨.refl _, h⟩)
        · exact .inl h
      · rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact .inl (.fwd e h)
        · exact .inr (.inl ⟨.fwd e h, h'⟩)
        · exact .inr (.inr ⟨.fwd e h, h'⟩)
  | @bwd x y z e _ ih =>
      rcases List.mem_cons.mp e with e | e
      · subst e
        rcases ih with h | ⟨-, h⟩ | ⟨-, h⟩
        · exact .inr (.inr ⟨.refl _, h⟩)
        · exact .inl h
        · exact .inr (.inr ⟨.refl _, h⟩)
      · rcases ih with h | ⟨h, h'⟩ | ⟨h, h'⟩
        · exact .inl (.bwd e h)
        · exact .inr (.inl ⟨.bwd e h, h'⟩)
        · exact .inr (.inr ⟨.bwd e h, h'⟩)

/-- **Replacing each edge by a path**: if the ends of every edge of `E` are joined in `E'`, so
are any two vertices joined in `E`. -/
theorem of_edges {E E' : Links} (hE : ∀ f ∈ E, Joined E' f.1 f.2) {x y : SequentVertex}
    (h : Joined E x y) : Joined E' x y := by
  induction h with
  | refl x => exact .refl x
  | fwd e _ ih => exact (hE _ e).trans ih
  | bwd e _ ih => exact (hE _ e).symm.trans ih

end Joined

/-- An entry of a list with one more entry in front, after removing a member of the list. -/
theorem mem_cons_erase {α : Type} [BEq α] [LawfulBEq α] {f e g : α} {R : List α} (he : e ∈ R)
    (hg : g ∈ (f :: R).erase e) : g = f ∨ g ∈ R.erase e := by
  by_cases hfe : f = e
  · subst hfe
    rw [List.erase_cons_head] at hg
    by_cases hgf : g = f
    · exact .inl hgf
    · exact .inr ((List.mem_erase_of_ne hgf).mpr hg)
  · rw [List.erase_cons_tail (by simpa using hfe)] at hg
    exact List.mem_cons.mp hg

namespace MultiForest

/-- An edge of a multigraph forest other than a given one survives its removal. -/
theorem mem_erase {E : Links} {e g : SequentVertex × SequentVertex} (hg : g ∈ E) (hne : g ≠ e) :
    g ∈ E.erase e :=
  (List.mem_erase_of_ne hne).mpr hg

/-- **Two copies of an edge, in either direction, are a cycle.** -/
theorem not_sublist_pair {E : Links} (h : MultiForest E) {g g' : SequentVertex × SequentVertex}
    (hs : [g, g'].Sublist E) (hg : g' = g ∨ g' = (g.2, g.1)) : False := by
  have hgE : g ∈ E := hs.subset (by simp)
  have hg'E : g' ∈ E := hs.subset (by simp)
  by_cases e : g' = g
  · subst e
    have := h.nodup.sublist hs
    simp at this
  · refine h g hgE ?_
    have hm := mem_erase hg'E e
    rcases hg with rfl | rfl
    · exact absurd rfl e
    · exact Conn.single' hm

/-- **The ax/cut step on a multigraph forest**: contracting a path `u – x – y – v` to an edge
`u – v` keeps a multigraph forest. -/
theorem contract {u x y v : SequentVertex} {R : Links}
    (h : MultiForest ((u, x) :: (x, y) :: (y, v) :: R)) : MultiForest ((u, v) :: R) := by
  have hnd := h.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨-, -, h₁⟩, ⟨-, h₂⟩, h₃, -⟩ := hnd
  intro e he hc
  rcases List.mem_cons.mp he with rfl | heR
  · rw [List.erase_cons_head] at hc
    refine h (u, x) List.mem_cons_self ?_
    rw [List.erase_cons_head]
    have hR : Joined ((x, y) :: (y, v) :: R) u v :=
      Joined.mono (E := R) (fun _ hm => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)) hc
    exact (hR.trans (Conn.single' (x := v) (y := y) (by simp))).trans
      (Conn.single' (x := y) (y := x) (by simp))
  · refine h e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ heR))) ?_
    have hsub : (R.erase e).Sublist (((u, x) :: (x, y) :: (y, v) :: R).erase e) :=
      List.Sublist.erase e (((List.sublist_cons_self _ R).cons _).cons _)
    have hux : (u, x) ∈ ((u, x) :: (x, y) :: (y, v) :: R).erase e :=
      mem_erase (by simp) fun e' => h₁ (e' ▸ heR)
    have hxy : (x, y) ∈ ((u, x) :: (x, y) :: (y, v) :: R).erase e :=
      mem_erase (by simp) fun e' => h₂ (e' ▸ heR)
    have hyv : (y, v) ∈ ((u, x) :: (x, y) :: (y, v) :: R).erase e :=
      mem_erase (by simp) fun e' => h₃ (e' ▸ heR)
    refine Joined.of_edges (E := ((u, v) :: R).erase e) (fun g hg => ?_) hc
    rcases mem_cons_erase heR hg with rfl | hg
    · exact ((Conn.single hux).trans (Conn.single hxy)).trans (Conn.single hyv)
    · exact Conn.single (hsub.subset hg)

/-- **The ⊗/⅋ step on multigraph forests**: if the tensor `P` with premises `a`, `b`, cut against
the par `Q`, makes a multigraph forest with `R` whichever premise `c` or `d` of `Q` is switched,
then so do the two cuts `a – c` and `b – d` that replace them. -/
theorem tensorPar {P Q a b c d : SequentVertex} {R : Links}
    (hl : MultiForest ((P, a) :: (P, b) :: (Q, c) :: (P, Q) :: R))
    (hr : MultiForest ((P, a) :: (P, b) :: (Q, d) :: (P, Q) :: R)) :
    MultiForest ((a, c) :: (b, d) :: R) := by
  have hndl := hl.nodup
  have hndr := hr.nodup
  simp only [List.nodup_cons, List.mem_cons, not_or] at hndl hndr
  obtain ⟨⟨hPab, hPac, hPaPQ, hPaR⟩, ⟨hPbc, hPbPQ, hPbR⟩, ⟨hQcPQ, hQcR⟩, hPQR, -⟩ := hndl
  obtain ⟨⟨-, hPad, -, -⟩, ⟨hPbd, -, -⟩, ⟨hQdPQ, hQdR⟩, -, -⟩ := hndr
  -- The ends that `R` must keep apart.
  have hRl : ∀ g ∈ R, g ∈ ((P, a) :: (P, b) :: (Q, c) :: (P, Q) :: R).erase (P, a) ∧
      g ∈ ((P, a) :: (P, b) :: (Q, c) :: (P, Q) :: R).erase (P, b) := fun g hg =>
    ⟨mem_erase (by simp [hg]) fun e => hPaR (e ▸ hg),
      mem_erase (by simp [hg]) fun e => hPbR (e ▸ hg)⟩
  have hRr : ∀ g ∈ R, g ∈ ((P, a) :: (P, b) :: (Q, d) :: (P, Q) :: R).erase (P, a) ∧
      g ∈ ((P, a) :: (P, b) :: (Q, d) :: (P, Q) :: R).erase (P, b) := fun g hg =>
    ⟨mem_erase (by simp [hg]) fun e => hPaR (e ▸ hg),
      mem_erase (by simp [hg]) fun e => hPbR (e ▸ hg)⟩
  have F1 : ¬ Joined R a b := fun j => hl (P, a) (by simp) <| by
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPab))).trans ?_
    exact (j.mono fun _ hm => (hRl _ hm).1).symm
  have F2 : ¬ Joined R a c := fun j => hl (P, a) (by simp) <| by
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPaPQ))).trans ?_
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPac))).trans ?_
    exact (j.mono fun _ hm => (hRl _ hm).1).symm
  have F3 : ¬ Joined R b c := fun j => hl (P, b) (by simp) <| by
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPbPQ))).trans ?_
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPbc))).trans ?_
    exact (j.mono fun _ hm => (hRl _ hm).2).symm
  have F4 : ¬ Joined R a d := fun j => hr (P, a) (by simp) <| by
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPaPQ))).trans ?_
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPad))).trans ?_
    exact (j.mono fun _ hm => (hRr _ hm).1).symm
  have F5 : ¬ Joined R b d := fun j => hr (P, b) (by simp) <| by
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPbPQ))).trans ?_
    refine (Conn.single (mem_erase (by simp) (Ne.symm hPbd))).trans ?_
    exact (j.mono fun _ hm => (hRr _ hm).2).symm
  intro e he hc
  rcases List.mem_cons.mp he with rfl | he
  · -- the cut `a – c`
    rw [List.erase_cons_head] at hc
    rcases Joined.cons_cases hc with j | ⟨j, -⟩ | ⟨j, -⟩
    · exact F2 j
    · exact F1 j
    · exact F4 j
  rcases List.mem_cons.mp he with rfl | heR
  · -- the cut `b – d`
    have hc' : Joined ((a, c) :: R) b d := Joined.of_edges (fun g hg => by
      rcases mem_cons_erase he hg with rfl | hg
      · exact Conn.single List.mem_cons_self
      · rw [List.erase_cons_head] at hg
        exact Conn.single (List.mem_cons_of_mem _ hg)) hc
    rcases Joined.cons_cases hc' with j | ⟨j, -⟩ | ⟨j, -⟩
    · exact F5 j
    · exact F1 j.symm
    · exact F3 j
  · -- an edge of `R`
    let R' := R.erase e
    have hR' : ∀ g ∈ R', g ∈ R := fun g hg => List.mem_of_mem_erase hg
    let Hl := ((P, a) :: (P, b) :: (Q, c) :: (P, Q) :: R).erase e
    let Hr := ((P, a) :: (P, b) :: (Q, d) :: (P, Q) :: R).erase e
    have hHl : (P, a) ∈ Hl ∧ (P, b) ∈ Hl ∧ (Q, c) ∈ Hl ∧ (P, Q) ∈ Hl ∧ ∀ g ∈ R', g ∈ Hl :=
      ⟨mem_erase (by simp) fun e' => hPaR (e' ▸ heR),
        mem_erase (by simp) fun e' => hPbR (e' ▸ heR),
        mem_erase (by simp) fun e' => hQcR (e' ▸ heR),
        mem_erase (by simp) fun e' => hPQR (e' ▸ heR),
        fun g hg => (List.Sublist.erase e ((((List.sublist_cons_self _ R).cons _).cons _).cons _)).subset hg⟩
    have hHr : (P, a) ∈ Hr ∧ (P, b) ∈ Hr ∧ (Q, d) ∈ Hr ∧ (P, Q) ∈ Hr ∧ ∀ g ∈ R', g ∈ Hr :=
      ⟨mem_erase (by simp) fun e' => hPaR (e' ▸ heR),
        mem_erase (by simp) fun e' => hPbR (e' ▸ heR),
        mem_erase (by simp) fun e' => hQdR (e' ▸ heR),
        mem_erase (by simp) fun e' => hPQR (e' ▸ heR),
        fun g hg => (List.Sublist.erase e ((((List.sublist_cons_self _ R).cons _).cons _).cons _)).subset hg⟩
    have hc' : Joined ((a, c) :: (b, d) :: R') e.1 e.2 := Joined.of_edges (fun g hg => by
      rcases mem_cons_erase (List.mem_cons_of_mem _ heR) hg with rfl | hg
      · exact Conn.single List.mem_cons_self
      · rcases mem_cons_erase heR hg with rfl | hg
        · exact Conn.single (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact Conn.single (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg))) hc
    have hmemL : e ∈ (P, a) :: (P, b) :: (Q, c) :: (P, Q) :: R := by simp [heR]
    have hmemR : e ∈ (P, a) :: (P, b) :: (Q, d) :: (P, Q) :: R := by simp [heR]
    have F1' : ¬ Joined R' a b := fun j => F1 (j.mono fun _ hm => hR' _ hm)
    have F3' : ¬ Joined R' b c := fun j => F3 (j.mono fun _ hm => hR' _ hm)
    have F4' : ¬ Joined R' a d := fun j => F4 (j.mono fun _ hm => hR' _ hm)
    -- `a – P – Q – c` and `b – P – Q – d`
    have hac : Joined Hl a c :=
      ((Conn.single' hHl.1).trans (Conn.single hHl.2.2.2.1)).trans (Conn.single hHl.2.2.1)
    have hab : Joined Hl a b := (Conn.single' hHl.1).trans (Conn.single hHl.2.1)
    have hbd : Joined Hr b d :=
      ((Conn.single' hHr.2.1).trans (Conn.single hHr.2.2.2.1)).trans (Conn.single hHr.2.2.1)
    have liftL : ∀ {x y}, Joined R' x y → Joined Hl x y := fun j =>
      j.mono fun _ hm => hHl.2.2.2.2 _ hm
    -- a path crossing `a – c` once
    have claim : ∀ x y, Joined ((b, d) :: R') x a → Joined ((b, d) :: R') c y → Joined Hl x y := by
      intro x y h₁ h₂
      rcases Joined.cons_cases h₁ with j₁ | ⟨-, j⟩ | ⟨-, j⟩
      · rcases Joined.cons_cases h₂ with j₂ | ⟨j, -⟩ | ⟨-, j₂⟩
        · exact ((liftL j₁).trans hac).trans (liftL j₂)
        · exact absurd j.symm F3'
        · exact ((liftL j₁).trans hab).trans (liftL j₂)
      · exact (F4' j.symm).elim
      · exact (F1' j.symm).elim
    rcases Joined.cons_cases hc' with j | ⟨j₁, j₂⟩ | ⟨j₁, j₂⟩
    · refine hr e hmemR (Joined.of_edges (fun g hg => ?_) j)
      rcases List.mem_cons.mp hg with rfl | hg
      · exact hbd
      · exact Conn.single (hHr.2.2.2.2 _ hg)
    · exact hl e hmemL (claim _ _ j₁ j₂)
    · exact hl e hmemL (claim _ _ j₂.symm j₁.symm).symm

end MultiForest

/-! ## Switching graphs as multigraph forests -/

/-- Two permutations used by the two steps, by counting. -/
theorem perm_axiomCut {α : Type} {AX AX' T P CU CU' : List α} {a₁ a₂ c : α}
    (hA : AX.Perm (a₁ :: a₂ :: AX')) (hC : CU.Perm (c :: CU')) :
    (AX ++ T ++ P ++ CU).Perm (a₁ :: c :: a₂ :: (AX' ++ T ++ P ++ CU')) := by
  classical
  rw [List.perm_iff_count]
  intro z
  have h₁ := hA.count_eq z
  have h₂ := hC.count_eq z
  simp only [List.count_append, List.count_cons] at *
  omega

theorem perm_append_new {α : Type} {AX T P CU : List α} {a : α} :
    ((AX ++ [a]) ++ T ++ P ++ CU).Perm (a :: (AX ++ T ++ P ++ CU)) := by
  classical
  rw [List.perm_iff_count]
  intro z
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

theorem perm_tensorPar {α : Type} {AX T T' PA PB CU CU' : List α}
    {t₁ t₂ e c : α} (hT : T.Perm (t₁ :: t₂ :: T')) (hC : CU.Perm (c :: CU')) :
    (AX ++ T ++ (PA ++ e :: PB) ++ CU).Perm
      (t₁ :: t₂ :: e :: c :: (AX ++ T' ++ (PA ++ PB) ++ CU')) := by
  classical
  rw [List.perm_iff_count]
  intro z
  have h₁ := hT.count_eq z
  have h₂ := hC.count_eq z
  simp only [List.count_append, List.count_cons] at *
  omega

theorem perm_append_two {α : Type} {AX T P CU : List α} {a b : α} :
    (AX ++ T ++ P ++ (CU ++ [a, b])).Perm (a :: b :: (AX ++ T ++ P ++ CU)) := by
  classical
  rw [List.perm_iff_count]
  intro z
  simp only [List.count_append, List.count_cons, List.count_nil]
  omega

namespace ProofStructure

variable {n : Nat} {p q : ProofStructure n}

/-- The named edges of a list of position pairs. -/
abbrev named (es : List (Edge n)) : Links := es.map (Prod.map asVertex asVertex)

/-- **Correctness for MLL+MIX as multigraph forests**: well formed, and the edges of every
switching graph, read as named edges, make a multigraph forest (#325's `MultiForest`). -/
theorem correctMIX_iff_multiForest : p.CorrectMIX = true ↔
    p.WellFormed = true ∧ ∀ c : List Bool, c.length = p.pars.length →
      MultiForest (named (p.switching c).edges) := by
  rw [correctMIX_iff]
  have hinj : ∀ u ∈ (p.switching []).vertices, ∀ v ∈ (p.switching []).vertices,
      asVertex u = asVertex v → u = v := fun _ _ _ _ e => asVertex_inj e
  constructor
  · rintro ⟨hwf, h⟩
    exact ⟨hwf, fun c hc => ((p.switching c).not_hasCycle_iff_multiForest asVertex
      (switching_edgesScoped hwf c) (fun _ _ _ _ e => asVertex_inj e)).mp (h c hc)⟩
  · rintro ⟨hwf, h⟩
    exact ⟨hwf, fun c hc => ((p.switching c).not_hasCycle_iff_multiForest asVertex
      (switching_edgesScoped hwf c) (fun _ _ _ _ e => asVertex_inj e)).mpr (h c hc)⟩

theorem wellFormed_of_correctMIX (h : p.CorrectMIX = true) : p.WellFormed = true :=
  (correctMIX_iff.mp h).1

/-- **A correct structure has no vicious circle**: an axiom and a cut on the same two ends are two
parallel edges of every switching graph. -/
theorem noViciousCircle_of_correctMIX (h : p.CorrectMIX = true) : p.NoViciousCircle := by
  obtain ⟨-, hmf⟩ := correctMIX_iff_multiForest.mp h
  intro x u y hax hcut huy
  subst huy
  obtain ⟨A, hA, hAo⟩ := hasUndirectedEdge_iff.mp hax
  obtain ⟨C, hC, hCo⟩ := hasUndirectedEdge_iff.mp hcut
  refine (hmf (List.replicate p.pars.length false) List.length_replicate).not_sublist_pair
    (g := Prod.map asVertex asVertex A) (g' := Prod.map asVertex asVertex C) ?_ ?_
  · refine List.Sublist.map _ (l₁ := [A, C]) ?_
    show List.Sublist ([A] ++ [C]) (p.axioms ++ _ ++ _ ++ p.cuts)
    simp only [List.append_assoc]
    exact (List.singleton_sublist.mpr hA).append (List.singleton_sublist.mpr (by simp [hC]))
  · rcases hAo with rfl | rfl <;> rcases hCo with rfl | rfl <;> simp

/-- **The ax/cut step keeps `CorrectMIX`**, with no typing: in every switching graph it contracts
the path `u – x – y – v` of two axioms and a cut to the new axiom `u – v`. -/
theorem correctMIX_reduceAxiom {x u y v : Fin n} (hwf : p.WellFormed = true)
    (hLeft : hasUndirectedEdge p.axioms x u = true) (hRight : hasUndirectedEdge p.axioms y v = true)
    (hCut : hasUndirectedEdge p.cuts x y = true) (hCircle : u ≠ y) (h : p.CorrectMIX = true) :
    (p.reduceAxiom x u y v).CorrectMIX = true := by
  obtain ⟨-, hmf⟩ := correctMIX_iff_multiForest.mp h
  obtain ⟨r⟩ := AxiomCutRedex.exists hwf hLeft hRight hCut hCircle
  refine correctMIX_iff_multiForest.mpr
    ⟨reduceAxiom_wellFormed p x u y v hwf hLeft hRight hCut hCircle, fun c hc => ?_⟩
  have hA : p.axioms.Perm (r.e₁ :: r.e₂ :: (p.axioms.erase r.e₁).erase r.e₂) :=
    (List.perm_cons_erase r.mem₁).trans ((List.perm_cons_erase r.mem₂).cons _)
  have hC : p.cuts.Perm (r.e₃ :: p.cuts.erase r.e₃) := List.perm_cons_erase r.mem₃
  have hp := (hmf c hc).perm ((perm_axiomCut (T := p.tensors.flatMap fun l =>
    [(l.principal, l.left), (l.principal, l.right)]) (P := (p.pars.zip c).map fun (l, right) =>
      if right then (l.principal, l.right) else (l.principal, l.left)) hA hC).map _)
  simp only [List.map_cons] at hp
  have hp' := hp.reorient (E' := (asVertex u, asVertex x) :: (asVertex x, asVertex y) ::
    (asVertex y, asVertex v) :: _) (.cons ?_ (.cons ?_ (.cons ?_ (Reorient.refl _))))
  · have hq : MultiForest (named ((u, v) :: ((p.axioms.erase r.e₁).erase r.e₂ ++
        p.tensors.flatMap (fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
        (p.pars.zip c).map (fun (l, right) =>
          if right then (l.principal, l.right) else (l.principal, l.left)) ++
        p.cuts.erase r.e₃))) := MultiForest.contract hp'
    replace hq := hq.perm (perm_append_new.map _).symm
    show MultiForest (named ((p.reduceAxiom x u y v).axioms ++ _ ++ _ ++
      (p.reduceAxiom x u y v).cuts))
    rw [r.axioms_eq, r.cuts_eq]
    exact hq
  · rcases r.or₁ with h | h <;> simp [h]
  · rcases r.or₃ with h | h <;> simp [h]
  · rcases r.or₂ with h | h <;> simp [h]

/-- **The ⊗/⅋ step keeps `CorrectMIX`**, given the typing that keeps it well formed: a cycle of a
switching graph of the reduct gives one of the structure, for one of the two choices at the par
link (`MultiForest.tensorPar`). -/
theorem correctMIX_reduceTensorPar {t s : BinaryLink n} {label : Fin n → Formula}
    (hwf : p.WellFormed = true) (hty : p.WellTyped label = true) (hT : t ∈ p.tensors)
    (hP : s ∈ p.pars) (hCut : hasUndirectedEdge p.cuts t.principal s.principal = true)
    (h : p.CorrectMIX = true) : (p.reduceTensorPar t s).CorrectMIX = true := by
  obtain ⟨-, hmf⟩ := correctMIX_iff_multiForest.mp h
  refine correctMIX_iff_multiForest.mpr
    ⟨reduceTensorPar_wellFormed p t s hwf hty hT hP hCut, fun c hc => ?_⟩
  obtain ⟨C, hCm, hCo, hcuts⟩ := eraseUndirectedEdge_spec hCut
  obtain ⟨A, B, hpars, hsA⟩ := List.eq_append_cons_of_mem hP
  have herase : p.pars.erase s = A ++ B := by
    rw [hpars, List.erase_append_right _ hsA, List.erase_cons_head]
  have hcl : c.length = A.length + B.length := by
    rw [hc]
    show (p.pars.erase s).length = _
    rw [herase, List.length_append]
  let cA := c.take A.length
  let cB := c.drop A.length
  have hcA : cA.length = A.length := by simp only [cA, List.length_take]; omega
  have hcB : cB.length = B.length := by simp only [cB, List.length_drop]; omega
  let pe : BinaryLink n × Bool → Edge n := fun (l, right) =>
    if right then (l.principal, l.right) else (l.principal, l.left)
  let tg : BinaryLink n → List (Edge n) := fun l => [(l.principal, l.left), (l.principal, l.right)]
  let Rest := p.axioms ++ (p.tensors.erase t).flatMap tg ++
    ((A.zip cA).map pe ++ (B.zip cB).map pe) ++ p.cuts.erase C
  have hTp : (p.tensors.flatMap tg).Perm
      ((t.principal, t.left) :: (t.principal, t.right) :: (p.tensors.erase t).flatMap tg) :=
    (List.Perm.flatMap_right tg (List.perm_cons_erase hT)).trans (by simp [tg])
  have hCp : p.cuts.Perm (C :: p.cuts.erase C) := List.perm_cons_erase hCm
  have side : ∀ b : Bool, MultiForest (named ((t.principal, t.left) :: (t.principal, t.right) ::
      pe (s, b) :: C :: Rest)) := by
    intro b
    have hm := hmf (cA ++ b :: cB) (by rw [hpars]; simp [hcA, hcB])
    have hz : (p.pars.zip (cA ++ b :: cB)).map pe =
        (A.zip cA).map pe ++ pe (s, b) :: (B.zip cB).map pe := by
      rw [hpars, List.zip_append hcA.symm]
      simp
    have hE : (p.switching (cA ++ b :: cB)).edges = p.axioms ++ p.tensors.flatMap tg ++
        ((A.zip cA).map pe ++ pe (s, b) :: (B.zip cB).map pe) ++ p.cuts := by
      rw [← hz]
      rfl
    rw [hE] at hm
    exact hm.perm ((perm_tensorPar hTp hCp).map _)
  have hCr : Prod.map asVertex asVertex C = (asVertex t.principal, asVertex s.principal) ∨
      Prod.map asVertex asVertex C = (asVertex s.principal, asVertex t.principal) := by
    rcases hCo with rfl | rfl <;> simp
  have reo : ∀ (b : Bool) (z : Fin n), pe (s, b) = (s.principal, z) →
      MultiForest ((asVertex t.principal, asVertex t.left) ::
        (asVertex t.principal, asVertex t.right) :: (asVertex s.principal, asVertex z) ::
        (asVertex t.principal, asVertex s.principal) :: named Rest) := by
    intro b z hz
    refine (side b).reorient (.cons (.inl rfl) (.cons (.inl rfl) (.cons (.inl ?_)
      (.cons ?_ (Reorient.refl _)))))
    · show _ = Prod.map asVertex asVertex (pe (s, b))
      rw [hz]
      rfl
    · rcases hCr with e | e
      · exact .inl e.symm
      · exact .inr (by rw [e])
  have hq := MultiForest.tensorPar (reo false s.left rfl) (reo true s.right rfl)
  replace hq : MultiForest (named ((t.left, s.left) :: (t.right, s.right) :: Rest)) := hq
  replace hq := hq.perm (perm_append_two.map _).symm
  have hzq : ((p.pars.erase s).zip c).map pe = (A.zip cA).map pe ++ (B.zip cB).map pe := by
    rw [herase, ← List.take_append_drop A.length c, List.zip_append hcA.symm]
    simp [cA, cB]
  show MultiForest (named ((p.reduceTensorPar t s).axioms ++
    (p.tensors.erase t).flatMap tg ++ ((p.pars.erase s).zip c).map pe ++
    (p.reduceTensorPar t s).cuts))
  rw [hzq]
  show MultiForest (named (p.axioms ++ _ ++ _ ++
    (eraseUndirectedEdge p.cuts t.principal s.principal ++
      [(t.left, s.left), (t.right, s.right)])))
  rw [hcuts]
  exact hq

/-- **Cut steps keep `CorrectMIX`** (ES2022 Figure 21d, the library's `CutStep`), on well-typed
structures: the ⊗/⅋ step needs the typing to stay well formed, the ax/cut step does not. -/
theorem _root_.TranscendentalSyntax.MLL.CutStep.correctMIX {label : Fin n → Formula}
    (hs : CutStep p q) (hty : p.WellTyped label = true) (h : p.CorrectMIX = true) :
    q.CorrectMIX = true := by
  cases hs with
  | axiomCut x u y v hwf hLeft hRight hCut hCircle =>
      exact correctMIX_reduceAxiom hwf hLeft hRight hCut hCircle h
  | tensorPar t s hwf hTensor hPar hCut =>
      exact correctMIX_reduceTensorPar hwf hty hTensor hPar hCut h

end ProofStructure

/-! ## Correct structures normalise -/

open SourceStellar ProofStructure

variable {n : Nat}

/-- **A correct structure reduces to a correct cut-free one**: a well-typed (atomic axioms)
`CorrectMIX` structure reduces to a cut-free structure that is well formed, keeps the typing and
the conclusions in order, and is still `CorrectMIX`. `CorrectMIX` includes well-formedness. -/
theorem exists_cutFree_of_correctMIX {R : ProofStructure n} {label : Fin n → Formula}
    (hty : R.WellTyped label = true) (hC : R.CorrectMIX = true) :
    ∃ S, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.WellFormed = true ∧
      S.WellTyped label = true ∧ S.CorrectMIX = true ∧ S.conclusions = R.conclusions := by
  obtain ⟨S, hRS, hS, htyS, hCS⟩ := exists_cutFree_of_invariant
    (I := fun p => p.WellTyped label = true ∧ p.CorrectMIX = true)
    (fun _ _ ⟨ht, hc⟩ hs => ⟨hs.wellTyped ht, hs.correctMIX ht hc⟩)
    (fun _ ⟨_, hc⟩ => ⟨wellFormed_of_correctMIX hc, noViciousCircle_of_correctMIX hc⟩) ⟨hty, hC⟩
  exact ⟨S, hRS, hS, wellFormed_of_correctMIX hCS, htyS, hCS, hRS.conclusions⟩

/-- **`CorrectMIX ⇒ CutAcyclic`**, on well-typed structures: a correct structure has a cut-free
reduct, and on well-formed, well-typed structures `CutAcyclic` is exactly that
(`cutAcyclic_iff_exists_cutFree`). The converse fails (`figure29`, `Calibration`). -/
theorem cutAcyclic_of_correctMIX {R : ProofStructure n} {label : Fin n → Formula}
    (hty : R.WellTyped label = true) (hC : R.CorrectMIX = true) : R.CutAcyclic := by
  obtain ⟨S, hRS, hS, -⟩ := exists_cutFree_of_correctMIX hty hC
  exact (cutAcyclic_iff_exists_cutFree (wellFormed_of_correctMIX hC) hty).mpr ⟨S, hRS, hS⟩

section Execution

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.19, `Ex(Φ^comp_R) = Φ^ax_S`, for every well-typed `CorrectMIX` structure**,
with the normal form constructed, as sets of entries, for the library's ray-injective execution
under `hMGU`. The source's hypothesis, an MLL+MIX proof-net, is met in the library's reading:
well formed, well typed (atomic axioms) and `CorrectMIX`. The computational content of `R` is
constructed, `R` reduces to a cut-free `S` that keeps the typing, the conclusions and
`CorrectMIX`, and the entries of the execution of `R`'s content for `{±c}` are the stars of
`S`'s vehicle `+c.Φ^ax_S`. Not thesis §67.10's `≃_S`, and not counting classes. -/
theorem executionEntries_cutElimination_of_correctMIX {R : ProofStructure n}
    {label : Fin n → Formula} (hty : R.WellTyped label = true) (hC : R.CorrectMIX = true) :
    ∃ ΦR S V, R.computationalContent? = some ΦR ∧ CutStep.Reduces R S ∧ S.cuts = [] ∧
      S.WellTyped label = true ∧ S.CorrectMIX = true ∧ S.conclusions = R.conclusions ∧
      S.vehicle? = some V ∧ rayInjectiveExecutionEntries hMGU ΦR selectC = V.starEntries := by
  obtain ⟨ΦR, hΦ⟩ := Option.isSome_iff_exists.mp
    (computationalContent?_isSome_of_wellTyped (wellFormed_of_correctMIX hC) hty)
  obtain ⟨S, hRS, hS, -, htyS, hCS, hc⟩ := exists_cutFree_of_correctMIX hty hC
  obtain ⟨V, hV, e⟩ := executionEntries_cutElimination_vehicle hMGU hΦ hRS hS
  exact ⟨ΦR, S, V, hΦ, hRS, hS, htyS, hCS, hc, hV, e⟩

include hMGU in
/-- **The normal form's vehicle exists and is unique on sets of entries**, for a well-typed
`CorrectMIX` structure: some cut-free reduct has a vehicle, and every cut-free reduct has a
vehicle with the same entries. No confluence, and nothing about the syntax of the normal forms
or their class multiplicities. -/
theorem normalForm_starEntries_unique_of_correctMIX {R : ProofStructure n}
    {label : Fin n → Formula} (hty : R.WellTyped label = true) (hC : R.CorrectMIX = true) :
    ∃ S V, CutStep.Reduces R S ∧ S.cuts = [] ∧ S.vehicle? = some V ∧
      ∀ S', CutStep.Reduces R S' → S'.cuts = [] →
        ∃ V', S'.vehicle? = some V' ∧ V'.starEntries = V.starEntries := by
  obtain ⟨-, S, V, -, hRS, hS, -, -, -, hV, -⟩ :=
    executionEntries_cutElimination_of_correctMIX hMGU hty hC
  refine ⟨S, V, hRS, hS, hV, fun S' hRS' hS' => ?_⟩
  obtain ⟨V', V'', hV', hV'', e⟩ := normalForm_starEntries_unique hMGU
    (wellFormed_of_correctMIX hC) hty hRS' hRS hS' hS
  rw [hV] at hV''
  cases hV''
  exact ⟨V', hV', e⟩

end Execution

end TranscendentalSyntax.MLL
