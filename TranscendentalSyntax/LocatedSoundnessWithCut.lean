import TranscendentalSyntax.DependencyContraction
import TranscendentalSyntax.DerivationCorrectness
import TranscendentalSyntax.DerivationCutContext
import TranscendentalSyntax.LocatedCutElimination
import TranscendentalSyntax.SplittingTensor

/-!
# Located soundness with cut, for linking-vehicle inputs

#58's C3 programme, the corollaries #347 left open. A reconstruction (#58's evidence label 6) of
ES2022 Thm 6.7 with cut ("Let ⊢ S : Γ be an MLL+MIX proof-net and Ω a basis of interpretation. We
have Ex(Φ^ax_S ⊎ Φ^cut_S) ∈ ⟦⊢ Γ⟧_Ω"), and of the soundness half of Thm 6.12's argument ("exactly
the same as for Theorem 6.7"), **for linking-vehicle inputs, counting classes, up to
presentation**: on the library's ray-injective execution under `hMGU`, at #294's stable sites, in
#292's linear base, over #302's located bases that realise every atomic axiom (#303), with #312's
leafwise cut wiring `K_A` (`cutWiring`, motivated by ES2022 Def 4.17, not a proved translation of
it). The proof structure with one cut is given by its two premises: linkings `L₁` of `⊢ A, Γ` and
`L₂` of `⊢ A^⊥, Δ`, placed as #330 places them (`cutLeft`: `A` at `n = |Γ| + |Δ|`, `Γ` at `0, …`;
`cutRight`: `A^⊥` at `n + 1`, `Δ` at `|Γ|, …`).

**The hypothesis on the premises** (`PlacedCorrect Θ L`): `L` pairs the leaves of the placement
`Θ`, each once, joins an atom to its dual, and with every switched syntax forest makes a multigraph
forest (#325's `MultiAcyclic`). Nothing else is assumed of the premises. It holds for
- the links of every cut-free derivation at an apart placement (`Derivation.placedCorrect`), so for
  #330's inputs (`Derivation.placedCorrect_left`, `Derivation.placedCorrect_right`);
- every `CorrectMIX` linking of `⊢ A, Γ` or `⊢ A^⊥, Δ` joining dual atoms, moved to these
  placements (`placedCorrect_left_of_correctMIX`, `placedCorrect_right_of_correctMIX`, through
  #327's sequentialisation).

**(i) Finitely many classes from correctness** (`finiteClasses_cut`, `dependencyAcyclic_cut`):
for correct premises, `V₁ ⊎ K_A ⊎ V₂` has finitely many classes, so its atom/cut graph has no cycle
(#347's `finiteClasses_compose_iff`). A direct graph argument, not through #346:
- the two premises, with the cut edge between `A`'s root and `A^⊥`'s, make a forest for every
  switching (`multiForest_join`);
- the cut is taken down to the leaves one ⊗/⅋ step at a time (`cutSteps`, `MultiForest.tensorPar`:
  the forests for the par's two switchings give the forest with the two new cuts);
- a list of binary stars at distinct signed sites whose edges make a multigraph forest has an
  acyclic dependency graph (`dependencyAcyclic_of_multiForest`): contract two stars at the two
  signs of a site (`MultiForest.contract`), and reflect acyclicity back through the library's
  `Contraction` (`dependencyAcyclic_of_contract`).

**(ii) Located Thm 6.7 with cut** (`exists_correct_composition`, `exists_derivation_composition`,
`LocatedBasis.cut_execution_mem`). For correct premises, #347's composed linking `L` of `⊢ Γ, Δ`
(`ComposesThrough`) joins dual atoms and is `CorrectMIX`, it is a cut-free derivation's linking up
to orientation and order (for nonempty `Γ, Δ`), `Ex(V₁ ⊎ K_A ⊎ V₂) ≃ linkingVehicle L`, and
`Ex(V₁ ⊎ K_A ⊎ V₂) ∈ ⟦⊢ Γ, Δ⟧` over every located basis realising the atomic axioms, through
#327's soundness for `L` (`LocatedBasis.linkingVehicle_mem_of_correctMIX`). The forest and the
typing pass from the composite to `L` along the contractions (`PairReduces.multiForest`,
`PairReduces.typed`). For #330's derivation inputs, `LocatedBasis.cut_mem_of_derivations_correct`
is #330's `cut_mem_of_derivations_context_sequent` for the same constellation, without #330's
flip-closure of the basis, for nonempty `Γ, Δ`.

**What this is not.**
- Not the printed ES2022 Thms 6.7 and 6.12: the inputs are the linking vehicles of the premises
  with `K_A`, not Def 4.17's `Φ^ax_S ⊎ Φ^cut_S` coloured `±c`; the orthogonality is the library's
  located linear one, not `⊥^R`, and not thesis §70.5.
- Not sets of entries.
- Not arbitrary members of `⟦⊢ Γ, A⟧` or `⟦⊢ A^⊥, Δ⟧` (#317's counterexample stands for those):
  the premises are correct linkings.
- Not the structure level (#343's normal form against `L`), and not more than one cut.

**Not proved.** The verdict of `V₁ ⊎ K_A ⊎ V₂` against located switching tests; an empty `⊢ Γ, Δ`
in the membership statements.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-- Lists equal up to order, by counting. -/
local macro "perm_count" : tactic => `(tactic| (apply List.perm_iff_count.mpr; intro _; simp only
  [List.count_append, List.count_cons, List.count_nil]; omega))


/-! ## Multigraph forests, one edge at a time -/

section Forest

/-- **A path through one more edge** either avoids it, or reaches one of its ends and leaves from
one of its ends. -/
theorem conn_cons_split {f : SequentVertex × SequentVertex} {X : Links} {u v : SequentVertex}
    (h : Conn (fun x y => (x, y) ∈ f :: X) u v) :
    Conn (fun x y => (x, y) ∈ X) u v ∨
      ((Conn (fun x y => (x, y) ∈ X) u f.1 ∨ Conn (fun x y => (x, y) ∈ X) u f.2) ∧
        (Conn (fun x y => (x, y) ∈ X) f.1 v ∨ Conn (fun x y => (x, y) ∈ X) f.2 v)) := by
  induction h with
  | refl x => exact .inl (.refl x)
  | @fwd x y z e _ ih =>
      rcases List.mem_cons.mp e with e | e
      · subst e
        rcases ih with ih | ⟨-, ih⟩
        · exact .inr ⟨.inl (.refl _), .inr ih⟩
        · exact .inr ⟨.inl (.refl _), ih⟩
      · rcases ih with ih | ⟨h₁, h₂⟩
        · exact .inl (.fwd e ih)
        · exact .inr ⟨h₁.imp (.fwd e) (.fwd e), h₂⟩
  | @bwd x y z e _ ih =>
      rcases List.mem_cons.mp e with e | e
      · subst e
        rcases ih with ih | ⟨-, ih⟩
        · exact .inr ⟨.inr (.refl _), .inl ih⟩
        · exact .inr ⟨.inr (.refl _), ih⟩
      · rcases ih with ih | ⟨h₁, h₂⟩
        · exact .inl (.bwd e ih)
        · exact .inr ⟨h₁.imp (.bwd e) (.bwd e), h₂⟩

/-- **An edge keeps a multigraph forest exactly when its ends were not joined.** -/
theorem multiForest_cons_iff {f : SequentVertex × SequentVertex} {X : Links} :
    MultiForest (f :: X) ↔ MultiForest X ∧ ¬ Conn (fun x y => (x, y) ∈ X) f.1 f.2 := by
  constructor
  · intro h
    refine ⟨h.tail, fun hc => h f List.mem_cons_self ?_⟩
    rw [List.erase_cons_head]
    exact hc
  · rintro ⟨hX, hf⟩ e he hc
    by_cases hef : f = e
    · subst hef
      rw [List.erase_cons_head] at hc
      exact hf hc
    · rw [List.erase_cons_tail (by simpa using hef)] at hc
      have he' : e ∈ X := (List.mem_cons.mp he).resolve_left (Ne.symm hef)
      have lift : ∀ {a b}, Conn (fun x y => (x, y) ∈ X.erase e) a b →
          Conn (fun x y => (x, y) ∈ X) a b := fun h => h.mono fun _ _ => List.mem_of_mem_erase
      have he₁ : Conn (fun x y => (x, y) ∈ X) e.1 e.2 := Conn.single he'
      rcases conn_cons_split hc with hc | ⟨h₁ | h₁, h₂ | h₂⟩
      · exact hX e he' hc
      · exact hX e he' (h₁.trans h₂)
      · exact hf ((lift h₁).symm.trans (he₁.trans (lift h₂).symm))
      · exact hf ((lift h₂).trans (he₁.symm.trans (lift h₁)))
      · exact hX e he' (h₁.trans h₂)

/-- **Contracting a path `W – X – Z` to the edge `W – Z`** keeps a multigraph forest. -/
theorem MultiForest.contract {W X Z : SequentVertex} {R : Links}
    (h : MultiForest ((W, X) :: (X, Z) :: R)) : MultiForest ((W, Z) :: R) := by
  obtain ⟨h', hWX⟩ := multiForest_cons_iff.mp h
  obtain ⟨hR, -⟩ := multiForest_cons_iff.mp h'
  refine multiForest_cons_iff.mpr ⟨hR, fun hc => hWX ?_⟩
  exact (hc.mono fun _ _ h => List.mem_cons_of_mem _ h).trans (Conn.single' List.mem_cons_self)

/-- **The ⊗/⅋ step on a multigraph forest**: a tensor vertex `t` with premises `p`, `q`, a par
vertex `s` with premises `p'`, `q'`, and the cut edge `t – s`. If the graph is a forest when the
par keeps `p'` and when it keeps `q'`, then the two new cut edges `p – p'` and `q – q'`, without
`t`'s and `s`'s edges, make a forest. -/
theorem MultiForest.tensorPar {t s p q p' q' : SequentVertex} {H : Links}
    (hL : MultiForest ((t, p) :: (t, q) :: (s, p') :: (t, s) :: H))
    (hR : MultiForest ((t, p) :: (t, q) :: (s, q') :: (t, s) :: H)) :
    MultiForest ((p, p') :: (q, q') :: H) := by
  have up : ∀ {Y : Links} {a b : SequentVertex}, Conn (fun x y => (x, y) ∈ H) a b →
      (∀ f ∈ H, f ∈ Y) → Conn (fun x y => (x, y) ∈ Y) a b :=
    fun h hY => h.mono fun _ _ h => hY _ h
  obtain ⟨hL', hLp⟩ := multiForest_cons_iff.mp hL
  obtain ⟨hR', hRp⟩ := multiForest_cons_iff.mp hR
  obtain ⟨hR'', hRq⟩ := multiForest_cons_iff.mp hR'
  have hH : MultiForest H := hR''.tail.tail
  simp only at hLp hRp hRq
  have npp' : ¬ Conn (fun x y => (x, y) ∈ H) p p' := fun h =>
    hLp (.fwd (y := s) (by simp) (.fwd (y := p') (by simp) (up h.symm fun f hf => by simp [hf])))
  have npq : ¬ Conn (fun x y => (x, y) ∈ H) p q := fun h =>
    hLp (.fwd (y := q) (by simp) (up h.symm fun f hf => by simp [hf]))
  have npq' : ¬ Conn (fun x y => (x, y) ∈ H) p q' := fun h =>
    hRp (.fwd (y := s) (by simp) (.fwd (y := q') (by simp) (up h.symm fun f hf => by simp [hf])))
  have nqq' : ¬ Conn (fun x y => (x, y) ∈ H) q q' := fun h =>
    hRq (.fwd (y := s) (by simp) (.fwd (y := q') (by simp) (up h.symm fun f hf => by simp [hf])))
  refine multiForest_cons_iff.mpr ⟨multiForest_cons_iff.mpr ⟨hH, nqq'⟩, fun hc => ?_⟩
  rcases conn_cons_split hc with hc | ⟨h₁ | h₁, -⟩
  · exact npp' hc
  · exact npq h₁
  · exact npq' h₁

/-- **A multigraph forest keeps its edges' orientations free**: reversing the first edge. -/
theorem MultiForest.swap_head {f : SequentVertex × SequentVertex} {X : Links}
    (h : MultiForest (f :: X)) : MultiForest ((f.2, f.1) :: X) :=
  h.reorient (.cons (.inr rfl) (Reorient.refl X))

/-- **A part of a multigraph forest is one.** -/
theorem MultiForest.of_append_right : ∀ {E F : Links}, MultiForest (F ++ E) → MultiForest E
  | _, [], h => h
  | _, _ :: _, h => MultiForest.of_append_right h.tail

theorem MultiForest.of_append_left {E F : Links} (h : MultiForest (E ++ F)) : MultiForest E :=
  MultiForest.of_append_right (h.perm List.perm_append_comm)

end Forest

/-! ## Switchings that agree above a root -/

section Switchings

theorem treeEdges_congr {ϕ ψ : Switching} : ∀ (C : Formula) (v : SequentVertex),
    (∀ x, Ext v x → ϕ x = ψ x) → treeEdges ϕ C v = treeEdges ψ C v
  | .atom _, _, _ => rfl
  | .negAtom _, _, _ => rfl
  | .tensor A B, v, h => by
      simp only [treeEdges, treeEdges_congr A _ fun x hx => h x hx.of_child,
        treeEdges_congr B _ fun x hx => h x hx.of_child]
  | .par A B, v, h => by
      simp only [treeEdges, kept, h v (Ext.refl v), treeEdges_congr A _ fun x hx => h x hx.of_child,
        treeEdges_congr B _ fun x hx => h x hx.of_child]

theorem placedEdges_congr {ϕ ψ : Switching} : ∀ (Θ : Placement),
    (∀ c ∈ Θ, ∀ x, Ext c.2 x → ϕ x = ψ x) → placedEdges ϕ Θ = placedEdges ψ Θ
  | [], _ => rfl
  | c :: Θ, h => by
      have ih := placedEdges_congr Θ fun d hd => h d (List.mem_cons_of_mem _ hd)
      simp only [placedEdges, List.flatMap_cons] at ih ⊢
      rw [treeEdges_congr c.1 c.2 (h c List.mem_cons_self), ih]

/-- **The switching `ϕ` with the par at `w` keeping the branch `b`.** -/
def setSwitch (ϕ : Switching) (w : SequentVertex) (b : Bool) : Switching :=
  fun x => if x = w then b else ϕ x

theorem setSwitch_agree {ϕ : Switching} {w v : SequentVertex} {b : Bool} (h : ¬ Ext v w) :
    ∀ x, Ext v x → setSwitch ϕ w b x = ϕ x := fun x hx => by
  unfold setSwitch
  have hxw : x ≠ w := fun e => h (e ▸ hx)
  simp [hxw]

end Switchings

/-! ## Cutting a formula against its dual, down to the leaves -/

section CutSteps

/-- **The leaf cut edges** of `A` at `w` against `A^⊥` at `w'`: one edge `w·π – w'·π` for each
leaf route `π` of `A`. -/
def leafCutEdges (A : Formula) (w w' : SequentVertex) : Links :=
  (routes A).map fun π => ((w.1, w.2 ++ π), (w'.1, w'.2 ++ π))

theorem leafCutEdges_atomic {A : Formula} (h : routes A = [[]]) (w w' : SequentVertex) :
    leafCutEdges A w w' = [(w, w')] := by
  simp [leafCutEdges, h]

theorem leafCutEdges_split {A B C : Formula} (h : routes A = (routes B).map (.left :: ·) ++
    (routes C).map (.right :: ·)) (w w' : SequentVertex) :
    leafCutEdges A w w' = leafCutEdges B (child w .left) (child w' .left) ++
      leafCutEdges C (child w .right) (child w' .right) := by
  simp [leafCutEdges, h, child, List.map_map, Function.comp_def]

theorem placedEdges_cons (ϕ : Switching) (c : Formula × SequentVertex) (Θ : Placement) :
    placedEdges ϕ (c :: Θ) = treeEdges ϕ c.1 c.2 ++ placedEdges ϕ Θ := by
  simp [placedEdges]

private theorem not_ext_of_apart {u v : SequentVertex} (h : MLL.Apart (Below u) (Below v)) :
    ¬ Ext u v := fun hx => Ext.apart h hx (Ext.refl v)

/-- **The cut on `A` at `w` against `A^⊥` at `w'`, taken down to the leaves**: if the cut edge
`w – w'`, the edges `E` and every switched syntax forest of a placement with `A` at `w` and `A^⊥` at
`w'` make a multigraph forest, then so do the leaf cut edges, `E` and the switched forests of the
rest of the placement. One ⊗/⅋ step at a time (`MultiForest.tensorPar`), the par's two
switchings giving the two hypotheses. -/
theorem cutSteps : ∀ (A : Formula) (w w' : SequentVertex) (Θ : Placement) (E : Links),
    PlacedApart ((A, w) :: (A.dual, w') :: Θ) →
    (∀ ϕ : Switching,
      MultiForest ((w, w') :: (E ++ placedEdges ϕ ((A, w) :: (A.dual, w') :: Θ)))) →
    ∀ ϕ : Switching, MultiForest (leafCutEdges A w w' ++ (E ++ placedEdges ϕ Θ))
  | .atom i, w, w', Θ, E, _, h, ϕ => by
      rw [leafCutEdges_atomic rfl]
      simpa [placedEdges, treeEdges, Formula.dual] using h ϕ
  | .negAtom i, w, w', Θ, E, _, h, ϕ => by
      rw [leafCutEdges_atomic rfl]
      simpa [placedEdges, treeEdges, Formula.dual] using h ϕ
  | .tensor B C, w, w', Θ, E, hap, h, ϕ => by
      have hww' : MLL.Apart (Below w) (Below w') := hap.head _ List.mem_cons_self
      have hΘ : ∀ c ∈ Θ, ¬ Ext c.2 w' := fun c hc hcw =>
        Ext.apart (hap.tail.head c hc) (Ext.refl w') hcw
      have hapn : PlacedApart ((B, child w .left) :: (B.dual, child w' .left) ::
          (C, child w .right) :: (C.dual, child w' .right) :: Θ) := by
        have h1 := hap.children (A := B) (B := C)
        have h2 : PlacedApart (((B.tensor C).dual, w') :: (B, child w .left) ::
            (C, child w .right) :: Θ) := PlacedApart.perm (by perm_count) h1
        exact PlacedApart.perm (by perm_count) (h2.children (A := B.dual) (B := C.dual))
      have side : ∀ (ψ : Switching) (bb : Bool), MultiForest ((w, child w .left) ::
          (w, child w .right) :: (w', child w' (kept (setSwitch ψ w' bb) w')) :: (w, w') ::
          (E ++ treeEdges ψ B (child w .left) ++ treeEdges ψ C (child w .right) ++
            treeEdges ψ B.dual (child w' .left) ++ treeEdges ψ C.dual (child w' .right) ++
            placedEdges ψ Θ)) := by
        intro ψ bb
        have hx := h (setSwitch ψ w' bb)
        have e1 : treeEdges (setSwitch ψ w' bb) B (child w .left) = treeEdges ψ B (child w .left) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => not_ext_of_apart hww' h.of_child)
        have e2 : treeEdges (setSwitch ψ w' bb) C (child w .right) =
            treeEdges ψ C (child w .right) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => not_ext_of_apart hww' h.of_child)
        have e3 : treeEdges (setSwitch ψ w' bb) B.dual (child w' .left) =
            treeEdges ψ B.dual (child w' .left) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => Ext.ne_of_child h rfl)
        have e4 : treeEdges (setSwitch ψ w' bb) C.dual (child w' .right) =
            treeEdges ψ C.dual (child w' .right) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => Ext.ne_of_child h rfl)
        have e5 : placedEdges (setSwitch ψ w' bb) Θ = placedEdges ψ Θ :=
          placedEdges_congr Θ fun c hc => setSwitch_agree (hΘ c hc)
        simp only [placedEdges_cons, Formula.dual, treeEdges, e1, e2, e3, e4, e5] at hx
        exact hx.perm (by perm_count)
      have key : ∀ ψ : Switching, MultiForest ((child w .left, child w' .left) ::
          ((child w .right, child w' .right) :: E ++ placedEdges ψ ((B, child w .left) ::
            (B.dual, child w' .left) :: (C, child w .right) :: (C.dual, child w' .right) ::
              Θ))) := by
        intro ψ
        have sL := side ψ false
        have sR := side ψ true
        simp only [kept, setSwitch, ite_true, Bool.false_eq_true, ite_false] at sL sR
        rw [placedEdges_cons, placedEdges_cons, placedEdges_cons, placedEdges_cons]
        exact (MultiForest.tensorPar sL sR).perm (by perm_count)
      have hB := cutSteps B _ _ _ _ hapn key
      have hC := cutSteps C (child w .right) (child w' .right) Θ
        (leafCutEdges B (child w .left) (child w' .left) ++ E) hapn.tail.tail
        (fun ψ => (hB ψ).perm (by perm_count)) ϕ
      rw [leafCutEdges_split (A := B.tensor C) rfl]
      exact hC.perm (by perm_count)
  | .par B C, w, w', Θ, E, hap, h, ϕ => by
      have hww' : MLL.Apart (Below w) (Below w') := hap.head _ List.mem_cons_self
      have hΘ : ∀ c ∈ Θ, ¬ Ext c.2 w := fun c hc hcw =>
        Ext.apart (hap.head c (List.mem_cons_of_mem _ hc)) (Ext.refl w) hcw
      have hapn : PlacedApart ((B, child w .left) :: (B.dual, child w' .left) ::
          (C, child w .right) :: (C.dual, child w' .right) :: Θ) := by
        have h1 := hap.children (A := B) (B := C)
        have h2 : PlacedApart (((B.par C).dual, w') :: (B, child w .left) ::
            (C, child w .right) :: Θ) := PlacedApart.perm (by perm_count) h1
        exact PlacedApart.perm (by perm_count) (h2.children (A := B.dual) (B := C.dual))
      have side : ∀ (ψ : Switching) (bb : Bool), MultiForest ((w', child w' .left) ::
          (w', child w' .right) :: (w, child w (kept (setSwitch ψ w bb) w)) :: (w', w) ::
          (E ++ treeEdges ψ B (child w .left) ++ treeEdges ψ C (child w .right) ++
            treeEdges ψ B.dual (child w' .left) ++ treeEdges ψ C.dual (child w' .right) ++
            placedEdges ψ Θ)) := by
        intro ψ bb
        have hx := (h (setSwitch ψ w bb)).swap_head
        have e1 : treeEdges (setSwitch ψ w bb) B (child w .left) = treeEdges ψ B (child w .left) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => Ext.ne_of_child h rfl)
        have e2 : treeEdges (setSwitch ψ w bb) C (child w .right) =
            treeEdges ψ C (child w .right) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => Ext.ne_of_child h rfl)
        have e3 : treeEdges (setSwitch ψ w bb) B.dual (child w' .left) =
            treeEdges ψ B.dual (child w' .left) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => Ext.apart hww' (Ext.refl w) h.of_child)
        have e4 : treeEdges (setSwitch ψ w bb) C.dual (child w' .right) =
            treeEdges ψ C.dual (child w' .right) :=
          treeEdges_congr _ _ (setSwitch_agree fun h => Ext.apart hww' (Ext.refl w) h.of_child)
        have e5 : placedEdges (setSwitch ψ w bb) Θ = placedEdges ψ Θ :=
          placedEdges_congr Θ fun c hc => setSwitch_agree (hΘ c hc)
        simp only [placedEdges_cons, Formula.dual, treeEdges, e1, e2, e3, e4, e5] at hx
        exact hx.perm (by perm_count)
      have key : ∀ ψ : Switching, MultiForest ((child w .left, child w' .left) ::
          ((child w .right, child w' .right) :: E ++ placedEdges ψ ((B, child w .left) ::
            (B.dual, child w' .left) :: (C, child w .right) :: (C.dual, child w' .right) ::
              Θ))) := by
        intro ψ
        have sL := side ψ false
        have sR := side ψ true
        simp only [kept, setSwitch, ite_true, Bool.false_eq_true, ite_false] at sL sR
        have k := (MultiForest.tensorPar sL sR).swap_head
        have k' := (k.perm (List.Perm.swap _ _ _)).swap_head
        rw [placedEdges_cons, placedEdges_cons, placedEdges_cons, placedEdges_cons]
        exact k'.perm (by perm_count)
      have hB := cutSteps B _ _ _ _ hapn key
      have hC := cutSteps C (child w .right) (child w' .right) Θ
        (leafCutEdges B (child w .left) (child w' .left) ++ E) hapn.tail.tail
        (fun ψ => (hB ψ).perm (by perm_count)) ϕ
      rw [leafCutEdges_split (A := B.par C) rfl]
      exact hC.perm (by perm_count)

end CutSteps

/-! ## Two acyclic premises and their cut -/

section Join

/-- **The vertices of a linking and a switched forest lie above the placement**, for a linking of
its leaves. -/
theorem touches_placed {L : Links} {Θ : Placement}
    (he : ∀ x ∈ linkEnds L, x ∈ placedLeaves Θ) (ϕ : Switching) {x : SequentVertex}
    (h : Touches (L ++ placedEdges ϕ Θ) x) : ∃ c ∈ Θ, Ext c.2 x := by
  obtain ⟨f, hf, hx⟩ := h
  rcases List.mem_append.mp hf with hf | hf
  · have hmem : x ∈ linkEnds L :=
      List.mem_flatMap.mpr ⟨f, hf, by rcases hx with rfl | rfl <;> simp⟩
    obtain ⟨c, hc, π, -, rfl⟩ := mem_placedLeaves.mp (he x hmem)
    exact ⟨c, hc, π, rfl⟩
  · obtain ⟨c, hc, hf⟩ := mem_placedEdges.mp hf
    have := ext_of_mem_treeEdges ϕ c.1 c.2 hf
    refine ⟨c, hc, ?_⟩
    rcases hx with rfl | rfl
    · exact this.1
    · exact this.2

/-- **Two acyclic premises at apart placements, joined by one edge**, make a multigraph forest:
the two forests share no vertex, and the edge joins them. -/
theorem multiForest_join {L₁ L₂ : Links} {Θ₁ Θ₂ : Placement} {w w' : SequentVertex}
    (hap : PlacedApart (Θ₁ ++ Θ₂)) (hw : ∃ c ∈ Θ₁, Ext c.2 w) (hw' : ∃ c ∈ Θ₂, Ext c.2 w')
    (he₁ : ∀ x ∈ linkEnds L₁, x ∈ placedLeaves Θ₁) (he₂ : ∀ x ∈ linkEnds L₂, x ∈ placedLeaves Θ₂)
    (h₁ : MultiAcyclic Θ₁ L₁) (h₂ : MultiAcyclic Θ₂ L₂) (ϕ : Switching) :
    MultiForest ((w, w') :: ((L₁ ++ placedEdges ϕ Θ₁) ++ (L₂ ++ placedEdges ϕ Θ₂))) := by
  have cross := (List.pairwise_append.mp hap).2.2
  have disj : ∀ x, (∃ c ∈ Θ₁, Ext c.2 x) → (∃ c ∈ Θ₂, Ext c.2 x) → False :=
    fun x ⟨c, hc, h⟩ ⟨d, hd, h'⟩ => Ext.apart (cross c hc d hd) h h'
  have hP : ∀ x y, (x, y) ∈ (L₁ ++ placedEdges ϕ Θ₁) ++ (L₂ ++ placedEdges ϕ Θ₂) →
      ((∃ c ∈ Θ₁, Ext c.2 x) ↔ (∃ c ∈ Θ₁, Ext c.2 y)) := fun x y hxy => by
    rcases List.mem_append.mp hxy with h | h
    · have hx := touches_placed he₁ ϕ ⟨_, h, .inl rfl⟩
      have hy := touches_placed he₁ ϕ ⟨_, h, .inr rfl⟩
      exact ⟨fun _ => hy, fun _ => hx⟩
    · have hx := touches_placed he₂ ϕ ⟨_, h, .inl rfl⟩
      have hy := touches_placed he₂ ϕ ⟨_, h, .inr rfl⟩
      exact ⟨fun h => (disj _ h hx).elim, fun h => (disj _ h hy).elim⟩
  refine multiForest_cons_iff.mpr ⟨(h₁ ϕ).append (h₂ ϕ) (z := w) fun x hx hx' =>
    (disj x (touches_placed he₁ ϕ hx) (touches_placed he₂ ϕ hx')).elim, fun hc => ?_⟩
  exact disj _ (hc.invariant hP hw) hw'

theorem placedEdges_append (ϕ : Switching) (Θ Θ' : Placement) :
    placedEdges ϕ (Θ ++ Θ') = placedEdges ϕ Θ ++ placedEdges ϕ Θ' :=
  List.flatMap_append

/-- **The cut of two acyclic premises, taken down to the leaves.** For linkings `L₁` of the
leaves of `A` at `w` and of `Θ_Γ`, and `L₂` of those of `A^⊥` at `w'` and of `Θ_Δ`, acyclic as
multigraphs at these placements (`MultiAcyclic`), all addresses apart: for every switching, `L₁`,
the leaf cut edges of `A`, `L₂` and the switched forest of `Θ_Γ, Θ_Δ` make a multigraph forest. -/
theorem multiForest_leafCut {A : Formula} {w w' : SequentVertex} {ΘΓ ΘΔ : Placement}
    {L₁ L₂ : Links} (hap : PlacedApart ((A, w) :: (A.dual, w') :: (ΘΓ ++ ΘΔ)))
    (he₁ : ∀ x ∈ linkEnds L₁, x ∈ placedLeaves ((A, w) :: ΘΓ))
    (he₂ : ∀ x ∈ linkEnds L₂, x ∈ placedLeaves ((A.dual, w') :: ΘΔ))
    (h₁ : MultiAcyclic ((A, w) :: ΘΓ) L₁) (h₂ : MultiAcyclic ((A.dual, w') :: ΘΔ) L₂)
    (ϕ : Switching) :
    MultiForest (L₁ ++ leafCutEdges A w w' ++ L₂ ++ placedEdges ϕ (ΘΓ ++ ΘΔ)) := by
  have hap' : PlacedApart (((A, w) :: ΘΓ) ++ ((A.dual, w') :: ΘΔ)) :=
    PlacedApart.perm (by perm_count) hap
  have h := cutSteps A w w' (ΘΓ ++ ΘΔ) (L₁ ++ L₂) hap (fun ψ => by
    have j := multiForest_join hap' ⟨_, List.mem_cons_self, Ext.refl w⟩
      ⟨_, List.mem_cons_self, Ext.refl w'⟩ he₁ he₂ h₁ h₂ ψ
    rw [placedEdges_cons, placedEdges_cons] at j
    rw [placedEdges_cons, placedEdges_cons, placedEdges_append]
    exact j.perm (by perm_count)) ϕ
  exact h.perm (by perm_count)

end Join

/-! ## A forest of binary stars has an acyclic dependency graph -/

section Reflect

private theorem hasSelected_stableRay' {A : Bool → Nat → Prop} {p : Bool} {ℓ : StableSite} :
    HasSelectedColour A (stableRay p ℓ) ↔ A p ℓ.colour :=
  ⟨fun h => h.elim id fun ⟨_, h⟩ => h.elim, Or.inl⟩

private theorem getElem?_inj' {l : List SignedSite} (h : l.Nodup) {p q : Nat} {x : SignedSite}
    (hp : l[p]? = some x) (hq : l[q]? = some x) : p = q := by
  obtain ⟨hp', -⟩ := List.getElem?_eq_some_iff.mp hp
  exact h.eq_of_getElem?_eq hp' (hp.trans hq.symm)

/-- **The colour of one site**, as a selection. -/
def siteColour (x : SignedSite) : Bool → Nat → Prop := fun _ c => c = x.2.colour

/-- **The references after contracting the first two stars into one.** -/
def contractRef : Nat × Nat → Nat × Nat
  | (0, t) => (0, t)
  | (1, t) => (0, t)
  | (i + 2, t) => (i + 1, t)

variable {w x z : SignedSite} {rest : List (SignedSite × SignedSite)}

theorem getElem?_contract {i t : Nat} (h₁ : 2 * i + t ≠ 1) (h₂ : 2 * i + t ≠ 2) (ht : t < 2) :
    (pairEnds ((w, z) :: rest))[2 * (contractRef (i, t)).1 + (contractRef (i, t)).2]? =
      (pairEnds ((w, x) :: (siteOpposite x, z) :: rest))[2 * i + t]? := by
  rcases i with _ | _ | i
  · obtain rfl : t = 0 := by omega
    rfl
  · obtain rfl : t = 1 := by omega
    rfl
  · simp only [contractRef]
    rw [show 2 * (i + 1) + t = 2 * i + t + 1 + 1 by omega,
      show 2 * (i + 1 + 1) + t = 2 * i + t + 1 + 1 + 1 + 1 by omega]
    simp [pairEnds]

variable (hnd : (pairEnds ((w, x) :: (siteOpposite x, z) :: rest)).Nodup)
include hnd

/-- **The rays at the site of `x`** are at the positions `1` and `2`. -/
theorem site_iff_position {p : Nat} {y : SignedSite}
    (hy : (pairEnds ((w, x) :: (siteOpposite x, z) :: rest))[p]? = some y) :
    y.2 = x.2 ↔ p = 1 ∨ p = 2 := by
  constructor
  · intro e
    rcases eq_or_eq_siteOpposite e with rfl | rfl
    · exact .inl (getElem?_inj' hnd hy rfl)
    · exact .inr (getElem?_inj' hnd hy rfl)
  · rintro (rfl | rfl)
    · cases hy; rfl
    · cases hy; rfl

/-- **A ray with the colour of `x`'s site** is at `(0, 1)` or `(1, 0)`. -/
theorem internal_ref {a : Nat × Nat} {v : Term signature}
    (ha : (ofPairs ((w, x) :: (siteOpposite x, z) :: rest)).rayRef a.1 a.2 = some v)
    (hv : HasSelectedColour (siteColour x) v) : a = (0, 1) ∨ a = (1, 0) := by
  obtain ⟨ht, y, hy, rfl⟩ := rayRef_ofPairs_lt ha
  have e : y.2 = x.2 := StableSite.colour_injective (hasSelected_stableRay'.mp hv)
  obtain ⟨i, t⟩ := a
  rcases (site_iff_position hnd hy).mp e with h | h
  · left; simp only at h ht; exact Prod.ext (by omega) (by omega)
  · right; simp only at h ht; exact Prod.ext (by omega) (by omega)

/-- **An external ray keeps its value after the contraction.** -/
theorem rayRef_contract {a : Nat × Nat} {v : Term signature}
    (ha : (ofPairs ((w, x) :: (siteOpposite x, z) :: rest)).rayRef a.1 a.2 = some v)
    (hv : ¬ HasSelectedColour (siteColour x) v) :
    (ofPairs ((w, z) :: rest)).rayRef (contractRef a).1 (contractRef a).2 = some v := by
  obtain ⟨ht, y, hy, rfl⟩ := rayRef_ofPairs_lt ha
  have e : y.2 ≠ x.2 := fun e => hv (hasSelected_stableRay'.mpr (congrArg StableSite.colour e))
  obtain ⟨i, t⟩ := a
  have hp := mt (site_iff_position hnd hy).mpr e
  simp only at hp ht hy ⊢
  have hct : (contractRef (i, t)).2 = t := by rcases i with _ | _ | i <;> rfl
  rw [rayRef_ofPairs, getElem?_contract (by omega) (by omega) ht, hy]
  simp only [hct, ht, ↓reduceIte]
  rfl

omit hnd in
theorem contractRef_inj {a b : Nat × Nat} (ha : a.2 < 2) (hb : b.2 < 2)
    (ha' : 2 * a.1 + a.2 ≠ 1 ∧ 2 * a.1 + a.2 ≠ 2) (hb' : 2 * b.1 + b.2 ≠ 1 ∧ 2 * b.1 + b.2 ≠ 2)
    (h : contractRef a = contractRef b) : a = b := by
  obtain ⟨i, t⟩ := a
  obtain ⟨j, s⟩ := b
  simp only at ha hb ha' hb'
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp only [contractRef, Prod.mk.injEq] at h <;> refine Prod.ext ?_ ?_ <;> simp only <;> omega

/-- **The traversals along the link at `x`'s site** go between `(0, 1)` and `(1, 0)`. -/
theorem internal_dart (d : DependencyDart (ofPairs ((w, x) :: (siteOpposite x, z) :: rest))
    (siteColour x)) :
    (d.tailRef = (0, 1) ∧ d.headRef = (1, 0)) ∨ (d.tailRef = (1, 0) ∧ d.headRef = (0, 1)) := by
  obtain ⟨v, v', ha, hb, hd⟩ := d.linkedRefs
  obtain ⟨-, y, hy, rfl⟩ := rayRef_ofPairs_lt ha
  obtain ⟨-, y', hy', rfl⟩ := rayRef_ofPairs_lt hb
  obtain ⟨h₁, h₂, hs, hl⟩ := dual_stableRay_iff.mp hd
  have r₁ := internal_ref hnd ha (hasSelected_stableRay'.mpr h₁)
  have r₂ := internal_ref hnd hb (hasSelected_stableRay'.mpr h₂)
  have hne : d.tailRef ≠ d.headRef := fun e => by
    rw [e] at hy
    have := hy.symm.trans hy'
    simp only [Option.some.injEq] at this
    subst this
    cases h : y.1 <;> simp [h] at hs
  rcases r₁ with r₁ | r₁ <;> rcases r₂ with r₂ | r₂ <;> rw [r₁, r₂] at hne ⊢ <;> simp at hne ⊢

/-- **The link at `x`'s site alone makes no cycle.** -/
theorem internal_acyclic :
    DependencyAcyclic (ofPairs ((w, x) :: (siteOpposite x, z) :: rest)) (siteColour x) := by
  intro t l hw hcyc
  have ht := internal_dart hnd t
  cases hw with
  | single =>
      have e : t.headRef.1 = t.tailRef.1 := hcyc
      rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h₁, h₂] at e <;> simp at e
  | @cons _ u _ chain forward _ =>
      apply forward
      have e : u.tailRef.1 = t.headRef.1 := chain
      refine DependencyDart.reverses_iff.mpr ?_
      rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases internal_dart hnd u with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
      · rw [h₂, h₃] at e; simp at e
      · exact ⟨h₃.trans h₂.symm, h₄.trans h₁.symm⟩
      · exact ⟨h₃.trans h₂.symm, h₄.trans h₁.symm⟩
      · rw [h₂, h₃] at e; simp at e

/-- **Contracting two stars joined at a site reflects acyclicity**: if `[w, z] + rest` has an
acyclic dependency graph, so has `[w, x] + [x̄, z] + rest`. By the library's `Contraction`, with
the colour of `x`'s site internal. -/
theorem dependencyAcyclic_of_contract
    (h : DependencyAcyclic (ofPairs ((w, z) :: rest)) selectStable) :
    DependencyAcyclic (ofPairs ((w, x) :: (siteOpposite x, z) :: rest)) selectStable := by
  have closed : ∀ (a b : Nat × Nat) (v v' : Term signature),
      (ofPairs ((w, x) :: (siteOpposite x, z) :: rest)).rayRef a.1 a.2 = some v →
      (ofPairs ((w, x) :: (siteOpposite x, z) :: rest)).rayRef b.1 b.2 = some v' →
      Dual selectStable v v' → HasSelectedColour (siteColour x) v →
      HasSelectedColour (siteColour x) v' := fun a b v v' ha hb hd hv => by
    obtain ⟨-, y, -, rfl⟩ := rayRef_ofPairs_lt ha
    obtain ⟨-, y', -, rfl⟩ := rayRef_ofPairs_lt hb
    obtain ⟨-, -, -, hl⟩ := dual_stableRay_iff.mp hd
    refine hasSelected_stableRay'.mpr ?_
    show y'.2.colour = x.2.colour
    rw [← hl]
    exact hasSelected_stableRay'.mp hv
  have ext : ∀ (a : Nat × Nat) (v : Term signature),
      (ofPairs ((w, x) :: (siteOpposite x, z) :: rest)).rayRef a.1 a.2 = some v →
      ¬ HasSelectedColour (siteColour x) v →
      a.2 < 2 ∧ 2 * a.1 + a.2 ≠ 1 ∧ 2 * a.1 + a.2 ≠ 2 := fun a v ha hv => by
    obtain ⟨ht, y, hy, rfl⟩ := rayRef_ofPairs_lt ha
    have e : y.2 ≠ x.2 := fun e => hv (hasSelected_stableRay'.mpr (congrArg StableSite.colour e))
    have hp := mt (site_iff_position hnd hy).mpr e
    exact ⟨ht, by omega, by omega⟩
  exact Contraction.dependencyAcyclic (I := siteColour x) (f := contractRef)
    (c := fun a => (contractRef a).1)
    { closed := closed
      internal_acyclic := internal_acyclic hnd
      link := fun a b v v' ha hb hd hv =>
        ⟨v, v', rayRef_contract hnd ha hv, rayRef_contract hnd hb (fun hv' =>
          hv (closed b a v' v hb ha hd.symm hv')), hd⟩
      star := fun _ _ _ _ _ => rfl
      same := fun a b _ _ _ _ _ _ hab => by
        obtain ⟨i, t⟩ := a
        obtain ⟨j, s⟩ := b
        simp only at hab
        subst hab
        rcases i with _ | _ | i <;> rfl
      inside := fun a b v v' ha hb hd hv => by
        have r₂ := internal_ref hnd hb (closed a b v v' ha hb hd hv)
        rcases internal_ref hnd ha hv with rfl | rfl <;> rcases r₂ with rfl | rfl <;> rfl
      inj := fun a b _ _ v v' _ _ ha hb _ _ _ _ hva hvb hf => by
        obtain ⟨ha₁, ha₂, ha₃⟩ := ext a v ha hva
        obtain ⟨hb₁, hb₂, hb₃⟩ := ext b v' hb hvb
        exact contractRef_inj ha₁ hb₁ ⟨ha₂, ha₃⟩ ⟨hb₂, hb₃⟩ hf } h

end Reflect

/-! ## Lists of binary stars as multigraphs on addresses -/

section Stars

/-- **The edges of a list of binary stars**, each star joining the addresses of its two sites. -/
def vertexEdges (l : List (SignedSite × SignedSite)) : Links :=
  l.map fun e => (addressVertex e.1, addressVertex e.2)

theorem vertexEdges_cons (e : SignedSite × SignedSite) (l : List (SignedSite × SignedSite)) :
    vertexEdges (e :: l) = (addressVertex e.1, addressVertex e.2) :: vertexEdges l := rfl

theorem vertexEdges_append (l l' : List (SignedSite × SignedSite)) :
    vertexEdges (l ++ l') = vertexEdges l ++ vertexEdges l' := List.map_append

theorem vertexEdges_linkPairs (L : Links) : vertexEdges (L.map linkPair) = L := by
  simp [vertexEdges, List.map_map, Function.comp_def, linkPair, addressVertex]

/-- **A star at the two signs of one site is a loop**, so the edges are no forest. -/
theorem not_multiForest_of_loop {l : List (SignedSite × SignedSite)} {e : SignedSite × SignedSite}
    (he : e ∈ l) (h : addressVertex e.1 = addressVertex e.2) : ¬ MultiForest (vertexEdges l) :=
  fun hf => hf _ (List.mem_map_of_mem he) (by
    show Conn _ (addressVertex e.1) (addressVertex e.2)
    rw [h]
    exact .refl _)

private theorem reorient_samePair {e : SignedSite × SignedSite} {a b : SignedSite}
    (h : SamePair e a b) :
    (addressVertex a, addressVertex b) = (addressVertex e.1, addressVertex e.2) ∨
      (addressVertex a, addressVertex b) = (addressVertex e.2, addressVertex e.1) := by
  rcases h with rfl | rfl
  · exact .inl rfl
  · exact .inr rfl

/-- **A contraction keeps a multigraph forest**, with any further edges `P`. -/
theorem PairStep.multiForest {l l' : List (SignedSite × SignedSite)} (h : PairStep l l')
    {P : Links} (hf : MultiForest (vertexEdges l ++ P)) : MultiForest (vertexEdges l' ++ P) := by
  obtain ⟨hp, h₁, h₂⟩ := h
  have p : (vertexEdges l ++ P).Perm (vertexEdges (_ :: _ :: _) ++ P) :=
    (hp.map _).append_right P
  have r := hf.perm p
  rw [vertexEdges_cons, vertexEdges_cons, List.cons_append, List.cons_append] at r
  rename_i rest _ _ w x z
  have r' : MultiForest ((addressVertex w, addressVertex x) ::
      (addressVertex x, addressVertex z) :: (vertexEdges rest ++ P)) :=
    r.reorient (.cons (reorient_samePair h₁) (.cons (by have := reorient_samePair h₂; exact this)
      (Reorient.refl _)))
  exact MultiForest.contract r'

theorem PairReduces.multiForest {l E : List (SignedSite × SignedSite)} (h : PairReduces l E)
    {P : Links} (hf : MultiForest (vertexEdges l ++ P)) : MultiForest (vertexEdges E ++ P) := by
  induction h with
  | refl => exact hf
  | step hs _ ih => exact ih (hs.multiForest hf)

private theorem exists_samePair' {l : List (SignedSite × SignedSite)} {y : SignedSite}
    (h : y ∈ pairEnds l) : ∃ e ∈ l, ∃ w, SamePair e w y := by
  obtain ⟨e, he, h | h⟩ := mem_pairEnds.mp h
  · exact ⟨e, he, e.2, .inr (by rw [h])⟩
  · exact ⟨e, he, e.1, .inl (by rw [h])⟩

/-- **A list of binary stars at distinct signed sites whose edges make a multigraph forest has an
acyclic dependency graph.** By induction on the number of stars: with no link there is no
traversal; otherwise two stars at the two signs of a site are distinct (one star would be a loop)
and contract (`PairStep.multiForest`), and the contraction reflects acyclicity
(`dependencyAcyclic_of_contract`). -/
theorem dependencyAcyclic_of_multiForest : ∀ (n : Nat) (l : List (SignedSite × SignedSite)),
    l.length = n → (pairEnds l).Nodup → MultiForest (vertexEdges l) →
      DependencyAcyclic (ofPairs l) selectStable := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
  intro l hn hnd hf
  by_cases hL : Linkless l
  · intro t _ _ _
    obtain ⟨v, v', ha, hb, hd⟩ := t.linkedRefs
    obtain ⟨-, y, hy, rfl⟩ := rayRef_ofPairs_lt ha
    obtain ⟨-, y', hy', rfl⟩ := rayRef_ofPairs_lt hb
    rw [dual_signedRay_iff'] at hd
    subst hd
    exact hL y (List.mem_of_getElem? hy) (List.mem_of_getElem? hy')
  simp only [Linkless, Classical.not_forall, Classical.not_not] at hL
  obtain ⟨y, hy, hy'⟩ := hL
  obtain ⟨e₁, he₁, w, h₁⟩ := exists_samePair' hy
  obtain ⟨e₂, he₂, z', h₂⟩ := exists_samePair' hy'
  have h₂' : SamePair e₂ (siteOpposite y) z' := h₂.symm
  have hne : e₁ ≠ e₂ := by
    rintro rfl
    rcases h₁ with rfl | rfl <;> rcases h₂' with h | h <;> simp only [Prod.mk.injEq] at h
    · exact not_multiForest_of_loop he₁ (by show addressVertex w = addressVertex y; rw [h.1]; rfl)
        hf
    · exact siteOpposite_ne _ h.2.symm
    · exact siteOpposite_ne _ h.1.symm
    · exact not_multiForest_of_loop he₁ (by show addressVertex y = addressVertex w; rw [h.2]; rfl)
        hf
  have hp : l.Perm (e₁ :: e₂ :: (l.erase e₁).erase e₂) :=
    (List.perm_cons_erase he₁).trans
      ((List.perm_cons_erase (List.mem_erase_of_ne hne.symm |>.mpr he₂)).cons _)
  have hs : PairStep l ((w, z') :: (l.erase e₁).erase e₂) := .contract hp h₁ h₂'
  have hperm : (pairEnds l).Perm
      (pairEnds ((w, y) :: (siteOpposite y, z') :: (l.erase e₁).erase e₂)) := by
    refine (pairEnds_perm hp).trans ((pairEnds_samePair h₁ _).trans ?_)
    refine (pairEnds_perm (List.Perm.swap e₂ (w, y) _)).trans ?_
    refine (pairEnds_samePair h₂' _).trans ?_
    exact pairEnds_perm (List.Perm.swap (w, y) (siteOpposite y, z') _)
  have hnd₀ := hperm.nodup_iff.mp hnd
  have hnd' : (pairEnds ((w, z') :: (l.erase e₁).erase e₂)).Nodup :=
    hnd₀.sublist (((List.Sublist.refl _).cons_cons z' |>.cons _ |>.cons _).cons_cons w)
  have hf' : MultiForest (vertexEdges ((w, z') :: (l.erase e₁).erase e₂)) := by
    simpa using hs.multiForest (P := []) (by simpa using hf)
  have hlen := hp.length_eq
  simp only [List.length_cons] at hlen
  have hac' := ih (((l.erase e₁).erase e₂).length + 1) (by omega) _ rfl hnd' hf'
  have hac₀ := dependencyAcyclic_of_contract hnd₀ hac'
  have e₀ : (ofPairs l).PresentationEquivalent
      (ofPairs ((w, y) :: (siteOpposite y, z') :: (l.erase e₁).erase e₂)) := by
    obtain ⟨a⟩ := ofPairs_perm hp
    obtain ⟨b⟩ := ofPairs_samePair_head h₁ (e₂ :: (l.erase e₁).erase e₂)
    obtain ⟨c⟩ := ofPairs_perm (List.Perm.swap e₂ (w, y) ((l.erase e₁).erase e₂))
    obtain ⟨d⟩ := ofPairs_samePair_head h₂' ((w, y) :: (l.erase e₁).erase e₂)
    obtain ⟨f⟩ := ofPairs_perm (List.Perm.swap (w, y) (siteOpposite y, z') ((l.erase e₁).erase e₂))
    exact ⟨a.trans (b.trans (c.trans (d.trans f)))⟩
  obtain ⟨e₀⟩ := e₀
  exact (finiteClasses_ofPairs_iff hnd).mp (RawConstellation.FiniteClasses.of_presentationEquiv
    e₀.symm ((finiteClasses_ofPairs_iff hnd₀).mpr hac₀))

/-- **Finitely many classes from a multigraph forest**, for distinct signed sites. -/
theorem finiteClasses_of_multiForest {l : List (SignedSite × SignedSite)}
    (hnd : (pairEnds l).Nodup) (h : MultiForest (vertexEdges l)) :
    (ofPairs l).FiniteClasses selectStable :=
  (finiteClasses_ofPairs_iff hnd).mpr (dependencyAcyclic_of_multiForest _ l rfl hnd h)

end Stars

/-! ## Typing the signed sites -/

section Typing

theorem Formula.at?_dual : ∀ (A : Formula) (π : List Branch),
    A.dual.at? π = (A.at? π).map Formula.dual
  | .atom _, [] => rfl
  | .negAtom _, [] => rfl
  | .tensor _ _, [] => rfl
  | .par _ _, [] => rfl
  | .atom _, _ :: _ => rfl
  | .negAtom _, _ :: _ => rfl
  | .tensor a _, .left :: π => Formula.at?_dual a π
  | .tensor _ b, .right :: π => Formula.at?_dual b π
  | .par a _, .left :: π => Formula.at?_dual a π
  | .par _ b, .right :: π => Formula.at?_dual b π

/-- **A placed vertex has one formula**, at pairwise apart addresses. -/
theorem placedVertex_unique {Θ : Placement} (hap : PlacedApart Θ) {v : SequentVertex}
    {C D : Formula} : PlacedVertex Θ v C → PlacedVertex Θ v D → C = D
  | ⟨c, hc, π, e, h⟩, ⟨c', hc', π', e', h'⟩ => by
      obtain rfl := hap.eq_of_ext hc hc' ⟨π, e⟩ ⟨π', e'⟩
      rw [e] at e'
      obtain rfl : π = π' := List.append_cancel_left (congrArg Prod.snd e')
      rw [h] at h'
      exact Option.some.inj h'

/-- **A placed vertex above an entry of a sub-placement** is placed there. -/
theorem placedVertex_restrict {Θ Θ' : Placement} (hap : PlacedApart Θ) (hs : ∀ c ∈ Θ', c ∈ Θ)
    {x : SequentVertex} (hx : ∃ c ∈ Θ', Ext c.2 x) {C : Formula} :
    PlacedVertex Θ x C → PlacedVertex Θ' x C
  | ⟨c, hc, π, e, h⟩ => by
      obtain ⟨c', hc', hx'⟩ := hx
      obtain rfl := hap.eq_of_ext hc (hs c' hc') ⟨π, e⟩ hx'
      exact ⟨c, hc', π, e, h⟩

/-- **The type of a signed site**: an address of the placement with the formula `C` when the sign
is positive, `C^⊥` when it is negative. -/
def SiteTyped (Θ : Placement) (y : SignedSite) (C : Formula) : Prop :=
  ∃ v, y.2 = .address v ∧ PlacedVertex Θ v (if y.1 then C else C.dual)

/-- **A star of dual atoms**: an atom `C` at one site and `C^⊥` at the other. -/
def StarTyped (Θ : Placement) (e : SignedSite × SignedSite) : Prop :=
  ∃ C, C.IsAtomic = true ∧ SiteTyped Θ e.1 C ∧ SiteTyped Θ e.2 C.dual

theorem SiteTyped.opposite {Θ : Placement} (hap : PlacedApart Θ) {y : SignedSite} {E F : Formula}
    (h : SiteTyped Θ y E) (h' : SiteTyped Θ (siteOpposite y) F) : F = E.dual := by
  obtain ⟨v, hv, hE⟩ := h
  obtain ⟨v', hv', hF⟩ := h'
  have e : v' = v := StableSite.address.inj (hv'.symm.trans hv)
  subst e
  have := placedVertex_unique hap hE hF
  obtain ⟨b, ℓ⟩ := y
  cases b
  · simpa [siteOpposite] using this.symm
  · simp only [siteOpposite, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] at this
    rw [this, Formula.dual_dual]

theorem StarTyped.samePair {Θ : Placement} {e : SignedSite × SignedSite} {a b : SignedSite}
    (h : StarTyped Θ e) (he : SamePair e a b) : StarTyped Θ (a, b) := by
  obtain ⟨C, hC, h₁, h₂⟩ := h
  rcases he with rfl | rfl
  · exact ⟨C, hC, h₁, h₂⟩
  · exact ⟨C.dual, isAtomic_dual hC, h₂, by rw [Formula.dual_dual]; exact h₁⟩

/-- **A contraction keeps the typing**: `[w, x]` with `C` at `w` and `C^⊥` at `x`, and `[x̄, z]`,
give `C` at `w` and `C^⊥` at `z`. -/
theorem PairStep.typed {Θ : Placement} (hap : PlacedApart Θ) {l l' : List (SignedSite × SignedSite)}
    (h : PairStep l l') (ht : ∀ e ∈ l, StarTyped Θ e) : ∀ e ∈ l', StarTyped Θ e := by
  obtain ⟨hp, h₁, h₂⟩ := h
  rename_i rest e₁ e₂ w x z
  have hm : ∀ e ∈ _ :: _ :: rest, e ∈ l := fun e he => hp.mem_iff.mpr he
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · obtain ⟨C, hC, hw, hx⟩ := (ht _ (hm _ List.mem_cons_self)).samePair h₁
    obtain ⟨D, -, hx', hz⟩ := (ht _ (hm _ (List.mem_cons_of_mem _ List.mem_cons_self))).samePair h₂
    have e := SiteTyped.opposite hap hx hx'
    rw [Formula.dual_dual] at e
    rw [e] at hz
    exact ⟨C, hC, hw, hz⟩
  · exact ht e (hm e (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)))

theorem PairReduces.typed {Θ : Placement} (hap : PlacedApart Θ)
    {l E : List (SignedSite × SignedSite)} (h : PairReduces l E) (ht : ∀ e ∈ l, StarTyped Θ e) :
    ∀ e ∈ E, StarTyped Θ e := by
  induction h with
  | refl => exact ht
  | step hs _ ih => exact ih (hs.typed hap ht)

end Typing

/-! ## The cut of two correct linkings, at `⊢ Γ, Δ` -/

section Sequent

/-- **A correct linking at a placement**: a linking of the placement's leaves (each once), joining
an atom to its dual, and acyclic as a multigraph for every switching (#325's `MultiAcyclic`). At the
root placement of a sequent this is `CorrectMIX` with #315's `IsLinking` and `JoinsDual`
(`ProofLikeStructure.correctMIX_iff_multiAcyclic`); every derivation's links are correct at every
placement of its conclusions at apart addresses (`Derivation.placedCorrect`). -/
def PlacedCorrect (Θ : Placement) (L : Links) : Prop :=
  (linkEnds L).Perm (placedLeaves Θ) ∧
    (∀ e ∈ L, ∃ C, PlacedVertex Θ e.1 C ∧ C.IsAtomic = true ∧ PlacedVertex Θ e.2 C.dual) ∧
    MultiAcyclic Θ L

/-- **The links of a derivation are correct at every apart placement.** -/
theorem Derivation.placedCorrect {Γ : List Formula} (d : Derivation Γ) {Θ : Placement}
    (hΘ : Θ.map Prod.fst = Γ) (hap : PlacedApart Θ) : PlacedCorrect Θ (d.links Θ) :=
  ⟨links_ends d Θ hΘ, links_typed d Θ hΘ, Derivation.multiForest_links d Θ hΘ hap⟩

/-- **The placement of the left premise `⊢ A, Γ`**: `A` at `n = |Γ| + |Δ|`, `Γ` at `0, …`. -/
abbrev cutLeft (Γ Δ : List Formula) (A : Formula) : Placement :=
  (A, (Γ.length + Δ.length, [])) :: rootPlacement Γ 0

/-- **The placement of the right premise `⊢ A^⊥, Δ`**: `A^⊥` at `n + 1`, `Δ` at `|Γ|, …`. -/
abbrev cutRight (Γ Δ : List Formula) (A : Formula) : Placement :=
  (A.dual, (Γ.length + Δ.length + 1, [])) :: rootPlacement Δ Γ.length

/-- **All of it**: `A`, `A^⊥`, and `Γ, Δ` at their root indices. -/
abbrev cutAll (Γ Δ : List Formula) (A : Formula) : Placement :=
  (A, (Γ.length + Δ.length, [])) :: (A.dual, (Γ.length + Δ.length + 1, [])) ::
    rootPlacement (Γ ++ Δ) 0

theorem cutAll_apart (Γ Δ : List Formula) (A : Formula) : PlacedApart (cutAll Γ Δ A) := by
  have := placedApart_past_two A A.dual (Γ ++ Δ)
  simpa using this

theorem cutAll_eq (Γ Δ : List Formula) (A : Formula) :
    cutAll Γ Δ A = (A, (Γ.length + Δ.length, [])) :: (A.dual, (Γ.length + Δ.length + 1, [])) ::
      (rootPlacement Γ 0 ++ rootPlacement Δ Γ.length) := by
  rw [cutAll, rootPlacement_append, Nat.zero_add]

theorem cutLeft_sub {Γ Δ : List Formula} {A : Formula} : ∀ c ∈ cutLeft Γ Δ A, c ∈ cutAll Γ Δ A := by
  intro c hc
  rw [cutAll_eq]
  rcases List.mem_cons.mp hc with rfl | hc
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hc))

theorem cutRight_sub {Γ Δ : List Formula} {A : Formula} :
    ∀ c ∈ cutRight Γ Δ A, c ∈ cutAll Γ Δ A := by
  intro c hc
  rw [cutAll_eq]
  rcases List.mem_cons.mp hc with rfl | hc
  · exact List.mem_cons_of_mem _ List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hc))

theorem cutLeft_apart (Γ Δ : List Formula) (A : Formula) : PlacedApart (cutLeft Γ Δ A) := by
  have h := cutAll_apart Γ Δ A
  rw [cutAll_eq] at h
  exact h.sublist ((List.sublist_append_left _ _).cons _ |>.cons_cons _)

theorem cutRight_apart (Γ Δ : List Formula) (A : Formula) : PlacedApart (cutRight Γ Δ A) := by
  have h := cutAll_apart Γ Δ A
  rw [cutAll_eq] at h
  exact h.tail.sublist ((List.sublist_append_right _ _).cons_cons _)

theorem placedLeaves_root (B : Formula) (k : Nat) (Θ : Placement) :
    placedLeaves ((B, (k, [])) :: Θ) = B.leafRoutes.map (k, ·) ++ placedLeaves Θ := by
  simp [placedLeaves, routes_eq_leafRoutes]

variable {Γ Δ : List Formula} {A : Formula} {L₁ L₂ : Links}

theorem vertexEdges_cutCompositePairs (k m : Nat) :
    vertexEdges (cutCompositePairs L₁ A k m L₂) = L₁ ++ leafCutEdges A (k, []) (m, []) ++ L₂ := by
  rw [cutCompositePairs, vertexEdges_append, vertexEdges_append, vertexEdges_linkPairs,
    vertexEdges_linkPairs]
  congr 2
  simp [vertexEdges, leafCutEdges, cutPairAt, routes_eq_leafRoutes, addressVertex, List.map_map,
    Function.comp_def]

variable (h₁ : PlacedCorrect (cutLeft Γ Δ A) L₁) (h₂ : PlacedCorrect (cutRight Γ Δ A) L₂)
include h₁ h₂

omit h₂ in
theorem PlacedCorrect.ends_left :
    (linkEnds L₁).Perm (leafVertices Γ 0 ++ A.leafRoutes.map (Γ.length + Δ.length, ·)) := by
  refine h₁.1.trans ?_
  rw [placedLeaves_root, placedLeaves_rootPlacement]
  exact List.perm_append_comm

omit h₁ in
theorem PlacedCorrect.ends_right :
    (linkEnds L₂).Perm
      (A.leafRoutes.map (Γ.length + Δ.length + 1, ·) ++ leafVertices Δ Γ.length) := by
  refine h₂.1.trans ?_
  rw [placedLeaves_root, placedLeaves_rootPlacement, Formula.leafRoutes_dual]

omit h₁ h₂ in
theorem cut_leaves_nodup : (leafVertices Γ 0 ++ A.leafRoutes.map (Γ.length + Δ.length, ·) ++
    A.leafRoutes.map (Γ.length + Δ.length + 1, ·) ++ leafVertices Δ Γ.length).Nodup := by
  have h := (cutAll_apart Γ Δ A).nodup_leaves
  rw [cutAll_eq, placedLeaves_root, placedLeaves_root, Formula.leafRoutes_dual,
    placedLeaves_append, placedLeaves_rootPlacement, placedLeaves_rootPlacement] at h
  exact (List.Perm.nodup_iff (by perm_count)).mp h

/-- **The cut composite of two correct linkings, with every switched forest of `Γ, Δ`, is a
multigraph forest.** -/
theorem multiForest_cutComposite (ϕ : Switching) :
    MultiForest (vertexEdges (cutCompositePairs L₁ A (Γ.length + Δ.length)
      (Γ.length + Δ.length + 1) L₂) ++ placedEdges ϕ (rootPlacement (Γ ++ Δ) 0)) := by
  have hap := cutAll_apart Γ Δ A
  rw [cutAll_eq] at hap
  have h := multiForest_leafCut hap (fun x hx => h₁.1.mem_iff.mp hx)
    (fun x hx => h₂.1.mem_iff.mp hx) h₁.2.2 h₂.2.2 ϕ
  rw [vertexEdges_cutCompositePairs, rootPlacement_append, Nat.zero_add]
  exact h

/-- **(i) Finitely many classes from correctness** (the hypothesis of #347's located cut
elimination): for correct linkings `L₁` of `⊢ A, Γ` and `L₂` of `⊢ A^⊥, Δ`, placed as #312 and
#330 place them, the cut composite `V₁ ⊎ K_A ⊎ V₂` has finitely many classes, so its atom/cut
graph has no cycle (#347's `finiteClasses_compose_iff`). -/
theorem finiteClasses_cut :
    (compose (linkingVehicle L₁) (cutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
      (linkingVehicle L₂)).FiniteClasses selectStable :=
  RawConstellation.FiniteClasses.of_presentationEquiv (compose_presentationEquiv L₁ A _ _ L₂).symm
    (finiteClasses_of_multiForest
      (cutCompositePairs_nodup (PlacedCorrect.ends_left h₁) (PlacedCorrect.ends_right h₂)
        cut_leaves_nodup)
      (multiForest_cutComposite h₁ h₂ fun _ => false).of_append_left)

theorem dependencyAcyclic_cut :
    DependencyAcyclic (compose (linkingVehicle L₁)
      (cutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) (linkingVehicle L₂))
      selectStable :=
  (finiteClasses_compose_iff (PlacedCorrect.ends_left h₁) (PlacedCorrect.ends_right h₂)
    cut_leaves_nodup).mp (finiteClasses_cut h₁ h₂)

/-- **The cut composite's stars join dual atoms**, read at `A`, `A^⊥` and `Γ, Δ`. -/
theorem cutComposite_typed :
    ∀ e ∈ cutCompositePairs L₁ A (Γ.length + Δ.length) (Γ.length + Δ.length + 1) L₂,
      StarTyped (cutAll Γ Δ A) e := by
  have link : ∀ {Θ : Placement} {L : Links}, (∀ c ∈ Θ, c ∈ cutAll Γ Δ A) →
      (∀ e ∈ L, ∃ C, PlacedVertex Θ e.1 C ∧ C.IsAtomic = true ∧ PlacedVertex Θ e.2 C.dual) →
      ∀ e ∈ L.map linkPair, StarTyped (cutAll Γ Δ A) e := by
    intro Θ L hs hL e he
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp he
    obtain ⟨C, hC₁, hC, hC₂⟩ := hL f hf
    exact ⟨C, hC, ⟨f.1, rfl, by simpa [linkPair] using hC₁.mono hs⟩,
      ⟨f.2, rfl, by simpa [linkPair] using hC₂.mono hs⟩⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · rcases List.mem_append.mp he with he | he
    · exact link cutLeft_sub h₁.2.1 e he
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp he
      obtain ⟨π, hπ, rfl⟩ := List.mem_map.mp hu
      obtain ⟨D, hD, hDa⟩ := at?_of_mem_routes A π (by rw [routes_eq_leafRoutes]; exact hπ)
      refine ⟨D.dual, isAtomic_dual hDa, ⟨(Γ.length + Δ.length, π), rfl, ?_⟩,
        ⟨(Γ.length + Δ.length + 1, π), rfl, ?_⟩⟩
      · simp only [cutPairAt, Bool.false_eq_true, ite_false, Formula.dual_dual]
        exact ⟨_, List.mem_cons_self, π, by simp, hD⟩
      · simp only [cutPairAt, Bool.false_eq_true, ite_false, Formula.dual_dual]
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, π, by simp,
          by rw [Formula.at?_dual, hD]; rfl⟩
  · exact link cutRight_sub h₂.2.1 e he

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

include hMGU in
/-- **(ii) The composed linking is correct.** For correct linkings `L₁` of `⊢ A, Γ` and `L₂` of
`⊢ A^⊥, Δ`, #347's located cut elimination applies (`finiteClasses_cut`), and the composed linking
`L` of `⊢ Γ, Δ` it gives (`ComposesThrough`) joins dual atoms and is `CorrectMIX`; the execution of
`V₁ ⊎ K_A ⊎ V₂` is its vehicle, counting classes, up to presentation. Acyclicity is carried from
the composite to `L` by the contractions (`PairReduces.multiForest`), and so is the typing
(`PairReduces.typed`). -/
theorem exists_correct_composition :
    ∃ L, ComposesThrough L₁ A (Γ.length + Δ.length) (Γ.length + Δ.length + 1) L₂ L ∧
      IsLinking (Γ ++ Δ) L ∧ JoinsDual (Γ ++ Δ) L ∧ (structureOf (Γ ++ Δ) L).CorrectMIX = true ∧
      (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring A (Γ.length + Δ.length)
        (Γ.length + Δ.length + 1)) (linkingVehicle L₂)) selectStable).PresentationEquivalent
        (linkingVehicle L) := by
  obtain ⟨L, hL, hlink, hex⟩ := sequent_cutElimination hMGU (PlacedCorrect.ends_left h₁)
    (PlacedCorrect.ends_right h₂) (finiteClasses_cut h₁ h₂)
  have hM : MultiAcyclic (rootPlacement (Γ ++ Δ) 0) L := fun ϕ => by
    have := PairReduces.multiForest hL (multiForest_cutComposite h₁ h₂ ϕ)
    rwa [vertexEdges_linkPairs] at this
  have hap := cutAll_apart Γ Δ A
  have ht := PairReduces.typed hap hL (cutComposite_typed h₁ h₂)
  have hd : JoinsDual (Γ ++ Δ) L := fun e he => by
    obtain ⟨C, hC, ⟨v, hv, h₁'⟩, ⟨v', hv', h₂'⟩⟩ := ht _ (List.mem_map_of_mem he)
    obtain rfl : e.1 = v := StableSite.address.inj hv
    obtain rfl : e.2 = v' := StableSite.address.inj hv'
    simp only [linkPair, ite_true] at h₁' h₂'
    have leaf : ∀ x ∈ linkEnds L, ∃ c ∈ rootPlacement (Γ ++ Δ) 0, Ext c.2 x := fun x hx => by
      have hx' : x ∈ placedLeaves (rootPlacement (Γ ++ Δ) 0) := by
        rw [placedLeaves_rootPlacement]
        exact hlink.mem_iff.mp hx
      obtain ⟨c, hc, π, -, rfl⟩ := mem_placedLeaves.mp hx'
      exact ⟨c, hc, π, rfl⟩
    have sub : ∀ c ∈ rootPlacement (Γ ++ Δ) 0, c ∈ cutAll Γ Δ A :=
      fun c hc => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)
    exact ⟨C, isVertex_of_placedVertex (placedVertex_restrict hap sub
        (leaf _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)) h₁'), hC,
      isVertex_of_placedVertex (placedVertex_restrict hap sub
        (leaf _ (List.mem_flatMap.mpr ⟨e, he, by simp⟩)) h₂')⟩
  exact ⟨L, hL, hlink, hd, correctMIX_of_multiAcyclic hlink hd hM, hex⟩

include hMGU in
/-- **The composed linking is a derivation's**, up to the orientation and order of its pairs:
#327's sequentialisation applied to `exists_correct_composition`, for a nonempty `⊢ Γ, Δ`. -/
theorem exists_derivation_composition (hne : Γ ++ Δ ≠ []) :
    ∃ L, ComposesThrough L₁ A (Γ.length + Δ.length) (Γ.length + Δ.length + 1) L₂ L ∧
      (∃ d : Derivation (Γ ++ Δ), LinkEquiv d.linking L) ∧
      (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁) (cutWiring A (Γ.length + Δ.length)
        (Γ.length + Δ.length + 1)) (linkingVehicle L₂)) selectStable).PresentationEquivalent
        (linkingVehicle L) := by
  obtain ⟨L, hL, hlink, hd, hc, hex⟩ := exists_correct_composition h₁ h₂ hMGU
  exact ⟨L, hL, exists_derivation_of_correctMIX hne hlink hd hc, hex⟩

include hMGU in
/-- **Located Thm 6.7 with cut, for correct linking inputs** (a reconstruction, counting classes,
up to presentation): over every located basis of the linear base that realises every atomic axiom,
`Ex(V₁ ⊎ K_A ⊎ V₂) ∈ ⟦⊢ Γ, Δ⟧`. Through the composed linking's soundness
(`LocatedBasis.linkingVehicle_mem_of_correctMIX`, #327); no flip-closure is assumed. -/
theorem LocatedBasis.cut_execution_mem (Ω : LocatedBasis linearBase)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (hne : Γ ++ Δ ≠ []) :
    (Ω.sequent (Γ ++ Δ)).carrier (rayInjectiveExecutionRaw hMGU (compose (linkingVehicle L₁)
      (cutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)) (linkingVehicle L₂))
      selectStable) := by
  obtain ⟨L, -, hlink, hd, hc, ⟨e⟩⟩ := exists_correct_composition h₁ h₂ hMGU
  exact (EtaStructure.carrier_congr baseUniverse_linearBase _ e).mpr
    (Ω.linkingVehicle_mem_of_correctMIX hax hne hlink hd hc)

end Sequent

/-! ## Inputs: derivations, and `CorrectMIX` linkings -/

section Inputs

variable {Γ Δ : List Formula} {A : Formula}

/-- **#330's left input is correct**: the links of a derivation of `⊢ A, Γ` at `cutLeft`. -/
theorem Derivation.placedCorrect_left (d' : Derivation (A :: Γ)) :
    PlacedCorrect (cutLeft Γ Δ A) (d'.links (cutLeft Γ Δ A)) :=
  d'.placedCorrect (by simp [map_fst_rootPlacement]) (cutLeft_apart Γ Δ A)

/-- **#330's right input is correct**: the links of a derivation of `⊢ A^⊥, Δ` at `cutRight`. -/
theorem Derivation.placedCorrect_right (d : Derivation (A.dual :: Δ)) :
    PlacedCorrect (cutRight Γ Δ A) (d.links (cutRight Γ Δ A)) :=
  d.placedCorrect (by simp [map_fst_rootPlacement]) (cutRight_apart Γ Δ A)

theorem linkEnds_reorient : ∀ {L L' : Links}, Reorient L L' → (linkEnds L').Perm (linkEnds L)
  | _, _, .nil => .refl _
  | _, _, .cons h rest => by
      simp only [linkEnds, List.flatMap_cons] at *
      rcases h with rfl | rfl
      · exact (linkEnds_reorient rest).append_left _
      · exact ((linkEnds_reorient rest).append_left _).trans
          ((List.Perm.swap _ _ _).append_right _)

theorem reorient_map (f : SequentVertex → SequentVertex) : ∀ {L L' : Links}, Reorient L L' →
    Reorient (L.map fun e => (f e.1, f e.2)) (L'.map fun e => (f e.1, f e.2))
  | _, _, .nil => .nil
  | _, _, .cons h rest => .cons (by rcases h with rfl | rfl <;> simp) (reorient_map f rest)

/-- **Correctness at a placement does not see the orientation and order of the pairs.** -/
theorem PlacedCorrect.of_linkEquiv {Θ : Placement} {L L' : Links} (h : PlacedCorrect Θ L)
    (he : LinkEquiv L L') : PlacedCorrect Θ L' := by
  obtain ⟨L₀, hr, hp⟩ := he
  refine ⟨?_, fun e he => ?_, fun ϕ => ?_⟩
  · exact ((linkEnds_reorient hr).trans h.1 |> (List.Perm.flatMap_right _ hp.symm).trans)
  · rcases hr.mem (hp.mem_iff.mpr he) with he | he
    · exact h.2.1 e he
    · obtain ⟨C, h₁, hC, h₂⟩ := h.2.1 _ he
      exact ⟨C.dual, h₂, isAtomic_dual hC, by rw [Formula.dual_dual]; exact h₁⟩
  · exact ((h.2.2 ϕ).reorient (hr.append (Reorient.refl _))).perm (hp.append_right _)

/-- The relocation of the right premise: `0 ↦ m`, `j + 1 ↦ g + j`. -/
def shiftVertex (m g : Nat) (v : SequentVertex) : SequentVertex :=
  (if v.1 = 0 then m else g + v.1 - 1, v.2)

theorem rootPlacement_shift (m g : Nat) : ∀ (Δ : List Formula) (k : Nat),
    (rootPlacement Δ (k + 1)).map (fun c => (c.1, shiftVertex m g c.2)) = rootPlacement Δ (g + k)
  | [], _ => rfl
  | C :: Δ, k => by
      simp only [rootPlacement, List.map_cons]
      rw [rootPlacement_shift m g Δ (k + 1)]
      simp only [shiftVertex, List.cons.injEq, Prod.mk.injEq, and_true]
      refine ⟨⟨?_, rfl⟩, by rw [Nat.add_assoc]⟩
      simp

/-- **A `CorrectMIX` linking of `⊢ A, Γ`, moved to `cutLeft`** (`A` from `0` to `n`, `Γ` down by
one), is correct there: through #327's sequentialisation and #324's `Derivation.links_map`. -/
theorem placedCorrect_left_of_correctMIX {L : Links} (hL : IsLinking (A :: Γ) L)
    (hd : JoinsDual (A :: Γ) L) (hc : (structureOf (A :: Γ) L).CorrectMIX = true) :
    PlacedCorrect (cutLeft Γ Δ A)
      (L.map fun e => (cycleVertex (Γ.length + Δ.length) e.1,
        cycleVertex (Γ.length + Δ.length) e.2)) := by
  obtain ⟨d', hdL⟩ := exists_derivation_of_correctMIX (List.cons_ne_nil _ _) hL hd hc
  have hΘ : (rootPlacement (A :: Γ) 0).map (fun c => (c.1, cycleVertex (Γ.length + Δ.length) c.2))
      = cutLeft Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    rw [rootPlacement_cycle _ Γ 1 (by omega) (by omega)]
    rfl
  have h := Derivation.placedCorrect_left (Δ := Δ) d'
  rw [← hΘ, Derivation.links_map _ (fun _ _ => rfl)] at h
  rw [← hΘ]
  refine h.of_linkEquiv ?_
  obtain ⟨L₀, hr, hp⟩ := hdL
  refine ⟨L₀.map fun e => (cycleVertex _ e.1, cycleVertex _ e.2), ?_, hp.map _⟩
  exact reorient_map _ hr

/-- **A `CorrectMIX` linking of `⊢ A^⊥, Δ`, moved to `cutRight`** (`A^⊥` from `0` to `n + 1`, `Δ`
from `1, …` to `|Γ|, …`), is correct there. -/
theorem placedCorrect_right_of_correctMIX {L : Links} (hL : IsLinking (A.dual :: Δ) L)
    (hd : JoinsDual (A.dual :: Δ) L) (hc : (structureOf (A.dual :: Δ) L).CorrectMIX = true) :
    PlacedCorrect (cutRight Γ Δ A)
      (L.map fun e => (shiftVertex (Γ.length + Δ.length + 1) Γ.length e.1,
        shiftVertex (Γ.length + Δ.length + 1) Γ.length e.2)) := by
  obtain ⟨d, hdL⟩ := exists_derivation_of_correctMIX (List.cons_ne_nil _ _) hL hd hc
  have hΘ : (rootPlacement (A.dual :: Δ) 0).map
      (fun c => (c.1, shiftVertex (Γ.length + Δ.length + 1) Γ.length c.2)) = cutRight Γ Δ A := by
    simp only [rootPlacement, List.map_cons]
    rw [rootPlacement_shift _ _ Δ 0]
    rfl
  have h := Derivation.placedCorrect_right (Γ := Γ) d
  rw [← hΘ, Derivation.links_map _ (fun _ _ => rfl)] at h
  rw [← hΘ]
  refine h.of_linkEquiv ?_
  obtain ⟨L₀, hr, hp⟩ := hdL
  refine ⟨L₀.map fun e => (shiftVertex _ _ e.1, shiftVertex _ _ e.2), ?_, hp.map _⟩
  exact reorient_map _ hr

end Inputs

/-! ## #330's derivation inputs -/

section Derivations

variable {Γ Δ : List Formula} {A : Formula} (d' : Derivation (A :: Γ))
  (d : Derivation (A.dual :: Δ))

/-- **(i) for #330's inputs**: the cut composite of two derivations' links, placed as #330 places
them, has finitely many classes. -/
theorem finiteClasses_cut_of_derivations :
    (compose (linkingVehicle (d'.links (cutLeft Γ Δ A)))
      (cutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1))
      (linkingVehicle (d.links (cutRight Γ Δ A)))).FiniteClasses selectStable :=
  finiteClasses_cut d'.placedCorrect_left d.placedCorrect_right

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **#330's membership, with no flip-closure.** For the exact constellation of #330's
`LocatedBasis.cut_mem_of_derivations_context_sequent`, `Ex(P ⊎ (K_A ⊎ Q)) ∈ ⟦⊢ Γ, Δ⟧` over every
located basis of the linear base realising every atomic axiom, for a nonempty `⊢ Γ, Δ`. #330 proves
it over flip-closed bases, for the unexecuted composite's interface; here it comes from the
composed linking's soundness (`LocatedBasis.cut_execution_mem`), the two groupings of the union
being equivalent presentations. -/
theorem LocatedBasis.cut_mem_of_derivations_correct (Ω : LocatedBasis linearBase)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) (hne : Γ ++ Δ ≠ []) :
    (Ω.sequent (Γ ++ Δ)).carrier (rayInjectiveExecutionRaw hMGU
      ((linkingVehicle (d'.links ((A, (Γ.length + Δ.length, [])) ::
          rootPlacement Γ 0))).disjointUnion
        ((cutWiring A (Γ.length + Δ.length) (Γ.length + Δ.length + 1)).disjointUnion
          (linkingVehicle (d.links ((A.dual, (Γ.length + Δ.length + 1, [])) ::
            rootPlacement Δ Γ.length)))))
      selectStable) := by
  obtain ⟨e⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (RawConstellation.disjointUnion_assoc _ _ _)
  exact (EtaStructure.carrier_congr baseUniverse_linearBase _ e).mp
    (LocatedBasis.cut_execution_mem d'.placedCorrect_left d.placedCorrect_right hMGU Ω hax hne)

end Derivations

end TranscendentalSyntax.MLL
