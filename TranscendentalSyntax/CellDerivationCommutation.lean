import TranscendentalSyntax.CellDerivationMoves
import TranscendentalSyntax.ODerivations
import TranscendentalSyntax.CellNetSides

/-!
# Cell derivations: the commutation layer (Theorem K)

Two o-derivations of one apart placement have the same placed cells, up to order, exactly when
the multiplicative rule commutations relate them (`commutationLayer`). This is Theorem K of the
proof identity of cell derivations, for any cell signature. The facts about o-derivations that it
shares with the exchange layer are in `ODerivations`.

- **Nets** (`ODeriv.Of.net`). The cells of a valid o-derivation of an apart placement cover it and
  form a correct, connected net: it is an erasure, and derivations desequentialise.
- **L4⅋** (`ODeriv.exists_par_last`). A root ⅋ of an apart placement can be made the last rule, by
  induction on the o-derivation: C⅋⅋ and C⊗⅋ move it down.
- **L4⊗** (`ODeriv.exists_tensor_last`). So can a root ⊗ that splits the coloured graph. Below a
  ⊗, splitting passes to the premise that holds the root ⊗ (`splitsAt_untensor`), and a C⊗⊗
  variant always applies. Below a ⅋, splitting passes to its premise (`splitsAt_unpar`), and the
  ⅋'s two premises lie in one premise of the ⊗: otherwise the walks from the ⊗'s premises to them,
  lifted to the conclusion (`reachAvoid_unpar`), would join the ⊗'s two sides through the ⅋'s node
  (`par_joins`), against splitting. So C⅋⊗ moves the ⅋ into that premise.
- **L2** (`ODeriv.tensor_premises_eq`). Two o-derivations of one apart placement with a root ⊗ at
  `x` and the same cells have premises with the same placements and the same cells: each premise's
  cells and formulas are one side of `x` (`tensor_sides_iff`), and the sides depend only on the
  placement and the cells.
- **Theorem K** (`ODeriv.equiv_of_cells_perm`, `commutationLayer`), by induction on the second
  o-derivation. An axiom's placement has no connective, so the first is the same axiom. A last ⅋
  becomes the first's last rule by L4⅋. A last ⊗ splits the coloured graph (`tensor_sides`), which
  does not see the order of the cells (`cgraph_perm_cells`), so it becomes the first's last rule by
  L4⊗, and L2 matches the premises. Commutations keep the cells, which gives the converse.

**Its place.** Public theory (role P) in the main library, for its own mathematical content: the
theorem of van Glabbeek and Hughes that proof nets identify proofs modulo rule commutation, in its
multiplicative case without MIX, for derivations whose axioms are cells of any arity, at the level
of o-derivations. Two sequent proofs with the same cells are related by the rule commutations
(#58, C3; promotion package 6). The research branch had the module as S; Theorem K is stated on
its own (`CommutationLayer`) and has this meaning without the assembly.

**Scope.**
- Apart placements, without MIX, with each commutation taken between two o-derivations of one
  placement (vGH's side condition).
- The route uses neither vGH's Lemma 3 nor the Local Yeo theorem: the ⊗ to split comes from the
  other o-derivation's last rule. Its import closure contains no module of the Local Yeo theorem
  (`LocalYeo`, `ParametrisedLocalYeo`, `CuspCounting`), and not `CellSequentialisation`. From the
  graph theory of Local Yeo it uses only `SplitsAt` and `splitsAt_of_perm`, both in
  `LocalYeoPrinciple` since package 6's preparatory PR.

**Sources.** The theorem: van Glabbeek and Hughes, *MALL proof nets identify proofs modulo rule
commutation*, arXiv:1609.04693, §4 and Tables 2–3, restricted to the multiplicatives without MIX
[reading]. The route is the one #58 records (issuecomment-7171231671), checked by hand there
[derived]; a hand proof after van Glabbeek and Hughes is in #58 (issuecomment-7164398476).

**Changes from the research proofs.** The research module
`TranscendentalSyntax/CellDerivationCommutation.lean` of branch `research/c3-cell-identity` at
9e170ce, whole, with these changes:
- `LocalYeo.CGraph` is `LocallyColouredGraph`, the name of package 5 (#413);
- the research module imported `CellSequentialisation` for one list lemma. Its one use, the line
  `have hz := zip_fst_snd Θ` in `ODeriv.Of.net`, now states the equation and proves it from core's
  `List.unzip_fst`, `List.unzip_snd` and `List.zip_unzip`. This is the port's one proof change;
  no statement changes;
- one docstring no longer cites a research note.

The header is new.
-/

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

variable {S : CellSig}

/-- Lists equal up to order, by counting, from the permutations `hs`. -/
local macro "perm_count" " [" hs:term,* "]" : tactic => do
  let haves ← hs.getElems.mapM fun h => `(tactic| have := List.Perm.count_eq $h a)
  let tacs := #[← `(tactic| refine List.perm_iff_count.mpr fun a => ?_)] ++ haves ++
    #[← `(tactic| simp only [List.count_append, List.count_cons, List.count_nil] at *),
      ← `(tactic| omega)]
  `(tactic| ($[$tacs];*))

/-! ## The net of a valid o-derivation -/

/-- **The cells of a valid o-derivation of an apart placement form a correct, connected net on
it**: it is an erasure (`exists_cderiv`), and derivations desequentialise. -/
theorem ODeriv.Of.net {T : ODeriv S} {Θ : Plc} (hA : Θ.Apart) (hT : T.Of Θ) :
    Covers Θ T.cells ∧ Correct Θ T.cells ∧ Connected Θ T.cells := by
  obtain ⟨d, hd⟩ := hT.exists_cderiv
  have hl : (Θ.map Prod.snd).length = (Θ.map Prod.fst).length := by simp
  have hz : (Θ.map Prod.fst).zip (Θ.map Prod.snd) = Θ := by
    rw [← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
  have hc : T.cells = d.cellsAt (Θ.map Prod.snd) := by
    rw [← hd]
    exact CDeriv.cells_erase d _ hl
  have := desequentialises S _ d _ hl (by rw [hz]; exact hA)
  rw [hz, ← hc] at this
  exact this

/-! ## L4, ⅋: a root ⅋ can be made the last rule -/

/-- An axiom's placement has no connective. -/
private theorem isLit_of_ax {c : S.Cell} {ws : List Addr} {Θ : Plc}
    (h : (ODeriv.ax c ws).Of Θ) {e : Formula × Addr} (he : e ∈ Θ) : IsLit e.1 :=
  S.concl_lit c _ (List.of_mem_zip (h.ax_inv.2.symm.subset he)).1

/-- **L4, ⅋**: an o-derivation of an apart placement with a root ⅋ at `x` is equivalent to one
whose last rule is that ⅋. The ⅋ is moved down through ⅋ and ⊗ (C⅋⅋, C⊗⅋). -/
theorem ODeriv.exists_par_last {A B : Formula} {x : Addr} :
    ∀ {T : ODeriv S} {Θ : Plc}, Plc.Apart ((.par A B, x) :: Θ) → T.Of ((.par A B, x) :: Θ) →
      ∃ T₁, (ODeriv.par x T₁).Of ((.par A B, x) :: Θ) ∧ ODeriv.Equiv T (.par x T₁)
  | .ax _ _, _, _, hT => by
      have := isLit_of_ax hT List.mem_cons_self
      simp [IsLit] at this
  | .par y U, Θ, hA, hT => by
      by_cases hxy : y = x
      · subst hxy
        exact ⟨U, hT, .refl _⟩
      obtain ⟨C, D, Θ₁, p, hU⟩ := hT.par_inv
      have hmem : (Formula.par A B, x) ∈ Θ₁ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · exact absurd (congrArg Prod.snd h).symm hxy
        · exact h
      obtain ⟨Θ₂, p₂⟩ : ∃ Θ₂, Θ₁.Perm ((Formula.par A B, x) :: Θ₂) :=
        ⟨_, List.perm_cons_erase hmem⟩
      have q : ((C, y.child .l) :: (D, y.child .r) :: Θ₁).Perm
          ((Formula.par A B, x) :: (C, y.child .l) :: (D, y.child .r) :: Θ₂) := by
        perm_count [p₂]
      have hA' := (hA.perm p).children.perm q
      obtain ⟨U₁, hU₁, e⟩ := ODeriv.exists_par_last hA' (hU.perm q)
      have hU₁' := hU₁.par_inv_of_apart hA'
      have o₁ : (ODeriv.par y (ODeriv.par x U₁)).Of ((.par C D, y) :: (.par A B, x) :: Θ₂) :=
        ODeriv.Of.par (hU₁.perm (by perm_count []))
      have o₂ : (ODeriv.par x (ODeriv.par y U₁)).Of ((.par A B, x) :: (.par C D, y) :: Θ₂) := by
        have k₁ : U₁.Of ((C, y.child .l) :: (D, y.child .r) :: (A, x.child .l) ::
            (B, x.child .r) :: Θ₂) := hU₁'.perm (by perm_count [])
        have k₂ : (ODeriv.par y U₁).Of ((A, x.child .l) :: (B, x.child .r) :: (.par C D, y) ::
            Θ₂) := (ODeriv.Of.par k₁).perm (by perm_count [])
        exact ODeriv.Of.par k₂
      have r₁ : ((Formula.par C D, y) :: (Formula.par A B, x) :: Θ₂).Perm
          ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
      have r₂ : ((Formula.par A B, x) :: (Formula.par C D, y) :: Θ₂).Perm
          ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
      exact ⟨_, o₂.perm r₂, (e.congrPar y).trans
        (.step (.root (o₁.perm r₁) (o₂.perm r₂) (.parPar y x U₁)))⟩
  | .tensor y U₁ U₂, Θ, hA, hT => by
      obtain ⟨C, D, Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv
      have hA₀ : Plc.Apart ((Formula.tensor C D, y) :: (Θ₁ ++ Θ₂)) := hA.perm p
      have hmem : (Formula.par A B, x) ∈ Θ₁ ++ Θ₂ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · cases h
        · exact h
      rcases List.mem_append.1 hmem with hm | hm
      · obtain ⟨Θ₁', p₁⟩ : ∃ Θ₁', Θ₁.Perm ((Formula.par A B, x) :: Θ₁') :=
          ⟨_, List.perm_cons_erase hm⟩
        have q : ((C, y.child .l) :: Θ₁).Perm
            ((Formula.par A B, x) :: (C, y.child .l) :: Θ₁') := by perm_count [p₁]
        have hA₁ := (hA₀.child (List.sublist_append_left _ _) .l).perm q
        obtain ⟨V, hV, e⟩ := ODeriv.exists_par_last hA₁ (h₁.perm q)
        have hV' := hV.par_inv_of_apart hA₁
        have o₁ : (ODeriv.tensor y (ODeriv.par x V) U₂).Of
            ((.tensor C D, y) :: (((.par A B, x) :: Θ₁') ++ Θ₂)) :=
          ODeriv.Of.tensor (hV.perm (by perm_count [])) h₂
        have o₂ : (ODeriv.par x (ODeriv.tensor y V U₂)).Of
            ((.par A B, x) :: (.tensor C D, y) :: (Θ₁' ++ Θ₂)) := by
          have k₁ : V.Of ((C, y.child .l) :: ((A, x.child .l) :: (B, x.child .r) :: Θ₁')) :=
            hV'.perm (by perm_count [])
          have k₂ : (ODeriv.tensor y V U₂).Of ((A, x.child .l) :: (B, x.child .r) ::
              (.tensor C D, y) :: (Θ₁' ++ Θ₂)) :=
            (ODeriv.Of.tensor k₁ h₂).perm (by perm_count [])
          exact ODeriv.Of.par k₂
        have r₁ : ((Formula.tensor C D, y) :: (((Formula.par A B, x) :: Θ₁') ++ Θ₂)).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₁]
        have r₂ : ((Formula.par A B, x) :: (Formula.tensor C D, y) :: (Θ₁' ++ Θ₂)).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₁]
        exact ⟨_, o₂.perm r₂, (e.congrTensorL y U₂).trans
          (.step (.root (o₁.perm r₁) (o₂.perm r₂) (.tensorPar₁ y x V U₂)))⟩
      · obtain ⟨Θ₂', p₂⟩ : ∃ Θ₂', Θ₂.Perm ((Formula.par A B, x) :: Θ₂') :=
          ⟨_, List.perm_cons_erase hm⟩
        have q : ((D, y.child .r) :: Θ₂).Perm
            ((Formula.par A B, x) :: (D, y.child .r) :: Θ₂') := by perm_count [p₂]
        have hA₂ := (hA₀.child (List.sublist_append_right _ _) .r).perm q
        obtain ⟨V, hV, e⟩ := ODeriv.exists_par_last hA₂ (h₂.perm q)
        have hV' := hV.par_inv_of_apart hA₂
        have o₁ : (ODeriv.tensor y U₁ (ODeriv.par x V)).Of
            ((.tensor C D, y) :: (Θ₁ ++ ((.par A B, x) :: Θ₂'))) :=
          ODeriv.Of.tensor h₁ (hV.perm (by perm_count []))
        have o₂ : (ODeriv.par x (ODeriv.tensor y U₁ V)).Of
            ((.par A B, x) :: (.tensor C D, y) :: (Θ₁ ++ Θ₂')) := by
          have k₁ : V.Of ((D, y.child .r) :: ((A, x.child .l) :: (B, x.child .r) :: Θ₂')) :=
            hV'.perm (by perm_count [])
          have k₂ : (ODeriv.tensor y U₁ V).Of ((A, x.child .l) :: (B, x.child .r) ::
              (.tensor C D, y) :: (Θ₁ ++ Θ₂')) :=
            (ODeriv.Of.tensor h₁ k₁).perm (by perm_count [])
          exact ODeriv.Of.par k₂
        have r₁ : ((Formula.tensor C D, y) :: (Θ₁ ++ ((Formula.par A B, x) :: Θ₂'))).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
        have r₂ : ((Formula.par A B, x) :: (Formula.tensor C D, y) :: (Θ₁ ++ Θ₂')).Perm
            ((Formula.par A B, x) :: Θ) := by perm_count [p, p₂]
        exact ⟨_, o₂.perm r₂, (e.congrTensorR y U₁).trans
          (.step (.root (o₁.perm r₁) (o₂.perm r₂) (.tensorPar₂ y x U₁ V)))⟩

/-! ## L4, ⊗: a splitting root ⊗ can be made the last rule -/

/-- A member of a placement at its head, up to order. -/
private theorem exists_perm_cons {e : Formula × Addr} {Θ : Plc} (h : e ∈ Θ) :
    ∃ Θ', Θ.Perm (e :: Θ') :=
  ⟨_, List.perm_cons_erase h⟩

/-- **A ⅋ cannot join the two sides of a splitting ⊗** (the ⅋ case of L4⊗). Walks avoiding the
⊗'s node `x`, from its two premises to the ⅋'s two premises, one each, lift from the ⅋'s premise
placement to its conclusion, where the ⅋'s node joins them. -/
private theorem not_par_across {A B C D : Formula} {x y : Addr} {Φ : Plc}
    {cells : List (PCell S)} (hxy : ¬ y.Below x) (hx : (Formula.tensor A B, x) ∈ Φ)
    (hs : (cgraph ((.par C D, y) :: Φ) cells).SplitsAt (.inr x))
    (h : ((cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells A (x.child .l)) (vtx cells C (y.child .l)) ∧
        (cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells B (x.child .r)) (vtx cells D (y.child .r))) ∨
      ((cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells A (x.child .l)) (vtx cells D (y.child .r)) ∧
        (cgraph ((C, y.child .l) :: (D, y.child .r) :: Φ) cells).ReachAvoid (.inr x)
          (vtx cells B (x.child .r)) (vtx cells C (y.child .l)))) : False := by
  have hne : ∀ s : Side, y.child s ≠ x := fun s e => hxy (by rw [← e]; exact Addr.below_child y s)
  have hv : (Sum.inr x : Addr ⊕ Addr) ≠ .inr y := fun e => hxy (by
    rw [Sum.inr.inj e]
    exact Addr.below_refl y)
  have hj := par_joins (Θ := Φ) hv (vtx_ne_inr (cells := cells) (D := C) (hne .l)).symm
    (vtx_ne_inr (cells := cells) (D := D) (hne .r)).symm
  have hocc : (Formula.tensor A B, x) ∈ Plc.occs ((Formula.par C D, y) :: Φ) :=
    Plc.mem_occs.2 ⟨_, List.mem_cons_of_mem _ hx, self_mem_occs _ _⟩
  refine not_reachAvoid_of_splitsAt hocc hs ?_
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact reachAvoid_trans (reachAvoid_unpar h₁)
      (reachAvoid_trans hj (reachAvoid_symm (reachAvoid_unpar h₂)))
  · exact reachAvoid_trans (reachAvoid_unpar h₁)
      (reachAvoid_trans (reachAvoid_symm hj) (reachAvoid_symm (reachAvoid_unpar h₂)))

/-- **L4, ⊗**: an o-derivation of an apart placement with a root ⊗ at `x` that splits its coloured
graph is equivalent to one whose last rule is that ⊗. The ⊗ is moved down through ⊗ (C⊗⊗, which
always applies) and through ⅋ (C⅋⊗: the ⅋'s premises lie on one side of `x`, since otherwise the ⅋
would join the two sides, `not_par_across`). -/
theorem ODeriv.exists_tensor_last {A B : Formula} {x : Addr} :
    ∀ {T : ODeriv S} {Θ : Plc}, Plc.Apart ((.tensor A B, x) :: Θ) →
      T.Of ((.tensor A B, x) :: Θ) →
      (cgraph ((.tensor A B, x) :: Θ) T.cells).SplitsAt (.inr x) →
      ∃ T₁ T₂, (ODeriv.tensor x T₁ T₂).Of ((.tensor A B, x) :: Θ) ∧
        ODeriv.Equiv T (.tensor x T₁ T₂)
  | .ax _ _, _, _, hT, _ => by
      have := isLit_of_ax hT List.mem_cons_self
      simp [IsLit] at this
  | .par y U, Θ, hA, hT, hs => by
      obtain ⟨C, D, Θ₁, p, hU⟩ := hT.par_inv
      have hmem : (Formula.tensor A B, x) ∈ Θ₁ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · cases h
        · exact h
      obtain ⟨Θ₂, p₂⟩ := exists_perm_cons hmem
      have q : ((C, y.child .l) :: (D, y.child .r) :: Θ₁).Perm
          ((Formula.tensor A B, x) :: (C, y.child .l) :: (D, y.child .r) :: Θ₂) := by
        perm_count [p₂]
      have hA₀ : Plc.Apart ((Formula.par C D, y) :: Θ₁) := hA.perm p
      have hA' := hA₀.children.perm q
      have hs' : (cgraph ((Formula.tensor A B, x) :: (C, y.child .l) :: (D, y.child .r) :: Θ₂)
          U.cells).SplitsAt (.inr x) :=
        LocallyColouredGraph.splitsAt_of_perm (cgraph_perm _ q)
          (splitsAt_unpar (LocallyColouredGraph.splitsAt_of_perm (cgraph_perm _ p) hs))
      obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA' (hU.perm q) hs'
      obtain ⟨P₁, P₂, pP, hV₁, hV₂⟩ := hV.tensor_inv_of_apart hA'
      have o₁ : (ODeriv.par y (ODeriv.tensor x V₁ V₂)).Of
          ((.par C D, y) :: (.tensor A B, x) :: Θ₂) :=
        ODeriv.Of.par (hV.perm (by perm_count []))
      have r₁ : ((Formula.par C D, y) :: (Formula.tensor A B, x) :: Θ₂).Perm
          ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂]
      -- the sides of the ⊗ at `x`, and the ⅋'s two premises
      have hAP : Plc.Apart ((Formula.tensor A B, x) :: (P₁ ++ P₂)) := hA'.perm (pP.cons _)
      have n₁ := hV₁.net (hAP.child (List.sublist_append_left _ _) .l)
      have n₂ := hV₂.net (hAP.child (List.sublist_append_right _ _) .r)
      obtain ⟨-, -, -, hel, her⟩ := tensor_sides hAP n₁.1 n₁.2.2 n₂.1 n₂.2.2
      have hPΦ : ((Formula.tensor A B, x) :: (P₁ ++ P₂)).Perm
          ((C, y.child .l) :: (D, y.child .r) :: (Formula.tensor A B, x) :: Θ₂) := by
        perm_count [pP]
      have hnd : (U.cells.flatMap PCell.addrs).Nodup := (hT.net hA).1.addrs_nodup hA
      have hsΦ : (cgraph ((Formula.par C D, y) :: (Formula.tensor A B, x) :: Θ₂)
          (V₁.cells ++ V₂.cells)).SplitsAt (.inr x) := by
        have h := LocallyColouredGraph.splitsAt_of_perm (cgraph_perm U.cells r₁.symm) hs
        rwa [cgraph_perm_cells hnd (e.cells_perm : U.cells.Perm (V₁.cells ++ V₂.cells))] at h
      have hxy : ¬ y.Below x := ((Plc.apart_cons.1 hA₀).1 _ hmem).1
      have hCD : (C, y.child .l) ≠ (D, y.child .r) := fun h =>
        Addr.Side.l_ne_r (Addr.child_inj (congrArg Prod.snd h)).2
      have hC : (C, y.child .l) ∈ P₁ ++ P₂ := pP.subset List.mem_cons_self
      have hD : (D, y.child .r) ∈ P₁ ++ P₂ := pP.subset (List.mem_cons_of_mem _ List.mem_cons_self)
      rcases List.mem_append.1 hC with hC | hC <;> rcases List.mem_append.1 hD with hD | hD
      · -- both premises of the ⅋ in the left premise of the ⊗: C⅋⊗ there
        obtain ⟨P₁'', pp₁⟩ := exists_perm_cons hC
        obtain ⟨P₁', pp₂⟩ := exists_perm_cons
          ((List.mem_cons.1 (pp₁.subset hD)).resolve_left (Ne.symm hCD))
        have k₁ : V₁.Of ((C, y.child .l) :: (D, y.child .r) :: (A, x.child .l) :: P₁') :=
          hV₁.perm (by perm_count [pp₁, pp₂])
        have k₂ : (ODeriv.par y V₁).Of ((A, x.child .l) :: (.par C D, y) :: P₁') :=
          (ODeriv.Of.par k₁).perm (by perm_count [])
        have o₂ : (ODeriv.tensor x (ODeriv.par y V₁) V₂).Of
            ((.tensor A B, x) :: (((.par C D, y) :: P₁') ++ P₂)) :=
          ODeriv.Of.tensor k₂ hV₂
        have r₂ : ((Formula.tensor A B, x) :: (((Formula.par C D, y) :: P₁') ++ P₂)).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp₁, pp₂]
        exact ⟨_, _, o₂.perm r₂, (e.congrPar y).trans
          (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorPar₁ x y V₁ V₂))))⟩
      · -- the ⅋'s premises on the two sides: impossible
        exact (not_par_across hxy List.mem_cons_self hsΦ
          (.inl ⟨LocallyColouredGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (hel _ hC),
            LocallyColouredGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (her _ hD)⟩)).elim
      · exact (not_par_across hxy List.mem_cons_self hsΦ
          (.inr ⟨LocallyColouredGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (hel _ hD),
            LocallyColouredGraph.reachAvoid_of_perm (cgraph_perm _ hPΦ) (her _ hC)⟩)).elim
      · -- both premises of the ⅋ in the right premise of the ⊗: C⅋⊗ there
        obtain ⟨P₂'', pp₁⟩ := exists_perm_cons hC
        obtain ⟨P₂', pp₂⟩ := exists_perm_cons
          ((List.mem_cons.1 (pp₁.subset hD)).resolve_left (Ne.symm hCD))
        have k₁ : V₂.Of ((C, y.child .l) :: (D, y.child .r) :: (B, x.child .r) :: P₂') :=
          hV₂.perm (by perm_count [pp₁, pp₂])
        have k₂ : (ODeriv.par y V₂).Of ((B, x.child .r) :: (.par C D, y) :: P₂') :=
          (ODeriv.Of.par k₁).perm (by perm_count [])
        have o₂ : (ODeriv.tensor x V₁ (ODeriv.par y V₂)).Of
            ((.tensor A B, x) :: (P₁ ++ ((.par C D, y) :: P₂'))) :=
          ODeriv.Of.tensor hV₁ k₂
        have r₂ : ((Formula.tensor A B, x) :: (P₁ ++ ((Formula.par C D, y) :: P₂'))).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp₁, pp₂]
        exact ⟨_, _, o₂.perm r₂, (e.congrPar y).trans
          (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorPar₂ x y V₁ V₂))))⟩
  | .tensor y U₁ U₂, Θ, hA, hT, hs => by
      by_cases hxy : y = x
      · subst hxy
        exact ⟨U₁, U₂, hT, .refl _⟩
      obtain ⟨C, D, Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv
      have hA₀ : Plc.Apart ((Formula.tensor C D, y) :: (Θ₁ ++ Θ₂)) := hA.perm p
      have hA₁ : Plc.Apart ((C, y.child .l) :: Θ₁) := hA₀.child (List.sublist_append_left _ _) .l
      have hA₂ : Plc.Apart ((D, y.child .r) :: Θ₂) := hA₀.child (List.sublist_append_right _ _) .r
      have hs₀ : (cgraph ((Formula.tensor C D, y) :: (Θ₁ ++ Θ₂)) (U₁.cells ++ U₂.cells)).SplitsAt
          (.inr x) := LocallyColouredGraph.splitsAt_of_perm (cgraph_perm _ p) hs
      obtain ⟨hs₁, hs₂⟩ := splitsAt_untensor hA₀ (h₁.net hA₁).1 hs₀
      have hmem : (Formula.tensor A B, x) ∈ Θ₁ ++ Θ₂ := by
        rcases List.mem_cons.1 (p.subset List.mem_cons_self) with h | h
        · exact absurd (congrArg Prod.snd h).symm hxy
        · exact h
      rcases List.mem_append.1 hmem with hm | hm
      · -- the ⊗ at `x` in the left premise of the ⊗ at `y`
        obtain ⟨Θ₁', p₁⟩ := exists_perm_cons hm
        have q : ((C, y.child .l) :: Θ₁).Perm ((Formula.tensor A B, x) :: (C, y.child .l) :: Θ₁') :=
          by perm_count [p₁]
        have hA₁' := hA₁.perm q
        obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA₁' (h₁.perm q)
          (LocallyColouredGraph.splitsAt_of_perm (cgraph_perm _ q) hs₁)
        obtain ⟨P₁, P₂, pP, hV₁, hV₂⟩ := hV.tensor_inv_of_apart hA₁'
        have o₁ : (ODeriv.tensor y (ODeriv.tensor x V₁ V₂) U₂).Of
            ((.tensor C D, y) :: (((.tensor A B, x) :: Θ₁') ++ Θ₂)) :=
          ODeriv.Of.tensor (hV.perm (by perm_count [])) h₂
        have r₁ : ((Formula.tensor C D, y) :: (((Formula.tensor A B, x) :: Θ₁') ++ Θ₂)).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₁]
        rcases List.mem_append.1 (pP.subset List.mem_cons_self) with hC | hC
        · -- `y·l` with the left premise of `x`: C⊗⊗ ₁₁
          obtain ⟨P₁', pp⟩ := exists_perm_cons hC
          have k₁ : V₁.Of ((C, y.child .l) :: ((A, x.child .l) :: P₁')) :=
            hV₁.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y V₁ U₂).Of
              ((A, x.child .l) :: ((.tensor C D, y) :: (P₁' ++ Θ₂))) :=
            (ODeriv.Of.tensor k₁ h₂).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x (ODeriv.tensor y V₁ U₂) V₂).Of
              ((.tensor A B, x) :: (((.tensor C D, y) :: (P₁' ++ Θ₂)) ++ P₂)) :=
            ODeriv.Of.tensor k₂ hV₂
          have r₂ : ((Formula.tensor A B, x) :: (((Formula.tensor C D, y) :: (P₁' ++ Θ₂)) ++
              P₂)).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₁, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorL y U₂).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₁₁ x y V₁ U₂ V₂))))⟩
        · -- `y·l` with the right premise of `x`: C⊗⊗ ₂₁
          obtain ⟨P₂', pp⟩ := exists_perm_cons hC
          have k₁ : V₂.Of ((C, y.child .l) :: ((B, x.child .r) :: P₂')) :=
            hV₂.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y V₂ U₂).Of
              ((B, x.child .r) :: ((.tensor C D, y) :: (P₂' ++ Θ₂))) :=
            (ODeriv.Of.tensor k₁ h₂).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x V₁ (ODeriv.tensor y V₂ U₂)).Of
              ((.tensor A B, x) :: (P₁ ++ ((.tensor C D, y) :: (P₂' ++ Θ₂)))) :=
            ODeriv.Of.tensor hV₁ k₂
          have r₂ : ((Formula.tensor A B, x) :: (P₁ ++ ((Formula.tensor C D, y) ::
              (P₂' ++ Θ₂)))).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₁, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorL y U₂).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₂₁ x y V₂ U₂ V₁))))⟩
      · -- the ⊗ at `x` in the right premise of the ⊗ at `y`
        obtain ⟨Θ₂', p₂⟩ := exists_perm_cons hm
        have q : ((D, y.child .r) :: Θ₂).Perm ((Formula.tensor A B, x) :: (D, y.child .r) :: Θ₂') :=
          by perm_count [p₂]
        have hA₂' := hA₂.perm q
        obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA₂' (h₂.perm q)
          (LocallyColouredGraph.splitsAt_of_perm (cgraph_perm _ q) hs₂)
        obtain ⟨P₁, P₂, pP, hV₁, hV₂⟩ := hV.tensor_inv_of_apart hA₂'
        have o₁ : (ODeriv.tensor y U₁ (ODeriv.tensor x V₁ V₂)).Of
            ((.tensor C D, y) :: (Θ₁ ++ ((.tensor A B, x) :: Θ₂'))) :=
          ODeriv.Of.tensor h₁ (hV.perm (by perm_count []))
        have r₁ : ((Formula.tensor C D, y) :: (Θ₁ ++ ((Formula.tensor A B, x) :: Θ₂'))).Perm
            ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂]
        rcases List.mem_append.1 (pP.subset List.mem_cons_self) with hD | hD
        · -- `y·r` with the left premise of `x`: C⊗⊗ ₁₂
          obtain ⟨P₁', pp⟩ := exists_perm_cons hD
          have k₁ : V₁.Of ((D, y.child .r) :: ((A, x.child .l) :: P₁')) :=
            hV₁.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y U₁ V₁).Of
              ((A, x.child .l) :: ((.tensor C D, y) :: (Θ₁ ++ P₁'))) :=
            (ODeriv.Of.tensor h₁ k₁).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x (ODeriv.tensor y U₁ V₁) V₂).Of
              ((.tensor A B, x) :: (((.tensor C D, y) :: (Θ₁ ++ P₁')) ++ P₂)) :=
            ODeriv.Of.tensor k₂ hV₂
          have r₂ : ((Formula.tensor A B, x) :: (((Formula.tensor C D, y) :: (Θ₁ ++ P₁')) ++
              P₂)).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorR y U₁).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₁₂ x y U₁ V₁ V₂))))⟩
        · -- `y·r` with the right premise of `x`: C⊗⊗ ₂₂
          obtain ⟨P₂', pp⟩ := exists_perm_cons hD
          have k₁ : V₂.Of ((D, y.child .r) :: ((B, x.child .r) :: P₂')) :=
            hV₂.perm (by perm_count [pp])
          have k₂ : (ODeriv.tensor y U₁ V₂).Of
              ((B, x.child .r) :: ((.tensor C D, y) :: (Θ₁ ++ P₂'))) :=
            (ODeriv.Of.tensor h₁ k₁).perm (by perm_count [])
          have o₂ : (ODeriv.tensor x V₁ (ODeriv.tensor y U₁ V₂)).Of
              ((.tensor A B, x) :: (P₁ ++ ((.tensor C D, y) :: (Θ₁ ++ P₂')))) :=
            ODeriv.Of.tensor hV₁ k₂
          have r₂ : ((Formula.tensor A B, x) :: (P₁ ++ ((Formula.tensor C D, y) ::
              (Θ₁ ++ P₂')))).Perm ((Formula.tensor A B, x) :: Θ) := by perm_count [p, p₂, pP, pp]
          exact ⟨_, _, o₂.perm r₂, (e.congrTensorR y U₁).trans
            (.symm (.step (.root (o₂.perm r₂) (o₁.perm r₁) (.tensorTensor₂₂ x y U₁ V₂ V₁))))⟩

/-! ## L2: a root ⊗ determines its premises -/

/-- Cells with pairwise distinct addresses, none empty, are pairwise distinct. -/
private theorem nodup_of_addrs_nodup : ∀ {cells : List (PCell S)},
    (cells.flatMap PCell.addrs).Nodup → (∀ c ∈ cells, c.addrs ≠ []) → cells.Nodup
  | [], _, _ => List.nodup_nil
  | c :: cs, hnd, hne => by
      rw [List.flatMap_cons, List.nodup_append] at hnd
      refine List.nodup_cons.2 ⟨fun hc => ?_,
        nodup_of_addrs_nodup hnd.2.1 fun c' h => hne c' (List.mem_cons_of_mem _ h)⟩
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hne c List.mem_cons_self)
      exact hnd.2.2 a ha a (List.mem_flatMap.2 ⟨c, hc, ha⟩) rfl

/-- **L2**: two o-derivations of one apart placement, with a root ⊗ at `x` and the same cells up
to order, have premises with the same placements and the same cells up to order. The premises'
cells and formulas are the two sides of `x` in the coloured graph (`tensor_sides_iff`), which the
placement and the cells determine. -/
theorem ODeriv.tensor_premises_eq {A B : Formula} {x : Addr} {Θ : Plc} {T₁ T₂ T₁' T₂' : ODeriv S}
    (hA : Plc.Apart ((.tensor A B, x) :: Θ))
    (hT : (ODeriv.tensor x T₁ T₂).Of ((.tensor A B, x) :: Θ))
    (hT' : (ODeriv.tensor x T₁' T₂').Of ((.tensor A B, x) :: Θ))
    (hc : (T₁.cells ++ T₂.cells).Perm (T₁'.cells ++ T₂'.cells)) :
    ∃ Θ₁ Θ₂, Θ.Perm (Θ₁ ++ Θ₂) ∧ T₁.Of ((A, x.child .l) :: Θ₁) ∧
      T₁'.Of ((A, x.child .l) :: Θ₁) ∧ T₂.Of ((B, x.child .r) :: Θ₂) ∧
      T₂'.Of ((B, x.child .r) :: Θ₂) ∧ T₁.cells.Perm T₁'.cells ∧ T₂.cells.Perm T₂'.cells := by
  obtain ⟨Θ₁, Θ₂, p, h₁, h₂⟩ := hT.tensor_inv_of_apart hA
  obtain ⟨Θ₁', Θ₂', p', h₁', h₂'⟩ := hT'.tensor_inv_of_apart hA
  have hA₀ : Plc.Apart ((Formula.tensor A B, x) :: (Θ₁ ++ Θ₂)) := hA.perm (p.cons _)
  have hA₀' : Plc.Apart ((Formula.tensor A B, x) :: (Θ₁' ++ Θ₂')) := hA.perm (p'.cons _)
  have n₁ := h₁.net (hA₀.child (List.sublist_append_left _ _) .l)
  have n₂ := h₂.net (hA₀.child (List.sublist_append_right _ _) .r)
  have n₁' := h₁'.net (hA₀'.child (List.sublist_append_left _ _) .l)
  have n₂' := h₂'.net (hA₀'.child (List.sublist_append_right _ _) .r)
  obtain ⟨c₁, -, e₁, -⟩ := tensor_sides_iff hA₀ n₁.1 n₁.2.2 n₂.1 n₂.2.2
  obtain ⟨c₁', -, e₁', -⟩ := tensor_sides_iff hA₀' n₁'.1 n₁'.2.2 n₂'.1 n₂'.2.2
  have hcov := Covers.append n₁.1 n₂.1
  have hcov' := Covers.append n₁'.1 n₂'.1
  have hnd := hcov.addrs_nodup hA₀.tensor_premises
  have hnd' := hcov'.addrs_nodup hA₀'.tensor_premises
  have pΘ : (Θ₁ ++ Θ₂).Perm (Θ₁' ++ Θ₂') := p.symm.trans p'
  -- the left sides of the two decompositions are one side
  have side : ∀ z, tensorSide (Θ₁ ++ Θ₂) (T₁.cells ++ T₂.cells) A B x .l z ↔
      tensorSide (Θ₁' ++ Θ₂') (T₁'.cells ++ T₂'.cells) A B x .l z :=
    fun z => ⟨tensorSide_perm hnd hc pΘ, tensorSide_perm hnd' hc.symm pΘ.symm⟩
  have hv : ∀ (D : Formula) (u : Addr),
      vtx (T₁.cells ++ T₂.cells) D u = vtx (T₁'.cells ++ T₂'.cells) D u :=
    fun _ u => vtx_congr fun _ => holder_perm hnd hc u
  -- the left premises' cells
  have hnc := nodup_of_addrs_nodup hnd fun c hc' => hcov.addrs_ne_nil hc'
  have hnc' := nodup_of_addrs_nodup hnd' fun c hc' => hcov'.addrs_ne_nil hc'
  have q₁ : T₁.cells.Perm T₁'.cells := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.1 hnc).1
      (List.nodup_append.1 hnc').1).2 fun c => ⟨fun h => ?_, fun h => ?_⟩
    · exact (c₁' c (hc.subset (List.mem_append_left _ h))).1
        ((side _).1 ((c₁ c (List.mem_append_left _ h)).2 h))
    · exact (c₁ c (hc.symm.subset (List.mem_append_left _ h))).1
        ((side _).2 ((c₁' c (List.mem_append_left _ h)).2 h))
  -- the left premises' formulas
  have hnΘ : (Θ₁ ++ Θ₂).Nodup := (hA₀.of_cons).nodup
  have hnΘ' : (Θ₁' ++ Θ₂').Nodup := (hA₀'.of_cons).nodup
  have q₂ : Θ₁.Perm Θ₁' := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_append.1 hnΘ).1
      (List.nodup_append.1 hnΘ').1).2 fun e => ⟨fun h => ?_, fun h => ?_⟩
    · refine (e₁' e (pΘ.subset (List.mem_append_left _ h))).1 ?_
      rw [← hv]
      exact (side _).1 ((e₁ e (List.mem_append_left _ h)).2 h)
    · refine (e₁ e (pΘ.symm.subset (List.mem_append_left _ h))).1 ?_
      rw [hv]
      exact (side _).2 ((e₁' e (List.mem_append_left _ h)).2 h)
  -- the right premises, by cancellation
  have q₃ : Θ₂.Perm Θ₂' :=
    (List.perm_append_left_iff Θ₁).1 (pΘ.trans (q₂.symm.append_right _))
  have q₄ : T₂.cells.Perm T₂'.cells :=
    (List.perm_append_left_iff T₁.cells).1 (hc.trans (q₁.symm.append_right _))
  exact ⟨Θ₁, Θ₂, p, h₁, h₁'.perm (q₂.symm.cons _), h₂, h₂'.perm (q₃.symm.cons _), q₁, q₄⟩

/-! ## Theorem K -/

/-- **Theorem K, ⟹**: two o-derivations of one apart placement with the same cells, up to order,
are related by the commutations. By induction on the second: its last
rule is made the first's last rule, by L4⅋ (`exists_par_last`) or L4⊗ (`exists_tensor_last`, the ⊗
splitting by `tensor_sides`); the premises then have the same placements and cells (L2,
`tensor_premises_eq`). An axiom's placement has no connective, so both are that axiom. -/
theorem ODeriv.equiv_of_cells_perm : ∀ {T' T : ODeriv S} {Θ : Plc}, Θ.Apart → T.Of Θ →
    T'.Of Θ → T.cells.Perm T'.cells → ODeriv.Equiv T T'
  | .ax _ _, T, _, _, hT, hT', hc => by
      cases T with
      | ax c₀ ws₀ =>
          cases List.singleton_perm_singleton.1 hc
          exact .refl _
      | par y U =>
          obtain ⟨C, D, Θ₀, p, -⟩ := hT.par_inv
          have := isLit_of_ax hT' (p.symm.subset List.mem_cons_self)
          simp [IsLit] at this
      | tensor y U₁ U₂ =>
          obtain ⟨C, D, Θ₁, Θ₂, p, -, -⟩ := hT.tensor_inv
          have := isLit_of_ax hT' (p.symm.subset List.mem_cons_self)
          simp [IsLit] at this
  | .par x U', T, _, hA, hT, hT', hc => by
      obtain ⟨A, B, Θ₀, p, hU'⟩ := hT'.par_inv
      have hA₀ : Plc.Apart ((Formula.par A B, x) :: Θ₀) := hA.perm p
      obtain ⟨U, hU, e⟩ := ODeriv.exists_par_last hA₀ (hT.perm p)
      exact e.trans (ODeriv.Equiv.congrPar x (ODeriv.equiv_of_cells_perm hA₀.children
        (hU.par_inv_of_apart hA₀) hU' (e.cells_perm.symm.trans hc)))
  | .tensor x U₁' U₂', T, _, hA, hT, hT', hc => by
      obtain ⟨A, B, Θ₁, Θ₂, p, h₁', h₂'⟩ := hT'.tensor_inv
      have hA₀ : Plc.Apart ((Formula.tensor A B, x) :: (Θ₁ ++ Θ₂)) := hA.perm p
      have n₁ := h₁'.net (hA₀.child (List.sublist_append_left _ _) .l)
      have n₂ := h₂'.net (hA₀.child (List.sublist_append_right _ _) .r)
      obtain ⟨hs, -⟩ := tensor_sides hA₀ n₁.1 n₁.2.2 n₂.1 n₂.2.2
      have hnd := (Covers.append n₁.1 n₂.1).addrs_nodup hA₀.tensor_premises
      have hc' : (U₁'.cells ++ U₂'.cells).Perm T.cells := hc.symm
      rw [cgraph_perm_cells hnd hc'] at hs
      obtain ⟨V₁, V₂, hV, e⟩ := ODeriv.exists_tensor_last hA₀ (hT.perm p) hs
      obtain ⟨Φ₁, Φ₂, pΦ, hV₁, hU₁', hV₂, hU₂', c₁, c₂⟩ :=
        ODeriv.tensor_premises_eq hA₀ hV (ODeriv.Of.tensor h₁' h₂') (e.cells_perm.symm.trans hc)
      have hA₁ : Plc.Apart ((Formula.tensor A B, x) :: (Φ₁ ++ Φ₂)) := hA₀.perm (pΦ.cons _)
      exact e.trans (ODeriv.Equiv.congrTensor x
        (ODeriv.equiv_of_cells_perm (hA₁.child (List.sublist_append_left _ _) .l) hV₁ hU₁' c₁)
        (ODeriv.equiv_of_cells_perm (hA₁.child (List.sublist_append_right _ _) .r) hV₂ hU₂' c₂))

/-- **Theorem K, the commutation layer**: two o-derivations of one apart placement have the same
placed cells, up to order, exactly when they are related by the MLL commutations. -/
theorem commutationLayer : CommutationLayer := fun _ _ hA _ _ hT hT' =>
  ⟨ODeriv.equiv_of_cells_perm hA hT hT', ODeriv.Equiv.cells_perm⟩

end TranscendentalSyntax.MLL.CellNets
