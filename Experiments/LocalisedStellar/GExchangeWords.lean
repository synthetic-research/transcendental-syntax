import Experiments.LocalisedStellar.GeneralisedAxiomSyntax
import TranscendentalSyntax.CoxeterPresentation

/-!
# The localised stellar model: exchanges at any position, their words, and the cut-form of G

**Exchanges at any position.** The calculus G exchanges two adjacent formulas by `GDeriv.exch Γ`.
- **At a position** (`GDeriv.exchAt i`): the exchange at positions `i` and `i + 1`, total, as the
  cell derivations' `CDeriv.exchAt`. When `i + 1` is not a position it leaves the derivation
  alone, read over an equal list (`GDeriv.cast`).
- **Words** (`GDeriv.exchWord V`): the exchanges of a word of letters (`Coxeter.Word`), in
  functional order, acting on the conclusion by `Coxeter.swapWord`.
- All of these keep cut-freeness (`GDeriv.cutFree_cast`, `GDeriv.cutFree_exchAt`,
  `GDeriv.cutFree_exchWord`).

**Their permutations.** An exchange at a position permutes the conclusion by the adjacent
exchange `exchIso` (`swapIso`), and a word by the composite of its letters' permutations, the last
letter first (`wordIso`).
- A permutation of lists (`ListIso`) is its entries with their new positions
  (`ListIso.pos_eq_zip`), and two permutations of one list with the same new positions have the
  same entries (`ListIso.pos_eq_of_snd`).
- The new positions of an exchange are the positions, exchanged (`snd_exchIso`, `snd_swapIso`).
  Those of a word are the positions, acted on by the reversed word (`snd_wordIso`).
- **Every permutation is the permutation of a word** (`exists_wordIso`): bubble sort
  (`Coxeter.exists_word`) on the new positions, reversed. `wordOf σ` is such a word, chosen
  (`wordOf_spec`).

**The cut-form** (`cutForm`). The cut of `d₁ : ⊢ Δ₁, A, Δ₂` and `d₂ : ⊢ Ψ₁, A^⊥, Ψ₂`, with the
cut formulas brought to the front by the words `[0, …, |Δ₁| − 1]` and `[0, …, |Ψ₁| − 1]`
(`Coxeter.swapWord_front`), read over `Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂`. The front permutation (`frontIso`)
keeps the cut entry (`frontIso_cut`), and the permutation that the two front permutations induce
on the cut's conclusion is the identity (`cutSum_frontIso`).

Everything here is syntax: G's derivations and permutations of lists, with no constellation, no
net and no execution. The module imports `LocalisedStellar.GeneralisedAxiomSyntax` and the main
library's `CoxeterPresentation` only. The cut reductions that use the cut-form are in
`LocalisedStellar.GCutReductions`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. The calculus G is not in the sources.

**The proof** (#58 issuecomment-7174374706, the exchange words and the cut-form of the
compositional correspondence; issuecomment-7177034257, their use in cut elimination).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GeneralisedAxiomSyntax` and `LocalisedStellar.StarPolycategoryLaws`, and the
main library's `CoxeterPresentation` and `CoxeterWords`, through their theorems.

**Changes from the research proofs.** The exchange words, the permutations of positions, the
cut-form and `wordOf` of the probe `Probe/PolycategoryCorrespondence.lean`, of branch
`research/c3-v0-multiplicative` at a415129, unchanged but for these:
- three lemmas about words alone, `swapAt_range`, `swapWord_front` and `swapWord_reverse_front`,
  are in the main library's `CoxeterPresentation`, in the namespace `Coxeter`, by the role rule;
- `Coxeter.take_append_getElem` is `main`'s `Coxeter.take_append_getElem_cons_getElem_cons_drop`
  (promotion package 6's name), and the probe's `map_snd_zipIdx` is core's `List.zipIdx_map_snd`;
- one docstring no longer cites a research note, and two lines are rewrapped.

The rest of that probe, the compositional correspondence, is not here: its static parts are
promotion package 8's later PRs, and the rest is a research record.

**Scope.** G's derivations with cut and permutations of lists; syntax only, with no `hMGU`. MLL
without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-! ## Exchanges at any position, words of exchanges, and their permutations -/

section Words

/-- **A derivation, read over an equal list.** -/
def GDeriv.cast {L L' : List Formula} (h : L = L') (d : GDeriv L) : GDeriv L' := h ▸ d

theorem GDeriv.cutFree_cast {L L' : List Formula} (h : L = L') {d : GDeriv L} (hd : d.CutFree) :
    (d.cast h).CutFree := by
  subst h
  exact hd

/-- **The exchange at positions `i` and `i + 1`**, total, as `CDeriv.exchAt`: the rule
`exch (L.take i)` when `i + 1 < L.length`, read over equal lists; `d` otherwise. -/
def GDeriv.exchAt (i : Nat) {L : List Formula} (d : GDeriv L) : GDeriv (Coxeter.swapAt i L) :=
  if h : i + 1 < L.length then
    (GDeriv.exch (L.take i)
        (d.cast (Coxeter.take_append_getElem_cons_getElem_cons_drop h).symm)).cast
      (Coxeter.swapAt_eq_take_append h).symm
  else d.cast (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm

theorem GDeriv.cutFree_exchAt (i : Nat) {L : List Formula} {d : GDeriv L} (hd : d.CutFree) :
    (d.exchAt i).CutFree := by
  unfold GDeriv.exchAt
  split
  · exact GDeriv.cutFree_cast _ (show (GDeriv.exch _ _).CutFree from GDeriv.cutFree_cast _ hd)
  · exact GDeriv.cutFree_cast _ hd

/-- **A word of exchanges**, in functional order: `exchWord (i :: V) d = exchAt i (exchWord V d)`,
as `CDeriv.exchWord`. -/
def GDeriv.exchWord : (V : Coxeter.Word) → {L : List Formula} → GDeriv L →
    GDeriv (Coxeter.swapWord V L)
  | [], _, d => d
  | i :: V, _, d => (d.exchWord V).exchAt i

theorem GDeriv.cutFree_exchWord : ∀ (V : Coxeter.Word) {L : List Formula} {d : GDeriv L},
    d.CutFree → (d.exchWord V).CutFree
  | [], _, _, hd => hd
  | i :: V, _, _, hd => GDeriv.cutFree_exchAt i (GDeriv.cutFree_exchWord V hd)

/-- **The permutation of the exchange at `i` and `i + 1`**: `exchIso` when `i + 1 < L.length`,
read over equal lists; the identity otherwise. -/
def swapIso (i : Nat) (L : List Formula) : ListIso L (Coxeter.swapAt i L) :=
  if h : i + 1 < L.length then
    ((ListIso.ofEq (Coxeter.take_append_getElem_cons_getElem_cons_drop h).symm).trans
      (exchIso (L.take i) L[i] L[i + 1] (L.drop (i + 2)))).trans
      (ListIso.ofEq (Coxeter.swapAt_eq_take_append h).symm)
  else ListIso.ofEq (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm

/-- **The permutation of a word**: the permutations of its letters, the last letter first. -/
def wordIso : (V : Coxeter.Word) → (L : List Formula) → ListIso L (Coxeter.swapWord V L)
  | [], L => ListIso.refl L
  | i :: V, L => (wordIso V L).trans (swapIso i (Coxeter.swapWord V L))

end Words

/-! ## Permutations of positions -/

section Positions

/-- **A permutation is its entries with their new positions.** -/
theorem ListIso.pos_eq_zip {Γ Γ' : List Formula} (σ : ListIso Γ Γ') :
    σ.pos = Γ.zip (σ.pos.map Prod.snd) := by
  conv => lhs; rw [← List.zip_unzip σ.pos]
  rw [List.unzip_fst, List.unzip_snd, σ.fst]

/-- **Two permutations of `Γ` with the same new positions have the same entries.** -/
theorem ListIso.pos_eq_of_snd {Γ Γ₁ Γ₂ : List Formula} (σ : ListIso Γ Γ₁) (τ : ListIso Γ Γ₂)
    (h : σ.pos.map Prod.snd = τ.pos.map Prod.snd) : σ.pos = τ.pos := by
  rw [σ.pos_eq_zip, τ.pos_eq_zip, h]

/-- **The new positions are positions of the target.** -/
theorem ListIso.lt_of_mem {Γ Γ' : List Formula} (σ : ListIso Γ Γ') {c : Formula × Nat}
    (hc : c ∈ σ.pos) : c.2 < Γ'.length := by
  have := List.mem_zipIdx (σ.perm.subset hc)
  omega

theorem ListIso.length_pos {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : σ.pos.length = Γ.length := by
  simpa using congrArg List.length σ.fst

theorem ListIso.length_eq {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : Γ.length = Γ'.length := by
  rw [← σ.length_pos, σ.perm.length_eq, List.length_zipIdx]

theorem snd_zipIdx (Γ : List Formula) : Γ.zipIdx.map Prod.snd = List.range Γ.length := by
  rw [List.zipIdx_map_snd, List.range_eq_range']

/-- **Composing renames the new positions through the second permutation.** -/
theorem ListIso.snd_trans {Γ Γ' Γ'' : List Formula} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'') :
    (σ.trans τ).pos.map Prod.snd =
      (σ.pos.map Prod.snd).map fun k => ((τ.pos.map Prod.snd)[k]?).getD 0 := by
  show (σ.pos.map (ListIso.renameBy τ.pos)).map Prod.snd = _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp [ListIso.renameBy, List.getElem?_map]

/-- **Renaming through the positions themselves changes nothing.** -/
theorem map_getD_range {l : List Nat} {n : Nat} (h : ∀ k ∈ l, k < n) :
    l.map (fun k => ((List.range n)[k]?).getD 0) = l := by
  conv => rhs; rw [← List.map_id l]
  refine List.map_congr_left fun k hk => ?_
  rw [List.getElem?_range (h k hk)]
  rfl

/-- **Renaming the positions through a list of their length is that list.** -/
theorem range_map_getD (P : List Nat) :
    (List.range P.length).map (fun k => (P[k]?).getD 0) = P := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem?_eq_getElem h₂]

/-- **A permutation followed by an identity of lists keeps its entries.** -/
theorem ListIso.pos_trans_ofEq {Γ Γ' Γ'' : List Formula} (σ : ListIso Γ Γ') (h : Γ' = Γ'') :
    (σ.trans (ListIso.ofEq h)).pos = σ.pos := by
  apply ListIso.pos_eq_of_snd
  rw [ListIso.snd_trans]
  show (σ.pos.map Prod.snd).map (fun k => ((Γ''.zipIdx.map Prod.snd)[k]?).getD 0) = _
  rw [snd_zipIdx]
  refine map_getD_range fun k hk => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
  rw [← h]
  exact σ.lt_of_mem hc

/-- **The new positions of an adjacent exchange.** -/
theorem snd_exchIso (Γ₀ : List Formula) (A B : Formula) (Δ : List Formula) :
    (exchIso Γ₀ A B Δ).pos.map Prod.snd =
      List.range' 0 Γ₀.length ++
        (Γ₀.length + 1) :: Γ₀.length :: List.range' (Γ₀.length + 2) Δ.length := by
  show (Γ₀.zipIdx ++ [A].zipIdx (Γ₀.length + [B].length) ++ [B].zipIdx Γ₀.length ++
    Δ.zipIdx (Γ₀.length + [B].length + [A].length)).map Prod.snd = _
  simp [List.zipIdx_cons]

/-- **The new positions of the exchange at `i`, `i + 1`**: the positions, exchanged at `i`. -/
theorem snd_swapIso (i : Nat) (L : List Formula) :
    (swapIso i L).pos.map Prod.snd = Coxeter.swapAt i (List.range L.length) := by
  by_cases h : i + 1 < L.length
  · simp only [swapIso, dite_eq_left h]
    rw [ListIso.pos_trans_ofEq, ListIso.snd_trans]
    show List.map _ (List.map Prod.snd (List.zipIdx _)) = _
    have hP : ((exchIso (L.take i) L[i] L[i + 1] (L.drop (i + 2))).pos.map Prod.snd).length =
        (L.take i ++ L[i] :: L[i + 1] :: L.drop (i + 2)).length := by
      rw [List.length_map, ListIso.length_pos]
    rw [snd_zipIdx, ← hP, range_map_getD, snd_exchIso]
    have hi : (L.take i).length = i := List.length_take_of_le (by omega)
    have hn : L.length = i + 2 + (L.drop (i + 2)).length := by
      rw [List.length_drop]; omega
    rw [hi, hn, Coxeter.swapAt_range]
  · simp only [swapIso, dite_eq_right h]
    show List.map Prod.snd (List.zipIdx _) = _
    rw [snd_zipIdx, Coxeter.length_swapAt, Coxeter.swapAt_of_length_le]
    simp only [List.length_range]
    omega

/-- **The new positions of a word**: the positions, acted on by the reversed word. -/
theorem snd_wordIso : ∀ (V : Coxeter.Word) (L : List Formula),
    (wordIso V L).pos.map Prod.snd = Coxeter.swapWord V.reverse (List.range L.length)
  | [], L => snd_zipIdx L
  | i :: V, L => by
      show ((wordIso V L).trans (swapIso i (Coxeter.swapWord V L))).pos.map Prod.snd = _
      rw [ListIso.snd_trans, snd_swapIso, snd_wordIso V L, Coxeter.length_swapWord,
        ← Coxeter.swapWord_map, List.reverse_cons, Coxeter.swapWord_append]
      congr 1
      have := range_map_getD (Coxeter.swapAt i (List.range L.length))
      rwa [Coxeter.length_swapAt, List.length_range] at this

/-- **Lists with permuted indexed forms are equal.** -/
theorem eq_of_zipIdx_perm {α : Type} {l l' : List α} (h : l.zipIdx.Perm l'.zipIdx) : l = l' := by
  have hl : l.length = l'.length := by simpa using h.length_eq
  refine List.ext_getElem hl fun p hp hp' => ?_
  have hm : (l[p], p) ∈ l'.zipIdx :=
    h.subset (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hp))
  have := List.mem_zipIdx_iff_getElem?.1 hm
  rw [List.getElem?_eq_getElem hp'] at this
  exact (Option.some.inj this).symm

/-- **Every permutation is the permutation of a word**: bubble sort (`Coxeter.exists_word`) on
the new positions, reversed. -/
theorem exists_wordIso {Γ Γ' : List Formula} (σ : ListIso Γ Γ') :
    ∃ V : Coxeter.Word, Coxeter.swapWord V Γ = Γ' ∧ (wordIso V Γ).pos = σ.pos := by
  have hp : (List.range Γ.length).Perm (σ.pos.map Prod.snd) := by
    have := σ.perm.map Prod.snd
    rw [snd_zipIdx, ← σ.length_eq] at this
    exact this.symm
  obtain ⟨W, -, hW⟩ := Coxeter.exists_word hp
  have hpos : (wordIso W.reverse Γ).pos = σ.pos :=
    ListIso.pos_eq_of_snd _ _ (by rw [snd_wordIso, List.reverse_reverse, hW])
  refine ⟨W.reverse, eq_of_zipIdx_perm ?_, hpos⟩
  exact (wordIso W.reverse Γ).perm.symm.trans (hpos ▸ σ.perm)

end Positions

/-! ## The cut-form -/

section CutForm

/-- **The permutation bringing `A`, at `|Δ₁|`, to the front, the other entries in order**: the
permutation of the word `[0, 1, …, |Δ₁| − 1]`. -/
def frontIso (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    ListIso (Δ₁ ++ A :: Δ₂) ([] ++ A :: (Δ₁ ++ Δ₂)) :=
  (wordIso (List.range' 0 Δ₁.length) (Δ₁ ++ A :: Δ₂)).trans
    (ListIso.ofEq (Coxeter.swapWord_front Δ₁ A Δ₂))

theorem frontIso_pos (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    (frontIso Δ₁ A Δ₂).pos = Δ₁.zipIdx 1 ++ (A, 0) :: Δ₂.zipIdx (Δ₁.length + 1) := by
  rw [frontIso, ListIso.pos_trans_ofEq, ListIso.pos_eq_zip (wordIso _ _), snd_wordIso]
  have hn : (Δ₁ ++ A :: Δ₂).length = Δ₁.length + 1 + Δ₂.length := by
    simp only [List.length_append, List.length_cons]
    omega
  rw [hn, Coxeter.swapWord_reverse_front, List.zip_append (by simp), List.zip_cons_cons,
    List.zipIdx_eq_zip_range', List.zipIdx_eq_zip_range']

/-- **It keeps the cut entry**, as equivariance asks. -/
theorem frontIso_cut (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    (frontIso Δ₁ A Δ₂).pos[Δ₁.length]? = some (A, ([] : List Formula).length) := by
  rw [frontIso_pos, List.getElem?_append_right (by simp)]
  simp

theorem eraseIdx_front (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    (Δ₁.zipIdx 1 ++ (A, 0) :: Δ₂.zipIdx (Δ₁.length + 1)).eraseIdx Δ₁.length =
      Δ₁.zipIdx 1 ++ Δ₂.zipIdx (Δ₁.length + 1) := by
  rw [List.eraseIdx_append_of_length_le (by simp)]
  simp

theorem map_skip_front (Δ₁ Δ₂ : List Formula) (s : Nat) :
    (Δ₁.zipIdx 1 ++ Δ₂.zipIdx (Δ₁.length + 1)).map (fun c => (c.1, s + ListIso.skipIdx 0 c.2)) =
      (Δ₁ ++ Δ₂).zipIdx s := by
  rw [List.map_append, List.zipIdx_append,
    zipIdx_map_index Δ₁ 1 s (fun i => s + ListIso.skipIdx 0 i)
      (fun j _ => by simp only [ListIso.skipIdx]; split <;> omega),
    zipIdx_map_index Δ₂ (Δ₁.length + 1) (s + Δ₁.length) (fun i => s + ListIso.skipIdx 0 i)
      (fun j _ => by simp only [ListIso.skipIdx]; split <;> omega)]

/-- **The permutation that equivariance induces from the two front permutations is the
identity.** -/
theorem cutSum_frontIso (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    (ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂) (frontIso_cut Δ₁ A Δ₂)
      (frontIso_cut Ψ₁ A.dual Ψ₂)).pos = (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂).zipIdx := by
  show ((frontIso Δ₁ A Δ₂).pos.eraseIdx Δ₁.length).map
      (fun c => (c.1, 0 + ListIso.skipIdx 0 c.2)) ++
    ((frontIso Ψ₁ A.dual Ψ₂).pos.eraseIdx Ψ₁.length).map
      (fun c => (c.1, (0 + (Δ₁ ++ Δ₂).length) + ListIso.skipIdx 0 c.2)) = _
  rw [frontIso_pos, frontIso_pos, eraseIdx_front, eraseIdx_front, map_skip_front, map_skip_front,
    ← List.zipIdx_append]
  simp only [List.append_assoc]

/-- **The cut-form of `d₂` and `d₁`**: their cut, with the cut formulas brought to the front by
the exchange words `[0, …, |Δ₁| − 1]` and `[0, …, |Ψ₁| − 1]`, read over `Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂`. -/
def cutForm (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  (GDeriv.cut ((d₁.exchWord (List.range' 0 Δ₁.length)).cast (Coxeter.swapWord_front Δ₁ A Δ₂))
    ((d₂.exchWord (List.range' 0 Ψ₁.length)).cast (Coxeter.swapWord_front Ψ₁ A.dual Ψ₂))).cast
    (List.append_assoc _ _ _).symm

end CutForm

/-! ## A word realising a permutation -/

/-- **A word realising a permutation**, chosen (`exists_wordIso`). -/
noncomputable def wordOf {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : Coxeter.Word :=
  Classical.choose (exists_wordIso σ)

theorem wordOf_spec {Γ Γ' : List Formula} (σ : ListIso Γ Γ') :
    Coxeter.swapWord (wordOf σ) Γ = Γ' ∧ (wordIso (wordOf σ) Γ).pos = σ.pos :=
  Classical.choose_spec (exists_wordIso σ)

end TranscendentalSyntax.MLL.LocalisedStellar
