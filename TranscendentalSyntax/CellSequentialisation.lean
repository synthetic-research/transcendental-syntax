import TranscendentalSyntax.CellNetDesequentialisation
import TranscendentalSyntax.CellNetSplitting
import TranscendentalSyntax.CellNetColouring
import TranscendentalSyntax.LocalYeo

/-!
# The sequentialisation of cell nets

Correct, connected cell nets are nets of cut-free derivations, whatever the arity of their cells.
The theorem comes in two forms.
- **`sequentialisation`** has no hypothesis: `Sequentialises`.
- **`sequentialises`** takes the parametrised Local Yeo principle as an argument
  (`hY : LocalYeo.Principle`), and `sequentialisation` instantiates it with `LocalYeo.principle`.
  This form records that the sequentialisation uses only the principle.

The proof is by strong induction on the number of connectives (`seq_plc`).
- **A root ⅋** (`seq_par`) is moved to the head (`CNet.ofPerm`), removed (`CNet.unpar`), and put
  back by the ⅋ rule. Exchanges restore the order (`CDeriv.exists_perm`).
- **Otherwise, a root ⊗.** Some root ⊗ splits (`exists_splitting_tensor`, from the principle).
  - It is moved to the head (`exists_head_splitting_tensor`). This is allowed because splitting
    does not depend on the order of the coloured graph's edges (`splitsAt_of_perm`).
  - The net is split there (`split_tensor`), and the ⊗ rule joins the two derivations
    (`seq_tensor`).
- **Otherwise every root is a literal.** Connectedness leaves a single cell
  (`eq_single_of_lits`), which is an axiom (`seq_lits`).

With `desequentialises` (`CellNetDesequentialisation`), this makes the derivations' nets exactly
the correct, connected cell nets on non-empty sequents.

**Its place.** Public theory (role P) in the main library, for its own mathematical content:
correct, connected cell nets of any arity are nets of derivations. It is Danos–Regnier
sequentialisation for nets whose axiom links are arbitrary cells, obtained from the parametrised
Local Yeo theorem rather than from Kotzig's theorem. The library's sequentialisation of binary MLL
proof structures (`Sequentialisation`, `SplittingTensor`) is untouched. The bookkeeping is in the
supporting modules: `CellDerivationPermutation`, `CellNetColouring` and `CellNetSplitting` (#58,
C3; promotion package 5).

**The degenerate cases.**
- `Sequentialises` asks for a non-empty conclusion, `Γ ≠ []`. A net on the empty placement has no
  cell, so it is correct and connected vacuously, but no derivation concludes `[]`.
- The base case is a placement of literals. Connectedness leaves one cell there, and a cell has a
  non-empty conclusion (`CellSig.concl_ne`); so the base case is a single axiom.
- The scope of `LocalYeo.Principle` applies where the principle is used
  (`exists_splitting_tensor`, `CellNetColouring`).
  - The coloured graph of a net is in `LocallyColouredGraphs`' edge-supported, total-edge,
    loopless fragment. Its vertices are cells and connective nodes. The conclusions, which would
    be DLTV's partial edges, are left out, and no isolated vertex is needed.
  - Theorem 3.6 is conditional on a `◁`-maximal pair. The sequentialisation supplies one by
    finiteness: the node-colour pairs of the connectives form a finite list, which is non-empty
    when a root is a ⊗, and `◁` is a strict order on it.

**Imports.** The module imports `CellNetDesequentialisation`, `CellNetSplitting`,
`CellNetColouring` and `LocalYeo`. Its import closure has the general tree module
`LocallyColouredGraphTrees`, and no stellar module. It excludes the adapter `PartitionTreeGraph`.

**Sources.** The strategy is that of Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's
Theorem for Locally Colored Graphs: the Path to Sequentialization in Linear Logic*,
arXiv:2603.03262v1, §6. A ◁-maximal element of a well-chosen family gives a splitting terminal
vertex, and DLTV §6.5 (p. 29) extends the argument to axiom vertices of any arity. The proofs here,
for cells and their placements, are our own.

**Changes from the research proofs.** Two research modules of branch `research/c3-cell-nets` at
59f08f1 are used:
- `TranscendentalSyntax/CellSequentialisation.lean`, but `desequentialises`, which is now in
  `CellNetDesequentialisation`;
- `Sequentialises`, from `TranscendentalSyntax/CellNets.lean`.

They are renamed as in package 5's earlier PRs: `LocalYeo.CGraph` is `LocallyColouredGraph`, and
`LocalYeo.CEdge` is `LocallyColouredGraph.Edge`. The research `LocalYeoPerm` is now part of
`LocalYeo`, with `splitsAt_of_perm`.

**Added here.** `sequentialisation`, the form without hypotheses, which review 9 asked for.
-/

namespace TranscendentalSyntax.MLL.CellNets

open LocalYeo

variable {S : CellSig}

theorem zip_fst_snd {α β : Type} : ∀ (L : List (α × β)), (L.map Prod.fst).zip (L.map Prod.snd) = L
  | [] => rfl
  | x :: L => by simp [zip_fst_snd L]

/-- A derivation of a permuted placement, from one of the placement. -/
theorem exists_perm_plc {Θ Θ' : Plc} (hp : Θ.Perm Θ') (d : CDeriv S (Θ.map Prod.fst)) :
    ∃ d' : CDeriv S (Θ'.map Prod.fst),
      (d'.cellsAt (Θ'.map Prod.snd)).Perm (d.cellsAt (Θ.map Prod.snd)) :=
  CDeriv.exists_perm d (by simp) (by simp) (by rw [zip_fst_snd, zip_fst_snd]; exact hp)

/-- **The ⅋ step**: a net with a root ⅋ is sequentialised by sequentialising its premise net. -/
theorem seq_par {A B : Formula} {w : Addr} {Θ Θ' : Plc}
    (hp : Θ.Perm ((Formula.par A B, w) :: Θ')) (hA : Θ.Apart) (N : CNet S Θ) (hN : N.Correct)
    (hC : N.Connected)
    (ih : ∀ N' : CNet S ((A, w.child .l) :: (B, w.child .r) :: Θ'), N'.Correct → N'.Connected →
      ∃ d : CDeriv S (((A, w.child .l) :: (B, w.child .r) :: Θ').map Prod.fst),
        (d.cellsAt (((A, w.child .l) :: (B, w.child .r) :: Θ').map Prod.snd)).Perm N'.cells) :
    ∃ d : CDeriv S (Θ.map Prod.fst), (d.cellsAt (Θ.map Prod.snd)).Perm N.cells := by
  have hA₁ : Plc.Apart ((Formula.par A B, w) :: Θ') := hA.perm hp
  let N₁ := N.ofPerm hp
  obtain ⟨hN₂, hC₂⟩ := CNet.unpar_correct_connected hA₁ N₁
    (CNet.ofPerm_correct hA hp N hN) (CNet.ofPerm_connected hA hp N hC)
  obtain ⟨d₂, hd₂⟩ := ih N₁.unpar hN₂ hC₂
  let d₁ : CDeriv S (((Formula.par A B, w) :: Θ').map Prod.fst) := CDeriv.par d₂
  have hd₁ : (d₁.cellsAt (((Formula.par A B, w) :: Θ').map Prod.snd)).Perm N.cells := hd₂
  obtain ⟨d, hd⟩ := exists_perm_plc hp.symm d₁
  exact ⟨d, hd.trans hd₁⟩

/-- **The ⊗ step's start**: a correct net with no root ⅋ and some root ⊗ has a splitting root
⊗, which can be moved to the head of the placement. -/
theorem exists_head_splitting_tensor (hY : LocalYeo.Principle) {Θ : Plc} (hA : Θ.Apart)
    (N : CNet S Θ) (hN : N.Correct) (hpar : ∀ e ∈ Θ, ∀ a b, e.1 ≠ .par a b)
    (htens : ∃ e ∈ Θ, ∃ a b, e.1 = .tensor a b) :
    ∃ A B w Θ', Θ.Perm ((Formula.tensor A B, w) :: Θ') ∧
      (cgraph ((Formula.tensor A B, w) :: Θ') N.cells).SplitsAt (.inr w) := by
  obtain ⟨A, B, w, hmem, hs⟩ := exists_splitting_tensor hY hA N hN hpar htens
  have hp : Θ.Perm ((Formula.tensor A B, w) :: Θ.erase (Formula.tensor A B, w)) :=
    List.perm_cons_erase hmem
  refine ⟨A, B, w, _, hp, LocallyColouredGraph.splitsAt_of_perm ?_ hs⟩
  exact hp.flatMap_right _

/-! ## The base case: literals only -/

/-- **A connected net of literals has one cell**: every component is a single leaf, so a walk from
a cell meets only that cell's leaves. -/
theorem eq_single_of_lits {Θ : Plc} (hA : Θ.Apart) (hlit : ∀ e ∈ Θ, IsLit e.1) (N : CNet S Θ)
    (hC : N.Connected) (hne : Θ ≠ []) : ∃ c, N.cells = [c] := by
  have hcov := N.covers
  have hnd := hcov.addrs_nodup hA
  let σ : Switching := fun _ => .l
  -- every component is its leaf
  have hcomp : ∀ u ∈ Θ.leaves.map Prod.snd, Θ.compOf σ u = u := by
    intro u hu
    obtain ⟨c, hc, q, hq, rfl⟩ := Plc.exists_comps σ hu
    rw [Plc.compOf_eq hA σ hc hq]
    rw [comps_of_isLit σ (hlit c hc)] at hq
    rw [List.mem_singleton.1 hq]
  -- a leaf lies in one cell only
  have hone : ∀ c ∈ N.cells, ∀ c' ∈ N.cells, ∀ a, a ∈ c.addrs → a ∈ c'.addrs → c = c' :=
    fun c hc c' hc' a ha ha' => eq_of_name_eq hnd (fun c hc => hcov.addrs_ne_nil hc) hc hc'
      (congrArg Prod.fst ((holder_eq hnd hc ha).symm.trans (holder_eq hnd hc' ha')))
  -- the cells
  obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil _ hne
  have hl₀ : (e₀.1, e₀.2) ∈ Θ.leaves := Plc.mem_leaves.2 ⟨e₀, he₀, by
    rw [litLeaves_of_isLit (hlit e₀ he₀)]; exact List.mem_singleton_self _⟩
  obtain ⟨p₀, hp₀, -⟩ := leaf_mem_cellAddrs hcov (List.mem_map_of_mem (f := Prod.snd) hl₀)
  obtain ⟨c₀, hc₀, -, -⟩ := mem_cellAddrs.1 hp₀
  -- the vertices a walk from `c₀` can reach
  let X : Addr ⊕ Addr → Prop := fun v => v = .inl c₀.name ∨ ∃ u ∈ c₀.addrs, v = .inr u
  have hstep : ∀ d : (incidence Θ N.cells σ).Dart, X ((incidence Θ N.cells σ).tail d) →
      X ((incidence Θ N.cells σ).head d) := by
    intro d hx
    have hlt : d.1.val < (cellAddrs N.cells).length := by
      simpa [incidence_length] using d.1.isLt
    have hE := incidence_getElem (Θ := Θ) (σ := σ) d.1.val d.1.isLt
    obtain ⟨c, hc, hn, ha⟩ := mem_cellAddrs.1 (List.getElem_mem (l := cellAddrs N.cells) hlt)
    have hu := hcov.mem_leaf hc ha
    unfold LocallyColouredGraph.tail at hx
    unfold LocallyColouredGraph.head
    simp only [Fin.getElem_fin] at hx ⊢
    rw [hE] at hx ⊢
    simp only [incEdge, hcomp _ hu] at hx ⊢
    cases hd : d.2 <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hx ⊢
    · rcases hx with hx | ⟨u, -, hx⟩
      · have e : c = c₀ := eq_of_name_eq hnd (fun c hc => hcov.addrs_ne_nil hc) hc hc₀
          (hn.symm.trans (Sum.inl.inj hx))
        subst e
        exact .inr ⟨_, ha, rfl⟩
      · exact absurd hx Sum.inl_ne_inr
    · rcases hx with hx | ⟨u, hu₀, hx⟩
      · exact absurd hx Sum.inr_ne_inl
      · have e := Sum.inr.inj hx
        rw [e] at ha
        have := hone c hc c₀ hc₀ u ha hu₀
        subst this
        exact .inl (by rw [hn])
  have hreach : ∀ x y, (incidence Θ N.cells σ).Reach x y → X x → X y := by
    intro x y h
    induction h with
    | refl => exact id
    | step d _ ih => exact fun hx => ih (hstep d hx)
  -- every cell is `c₀`
  have hall : ∀ c ∈ N.cells, c = c₀ := by
    intro c hc
    obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hcov.addrs_ne_nil hc)
    obtain ⟨a₀, ha₀⟩ := List.exists_mem_of_ne_nil _ (hcov.addrs_ne_nil hc₀)
    have hp : (c.name, a) ∈ cellAddrs N.cells := mem_cellAddrs.2 ⟨c, hc, rfl, ha⟩
    have hp₀ : (c₀.name, a₀) ∈ cellAddrs N.cells := mem_cellAddrs.2 ⟨c₀, hc₀, rfl, ha₀⟩
    obtain ⟨i, hi, ei⟩ := List.mem_iff_getElem.1 hp
    obtain ⟨i₀, hi₀, ei₀⟩ := List.mem_iff_getElem.1 hp₀
    have hlen := incidence_length Θ N.cells σ
    let d : (incidence Θ N.cells σ).Dart := (⟨i, hlen ▸ hi⟩, false)
    let d₀ : (incidence Θ N.cells σ).Dart := (⟨i₀, hlen ▸ hi₀⟩, false)
    have ht : ∀ (j : Nat) (hj : j < (cellAddrs N.cells).length),
        (incidence Θ N.cells σ).tail (⟨j, hlen ▸ hj⟩, false) = .inl ((cellAddrs N.cells)[j]).1 := by
      intro j hj
      unfold LocallyColouredGraph.tail
      simp only [Fin.getElem_fin, Bool.false_eq_true, ↓reduceIte]
      rw [incidence_getElem]
      rfl
    have h := hreach _ _ (hC σ d₀ d) (by rw [ht i₀ hi₀, ei₀]; exact .inl rfl)
    rw [ht i hi, ei] at h
    rcases h with h | ⟨u, -, h⟩
    · exact eq_of_name_eq hnd (fun c hc => hcov.addrs_ne_nil hc) hc hc₀ (Sum.inl.inj h)
    · exact absurd h Sum.inl_ne_inr
  -- and `c₀` occurs once
  refine ⟨c₀, ?_⟩
  obtain ⟨c₁, cs, hcs⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem hc₀)
  rw [hcs]
  have e₁ := hall c₁ (by rw [hcs]; exact List.mem_cons_self)
  subst e₁
  cases cs with
  | nil => rfl
  | cons c₂ cs =>
      exfalso
      have e₂ := hall c₂ (by rw [hcs]; simp)
      subst e₂
      rw [hcs, List.flatMap_cons, List.flatMap_cons, List.nodup_append] at hnd
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil _ (hcov.addrs_ne_nil hc₀)
      exact hnd.2.2 a ha a (List.mem_append_left _ ha) rfl

/-- **The base case**: a correct, connected net on literals is the net of its cell's axiom. -/
theorem seq_lits {Θ : Plc} (hA : Θ.Apart) (hlit : ∀ e ∈ Θ, IsLit e.1) (N : CNet S Θ)
    (hC : N.Connected) (hne : Θ ≠ []) :
    ∃ d : CDeriv S (Θ.map Prod.fst), (d.cellsAt (Θ.map Prod.snd)).Perm N.cells := by
  obtain ⟨c, hc⟩ := eq_single_of_lits hA hlit N hC hne
  have hlen : c.addrs.length = (S.concl c.cell).length := N.length_eq c (by rw [hc]; simp)
  have hcover := N.cover
  rw [hc, List.flatMap_cons, List.flatMap_nil, List.append_nil, Plc.leaves_of_isLit hlit] at hcover
  have f₁ : (c.leaves).map Prod.fst = S.concl c.cell := List.map_fst_zip (by omega)
  have s₁ : (c.leaves).map Prod.snd = c.addrs := List.map_snd_zip (by omega)
  obtain ⟨d, hd⟩ := exists_perm_plc hcover ((CDeriv.ax c.cell).cast (by rw [f₁]))
  refine ⟨d, hd.trans ?_⟩
  rw [CDeriv.cellsAt_cast, s₁, CDeriv.cellsAt_ax, hc]

/-! ## The induction on connectives -/

/-- The number of connectives of a formula. -/
def conns : Formula → Nat
  | .atom _ | .negAtom _ => 0
  | .tensor a b | .par a b => conns a + conns b + 1

/-- The number of connectives of a placement. -/
def Plc.conns (Θ : Plc) : Nat := (Θ.map fun e => CellNets.conns e.1).sum

theorem Plc.conns_cons (e : Formula × Addr) (Θ : Plc) :
    Plc.conns (e :: Θ) = CellNets.conns e.1 + Θ.conns := by
  simp [Plc.conns]

theorem Plc.conns_append (Θ Θ' : Plc) : Plc.conns (Θ ++ Θ') = Θ.conns + Θ'.conns := by
  simp [Plc.conns, List.sum_append]

theorem Plc.conns_perm {Θ Θ' : Plc} (h : Θ.Perm Θ') : Θ.conns = Θ'.conns := by
  induction h with
  | nil => rfl
  | cons x _ ih => rw [Plc.conns_cons, Plc.conns_cons, ih]
  | swap x y l => simp only [Plc.conns_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- **The ⊗ step**: a net with a splitting root ⊗ at its head is sequentialised by
sequentialising the two nets it splits into. -/
theorem seq_tensor {A B : Formula} {w : Addr} {Θ Θ' : Plc}
    (hp : Θ.Perm ((Formula.tensor A B, w) :: Θ')) (hA : Θ.Apart) (N : CNet S Θ)
    (hN : N.Correct) (hC : N.Connected)
    (hs : (cgraph ((Formula.tensor A B, w) :: Θ') N.cells).SplitsAt (.inr w))
    (ih : ∀ (Θ₀ : Plc), Θ₀.conns < Θ.conns → Θ₀ ≠ [] → Θ₀.Apart → ∀ N₀ : CNet S Θ₀,
      N₀.Correct → N₀.Connected →
        ∃ d : CDeriv S (Θ₀.map Prod.fst), (d.cellsAt (Θ₀.map Prod.snd)).Perm N₀.cells) :
    ∃ d : CDeriv S (Θ.map Prod.fst), (d.cellsAt (Θ.map Prod.snd)).Perm N.cells := by
  have hA₁ : Plc.Apart ((Formula.tensor A B, w) :: Θ') := hA.perm hp
  obtain ⟨Θ₁, Θ₂, N₁, N₂, hΘ, hcells, hN₁, hC₁, hN₂, hC₂⟩ :=
    split_tensor hA₁ (N.ofPerm hp) (CNet.ofPerm_correct hA hp N hN)
      (CNet.ofPerm_connected hA hp N hC) hs
  have hsize := Plc.conns_perm hp
  rw [Plc.conns_cons, ← Plc.conns_perm hΘ, Plc.conns_append] at hsize
  have hcount : CellNets.conns (Formula.tensor A B) = CellNets.conns A + CellNets.conns B + 1 :=
    rfl
  have hA₁' : Plc.Apart ((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)) :=
    hA₁.perm (List.Perm.cons _ hΘ.symm)
  obtain ⟨d₁, hd₁⟩ := ih ((A, w.child .l) :: Θ₁)
    (by rw [Plc.conns_cons]; simp only at hsize ⊢; omega) (List.cons_ne_nil _ _)
    (hA₁'.child (List.sublist_append_left _ _) .l) N₁ hN₁ hC₁
  obtain ⟨d₂, hd₂⟩ := ih ((B, w.child .r) :: Θ₂)
    (by rw [Plc.conns_cons]; simp only at hsize ⊢; omega) (List.cons_ne_nil _ _)
    (hA₁'.child (List.sublist_append_right _ _) .r) N₂ hN₂ hC₂
  let d₀ : CDeriv S (Formula.tensor A B :: (Θ₁.map Prod.fst ++ Θ₂.map Prod.fst)) :=
    CDeriv.tensor d₁ d₂
  have hd₀ : (d₀.cellsAt (w :: (Θ₁.map Prod.snd ++ Θ₂.map Prod.snd))).Perm N.cells := by
    rw [CDeriv.cellsAt_tensor, List.length_map,
      List.take_left' (List.length_map (f := Prod.snd)),
      List.drop_left' (List.length_map (f := Prod.snd))]
    exact (hd₁.append hd₂).trans hcells
  let d₃ : CDeriv S (((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)).map Prod.fst) :=
    d₀.cast (by simp)
  have hd₃ : (d₃.cellsAt (((Formula.tensor A B, w) :: (Θ₁ ++ Θ₂)).map Prod.snd)).Perm N.cells := by
    rw [CDeriv.cellsAt_cast]
    simpa using hd₀
  obtain ⟨d, hd⟩ := exists_perm_plc ((List.Perm.cons _ hΘ).trans hp.symm) d₃
  exact ⟨d, hd.trans hd₃⟩

/-- **Sequentialisation, for one placement**, by strong induction on the number of connectives. -/
theorem seq_plc (hY : LocalYeo.Principle) :
    ∀ (n : Nat) (Θ : Plc), Θ.conns ≤ n → Θ ≠ [] → Θ.Apart → ∀ N : CNet S Θ, N.Correct →
      N.Connected → ∃ d : CDeriv S (Θ.map Prod.fst), (d.cellsAt (Θ.map Prod.snd)).Perm N.cells
  | n, Θ, hn, hne, hA, N, hN, hC => by
      have ih : ∀ (Θ₀ : Plc), Θ₀.conns < Θ.conns → Θ₀ ≠ [] → Θ₀.Apart → ∀ N₀ : CNet S Θ₀,
          N₀.Correct → N₀.Connected →
            ∃ d : CDeriv S (Θ₀.map Prod.fst), (d.cellsAt (Θ₀.map Prod.snd)).Perm N₀.cells := by
        intro Θ₀ h₀ hne₀ hA₀ N₀ hN₀ hC₀
        cases n with
        | zero => omega
        | succ n => exact seq_plc hY n Θ₀ (by omega) hne₀ hA₀ N₀ hN₀ hC₀
      by_cases hpar : ∃ e ∈ Θ, ∃ a b, e.1 = Formula.par a b
      · obtain ⟨e, he, a, b, hab⟩ := hpar
        have hp : Θ.Perm ((Formula.par a b, e.2) :: Θ.erase e) :=
          (List.perm_cons_erase he).trans (List.Perm.of_eq
            (congrArg (fun x => x :: Θ.erase e) (Prod.ext hab rfl : e = (Formula.par a b, e.2))))
        refine seq_par hp hA N hN hC fun N' hN' hC' => ih _ ?_ (List.cons_ne_nil _ _)
          ((hA.perm hp).children) N' hN' hC'
        have := Plc.conns_perm hp
        rw [Plc.conns_cons] at this
        simp only [Plc.conns_cons, CellNets.conns] at this ⊢
        omega
      · by_cases htens : ∃ e ∈ Θ, ∃ a b, e.1 = Formula.tensor a b
        · have hpar' : ∀ e ∈ Θ, ∀ a b, e.1 ≠ Formula.par a b :=
            fun e he a b h => hpar ⟨e, he, a, b, h⟩
          obtain ⟨A, B, w, Θ', hp, hs⟩ := exists_head_splitting_tensor hY hA N hN hpar' htens
          exact seq_tensor hp hA N hN hC hs ih
        · have hlit : ∀ e ∈ Θ, IsLit e.1 := by
            intro e he
            cases hE : e.1 with
            | atom i => trivial
            | negAtom i => trivial
            | tensor a b => exact absurd ⟨e, he, a, b, hE⟩ htens
            | par a b => exact absurd ⟨e, he, a, b, hE⟩ hpar
          exact seq_lits hA hlit N hC hne

/-- **Correct connected nets are nets of derivations** (sequentialisation). The conclusion must be
non-empty: a net on the empty placement has no cells, and no derivation concludes `[]`. -/
def Sequentialises : Prop :=
  ∀ (S : CellSig) (Γ : List Formula) (ws : List Addr), ws.length = Γ.length →
    Plc.Apart (Γ.zip ws) → Γ ≠ [] → ∀ N : CNet S (Γ.zip ws), N.Correct → N.Connected →
      ∃ d : CDeriv S Γ, (d.cellsAt ws).Perm N.cells

/-- **Correct connected nets are nets of derivations** (sequentialisation), with the parametrised
Local Yeo principle as an argument. -/
theorem sequentialises (hY : LocalYeo.Principle) : Sequentialises := by
  intro S Γ ws hl hA hΓ N hN hC
  have hne : Γ.zip ws ≠ [] := by
    intro h
    rcases List.zip_eq_nil_iff.1 h with h | h
    · exact hΓ h
    · rw [h] at hl
      exact hΓ (List.eq_nil_of_length_eq_zero hl.symm)
  obtain ⟨d, hd⟩ := seq_plc hY _ (Γ.zip ws) (Nat.le_refl _) hne hA N hN hC
  have f₁ : (Γ.zip ws).map Prod.fst = Γ := List.map_fst_zip (by omega)
  have s₁ : (Γ.zip ws).map Prod.snd = ws := List.map_snd_zip (by omega)
  refine ⟨d.cast f₁, ?_⟩
  rw [CDeriv.cellsAt_cast]
  rwa [s₁] at hd

/-- **Sequentialisation of cell nets**: every correct, connected cell net on a non-empty sequent,
placed apart, is the net of a cut-free derivation, up to the order of its cells. This is
`sequentialises` with the parametrised Local Yeo principle proved (`LocalYeo.principle`). -/
theorem sequentialisation : Sequentialises := sequentialises LocalYeo.principle

end TranscendentalSyntax.MLL.CellNets
