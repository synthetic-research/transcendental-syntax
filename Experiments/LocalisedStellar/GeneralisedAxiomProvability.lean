import Experiments.LocalisedStellar.GeneralisedAxiomSyntax

/-!
# The localised stellar model: G and MLL + MIX + atomic weakening prove the same sequents

**The calculus `M`** (`MDeriv`): MLL + MIX + atomic weakening, with cut. Its rules are the axiom
`⊢ Xᵢ, Xᵢ^⊥`, ⅋, ⊗, binary MIX, weakening by a literal, exchange by any permutation, and cut. It has
no empty axiom and no nullary MIX. G is the calculus of generalised axioms (`GDeriv`, in
`LocalisedStellar.GeneralisedAxiomSyntax`). `GProv Γ` and `GProvCF Γ`: G proves `⊢ Γ`, with cut
and without.

**G, `M` and `M` without MIX prove the same sequents, with cut on both sides and without cut on
both** (`gProv_iff`, `gProv_iff_mixFree`, `gProvCF_iff`, `gProvCF_iff_mixFree`). The proofs use
neither cut elimination nor sequentialisation, and no hypothesis.
- **From G to `M`** (`GDeriv.toM`): a translation preserving conclusions. A generalised axiom is
  the axiom of a polar pair of its entries, weakened by its other entries, then exchanged
  (`GAxiom.toM`). The translation uses no MIX, and keeps cut-free derivations cut-free
  (`GDeriv.toM_free`).
- **From `M` to G** (`MDeriv.toG`, `MDeriv.toGCF`): MIX and atomic weakening are admissible in G,
  with cut and without, because a derivation carries a context in one of its axioms
  (`GDeriv.carry`, `GDeriv.carryCF`). MIX fuses an axiom of each premise into one, the variables of
  one made fresh (`gAxiom_fuse`); weakening adds the literal to an axiom, with a fresh variable.
- So MIX is admissible in MLL + atomic weakening, with cut and without.

All of this is syntax: the model is not used, and there is no `hMGU`. It is in the localised
stellar model's library because G is: in the localised stellar model ((V0) in #58, C3). Like the
rest of the model, this is an experimental alternative in the blueprint's sense (role X), not
ES2022 as printed; (c) stays the established reconstruction in the main library. The calculus G is
not in the sources.

**The proof** (#58 issuecomment-7161002226). By the two translations above, for provability.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.GeneralisedAxiomSyntax`, through its definitions (`GAxiom`, `GDeriv`, `lit`,
`binaryAxiom`).

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryGenProvability.lean`, of branch `research/c3-v0-multiplicative` at d10a4f5,
unchanged, with the local tactic `perm_count`. The docstrings of `gProv_iff` and `gProvCF_iff` no
longer name the research notes' conjecture. Since promotion package 8's PR 8A, where G's syntax
moved to `LocalisedStellar.GeneralisedAxiomSyntax`, the module imports that module in place of
`LocalisedStellar.GeneralisedAxioms`, of which it used only the syntax.

**Scope.** Provability only, for MLL without units, with binary MIX and atomic weakening, and no
empty sequent. Not stated here: cut elimination for G (by hand in #58
issuecomment-7161002226), and any comparison of derivations or arrows beyond provability.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-- Close a permutation goal between explicit lists, by counting. -/
local macro "perm_count" : tactic => `(tactic| (
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append, List.count_cons, List.count_nil]; omega))

/-! ## MLL + MIX + atomic weakening, with cut -/

section Calculus

/-- **MLL + MIX + atomic weakening, with cut.** -/
inductive MDeriv : List Formula → Type where
  | ax (i : Nat) : MDeriv [.atom i, .negAtom i]
  | par {A B : Formula} {Γ : List Formula} : MDeriv (A :: B :: Γ) → MDeriv (.par A B :: Γ)
  | tensor {A B : Formula} {Γ Δ : List Formula} :
      MDeriv (A :: Γ) → MDeriv (B :: Δ) → MDeriv (.tensor A B :: (Γ ++ Δ))
  | mix {Γ Δ : List Formula} : MDeriv Γ → MDeriv Δ → MDeriv (Γ ++ Δ)
  | weak (s : Bool) (i : Nat) {Γ : List Formula} : MDeriv Γ → MDeriv (lit s i :: Γ)
  | perm {Γ Γ' : List Formula} : Γ.Perm Γ' → MDeriv Γ → MDeriv Γ'
  | cut {A : Formula} {Γ Δ : List Formula} :
      MDeriv (A :: Γ) → MDeriv (A.dual :: Δ) → MDeriv (Γ ++ Δ)

/-- **A derivation of `M` with no cut.** -/
def MDeriv.CutFree : {Γ : List Formula} → MDeriv Γ → Prop
  | _, .ax _ => True
  | _, .par d => d.CutFree
  | _, .tensor d d' => d.CutFree ∧ d'.CutFree
  | _, .mix d d' => d.CutFree ∧ d'.CutFree
  | _, .weak _ _ d => d.CutFree
  | _, .perm _ d => d.CutFree
  | _, .cut _ _ => False

/-- **A derivation of `M` with no MIX.** -/
def MDeriv.MixFree : {Γ : List Formula} → MDeriv Γ → Prop
  | _, .ax _ => True
  | _, .par d => d.MixFree
  | _, .tensor d d' => d.MixFree ∧ d'.MixFree
  | _, .mix _ _ => False
  | _, .weak _ _ d => d.MixFree
  | _, .perm _ d => d.MixFree
  | _, .cut d d' => d.MixFree ∧ d'.MixFree

end Calculus

/-! ## From G to `M` -/

section Forward

/-- Weakening by the literals of a list of entries, in front. -/
def MDeriv.weakAll {Γ : List Formula} :
    (W : List GEntry) → MDeriv Γ → MDeriv ((W.map fun c => lit c.1 c.2.1) ++ Γ)
  | [], d => d
  | c :: W, d => .weak c.1 c.2.1 (weakAll W d)

theorem MDeriv.weakAll_free {Γ : List Formula} :
    ∀ (W : List GEntry) (d : MDeriv Γ), ((weakAll W d).CutFree ↔ d.CutFree) ∧
      ((weakAll W d).MixFree ↔ d.MixFree)
  | [], _ => ⟨Iff.rfl, Iff.rfl⟩
  | _ :: W, d => weakAll_free W d

/-- **The entries of a generalised axiom, with a polar pair first.** -/
theorem GAxiom.perm_polar {e : List GEntry} {i z : Nat} (h₁ : (true, i, z) ∈ e)
    (h₂ : (false, i, z) ∈ e) :
    e.Perm ((true, i, z) :: (false, i, z) :: ((e.erase (true, i, z)).erase (false, i, z))) := by
  have h₂' : (false, i, z) ∈ e.erase (true, i, z) :=
    (List.mem_erase_of_ne (by simp)).mpr h₂
  exact (List.perm_cons_erase h₁).trans (.cons _ (List.perm_cons_erase h₂'))

theorem GAxiom.toM_perm {e : List GEntry} {i z : Nat} (h₁ : (true, i, z) ∈ e)
    (h₂ : (false, i, z) ∈ e) :
    ((((e.erase (true, i, z)).erase (false, i, z)).map fun c : GEntry => lit c.1 c.2.1) ++
      [Formula.atom i, Formula.negAtom i]).Perm (GAxiom.sequent e) :=
  List.perm_append_comm.trans ((GAxiom.perm_polar h₁ h₂).symm.map fun c : GEntry => lit c.1 c.2.1)

/-- **A generalised axiom in MLL + atomic weakening**: the axiom of a polar pair of its entries,
weakened by the other entries, then exchanged. -/
noncomputable def GAxiom.toM {e : List GEntry} (h : GAxiom e) : MDeriv (GAxiom.sequent e) :=
  .perm (GAxiom.toM_perm (Classical.choose_spec (Classical.choose_spec h.polar)).1
      (Classical.choose_spec (Classical.choose_spec h.polar)).2)
    (MDeriv.weakAll _ (.ax _))

theorem GAxiom.toM_free {e : List GEntry} (h : GAxiom e) : h.toM.CutFree ∧ h.toM.MixFree :=
  ⟨(MDeriv.weakAll_free _ _).1.mpr trivial, (MDeriv.weakAll_free _ _).2.mpr trivial⟩

/-- **The translation of G into `M`**, preserving conclusions. -/
noncomputable def GDeriv.toM : {Γ : List Formula} → GDeriv Γ → MDeriv Γ
  | _, .ax _ h => h.toM
  | _, .par d => .par d.toM
  | _, .tensor d d' => .tensor d.toM d'.toM
  | _, .exch Γ d => .perm (List.Perm.append_left Γ (List.Perm.swap _ _ _)) d.toM
  | _, .cut d d' => .cut d.toM d'.toM

/-- **It uses no MIX, and keeps cut-free derivations cut-free.** -/
theorem GDeriv.toM_free : ∀ {Γ : List Formula} (d : GDeriv Γ),
    d.toM.MixFree ∧ (d.CutFree → d.toM.CutFree)
  | _, .ax _ h => ⟨h.toM_free.2, fun _ => h.toM_free.1⟩
  | _, .par d => toM_free d
  | _, .tensor d d' => ⟨⟨(toM_free d).1, (toM_free d').1⟩,
      fun ⟨h, h'⟩ => ⟨(toM_free d).2 h, (toM_free d').2 h'⟩⟩
  | _, .exch _ d => toM_free d
  | _, .cut d d' => ⟨⟨(toM_free d).1, (toM_free d').1⟩, fun h => h.elim⟩

end Forward

/-! ## From `M` to G -/

section Backward

/-- **G proves the sequent.** -/
def GProv (Γ : List Formula) : Prop := Nonempty (GDeriv Γ)

/-- **G proves the sequent without cut.** -/
def GProvCF (Γ : List Formula) : Prop := ∃ d : GDeriv Γ, d.CutFree

theorem GProvCF.gProv {Γ : List Formula} (h : GProvCF Γ) : GProv Γ := let ⟨d, _⟩ := h; ⟨d⟩

theorem GProv.perm_aux {l₁ l₂ : List Formula} (p : l₁.Perm l₂) :
    ∀ pre : List Formula, GProv (pre ++ l₁) → GProv (pre ++ l₂) := by
  induction p with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun pre h => by simpa using ih (pre ++ [x]) (by simpa using h)
  | swap x y l => exact fun pre ⟨d⟩ => ⟨GDeriv.exch pre d⟩
  | trans _ _ ih₁ ih₂ => exact fun pre h => ih₂ pre (ih₁ pre h)

theorem GProvCF.perm_aux {l₁ l₂ : List Formula} (p : l₁.Perm l₂) :
    ∀ pre : List Formula, GProvCF (pre ++ l₁) → GProvCF (pre ++ l₂) := by
  induction p with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun pre h => by simpa using ih (pre ++ [x]) (by simpa using h)
  | swap x y l => exact fun pre ⟨d, hd⟩ => ⟨GDeriv.exch pre d, hd⟩
  | trans _ _ ih₁ ih₂ => exact fun pre h => ih₂ pre (ih₁ pre h)

/-- **Exchange, by any permutation.** -/
theorem GProv.perm {l₁ l₂ : List Formula} (h : GProv l₁) (p : l₁.Perm l₂) : GProv l₂ :=
  GProv.perm_aux p [] h

/-- **Exchange, by any permutation, without cut.** -/
theorem GProvCF.perm {l₁ l₂ : List Formula} (h : GProvCF l₁) (p : l₁.Perm l₂) : GProvCF l₂ :=
  GProvCF.perm_aux p [] h

theorem GProv.cut {A : Formula} {Γ Δ : List Formula} (h : GProv (A :: Γ))
    (h' : GProv (A.dual :: Δ)) : GProv (Γ ++ Δ) :=
  let ⟨d⟩ := h
  let ⟨d'⟩ := h'
  ⟨.cut d d'⟩

/-- **A derivation carries a context in one of its axioms**: if every axiom carries `Ξ`, every
derivation does. -/
theorem GDeriv.carry {Ξ : List Formula} (hax : ∀ e, GAxiom e → GProv (GAxiom.sequent e ++ Ξ)) :
    ∀ {Γ : List Formula}, GDeriv Γ → GProv (Γ ++ Ξ)
  | _, .ax e h => hax e h
  | _, .par d => let ⟨d'⟩ := carry hax d; ⟨.par d'⟩
  | _, .tensor d d₂ =>
      let ⟨d'⟩ := carry hax d
      (show GProv (.tensor _ _ :: ((_ ++ Ξ) ++ _)) from ⟨.tensor d' d₂⟩).perm (by perm_count)
  | _, .exch _ d => (carry hax d).perm (by perm_count)
  | _, .cut d d₂ =>
      let ⟨d'⟩ := carry hax d
      (show GProv ((_ ++ Ξ) ++ _) from ⟨.cut d' d₂⟩).perm (by perm_count)

/-- **Without cut.** -/
theorem GDeriv.carryCF {Ξ : List Formula}
    (hax : ∀ e, GAxiom e → GProvCF (GAxiom.sequent e ++ Ξ)) :
    ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree → GProvCF (Γ ++ Ξ)
  | _, .ax e h, _ => hax e h
  | _, .par d, hd => let ⟨d', h'⟩ := carryCF hax d hd; ⟨.par d', h'⟩
  | _, .tensor d d₂, hd =>
      let ⟨d', h'⟩ := carryCF hax d hd.1
      (show GProvCF (.tensor _ _ :: ((_ ++ Ξ) ++ _)) from ⟨.tensor d' d₂, h', hd.2⟩).perm
        (by perm_count)
  | _, .exch _ d, hd => (carryCF hax d hd).perm (by perm_count)
  | _, .cut _ _, hd => hd.elim

/-- The variables of entries, shifted by `n`. -/
def shiftVars (n : Nat) (e : List GEntry) : List GEntry := e.map fun c => (c.1, c.2.1, c.2.2 + n)

/-- A strict bound on the variables of entries. -/
def varBound : List GEntry → Nat
  | [] => 0
  | c :: e => max (c.2.2 + 1) (varBound e)

theorem lt_varBound : ∀ {e : List GEntry} {c : GEntry}, c ∈ e → c.2.2 < varBound e
  | _ :: _, _, .head _ => by simp only [varBound]; omega
  | _ :: _, _, .tail _ h => by have := lt_varBound h; simp only [varBound]; omega

/-- **Two axioms fused into one**, the variables of the second made fresh: a generalised axiom when
the first is one, and the second's entries have one index and one positive entry per variable. -/
theorem gAxiom_fuse {b e : List GEntry} (hb : GAxiom b)
    (hi : ∀ c ∈ e, ∀ c' ∈ e, c.2.2 = c'.2.2 → c.2.1 = c'.2.1)
    (hp : e.Pairwise fun c c' => c.2.2 = c'.2.2 → c.1 = true → c'.1 = true → False) :
    GAxiom (b ++ shiftVars (varBound b) e) where
  index := by
    intro c hc c' hc' h
    simp only [List.mem_append, shiftVars, List.mem_map] at hc hc'
    rcases hc with hc | ⟨d, hd, rfl⟩ <;> rcases hc' with hc' | ⟨d', hd', rfl⟩
    · exact hb.index c hc c' hc' h
    · have := lt_varBound hc
      simp only at h
      omega
    · have := lt_varBound hc'
      simp only at h
      omega
    · exact hi d hd d' hd' (by simpa using h)
  positive := by
    refine List.pairwise_append.mpr ⟨hb.positive, ?_, ?_⟩
    · exact List.pairwise_map.mpr (hp.imp fun h h' => h (by simpa using h'))
    · intro c hc c' hc' h
      simp only [shiftVars, List.mem_map] at hc'
      obtain ⟨d, -, rfl⟩ := hc'
      have := lt_varBound hc
      simp only at h
      omega
  polar :=
    let ⟨i, z, h₁, h₂⟩ := hb.polar
    ⟨i, z, List.mem_append_left _ h₁, List.mem_append_left _ h₂⟩

theorem gProvCF_fuse {b e : List GEntry} (hb : GAxiom b)
    (hi : ∀ c ∈ e, ∀ c' ∈ e, c.2.2 = c'.2.2 → c.2.1 = c'.2.1)
    (hp : e.Pairwise fun c c' => c.2.2 = c'.2.2 → c.1 = true → c'.1 = true → False) :
    GProvCF (GAxiom.sequent b ++ GAxiom.sequent e) := by
  have h : GAxiom.sequent (b ++ shiftVars (varBound b) e) =
      GAxiom.sequent b ++ GAxiom.sequent e := by
    simp only [GAxiom.sequent, shiftVars, List.map_append, List.map_map]
    rfl
  exact h ▸ ⟨.ax _ (gAxiom_fuse hb hi hp), trivial⟩

/-- **MIX is admissible in G**: one axiom of each premise fused into one. -/
theorem GProv.mix {Γ Δ : List Formula} (h : GProv Γ) (h' : GProv Δ) : GProv (Γ ++ Δ) :=
  let ⟨d⟩ := h
  let ⟨d'⟩ := h'
  d.carry fun _ he =>
    (d'.carry fun _ hb => (gProvCF_fuse hb he.index he.positive).gProv).perm
      List.perm_append_comm

/-- **Without cut.** -/
theorem GProvCF.mix {Γ Δ : List Formula} (h : GProvCF Γ) (h' : GProvCF Δ) : GProvCF (Γ ++ Δ) :=
  let ⟨d, hd⟩ := h
  let ⟨d', hd'⟩ := h'
  d.carryCF (fun _ he =>
    (d'.carryCF (fun _ hb => gProvCF_fuse hb he.index he.positive) hd').perm
      List.perm_append_comm) hd

/-- **Atomic weakening is admissible in G**: the literal added to an axiom, with a fresh
variable. -/
theorem GProv.weak {Γ : List Formula} (s : Bool) (i : Nat) (h : GProv Γ) : GProv (lit s i :: Γ) :=
  let ⟨d⟩ := h
  (d.carry (Ξ := [lit s i]) fun _ he =>
    (gProvCF_fuse (e := [(s, i, 0)]) he (by simp) (by simp)).gProv).perm List.perm_append_comm

/-- **Without cut.** -/
theorem GProvCF.weak {Γ : List Formula} (s : Bool) (i : Nat) (h : GProvCF Γ) :
    GProvCF (lit s i :: Γ) :=
  let ⟨d, hd⟩ := h
  (d.carryCF (Ξ := [lit s i]) (fun _ he =>
    gProvCF_fuse (e := [(s, i, 0)]) he (by simp) (by simp)) hd).perm List.perm_append_comm

/-- **The translation of `M` into G**, for provability. -/
theorem MDeriv.toG : ∀ {Γ : List Formula}, MDeriv Γ → GProv Γ
  | _, .ax i => ⟨.ax (binaryAxiom i) (binaryAxiom_gAxiom i)⟩
  | _, .par d => let ⟨g⟩ := toG d; ⟨.par g⟩
  | _, .tensor d d' => let ⟨g⟩ := toG d; let ⟨g'⟩ := toG d'; ⟨.tensor g g'⟩
  | _, .mix d d' => (toG d).mix (toG d')
  | _, .weak s i d => (toG d).weak s i
  | _, .perm p d => (toG d).perm p
  | _, .cut d d' => (toG d).cut (toG d')

/-- **Without cut.** -/
theorem MDeriv.toGCF : ∀ {Γ : List Formula} (d : MDeriv Γ), d.CutFree → GProvCF Γ
  | _, .ax i, _ => ⟨.ax (binaryAxiom i) (binaryAxiom_gAxiom i), trivial⟩
  | _, .par d, h => let ⟨g, hg⟩ := toGCF d h; ⟨.par g, hg⟩
  | _, .tensor d d', h =>
      let ⟨g, hg⟩ := toGCF d h.1
      let ⟨g', hg'⟩ := toGCF d' h.2
      ⟨.tensor g g', hg, hg'⟩
  | _, .mix d d', h => (toGCF d h.1).mix (toGCF d' h.2)
  | _, .weak s i d, h => (toGCF d h).weak s i
  | _, .perm p d, h => (toGCF d h).perm p
  | _, .cut _ _, h => h.elim

/-- **G proves exactly what MLL + MIX + atomic weakening proves**, with cut. -/
theorem gProv_iff (Γ : List Formula) : GProv Γ ↔ Nonempty (MDeriv Γ) :=
  ⟨fun ⟨d⟩ => ⟨d.toM⟩, fun ⟨d⟩ => d.toG⟩

/-- **And exactly what MLL + atomic weakening proves, with cut**: MIX is admissible there. -/
theorem gProv_iff_mixFree (Γ : List Formula) : GProv Γ ↔ ∃ d : MDeriv Γ, d.MixFree :=
  ⟨fun ⟨d⟩ => ⟨d.toM, (GDeriv.toM_free d).1⟩, fun ⟨d, _⟩ => d.toG⟩

/-- **Cut-free G proves exactly what cut-free MLL + MIX + atomic weakening proves.** -/
theorem gProvCF_iff (Γ : List Formula) : GProvCF Γ ↔ ∃ d : MDeriv Γ, d.CutFree :=
  ⟨fun ⟨d, hd⟩ => ⟨d.toM, (GDeriv.toM_free d).2 hd⟩, fun ⟨d, hd⟩ => d.toGCF hd⟩

/-- **And exactly what cut-free MLL + atomic weakening proves**: MIX is admissible there. -/
theorem gProvCF_iff_mixFree (Γ : List Formula) :
    GProvCF Γ ↔ ∃ d : MDeriv Γ, d.CutFree ∧ d.MixFree :=
  ⟨fun ⟨d, hd⟩ => ⟨d.toM, (GDeriv.toM_free d).2 hd, (GDeriv.toM_free d).1⟩,
    fun ⟨d, hd, _⟩ => d.toGCF hd⟩

end Backward

end TranscendentalSyntax.MLL.LocalisedStellar
