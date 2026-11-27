import Experiments.LocalisedStellar.GeneralisedAxiomProvability
import Experiments.LocalisedStellar.LinearComposition

/-!
# The localised stellar model: the calculus G_lin of linear generalised axioms

**G_lin** (`GLinAxiom`, `glin`): G restricted to linear axioms, those in which every variable has
exactly one positive and one negative entry (`LinEntries`). A derivation is in G_lin when all its
axioms are.

**The static correspondence, restricted** (`linNet_gnetStatic`, `exists_glin_net`). The net of a
cut-free G_lin derivation is a linear G-net, and every linear G-net is presented by the net of a
cut-free G_lin derivation: the blocks of a cut-free derivation are its axioms, moved, and their
linearity is the linearity of the block net (`linClasses_blockNet_iff`, `blocks_lin_iff_glin`).
Static: no execution and no `hMGU`; the converse goes through the sequentialisation of G-nets
(`GNet.exists_gderiv_net'`).

**Provability** (`gLinProvCF_iff`): cut-free G_lin proves exactly what MLL+MIX proves (the main
library's `Derivation`, with binary MIX and no cut).
- From MLL+MIX to G_lin: the axiom is a binary linear axiom, and MIX is admissible by fusing an
  axiom of each premise, the variables of one made fresh (`gLinAxiom_fuse`, `GLinProvCF.mix`),
  which keeps linearity.
- From G_lin to MLL+MIX: a linear axiom is its pairs, each an axiom, joined by MIX and exchanged
  (`dProv_of_linear`).

**Not in Lean:** G_lin with cut. That G's cut reductions keep linearity (an atomic merge of two
linear axioms is linear) is by hand (#58 issuecomment-7199501107).

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.LinearComposition`, `LocalisedStellar.GeneralisedAxiomProvability`,
`LocalisedStellar.GSequentialisation` and `LocalisedStellar.GStaticCorrectness`, through their
definitions and theorems. Provability is syntax: none of the model's items.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/LinearCalculus.lean`, of branch `research/c3-linear-sector` at cc00813, with the local tactic
`perm_by_count`, unchanged but for these:
- the namespace: the model's, `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.ProbeLinear`;
- the probe's `axBlock` is not ported: it is `CompositionExecution.axBlock`, with the same
  definition, which the module uses;
- one name: the probe's `blocks_ax` is `blocks_ax_eq_axBlock`, since `LocalisedStellar.blocks_ax`
  (`LocalisedStellar.GStaticNetsWithCuts`) states the same blocks through `entryBlock`;
- the docstring of `exists_glin_net` names the sequentialisation of G-nets where the probe said
  `main`'s; the header is new.

**Scope.** Cut-free G_lin, at root placements; provability for MLL without units, with binary MIX
and no cut on the MLL+MIX side. The localised, restricted reconstruction of
`LocalisedStellar.Core` for the nets: counting classes, on the library's ray-injective execution,
#292's linear base and stable sites. Not ES2022 as printed.
-/
namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open CompositionExecution

open Classical

/-! ## Linear lists of entries -/

section Entries

/-- **Linear entries**: each variable of an entry has exactly one positive and one negative
entry. -/
def LinEntries {β : Type} (l : List (Bool × β × Nat)) : Prop :=
  ∀ c ∈ l, l.countP (fun c' => c'.1 = true ∧ c'.2.2 = c.2.2) = 1 ∧
    l.countP (fun c' => c'.1 = false ∧ c'.2.2 = c.2.2) = 1

/-- **Linearity sees only the signs and the variables.** -/
theorem linEntries_congr {β γ : Type} {l : List (Bool × β × Nat)} {l' : List (Bool × γ × Nat)}
    (h : l.map (fun c => (c.1, c.2.2)) = l'.map (fun c => (c.1, c.2.2))) :
    LinEntries l ↔ LinEntries l' := by
  have cnt : ∀ (s : Bool) (z : Nat), l.countP (fun c => c.1 = s ∧ c.2.2 = z) =
      l'.countP (fun c => c.1 = s ∧ c.2.2 = z) := by
    intro s z
    have e₁ : l.countP (fun c => c.1 = s ∧ c.2.2 = z) =
        (l.map (fun c => (c.1, c.2.2))).countP (fun x => x.1 = s ∧ x.2 = z) := by
      rw [List.countP_map]
      rfl
    have e₂ : l'.countP (fun c => c.1 = s ∧ c.2.2 = z) =
        (l'.map (fun c => (c.1, c.2.2))).countP (fun x => x.1 = s ∧ x.2 = z) := by
      rw [List.countP_map]
      rfl
    rw [e₁, e₂, h]
  have mem : ∀ {β γ : Type} {l : List (Bool × β × Nat)} {l' : List (Bool × γ × Nat)},
      l.map (fun c => (c.1, c.2.2)) = l'.map (fun c => (c.1, c.2.2)) →
        ∀ c ∈ l', ∃ c₀ ∈ l, c₀.2.2 = c.2.2 := by
    intro β γ l l' h c hc
    have : (c.1, c.2.2) ∈ l'.map (fun c => (c.1, c.2.2)) :=
      List.mem_map.mpr ⟨c, hc, rfl⟩
    rw [← h] at this
    obtain ⟨c₀, hc₀, e⟩ := List.mem_map.mp this
    exact ⟨c₀, hc₀, congrArg Prod.snd e⟩
  constructor
  · intro hl c hc
    obtain ⟨c₀, hc₀, hz⟩ := mem h c hc
    obtain ⟨h₁, h₂⟩ := hl c₀ hc₀
    rw [hz, cnt] at h₁
    rw [hz, cnt] at h₂
    exact ⟨h₁, h₂⟩
  · intro hl c hc
    obtain ⟨c₀, hc₀, hz⟩ := mem h.symm c hc
    obtain ⟨h₁, h₂⟩ := hl c₀ hc₀
    rw [hz, ← cnt] at h₁
    rw [hz, ← cnt] at h₂
    exact ⟨h₁, h₂⟩

/-- **Moving the addresses keeps a block linear.** -/
theorem linEntries_move_iff (g : SequentVertex → SequentVertex) (b : Block) :
    LinEntries (Block.move g b) ↔ LinEntries b :=
  linEntries_congr (by unfold Block.move; rw [List.map_map]; rfl)

theorem linEntries_axBlock_iff (e : List GEntry) : LinEntries (axBlock e) ↔ LinEntries e := by
  refine linEntries_congr ?_
  unfold axBlock
  rw [List.map_ofFn]
  conv => rhs; rw [← List.ofFn_getElem (xs := e), List.map_ofFn]
  rfl

end Entries

/-! ## Linear block nets -/

section BlockNets

theorem getElem?_of_entryAt {bs : List Block} {k p : Nat} {c : Bool × SequentVertex × Nat}
    (h : entryAt bs k p = some c) : ∃ (hk : k < bs.length) (hp : p < bs[k].length),
      bs[k][p] = c := by
  have hk : k < bs.length := lt_of_entryAt h
  unfold entryAt at h
  rw [List.getElem?_eq_getElem hk, Option.bind_some] at h
  obtain ⟨hp, e⟩ := List.getElem?_eq_some_iff.mp h
  exact ⟨hk, hp, e⟩

/-- **A block net has linear classes exactly when its blocks are linear.** -/
theorem linClasses_blockNet_iff (bs : List Block) :
    LinClasses (blockNet bs) ↔ ∀ b ∈ bs, LinEntries b := by
  constructor
  · intro hl b hb c hc
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hb
    obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hc
    have hcp := entryAt_getElem hk hp
    obtain ⟨p', c', hc', e₁, e₂, hu⟩ := blocks_lin hl hcp
    obtain ⟨hk', hp', ec⟩ := getElem?_of_entryAt hc'
    subst ec
    -- positions with the variable: `p`, of sign `c.1`, and `p'`, of the other sign
    have one : ∀ s : Bool, bs[k].countP (fun c'' => c''.1 = s ∧ c''.2.2 = bs[k][p].2.2) ≤ 1 :=
      fun s => countP_le_one_of_positions fun q₁ q₂ h₁ h₂ hP₁ hP₂ => by
        simp at hP₁ hP₂
        rcases hu q₁ _ (entryAt_getElem hk h₁) hP₁.2 with rfl | rfl <;>
          rcases hu q₂ _ (entryAt_getElem hk h₂) hP₂.2 with rfl | rfl
        · rfl
        · exfalso
          have := hP₁.1.trans hP₂.1.symm
          rw [e₁] at this
          cases h' : bs[k][q₁].1 <;> rw [h'] at this <;> simp at this
        · exfalso
          have := hP₁.1.trans hP₂.1.symm
          rw [e₁] at this
          cases h' : bs[k][q₂].1 <;> rw [h'] at this <;> simp at this
        · rfl
    have pos₁ : 0 < bs[k].countP (fun c'' => c''.1 = bs[k][p].1 ∧ c''.2.2 = bs[k][p].2.2) :=
      List.countP_pos_iff.mpr ⟨_, List.getElem_mem hp, by simp⟩
    have pos₂ : 0 < bs[k].countP (fun c'' => c''.1 = !bs[k][p].1 ∧ c''.2.2 = bs[k][p].2.2) :=
      List.countP_pos_iff.mpr ⟨_, List.getElem_mem hp', by simp [e₁, e₂]⟩
    have o₁ := one bs[k][p].1
    have o₂ := one (!bs[k][p].1)
    cases hs : bs[k][p].1 with
    | true =>
        rw [hs] at pos₁ pos₂ o₁ o₂
        simp only [Bool.not_true] at pos₂ o₂
        exact ⟨by omega, by omega⟩
    | false =>
        rw [hs] at pos₁ pos₂ o₁ o₂
        simp only [Bool.not_false] at pos₂ o₂
        exact ⟨by omega, by omega⟩
  · intro h
    refine linClasses_of_blocks fun k p c hc => ?_
    obtain ⟨hk, hp, rfl⟩ := getElem?_of_entryAt hc
    obtain ⟨ht, hf⟩ := h bs[k] (List.getElem_mem hk) bs[k][p] (List.getElem_mem hp)
    have cnt : ∀ s : Bool,
        bs[k].countP (fun c'' => c''.1 = s ∧ c''.2.2 = bs[k][p].2.2) = 1 := fun s => by
      cases s
      · exact hf
      · exact ht
    have posn : 0 < bs[k].countP (fun c'' => c''.1 = !bs[k][p].1 ∧ c''.2.2 = bs[k][p].2.2) := by
      rw [cnt]
      omega
    obtain ⟨c', hc', hP'⟩ := List.countP_pos_iff.mp posn
    simp at hP'
    obtain ⟨p', hp', rfl⟩ := List.getElem_of_mem hc'
    refine ⟨p', bs[k][p'], entryAt_getElem hk hp', hP'.1, hP'.2, fun q c'' hq hz => ?_⟩
    obtain ⟨hk'', hq', ec⟩ := getElem?_of_entryAt hq
    subst ec
    have uniq : ∀ s : Bool, ∀ (q₁ q₂ : Nat) (h₁ : q₁ < bs[k].length) (h₂ : q₂ < bs[k].length),
        bs[k][q₁].1 = s → bs[k][q₁].2.2 = bs[k][p].2.2 → bs[k][q₂].1 = s →
          bs[k][q₂].2.2 = bs[k][p].2.2 → q₁ = q₂ := fun s q₁ q₂ h₁ h₂ a₁ b₁ a₂ b₂ =>
      positions_eq_of_countP_le_one (Nat.le_of_eq (cnt s)) q₁ q₂ h₁ h₂ (by simp [a₁, b₁])
        (by simp [a₂, b₂])
    by_cases hs : bs[k][q].1 = bs[k][p].1
    · exact .inl (uniq _ q p hq' hp hs hz rfl rfl)
    · have hs' : bs[k][q].1 = !bs[k][p].1 := by
        generalize bs[k][q].1 = x at hs ⊢
        generalize bs[k][p].1 = y at hs ⊢
        cases x <;> cases y <;> simp at hs ⊢
      exact .inr (uniq _ q p' hq' hp' hs' hz hP'.1 hP'.2)

end BlockNets

/-! ## G_lin and the static correspondence -/

section Calculus

/-- **A linear generalised axiom.** -/
def GLinAxiom (e : List GEntry) : Prop := LinEntries e

/-- **A derivation of G_lin**: every axiom of it is linear. -/
def glin : {Γ : List Formula} → GDeriv Γ → Prop
  | _, .ax e _ => GLinAxiom e
  | _, .par d => glin d
  | _, .tensor d d' => glin d ∧ glin d'
  | _, .exch _ d => glin d
  | _, .cut d d' => glin d ∧ glin d'

theorem blocks_ax_eq_axBlock (e : List GEntry) (h : GAxiom e) :
    (GDeriv.ax e h).blocks = [axBlock e] := rfl

/-- **A cut-free derivation is in G_lin exactly when its blocks are linear.** -/
theorem blocks_lin_iff_glin : ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree →
    (glin d ↔ ∀ b ∈ d.blocks, LinEntries b)
  | _, .ax e h, _ => by
      rw [blocks_ax_eq_axBlock]
      simp only [List.mem_singleton, forall_eq]
      exact (linEntries_axBlock_iff e).symm
  | _, .par d, hd => by
      show glin d ↔ ∀ b ∈ d.blocks.map (Block.move parAddr), LinEntries b
      rw [blocks_lin_iff_glin d hd]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        linEntries_move_iff]
  | _, .tensor (Γ := Γ) d d', hd => by
      show glin d ∧ glin d' ↔ ∀ b ∈ d.blocks.map (Block.move tensorAddrL) ++
        d'.blocks.map (Block.move (tensorAddrR Γ.length)), LinEntries b
      rw [blocks_lin_iff_glin d hd.1, blocks_lin_iff_glin d' hd.2]
      simp only [List.mem_append, List.mem_map]
      constructor
      · rintro ⟨h₁, h₂⟩ b (⟨b₀, hb₀, rfl⟩ | ⟨b₀, hb₀, rfl⟩)
        · exact (linEntries_move_iff _ _).mpr (h₁ b₀ hb₀)
        · exact (linEntries_move_iff _ _).mpr (h₂ b₀ hb₀)
      · intro h
        exact ⟨fun b hb => (linEntries_move_iff _ _).mp (h _ (.inl ⟨b, hb, rfl⟩)),
          fun b hb => (linEntries_move_iff _ _).mp (h _ (.inr ⟨b, hb, rfl⟩))⟩
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, hd => by
      show glin d ↔ ∀ b ∈ d.blocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos)),
        LinEntries b
      rw [blocks_lin_iff_glin d hd]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
        linEntries_move_iff]
  | _, .cut _ _, hd => hd.elim

/-- **The static correspondence, restricted (1)**: the net of a cut-free G_lin derivation is a
linear G-net. -/
theorem linNet_gnetStatic {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) (hl : glin d) :
    LinNet (d.gnetStatic hd) := by
  show LinClasses (blockNet d.blocks)
  exact (linClasses_blockNet_iff _).mpr ((blocks_lin_iff_glin d hd).mp hl)

/-- **The static correspondence, restricted (2)**: every linear G-net is presented by the net of
a cut-free G_lin derivation (the sequentialisation of G-nets, whose blocks are then linear). -/
theorem exists_glin_net {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) (hN : LinNet N) :
    ∃ d : GDeriv Γ, d.CutFree ∧ glin d ∧ d.net.PresentationEquivalent N.stars := by
  obtain ⟨d, hd, he⟩ := GNet.exists_gderiv_net' N
  have hl : LinClasses d.net :=
    LinClasses.of_presentationEquivalent hN (presentationEquivalent_symm he)
  exact ⟨d, hd, (blocks_lin_iff_glin d hd).mpr ((linClasses_blockNet_iff _).mp hl), he⟩

end Calculus

/-! ## Provability: cut-free G_lin proves what MLL+MIX proves -/

section Provability

/-- Close a permutation goal between explicit lists, by counting. -/
local macro "perm_by_count" : tactic => `(tactic| (
  rw [List.perm_iff_count]; intro a
  simp only [List.count_append, List.count_cons, List.count_nil]; omega))

/-- **Cut-free G_lin proves `⊢ Γ`.** -/
def GLinProvCF (Γ : List Formula) : Prop := ∃ d : GDeriv Γ, d.CutFree ∧ glin d

/-- **MLL+MIX proves `⊢ Γ`**: the library's `Derivation`, with binary MIX and no cut. -/
def DProv (Γ : List Formula) : Prop := Nonempty (Derivation Γ)

theorem GLinProvCF.perm_aux {l₁ l₂ : List Formula} (p : l₁.Perm l₂) :
    ∀ pre : List Formula, GLinProvCF (pre ++ l₁) → GLinProvCF (pre ++ l₂) := by
  induction p with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun pre h => by simpa using ih (pre ++ [x]) (by simpa using h)
  | swap x y l => exact fun pre ⟨d, hd, hl⟩ => ⟨GDeriv.exch pre d, hd, hl⟩
  | trans _ _ ih₁ ih₂ => exact fun pre h => ih₂ pre (ih₁ pre h)

/-- **Exchange, by any permutation**, in cut-free G_lin. -/
theorem GLinProvCF.perm {l₁ l₂ : List Formula} (h : GLinProvCF l₁) (p : l₁.Perm l₂) :
    GLinProvCF l₂ :=
  GLinProvCF.perm_aux p [] h

theorem DProv.perm_aux {l₁ l₂ : List Formula} (p : l₁.Perm l₂) :
    ∀ pre : List Formula, DProv (pre ++ l₁) → DProv (pre ++ l₂) := by
  induction p with
  | nil => exact fun _ h => h
  | cons x _ ih => exact fun pre h => by simpa using ih (pre ++ [x]) (by simpa using h)
  | swap x y l => exact fun pre ⟨d⟩ => ⟨Derivation.exch pre d⟩
  | trans _ _ ih₁ ih₂ => exact fun pre h => ih₂ pre (ih₁ pre h)

/-- **Exchange, by any permutation**, in MLL+MIX. -/
theorem DProv.perm {l₁ l₂ : List Formula} (h : DProv l₁) (p : l₁.Perm l₂) : DProv l₂ :=
  DProv.perm_aux p [] h

/-- **A cut-free G_lin derivation carries a context in one of its axioms**: if every linear axiom
carries `Ξ`, every cut-free G_lin derivation does (`GDeriv.carryCF`, keeping linearity). -/
theorem carryLin {Ξ : List Formula}
    (hax : ∀ e, GAxiom e → GLinAxiom e → GLinProvCF (GAxiom.sequent e ++ Ξ)) :
    ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree → glin d → GLinProvCF (Γ ++ Ξ)
  | _, .ax e h, _, hl => hax e h hl
  | _, .par d, hd, hl => let ⟨d', h', l'⟩ := carryLin hax d hd hl; ⟨.par d', h', l'⟩
  | _, .tensor d d₂, hd, hl =>
      let ⟨d', h', l'⟩ := carryLin hax d hd.1 hl.1
      (show GLinProvCF (.tensor _ _ :: ((_ ++ Ξ) ++ _)) from
        ⟨.tensor d' d₂, ⟨h', hd.2⟩, ⟨l', hl.2⟩⟩).perm (by perm_by_count)
  | _, .exch _ d, hd, hl => (carryLin hax d hd hl).perm (by perm_by_count)
  | _, .cut _ _, hd, _ => hd.elim

/-- **Two linear axioms fused into one**, the variables of the second made fresh, are linear. -/
theorem gLinAxiom_fuse {b e : List GEntry} (hb : GLinAxiom b) (he : GLinAxiom e) :
    GLinAxiom (b ++ shiftVars (varBound b) e) := by
  have shift : ∀ (s : Bool) (z : Nat), (shiftVars (varBound b) e).countP
      (fun c => c.1 = s ∧ c.2.2 = z + varBound b) = e.countP (fun c => c.1 = s ∧ c.2.2 = z) := by
    intro s z
    unfold shiftVars
    rw [List.countP_map]
    exact List.countP_congr fun c _ => by simp
  have none_b : ∀ (s : Bool) (z : Nat), varBound b ≤ z →
      b.countP (fun c => c.1 = s ∧ c.2.2 = z) = 0 := fun s z hz =>
    List.countP_eq_zero.mpr fun c hc h => by
      have := lt_varBound hc
      simp at h
      omega
  have none_e : ∀ (s : Bool) (z : Nat), z < varBound b →
      (shiftVars (varBound b) e).countP (fun c => c.1 = s ∧ c.2.2 = z) = 0 := fun s z hz =>
    List.countP_eq_zero.mpr fun c hc h => by
      unfold shiftVars at hc
      obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc
      simp at h
      omega
  intro c hc
  rw [List.countP_append, List.countP_append]
  rcases List.mem_append.mp hc with hc | hc
  · have hz := lt_varBound hc
    obtain ⟨h₁, h₂⟩ := hb c hc
    rw [h₁, h₂, none_e true _ hz, none_e false _ hz]
    exact ⟨rfl, rfl⟩
  · unfold shiftVars at hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    obtain ⟨h₁, h₂⟩ := he d hd
    simp only
    rw [none_b true _ (by omega), none_b false _ (by omega), shift true d.2.2, shift false d.2.2,
      h₁, h₂]
    exact ⟨rfl, rfl⟩

theorem gLinProvCF_fuse {b e : List GEntry} (hb : GAxiom b) (hlb : GLinAxiom b) (he : GAxiom e)
    (hle : GLinAxiom e) : GLinProvCF (GAxiom.sequent b ++ GAxiom.sequent e) := by
  have h : GAxiom.sequent (b ++ shiftVars (varBound b) e) =
      GAxiom.sequent b ++ GAxiom.sequent e := by
    simp only [GAxiom.sequent, shiftVars, List.map_append, List.map_map]
    rfl
  exact h ▸ ⟨.ax _ (gAxiom_fuse hb he.index he.positive), trivial, gLinAxiom_fuse hlb hle⟩

/-- **MIX is admissible in cut-free G_lin**: one axiom of each premise fused into one. -/
theorem GLinProvCF.mix {Γ Δ : List Formula} (h : GLinProvCF Γ) (h' : GLinProvCF Δ) :
    GLinProvCF (Γ ++ Δ) :=
  let ⟨d, hd, hl⟩ := h
  let ⟨d', hd', hl'⟩ := h'
  carryLin (fun _ he hle =>
    (carryLin (fun _ hb hlb => gLinProvCF_fuse hb hlb he hle) d' hd' hl').perm
      List.perm_append_comm) d hd hl

/-- **The binary axiom is linear.** -/
theorem gLinAxiom_binaryAxiom (i : Nat) : GLinAxiom (binaryAxiom i) := by
  intro c hc
  simp only [binaryAxiom, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> simp [binaryAxiom]

/-- **From MLL+MIX to cut-free G_lin.** -/
theorem gLinProvCF_of_derivation : ∀ {Γ : List Formula}, Derivation Γ → GLinProvCF Γ
  | _, .ax i => ⟨.ax (binaryAxiom i) (binaryAxiom_gAxiom i), trivial, gLinAxiom_binaryAxiom i⟩
  | _, .par d => let ⟨g, hg, hl⟩ := gLinProvCF_of_derivation d; ⟨.par g, hg, hl⟩
  | _, .tensor d d' =>
      let ⟨g, hg, hl⟩ := gLinProvCF_of_derivation d
      let ⟨g', hg', hl'⟩ := gLinProvCF_of_derivation d'
      ⟨.tensor g g', ⟨hg, hg'⟩, ⟨hl, hl'⟩⟩
  | _, .mix d d' => (gLinProvCF_of_derivation d).mix (gLinProvCF_of_derivation d')
  | _, .exch Γ d => let ⟨g, hg, hl⟩ := gLinProvCF_of_derivation d; ⟨.exch Γ g, hg, hl⟩

/-- **A pair of dual literals is provable in MLL+MIX.** -/
theorem dProv_pair (s : Bool) (i : Nat) : DProv [lit s i, lit (!s) i] := by
  cases s with
  | true => exact ⟨Derivation.ax i⟩
  | false => exact ⟨Derivation.exch [] (A := .atom i) (B := .negAtom i) (Δ := []) (Derivation.ax i)⟩

/-- **A linear axiom is provable in MLL+MIX**: its pairs, each an axiom, joined by MIX, then
exchanged. By induction on its length: the first entry and its mate are removed. -/
theorem dProv_of_linear : ∀ (n : Nat) (e : List GEntry), e.length ≤ n → e ≠ [] →
    (∀ c ∈ e, ∀ c' ∈ e, c.2.2 = c'.2.2 → c.2.1 = c'.2.1) → LinEntries e →
      DProv (GAxiom.sequent e)
  | 0, e, hn, hne, _, _ => absurd (List.length_eq_zero_iff.mp (by omega)) hne
  | n + 1, [], _, hne, _, _ => absurd rfl hne
  | n + 1, c :: rest, hn, _, hidx, hlin => by
      obtain ⟨h₁, h₂⟩ := hlin c List.mem_cons_self
      -- in `rest`: no entry of `c`'s sign with its variable, and one of the other sign
      have hsame : rest.countP (fun d => d.1 = c.1 ∧ d.2.2 = c.2.2) = 0 := by
        cases hs : c.1 with
        | true =>
            rw [List.countP_cons] at h₁
            simp [hs] at h₁
            simpa using h₁
        | false =>
            rw [List.countP_cons] at h₂
            simp [hs] at h₂
            simpa using h₂
      have hother : rest.countP (fun d => d.1 = !c.1 ∧ d.2.2 = c.2.2) = 1 := by
        cases hs : c.1 with
        | true =>
            rw [List.countP_cons] at h₂
            simp [hs] at h₂
            simpa using h₂
        | false =>
            rw [List.countP_cons] at h₁
            simp [hs] at h₁
            simpa using h₁
      -- the entries of `rest` with `c`'s variable: one, the mate
      have hvar : rest.countP (fun d => d.2.2 = c.2.2) = 1 := by
        have hs := countP_split (fun d : GEntry => d.2.2 = c.2.2) (fun d => d.1 = c.1) rest
        have e₁ : rest.countP (fun d => (d.1 = c.1 : Bool) && (d.2.2 = c.2.2 : Bool)) =
            rest.countP (fun d => d.1 = c.1 ∧ d.2.2 = c.2.2) :=
          List.countP_congr fun d _ => by simp
        have e₂ : rest.countP (fun d => !(d.1 = c.1 : Bool) && (d.2.2 = c.2.2 : Bool)) =
            rest.countP (fun d => d.1 = !c.1 ∧ d.2.2 = c.2.2) :=
          List.countP_congr fun d _ => by cases d.1 <;> cases c.1 <;> simp
        omega
      obtain ⟨c', hc', hP'⟩ := List.countP_pos_iff.mp (show 0 < rest.countP
        (fun d => d.1 = !c.1 ∧ d.2.2 = c.2.2) by omega)
      simp at hP'
      have hi : c'.2.1 = c.2.1 := hidx c' (List.mem_cons_of_mem _ hc') c List.mem_cons_self hP'.2
      -- `rest` is its mate and the entries of the other variables
      let rest' := rest.filter fun d => d.2.2 != c.2.2
      have hfilt : rest.filter (fun d => d.2.2 == c.2.2) = [c'] := by
        have hlen : (rest.filter fun d => d.2.2 == c.2.2).length = 1 := by
          rw [← List.countP_eq_length_filter, ← hvar]
          exact List.countP_congr fun d _ => by simp
        have hmem : c' ∈ rest.filter fun d => d.2.2 == c.2.2 :=
          List.mem_filter.mpr ⟨hc', by simp [hP'.2]⟩
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen
        rw [hx] at hmem ⊢
        rw [List.mem_singleton.mp hmem]
      have hperm : rest.Perm (c' :: rest') := by
        have := List.filter_append_perm (fun d : GEntry => d.2.2 == c.2.2) rest
        rw [hfilt] at this
        refine this.symm.trans (List.Perm.of_eq ?_)
        simp only [List.singleton_append, rest']
        rfl
      have hseq : (GAxiom.sequent (c :: rest)).Perm
          ([lit c.1 c.2.1, lit (!c.1) c.2.1] ++ GAxiom.sequent rest') := by
        unfold GAxiom.sequent
        rw [List.map_cons]
        have := hperm.map fun d : GEntry => lit d.1 d.2.1
        rw [List.map_cons, hP'.1, hi] at this
        exact this.cons _
      by_cases hr : rest' = []
      · rw [hr] at hseq
        exact (dProv_pair c.1 c.2.1).perm hseq.symm
      · have hlen' : rest'.length ≤ n := by
          have := hperm.length_eq
          simp at this hn
          omega
        have hidx' : ∀ d ∈ rest', ∀ d' ∈ rest', d.2.2 = d'.2.2 → d.2.1 = d'.2.1 :=
          fun d hd d' hd' h => hidx d (List.mem_cons_of_mem _ (List.mem_filter.mp hd).1) d'
            (List.mem_cons_of_mem _ (List.mem_filter.mp hd').1) h
        have hlin' : LinEntries rest' := by
          intro d hd
          have hdz : d.2.2 ≠ c.2.2 := by simpa using (List.mem_filter.mp hd).2
          have hdr := (List.mem_filter.mp hd).1
          obtain ⟨g₁, g₂⟩ := hlin d (List.mem_cons_of_mem _ hdr)
          have red : ∀ s : Bool, rest'.countP (fun d' => d'.1 = s ∧ d'.2.2 = d.2.2) =
              (c :: rest).countP (fun d' => d'.1 = s ∧ d'.2.2 = d.2.2) := by
            intro s
            rw [List.countP_cons, List.countP_filter]
            have : ¬ (c.1 = s ∧ c.2.2 = d.2.2) := fun h => hdz h.2.symm
            simp only [this]
            exact List.countP_congr fun d' _ => by
              constructor
              · intro h
                simp at h ⊢
                exact h.1
              · intro h
                simp at h ⊢
                exact ⟨h, by rw [h.2]; exact hdz⟩
          exact ⟨(red true).trans g₁, (red false).trans g₂⟩
        obtain ⟨d'⟩ := dProv_of_linear n rest' hlen' hr hidx' hlin'
        obtain ⟨dp⟩ := dProv_pair c.1 c.2.1
        exact DProv.perm ⟨Derivation.mix dp d'⟩ hseq.symm

/-- **From cut-free G_lin to MLL+MIX.** -/
theorem dProv_of_glin : ∀ {Γ : List Formula} (d : GDeriv Γ), d.CutFree → glin d → DProv Γ
  | _, .ax e h, _, hl => by
      obtain ⟨i, z, hz, -⟩ := h.polar
      exact dProv_of_linear e.length e (Nat.le_refl _) (List.ne_nil_of_mem hz) h.index hl
  | _, .par d, hd, hl => let ⟨d'⟩ := dProv_of_glin d hd hl; ⟨.par d'⟩
  | _, .tensor d d', hd, hl =>
      let ⟨g⟩ := dProv_of_glin d hd.1 hl.1
      let ⟨g'⟩ := dProv_of_glin d' hd.2 hl.2
      ⟨.tensor g g'⟩
  | _, .exch Γ d, hd, hl => let ⟨d'⟩ := dProv_of_glin d hd hl; ⟨.exch Γ d'⟩
  | _, .cut _ _, hd, _ => hd.elim

/-- **Cut-free G_lin proves exactly what MLL+MIX proves.** -/
theorem gLinProvCF_iff (Γ : List Formula) : GLinProvCF Γ ↔ DProv Γ :=
  ⟨fun ⟨d, hd, hl⟩ => dProv_of_glin d hd hl, fun ⟨d⟩ => gLinProvCF_of_derivation d⟩

end Provability

end TranscendentalSyntax.MLL.LocalisedStellar
