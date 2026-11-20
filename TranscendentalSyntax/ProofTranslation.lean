import TranscendentalSyntax.StructureIsomorphism

/-!
# The translation of sequent proofs into proof structures

ES2022 Figure 24 translates MLL+MIX sequent calculus derivations into labelled proof structures
(Def 4.5): an axiom becomes an axiom link, a ⅋ or ⊗ rule a par or tensor link with a new
conclusion, and MIX a juxtaposition. This module gives that translation for #321's cut-free
calculus (`Derivation`) and shows that it is isomorphic, labels matching, to #315's structure of
the derivation's linking.

**The translation** (`Derivation.translate`), by recursion on the derivation. An axiom
`⊢ Xᵢ, Xᵢ^⊥` gives two positions and an axiom link; a ⅋ or ⊗ rule adds a par or tensor link on
the active conclusions and one new position, its conclusion; MIX juxtaposes the two translations
(`ProofStructure.juxtapose`'s positions, `ProofLayout.sum`); exchange permutes the conclusions.
The result is a `LabelledStructure`: a `ProofStructure` with a labelling of its positions.

**What is proved about it.** It is well formed (`Derivation.translate_wellFormed`), cut-free
(`Derivation.translate_cuts`), well typed by its labelling (`Derivation.translate_wellTyped`),
and its conclusions are labelled by `Γ`, in order (`Derivation.translate_conclusions`): an
equality, not only a permutation. Its axioms' names (#216) are the derivation's linking
(`Derivation.axiomLinking_translate`), so it is isomorphic to `structureOf Γ d.linking` along the
names' positions, with the labels of `⊢ Γ` (`Derivation.translate_iso`).

**The readings.**
- *Atomic axioms.* Figure 24 has an axiom `⊢ A, A^⊥` for every formula `A`; #321's calculus
  has atomic axioms only, as the library's typing (`ProofStructure.WellTyped`) does. By hand, a
  compound axiom is η-expandable into atomic ones; that is not formalised here.
- *Lists.* ES2022 §4.1 reads sequents as sets of formulas; #321's are lists, with an exchange
  rule, which Figure 24 does not have. The translation of an exchange permutes the conclusions.
- *Positions up to isomorphism.* Figure 24 names no vertices, so the translation is determined
  up to the choice of positions; the one here numbers them in the order the rules are applied,
  and the comparison with other structures is #333's `ProofStructure.IsoVia`.
- *Cut-free.* #321's calculus has no cut rule, so Figure 24's cut case is not translated.

**Not claimed.** Figure 24's cut and compound-axiom cases; that every translation of the source
(on sets, with compound axioms) is isomorphic to one here.
-/

namespace TranscendentalSyntax.MLL

open ProofLikeStructure ProofStructure

/-- **A labelled proof structure** (ES2022 Def 4.5): a `ProofStructure` on `Fin n` and a formula
for each position. -/
structure LabelledStructure where
  n : Nat
  p : ProofStructure n
  label : Fin n → Formula

/-! ## Linkings up to orientation and order -/

theorem Reorient.trans {A B C : Links} (h : Reorient A B) (h' : Reorient B C) : Reorient A C := by
  induction h generalizing C with
  | nil => exact h'
  | cons he _ ih =>
      cases h' with
      | cons hf rest =>
          refine .cons ?_ (ih rest)
          rcases he with rfl | rfl <;> rcases hf with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
          · exact .inr rfl
          · exact .inl rfl

/-- **Reorienting commutes with permuting.** -/
theorem Reorient.of_perm {X Y Z : Links} (hp : X.Perm Y) (h : Reorient Y Z) :
    ∃ W, Reorient X W ∧ W.Perm Z := by
  induction hp generalizing Z with
  | nil => exact ⟨Z, h, .refl _⟩
  | cons x _ ih =>
      cases h with
      | cons hf rest =>
          obtain ⟨W, hW, hp⟩ := ih rest
          exact ⟨_, .cons hf hW, hp.cons _⟩
  | swap x y l =>
      cases h with
      | cons hx rest =>
          cases rest with
          | cons hy rest => exact ⟨_, .cons hy (.cons hx rest), .swap _ _ _⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨W₂, hW₂, hp₂⟩ := ih₂ h
      obtain ⟨W₁, hW₁, hp₁⟩ := ih₁ hW₂
      exact ⟨W₁, hW₁, hp₁.trans hp₂⟩

theorem LinkEquiv.symm {L L' : Links} (h : LinkEquiv L L') : LinkEquiv L' L := by
  obtain ⟨M, hM, hp⟩ := h
  obtain ⟨W, hW, hWp⟩ := Reorient.of_perm hp.symm hM.symm
  exact ⟨W, hW, hWp⟩

theorem LinkEquiv.trans {L L' L'' : Links} (h : LinkEquiv L L') (h' : LinkEquiv L' L'') :
    LinkEquiv L L'' := by
  obtain ⟨M, hM, hp⟩ := h
  obtain ⟨M', hM', hp'⟩ := h'
  obtain ⟨W, hW, hWp⟩ := Reorient.of_perm hp hM'
  exact ⟨W, hM.trans hW, hWp.trans hp'⟩

theorem LinkEquiv.of_reorient {L L' : Links} (h : Reorient L L') : LinkEquiv L L' :=
  ⟨L', h, .refl _⟩

/-! ## Functions on juxtaposed and extended positions -/

/-- `f` on the first `m` positions and `g` on the next `k`. -/
def finSum {α : Type} {m k : Nat} (f : Fin m → α) (g : Fin k → α) (v : Fin (m + k)) : α :=
  if h : v.val < m then f ⟨v.val, h⟩ else g ⟨v.val - m, by omega⟩

theorem finSum_castAdd {α : Type} {m k : Nat} (f : Fin m → α) (g : Fin k → α) (v : Fin m) :
    finSum f g (Fin.castAdd k v) = f v := by
  simp [finSum]

theorem finSum_natAdd {α : Type} {m k : Nat} (f : Fin m → α) (g : Fin k → α) (v : Fin k) :
    finSum f g (Fin.natAdd m v) = g v := by
  unfold finSum
  rw [dite_eq_right_of_eq_false (by simp)]
  congr 1
  ext
  simp

theorem finSum_cases {m k : Nat} (v : Fin (m + k)) :
    (∃ u, v = Fin.castAdd k u) ∨ ∃ u, v = Fin.natAdd m u := by
  by_cases h : v.val < m
  · exact .inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  · exact .inr ⟨⟨v.val - m, by omega⟩, Fin.ext (by simp; omega)⟩

/-- `f` on the first `m` positions and `a` on the last. -/
def finSnoc {α : Type} {m : Nat} (f : Fin m → α) (a : α) (v : Fin (m + 1)) : α :=
  if h : v.val < m then f ⟨v.val, h⟩ else a

theorem finSnoc_castSucc {α : Type} {m : Nat} (f : Fin m → α) (a : α) (v : Fin m) :
    finSnoc f a v.castSucc = f v := by
  simp [finSnoc]

theorem finSnoc_last {α : Type} {m : Nat} (f : Fin m → α) (a : α) :
    finSnoc f a (Fin.last m) = a := by
  simp [finSnoc]

theorem finSnoc_cases {m : Nat} (v : Fin (m + 1)) : (∃ u : Fin m, v = u.castSucc) ∨ v = Fin.last m := by
  by_cases h : v.val < m
  · exact .inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  · exact .inr (Fin.ext (by simp; omega))

theorem castSucc_ne_last {m : Nat} (v : Fin m) : v.castSucc ≠ Fin.last m :=
  Fin.ne_of_lt (Fin.castSucc_lt_last v)

theorem BinaryLink.premise_embed {n N : Nat} (τ : Fin n → Fin N) (l : BinaryLink n) (b : Branch) :
    (l.embed τ).premise b = τ (l.premise b) := by
  cases b <;> rfl

/-! ## Layouts of translations -/

/-- **The address of the `j`-th entry of a placement**, `(0, [])` past its end. -/
def placeAt (Θ : Placement) (j : Nat) : SequentVertex :=
  (Θ[j]?.map Prod.snd).getD (0, [])

/-- **A structure under construction**: its conclusions in order, its links, its labelling, and,
for each placement of its conclusions, an address for each position. Every position is live:
those that are not conclusions come first. -/
structure ProofLayout where
  n : Nat
  concl : List (Fin n)
  axioms : List (Edge n)
  tensors : List (BinaryLink n)
  pars : List (BinaryLink n)
  label : Fin n → Formula
  place : Placement → Fin n → SequentVertex

namespace ProofLayout

/-- **The structure of a layout**: every position live, the positions that are not conclusions
first, and no cut. -/
@[reducible] def toStructure (a : ProofLayout) : ProofStructure a.n where
  live := (List.finRange a.n).filter (fun v => decide (v ∉ a.concl)) ++ a.concl
  axioms := a.axioms
  tensors := a.tensors
  pars := a.pars
  cuts := []

/-- **An axiom** `⊢ Xᵢ, Xᵢ^⊥`: two positions, both conclusions, joined by an axiom link. -/
@[reducible] def axiomLayout (i : Nat) : ProofLayout where
  n := 2
  concl := [0, 1]
  axioms := [(0, 1)]
  tensors := []
  pars := []
  label := fun v => if v.val = 0 then .atom i else .negAtom i
  place := fun Θ v => placeAt Θ v.val

/-- **Two layouts side by side** (MIX), the first's positions first; a placement of the
conclusions is split after the first `k`. -/
@[reducible] def sum (a b : ProofLayout) (k : Nat) : ProofLayout where
  n := a.n + b.n
  concl := a.concl.map (Fin.castAdd b.n) ++ b.concl.map (Fin.natAdd a.n)
  axioms := a.axioms.map (edgeEmbed (Fin.castAdd b.n)) ++ b.axioms.map (edgeEmbed (Fin.natAdd a.n))
  tensors := a.tensors.map (BinaryLink.embed (Fin.castAdd b.n)) ++
    b.tensors.map (BinaryLink.embed (Fin.natAdd a.n))
  pars := a.pars.map (BinaryLink.embed (Fin.castAdd b.n)) ++
    b.pars.map (BinaryLink.embed (Fin.natAdd a.n))
  label := finSum a.label b.label
  place := fun Θ => finSum (a.place (Θ.take k)) (b.place (Θ.drop k))

/-- **The placement above a new link**: from `(C, w) :: Θ`, the left premise `A` at `w` followed
by `l`, then the first `k` entries of `Θ`, then the right premise `B` at `w` followed by `r`, then
the rest of `Θ`. -/
def linkPlacement (k : Nat) (A B : Formula) (Θ : Placement) : Placement :=
  (A, child (placeAt Θ 0) .left) :: (Θ.tail.take k ++ (B, child (placeAt Θ 0) .right) :: Θ.tail.drop k)

/-- **A new tensor (`t = true`) or par link** on the conclusions at `0` and `k + 1`, concluding
at one new, last position, which becomes the first conclusion. -/
@[reducible] def link (a : ProofLayout) (k : Nat) (t : Bool) (A B : Formula) : ProofLayout :=
  let cs := a.concl.map Fin.castSucc
  let l : BinaryLink (a.n + 1) :=
    ⟨Fin.last a.n, cs.getD 0 (Fin.last a.n), cs.getD (k + 1) (Fin.last a.n)⟩
  { n := a.n + 1
    concl := Fin.last a.n :: ((cs.drop 1).take k ++ cs.drop (k + 2))
    axioms := a.axioms.map (edgeEmbed Fin.castSucc)
    tensors := a.tensors.map (BinaryLink.embed Fin.castSucc) ++ cond t [l] []
    pars := a.pars.map (BinaryLink.embed Fin.castSucc) ++ cond t [] [l]
    label := finSnoc a.label (cond t (.tensor A B) (.par A B))
    place := fun Θ => finSnoc (a.place (linkPlacement k A B Θ)) (placeAt Θ 0) }

/-- **Exchange** of the conclusions at `k` and `k + 1`. -/
@[reducible] def exch (a : ProofLayout) (k : Nat) : ProofLayout :=
  { a with concl := swapAt k a.concl, place := fun Θ => a.place (swapAt k Θ) }

end ProofLayout

/-! ## The translation -/

namespace Derivation

/-- **The layout of a derivation's translation** (ES2022 Figure 24, cut-free, atomic axioms). -/
def layout : {Γ : List Formula} → Derivation Γ → ProofLayout
  | _, .ax i => ProofLayout.axiomLayout i
  | _, .par (A := A) (B := B) d => d.layout.link 0 false A B
  | _, .tensor (A := A) (B := B) (Γ := Γ) d e =>
      (d.layout.sum e.layout (Γ.length + 1)).link Γ.length true A B
  | _, .mix (Γ := Γ) d e => d.layout.sum e.layout Γ.length
  | _, .exch Γ d => d.layout.exch Γ.length

/-- **The translation of a derivation** (ES2022 Figure 24 for #321's cut-free calculus with
atomic axioms): a labelled proof structure, built by recursion on the derivation. An axiom gives
two positions joined by an axiom link, labelled `Xᵢ` and `Xᵢ^⊥`; a ⅋ or ⊗ rule adds a par or
tensor link on the translations' active conclusions and a new position, labelled `A ⅋ B` or
`A ⊗ B`; MIX juxtaposes the two translations; exchange permutes the conclusions. Every position
is live. -/
def translate {Γ : List Formula} (d : Derivation Γ) : LabelledStructure :=
  ⟨d.layout.n, d.layout.toStructure, d.layout.label⟩

end Derivation

/-! ## What a layout lays out -/

namespace ProofLayout

/-- **`a` lays out a structure with conclusions `Γ`**: its conclusions are distinct; every
position is the target of one link, and the source of one unless it is a conclusion, of none if
it is; the conclusions are labelled by `Γ` and the links are well typed; and, for a placement of
`Γ`, the conclusions are at the placement's addresses and each premise is at its link's
conclusion's address followed by its side. -/
structure Lays (a : ProofLayout) (Γ : List Formula) : Prop where
  nodup : a.concl.Nodup
  intro : ∀ v, a.toStructure.introCount v = 1
  use : ∀ v, a.toStructure.useCount v = if v ∈ a.concl then 0 else 1
  label : a.concl.map a.label = Γ
  typed : a.toStructure.WellTyped a.label = true
  place : ∀ Θ : Placement, Θ.map Prod.fst = Γ → a.concl.map (a.place Θ) = Θ.map Prod.snd
  child : ∀ Θ : Placement, Θ.map Prod.fst = Γ → ∀ l ∈ a.tensors ++ a.pars, ∀ b,
    a.place Θ (l.premise b) = child (a.place Θ l.principal) b

theorem mem_live (a : ProofLayout) (v : Fin a.n) : v ∈ a.toStructure.live := by
  by_cases h : v ∈ a.concl
  · exact List.mem_append_right _ h
  · exact List.mem_append_left _ (List.mem_filter.mpr ⟨List.mem_finRange v, by simpa using h⟩)

variable {a : ProofLayout} {Γ : List Formula}

theorem Lays.wellFormed (h : a.Lays Γ) : a.toStructure.WellFormed = true := by
  refine (wellFormed_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · exact fun e _ => ⟨mem_live a _, mem_live a _⟩
  · exact fun l _ => ⟨mem_live a _, mem_live a _, mem_live a _⟩
  · intro e he
    simp at he
  · exact fun v _ => ⟨h.intro v, by rw [h.use v]; split <;> omega⟩
  show ((List.finRange a.n).filter (fun v => decide (v ∉ a.concl)) ++ a.concl).Nodup
  refine List.nodup_append.mpr ⟨(List.nodup_finRange _).filter _, h.nodup, fun x hx y hy e => ?_⟩
  subst e
  exact (by simpa using (List.mem_filter.mp hx).2 : x ∉ a.concl) hy

theorem Lays.conclusions (h : a.Lays Γ) : a.toStructure.conclusions = a.concl := by
  unfold ProofStructure.conclusions
  show ((List.finRange a.n).filter (fun v => decide (v ∉ a.concl)) ++ a.concl).filter _ = _
  rw [List.filter_append, List.filter_eq_nil_iff.mpr, List.filter_eq_self.mpr, List.nil_append]
  · intro v hv
    rw [h.use v]
    simp [hv]
  · intro v hv
    have hv' : v ∉ a.concl := by simpa using (List.mem_filter.mp hv).2
    rw [h.use v]
    simp [hv']

/-! ### An axiom -/

theorem lays_axiomLayout (i : Nat) : (axiomLayout i).Lays [.atom i, .negAtom i] where
  nodup := (by decide : ([0, 1] : List (Fin 2)).Nodup)
  intro := (by decide : ∀ v : Fin 2,
    (ProofStructure.mk [] [((0 : Fin 2), (1 : Fin 2))] [] [] []).introCount v = 1)
  use := (by decide : ∀ v : Fin 2, (ProofStructure.mk [] [((0 : Fin 2), (1 : Fin 2))] [] [] []).useCount v =
    if v ∈ ([0, 1] : List (Fin 2)) then 0 else 1)
  label := rfl
  typed := by simp [axiomLayout, WellTyped, Formula.IsAtomic, Formula.dual]
  place Θ hΘ :=
    match Θ, hΘ with
    | [_, _], _ => rfl
    | [], h => by cases h
    | [_], h => by simp at h
    | _ :: _ :: _ :: _, h => by simp at h
  child _ _ l hl := by cases hl

/-! ### Two layouts side by side -/

section Sum

variable {b : ProofLayout} {Δ : List Formula} (k : Nat)

theorem introCount_sum (v) : (a.sum b k).toStructure.introCount v =
    (a.toStructure.juxtapose b.toStructure).introCount v := rfl

theorem useCount_sum (v) : (a.sum b k).toStructure.useCount v =
    (a.toStructure.juxtapose b.toStructure).useCount v := rfl

theorem mem_concl_sum_castAdd (v : Fin a.n) :
    Fin.castAdd b.n v ∈ (a.sum b k).concl ↔ v ∈ a.concl := by
  show _ ∈ a.concl.map _ ++ b.concl.map _ ↔ _
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨u, hu, e⟩ | ⟨u, -, hu⟩)
    · rwa [← castAdd_inj.mp e]
    · exact absurd hu (natAdd_ne_castAdd v u)
  · exact fun h => .inl ⟨v, h, rfl⟩

theorem mem_concl_sum_natAdd (v : Fin b.n) :
    Fin.natAdd a.n v ∈ (a.sum b k).concl ↔ v ∈ b.concl := by
  show _ ∈ a.concl.map _ ++ b.concl.map _ ↔ _
  rw [List.mem_append, List.mem_map, List.mem_map]
  constructor
  · rintro (⟨u, -, hu⟩ | ⟨u, hu, e⟩)
    · exact absurd hu (castAdd_ne_natAdd u v)
    · rwa [← natAdd_inj.mp e]
  · exact fun h => .inr ⟨v, h, rfl⟩

theorem sum_axioms : (a.sum b k).axioms =
    a.axioms.map (edgeEmbed (Fin.castAdd b.n)) ++ b.axioms.map (edgeEmbed (Fin.natAdd a.n)) := rfl

theorem Lays.sum (ha : a.Lays Γ) (hb : b.Lays Δ) : (a.sum b Γ.length).Lays (Γ ++ Δ) where
  nodup := by
    show (a.concl.map (Fin.castAdd b.n) ++ b.concl.map (Fin.natAdd a.n)).Nodup
    refine List.nodup_append.mpr ⟨List.Pairwise.map _ (fun _ _ h e => h (castAdd_inj.mp e)) ha.nodup,
      List.Pairwise.map _ (fun _ _ h e => h (natAdd_inj.mp e)) hb.nodup, fun x hx y hy => ?_⟩
    obtain ⟨u, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hy
    exact castAdd_ne_natAdd u w
  intro v := by
    rw [introCount_sum]
    rcases finSum_cases v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [introCount_juxtapose_left]; exact ha.intro u
    · rw [introCount_juxtapose_right]; exact hb.intro u
  use v := by
    rw [useCount_sum]
    rcases finSum_cases v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · rw [useCount_juxtapose_left, ha.use u]
      have := mem_concl_sum_castAdd (b := b) Γ.length u
      split <;> split <;> rename_i h₁ h₂ <;>
        first | rfl | exact absurd (this.mpr h₁) h₂ | exact absurd (this.mp h₂) h₁
    · rw [useCount_juxtapose_right, hb.use u]
      have := mem_concl_sum_natAdd (a := a) Γ.length u
      split <;> split <;> rename_i h₁ h₂ <;>
        first | rfl | exact absurd (this.mpr h₁) h₂ | exact absurd (this.mp h₂) h₁
  label := by
    simp only [ProofLayout.sum, List.map_append, List.map_map]
    rw [← ha.label, ← hb.label]
    congr 1
    · exact List.map_congr_left fun v _ => finSum_castAdd _ _ v
    · exact List.map_congr_left fun v _ => finSum_natAdd _ _ v
  typed := by
    have h₁ := ha.typed
    have h₂ := hb.typed
    simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, List.all_nil] at h₁ h₂ ⊢
    simp only [List.mem_append, List.mem_map, edgeEmbed, BinaryLink.embed]
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, trivial⟩
    · rintro e (⟨e₀, he, rfl⟩ | ⟨e₀, he, rfl⟩)
      · simpa [finSum_castAdd] using h₁.1.1.1 e₀ he
      · simpa [finSum_natAdd] using h₂.1.1.1 e₀ he
    · rintro l (⟨l₀, hl, rfl⟩ | ⟨l₀, hl, rfl⟩)
      · simpa [finSum_castAdd] using h₁.1.1.2 l₀ hl
      · simpa [finSum_natAdd] using h₂.1.1.2 l₀ hl
    · rintro l (⟨l₀, hl, rfl⟩ | ⟨l₀, hl, rfl⟩)
      · simpa [finSum_castAdd] using h₁.1.2 l₀ hl
      · simpa [finSum_natAdd] using h₂.1.2 l₀ hl
  place Θ hΘ := by
    simp only [ProofLayout.sum, List.map_append, List.map_map]
    have e₁ : a.concl.map (finSum (a.place (Θ.take Γ.length)) (b.place (Θ.drop Γ.length)) ∘
        Fin.castAdd b.n) = (Θ.take Γ.length).map Prod.snd := by
      rw [← ha.place _ (map_fst_take hΘ)]
      exact List.map_congr_left fun v _ => finSum_castAdd _ _ v
    have e₂ : b.concl.map (finSum (a.place (Θ.take Γ.length)) (b.place (Θ.drop Γ.length)) ∘
        Fin.natAdd a.n) = (Θ.drop Γ.length).map Prod.snd := by
      rw [← hb.place _ (map_fst_drop hΘ)]
      exact List.map_congr_left fun v _ => finSum_natAdd _ _ v
    rw [e₁, e₂, ← List.map_append, List.take_append_drop]
  child Θ hΘ l hl β := by
    simp only [ProofLayout.sum, List.mem_append, List.mem_map] at hl
    have ha' := ha.child _ (map_fst_take hΘ)
    have hb' := hb.child _ (map_fst_drop hΘ)
    simp only [ProofLayout.sum]
    rcases hl with (⟨l₀, hl₀, rfl⟩ | ⟨l₀, hl₀, rfl⟩) | (⟨l₀, hl₀, rfl⟩ | ⟨l₀, hl₀, rfl⟩)
    · rw [BinaryLink.premise_embed, finSum_castAdd,
        show (l₀.embed (Fin.castAdd b.n)).principal = Fin.castAdd b.n l₀.principal from rfl, finSum_castAdd]
      exact ha' l₀ (List.mem_append_left _ hl₀) β
    · rw [BinaryLink.premise_embed, finSum_natAdd,
        show (l₀.embed (Fin.natAdd a.n)).principal = Fin.natAdd a.n l₀.principal from rfl, finSum_natAdd]
      exact hb' l₀ (List.mem_append_left _ hl₀) β
    · rw [BinaryLink.premise_embed, finSum_castAdd,
        show (l₀.embed (Fin.castAdd b.n)).principal = Fin.castAdd b.n l₀.principal from rfl, finSum_castAdd]
      exact ha' l₀ (List.mem_append_right _ hl₀) β
    · rw [BinaryLink.premise_embed, finSum_natAdd,
        show (l₀.embed (Fin.natAdd a.n)).principal = Fin.natAdd a.n l₀.principal from rfl, finSum_natAdd]
      exact hb' l₀ (List.mem_append_right _ hl₀) β

end Sum


/-! ### A new link -/

section Link

variable {A B : Formula} {Γ₁ Γ₂ : List Formula}

theorem sum_map_eq_zero {α : Type} {f : α → Nat} :
    ∀ {l : List α}, (∀ x ∈ l, f x = 0) → (l.map f).sum = 0
  | [], _ => rfl
  | a :: l, h => by
      rw [List.map_cons, List.sum_cons, h a List.mem_cons_self,
        sum_map_eq_zero fun x hx => h x (List.mem_cons_of_mem _ hx)]

theorem endCount_castSucc {m : Nat} (u : Fin m) (e : Edge m) :
    endCount u.castSucc (edgeEmbed Fin.castSucc e) = endCount u e := by
  simp [endCount, edgeEmbed, Fin.castSucc_inj]

theorem endCount_last {m : Nat} (e : Edge m) : endCount (Fin.last m) (edgeEmbed Fin.castSucc e) = 0 := by
  simp [endCount, edgeEmbed, castSucc_ne_last]

theorem principalCount_castSucc {m : Nat} (u : Fin m) (l : BinaryLink m) :
    principalCount u.castSucc (l.embed Fin.castSucc) = principalCount u l := by
  simp [principalCount, BinaryLink.embed, Fin.castSucc_inj]

theorem principalCount_last {m : Nat} (l : BinaryLink m) :
    principalCount (Fin.last m) (l.embed Fin.castSucc) = 0 := by
  simp [principalCount, BinaryLink.embed, castSucc_ne_last]

theorem premiseCount_castSucc {m : Nat} (u : Fin m) (l : BinaryLink m) :
    premiseCount u.castSucc (l.embed Fin.castSucc) = premiseCount u l := by
  simp [premiseCount, BinaryLink.embed, Fin.castSucc_inj]

theorem premiseCount_last {m : Nat} (l : BinaryLink m) :
    premiseCount (Fin.last m) (l.embed Fin.castSucc) = 0 := by
  simp [premiseCount, BinaryLink.embed, castSucc_ne_last]

theorem sum_endCount_castSucc {m : Nat} (u : Fin m) (xs : List (Edge m)) :
    ((xs.map (edgeEmbed Fin.castSucc)).map (endCount u.castSucc)).sum = (xs.map (endCount u)).sum := by
  rw [List.map_map]; congr 1; exact List.map_congr_left fun e _ => endCount_castSucc u e

theorem sum_endCount_last {m : Nat} (xs : List (Edge m)) :
    ((xs.map (edgeEmbed Fin.castSucc)).map (endCount (Fin.last m))).sum = 0 :=
  sum_map_eq_zero fun _ he => by obtain ⟨e, -, rfl⟩ := List.mem_map.mp he; exact endCount_last e

theorem sum_principalCount_castSucc {m : Nat} (u : Fin m) (xs : List (BinaryLink m)) :
    ((xs.map (BinaryLink.embed Fin.castSucc)).map (principalCount u.castSucc)).sum =
      (xs.map (principalCount u)).sum := by
  rw [List.map_map]; congr 1; exact List.map_congr_left fun l _ => principalCount_castSucc u l

theorem sum_principalCount_last {m : Nat} (xs : List (BinaryLink m)) :
    ((xs.map (BinaryLink.embed Fin.castSucc)).map (principalCount (Fin.last m))).sum = 0 :=
  sum_map_eq_zero fun _ hl => by obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl; exact principalCount_last l

theorem sum_premiseCount_castSucc {m : Nat} (u : Fin m) (xs : List (BinaryLink m)) :
    ((xs.map (BinaryLink.embed Fin.castSucc)).map (premiseCount u.castSucc)).sum =
      (xs.map (premiseCount u)).sum := by
  rw [List.map_map]; congr 1; exact List.map_congr_left fun l _ => premiseCount_castSucc u l

theorem sum_premiseCount_last {m : Nat} (xs : List (BinaryLink m)) :
    ((xs.map (BinaryLink.embed Fin.castSucc)).map (premiseCount (Fin.last m))).sum = 0 :=
  sum_map_eq_zero fun _ hl => by obtain ⟨l, -, rfl⟩ := List.mem_map.mp hl; exact premiseCount_last l

/-- **The shape of a list labelled `A :: (Γ₁ ++ B :: Γ₂)`.** -/
theorem exists_split {α : Type} {f : α → Formula} {l : List α}
    (h : l.map f = A :: (Γ₁ ++ B :: Γ₂)) :
    ∃ c₀ C₁ c₁ C₂, l = c₀ :: (C₁ ++ c₁ :: C₂) ∧ f c₀ = A ∧ C₁.map f = Γ₁ ∧ f c₁ = B ∧
      C₂.map f = Γ₂ := by
  obtain ⟨c₀, l', rfl, h₀, h'⟩ := List.map_eq_cons_iff.mp h
  obtain ⟨C₁, l'', rfl, h₁, h''⟩ := List.map_eq_append_iff.mp h'
  obtain ⟨c₁, C₂, rfl, h₂, h₃⟩ := List.map_eq_cons_iff.mp h''
  exact ⟨c₀, C₁, c₁, C₂, rfl, h₀, h₁, h₂, h₃⟩

theorem getD_split {β : Type} (c₀ c₁ d : β) (C₁ C₂ : List β) :
    (c₀ :: (C₁ ++ c₁ :: C₂)).getD (C₁.length + 1) d = c₁ := by
  simp [List.getD_eq_getElem?_getD]

theorem middle_split {β : Type} (c₀ c₁ : β) (C₁ C₂ : List β) :
    ((c₀ :: (C₁ ++ c₁ :: C₂)).drop 1).take C₁.length ++ (c₀ :: (C₁ ++ c₁ :: C₂)).drop (C₁.length + 2) =
      C₁ ++ C₂ := by
  simp [List.drop_append]

variable {c₀ c₁ : Fin a.n} {C₁ C₂ : List (Fin a.n)} (t : Bool)
  (hc : a.concl = c₀ :: (C₁ ++ c₁ :: C₂))
include hc

/-- The new link. -/
abbrev newLink (c₀ c₁ : Fin a.n) : BinaryLink (a.n + 1) := ⟨Fin.last a.n, c₀.castSucc, c₁.castSucc⟩

theorem link_concl : (a.link C₁.length t A B).concl = Fin.last a.n :: (C₁ ++ C₂).map Fin.castSucc := by
  show Fin.last a.n :: (((a.concl.map Fin.castSucc).drop 1).take C₁.length ++
    (a.concl.map Fin.castSucc).drop (C₁.length + 2)) = _
  rw [hc, List.map_cons, List.map_append, List.map_cons,
    show C₁.length = (C₁.map Fin.castSucc).length by simp, middle_split, List.map_append]

theorem link_tensors : (a.link C₁.length t A B).tensors =
    a.tensors.map (BinaryLink.embed Fin.castSucc) ++ cond t [newLink c₀ c₁] [] := by
  show a.tensors.map (BinaryLink.embed Fin.castSucc) ++ cond t [⟨Fin.last a.n,
    (a.concl.map Fin.castSucc).getD 0 (Fin.last a.n),
    (a.concl.map Fin.castSucc).getD (C₁.length + 1) (Fin.last a.n)⟩] [] = _
  rw [hc, List.map_cons, List.map_append, List.map_cons,
    show C₁.length = (C₁.map Fin.castSucc).length by simp, getD_split, List.getD_cons_zero]

theorem link_pars : (a.link C₁.length t A B).pars =
    a.pars.map (BinaryLink.embed Fin.castSucc) ++ cond t [] [newLink c₀ c₁] := by
  show a.pars.map (BinaryLink.embed Fin.castSucc) ++ cond t [] [⟨Fin.last a.n,
    (a.concl.map Fin.castSucc).getD 0 (Fin.last a.n),
    (a.concl.map Fin.castSucc).getD (C₁.length + 1) (Fin.last a.n)⟩] = _
  rw [hc, List.map_cons, List.map_append, List.map_cons,
    show C₁.length = (C₁.map Fin.castSucc).length by simp, getD_split, List.getD_cons_zero]

omit hc in
theorem link_axioms (k : Nat) : (a.link k t A B).axioms = a.axioms.map (edgeEmbed Fin.castSucc) := rfl

omit hc in
theorem link_label_castSucc (k : Nat) (u : Fin a.n) : (a.link k t A B).label u.castSucc = a.label u :=
  finSnoc_castSucc _ _ u

omit hc in
theorem link_label_last (k : Nat) :
    (a.link k t A B).label (Fin.last a.n) = cond t (.tensor A B) (.par A B) :=
  finSnoc_last _ _

omit hc in
theorem link_place_castSucc (k : Nat) (Θ : Placement) (u : Fin a.n) :
    (a.link k t A B).place Θ u.castSucc = a.place (linkPlacement k A B Θ) u :=
  finSnoc_castSucc _ _ u

omit hc in
theorem link_place_last (k : Nat) (Θ : Placement) :
    (a.link k t A B).place Θ (Fin.last a.n) = placeAt Θ 0 :=
  finSnoc_last _ _

end Link

theorem toStructure_axioms : a.toStructure.axioms = a.axioms := rfl
theorem toStructure_tensors : a.toStructure.tensors = a.tensors := rfl
theorem toStructure_pars : a.toStructure.pars = a.pars := rfl
theorem toStructure_cuts : a.toStructure.cuts = [] := rfl

theorem wellTyped_toStructure (ℓ : Fin a.n → Formula) : a.toStructure.WellTyped ℓ =
    (a.axioms.all (fun e => (ℓ e.1).IsAtomic && ℓ e.2 == (ℓ e.1).dual) &&
      a.tensors.all (fun l => ℓ l.principal == .tensor (ℓ l.left) (ℓ l.right)) &&
      a.pars.all (fun l => ℓ l.principal == .par (ℓ l.left) (ℓ l.right)) &&
      ([] : List (Edge a.n)).all (fun e => ℓ e.2 == (ℓ e.1).dual)) := rfl

theorem Lays.link {A B : Formula} {Γ₁ Γ₂ : List Formula} (ha : a.Lays (A :: (Γ₁ ++ B :: Γ₂)))
    (t : Bool) : (a.link Γ₁.length t A B).Lays (cond t (.tensor A B) (.par A B) :: (Γ₁ ++ Γ₂)) := by
  obtain ⟨c₀, C₁, c₁, C₂, hc, hA, h₁, hB, h₂⟩ := exists_split ha.label
  have hk : C₁.length = Γ₁.length := by rw [← h₁, List.length_map]
  rw [← hk]
  have hnd := ha.nodup
  rw [hc, List.nodup_cons, List.nodup_append, List.nodup_cons] at hnd
  obtain ⟨hc₀, hC₁, ⟨hc₁, hC₂⟩, hdis⟩ := hnd
  have hc₀₁ : c₀ ≠ c₁ := fun e => hc₀ (by rw [e]; simp)
  have hc₀' : c₀ ∉ C₁ ++ C₂ := fun h =>
    hc₀ (List.mem_append.mpr ((List.mem_append.mp h).imp id (List.mem_cons_of_mem _)))
  have hc₁' : c₁ ∉ C₁ ++ C₂ := fun h => by
    rcases List.mem_append.mp h with h | h
    · exact hdis c₁ h c₁ List.mem_cons_self rfl
    · exact hc₁ h
  have hC : (C₁ ++ C₂).Nodup := List.nodup_append.mpr ⟨hC₁, hC₂, fun x hx y hy => hdis x hx y
    (List.mem_cons_of_mem _ hy)⟩
  have hmem : ∀ u : Fin a.n, u.castSucc ∈ (a.link C₁.length t A B).concl ↔ u ∈ C₁ ++ C₂ := fun u => by
    rw [link_concl t hc, List.mem_cons, List.mem_map]
    constructor
    · rintro (h | ⟨w, hw, e⟩)
      · exact absurd h (castSucc_ne_last u)
      · rwa [← Fin.castSucc_inj.mp e]
    · exact fun h => .inr ⟨u, h, rfl⟩
  have hlast : Fin.last a.n ∈ (a.link C₁.length t A B).concl := by
    rw [link_concl t hc]; exact List.mem_cons_self
  have split_place : ∀ Θ : Placement, Θ.map Prod.fst = cond t (.tensor A B) (.par A B) :: (Γ₁ ++ Γ₂) →
      (linkPlacement C₁.length A B Θ).map Prod.fst = A :: (Γ₁ ++ B :: Γ₂) ∧
      a.place (linkPlacement C₁.length A B Θ) c₀ = MLL.child (placeAt Θ 0) .left ∧
      C₁.map (a.place (linkPlacement C₁.length A B Θ)) = (Θ.tail.take C₁.length).map Prod.snd ∧
      a.place (linkPlacement C₁.length A B Θ) c₁ = MLL.child (placeAt Θ 0) .right ∧
      C₂.map (a.place (linkPlacement C₁.length A B Θ)) = (Θ.tail.drop C₁.length).map Prod.snd := by
    intro Θ hΘ
    obtain ⟨x, Θ', rfl, -, hΘ'⟩ := List.map_eq_cons_iff.mp hΘ
    have hlen : C₁.length ≤ Θ'.length := by
      have := congrArg List.length hΘ'
      simp only [List.length_map, List.length_append] at this
      omega
    have hΨ : (linkPlacement C₁.length A B (x :: Θ')).map Prod.fst = A :: (Γ₁ ++ B :: Γ₂) := by
      simp only [linkPlacement, List.map_cons, List.map_append, List.tail_cons]
      rw [hk, map_fst_take hΘ', map_fst_drop hΘ']
    refine ⟨hΨ, ?_⟩
    have hp := ha.place _ hΨ
    rw [hc] at hp
    simp only [linkPlacement, List.map_cons, List.map_append, List.tail_cons, List.cons.injEq] at hp
    obtain ⟨hp₀, hp₁⟩ := hp
    obtain ⟨hC₁', hp₂⟩ := List.append_inj hp₁ (by simp; omega)
    simp only [List.cons.injEq] at hp₂
    exact ⟨hp₀, hC₁', hp₂.1, hp₂.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [link_concl t hc, List.nodup_cons]
    refine ⟨fun h => ?_, List.Pairwise.map _ (fun _ _ h e => h (Fin.castSucc_inj.mp e)) hC⟩
    obtain ⟨u, -, e⟩ := List.mem_map.mp h
    exact castSucc_ne_last u e
  · intro v
    rw [introCount_eq_sum, toStructure_axioms, toStructure_tensors, toStructure_pars, link_axioms,
      link_tensors t hc, link_pars t hc]
    rcases finSnoc_cases v with ⟨u, rfl⟩ | rfl
    · have := ha.intro u
      rw [introCount_eq_sum, toStructure_axioms, toStructure_tensors, toStructure_pars] at this
      have h0 : principalCount u.castSucc (newLink c₀ c₁) = 0 := by
        simp [principalCount, (castSucc_ne_last u).symm]
      cases t <;>
        simp only [Bool.cond_true, Bool.cond_false, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, sum_endCount_castSucc,
          sum_principalCount_castSucc, h0] <;> omega
    · have h1 : principalCount (Fin.last a.n) (newLink c₀ c₁) = 1 := by simp [principalCount]
      cases t <;>
        simp only [Bool.cond_true, Bool.cond_false, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, sum_endCount_last, sum_principalCount_last, h1] <;>
        omega
  · intro v
    rw [useCount_eq_sum, toStructure_tensors, toStructure_pars, toStructure_cuts, link_tensors t hc,
      link_pars t hc]
    rcases finSnoc_cases v with ⟨u, rfl⟩ | rfl
    · have := ha.use u
      rw [useCount_eq_sum, toStructure_tensors, toStructure_pars, toStructure_cuts, hc] at this
      have hp : premiseCount u.castSucc (newLink c₀ c₁) =
          (if u = c₀ then 1 else 0) + (if u = c₁ then 1 else 0) := by
        unfold premiseCount
        simp only [Fin.castSucc_inj]
        by_cases h₀ : u = c₀ <;> by_cases h₁ : u = c₁
        · exact absurd (h₀.symm.trans h₁) hc₀₁
        · subst h₀; simp [Ne.symm h₁, h₁]
        · subst h₁; simp [Ne.symm h₀, h₀]
        · simp [Ne.symm h₀, Ne.symm h₁, h₀, h₁]
      simp only [hmem u]
      cases t <;>
        simp only [Bool.cond_true, Bool.cond_false, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, sum_premiseCount_castSucc, hp,
          Nat.add_zero] at this ⊢ <;>
        by_cases hu₀ : u = c₀ <;> by_cases hu₁ : u = c₁ <;> by_cases hu : u ∈ C₁ ++ C₂ <;>
          simp_all
    · simp only [hlast, ite_true]
      have hp : premiseCount (Fin.last a.n) (newLink c₀ c₁) = 0 := by
        simp [premiseCount, castSucc_ne_last]
      cases t <;>
        simp only [Bool.cond_true, Bool.cond_false, List.map_append, List.sum_append, List.map_cons,
          List.map_nil, List.sum_cons, List.sum_nil, sum_premiseCount_last, hp] <;>
        omega
  · rw [link_concl t hc, List.map_cons, link_label_last, List.map_map, List.map_append]
    congr 1
    rw [← h₁, ← h₂]
    congr 1 <;> exact List.map_congr_left fun u _ => link_label_castSucc t _ u
  · have h := ha.typed
    rw [wellTyped_toStructure] at h ⊢
    rw [link_axioms, link_tensors t hc, link_pars t hc]
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h ⊢
    have hl₀ : (a.link C₁.length t A B).label c₀.castSucc = A := by rw [link_label_castSucc, hA]
    have hl₁ : (a.link C₁.length t A B).label c₁.castSucc = B := by rw [link_label_castSucc, hB]
    refine ⟨⟨⟨fun e he => ?_, fun l hl => ?_⟩, fun l hl => ?_⟩, by simp⟩
    · obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      simpa [edgeEmbed, finSnoc_castSucc] using h.1.1.1 e₀ he₀
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        simpa [BinaryLink.embed, finSnoc_castSucc] using h.1.1.2 l₀ hl₀
      · cases t
        · cases hl
        · simp only [Bool.cond_true, List.mem_singleton] at hl
          subst hl
          simp [finSnoc_last, finSnoc_castSucc, hA, hB]
    · rcases List.mem_append.mp hl with hl | hl
      · obtain ⟨l₀, hl₀, rfl⟩ := List.mem_map.mp hl
        simpa [BinaryLink.embed, finSnoc_castSucc] using h.1.2 l₀ hl₀
      · cases t
        · simp only [Bool.cond_false, List.mem_singleton] at hl
          subst hl
          simp [finSnoc_last, finSnoc_castSucc, hA, hB]
        · cases hl
  · intro Θ hΘ
    obtain ⟨hΨ, hp₀, hp₁, -, hp₂⟩ := split_place Θ hΘ
    obtain ⟨x, Θ', rfl, -, -⟩ := List.map_eq_cons_iff.mp hΘ
    rw [link_concl t hc, List.map_cons, link_place_last, List.map_append, List.map_append]
    have e₁ : C₁.map ((a.link C₁.length t A B).place (x :: Θ') ∘ Fin.castSucc) =
        C₁.map (a.place (linkPlacement C₁.length A B (x :: Θ'))) :=
      List.map_congr_left fun u _ => link_place_castSucc t _ _ u
    have e₂ : C₂.map ((a.link C₁.length t A B).place (x :: Θ') ∘ Fin.castSucc) =
        C₂.map (a.place (linkPlacement C₁.length A B (x :: Θ'))) :=
      List.map_congr_left fun u _ => link_place_castSucc t _ _ u
    rw [List.map_map, List.map_map, e₁, e₂, hp₁, hp₂, ← List.map_append, List.take_append_drop]
    rfl
  · intro Θ hΘ l hl β
    obtain ⟨hΨ, hp₀, -, hp₁, -⟩ := split_place Θ hΘ
    rw [link_tensors t hc, link_pars t hc] at hl
    have hemb : ∀ l₀ ∈ a.tensors ++ a.pars,
        (a.link C₁.length t A B).place Θ ((l₀.embed Fin.castSucc).premise β) =
          MLL.child ((a.link C₁.length t A B).place Θ (l₀.embed Fin.castSucc).principal) β :=
      fun l₀ hl₀ => by
        rw [BinaryLink.premise_embed, link_place_castSucc,
          show (l₀.embed Fin.castSucc).principal = l₀.principal.castSucc from rfl,
          link_place_castSucc]
        exact ha.child _ hΨ l₀ hl₀ β
    have hnew : (a.link C₁.length t A B).place Θ ((newLink c₀ c₁).premise β) =
        MLL.child ((a.link C₁.length t A B).place Θ (newLink c₀ c₁).principal) β := by
      show _ = MLL.child ((a.link C₁.length t A B).place Θ (Fin.last a.n)) β
      rw [link_place_last]
      cases β
      · exact (link_place_castSucc t _ _ c₀).trans hp₀
      · exact (link_place_castSucc t _ _ c₁).trans hp₁
    simp only [List.mem_append, List.mem_map] at hl
    cases t <;> simp only [Bool.cond_true, Bool.cond_false, List.mem_singleton,
      List.not_mem_nil, or_false] at hl
    · rcases hl with ⟨l₀, hl₀, rfl⟩ | ⟨l₀, hl₀, rfl⟩ | rfl
      · exact hemb l₀ (List.mem_append_left _ hl₀)
      · exact hemb l₀ (List.mem_append_right _ hl₀)
      · exact hnew
    · rcases hl with (⟨l₀, hl₀, rfl⟩ | rfl) | ⟨l₀, hl₀, rfl⟩
      · exact hemb l₀ (List.mem_append_left _ hl₀)
      · exact hnew
      · exact hemb l₀ (List.mem_append_right _ hl₀)

/-! ### Exchange -/

theorem swapAt_swapAt {α : Type} : ∀ (k : Nat) (l : List α), swapAt k (swapAt k l) = l
  | 0, _ :: _ :: _ => rfl
  | 0, [] | 0, [_] | _ + 1, [] => rfl
  | k + 1, _ :: l => by simp only [swapAt, swapAt_swapAt k l]

theorem Lays.exch {Γ Δ : List Formula} {A B : Formula} (ha : a.Lays (Γ ++ A :: B :: Δ)) :
    (a.exch Γ.length).Lays (Γ ++ B :: A :: Δ) := by
  have hΘ : ∀ Θ : Placement, Θ.map Prod.fst = Γ ++ B :: A :: Δ →
      (swapAt Γ.length Θ).map Prod.fst = Γ ++ A :: B :: Δ := fun Θ h => by
    rw [map_swapAt, h, swapAt_append]
  refine ⟨(swapAt_perm _ _).nodup_iff.mpr ha.nodup, ha.intro, fun v => ?_, ?_, ha.typed,
    fun Θ h => ?_, fun Θ h => ha.child _ (hΘ Θ h)⟩
  · rw [show (a.exch Γ.length).toStructure.useCount v = a.toStructure.useCount v from rfl, ha.use v]
    have := (swapAt_perm Γ.length a.concl).mem_iff (a := v)
    split <;> split <;> rename_i h₁ h₂ <;>
      first | rfl | exact absurd (this.mpr h₁) h₂ | exact absurd (this.mp h₂) h₁
  · show (swapAt Γ.length a.concl).map a.label = _
    rw [map_swapAt, ha.label, swapAt_append]
  · show (swapAt Γ.length a.concl).map (a.place (swapAt Γ.length Θ)) = _
    rw [map_swapAt, ha.place _ (hΘ Θ h), map_swapAt, swapAt_swapAt]

end ProofLayout

/-! ## The translation's invariants -/

namespace Derivation

open ProofLayout

/-- **Every derivation's layout lays out its sequent.** -/
theorem lays : ∀ {Γ : List Formula} (d : Derivation Γ), d.layout.Lays Γ
  | _, .ax i => lays_axiomLayout i
  | _, .par d => (lays d).link (Γ₁ := []) false
  | _, .tensor d e => ((lays d).sum (lays e)).link true
  | _, .mix d e => (lays d).sum (lays e)
  | _, .exch _ d => (lays d).exch

theorem rootPlacement_snd : ∀ (Γ : List Formula) (k j : Nat), j < Γ.length →
    ((rootPlacement Γ k).map Prod.snd)[j]? = some (k + j, [])
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, k, 0, _ => by simp [rootPlacement]
  | _ :: Γ, k, j + 1, h => by
      have := rootPlacement_snd Γ (k + 1) j (by simp at h; omega)
      simp only [rootPlacement, List.map_cons, List.getElem?_cons_succ] at this ⊢
      rw [this]
      congr 2
      omega

theorem _root_.TranscendentalSyntax.MLL.ProofLayout.Lays.place_root {a : ProofLayout} {Γ : List Formula} (hl : a.Lays Γ) (c : Fin a.n)
    (hc : c ∈ a.concl) : a.place (rootPlacement Γ 0) c = (a.concl.idxOf c, []) := by
  have hj := List.idxOf_lt_length_iff.mpr hc
  have hlen : a.concl.idxOf c < Γ.length := by
    have := congrArg List.length hl.label
    simp only [List.length_map] at this
    omega
  have hp := congrArg (·[a.concl.idxOf c]?) (hl.place _ (map_fst_rootPlacement Γ 0))
  rw [rootPlacement_snd Γ 0 _ hlen, List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem_idxOf hj, Option.map_some, Nat.zero_add] at hp
  exact Option.some.inj hp

/-- **The axioms of the translation, at a placement, are the derivation's axiom links.** -/
theorem links_layout : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → d.links Θ = d.layout.axioms.map (Prod.map (d.layout.place Θ) (d.layout.place Θ))
  | _, .ax _, Θ, hΘ =>
      match Θ, hΘ with
      | [(_, _), (_, _)], _ => rfl
      | [], h => by cases h
      | [_], h => by simp at h
      | _ :: _ :: _ :: _, h => by simp at h
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      obtain ⟨⟨C, w⟩, Θ', rfl, -, hΘ'⟩ := List.map_eq_cons_iff.mp hΘ
      have hP : linkPlacement 0 A B ((C, w) :: Θ') = (A, child w .left) :: (B, child w .right) :: Θ' := by
        simp [linkPlacement, placeAt]
      show d.links ((A, child w .left) :: (B, child w .right) :: Θ') =
        (d.layout.link 0 false A B).axioms.map (Prod.map ((d.layout.link 0 false A B).place ((C, w) :: Θ'))
          ((d.layout.link 0 false A B).place ((C, w) :: Θ')))
      rw [link_axioms, links_layout d _ (by simp [hΘ']), List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [Function.comp, edgeEmbed, Prod.map, finSnoc_castSucc, hP]
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d e, Θ, hΘ => by
      obtain ⟨⟨C, w⟩, Θ', rfl, -, hΘ'⟩ := List.map_eq_cons_iff.mp hΘ
      have hlen : (Θ'.take Γ.length).length = Γ.length := by
        have := congrArg List.length hΘ'
        simp only [List.length_map, List.length_append] at this
        simp; omega
      have hP₁ : (linkPlacement Γ.length A B ((C, w) :: Θ')).take (Γ.length + 1) =
          (A, child w .left) :: Θ'.take Γ.length := by
        simp only [linkPlacement, placeAt, List.tail_cons, List.take_succ_cons]
        rw [List.take_left' hlen]
        rfl
      have hP₂ : (linkPlacement Γ.length A B ((C, w) :: Θ')).drop (Γ.length + 1) =
          (B, child w .right) :: Θ'.drop Γ.length := by
        simp only [linkPlacement, placeAt, List.tail_cons, List.drop_succ_cons]
        rw [List.drop_left' hlen]
        rfl
      show d.links ((A, child w .left) :: Θ'.take Γ.length) ++
          e.links ((B, child w .right) :: Θ'.drop Γ.length) =
        ((d.layout.sum e.layout (Γ.length + 1)).link Γ.length true A B).axioms.map
          (Prod.map (((d.layout.sum e.layout (Γ.length + 1)).link Γ.length true A B).place ((C, w) :: Θ'))
            (((d.layout.sum e.layout (Γ.length + 1)).link Γ.length true A B).place ((C, w) :: Θ')))
      rw [link_axioms, sum_axioms, links_layout d _ (by simp [map_fst_take hΘ']),
        links_layout e _ (by simp [map_fst_drop hΘ']), List.map_append, List.map_append,
        List.map_map, List.map_map, List.map_map, List.map_map]
      congr 1
      · refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp, edgeEmbed, Prod.map, finSnoc_castSucc,
          finSum_castAdd, hP₁]
      · refine List.map_congr_left fun x _ => ?_
        simp only [Function.comp, edgeEmbed, Prod.map, finSnoc_castSucc,
          finSum_natAdd, hP₂]
  | _, .mix (Γ := Γ) d e, Θ, hΘ => by
      show d.links (Θ.take Γ.length) ++ e.links (Θ.drop Γ.length) =
        (d.layout.sum e.layout Γ.length).axioms.map (Prod.map ((d.layout.sum e.layout Γ.length).place Θ)
          ((d.layout.sum e.layout Γ.length).place Θ))
      rw [sum_axioms, links_layout d _ (map_fst_take hΘ), links_layout e _ (map_fst_drop hΘ),
        List.map_append, List.map_map, List.map_map]
      congr 1
      · exact List.map_congr_left fun x _ => by
          simp only [Function.comp, edgeEmbed, Prod.map, finSum_castAdd]
      · exact List.map_congr_left fun x _ => by
          simp only [Function.comp, edgeEmbed, Prod.map, finSum_natAdd]
  | _, .exch Γ d, Θ, hΘ => links_layout d (swapAt Γ.length Θ) (by rw [map_swapAt, hΘ, swapAt_append])

end Derivation

/-! ## Names of positions laid out by a layout -/

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n} {g : Fin n → SequentVertex}

theorem descend_layout (hl : ∀ l ∈ p.tensors ++ p.pars, ∀ b, g (l.premise b) = child (g l.principal) b) :
    ∀ (π : List Branch) (c v : Fin n), p.descend c π = some v → g v = ((g c).1, (g c).2 ++ π)
  | [], c, v, h => by
      simp only [descend, Option.some.injEq] at h
      subst h
      simp
  | b :: π, c, v, h => by
      simp only [descend] at h
      cases hi : p.introducer? c with
      | none => rw [hi] at h; cases h
      | some l =>
          rw [hi] at h
          obtain ⟨hl', rfl⟩ := introducer?_spec hi
          rw [descend_layout hl π _ v h, hl l hl' b]
          simp [child]

/-- **A map that names the conclusions by their index and each premise by its link's conclusion
followed by its side is #216's naming**, on the named live positions of a well-formed cut-free
structure. No typing is used. -/
theorem name?_eq_of_layout (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hc : ∀ c ∈ p.conclusions, g c = (p.conclusions.idxOf c, []))
    (hl : ∀ l ∈ p.tensors ++ p.pars, ∀ b, g (l.premise b) = child (g l.principal) b)
    {v : Fin n} (hv : v ∈ p.live) {x : SequentVertex} (h : p.name? v = some x) : g v = x := by
  unfold name? at h
  cases hcl : p.climb n v [] with
  | none => rw [hcl] at h; cases h
  | some cρ =>
      obtain ⟨c, ρ⟩ := cρ
      rw [hcl] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨π, rfl, hroot, hd⟩ := climb_descend hwf n v [] hcl
      rw [descend_layout hl π c v hd,
        hc c (mem_conclusions_of_root hcut (climb_live hwf n v [] hv hcl) hroot)]
      simp

end ProofStructure

namespace Derivation

open ProofLayout

variable {Γ : List Formula} (d : Derivation Γ)

/-- **The translation is well formed** (ES2022 Def 4.1's constraints). -/
theorem translate_wellFormed : d.translate.p.WellFormed = true := d.lays.wellFormed

/-- **The translation is cut-free.** -/
theorem translate_cuts : d.translate.p.cuts = [] := rfl

/-- **The translation is well typed by its labelling**, with atomic axioms. -/
theorem translate_wellTyped : d.translate.p.WellTyped d.translate.label = true := d.lays.typed

/-- **Its conclusions are labelled by `Γ`**, in order. -/
theorem translate_conclusions : d.translate.p.conclusions.map d.translate.label = Γ := by
  show d.layout.toStructure.conclusions.map d.layout.label = Γ
  rw [d.lays.conclusions]
  exact d.lays.label

/-- **Every position of the translation is live.** -/
theorem mem_translate_live (v : Fin d.translate.n) : v ∈ d.translate.p.live := mem_live _ v

/-- **The translation's live positions are nonempty**, as every derivation has a conclusion. -/
theorem translate_live_ne_nil : d.translate.p.live ≠ [] := by
  intro h
  have hc := d.translate_conclusions
  unfold ProofStructure.conclusions at hc
  rw [h] at hc
  exact d.ne_nil hc.symm

/-- **The names of the translation's positions are their addresses at the root placement.** -/
theorem nameOf_translate (v : Fin d.translate.n) :
    d.translate.p.nameOf v = d.layout.place (rootPlacement Γ 0) v := by
  have hwf := d.translate_wellFormed
  have hl := d.lays
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp
    (name?_isSome hwf d.translate_wellTyped (d.mem_translate_live v))
  rw [nameOf_eq hx]
  refine (name?_eq_of_layout hwf rfl (fun c hc => ?_)
    (hl.child _ (map_fst_rootPlacement Γ 0)) (d.mem_translate_live v) hx).symm
  have hc' : c ∈ d.layout.concl := by rw [← hl.conclusions]; exact hc
  show d.layout.place (rootPlacement Γ 0) c = (d.layout.toStructure.conclusions.idxOf c, [])
  rw [hl.conclusions]
  exact hl.place_root c hc'

/-- **The axioms' names of the translation are the derivation's linking** (#216's names, #321's
linking), in order and orientation. -/
theorem axiomLinking_translate : d.translate.p.axiomLinking = d.linking := by
  unfold ProofStructure.axiomLinking linking
  rw [links_layout d _ (map_fst_rootPlacement Γ 0)]
  refine List.map_congr_left fun e _ => ?_
  simp only [ProofStructure.namePair, nameOf_translate, Prod.map]

/-- **The translation is isomorphic to #315's structure of the derivation's linking**, labels
matching: along #333's `namePos` (each position to the position of its name in `⊢ Γ`'s layout),
an isomorphism of the library's proof structures (`ProofStructure.IsoVia`: injective on the live
positions and onto the target's, the axioms up to orientation and order, the tensor and par
links up to order), carrying the translation's labelling to the labels of `⊢ Γ`. ES2022 Figure 24
for #321's cut-free calculus with atomic axioms and list sequents; the comparison is up to
isomorphism because Figure 24 names no vertices. -/
theorem translate_iso :
    ∃ f, ProofStructure.IsoVia f d.translate.p (structureOf Γ d.linking) ∧
      ∀ v ∈ d.translate.p.live, seqLabel Γ (f v) = d.translate.label v := by
  have hwf := d.translate_wellFormed
  have hty := d.translate_wellTyped
  have hΓ := d.translate_conclusions
  have hL := d.isLinking
  have hd := d.joinsDual
  have hF : ∀ v ∈ d.translate.p.live, d.translate.p.namePos Γ v ∈ (structureOf Γ d.linking).live ∧
      (structureOf Γ d.linking).nameOf (d.translate.p.namePos Γ v) = d.translate.p.nameOf v :=
    fun v hv => ⟨vertexPos_mem_live (nameOf_isVertex hwf rfl hty hΓ hv),
      nameOf_vertexPos hL (nameOf_isVertex hwf rfl hty hΓ hv)⟩
  have hwf' := ProofLikeStructure.wellFormed hL
  have hty' := ProofLikeStructure.wellTyped hL rfl hd
  have hΓ' := conclusions_label (L := d.linking) (Γ := Γ) rfl
  refine ⟨_, isoVia_of_names hwf hty rfl hΓ hwf' hty' cuts_eq hΓ' hF ?_,
    fun v hv => label_eq_of_names hwf hty rfl hΓ hwf' hty' cuts_eq hΓ' hF hv⟩
  rw [axiomLinking_structureOf hL, axiomLinking_translate]
  exact LinkEquiv.refl _

end Derivation

end TranscendentalSyntax.MLL
