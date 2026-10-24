import TranscendentalSyntax.ExecutionRecolouring
import TranscendentalSyntax.ProofStructureCoverage
import TranscendentalSyntax.ProofStructureTests

/-!
# Colouring each cut apart

ES2022 Lemma 4.18's proof simulates a cut step by execution, with "a colouring ϕ
depending on whether the ray is related to a cut or not". This module gives such a
colouring of Def 4.17's computational content `Φ^comp_S = +c.Φ^ax_S ⊎ −c.Φ^cut_S`, one
colour for each cut, and shows through `ExecutionRecolouring`'s transport that it
executes as `Φ^comp_S` does.

- **Cut colours.** The signature (`ProofStructureVehicle`) has a unary colour `c_k`,
  the symbol `7 + 4k` (`cutColour`), for each `k`; the positions' `p_v` take the even
  symbols `6 + 2v`, and the symbols `9 + 4m` are left to the vertices of sequents'
  syntax trees (`SequentTests`). A cut is keyed by its first stored premise: the cut `(e⃖, e⃗)` is
  coloured `c_{e⃖}`. Cut elimination (`ProofStructures`) keeps the positions and leaves
  the cuts it does not reduce as they are, so such a cut keeps its key and its colour;
  the ⊗/⅋ step's new cuts are keyed by the tensor's premises. Under Def 4.1 each
  position is in at most one cut, so the keys are distinct.
- **The per-cut translation** (`ProofStructure.perCutContent?`). The cut `e` becomes
  `[−c_k.p_{e⃖}(X), −c_k.p_{e⃗}(X)]` with `k = e⃖` (`ProofStructure.perCutCutStar`). An
  axiom ray `+c.p_w(π·X)`, the address of an atom above `w` (Def 4.9), becomes
  `+c_k.p_w(π·X)` when `w` is a premise of the cut keyed by `k`, and stays
  `+c.p_w(π·X)` otherwise (`ProofStructure.colourAt`, `ProofStructure.perCutRay`,
  `ProofStructure.perCutAxiomStar?`). It exists exactly when `Φ^comp_S` does
  (`ProofStructure.perCutContent?_isSome`).
- **Ray by ray.** Under Def 4.1 (`ProofStructure.WellFormed`) each position is the
  source of at most one link, so both premises of a cut take its colour
  (`ProofStructure.colourAt_of_mem_cuts`), and each ray `±c.p_w(t)` of `Φ^comp_S`
  becomes the ray `±c_w.p_w(t)` at the same position, with the colour `c_w` at `w`
  (`ProofStructure.computationalContent?_recoloured`).
- **The same links.** For `{±c}` on `Φ^comp_S` and `{±c}` with every cut colour on its
  translation (`selectPerCut`), two rays are linked exactly when the rays at the same
  positions are (`ProofStructure.RayRecoloured.dual_iff`): a link between `±c.p_w(t)`
  and `∓c.p_{w′}(t′)` forces `w = w′` (`eq_of_located_unify`), so the colours agree,
  and the signs rule out links between two axiom rays or two cut rays. Linked rays keep
  the solutions of their equation, as the colour at the head of both is renamed
  (`ProofStructure.RayRecoloured.solutions`, by `SameLinkSolutions.rename_head`).
- **A recolouring** (`ProofStructure.recolouring_perCutContent`). A ray that changes is
  at a premise `w` of a cut, and it is linkable: an axiom ray `+c.p_w(π·X)` to the
  cut's `−c.p_w(X)` (`dual_axiom_cut`), and a cut ray `−c.p_w(X)` to the axiom ray of
  an atom above `w`. Def 4.1 provides that atom: every cut premise has one
  (`ProofStructure.CutsCovered`, `ProofStructure.cutsCovered_of_wellFormed`, through
  `ProofStructureCoverage`).
- **So the executions agree** (`ProofStructure.executionRaw_perCutContent`,
  `ProofStructure.executionEntries_perCutContent`): with all its colours selected, the
  translation executes to an equivalent presentation of the execution of `Φ^comp_S` for
  `{±c}`, multiplicities included, with the same set of entries.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU` for the
executions. The hypotheses are Def 4.1's structural premise (`WellFormed`; no typing or
proof-net correctness) and the computational content being constructed, which needs
every atom to have an address. ES2022 does not define the colouring, which Lemma 4.18's
proof only mentions, so this is a reconstruction on ES2022's `Φ^comp_S`. Thesis §66.11
does define a colouring, in its own translation: its `µ` gives an address `c(t)` the
vertex symbol as colour, `+c(t)`, when `c` is a premise of a cut, and leaves every other
address uncoloured, so each premise of a cut has its own colour. Here each cut has one
colour. Coloured per cut, a cut can be selected on its own, as #191's repaired partial
execution needs for the cut being reduced (#135). Not here: cut steps on the
translation and Lemma 4.18, whose two cases are in `ProofStructureAxiomCut` and
`ProofStructureTensorPar`, and Thm 4.19, in `ProofStructureCutElimination`.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Cut colours -/

/-- The symbol `7 + 4k` of the colour `c_k` of the cut keyed by the position `k`. -/
def cutColour (k : Nat) : Nat := 7 + 4 * k

/-- Cut colours are colours of the signature. -/
theorem cutColour_colourable (k : Nat) : signature.colourable (cutColour k) :=
  Or.inr (Or.inr ⟨by unfold cutColour; omega, by unfold cutColour; omega⟩)

/-- Every colour of the signature is unary. -/
theorem arity_of_colourable {f : Nat} (h : signature.colourable f) : signature.arity f = 1 := by
  rcases h with rfl | rfl | ⟨h₁, -⟩
  · rfl
  · rfl
  · show (if f = 1 then 2 else if f = 2 ∨ f = 3 ∨ f = 5 then 0 else 1) = 1
    rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
      ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- `+f.t` or `−f.t`, for a colourable symbol `f`. -/
def colouredBy (f : Nat) (hf : signature.colourable f) (positive : Bool) (t : Term signature) :
    Term signature :=
  .app (.colour positive f hf) (fun _ => t)

/-- Equal colour symbols give equal coloured terms. -/
theorem colouredBy_congr {f g : Nat} {hf : signature.colourable f} {hg : signature.colourable g}
    (h : f = g) (positive : Bool) (t : Term signature) :
    colouredBy f hf positive t = colouredBy g hg positive t := by
  subst h
  rfl

/-- **`{±c}` and the colours of all cuts**, `{±c_k}` for every `k`. -/
def selectPerCut : Bool → Nat → Prop := fun _ f => f = Colour.c.symbol ∨ ∃ k, f = cutColour k

/-! ## Links between unary coloured rays -/

/-- **Two unary coloured rays with plain arguments are linked** exactly when both colours
are selected, with opposite signs and one colour, and the arguments unify once the two
rays' variables are renamed apart. -/
theorem dual_colouredBy_iff {A : Bool → Nat → Prop} {f g : Nat} {hf : signature.colourable f}
    {hg : signature.colourable g} {b b' : Bool} {u u' : Term signature} (hu : PlainTerm u)
    (hu' : PlainTerm u') :
    Dual A (colouredBy f hf b u) (colouredBy g hg b' u') ↔
      A b f ∧ A b' g ∧ b = !b' ∧ f = g ∧ ∃ θ : Nat → Term signature,
        Term.subst θ (Term.rename (fun x => 2 * x) u) =
          Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) u')) := by
  have hsel : ∀ {c : Bool} {k : Nat} {hk : signature.colourable k} {v : Term signature},
      PlainTerm v → (HasSelectedColour A (colouredBy k hk c v) ↔ A c k) := by
    intro c k hk v hv
    constructor
    · rintro (h | ⟨_, h⟩)
      · exact h
      · exact absurd h (PlainTerm.not_hasSelectedColour hv)
    · exact Or.inl
  rw [Dual, hsel hu, hsel hu']
  constructor
  · rintro ⟨hA, hA', θ, hθ⟩
    change Term.app (.colour b f hf) (fun _ => Term.subst θ (Term.rename (fun x => 2 * x) u)) =
      Term.app (.colour (!b') g hg)
        (fun _ => Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) u'))) at hθ
    injection hθ with hh ha
    injection hh with hb hfg
    subst hfg
    exact ⟨hA, hA', hb, rfl, θ, congrFun (eq_of_heq ha)
      ⟨0, show 0 < signature.arity f by rw [arity_of_colourable hf]; exact Nat.one_pos⟩⟩
  · rintro ⟨hA, hA', hb, hfg, θ, hθ⟩
    subst hb hfg
    refine ⟨hA, hA', θ, ?_⟩
    change Term.app (.colour (!b') f hf) (fun _ => Term.subst θ (Term.rename (fun x => 2 * x) u)) =
      Term.app (.colour (!b') f hg)
        (fun _ => Term.subst θ (Term.opposite (Term.rename (fun x => 2 * x + 1) u')))
    rw [hθ]

/-- The symbol at the head of a term. -/
private def headSymbol : Term signature → Nat
  | .var _ => 0
  | .app h _ => h.underlying

/-- **Unifying `p_w(t)` with `p_{w′}(t′)` forces `w = w′`.** -/
theorem eq_of_located_unify {w w' : Fin n} {t t' : Term signature} {θ : Nat → Term signature}
    {ρ ρ' : Nat → Nat}
    (h : Term.subst θ (Term.rename ρ (located w t)) =
      Term.subst θ (Term.opposite (Term.rename ρ' (located w' t')))) : w = w' := by
  have h' := congrArg headSymbol h
  change 6 + 2 * w.val = 6 + 2 * w'.val at h'
  exact Fin.ext (by omega)

/-- A substitution fixing `X` fixes a path term. -/
theorem subst_pathTerm {θ : Nat → Term signature} (hθ : θ 0 = X) :
    ∀ π : List Branch, Term.subst θ (pathTerm π) = pathTerm π
  | [] => hθ
  | b :: bs => by
      change Term.app (.plain 1)
          (fun i => Term.subst θ (if i.val = 0 then branchTerm b else pathTerm bs)) =
        Term.app (.plain 1) (fun i => if i.val = 0 then branchTerm b else pathTerm bs)
      congr 1
      funext i
      by_cases hi : i.val = 0
      · simp only [hi, ite_true]
        cases b
        · exact congrArg (Term.app (.plain 2)) (funext fun j => Fin.elim0 j)
        · exact congrArg (Term.app (.plain 3)) (funext fun j => Fin.elim0 j)
      · simp only [hi, ite_false]
        exact subst_pathTerm hθ bs

/-- **An axiom ray `+c.p_w(π·X)` and a cut ray `−c.p_w(X)` at the same position are
linked for `{±c}`**, by the unifier sending the cut ray's variable to `π·X`. -/
theorem dual_axiom_cut (w : Fin n) (π : List Branch) :
    Dual selectC (coloured true (located w (pathTerm π))) (coloured false (located w X)) := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 1 then pathTerm π else .var x, ?_⟩
  show coloured true (located w (Term.subst (fun x => if x = 1 then pathTerm π else .var x)
      (Term.rename (fun x => 2 * x) (pathTerm π)))) =
    coloured (!false) (located w (if 1 = 1 then pathTerm π else .var 1))
  rw [Term.subst_rename,
    subst_pathTerm (θ := fun x => if 2 * x = 1 then pathTerm π else .var (2 * x)) rfl]
  rfl

/-! ## Lists and indexed rays -/

/-- `mapM` in `Option`, with two functions related at each argument, gives lists related
index by index. -/
theorem List.mapM_related {α β γ : Type} {f : α → Option β} {g : α → Option γ}
    {P : β → γ → Prop}
    (h : ∀ a, (f a = none ∧ g a = none) ∨ ∃ b c, f a = some b ∧ g a = some c ∧ P b c) :
    ∀ L : List α, (L.mapM f = none ∧ L.mapM g = none) ∨
      ∃ M N, L.mapM f = some M ∧ L.mapM g = some N ∧
        ∀ i : Nat, (M[i]? = none ∧ N[i]? = none) ∨
          ∃ b c, M[i]? = some b ∧ N[i]? = some c ∧ P b c
  | [] => Or.inr ⟨[], [], rfl, rfl, fun _ => Or.inl ⟨by simp, by simp⟩⟩
  | a :: L => by
      rcases h a with ⟨hf, hg⟩ | ⟨b, c, hf, hg, hbc⟩
      · exact Or.inl ⟨by simp [List.mapM_cons, hf], by simp [List.mapM_cons, hg]⟩
      · rcases List.mapM_related h L with ⟨hL, hL'⟩ | ⟨M, N, hM, hN, hMN⟩
        · exact Or.inl ⟨by simp [List.mapM_cons, hf, hL], by simp [List.mapM_cons, hg, hL']⟩
        · refine Or.inr ⟨b :: M, c :: N, by simp [List.mapM_cons, hf, hM],
            by simp [List.mapM_cons, hg, hN], fun i => ?_⟩
          cases i with
          | zero => exact Or.inr ⟨b, c, rfl, rfl, hbc⟩
          | succ i =>
              rw [List.getElem?_cons_succ, List.getElem?_cons_succ]
              exact hMN i

/-- What `List.mapM` returns in `Option` comes from the list, index by index. -/
theorem List.mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {M : List β}, L.mapM f = some M → ∀ {m : Nat} {a : α}, L[m]? = some a →
      ∃ b, M[m]? = some b ∧ f a = some b
  | [], M, _, m, a, ha => by simp at ha
  | a₀ :: L, M, h, m, a, ha => by
      rw [List.mapM_cons] at h
      cases hfa : f a₀ with
      | none => simp [hfa] at h
      | some b₀ =>
          cases hrest : L.mapM f with
          | none => simp [hfa, hrest] at h
          | some bs =>
              have h' : b₀ :: bs = M := by simpa [hfa, hrest] using h
              subst h'
              cases m with
              | zero =>
                  simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
                  subst ha
                  exact ⟨b₀, rfl, hfa⟩
              | succ m =>
                  rw [List.getElem?_cons_succ] at ha ⊢
                  exact List.mapM_getElem? hrest ha

/-- The ray at an index of a binary star. -/
theorem IndexedRay.value_of_binaryStar {R : RawConstellation signature} {i : Nat}
    (r : IndexedRay R i) {a b : Term signature} (h : R i = some (binaryStar a b)) :
    r.value = if r.index.val = 0 then a else b := by
  obtain ⟨count, star, found, index⟩ := r
  rw [h] at found
  have h' := Option.some.inj found
  unfold binaryStar at h'
  cases h'
  rfl

namespace ProofStructure

/-! ## The per-cut translation -/

/-- **The colour at a position** `w`: `c_k` when `w` is a premise of a cut keyed by `k`,
the first such cut in the list; `c` when `w` is the premise of no cut. -/
def colourAt (p : ProofStructure n) (w : Fin n) : Nat :=
  match p.cuts.find? (fun e => e.1 == w || e.2 == w) with
  | some e => cutColour e.1.val
  | none => Colour.c.symbol

/-- The colour at a position is a colour of the signature. -/
theorem colourAt_colourable (p : ProofStructure n) (w : Fin n) :
    signature.colourable (p.colourAt w) := by
  unfold colourAt
  split
  · exact cutColour_colourable _
  · exact Colour.colourable .c

/-- The colour at a position is selected by `selectPerCut`. -/
theorem selectPerCut_colourAt (p : ProofStructure n) (b : Bool) (w : Fin n) :
    selectPerCut b (p.colourAt w) := by
  unfold colourAt
  split
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inl rfl

/-- `±c_w.p_w(t)`, with the colour `c_w` at `w`. -/
def perCutRay (p : ProofStructure n) (positive : Bool) (w : Fin n) (t : Term signature) :
    Term signature :=
  colouredBy (p.colourAt w) (p.colourAt_colourable w) positive (located w t)

/-- The star of the axiom `e`, coloured per cut: `[+c_{w₁}.addr(e⃖), +c_{w₂}.addr(e⃗)]`, with
`w₁` and `w₂` the conclusions that the ends lie above, when both ends have addresses. -/
def perCutAxiomStar? (p : ProofStructure n) (e : Edge n) : Option (RawStar signature) := do
  let (c₁, π₁) ← p.address? e.1
  let (c₂, π₂) ← p.address? e.2
  pure (binaryStar (p.perCutRay true c₁ (pathTerm π₁)) (p.perCutRay true c₂ (pathTerm π₂)))

/-- The star of the cut `e`, coloured by its key `k = e⃖`: `[−c_k.p_{e⃖}(X), −c_k.p_{e⃗}(X)]`. -/
def perCutCutStar (e : Edge n) : RawStar signature :=
  binaryStar (colouredBy (cutColour e.1.val) (cutColour_colourable _) false (located e.1 X))
    (colouredBy (cutColour e.1.val) (cutColour_colourable _) false (located e.2 X))

/-- **The vehicle coloured per cut**: one star for each axiom, when every atom has an
address. -/
def perCutVehicle? (p : ProofStructure n) : Option (RawConstellation signature) :=
  (p.axioms.mapM p.perCutAxiomStar?).map RawConstellation.ofList

/-- **The cuts coloured per cut**: one star for each cut. -/
def perCutCuts (p : ProofStructure n) : RawConstellation signature :=
  RawConstellation.ofList (p.cuts.map perCutCutStar)

/-- **The computational content coloured per cut**: the vehicle and the cuts coloured per
cut, in disjoint union, as in `computationalContent?`. -/
def perCutContent? (p : ProofStructure n) : Option (RawConstellation signature) :=
  p.perCutVehicle?.map (fun Φ => RawConstellation.disjointUnion Φ p.perCutCuts)

/-- A position whose colour is not `c` is a premise of a cut. -/
theorem exists_cut_of_colourAt_ne {p : ProofStructure n} {w : Fin n}
    (h : p.colourAt w ≠ Colour.c.symbol) : ∃ e ∈ p.cuts, e.1 = w ∨ e.2 = w := by
  unfold colourAt at h
  cases hf : p.cuts.find? (fun e => e.1 == w || e.2 == w) with
  | none => simp [hf] at h
  | some e =>
      refine ⟨e, List.mem_of_find?_eq_some hf, ?_⟩
      simpa using List.find?_some hf

/-- At a position coloured `c`, the per-cut ray is the original one. -/
theorem perCutRay_eq_of_colourAt {p : ProofStructure n} {w : Fin n}
    (h : p.colourAt w = Colour.c.symbol) (b : Bool) (t : Term signature) :
    p.perCutRay b w t = coloured b (located w t) :=
  colouredBy_congr h b _

/-! ## The cut keys of a well-formed structure -/

private theorem foldl_ends_add (w : Fin n) : ∀ (L : List (Edge n)) (a : Nat),
    L.foldl (fun k e => k + (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0)) a =
      a + L.foldl (fun k e => k + (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0)) 0
  | [], a => by simp
  | e :: L, a => by
      have h₁ := foldl_ends_add w L (a + (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0))
      have h₂ := foldl_ends_add w L (0 + (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0))
      rw [List.foldl_cons, List.foldl_cons, h₁, h₂]
      omega

private theorem one_le_foldl_ends {w : Fin n} : ∀ {L : List (Edge n)} {e : Edge n}, e ∈ L →
    (e.1 = w ∨ e.2 = w) →
    1 ≤ L.foldl (fun k e => k + (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0)) 0
  | e₀ :: L, e, he, hw => by
      rw [List.foldl_cons, foldl_ends_add]
      rcases List.mem_cons.mp he with rfl | he'
      · rcases hw with h | h <;> simp [h] <;> omega
      · have := one_le_foldl_ends he' hw
        omega

/-- In a list of edges with `w` as an end at most once, the first edge with the end `w` is
any edge with that end. -/
private theorem find?_eq_of_foldl_ends_le {w : Fin n} : ∀ {L : List (Edge n)} {e : Edge n},
    e ∈ L → (e.1 = w ∨ e.2 = w) →
    L.foldl (fun k e => k + (if e.1 = w then 1 else 0) + (if e.2 = w then 1 else 0)) 0 ≤ 1 →
    L.find? (fun e => e.1 == w || e.2 == w) = some e
  | e₀ :: L, e, he, hw, hc => by
      rw [List.foldl_cons, foldl_ends_add] at hc
      rw [List.find?_cons]
      by_cases h₀ : e₀.1 = w ∨ e₀.2 = w
      · have hb : (e₀.1 == w || e₀.2 == w) = true := by simpa using h₀
        rw [hb]
        rcases List.mem_cons.mp he with rfl | he'
        · rfl
        · have := one_le_foldl_ends he' hw
          rcases h₀ with h | h <;> simp [h] at hc <;> omega
      · have hb : (e₀.1 == w || e₀.2 == w) = false := by simpa using h₀
        rw [hb]
        rcases List.mem_cons.mp he with rfl | he'
        · exact absurd hw h₀
        · refine find?_eq_of_foldl_ends_le he' hw ?_
          simp only [not_or] at h₀
          simp [h₀.1, h₀.2] at hc
          omega

/-- **Under Def 4.1, a cut's premises take its colour**: in a well-formed structure each
position is the source of at most one link, so a cut is the only one with either of its
premises. -/
theorem colourAt_of_mem_cuts {p : ProofStructure n} (hwf : p.WellFormed = true) {e : Edge n}
    (he : e ∈ p.cuts) :
    p.colourAt e.1 = cutColour e.1.val ∧ p.colourAt e.2 = cutColour e.1.val := by
  obtain ⟨-, -, -, hcuts, hlive⟩ := (wellFormed_iff p).mp hwf
  obtain ⟨h₁, h₂, -⟩ := hcuts e he
  have key : ∀ w, (e.1 = w ∨ e.2 = w) → w ∈ p.live → p.colourAt w = cutColour e.1.val := by
    intro w hw hl
    have hu := (hlive w hl).2
    unfold useCount at hu
    unfold colourAt
    rw [find?_eq_of_foldl_ends_le he hw (by omega)]
  exact ⟨key e.1 (Or.inl rfl) h₁, key e.2 (Or.inr rfl) h₂⟩

/-! ## Recolouring ray by ray -/

/-- **A ray of `Φ^comp_S` and its colouring per cut**: an axiom ray `+c.p_w(π·X)` and
`+c_w.p_w(π·X)`, or a cut ray `−c.p_w(X)` and `−c_w.p_w(X)`, with the colour `c_w` at
`w`. -/
inductive RayRecoloured (p : ProofStructure n) : Term signature → Term signature → Prop
  | axiomRay (w : Fin n) (π : List Branch) :
      RayRecoloured p (coloured true (located w (pathTerm π))) (p.perCutRay true w (pathTerm π))
  | cutRay (w : Fin n) : RayRecoloured p (coloured false (located w X)) (p.perCutRay false w X)

/-- Two binary stars, recoloured ray by ray. -/
def StarRecoloured (p : ProofStructure n) (s s' : RawStar signature) : Prop :=
  ∃ a b a' b', s = binaryStar a b ∧ s' = binaryStar a' b' ∧ p.RayRecoloured a a' ∧
    p.RayRecoloured b b'

/-- Two constellations, recoloured star by star: absent at the same indices, and
recoloured stars where present. -/
def Recoloured (p : ProofStructure n) (R R' : RawConstellation signature) : Prop :=
  ∀ i, (R i = none ∧ R' i = none) ∨
    ∃ s s', R i = some s ∧ R' i = some s' ∧ p.StarRecoloured s s'

/-- A recoloured ray is an axiom ray or a cut ray. -/
theorem RayRecoloured.axiom_or_cut {p : ProofStructure n} {r r' : Term signature}
    (h : p.RayRecoloured r r') :
    (∃ w π, r = coloured true (located w (pathTerm π)) ∧ r' = p.perCutRay true w (pathTerm π)) ∨
      ∃ w, r = coloured false (located w X) ∧ r' = p.perCutRay false w X := by
  cases h with
  | axiomRay w π => exact Or.inl ⟨w, π, rfl, rfl⟩
  | cutRay w => exact Or.inr ⟨w, rfl, rfl⟩

/-- A recoloured ray is `±c.p_w(t)`, with `t` plain, recoloured `±c_w.p_w(t)`. -/
theorem RayRecoloured.shape {p : ProofStructure n} {r r' : Term signature}
    (h : p.RayRecoloured r r') :
    ∃ (b : Bool) (w : Fin n) (t : Term signature), PlainTerm t ∧
      r = coloured b (located w t) ∧ r' = p.perCutRay b w t := by
  cases h with
  | axiomRay w π => exact ⟨true, w, pathTerm π, plainTerm_pathTerm π, rfl, rfl⟩
  | cutRay w => exact ⟨false, w, X, plainTerm_X, rfl, rfl⟩

/-- **Recoloured rays are linked exactly when the originals are**, for `{±c}` on the
originals and `{±c}` with every cut colour on the recoloured rays. A link between
`±c.p_w(t)` and `∓c.p_{w′}(t′)` forces `w = w′`, so the colours at their positions
agree. -/
theorem RayRecoloured.dual_iff {p : ProofStructure n} {r r' s s' : Term signature}
    (hr : p.RayRecoloured r r') (hs : p.RayRecoloured s s') :
    Dual selectC r s ↔ Dual selectPerCut r' s' := by
  obtain ⟨b, w, t, ht, rfl, rfl⟩ := hr.shape
  obtain ⟨b', w', t', ht', rfl, rfl⟩ := hs.shape
  have h₀ : Dual selectC (coloured b (located w t)) (coloured b' (located w' t')) ↔ _ :=
    dual_colouredBy_iff (plainTerm_located w ht) (plainTerm_located w' ht')
  have h₁ : Dual selectPerCut (p.perCutRay b w t) (p.perCutRay b' w' t') ↔ _ :=
    dual_colouredBy_iff (plainTerm_located w ht) (plainTerm_located w' ht')
  rw [h₀, h₁]
  constructor
  · rintro ⟨-, -, hb, -, θ, hθ⟩
    have hw := eq_of_located_unify hθ
    subst hw
    exact ⟨p.selectPerCut_colourAt b w, p.selectPerCut_colourAt b' w, hb, rfl, θ, hθ⟩
  · rintro ⟨-, -, hb, -, θ, hθ⟩
    exact ⟨rfl, rfl, hb, rfl, θ, hθ⟩

/-- **Recoloured links keep their solutions**: the colouring renames the colour at the
head of both rays of a link (`SameLinkSolutions.rename_head`). -/
theorem RayRecoloured.solutions {p : ProofStructure n} {r r' s s' : Term signature}
    (hr : p.RayRecoloured r r') (hs : p.RayRecoloured s s') (hd : Dual selectC r s) :
    SameLinkSolutions r s r' s' := by
  obtain ⟨b, w, t, ht, rfl, rfl⟩ := hr.shape
  obtain ⟨b', w', t', ht', rfl, rfl⟩ := hs.shape
  have h₀ : Dual selectC (coloured b (located w t)) (coloured b' (located w' t')) ↔ _ :=
    dual_colouredBy_iff (plainTerm_located w ht) (plainTerm_located w' ht')
  obtain ⟨-, -, -, -, θ, hθ⟩ := h₀.mp hd
  have hw := eq_of_located_unify hθ
  subst hw
  exact SameLinkSolutions.rename_head (f := Colour.c.symbol) (g := p.colourAt w)
    ((arity_of_colourable (Colour.colourable .c)).trans
      (arity_of_colourable (p.colourAt_colourable w)).symm)
    rfl rfl rfl rfl (fun _ => rfl) (fun _ => rfl)

/-- **In recoloured constellations, the rays at the same position are recoloured.** -/
theorem Recoloured.rayRecoloured {p : ProofStructure n} {R R' : RawConstellation signature}
    (h : p.Recoloured R R') {i : Nat} (r : IndexedRay R i) (r' : IndexedRay R' i)
    (hpos : r.index.val = r'.index.val) : p.RayRecoloured r.value r'.value := by
  rcases h i with ⟨hR, -⟩ | ⟨s, s', hR, hR', a, b, a', b', rfl, rfl, ha, hb⟩
  · exact absurd (hR.symm.trans r.found) (by simp)
  · rw [IndexedRay.value_of_binaryStar r hR, IndexedRay.value_of_binaryStar r' hR', ← hpos]
    by_cases hk : r.index.val = 0
    · simp only [hk, ite_true]
      exact ha
    · simp only [hk, ite_false]
      exact hb

/-- **Recoloured constellations correspond link for link**, for `{±c}` and `{±c}` with
every cut colour. -/
theorem Recoloured.linkCorrespondence {p : ProofStructure n}
    {R R' : RawConstellation signature} (h : p.Recoloured R R') :
    R.LinkCorrespondence R' selectC selectPerCut where
  shape i := by
    rcases h i with ⟨hR, hR'⟩ | ⟨s, s', hR, hR', a, b, a', b', rfl, rfl, -, -⟩
    · rw [hR, hR']
    · rw [hR, hR']
      rfl
  dual_iff r s r' s' hr hs := (h.rayRecoloured r r' hr).dual_iff (h.rayRecoloured s s' hs)
  solutions r s r' s' hr hs hd :=
    (h.rayRecoloured r r' hr).solutions (h.rayRecoloured s s' hs) hd

/-! ## The computational content and its colouring per cut -/

/-- An axiom's star and its colouring per cut: both absent, or recoloured. -/
theorem axiomStar?_recoloured (p : ProofStructure n) (e : Edge n) :
    (p.axiomStar? e = none ∧ p.perCutAxiomStar? e = none) ∨
      ∃ s s', p.axiomStar? e = some s ∧ p.perCutAxiomStar? e = some s' ∧
        p.StarRecoloured s s' := by
  cases h₁ : p.address? e.1 with
  | none => exact Or.inl ⟨by simp [axiomStar?, h₁], by simp [perCutAxiomStar?, h₁]⟩
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none => exact Or.inl ⟨by simp [axiomStar?, h₁, h₂], by simp [perCutAxiomStar?, h₁, h₂]⟩
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          exact Or.inr ⟨_, _, by simp [axiomStar?, h₁, h₂], by simp [perCutAxiomStar?, h₁, h₂],
            _, _, _, _, rfl, rfl, .axiomRay c₁ π₁, .axiomRay c₂ π₂⟩

/-- **The vehicle and its colouring per cut are recoloured**, star by star. -/
theorem vehicle?_recoloured {p : ProofStructure n} {Φ : RawConstellation signature}
    (h : p.vehicle? = some Φ) : ∃ Φ', p.perCutVehicle? = some Φ' ∧ p.Recoloured Φ Φ' := by
  unfold vehicle? at h
  rcases List.mapM_related p.axiomStar?_recoloured p.axioms with ⟨hL, -⟩ | ⟨M, N, hM, hN, hMN⟩
  · simp [hL] at h
  · simp only [hM, Option.map_some, Option.some.injEq] at h
    subst h
    exact ⟨RawConstellation.ofList N, by simp [perCutVehicle?, hN], hMN⟩

/-- **The cuts and their colouring per cut are recoloured** in a well-formed structure. -/
theorem cutConstellation_recoloured {p : ProofStructure n} (hwf : p.WellFormed = true) :
    p.Recoloured p.cutConstellation p.perCutCuts := by
  intro i
  show ((p.cuts.map cutStar)[i]? = none ∧ (p.cuts.map perCutCutStar)[i]? = none) ∨
    ∃ s s', (p.cuts.map cutStar)[i]? = some s ∧ (p.cuts.map perCutCutStar)[i]? = some s' ∧
      p.StarRecoloured s s'
  rw [List.getElem?_map, List.getElem?_map]
  cases hi : p.cuts[i]? with
  | none => exact Or.inl ⟨rfl, rfl⟩
  | some e =>
      obtain ⟨h₁, h₂⟩ := colourAt_of_mem_cuts hwf (List.mem_of_getElem? hi)
      refine Or.inr ⟨_, _, rfl, rfl, _, _, _, _, rfl, rfl, ?_, ?_⟩
      · rw [colouredBy_congr h₁.symm]
        exact .cutRay e.1
      · rw [colouredBy_congr h₂.symm]
        exact .cutRay e.2

/-- Disjoint unions of recoloured constellations are recoloured. -/
theorem Recoloured.disjointUnion {p : ProofStructure n}
    {Φ Φ' Ψ Ψ' : RawConstellation signature} (hΦ : p.Recoloured Φ Φ') (hΨ : p.Recoloured Ψ Ψ') :
    p.Recoloured (RawConstellation.disjointUnion Φ Ψ) (RawConstellation.disjointUnion Φ' Ψ') := by
  intro k
  unfold RawConstellation.disjointUnion
  by_cases hk : k % 2 = 0
  · simp only [hk, ite_true]
    exact hΦ (k / 2)
  · simp only [hk, ite_false]
    exact hΨ (k / 2)

/-- **The colouring per cut exists exactly when the computational content does.** -/
theorem perCutContent?_isSome (p : ProofStructure n) :
    p.perCutContent?.isSome = p.computationalContent?.isSome := by
  unfold perCutContent? computationalContent? perCutVehicle? vehicle?
  rcases List.mapM_related p.axiomStar?_recoloured p.axioms with ⟨hL, hL'⟩ | ⟨M, N, hM, hN, -⟩
  · rw [hL, hL']
    rfl
  · rw [hM, hN]
    rfl

/-- **The computational content and its colouring per cut are recoloured** in a
well-formed structure. -/
theorem computationalContent?_recoloured {p : ProofStructure n} (hwf : p.WellFormed = true)
    {R R' : RawConstellation signature} (hR : p.computationalContent? = some R)
    (hR' : p.perCutContent? = some R') : p.Recoloured R R' := by
  unfold computationalContent? at hR
  unfold perCutContent? at hR'
  obtain ⟨Φ, hΦ, rfl⟩ := Option.map_eq_some_iff.mp hR
  obtain ⟨Φ'', hΦ'', rfl⟩ := Option.map_eq_some_iff.mp hR'
  obtain ⟨Φ', hΦ', hrec⟩ := vehicle?_recoloured hΦ
  rw [hΦ'] at hΦ''
  cases hΦ''
  exact hrec.disjointUnion (cutConstellation_recoloured hwf)

/-! ## The recolouring -/

/-- **Coverage**: every premise of a cut has an atom above it, an atom whose address is at
that premise. -/
def CutsCovered (p : ProofStructure n) : Prop :=
  ∀ e ∈ p.cuts, (∃ a : Fin n, (p.address? a).map Prod.fst = some e.1) ∧
    ∃ a : Fin n, (p.address? a).map Prod.fst = some e.2

/-- **Def 4.1 gives coverage**: going up from a cut premise reaches an atom whose address
is at that premise (`exists_address_at_cut`). -/
theorem cutsCovered_of_wellFormed {p : ProofStructure n} (hwf : p.WellFormed = true) :
    p.CutsCovered := by
  intro e he
  constructor
  · obtain ⟨a, π, h⟩ := exists_address_at_cut hwf he (Or.inl rfl)
    exact ⟨a, by rw [h]; rfl⟩
  · obtain ⟨a, π, h⟩ := exists_address_at_cut hwf he (Or.inr rfl)
    exact ⟨a, by rw [h]; rfl⟩

/-- The star of an axiom, when both its ends have addresses. -/
theorem axiomStar?_eq_some {p : ProofStructure n} {e : Edge n} {s : RawStar signature}
    (h : p.axiomStar? e = some s) :
    ∃ c₁ π₁ c₂ π₂, p.address? e.1 = some (c₁, π₁) ∧ p.address? e.2 = some (c₂, π₂) ∧
      s = binaryStar (coloured true (located c₁ (pathTerm π₁)))
        (coloured true (located c₂ (pathTerm π₂))) := by
  cases h₁ : p.address? e.1 with
  | none => simp [axiomStar?, h₁] at h
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none => simp [axiomStar?, h₁, h₂] at h
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          refine ⟨c₁, π₁, c₂, π₂, rfl, rfl, ?_⟩
          simp only [axiomStar?, h₁, h₂] at h
          exact (Option.some.inj h).symm

/-- **An axiom ray at each address**: when the vehicle exists, the address `(w, π)` of an
atom gives a ray `+c.p_w(π·X)` of the computational content. -/
theorem exists_axiomRay {p : ProofStructure n} {Φ : RawConstellation signature}
    (hΦ : p.vehicle? = some Φ) {a w : Fin n} {π : List Branch}
    (ha : p.address? a = some (w, π)) :
    ∃ (j : Nat) (s : IndexedRay (RawConstellation.disjointUnion Φ p.cutConstellation) j),
      s.value = coloured true (located w (pathTerm π)) := by
  have hatom : p.IsAtom a = true := by
    cases h : p.IsAtom a
    · simp [address?, h] at ha
    · rfl
  obtain ⟨ax, hax, hend⟩ := List.any_eq_true.mp hatom
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hax
  unfold vehicle? at hΦ
  obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.mp hΦ
  obtain ⟨s, hs, hax'⟩ := List.mapM_getElem? hM hm
  obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, rfl⟩ := axiomStar?_eq_some hax'
  have hj : RawConstellation.disjointUnion (RawConstellation.ofList M) p.cutConstellation (2 * m) =
      some (binaryStar (coloured true (located c₁ (pathTerm π₁)))
        (coloured true (located c₂ (pathTerm π₂)))) := by
    rw [RawConstellation.disjointUnion_even]
    exact hs
  simp only [Bool.or_eq_true, beq_iff_eq] at hend
  rcases hend with rfl | rfl
  · rw [ha] at h₁
    cases h₁
    exact ⟨2 * m, ⟨2, _, hj, ⟨0, by decide⟩⟩, rfl⟩
  · rw [ha] at h₂
    cases h₂
    exact ⟨2 * m, ⟨2, _, hj, ⟨1, by decide⟩⟩, rfl⟩

/-- **A cut ray at each premise of a cut**: `−c.p_w(X)`, for a premise `w` of a cut. -/
theorem exists_cutRay {p : ProofStructure n} (Φ : RawConstellation signature) {e : Edge n}
    (he : e ∈ p.cuts) {w : Fin n} (hw : e.1 = w ∨ e.2 = w) :
    ∃ (j : Nat) (s : IndexedRay (RawConstellation.disjointUnion Φ p.cutConstellation) j),
      s.value = coloured false (located w X) := by
  obtain ⟨m, hm⟩ := List.getElem?_of_mem he
  have hj : RawConstellation.disjointUnion Φ p.cutConstellation (2 * m + 1) =
      some (cutStar e) := by
    rw [RawConstellation.disjointUnion_odd]
    show (p.cuts.map cutStar)[m]? = some (cutStar e)
    rw [List.getElem?_map, hm]
    rfl
  rcases hw with rfl | rfl
  · exact ⟨2 * m + 1, ⟨2, _, hj, ⟨0, by decide⟩⟩, rfl⟩
  · exact ⟨2 * m + 1, ⟨2, _, hj, ⟨1, by decide⟩⟩, rfl⟩

/-- **The colouring per cut is a recolouring** of `Φ^comp_S` (ES2022 Def 4.17), for `{±c}`
on `Φ^comp_S` and `{±c}` with every cut colour on its colouring, in a well-formed
structure. A ray that changes is at a premise `w` of a cut, and it is linkable: an axiom
ray `+c.p_w(π·X)` to the cut's `−c.p_w(X)`, and a cut ray `−c.p_w(X)` to the axiom ray of
an atom above `w`, which Def 4.1 provides (`cutsCovered_of_wellFormed`). -/
theorem recolouring_perCutContent {p : ProofStructure n} (hwf : p.WellFormed = true)
    {R R' : RawConstellation signature}
    (hR : p.computationalContent? = some R) (hR' : p.perCutContent? = some R') :
    R.Recolouring R' selectC selectPerCut where
  toLinkCorrespondence := (computationalContent?_recoloured hwf hR hR').linkCorrespondence
  linkable_of_ne r r' hpos hne := by
    have hrr := (computationalContent?_recoloured hwf hR hR').rayRecoloured r r' hpos
    unfold computationalContent? at hR
    obtain ⟨Φ, hΦ, rfl⟩ := Option.map_eq_some_iff.mp hR
    rcases hrr.axiom_or_cut with ⟨w, π, hr, hr'⟩ | ⟨w, hr, hr'⟩
    · rw [hr, hr'] at hne
      rw [hr]
      have hc : p.colourAt w ≠ Colour.c.symbol :=
        fun hc => hne (perCutRay_eq_of_colourAt hc _ _).symm
      obtain ⟨e, he, hw⟩ := exists_cut_of_colourAt_ne hc
      obtain ⟨j, s, hs⟩ := exists_cutRay Φ he hw
      exact ⟨j, s, hs ▸ dual_axiom_cut w π⟩
    · rw [hr, hr'] at hne
      rw [hr]
      have hc : p.colourAt w ≠ Colour.c.symbol :=
        fun hc => hne (perCutRay_eq_of_colourAt hc _ _).symm
      obtain ⟨e, he, hw⟩ := exists_cut_of_colourAt_ne hc
      have hcov' : ∃ a : Fin n, (p.address? a).map Prod.fst = some w := by
        rcases hw with rfl | rfl
        · exact (cutsCovered_of_wellFormed hwf e he).1
        · exact (cutsCovered_of_wellFormed hwf e he).2
      obtain ⟨a, ha⟩ := hcov'
      obtain ⟨⟨w', π⟩, ha', hw'⟩ := Option.map_eq_some_iff.mp ha
      cases hw'
      obtain ⟨j, s, hs⟩ := exists_axiomRay hΦ ha'
      exact ⟨j, s, hs ▸ Dual.symm (dual_axiom_cut _ π)⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The executions agree**: with all its colours selected, the colouring per cut executes
to an equivalent presentation of the execution of `Φ^comp_S` for `{±c}`, multiplicities
included. -/
noncomputable def executionRaw_perCutContent {p : ProofStructure n}
    (hwf : p.WellFormed = true) {R R' : RawConstellation signature}
    (hR : p.computationalContent? = some R) (hR' : p.perCutContent? = some R') :
    (rayInjectiveExecutionRaw hMGU R selectC).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU R' selectPerCut) :=
  rayInjectiveExecutionRaw_recolour hMGU (recolouring_perCutContent hwf hR hR')

/-- **And they have the same set of entries.** -/
theorem executionEntries_perCutContent {p : ProofStructure n} (hwf : p.WellFormed = true)
    {R R' : RawConstellation signature}
    (hR : p.computationalContent? = some R) (hR' : p.perCutContent? = some R') :
    rayInjectiveExecutionEntries hMGU R selectC =
      rayInjectiveExecutionEntries hMGU R' selectPerCut :=
  rayInjectiveExecutionEntries_recolour hMGU (recolouring_perCutContent hwf hR hR')

end ProofStructure

end TranscendentalSyntax.MLL
