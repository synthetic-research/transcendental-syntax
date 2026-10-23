import TranscendentalSyntax.DiagramCodes
import TranscendentalSyntax.ProofStructureCoverage
import TranscendentalSyntax.ProofStructurePerCut
import TranscendentalSyntax.ProofStructureTests

/-!
# The tests of a sequent and their adapters

ES2022 §5.1: the tests of a sequent (Def 5.4) and adapters (Def 5.6), for Prop 5.7's
comparison of a proof-structure's tests with a sequent's (#135, the plan in comment
6359709207, PR (ii)).

**Names.** Def 5.4 indexes the test of `⊢ Γ` by the vertices of its syntax hypergraph
`ST(⊢ Γ)`, the disjoint union of the syntax trees of the formulas of `Γ`. A vertex is
named here canonically, by the index `i` of its formula in `Γ` and the route `π` of
premises from that formula's root (`SequentVertex`), as Def 4.9's path addresses route
an atom from its conclusion. The vertex `(i, π)` has the unary symbol `q_{(i, π)}`, the
symbol `9 + 4m` for the code `m` of `(i, π)` (`sequentSymbol`, `SequentVertex.code`,
through `listCode`). The signature's three families of unary symbols from `6` on are
apart (`ProofStructureVehicle`): positions `6 + 2v`, cut colours `7 + 4k` and sequent
vertices `9 + 4m` (`positionSymbol_ne_sequentSymbol`, `cutColour_ne_sequentSymbol`).
So a sequent's tests do not depend on any proof-structure, as Def 5.4 intends.

**The test of a sequent** (`sequentTest Γ ϕ`, Def 5.4). For a switching `ϕ` of the ⅋
vertices (`true` for the right premise, as `ProofStructure.switching` has it), it has
#198's stars of Def 4.27 with `q` for `p` (`ProofStructureTests`):
- for each tensor vertex `w = u ⊗ v`, `[−c.q_u(g·X), −c.q_v(g·X), +c.q_w(g·X)]`
  (`tensorVertexStar`);
- for each par vertex, `[−c.q_u(g·X), +c.q_w(g·X)] + [−c.q_v(g·X)]` switched left and
  `[−c.q_u(g·X)] + [−c.q_v(g·X), +c.q_w(g·X)]` switched right (`parVertexStars`);
- for each formula of `Γ`, the conclusion star `[−c.q_{(i, [])}(g·X), q_{(i, [])}(X)]`
  (`conclusionVertexStar`), atomic or not.

The stars of each formula's tree (`treeStars`) come formula by formula, then the
conclusion stars.

**Reading of Def 5.4.** It sets `Test(⊢ Γ)^ϕ[v] := v☀` "where ℓ(v) is not an atomic
formula", and explains: "we reject the translation of atomic formulas because they
depend upon a proof-structure S". Only the axiom bullet of Def 4.27,
`[−addr_S(v, X), +c.p_v(g·X)]`, depends on `S`, through the address. So the reading
here removes that star and keeps the conclusion stars, also for an atomic formula of
`Γ`. Read as removing `v☀` whole, `⊢ X⊥, X` would have an empty test, and Prop 5.7's
adapters `[−t.p_v(t), +c.q_A(x)]` no partner for their `+c` rays (#135, the note's
second reading point).

**Adapters** (`RawConstellation.IsAdapter`, Def 5.6): a star `[t, u]` of two rays with
colours at their heads, whose opposites `t′` and `u′` are rays of `Φ`
(`RawConstellation.HasRay`). For a proof-structure `S`, the adapter of an atom `v`
with address `(c, ρ)` is Prop 5.7's `[−t.p_v(t), +c.q_A(x)]`:
`[−t.addr_S(v, X), +c.q_{(i, ρ)}(g·X)]`, for the index `i` of `c` among `S`'s
conclusions (`adapterStar`, `ProofStructure.adapter?`, `ProofStructure.adapters?`).
- The opposite of its first ray is a ray of the vehicle `+t.Φ^ax_S`
  (`ProofStructure.testVehicle_hasRay`); that of its second is a ray of the sequent's
  test whenever `(i, ρ)` is a vertex of `ST(⊢ Γ)` (`sequentTest_hasRay`).
- So the adapters are adapters for `+t.Φ^ax_S ⊎ Test(⊢ Γ)^ϕ` when every atom's name is a
  vertex (`ProofStructure.adapters_isAdapter`), as it is when `S` is cut-free, well
  typed, and its conclusions are labelled by `Γ` (`ProofStructure.adapters_isAdapter_of_typed`).

**The name of a position** (`ProofStructure.name?`): the index of the conclusion it lies
above, among `S`'s conclusions, and the route from that conclusion down to it, by the
climb of Def 4.9.
- **Injective** on a well-formed cut-free structure (`ProofStructure.name?_injective`):
  the conclusion and the route determine the position, since descending from a
  conclusion along a route follows the one tensor or par link concluding at each
  position (`ProofStructure.descend`, `ProofStructure.climb_descend`,
  `ProofStructure.principal_inj`).
- **Labels match** (`ProofStructure.name?_isVertex`): when `S` is cut-free and well typed
  and its conclusions are labelled by `Γ`, a position named `(i, π)` is labelled by
  the subformula of the `i`-th formula of `Γ` at the route `π` (`Formula.at?`).
- **Every live position has a name** in a well-typed structure
  (`ProofStructure.name?_isSome`): labels grow strictly along the climb, so it ends
  within the fuel of `address?`.
- **Every vertex names a position** with its label (`ProofStructure.exists_name?_of_isVertex`):
  descending from the conclusion along the route follows tensor and par links, the labels
  on the way being compound.
- So names are a **one-to-one correspondence** between the live positions of a cut-free
  well-typed structure and the vertices of `ST(⊢ Γ)` for its conclusions' labels,
  matching labels, and its tensor and par conclusions correspond to the tensor and par
  vertices (`ProofStructure.name?_correspondence`).

Scope: ES2022 Defs 5.4 and 5.6, with the readings above. Not here: Prop 5.7's
comparison of executions and the renaming of `p` into `q` (#135, PRs (i) and (iii)), and
Prop 5.9, which also needs Cor 4.32.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Rays of constellations, and adapters -/

/-- `r` is a **ray of `Φ`**. -/
def RawConstellation.HasRay {σ : Signature} (Φ : RawConstellation σ) (r : Term σ) : Prop :=
  ∃ (i : Nat) (s : IndexedRay Φ i), s.value = r

/-- A ray of a star of a list is a ray of its constellation. -/
theorem RawConstellation.ofList_hasRay {σ : Signature} {L : List (RawStar σ)} {s : RawStar σ}
    (hs : s ∈ L) (k : Fin s.1) : (RawConstellation.ofList L).HasRay (s.2 k) := by
  obtain ⟨i, hi⟩ := List.getElem?_of_mem hs
  exact ⟨i, { count := s.1, star := s.2, found := hi, index := k }, rfl⟩

/-- A ray of the left part of a union is a ray of the union. -/
theorem RawConstellation.HasRay.disjointUnion_left {σ : Signature} {Φ Ψ : RawConstellation σ}
    {r : Term σ} (h : Φ.HasRay r) : (Φ.disjointUnion Ψ).HasRay r := by
  obtain ⟨i, s, hs⟩ := h
  exact ⟨2 * i, ⟨s.count, s.star, (RawConstellation.disjointUnion_even Φ Ψ i).trans s.found,
    s.index⟩, hs⟩

/-- A ray of the right part of a union is a ray of the union. -/
theorem RawConstellation.HasRay.disjointUnion_right {σ : Signature} {Φ Ψ : RawConstellation σ}
    {r : Term σ} (h : Ψ.HasRay r) : (Φ.disjointUnion Ψ).HasRay r := by
  obtain ⟨i, s, hs⟩ := h
  exact ⟨2 * i + 1, ⟨s.count, s.star, (RawConstellation.disjointUnion_odd Φ Ψ i).trans s.found,
    s.index⟩, hs⟩

/-- `r` has a colour at its head. -/
def ColouredHead {σ : Signature} (r : Term σ) : Prop :=
  ∃ (p : Bool) (f : Nat) (hf : σ.colourable f) (args : Fin (Head.arity (.colour p f hf : Head σ)) → Term σ),
    r = .app (.colour p f hf) args

/-- **An adapter for `Φ`** (ES2022 Def 5.6): a star `[t, u]` of two rays with colours at
their heads, whose opposites `t′` and `u′`, the rays with the opposite polarity, are rays of
`Φ`. -/
def RawConstellation.IsAdapter {σ : Signature} (Φ : RawConstellation σ) (s : RawStar σ) :
    Prop :=
  s.1 = 2 ∧ ∀ k, ColouredHead (s.2 k) ∧ Φ.HasRay (Term.opposite (s.2 k))

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Symbols -/

/-- The symbol `9 + 4m` of the vertex of a sequent's syntax tree coded by `m`. -/
def sequentSymbol (m : Nat) : Nat := 9 + 4 * m

theorem positionSymbol_injective {v v' : Nat} (h : positionSymbol v = positionSymbol v') :
    v = v' := by
  unfold positionSymbol at h
  omega

theorem sequentSymbol_injective {m m' : Nat} (h : sequentSymbol m = sequentSymbol m') :
    m = m' := by
  unfold sequentSymbol at h
  omega

/-- **The three families of unary symbols are apart**: positions, cut colours, sequent
vertices. -/
theorem positionSymbol_ne_cutColour (v k : Nat) : positionSymbol v ≠ cutColour k := by
  unfold positionSymbol cutColour
  omega

theorem positionSymbol_ne_sequentSymbol (v m : Nat) : positionSymbol v ≠ sequentSymbol m := by
  unfold positionSymbol sequentSymbol
  omega

theorem cutColour_ne_sequentSymbol (k m : Nat) : cutColour k ≠ sequentSymbol m := by
  unfold cutColour sequentSymbol
  omega

/-- A sequent vertex's symbol is not a colour. -/
theorem sequentSymbol_not_colourable (m : Nat) : ¬ signature.colourable (sequentSymbol m) := by
  rintro (h | h | ⟨-, h⟩) <;> unfold sequentSymbol at h <;> omega

/-- A position's symbol is not a colour. -/
theorem positionSymbol_not_colourable (v : Nat) : ¬ signature.colourable (positionSymbol v) := by
  rintro (h | h | ⟨-, h⟩) <;> unfold positionSymbol at h <;> omega

/-- A sequent vertex's symbol is unary. -/
theorem arity_sequentSymbol (m : Nat) : signature.arity (sequentSymbol m) = 1 := by
  show (if sequentSymbol m = 1 then 2 else
    if sequentSymbol m = 2 ∨ sequentSymbol m = 3 ∨ sequentSymbol m = 5 then 0 else 1) = 1
  unfold sequentSymbol
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-! ## Vertices of a sequent's syntax hypergraph -/

/-- **A vertex of the syntax hypergraph of a sequent** (ES2022 Def 5.4): the index of a
formula of the sequent, and the route of premises from that formula's root. -/
abbrev SequentVertex := Nat × List Branch

/-- A branch as a number. -/
def Branch.code : Branch → Nat
  | .left => 0
  | .right => 1

theorem Branch.code_injective {b b' : Branch} (h : b.code = b'.code) : b = b' := by
  cases b <;> cases b' <;> first | rfl | (simp [Branch.code] at h)

private theorem map_code_injective : ∀ {π π' : List Branch},
    π.map Branch.code = π'.map Branch.code → π = π'
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | b :: π, b' :: π', h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [Branch.code_injective h.1, map_code_injective h.2]

/-- **The code of a vertex**: its index and its route, as one number (`listCode`). -/
def SequentVertex.code (w : SequentVertex) : Nat := listCode (w.1 :: w.2.map Branch.code)

/-- **Different vertices have different codes.** -/
theorem SequentVertex.code_injective {w w' : SequentVertex} (h : w.code = w'.code) :
    w = w' := by
  have h' := listCode_injective h
  simp only [List.cons.injEq] at h'
  exact Prod.ext h'.1 (map_code_injective h'.2)

/-- `q_w(t)`, the vertex `w`'s symbol applied to `t`. -/
def vertexTerm (w : SequentVertex) (t : Term signature) : Term signature :=
  .app (.plain (sequentSymbol w.code)) (fun _ => t)

/-- `±c.q_w(g·X)`. -/
def vertexRay (positive : Bool) (w : SequentVertex) : Term signature :=
  coloured positive (vertexTerm w gX)

/-! ## Formulas at routes -/

namespace Formula

/-- **The subformula at a route** of premises, `left` and `right` going into a tensor's
or a par's premises, when the route stays in the formula. -/
def at? : Formula → List Branch → Option Formula
  | a, [] => some a
  | .atom _, _ :: _ => none
  | .negAtom _, _ :: _ => none
  | .tensor a _, .left :: π => a.at? π
  | .tensor _ b, .right :: π => b.at? π
  | .par a _, .left :: π => a.at? π
  | .par _ b, .right :: π => b.at? π

@[simp] theorem at?_nil (a : Formula) : a.at? [] = some a := by
  cases a <;> rfl

/-- Going along `π ++ ρ` is going along `π`, then along `ρ`. -/
theorem at?_append : ∀ (a : Formula) (π ρ : List Branch),
    a.at? (π ++ ρ) = (a.at? π).bind (fun b => b.at? ρ)
  | a, [], ρ => by simp
  | .atom _, _ :: _, _ => by simp [at?]
  | .negAtom _, _ :: _, _ => by simp [at?]
  | .tensor a _, .left :: π, ρ => at?_append a π ρ
  | .tensor _ b, .right :: π, ρ => at?_append b π ρ
  | .par a _, .left :: π, ρ => at?_append a π ρ
  | .par _ b, .right :: π, ρ => at?_append b π ρ

/-- The premise of a tensor or par on a side. -/
def premise : Formula → Branch → Option Formula
  | .tensor a _, .left => some a
  | .tensor _ b, .right => some b
  | .par a _, .left => some a
  | .par _ b, .right => some b
  | _, _ => none

theorem at?_singleton (a : Formula) (b : Branch) : a.at? [b] = a.premise b := by
  cases a <;> cases b <;> simp [at?, premise]

/-- The number of connectives and atoms of a formula. -/
def size : Formula → Nat
  | .atom _ => 1
  | .negAtom _ => 1
  | .tensor a b => a.size + b.size + 1
  | .par a b => a.size + b.size + 1

end Formula

/-- `w` is a **vertex of `ST(⊢ Γ)`**, labelled `A`: the subformula of the `w.1`-th formula
of `Γ` at the route `w.2` is `A`. -/
def IsVertex (Γ : List Formula) (w : SequentVertex) (A : Formula) : Prop :=
  ∃ B, Γ[w.1]? = some B ∧ B.at? w.2 = some A

/-! ## The test of a sequent -/

/-- **The star of a tensor vertex** `(i, π)` (Def 4.27 with `q`):
`[−c.q_{(i, π·l)}(g·X), −c.q_{(i, π·r)}(g·X), +c.q_{(i, π)}(g·X)]`. -/
def tensorVertexStar (i : Nat) (π : List Branch) : RawStar signature :=
  ternaryStar (vertexRay false (i, π ++ [.left])) (vertexRay false (i, π ++ [.right]))
    (vertexRay true (i, π))

/-- **The stars of a par vertex** `(i, π)` (Def 4.27 with `q`), switched to its right
premise when `right` and to its left one otherwise. -/
def parVertexStars (i : Nat) (π : List Branch) (right : Bool) : List (RawStar signature) :=
  if right then
    [unaryStar (vertexRay false (i, π ++ [.left])),
      binaryStar (vertexRay false (i, π ++ [.right])) (vertexRay true (i, π))]
  else
    [binaryStar (vertexRay false (i, π ++ [.left])) (vertexRay true (i, π)),
      unaryStar (vertexRay false (i, π ++ [.right]))]

/-- **The conclusion star of the `i`-th formula** (Def 4.27 with `q`):
`[−c.q_{(i, [])}(g·X), q_{(i, [])}(X)]`. -/
def conclusionVertexStar (i : Nat) : RawStar signature :=
  binaryStar (vertexRay false (i, [])) (vertexTerm (i, []) X)

/-- **The stars of a formula's syntax tree** below the vertex `(i, π)`: Def 4.27's star of
each non-atomic vertex, each par vertex switched by `ϕ`. Atomic vertices have none
(Def 5.4). -/
def treeStars (ϕ : SequentVertex → Bool) (i : Nat) :
    Formula → List Branch → List (RawStar signature)
  | .atom _, _ => []
  | .negAtom _, _ => []
  | .tensor a b, π => tensorVertexStar i π ::
      (treeStars ϕ i a (π ++ [.left]) ++ treeStars ϕ i b (π ++ [.right]))
  | .par a b, π => parVertexStars i π (ϕ (i, π)) ++
      (treeStars ϕ i a (π ++ [.left]) ++ treeStars ϕ i b (π ++ [.right]))

/-- **The test of a sequent** `Test(⊢ Γ)^ϕ` (ES2022 Def 5.4), for a switching `ϕ` of its
par vertices (`true` for the right premise): the stars of each formula's syntax tree,
formula by formula, then each formula's conclusion star. -/
def sequentTest (Γ : List Formula) (ϕ : SequentVertex → Bool) : RawConstellation signature :=
  RawConstellation.ofList ((Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []) ++
    (List.range Γ.length).map conclusionVertexStar)

/-! ## The premise rays of a sequent's test -/

/-- The ray `−c.q_{(i, π·b)}(g·X)` of a premise is a ray of the star of a tensor or par
vertex `(i, π)`, whatever the switching. -/
private theorem premise_mem_vertexStars (ϕ : SequentVertex → Bool) (i : Nat)
    (π : List Branch) (b : Branch) {a : Formula} (ha : a.premise b ≠ none) :
    ∃ s ∈ treeStars ϕ i a π, ∃ k, s.2 k = vertexRay false (i, π ++ [b]) := by
  cases a with
  | atom => exact absurd rfl ha
  | negAtom => exact absurd rfl ha
  | tensor a₁ a₂ =>
      refine ⟨tensorVertexStar i π, List.mem_cons_self .., ?_⟩
      cases b
      · exact ⟨⟨0, show 0 < 3 by decide⟩, rfl⟩
      · exact ⟨⟨1, show 1 < 3 by decide⟩, rfl⟩
  | par a₁ a₂ =>
      simp only [treeStars, parVertexStars]
      cases hϕ : ϕ (i, π) <;> cases b
      · exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), ⟨0, show 0 < 2 by decide⟩, rfl⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          ⟨0, show 0 < 1 by decide⟩, rfl⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_cons_self ..), ⟨0, show 0 < 1 by decide⟩, rfl⟩
      · exact ⟨_, List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_self ..)),
          ⟨0, show 0 < 2 by decide⟩, rfl⟩

/-- The trees below a tensor or par vertex contain those below its premises. -/
private theorem treeStars_premise_subset (ϕ : SequentVertex → Bool) (i : Nat)
    (π : List Branch) (b : Branch) {a c : Formula} (hc : a.premise b = some c) :
    ∀ s ∈ treeStars ϕ i c (π ++ [b]), s ∈ treeStars ϕ i a π := by
  intro s hs
  cases a with
  | atom => cases hc
  | negAtom => cases hc
  | tensor a₁ a₂ =>
      cases b <;> simp only [Formula.premise, Option.some.injEq] at hc <;> subst hc
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ hs)
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ hs)
  | par a₁ a₂ =>
      cases b <;> simp only [Formula.premise, Option.some.injEq] at hc <;> subst hc
      · exact List.mem_append_right _ (List.mem_append_left _ hs)
      · exact List.mem_append_right _ (List.mem_append_right _ hs)

/-- **The premise ray of a vertex below a formula's root is a ray of its tree**: for a
route `π · b` that stays in `a`, the ray `−c.q_{(i, ρ·π·b)}(g·X)` is a ray of the tree of
`a` below `(i, ρ)`. -/
theorem treeStars_premiseRay (ϕ : SequentVertex → Bool) (i : Nat) :
    ∀ (π : List Branch) (a : Formula) (ρ : List Branch) (b : Branch) {c : Formula},
      a.at? (π ++ [b]) = some c →
        ∃ s ∈ treeStars ϕ i a ρ, ∃ k, s.2 k = vertexRay false (i, ρ ++ π ++ [b])
  | [], a, ρ, b, c, h => by
      rw [List.nil_append, Formula.at?_singleton] at h
      have hne : a.premise b ≠ none := by
        rw [h]
        exact Option.some_ne_none c
      obtain ⟨s, hs, k, hk⟩ := premise_mem_vertexStars ϕ i ρ b hne
      exact ⟨s, hs, k, by rw [hk, List.append_nil]⟩
  | β :: π, a, ρ, b, c, h => by
      cases ha : a.premise β with
      | none =>
          cases a <;> cases β <;> simp [Formula.premise] at ha <;> simp [Formula.at?] at h
      | some a' =>
          have h' : a'.at? (π ++ [b]) = some c := by
            have := Formula.at?_append a [β] (π ++ [b])
            rw [Formula.at?_singleton, ha] at this
            simpa using this.symm.trans h
          obtain ⟨s, hs, k, hk⟩ := treeStars_premiseRay ϕ i π a' (ρ ++ [β]) b h'
          refine ⟨s, treeStars_premise_subset ϕ i ρ β ha s hs, k, ?_⟩
          rw [hk]
          simp

/-- `(A, i)` is in `Γ.zipIdx` when `A` is the `i`-th formula of `Γ`. -/
private theorem mem_zipIdx_of_getElem? {Γ : List Formula} {i : Nat} {A : Formula}
    (h : Γ[i]? = some A) : (A, i) ∈ Γ.zipIdx := by
  rw [List.mem_iff_getElem?]
  exact ⟨i, by rw [List.getElem?_zipIdx, h]; simp⟩

/-- **The premise ray of every vertex is a ray of the sequent's test**: for a vertex `w` of
`ST(⊢ Γ)`, `−c.q_w(g·X)`, from the conclusion star at a root and from the star of its
tensor or par vertex otherwise. -/
theorem sequentTest_hasRay {Γ : List Formula} (ϕ : SequentVertex → Bool) {w : SequentVertex}
    {A : Formula} (hw : IsVertex Γ w A) : (sequentTest Γ ϕ).HasRay (vertexRay false w) := by
  obtain ⟨i, π⟩ := w
  obtain ⟨B, hB, hπ⟩ := hw
  rcases List.eq_nil_or_concat π with rfl | ⟨π', b, rfl⟩
  · have hi : i < Γ.length := by
      have := List.getElem?_eq_some_iff.mp hB
      exact this.1
    have hmem : conclusionVertexStar i ∈ (Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []) ++
        (List.range Γ.length).map conclusionVertexStar :=
      List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
    exact RawConstellation.ofList_hasRay hmem ⟨0, show 0 < 2 by decide⟩
  · rw [List.concat_eq_append] at hπ
    obtain ⟨st, hst, k, hk⟩ := treeStars_premiseRay ϕ i π' B [] b hπ
    have hmem : st ∈ (Γ.zipIdx.flatMap fun ai => treeStars ϕ ai.2 ai.1 []) ++
        (List.range Γ.length).map conclusionVertexStar :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨(B, i), mem_zipIdx_of_getElem? hB, hst⟩)
    have := RawConstellation.ofList_hasRay hmem k
    rw [hk, List.nil_append] at this
    rw [List.concat_eq_append]
    exact this

/-! ## Adapters -/

/-- **The adapter of an atom** (ES2022 Prop 5.7's `[−t.p_v(t), +c.q_A(x)]`): for its
address `(c, ρ)` and the vertex `w`, `[−t.p_c(ρ·X), +c.q_w(g·X)]`. -/
def adapterStar (c : Fin n) (ρ : List Branch) (w : SequentVertex) : RawStar signature :=
  binaryStar (colouredWith .t false (located c (pathTerm ρ))) (vertexRay true w)

/-- What `List.mapM` returns in `Option` contains the image of each entry. -/
theorem List.mem_mapM_of_mem {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {L' : List β}, L.mapM f = some L' → ∀ {a : α} {b : β}, a ∈ L →
      f a = some b → b ∈ L'
  | [], _, _, _, _, ha, _ => by cases ha
  | x :: xs, L', h, a, b, ha, hab => by
      rw [List.mapM_cons] at h
      cases hfx : f x with
      | none => simp [hfx] at h
      | some y =>
          cases hrest : xs.mapM f with
          | none => simp [hfx, hrest] at h
          | some ys =>
              have h' : y :: ys = L' := by simpa [hfx, hrest] using h
              subst h'
              rcases List.mem_cons.mp ha with rfl | ha
              · rw [hfx] at hab
                cases hab
                exact List.mem_cons_self ..
              · exact List.mem_cons_of_mem _ (List.mem_mapM_of_mem hrest ha hab)

/-- When `List.mapM` succeeds in `Option`, it succeeds on each entry. -/
theorem List.exists_of_mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {L' : List β}, L.mapM f = some L' → ∀ {a : α}, a ∈ L → ∃ b, f a = some b
  | [], _, _, _, ha => by cases ha
  | x :: xs, L', h, a, ha => by
      rw [List.mapM_cons] at h
      cases hfx : f x with
      | none => simp [hfx] at h
      | some y =>
          cases hrest : xs.mapM f with
          | none => simp [hfx, hrest] at h
          | some ys =>
              rcases List.mem_cons.mp ha with rfl | ha
              · exact ⟨y, hfx⟩
              · exact List.exists_of_mapM_mem hrest ha

namespace ProofStructure

/-- **The adapter of an atom `v`** of a proof-structure, when it has an address `(c, ρ)`:
`[−t.addr_S(v, X), +c.q_{(i, ρ)}(g·X)]`, for the index `i` of `c` among the conclusions. -/
def adapter? (p : ProofStructure n) (v : Fin n) : Option (RawStar signature) :=
  (p.address? v).map fun cρ => adapterStar cρ.1 cρ.2 (p.conclusions.idxOf cρ.1, cρ.2)

/-- **The adapters of a proof-structure** (Prop 5.7's constellation `Φ`): one for each end of
each axiom, in the order of `test?`'s atom stars, when every atom has an address. -/
def adapters? (p : ProofStructure n) : Option (RawConstellation signature) :=
  ((p.axioms.flatMap fun e => [e.1, e.2]).mapM p.adapter?).map RawConstellation.ofList

/-- **The opposite of an atom's `t`-ray is a ray of the vehicle** `+t.Φ^ax_S`. -/
theorem testVehicle_hasRay {p : ProofStructure n} {V : RawConstellation signature}
    (hV : p.testVehicle? = some V) {e : Edge n} (he : e ∈ p.axioms) {v : Fin n}
    (hv : e.1 = v ∨ e.2 = v) {c : Fin n} {ρ : List Branch} (ha : p.address? v = some (c, ρ)) :
    V.HasRay (colouredWith .t true (located c (pathTerm ρ))) := by
  unfold testVehicle? vehicleWith? at hV
  cases hm : p.axioms.mapM (p.axiomStarWith? .t) with
  | none => simp [hm] at hV
  | some L =>
      simp only [hm, Option.map_some, Option.some.injEq] at hV
      subst hV
      cases hs : p.axiomStarWith? .t e with
      | none =>
          obtain ⟨s, hs'⟩ := List.exists_of_mapM_mem hm he
          rw [hs] at hs'
          cases hs'
      | some s =>
          have hsL := List.mem_mapM_of_mem hm he hs
          unfold axiomStarWith? at hs
          cases h₁ : p.address? e.1 with
          | none => simp [h₁] at hs
          | some cπ₁ =>
              cases h₂ : p.address? e.2 with
              | none => simp [h₁, h₂] at hs
              | some cπ₂ =>
                  have h' : binaryStar (colouredWith .t true (located cπ₁.1 (pathTerm cπ₁.2)))
                      (colouredWith .t true (located cπ₂.1 (pathTerm cπ₂.2))) = s := by
                    simpa [h₁, h₂] using hs
                  subst h'
                  rcases hv with rfl | rfl
                  · rw [ha] at h₁
                    cases h₁
                    exact RawConstellation.ofList_hasRay hsL ⟨0, show 0 < 2 by decide⟩
                  · rw [ha] at h₂
                    cases h₂
                    exact RawConstellation.ofList_hasRay hsL ⟨1, show 1 < 2 by decide⟩


/-! ## The adapters are adapters -/

/-- The opposite of a coloured plain ray flips its polarity. -/
private theorem opposite_colouredWith (k : Colour) (b : Bool) {a : Term signature}
    (ha : PlainTerm a) : Term.opposite (colouredWith k b a) = colouredWith k (!b) a := by
  show Term.app (.colour (!b) k.symbol k.colourable) (fun _ => Term.opposite a) = _
  rw [ha.opposite_eq]
  rfl

private theorem plainTerm_vertexTerm (w : SequentVertex) {t : Term signature}
    (ht : PlainTerm t) : PlainTerm (vertexTerm w t) :=
  .app _ _ fun _ => ht

private theorem colouredHead_colouredWith (k : Colour) (b : Bool) (a : Term signature) :
    ColouredHead (colouredWith k b a) :=
  ⟨b, k.symbol, k.colourable, fun _ => a, rfl⟩

/-- **The adapters are adapters** (Def 5.6) for the vehicle `+t.Φ^ax_S` beside the test of a
sequent `⊢ Γ`, when the name of every atom is a vertex of `ST(⊢ Γ)`: the opposite of an
adapter's `t`-ray is a ray of the vehicle, and that of its `c`-ray a ray of the test. -/
theorem adapters_isAdapter {p : ProofStructure n} {V A : RawConstellation signature}
    (hV : p.testVehicle? = some V) (hA : p.adapters? = some A) {Γ : List Formula}
    (ϕ : SequentVertex → Bool)
    (hnames : ∀ v c ρ, p.address? v = some (c, ρ) →
      ∃ B, IsVertex Γ (p.conclusions.idxOf c, ρ) B)
    {i : Nat} {s : RawStar signature} (hs : A i = some s) :
    (V.disjointUnion (sequentTest Γ ϕ)).IsAdapter s := by
  unfold adapters? at hA
  cases hm : (p.axioms.flatMap fun e => [e.1, e.2]).mapM p.adapter? with
  | none => simp [hm] at hA
  | some L =>
      simp only [hm, Option.map_some, Option.some.injEq] at hA
      subst hA
      have hsL : s ∈ L := List.mem_of_getElem? hs
      obtain ⟨v, hv, hvs⟩ := List.exists_of_mapM_eq_some hm s hsL
      obtain ⟨e, he, hev⟩ := List.mem_flatMap.mp hv
      have hev' : e.1 = v ∨ e.2 = v := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with h | h
        · exact .inl h.symm
        · exact .inr h.symm
      unfold adapter? at hvs
      cases ha : p.address? v with
      | none => simp [ha] at hvs
      | some cρ =>
          obtain ⟨c, ρ⟩ := cρ
          simp only [ha, Option.map_some, Option.some.injEq] at hvs
          subst hvs
          obtain ⟨B, hB⟩ := hnames v c ρ ha
          refine ⟨rfl, fun k => ?_⟩
          match k with
          | ⟨0, _⟩ =>
              refine ⟨colouredHead_colouredWith .t false _, ?_⟩
              show (V.disjointUnion (sequentTest Γ ϕ)).HasRay
                (Term.opposite (colouredWith .t false (located c (pathTerm ρ))))
              rw [opposite_colouredWith .t false (plainTerm_located c (plainTerm_pathTerm ρ))]
              exact (testVehicle_hasRay hV he hev' ha).disjointUnion_left
          | ⟨1, _⟩ =>
              refine ⟨colouredHead_colouredWith .c true _, ?_⟩
              show (V.disjointUnion (sequentTest Γ ϕ)).HasRay
                (Term.opposite (vertexRay true (p.conclusions.idxOf c, ρ)))
              unfold vertexRay coloured
              rw [opposite_colouredWith .c true (plainTerm_vertexTerm _ plainTerm_gX)]
              exact (sequentTest_hasRay ϕ hB).disjointUnion_right

/-! ## The name of a position -/

/-- The tensor or par link of which `v` is a premise, as `parent?` finds it: its conclusion
is the parent, and `v` is its premise on the side found. -/
theorem parent?_eq_some {p : ProofStructure n} {v w : Fin n} {b : Branch}
    (h : p.parent? v = some (w, b)) :
    ∃ l ∈ p.tensors ++ p.pars, l.principal = w ∧ l.premise b = v := by
  unfold parent? at h
  cases hf : (p.tensors ++ p.pars).find? (fun l => l.left == v || l.right == v) with
  | none => simp [hf] at h
  | some l =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hw, hb⟩ := h
      refine ⟨l, List.mem_of_find?_eq_some hf, hw, ?_⟩
      have hp := List.find?_some hf
      by_cases hl : l.left = v
      · simp only [hl, beq_self_eq_true, ite_true] at hb
        subst hb
        exact hl
      · have hr : l.right = v := by simpa [hl] using hp
        have hlb : (l.left == v) = false := by simpa using hl
        simp only [hlb, Bool.false_eq_true, ite_false] at hb
        subst hb
        exact hr

/-- A list with two different members has at least two entries. -/
private theorem two_le_length_of_ne {α : Type} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : 2 ≤ l.length := by
  match l, ha, hb with
  | [], ha, _ => cases ha
  | [x], ha, hb =>
      simp only [List.mem_singleton] at ha hb
      exact absurd (ha.trans hb.symm) hab
  | _ :: _ :: _, _, _ => simp

/-- **One tensor or par link concludes at a position**, under Def 4.1: each live position is
the target of exactly one link. -/
theorem principal_inj {p : ProofStructure n} (hwf : p.WellFormed = true) {l l' : BinaryLink n}
    (hl : l ∈ p.tensors ++ p.pars) (hl' : l' ∈ p.tensors ++ p.pars)
    (h : l.principal = l'.principal) : l = l' := by
  refine Classical.byContradiction fun hne => ?_
  have hlive : l.principal ∈ p.live := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
  have hc := (((wellFormed_iff p).mp hwf).2.2.2.2 l.principal hlive).1
  have h2 : 2 ≤ ((p.tensors ++ p.pars).filter (fun l'' => l''.principal == l.principal)).length :=
    two_le_length_of_ne (List.mem_filter.mpr ⟨hl, by simp⟩)
      (List.mem_filter.mpr ⟨hl', by simp [h]⟩) hne
  rw [List.filter_append, List.length_append] at h2
  unfold introCount at hc
  omega

/-- **Descending from a position along a route**: at each step, to the premise on the route's
side of the tensor or par link concluding at the current position. -/
def descend (p : ProofStructure n) : Fin n → List Branch → Option (Fin n)
  | c, [] => some c
  | c, b :: π =>
      match p.introducer? c with
      | some l => p.descend (l.premise b) π
      | none => none

theorem descend_append (p : ProofStructure n) : ∀ (c : Fin n) (π ρ : List Branch),
    p.descend c (π ++ ρ) = (p.descend c π).bind (fun w => p.descend w ρ)
  | c, [], ρ => by simp [descend]
  | c, b :: π, ρ => by
      simp only [List.cons_append, descend]
      cases p.introducer? c with
      | none => rfl
      | some l => exact descend_append p (l.premise b) π ρ

/-- **The climb is a descent, reversed**: if climbing from `v` ends at `c` with the route
`π` (onto `path`), then `c` is a root and descending from `c` along `π` reaches `v`. -/
theorem climb_descend {p : ProofStructure n} (hwf : p.WellFormed = true) :
    ∀ (fuel : Nat) (v : Fin n) (path : List Branch) {c : Fin n} {ρ : List Branch},
      p.climb fuel v path = some (c, ρ) →
        ∃ π, ρ = π ++ path ∧ p.parent? c = none ∧ p.descend c π = some v
  | 0, v, path, c, ρ, h => by
      unfold climb at h
      cases hp : p.parent? v with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, hp, rfl⟩
      | some wb => simp [hp] at h
  | fuel + 1, v, path, c, ρ, h => by
      unfold climb at h
      cases hp : p.parent? v with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, hp, rfl⟩
      | some wb =>
          obtain ⟨w, b⟩ := wb
          simp only [hp] at h
          obtain ⟨π, hρ, hc, hd⟩ := climb_descend hwf fuel w (b :: path) h
          refine ⟨π ++ [b], by rw [hρ, List.append_assoc]; rfl, hc, ?_⟩
          rw [descend_append, hd]
          obtain ⟨l, hl, hlw, hlv⟩ := parent?_eq_some hp
          cases hi : p.introducer? w with
          | none =>
              rw [← hlw] at hi
              exact absurd hi (introducer?_ne_none hl)
          | some l' =>
              obtain ⟨hl', hl'w⟩ := introducer?_spec hi
              have := principal_inj hwf hl' hl (hl'w.trans hlw.symm)
              subst this
              simp [descend, hi, hlv]

/-- **The climb from a live position ends at a live position.** -/
theorem climb_live {p : ProofStructure n} (hwf : p.WellFormed = true) :
    ∀ (fuel : Nat) (v : Fin n) (path : List Branch) {c : Fin n} {ρ : List Branch},
      v ∈ p.live → p.climb fuel v path = some (c, ρ) → c ∈ p.live
  | 0, v, path, c, ρ, hv, h => by
      unfold climb at h
      cases hp : p.parent? v with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hv
      | some wb => simp [hp] at h
  | fuel + 1, v, path, c, ρ, hv, h => by
      unfold climb at h
      cases hp : p.parent? v with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact hv
      | some wb =>
          obtain ⟨w, b⟩ := wb
          simp only [hp] at h
          obtain ⟨l, hl, hlw, -⟩ := parent?_eq_some hp
          have hw : w ∈ p.live := hlw ▸ (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
          exact climb_live hwf fuel w (b :: path) hw h

/-- **The climb follows the labels**, in a well-typed structure: if it ends at `c` with the
route `π`, the label of `v` is the subformula of `c`'s label at `π`. -/
theorem climb_label {p : ProofStructure n} {label : Fin n → Formula}
    (hty : p.WellTyped label = true) :
    ∀ (fuel : Nat) (v : Fin n) (path : List Branch) {c : Fin n} {ρ : List Branch},
      p.climb fuel v path = some (c, ρ) → ∃ π, ρ = π ++ path ∧ (label c).at? π = some (label v)
  | 0, v, path, c, ρ, h => by
      unfold climb at h
      cases hp : p.parent? v with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, Formula.at?_nil _⟩
      | some wb => simp [hp] at h
  | fuel + 1, v, path, c, ρ, h => by
      unfold climb at h
      cases hp : p.parent? v with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨[], rfl, Formula.at?_nil _⟩
      | some wb =>
          obtain ⟨w, b⟩ := wb
          simp only [hp] at h
          obtain ⟨π, hρ, hπ⟩ := climb_label hty fuel w (b :: path) h
          refine ⟨π ++ [b], by rw [hρ, List.append_assoc]; rfl, ?_⟩
          rw [Formula.at?_append, hπ, Option.bind_some, Formula.at?_singleton]
          obtain ⟨l, hl, hlw, hlv⟩ := parent?_eq_some hp
          simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
          subst hlw hlv
          rcases List.mem_append.mp hl with hl | hl
          · rw [hty.1.1.2 l hl]
            cases b <;> rfl
          · rw [hty.1.2 l hl]
            cases b <;> rfl

/-- **The name of a position**: the index, among the conclusions, of the position it lies
above, and the route from there down to it, when the climb of Def 4.9 ends. -/
def name? (p : ProofStructure n) (v : Fin n) : Option SequentVertex :=
  (p.climb n v []).map fun cρ => (p.conclusions.idxOf cρ.1, cρ.2)

/-- An atom's name is its address, with the conclusion's index. -/
theorem name?_of_address {p : ProofStructure n} {v c : Fin n} {ρ : List Branch}
    (h : p.address? v = some (c, ρ)) : p.name? v = some (p.conclusions.idxOf c, ρ) := by
  unfold address? at h
  unfold name?
  split at h
  · rw [h]
    rfl
  · cases h

private theorem foldl_premises_zero {c : Fin n} :
    ∀ (ls : List (BinaryLink n)) (k : Nat), (∀ l ∈ ls, l.left ≠ c ∧ l.right ≠ c) →
      ls.foldl (fun k l => k + (if l.left = c then 1 else 0) + (if l.right = c then 1 else 0))
        k = k
  | [], _, _ => rfl
  | l :: ls, k, h => by
      simp only [List.foldl_cons]
      have hl := h l (List.mem_cons_self ..)
      simp only [hl.1, hl.2, ite_false, Nat.add_zero]
      exact foldl_premises_zero ls k fun l' hl' => h l' (List.mem_cons_of_mem _ hl')

/-- **In a cut-free structure, a live root is a conclusion**: it is the source of no link. -/
theorem mem_conclusions_of_root {p : ProofStructure n} (hcf : p.cuts = []) {c : Fin n}
    (hc : c ∈ p.live) (hroot : p.parent? c = none) : c ∈ p.conclusions := by
  unfold conclusions
  refine List.mem_filter.mpr ⟨hc, ?_⟩
  unfold parent? at hroot
  have hnone : (p.tensors ++ p.pars).find? (fun l => l.left == c || l.right == c) = none := by
    cases hf : (p.tensors ++ p.pars).find? (fun l => l.left == c || l.right == c) with
    | none => rfl
    | some l => simp [hf] at hroot
  rw [List.find?_eq_none] at hnone
  have hz := foldl_premises_zero (c := c) (p.tensors ++ p.pars) 0 fun l hl => by
    have := hnone l hl
    simp only [Bool.or_eq_true, beq_iff_eq, not_or] at this
    exact this
  unfold useCount
  rw [hz, hcf]
  rfl

/-- The conclusion at the index of a conclusion is that conclusion. -/
private theorem idxOf_inj {l : List (Fin n)} {a b : Fin n} (ha : a ∈ l) (hb : b ∈ l)
    (h : l.idxOf a = l.idxOf b) : a = b := by
  have ha' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)
  have hb' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)
  simp only [h] at ha'
  exact ha'.symm.trans hb'

/-- **Names are injective** on the live positions of a well-formed cut-free structure: the
conclusion and the route determine the position, by descending. -/
theorem name?_injective {p : ProofStructure n} (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {v v' : Fin n} {w : SequentVertex} (hv : v ∈ p.live) (hv' : v' ∈ p.live)
    (h : p.name? v = some w) (h' : p.name? v' = some w) : v = v' := by
  unfold name? at h h'
  cases hc : p.climb n v [] with
  | none => simp [hc] at h
  | some cρ =>
      cases hc' : p.climb n v' [] with
      | none => simp [hc'] at h'
      | some cρ' =>
          obtain ⟨c, ρ⟩ := cρ
          obtain ⟨c', ρ'⟩ := cρ'
          simp only [hc, hc', Option.map_some, Option.some.injEq] at h h'
          rw [← h'] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨hidx, hρ⟩ := h
          subst hρ
          obtain ⟨π, hπ, hroot, hd⟩ := climb_descend hwf n v [] hc
          obtain ⟨π', hπ', hroot', hd'⟩ := climb_descend hwf n v' [] hc'
          have hcc : c = c' := idxOf_inj
            (mem_conclusions_of_root hcf (climb_live hwf n v [] hv hc) hroot)
            (mem_conclusions_of_root hcf (climb_live hwf n v' [] hv' hc') hroot') hidx
          subst hcc
          rw [List.append_nil] at hπ hπ'
          subst hπ hπ'
          rw [hd] at hd'
          exact Option.some.inj hd'

/-- **Names follow the labels**: in a cut-free well-typed structure whose conclusions are
labelled by `Γ`, a position named `(i, π)` is labelled by the subformula of the `i`-th
formula of `Γ` at `π`. So tensor and par conclusions are named by tensor and par vertices of
`ST(⊢ Γ)`. -/
theorem name?_isVertex {p : ProofStructure n} (hwf : p.WellFormed = true) (hcf : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {Γ : List Formula}
    (hΓ : p.conclusions.map label = Γ) {v : Fin n} (hv : v ∈ p.live) {w : SequentVertex}
    (h : p.name? v = some w) : IsVertex Γ w (label v) := by
  unfold name? at h
  cases hc : p.climb n v [] with
  | none => simp [hc] at h
  | some cρ =>
      obtain ⟨c, ρ⟩ := cρ
      simp only [hc, Option.map_some, Option.some.injEq] at h
      subst h
      obtain ⟨π, hπ, hlab⟩ := climb_label hty n v [] hc
      rw [List.append_nil] at hπ
      subst hπ
      obtain ⟨-, -, hroot, -⟩ := climb_descend hwf n v [] hc
      have hmem := mem_conclusions_of_root hcf (climb_live hwf n v [] hv hc) hroot
      refine ⟨label c, ?_, hlab⟩
      rw [← hΓ, List.getElem?_map]
      rw [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hmem),
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hmem)]
      rfl

/-- **For a cut-free well-typed structure, the adapters are adapters** for its vehicle beside
the test of the sequent `Γ` of its conclusions' labels, whatever the switching. -/
theorem adapters_isAdapter_of_typed {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {V A : RawConstellation signature}
    (hV : p.testVehicle? = some V) (hA : p.adapters? = some A) (ϕ : SequentVertex → Bool)
    {i : Nat} {s : RawStar signature} (hs : A i = some s) :
    (V.disjointUnion (sequentTest Γ ϕ)).IsAdapter s := by
  refine adapters_isAdapter hV hA ϕ (fun v c ρ ha => ⟨label v, ?_⟩) hs
  have hatom : p.IsAtom v = true := by
    unfold address? at ha
    split at ha
    · assumption
    · cases ha
  have hv : v ∈ p.live := by
    unfold IsAtom at hatom
    obtain ⟨e, he, hev⟩ := List.any_eq_true.mp hatom
    have hlive := ((wellFormed_iff p).mp hwf).2.1 e he
    simp only [Bool.or_eq_true, beq_iff_eq] at hev
    rcases hev with h | h
    · exact h ▸ hlive.1
    · exact h ▸ hlive.2
  exact name?_isVertex hwf hcf hty hΓ hv (name?_of_address ha)


/-! ## Every position has a name -/

/-- A pointwise weaker filter keeps no more entries. -/
private theorem length_filter_le_of_imp {α : Type} {P Q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, P x = true → Q x = true) →
      (l.filter P).length ≤ (l.filter Q).length
  | [], _ => Nat.le_refl 0
  | y :: ys, h => by
      have ih := length_filter_le_of_imp (l := ys) fun x hx => h x (List.mem_cons_of_mem _ hx)
      cases hp : P y <;> cases hq : Q y
      · simp [hp, hq, ih]
      · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons]
        omega
      · exact absurd (h y (List.mem_cons_self ..) hp) (by simp [hq])
      · simp [hp, hq, ih]

/-- A pointwise weaker filter that misses one of its entries keeps strictly fewer. -/
private theorem length_filter_lt_of_imp {α : Type} {P Q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, P x = true → Q x = true) → ∀ {x : α}, x ∈ l → Q x = true →
      P x = false → (l.filter P).length < (l.filter Q).length
  | [], _, _, hx, _, _ => by cases hx
  | y :: ys, h, x, hx, hQ, hP => by
      have h' : ∀ x ∈ ys, P x = true → Q x = true := fun x hx => h x (List.mem_cons_of_mem _ hx)
      rcases List.mem_cons.mp hx with rfl | hx
      · have := length_filter_le_of_imp h'
        simp only [List.filter_cons, hP, hQ, Bool.false_eq_true, ite_false, ite_true,
          List.length_cons]
        omega
      · have ih := length_filter_lt_of_imp h' hx hQ hP
        cases hp : P y <;> cases hq : Q y
        · simp [hp, hq, ih]
        · simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ite_false, ite_true,
            List.length_cons]
          omega
        · exact absurd (h y (List.mem_cons_self ..) hp) (by simp [hq])
        · simp only [List.filter_cons, hp, hq, ite_true, List.length_cons]
          omega

/-- In a well-typed structure, a parent's label is larger than its premise's. -/
private theorem size_lt_parent {p : ProofStructure n} {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {v w : Fin n} {b : Branch}
    (h : p.parent? v = some (w, b)) : (label v).size < (label w).size := by
  obtain ⟨l, hl, hlw, hlv⟩ := parent?_eq_some h
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  subst hlw hlv
  rcases List.mem_append.mp hl with hl | hl
  · rw [hty.1.1.2 l hl]
    cases b <;> simp only [BinaryLink.premise, Formula.size] <;> omega
  · rw [hty.1.2 l hl]
    cases b <;> simp only [BinaryLink.premise, Formula.size] <;> omega

/-- **The climb ends in a well-typed structure**, within as many steps as there are live
positions with larger labels: labels grow strictly along the climb. -/
private theorem climb_isSome {p : ProofStructure n} (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    ∀ (fuel : Nat) (v : Fin n) (path : List Branch), v ∈ p.live →
      (p.live.filter fun u => decide ((label v).size < (label u).size)).length ≤ fuel →
        (p.climb fuel v path).isSome
  | 0, v, path, hv, hm => by
      unfold climb
      cases hp : p.parent? v with
      | none => rfl
      | some wb =>
          obtain ⟨w, b⟩ := wb
          obtain ⟨l, hl, hlw, -⟩ := parent?_eq_some hp
          have hw : w ∈ p.live := hlw ▸ (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
          have hpos : 0 < (p.live.filter fun u => decide ((label v).size < (label u).size)).length :=
            List.length_filter_pos_iff.mpr ⟨w, hw, by simpa using size_lt_parent hty hp⟩
          omega
  | fuel + 1, v, path, hv, hm => by
      unfold climb
      cases hp : p.parent? v with
      | none => rfl
      | some wb =>
          obtain ⟨w, b⟩ := wb
          obtain ⟨l, hl, hlw, -⟩ := parent?_eq_some hp
          have hw : w ∈ p.live := hlw ▸ (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
          have hvw := size_lt_parent hty hp
          refine climb_isSome hwf hty fuel w (b :: path) hw ?_
          have hlt := length_filter_lt_of_imp
            (P := fun u => decide ((label w).size < (label u).size))
            (Q := fun u => decide ((label v).size < (label u).size))
            (l := p.live) (fun u _ hu => by simp only [decide_eq_true_eq] at hu ⊢; omega) hw
            (by simpa using hvw) (by simp)
          omega

/-- **Every live position of a well-typed structure has a name.** -/
theorem name?_isSome {p : ProofStructure n} (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true) {v : Fin n} (hv : v ∈ p.live) :
    (p.name? v).isSome := by
  unfold name?
  have hle : (p.live.filter fun u => decide ((label v).size < (label u).size)).length ≤ n := by
    have hnd := ((wellFormed_iff p).mp hwf).1
    have h1 := List.length_filter_le (fun u => decide ((label v).size < (label u).size)) p.live
    have h2 := hnd.length_le_of_subset (l₂ := List.finRange n) (fun x _ => List.mem_finRange x)
    simp only [List.length_finRange] at h2
    omega
  have := climb_isSome hwf hty n v [] hv hle
  cases hc : p.climb n v [] with
  | none => rw [hc] at this; cases this
  | some cρ => rfl


/-! ## Every vertex names a position -/

/-- In a well-typed structure, an atom's label is atomic. -/
private theorem isAtomic_of_isAtom {p : ProofStructure n} {label : Fin n → Formula}
    (hty : p.WellTyped label = true) {u : Fin n} (h : p.IsAtom u = true) :
    (label u).IsAtomic = true := by
  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
  unfold IsAtom at h
  obtain ⟨e, he, heu⟩ := List.any_eq_true.mp h
  obtain ⟨hat, hdual⟩ := hty.1.1.1 e he
  simp only [Bool.or_eq_true, beq_iff_eq] at heu
  rcases heu with rfl | rfl
  · exact hat
  · rw [hdual]
    cases h₁ : label e.1 <;> simp_all [Formula.IsAtomic, Formula.dual]

/-- In a cut-free structure, a conclusion is a root. -/
private theorem parent?_eq_none_of_mem_conclusions {p : ProofStructure n} {c : Fin n}
    (hc : c ∈ p.conclusions) : p.parent? c = none := by
  unfold conclusions at hc
  have hu := (List.mem_filter.mp hc).2
  simp only [beq_iff_eq] at hu
  unfold parent?
  have hnone : (p.tensors ++ p.pars).find? (fun l => l.left == c || l.right == c) = none := by
    rw [List.find?_eq_none]
    intro l hl hpred
    have hpos : 0 < (p.tensors ++ p.pars).foldl
        (fun k l => k + (if l.left = c then 1 else 0) + (if l.right = c then 1 else 0)) 0 := by
      have key : ∀ (ls : List (BinaryLink n)) (k : Nat), l ∈ ls →
          0 < ls.foldl (fun k l => k + (if l.left = c then 1 else 0) +
            (if l.right = c then 1 else 0)) k := by
        intro ls
        induction ls with
        | nil => intro _ h; cases h
        | cons y ys ih =>
            intro k hmem
            simp only [List.foldl_cons]
            rcases List.mem_cons.mp hmem with rfl | hmem
            · have mono : ∀ (zs : List (BinaryLink n)) (m : Nat), m ≤ zs.foldl
                  (fun k l => k + (if l.left = c then 1 else 0) +
                    (if l.right = c then 1 else 0)) m := by
                intro zs
                induction zs with
                | nil => intro m; exact Nat.le_refl m
                | cons z zs ihz =>
                    intro m
                    simp only [List.foldl_cons]
                    exact Nat.le_trans (by omega) (ihz _)
              simp only [Bool.or_eq_true, beq_iff_eq] at hpred
              refine Nat.lt_of_lt_of_le ?_ (mono ys _)
              rcases hpred with h | h
              · simp only [h, ite_true]
                split <;> omega
              · simp only [h, ite_true]
                split <;> omega
            · exact ih _ hmem
      exact key _ 0 hl
    unfold useCount at hu
    omega
  rw [hnone]

/-- **Every vertex of `ST(⊢ Γ)` names a live position**, in a well-typed structure whose
conclusions are labelled by `Γ`: descending from the `i`-th conclusion along the route
follows the tensor and par links, since the labels on the way are not atomic. -/
theorem exists_name?_of_isVertex {p : ProofStructure n} (hwf : p.WellFormed = true)
    {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) {w : SequentVertex} {A : Formula}
    (hw : IsVertex Γ w A) : ∃ v ∈ p.live, p.name? v = some w ∧ label v = A := by
  obtain ⟨i, π⟩ := w
  obtain ⟨B, hB, hπ⟩ := hw
  subst hΓ
  rw [List.getElem?_map] at hB
  cases hci : p.conclusions[i]? with
  | none => simp [hci] at hB
  | some c =>
      simp only [hci, Option.map_some, Option.some.injEq] at hB
      subst hB
      have hcmem : c ∈ p.conclusions := List.mem_of_getElem? hci
      have hclive : c ∈ p.live := (List.mem_filter.mp hcmem).1
      have hroot := parent?_eq_none_of_mem_conclusions hcmem
      let f : Nat → Branch := fun k => π.getD k .left
      -- Going up along the route keeps the labels and moves at each step.
      have walk : ∀ k, k ≤ π.length → p.Moves f c k ∧ p.ascend f c k ∈ p.live ∧
          (label c).at? (π.take k) = some (label (p.ascend f c k)) := by
        intro k
        induction k with
        | zero =>
            intro _
            exact ⟨fun j hj => absurd hj (Nat.not_lt_zero j), hclive, by simp [ascend]⟩
        | succ k ih =>
            intro hk
            obtain ⟨hmv, hlive, hlab⟩ := ih (by omega)
            have hπk : π.take k ++ (π[k]'(by omega) :: π.drop (k + 1)) = π := by
              rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
            have hcompound : ((label (p.ascend f c k)).at? (π[k]'(by omega) :: π.drop (k + 1))).isSome := by
              have := Formula.at?_append (label c) (π.take k) (π[k]'(by omega) :: π.drop (k + 1))
              rw [hπk, hπ, hlab, Option.bind_some] at this
              rw [← this]
              rfl
            have hnotatom : p.IsAtom (p.ascend f c k) = false := by
              cases hat : p.IsAtom (p.ascend f c k) with
              | false => rfl
              | true =>
                  have := isAtomic_of_isAtom hty hat
                  revert hcompound
                  cases hl : label (p.ascend f c k) <;> simp_all [Formula.IsAtomic, Formula.at?]
            cases hi : p.introducer? (p.ascend f c k) with
            | none =>
                have := isAtom_of_introducer?_eq_none hwf hlive hi
                rw [hnotatom] at this
                cases this
            | some l =>
                obtain ⟨hl, hlp⟩ := introducer?_spec hi
                have hstep : p.ascend f c (k + 1) = l.premise (f k) := ascend_succ hi
                have hfk : f k = π[k]'(by omega) := by
                  show π.getD k .left = _
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                  rfl
                refine ⟨fun j hj => ?_, ?_, ?_⟩
                · by_cases hjk : j < k
                  · exact hmv j hjk
                  · obtain rfl : j = k := by omega
                    rw [hi]
                    exact Option.some_ne_none l
                · rw [hstep]
                  have h := ((wellFormed_iff p).mp hwf).2.2.1 l hl
                  cases f k
                  · exact h.2.1
                  · exact h.2.2
                · rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
                    Formula.at?_append, hlab, Option.bind_some, Formula.at?_singleton, hstep, hfk]
                  simp only [WellTyped, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hty
                  rw [← hlp]
                  rcases List.mem_append.mp hl with hl | hl
                  · rw [hty.1.1.2 l hl]
                    cases π[k]'(by omega) <;> rfl
                  · rw [hty.1.2 l hl]
                    cases π[k]'(by omega) <;> rfl
      obtain ⟨hmv, hlive, hlab⟩ := walk π.length (Nat.le_refl _)
      rw [List.take_length, hπ] at hlab
      refine ⟨p.ascend f c π.length, hlive, ?_, (Option.some.inj hlab).symm⟩
      -- The route has at most `n` steps: the walk visits distinct positions.
      have hlen : π.length ≤ n := by
        have hnodup : ((List.range (π.length + 1)).map (p.ascend f c)).Nodup := by
          refine List.Pairwise.map (p.ascend f c) (R := fun a b => a < b ∧ b < π.length + 1)
            (fun a b hab => ascend_ne hwf hroot hmv a b hab.1 (by omega)) ?_
          exact (List.Pairwise.and_mem.mp List.pairwise_lt_range).imp
            fun h => ⟨h.2.2, List.mem_range.mp h.2.1⟩
        have hle := hnodup.length_le_of_subset (l₂ := List.finRange n)
          (fun x _ => List.mem_finRange x)
        simp only [List.length_map, List.length_range, List.length_finRange] at hle
        omega
      have hclimb := climb_ascend hwf hroot π.length hmv n hlen []
      rw [List.append_nil] at hclimb
      have hroute : (List.range π.length).map f = π := by
        refine List.ext_getElem (by simp) fun j h₁ h₂ => ?_
        rw [List.getElem_map, List.getElem_range]
        show π.getD j .left = π[j]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂]
        rfl
      rw [hroute] at hclimb
      unfold name?
      rw [hclimb]
      have hnodup : p.conclusions.Nodup :=
        List.Nodup.sublist List.filter_sublist ((wellFormed_iff p).mp hwf).1
      obtain ⟨hi, hci'⟩ := List.getElem?_eq_some_iff.mp hci
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true]
      rw [← hci']
      exact hnodup.idxOf_getElem i hi


/-- **Names are a one-to-one correspondence** between the live positions of a cut-free
well-typed structure and the vertices of `ST(⊢ Γ)`, for the labels `Γ` of its conclusions,
matching labels: every live position has a name, which is a vertex with its label; distinct
positions have distinct names; and every vertex names a position with its label. So the
tensor and par conclusions correspond to the tensor and par vertices. -/
theorem name?_correspondence {p : ProofStructure n} (hwf : p.WellFormed = true)
    (hcf : p.cuts = []) {label : Fin n → Formula} (hty : p.WellTyped label = true)
    {Γ : List Formula} (hΓ : p.conclusions.map label = Γ) :
    (∀ v ∈ p.live, ∃ w, p.name? v = some w ∧ IsVertex Γ w (label v)) ∧
      (∀ v ∈ p.live, ∀ v' ∈ p.live, ∀ w, p.name? v = some w → p.name? v' = some w → v = v') ∧
      (∀ w A, IsVertex Γ w A → ∃ v ∈ p.live, p.name? v = some w ∧ label v = A) := by
  refine ⟨fun v hv => ?_, fun v hv v' hv' w h h' => name?_injective hwf hcf hv hv' h h',
    fun w A hw => exists_name?_of_isVertex hwf hty hΓ hw⟩
  have hs := name?_isSome hwf hty hv
  cases hn : p.name? v with
  | none => rw [hn] at hs; cases hs
  | some w => exact ⟨w, rfl, name?_isVertex hwf hcf hty hΓ hv hn⟩

end ProofStructure

end TranscendentalSyntax.MLL
