import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.PartialExecutionTreeComponents
import TranscendentalSyntax.PartialExecutionUnion
import TranscendentalSyntax.ProofStructurePerCut
import TranscendentalSyntax.ProofStructureReduction

/-!
# The ax/cut step, simulated by executing the cut's colour

ES2022 Lemma 4.18 says that a cut step `R ↝ S` keeps the execution of the computational
content, `Ex(Φ^comp_R) = Ex(Φ^comp_S)`. In its ax/cut case the cut `(x, y)` between the
conclusions of the axioms `Ax(x, u)` and `Ax(y, v)`, with `u ≠ y`, is replaced by the
axiom `Ax(u, v)` (`ProofStructure.reduceAxiom`). The printed proof does it "by partial
pre-execution (cf. Lemma 3.17)", which lets it "focus on this step of fusion", with "a
colouring ϕ depending on whether the ray is related to a cut or not". This module proves
that case for the library's ray-injective execution, as sets of entries
(`executionEntries_reduceAxiom`).

- **Lists of stars.** The constellation of a list is the union of those of its parts
  (`RawConstellation.ofListAppend`), and permuted lists give equivalent presentations
  (`RawConstellation.ofList_perm`); `mapM` in `Option` follows a permutation
  (`List.Perm.mapM_some`).
- **The axiom–cut–axiom triple** (`triple`), for a cut colour `c_k` and positions `x ≠ y`:
  `[α_u, +c_k.p_x(X)] + [−c_k.p_x(X), −c_k.p_y(X)] + [+c_k.p_y(X), α_v]`, where `α_u` and
  `α_v` lie outside the cut (`OuterRay`: objective, without `c_k`, with the one variable
  `X`). For `{±c_k}` (`selectCut`) and the other colours (`selectOther`):
  - it is objective, its rays have one variable, and its links join equal colour-erased
    terms (`triple_objective`, `triple_oneVariable`, `triple_equalLinked`);
  - every ray coloured `c_k` has exactly one partner (`triple_uniquePartners`), so it is
    normalising (H2, `triple_normalising`, by #202), and it is semantically separated
    (H1′, `triple_renamesSelected`, by #199);
  - its dependency graph is acyclic (`triple_acyclic`), by #207's leaf-end criterion,
    so it is one tree component;
  - so executing `c_k` contracts it into the one axiom `[α_u, α_v]` (`contraction`), up
    to equivalence of presentations (`triple_execution`): #207's census, with the entry
    computed by #209 (`triple_entry`).
- **Beside the rest** (`triple_union_entries`): for a constellation `Φ` with no ray
  coloured `c_k`, the triple beside `Φ` and its contraction beside `Φ` have the same
  entries when every colour is executed. This is #195's Lemma 3.17 with `Φ′ = Φ`, whose
  hypotheses are needed on the triple alone.
- **The redex** (`AxiomCutRedex`): the step's links as they are stored, with what Def 4.1
  gives. The cut's ends differ (`AxiomCutRedex.x_ne_y`), are atoms at their own addresses
  (`AxiomCutRedex.address?_x`), are no other link's ends (`AxiomCutRedex.not_xy_of_mem`,
  `AxiomCutRedex.cut_not_xy`, `AxiomCutRedex.not_principal`), and take the cut's colour,
  which no other position has (`AxiomCutRedex.colourAt_x`, `AxiomCutRedex.colourAt_ne`).
  Every other atom's address lies elsewhere (`AxiomCutRedex.root_ne`).
- **Key stability**, as #208's review asked: the reduct keeps every other cut as it is
  stored (`AxiomCutRedex.cuts_eq`), so away from the reduced cut's ends its colours are
  the structure's (`AxiomCutRedex.colourAt_reduceAxiom`); it keeps the tensor and par
  links, so its atoms' addresses are the structure's (`address?_reduceAxiom`). So the
  reduct's stars coloured per cut are the structure's, but for the redex's three, which
  become the new axiom's (`AxiomCutRedex.star_rest`, `AxiomCutRedex.star_new`).
- **Lemma 4.18's ax/cut case** (`executionEntries_reduceAxiom`): coloured per cut (#208),
  the content is the triple, up to the order of rays (`AxiomCutRedex.star_e₁`,
  `AxiomCutRedex.star_e₂`, `AxiomCutRedex.star_e₃`), beside stars with no ray coloured
  `c_k` (`AxiomCutRedex.clean_rest`); the reduct's is the contraction beside the same
  stars. With #208's recolouring at both ends, the executions for `{±c}` have the same
  entries.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. The equality
is of sets of entries, α-classes of stars up to reindexing, as #191's and #195's Lemma
3.17 is: multiplicities are not compared. The hypotheses are Def 4.1's well-formedness
and the constructed computational contents; no typing or proof-net correctness is needed
for this case. Not here: the ⊗/⅋ case and Thm 4.19. At a ⊗/⅋ cut a cut ray has several
partners, so #207's census does not apply to its colour
(`ProofStructureAxiomCutExamples.perCut420_not_uniquePartners`, `Calibration`); #135 plans
another route for that case.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Lists of stars -/

section Lists

theorem RawConstellation.ofList_isSome_iff {L : List (RawStar σ)} {i : Nat} :
    (RawConstellation.ofList L i).isSome ↔ i < L.length := by
  simp [RawConstellation.ofList]

theorem RawConstellation.ofList_starAt {L : List (RawStar σ)}
    (o : (RawConstellation.ofList L).Occurrence) :
    (RawConstellation.ofList L).starAt o =
      L[o.val]'(RawConstellation.ofList_isSome_iff.mp o.property) :=
  Option.get_of_eq_some _ (List.getElem?_eq_getElem _)

/-- The occurrences of the constellation of `L₁ ++ L₂`: those of `L₁`, then those of
`L₂`. -/
def RawConstellation.ofListAppendOccurrences (L₁ L₂ : List (RawStar σ)) :
    IndexBijection (RawConstellation.ofList (L₁ ++ L₂)).Occurrence
      ((RawConstellation.ofList L₁).Occurrence ⊕ (RawConstellation.ofList L₂).Occurrence) where
  forward o := if h : o.val < L₁.length then .inl ⟨o.val, RawConstellation.ofList_isSome_iff.mpr h⟩
    else .inr ⟨o.val - L₁.length, RawConstellation.ofList_isSome_iff.mpr (by
      have := RawConstellation.ofList_isSome_iff.mp o.property
      simp only [List.length_append] at this
      omega)⟩
  backward
    | .inl o => ⟨o.val, RawConstellation.ofList_isSome_iff.mpr (by
        have := RawConstellation.ofList_isSome_iff.mp o.property
        simp only [List.length_append]
        omega)⟩
    | .inr o => ⟨o.val + L₁.length, RawConstellation.ofList_isSome_iff.mpr (by
        have := RawConstellation.ofList_isSome_iff.mp o.property
        simp only [List.length_append]
        omega)⟩
  leftInv o := by
    apply Subtype.ext
    by_cases h : o.val < L₁.length
    · simp [h]
    · simp [h]
      omega
  rightInv s := by
    cases s with
    | inl o =>
        have h : o.val < L₁.length := RawConstellation.ofList_isSome_iff.mp o.property
        simp [h]
    | inr o =>
        have h : ¬ o.val + L₁.length < L₁.length := by omega
        simp [h]

/-- **The constellation of `L₁ ++ L₂` is the union of those of `L₁` and `L₂`**, up to
equivalence of presentations. -/
noncomputable def RawConstellation.ofListAppend (L₁ L₂ : List (RawStar σ)) :
    (RawConstellation.ofList (L₁ ++ L₂)).PresentationEquiv
      ((RawConstellation.ofList L₁).disjointUnion (RawConstellation.ofList L₂)) :=
  RawConstellation.PresentationEquiv.viaIndex (RawConstellation.ofListAppendOccurrences L₁ L₂)
    (RawConstellation.disjointUnionOccurrences _ _)
    (Sum.elim (RawConstellation.ofList L₁).starAt (RawConstellation.ofList L₂).starAt)
    (fun o => by
      rw [RawConstellation.ofList_starAt]
      by_cases h : o.val < L₁.length
      · have hf : (RawConstellation.ofListAppendOccurrences L₁ L₂).forward o =
            .inl ⟨o.val, RawConstellation.ofList_isSome_iff.mpr h⟩ := by
          simp [RawConstellation.ofListAppendOccurrences, h]
        rw [hf, Sum.elim_inl, RawConstellation.ofList_starAt]
        exact List.getElem_append_left h
      · have hf : (RawConstellation.ofListAppendOccurrences L₁ L₂).forward o =
            .inr ⟨o.val - L₁.length, RawConstellation.ofList_isSome_iff.mpr (by
              have := RawConstellation.ofList_isSome_iff.mp o.property
              simp only [List.length_append] at this
              omega)⟩ := by
          simp [RawConstellation.ofListAppendOccurrences, h]
        rw [hf, Sum.elim_inr, RawConstellation.ofList_starAt]
        exact List.getElem_append_right (by omega))
    (fun o => RawConstellation.disjointUnion_starAt _ _ o)

/-- Two stars in either order. -/
noncomputable def RawConstellation.ofListSwap (a b : RawStar σ) :
    (RawConstellation.ofList [a, b]).PresentationEquiv (RawConstellation.ofList [b, a]) :=
  (RawConstellation.ofListAppend [a] [b]).trans
    ((RawConstellation.disjointUnion_comm _ _).trans (RawConstellation.ofListAppend [b] [a]).symm)

/-- **Permuted lists give equivalent presentations.** -/
theorem RawConstellation.ofList_perm {L L' : List (RawStar σ)} (h : L.Perm L') :
    (RawConstellation.ofList L).PresentationEquivalent (RawConstellation.ofList L') := by
  induction h with
  | nil => exact ⟨RawConstellation.PresentationEquiv.refl _⟩
  | cons x _ ih =>
      obtain ⟨e⟩ := ih
      exact ⟨(RawConstellation.ofListAppend [x] _).trans
        (((RawConstellation.PresentationEquiv.refl _).disjointUnion e).trans
          (RawConstellation.ofListAppend [x] _).symm)⟩
  | swap x y l =>
      exact ⟨(RawConstellation.ofListAppend [y, x] l).trans
        (((RawConstellation.ofListSwap y x).disjointUnion
            (RawConstellation.PresentationEquiv.refl _)).trans
          (RawConstellation.ofListAppend [x, y] l).symm)⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨e₁⟩ := ih₁
      obtain ⟨e₂⟩ := ih₂
      exact ⟨e₁.trans e₂⟩

/-- `mapM` in `Option` on a list with a head. -/
theorem List.mapM_cons_eq_some {α β : Type} {f : α → Option β} {a : α} {l : List α}
    {M : List β} :
    (a :: l).mapM f = some M ↔ ∃ b bs, f a = some b ∧ l.mapM f = some bs ∧ M = b :: bs := by
  rw [List.mapM_cons]
  cases h₁ : f a <;> cases h₂ : l.mapM f <;> simp [eq_comm]

/-- **`mapM` in `Option` follows a permutation**: on a permuted list it gives a
permuted result. -/
theorem List.Perm.mapM_some {α β : Type} {f : α → Option β} {l₁ l₂ : List α}
    (h : l₁.Perm l₂) : ∀ {M₁ : List β}, l₁.mapM f = some M₁ →
      ∃ M₂, l₂.mapM f = some M₂ ∧ M₁.Perm M₂ := by
  induction h with
  | nil =>
      intro M₁ hM
      exact ⟨M₁, hM, List.Perm.refl _⟩
  | cons x _ ih =>
      intro M₁ hM
      obtain ⟨b, bs, hb, hbs, rfl⟩ := List.mapM_cons_eq_some.mp hM
      obtain ⟨bs', hbs', hp⟩ := ih hbs
      exact ⟨b :: bs', List.mapM_cons_eq_some.mpr ⟨b, bs', hb, hbs', rfl⟩, hp.cons b⟩
  | swap x y l =>
      intro M₁ hM
      obtain ⟨b, bs, hb, hbs, rfl⟩ := List.mapM_cons_eq_some.mp hM
      obtain ⟨a, cs, ha, hcs, rfl⟩ := List.mapM_cons_eq_some.mp hbs
      exact ⟨a :: b :: cs, List.mapM_cons_eq_some.mpr ⟨a, b :: cs, ha,
        List.mapM_cons_eq_some.mpr ⟨b, cs, hb, hcs, rfl⟩, rfl⟩, List.Perm.swap a b cs⟩
  | trans _ _ ih₁ ih₂ =>
      intro M₁ hM
      obtain ⟨M₂, hM₂, hp₁⟩ := ih₁ hM
      obtain ⟨M₃, hM₃, hp₂⟩ := ih₂ hM₂
      exact ⟨M₃, hM₃, hp₁.trans hp₂⟩

end Lists

/-! ## Selections -/

section Selections

variable {A B : Bool → Nat → Prop}

/-- **A colour selected by a union of selections** is selected by one of them. -/
theorem hasSelectedColour_or :
    ∀ {t : Term σ}, HasSelectedColour (fun p f => A p f ∨ B p f) t ↔
      HasSelectedColour A t ∨ HasSelectedColour B t
  | .var _ => ⟨fun h => h.elim, fun h => h.elim (fun h => h) (fun h => h)⟩
  | .app (.plain _) args => by
      change (∃ i, HasSelectedColour (fun p f => A p f ∨ B p f) (args i)) ↔
        (∃ i, HasSelectedColour A (args i)) ∨ ∃ i, HasSelectedColour B (args i)
      constructor
      · rintro ⟨i, hi⟩
        rcases hasSelectedColour_or.mp hi with h | h
        · exact .inl ⟨i, h⟩
        · exact .inr ⟨i, h⟩
      · rintro (⟨i, h⟩ | ⟨i, h⟩)
        · exact ⟨i, hasSelectedColour_or.mpr (.inl h)⟩
        · exact ⟨i, hasSelectedColour_or.mpr (.inr h)⟩
  | .app (.colour p f _) args => by
      change ((A p f ∨ B p f) ∨ ∃ i, HasSelectedColour (fun p f => A p f ∨ B p f) (args i)) ↔
        (A p f ∨ ∃ i, HasSelectedColour A (args i)) ∨ (B p f ∨ ∃ i, HasSelectedColour B (args i))
      constructor
      · rintro ((h | h) | ⟨i, hi⟩)
        · exact .inl (.inl h)
        · exact .inr (.inl h)
        · rcases hasSelectedColour_or.mp hi with h | h
          · exact .inl (.inr ⟨i, h⟩)
          · exact .inr (.inr ⟨i, h⟩)
      · rintro ((h | ⟨i, h⟩) | (h | ⟨i, h⟩))
        · exact .inl (.inl h)
        · exact .inr ⟨i, hasSelectedColour_or.mpr (.inl h)⟩
        · exact .inl (.inr h)
        · exact .inr ⟨i, hasSelectedColour_or.mpr (.inr h)⟩

/-- **With no ray for `B`, adding `B` to a selection changes no link.** -/
theorem RawConstellation.NoSelectedRay.sameLinks_or {R : RawConstellation σ}
    (h : R.NoSelectedRay B) : R.SameLinks A (fun p f => A p f ∨ B p f) := by
  intro i j r s
  unfold Dual
  rw [hasSelectedColour_or, hasSelectedColour_or]
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨.inl h₁, .inl h₂, h₃⟩
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨h₁.resolve_right (h r), h₂.resolve_right (h s), h₃⟩

/-- **A union of constellations with no ray for `B` has none.** -/
theorem RawConstellation.NoSelectedRay.disjointUnion {Φ Φ' : RawConstellation σ}
    (h : Φ.NoSelectedRay B) (h' : Φ'.NoSelectedRay B) : (Φ.disjointUnion Φ').NoSelectedRay B := by
  intro k r
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact h (r.relabel (RawConstellation.disjointUnion_of_even Φ Φ' hk).symm)
  · exact h' (r.relabel (RawConstellation.disjointUnion_of_odd Φ Φ' hk).symm)

end Selections

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## The cut's colour, and the others -/

section CutColour

/-- **`{±c_k}`**, the colour of one cut. -/
def selectCut (k : Nat) : Bool → Nat → Prop := fun _ f => f = cutColour k

/-- **`{±c}` with every cut colour but `c_k`.** -/
def selectOther (k : Nat) : Bool → Nat → Prop := fun b f => selectPerCut b f ∧ f ≠ cutColour k

/-- `{±c}` with every cut colour is the union of the two. -/
theorem selectPerCut_eq_or (k : Nat) :
    selectPerCut = fun b f => selectOther k b f ∨ selectCut k b f := by
  funext b f
  apply propext
  constructor
  · intro h
    by_cases hf : f = cutColour k
    · exact Or.inr hf
    · exact Or.inl ⟨h, hf⟩
  · rintro (⟨h, -⟩ | h)
    · exact h
    · exact Or.inr ⟨k, h⟩

theorem opClosed_selectOther (k : Nat) : OpClosed (selectOther k) := fun _ _ h => h

theorem opClosed_selectCut (k : Nat) : OpClosed (selectCut k) := fun _ _ h => h

theorem selectOther_not_selectCut (k : Nat) : ∀ p f, selectOther k p f → ¬ selectCut k p f :=
  fun _ _ h => h.2

/-- Cut colours are distinct. -/
theorem cutColour_inj {k k' : Nat} (h : cutColour k = cutColour k') : k = k' := by
  unfold cutColour at h
  omega

/-- A unary colour applied to a plain term has the colour `c_k` exactly when it is
`c_k`. -/
theorem hasSelectedColour_colouredBy {k f : Nat} {hf : signature.colourable f} {b : Bool}
    {t : Term signature} (ht : PlainTerm t) :
    HasSelectedColour (selectCut k) (colouredBy f hf b t) ↔ f = cutColour k := by
  constructor
  · rintro (h | ⟨_, h⟩)
    · exact h
    · exact absurd h (PlainTerm.not_hasSelectedColour ht)
  · exact Or.inl

/-- A unary colour applied to a plain term is an objective ray. -/
theorem objectiveRay_colouredBy {f : Nat} {hf : signature.colourable f} {b : Bool}
    {t : Term signature} (ht : PlainTerm t) : ObjectiveRay (colouredBy f hf b t) :=
  Or.inr ⟨b, f, hf, fun _ => t, rfl, fun _ => ht⟩

/-- The symbol `p_v` is unary. -/
theorem arity_located (v : Fin n) : signature.arity (6 + 2 * v.val) = 1 := by
  show (if 6 + 2 * v.val = 1 then 2 else if 6 + 2 * v.val = 2 ∨ 6 + 2 * v.val = 3 ∨
    6 + 2 * v.val = 5 then 0 else 1) = 1
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)),
    ite_eq_right_iff.mpr (fun h => absurd h (by omega))]

/-- A path term has the variable `X`. -/
theorem hasVar_pathTerm : ∀ π : List Branch, (pathTerm π).HasVar 0
  | [] => rfl
  | _ :: bs => ⟨⟨1, by decide⟩, hasVar_pathTerm bs⟩

/-- A path term has no variable but `X`. -/
theorem pathTerm_hasVar : ∀ (π : List Branch) {z : Nat}, (pathTerm π).HasVar z → z = 0
  | [], _, h => h.symm
  | b :: bs, z, ⟨i, hi⟩ => by
      by_cases h : i.val = 0
      · change (if i.val = 0 then branchTerm b else pathTerm bs).HasVar z at hi
        simp only [h, ite_true] at hi
        cases b
        · exact (hi.elim fun j _ => Fin.elim0 j)
        · exact (hi.elim fun j _ => Fin.elim0 j)
      · change (if i.val = 0 then branchTerm b else pathTerm bs).HasVar z at hi
        simp only [h, ite_false] at hi
        exact pathTerm_hasVar bs hi

/-- `±f.p_w(π·X)` has the variable `X`, and no other. -/
theorem oneVariable_colouredBy {f : Nat} {hf : signature.colourable f} {b : Bool} (w : Fin n)
    (π : List Branch) :
    (colouredBy f hf b (located w (pathTerm π))).HasVar 0 ∧
      ∀ z, (colouredBy f hf b (located w (pathTerm π))).HasVar z → z = 0 :=
  ⟨⟨⟨0, by rw [show (Head.colour b f hf : Head signature).arity = signature.arity f from rfl,
      arity_of_colourable hf]; exact Nat.one_pos⟩,
    ⟨0, by rw [show (Head.plain (6 + 2 * w.val) : Head signature).arity =
      signature.arity (6 + 2 * w.val) from rfl, arity_located w]; exact Nat.one_pos⟩,
    hasVar_pathTerm π⟩,
    fun _ ⟨_, _, h⟩ => pathTerm_hasVar π h⟩

/-- `±c_k.p_w(X)`, a ray of a cut coloured `c_k`. -/
def cutRay (k : Nat) (b : Bool) (w : Fin n) : Term signature :=
  colouredBy (cutColour k) (cutColour_colourable k) b (located w X)

/-- **Two rays `±c_k.p_w(X)` are linked for `{±c_k}` exactly when they have opposite
signs and one position.** -/
theorem dual_cutRay {k : Nat} {b b' : Bool} {w w' : Fin n} :
    Dual (selectCut k) (cutRay k b w) (cutRay k b' w') ↔ b = !b' ∧ w = w' := by
  unfold cutRay
  rw [dual_colouredBy_iff (plainTerm_located w plainTerm_X) (plainTerm_located w' plainTerm_X)]
  constructor
  · rintro ⟨-, -, hb, -, θ, hθ⟩
    exact ⟨hb, eq_of_located_unify hθ⟩
  · rintro ⟨hb, rfl⟩
    exact ⟨rfl, rfl, hb, rfl, fun _ => .var 0, rfl⟩

/-- **An axiom ray `+c_k.p_w(π·X)` and a cut ray `−c_k.p_w(X)` at one position are linked
for `{±c_k}`**, by the unifier sending the cut ray's variable to `π·X`, as
`dual_axiom_cut` for `c`. -/
theorem dual_cutColour_axiom_cut (k : Nat) (w : Fin n) (π : List Branch) :
    Dual (selectCut k)
      (colouredBy (cutColour k) (cutColour_colourable k) true (located w (pathTerm π)))
      (cutRay k false w) := by
  refine ⟨Or.inl rfl, Or.inl rfl, fun x => if x = 1 then pathTerm π else .var x, ?_⟩
  show colouredBy (cutColour k) (cutColour_colourable k) true
      (located w (Term.subst (fun x => if x = 1 then pathTerm π else .var x)
        (Term.rename (fun x => 2 * x) (pathTerm π)))) =
    colouredBy (cutColour k) (cutColour_colourable k) (!false)
      (located w (if 1 = 1 then pathTerm π else .var 1))
  rw [Term.subst_rename,
    subst_pathTerm (θ := fun x => if 2 * x = 1 then pathTerm π else .var (2 * x)) rfl]
  rfl

/-- A ray **outside the cut** of colour `c_k`: objective, without the colour `c_k`, with
the variable `X` and no other. -/
structure OuterRay (k : Nat) (α : Term signature) : Prop where
  objective : ObjectiveRay α
  not_selected : ¬ HasSelectedColour (selectCut k) α
  hasVar : α.HasVar 0
  only : ∀ z, α.HasVar z → z = 0

end CutColour

/-! ## The axiom–cut–axiom triple -/

section Triple

variable (k : Nat) (x y : Fin n) (αu αv : Term signature)

/-- The rays of the triple, by star and position: `[α_u, +c_k.p_x(X)]`,
`[−c_k.p_x(X), −c_k.p_y(X)]` and `[+c_k.p_y(X), α_v]`. -/
def tripleRay : Nat → Nat → Term signature
  | 0, 0 => αu
  | 0, _ => cutRay k true x
  | 1, 0 => cutRay k false x
  | 1, _ => cutRay k false y
  | _, 0 => cutRay k true y
  | _, _ => αv

/-- The star of the triple at `i`. -/
def tripleStar (i : Nat) : RawStar signature :=
  binaryStar (tripleRay k x y αu αv i 0) (tripleRay k x y αu αv i 1)

/-- **The axiom–cut–axiom triple**: the axiom `[α_u, +c_k.p_x(X)]`, the cut
`[−c_k.p_x(X), −c_k.p_y(X)]` and the axiom `[+c_k.p_y(X), α_v]`, at `0`, `1` and `2`. -/
def triple : RawConstellation signature :=
  RawConstellation.ofList [tripleStar k x y αu αv 0, tripleStar k x y αu αv 1,
    tripleStar k x y αu αv 2]

/-- **Its contraction**, the axiom `[α_u, α_v]`. -/
def contraction : RawStar signature := binaryStar αu αv

variable {k x y αu αv}

theorem triple_of_lt {i : Nat} (hi : i < 3) :
    triple k x y αu αv i = some (tripleStar k x y αu αv i) := by
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl | rfl | rfl <;> rfl

/-- The ray at a star and a position. -/
def tripleCanon (i m : Nat) (hi : i < 3) (hm : m < 2) : IndexedRay (triple k x y αu αv) i :=
  { count := 2, star := (tripleStar k x y αu αv i).2, found := triple_of_lt hi, index := ⟨m, hm⟩ }

/-- **Every ray of the triple is at a star below 3 and a position below 2.** -/
theorem triple_ray_cases {i : Nat} (r : IndexedRay (triple k x y αu αv) i) :
    i < 3 ∧ r.index.val < 2 ∧ r.value = tripleRay k x y αu αv i r.index.val := by
  have hi : i < 3 := by
    have := RawConstellation.ofList_isSome_iff.mp r.isSome
    simpa using this
  have hf := triple_of_lt (k := k) (x := x) (y := y) (αu := αu) (αv := αv) hi
  have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hf))
  have hm : r.index.val < 2 := by
    have := r.index.isLt
    omega
  refine ⟨hi, hm, ?_⟩
  rw [IndexedRay.value_of_binaryStar r hf]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h | h <;> simp [h, tripleRay]

/-- The two links, `+c_k.p_x(X)` to `−c_k.p_x(X)` and `−c_k.p_y(X)` to `+c_k.p_y(X)`, in
either orientation. -/
def TripleLink (i m j m' : Nat) : Prop :=
  (i = 0 ∧ m = 1 ∧ j = 1 ∧ m' = 0) ∨ (i = 1 ∧ m = 0 ∧ j = 0 ∧ m' = 1) ∨
    (i = 1 ∧ m = 1 ∧ j = 2 ∧ m' = 0) ∨ (i = 2 ∧ m = 0 ∧ j = 1 ∧ m' = 1)

/-- **Two rays of the triple are linked for `{±c_k}` exactly when they form one of the two
links.** -/
theorem triple_dual_iff (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv) {i m j m' : Nat}
    (hi : i < 3) (hm : m < 2) (hj : j < 3) (hm' : m' < 2) :
    Dual (selectCut k) (tripleRay k x y αu αv i m) (tripleRay k x y αu αv j m') ↔
      TripleLink i m j m' := by
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm₁ : m = 0 ∨ m = 1 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hm₂ : m' = 0 ∨ m' = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm₁ with rfl | rfl <;>
    rcases hj' with rfl | rfl | rfl <;> rcases hm₂ with rfl | rfl <;> simp only [tripleRay]
  all_goals first
    | exact ⟨fun h => absurd h.1 hu.not_selected, fun h => absurd h (by unfold TripleLink; decide)⟩
    | exact ⟨fun h => absurd h.1 hv.not_selected, fun h => absurd h (by unfold TripleLink; decide)⟩
    | exact ⟨fun h => absurd h.2.1 hu.not_selected,
        fun h => absurd h (by unfold TripleLink; decide)⟩
    | exact ⟨fun h => absurd h.2.1 hv.not_selected,
        fun h => absurd h (by unfold TripleLink; decide)⟩
    | (rw [dual_cutRay]; simp [TripleLink, hxy, Ne.symm hxy])

/-- Linked rays of the triple form a link. -/
theorem triple_link_of_dual (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv) {i j : Nat}
    {r : IndexedRay (triple k x y αu αv) i} {s : IndexedRay (triple k x y αu αv) j}
    (hd : Dual (selectCut k) r.value s.value) : TripleLink i r.index.val j s.index.val := by
  obtain ⟨hi, hm, hrv⟩ := triple_ray_cases r
  obtain ⟨hj, hm', hsv⟩ := triple_ray_cases s
  rw [hrv, hsv] at hd
  exact (triple_dual_iff hxy hu hv hi hm hj hm').mp hd

/-- **The triple is objective.** -/
theorem triple_objective (hu : OuterRay k αu) (hv : OuterRay k αv) :
    (triple k x y αu αv).Objective := by
  intro i r
  obtain ⟨hi, hm, hval⟩ := triple_ray_cases r
  rw [hval]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h | h <;> rw [h] <;> simp only [tripleRay]
  · exact hu.objective
  all_goals first
    | exact hv.objective
    | exact objectiveRay_colouredBy (plainTerm_located _ plainTerm_X)

/-- **Every ray of the triple has the variable `X`, and no other.** -/
theorem triple_oneVariable (hu : OuterRay k αu) (hv : OuterRay k αv) :
    (triple k x y αu αv).OneVariable := by
  intro i r
  obtain ⟨hi, hm, hval⟩ := triple_ray_cases r
  rw [hval]
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h | h <;> rw [h] <;> simp only [tripleRay]
  · exact ⟨hu.hasVar, hu.only⟩
  all_goals first
    | exact ⟨hv.hasVar, hv.only⟩
    | exact oneVariable_colouredBy _ []

/-- **Linked rays of the triple have one colour-erased term**, `c_k(p_x(X))` or
`c_k(p_y(X))`. -/
theorem triple_equalLinked (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv) :
    (triple k x y αu αv).EqualLinked (selectCut k) := by
  intro i j s s' hd
  have hl := triple_link_of_dual hxy hu hv hd
  rw [(triple_ray_cases s).2.2, (triple_ray_cases s').2.2]
  rcases hl with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ |
      ⟨rfl, h₁, rfl, h₂⟩ <;> rw [h₁, h₂] <;> rfl

/-- **Bounded support**: the stars are at `0`, `1` and `2`. -/
theorem triple_supportBelow : (triple k x y αu αv).SupportBelow 3 := by
  intro i hi
  have := RawConstellation.ofList_isSome_iff.mp hi
  simpa using this

/-- **Every ray of the triple with the colour `c_k` has one partner.** -/
theorem triple_uniquePartners (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv) :
    (triple k x y αu αv).UniquePartners (selectCut k) := by
  intro i r hsel
  obtain ⟨hi, hm, hval⟩ := triple_ray_cases r
  have hex : ∃ j m', j < 3 ∧ m' < 2 ∧ TripleLink i r.index.val j m' := by
    have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    have hm₁ : r.index.val = 0 ∨ r.index.val = 1 := by omega
    rcases hi' with rfl | rfl | rfl <;> rcases hm₁ with h | h
    · rw [hval, h] at hsel
      exact absurd hsel hu.not_selected
    · exact ⟨1, 0, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨0, 1, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨2, 0, by decide, by decide, by unfold TripleLink; omega⟩
    · exact ⟨1, 1, by decide, by decide, by unfold TripleLink; omega⟩
    · rw [hval, h] at hsel
      exact absurd hsel hv.not_selected
  obtain ⟨j, m', hj, hm', hl⟩ := hex
  refine ⟨j, tripleCanon j m' hj hm', ?_, fun j' s' hd' => ?_⟩
  · rw [hval, (triple_ray_cases (tripleCanon j m' hj hm')).2.2]
    exact (triple_dual_iff hxy hu hv hi hm hj hm').mpr hl
  · have hl' := triple_link_of_dual hxy hu hv hd'
    change j' = j ∧ s'.index.val = m'
    unfold TripleLink at hl hl'
    omega

/-- **Normalisation for `{±c_k}`** (H2), by #202's unique partners. -/
theorem triple_normalising (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv) :
    (triple k x y αu αv).Normalising (selectCut k) :=
  RawConstellation.UniquePartners.normalising triple_supportBelow
    (triple_uniquePartners hxy hu hv) (RawConstellation.EqualLinked.renamingLinked (triple_equalLinked hxy hu hv))

/-- **Semantic separation** (H1′), by #199's renaming links: each ray has one variable. -/
theorem triple_renamesSelected (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv) :
    (triple k x y αu αv).RenamesSelected (selectOther k) (selectCut k) :=
  RawConstellation.RenamingLinked.renamesSelected (RawConstellation.EqualLinked.renamingLinked (triple_equalLinked hxy hu hv))
    fun r _ z z' hz hz' =>
      ((triple_oneVariable hu hv r).2 z hz).trans ((triple_oneVariable hu hv r).2 z' hz').symm

/-- The two axioms of the triple have one ray with the colour `c_k` each. -/
theorem triple_atMostOneSelected (hu : OuterRay k αu) (hv : OuterRay k αv) {i : Nat}
    (hi : i = 0 ∨ i = 2) : (triple k x y αu αv).AtMostOneSelected (selectCut k) i := by
  intro r s hr hs
  obtain ⟨-, hm, hrv⟩ := triple_ray_cases r
  obtain ⟨-, hm', hsv⟩ := triple_ray_cases s
  rw [hrv] at hr
  rw [hsv] at hs
  have hm₁ : r.index.val = 0 ∨ r.index.val = 1 := by omega
  have hm₂ : s.index.val = 0 ∨ s.index.val = 1 := by omega
  rcases hi with rfl | rfl <;> rcases hm₁ with h₁ | h₁ <;> rcases hm₂ with h₂ | h₂ <;>
    rw [h₁, h₂] <;> rw [h₁] at hr <;> rw [h₂] at hs
  all_goals first
    | rfl
    | exact absurd hr hu.not_selected
    | exact absurd hs hu.not_selected
    | exact absurd hr hv.not_selected
    | exact absurd hs hv.not_selected

/-- **The triple's dependency graph for `{±c_k}` is acyclic**: every link has an end at
one of the two axioms, which have one ray with the colour `c_k` each. -/
theorem triple_acyclic (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv) :
    DependencyAcyclic (triple k x y αu αv) (selectCut k) :=
  RawConstellation.UniquePartners.dependencyAcyclic (triple_uniquePartners hxy hu hv) fun d => by
    have hl := triple_link_of_dual hxy hu hv d.dual
    unfold TripleLink at hl
    rcases hl with ⟨h, -, -, -⟩ | ⟨-, -, h, -⟩ | ⟨-, -, h, -⟩ | ⟨h, -, -, -⟩
    · exact .inl (triple_atMostOneSelected hu hv (.inl h))
    · exact .inr (triple_atMostOneSelected hu hv (.inl h))
    · exact .inr (triple_atMostOneSelected hu hv (.inr h))
    · exact .inl (triple_atMostOneSelected hu hv (.inr h))

end Triple

/-! ## Executing the cut's colour on the triple -/

section TripleExecution

variable {k : Nat} {x y : Fin n} {αu αv : Term signature}

theorem triple_zero : (triple k x y αu αv 0).isSome := rfl

/-- The first axiom is linked to the cut. -/
theorem triple_linked_zero_one :
    (triple k x y αu αv).Linked (selectCut k) 0 1 :=
  ⟨tripleCanon 0 1 (by decide) (by decide), tripleCanon 1 0 (by decide) (by decide),
    show Dual (selectCut k) (cutRay k true x) (cutRay k false x) from dual_cutRay.mpr ⟨rfl, rfl⟩⟩

/-- The cut is linked to the second axiom. -/
theorem triple_linked_one_two :
    (triple k x y αu αv).Linked (selectCut k) 1 2 :=
  ⟨tripleCanon 1 1 (by decide) (by decide), tripleCanon 2 0 (by decide) (by decide),
    show Dual (selectCut k) (cutRay k false y) (cutRay k true y) from dual_cutRay.mpr ⟨rfl, rfl⟩⟩

/-- **The first axiom reaches every star of the triple.** -/
theorem triple_reach {j : Nat} (hj : j < 3) :
    (triple k x y αu αv).LinkReach (selectCut k) 0 j := by
  have h : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact .refl
  · exact RawConstellation.LinkReach.refl.tail triple_linked_zero_one
  · exact (RawConstellation.LinkReach.refl.tail triple_linked_zero_one).tail triple_linked_one_two

variable (hxy : x ≠ y) (hu : OuterRay k αu) (hv : OuterRay k αv)

/-- The diagram of the triple's one component. -/
noncomputable abbrev tripleDiagram : DiagramOver (quotientOfRaw (triple k x y αu αv)) (selectCut k) :=
  presentedDiagramOver ((triple k x y αu αv).componentDiagram 3 0 triple_supportBelow
    (triple_uniquePartners hxy hu hv) triple_zero)

theorem triple_zero_mem : 0 ∈ (triple k x y αu αv).component (selectCut k) 3 0 :=
  RawConstellation.self_mem_component triple_supportBelow triple_zero

theorem triple_two_mem : 2 ∈ (triple k x y αu αv).component (selectCut k) 3 0 :=
  RawConstellation.mem_component_of_linked triple_supportBelow
    (RawConstellation.mem_component_of_linked triple_supportBelow triple_zero_mem
      triple_linked_zero_one) triple_linked_one_two

/-- The vertices of the two axioms. -/
noncomputable abbrev tripleV0 : Fin ((triple k x y αu αv).component (selectCut k) 3 0).length :=
  (triple k x y αu αv).componentVertex 3 0 triple_zero_mem

noncomputable abbrev tripleV2 : Fin ((triple k x y αu αv).component (selectCut k) 3 0).length :=
  (triple k x y αu αv).componentVertex 3 0 triple_two_mem

theorem tripleV0_label :
    (tripleDiagram hxy hu hv).diagram.presentation.map.vertex tripleV0 = 0 :=
  RawConstellation.componentVertex_label triple_zero_mem

theorem tripleV2_label :
    (tripleDiagram hxy hu hv).diagram.presentation.map.vertex tripleV2 = 2 :=
  RawConstellation.componentVertex_label triple_two_mem

theorem tripleV0_ne_tripleV2 :
    (tripleV0 : Fin ((triple k x y αu αv).component (selectCut k) 3 0).length) ≠ tripleV2 := by
  intro h
  have h₀ := RawConstellation.componentVertex_label
    (triple_zero_mem (k := k) (x := x) (y := y) (αu := αu) (αv := αv))
  have h₂ := RawConstellation.componentVertex_label
    (triple_two_mem (k := k) (x := x) (y := y) (αu := αu) (αv := αv))
  have h' := congrArg
    (fun v : Fin ((triple k x y αu αv).component (selectCut k) 3 0).length =>
      ((triple k x y αu αv).component (selectCut k) 3 0)[v]) h
  exact absurd (h₀.symm.trans (h'.trans h₂)) (by decide)

include hxy hu hv in
theorem eq_tripleV0 {v : Fin ((triple k x y αu αv).component (selectCut k) 3 0).length}
    (h : (tripleDiagram hxy hu hv).diagram.presentation.map.vertex v = 0) : v = tripleV0 :=
  RawConstellation.component_vertex_inj (h.trans (tripleV0_label hxy hu hv).symm)

include hxy hu hv in
theorem eq_tripleV2 {v : Fin ((triple k x y αu αv).component (selectCut k) 3 0).length}
    (h : (tripleDiagram hxy hu hv).diagram.presentation.map.vertex v = 2) : v = tripleV2 :=
  RawConstellation.component_vertex_inj (h.trans (tripleV2_label hxy hu hv).symm)

/-- A ray at a star, as a ray at a vertex labelled by that star. -/
private def atLabel {i j : Nat} (h : j = i) (r : IndexedRay (triple k x y αu αv) i) :
    IndexedRay (triple k x y αu αv) j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- The rays of the triple without the colour `c_k` are `α_u` and `α_v`. -/
private theorem triple_unselected {i : Nat} (r : IndexedRay (triple k x y αu αv) i)
    (h : ¬ HasSelectedColour (selectCut k) r.value) :
    (i = 0 ∧ r.index.val = 0) ∨ (i = 2 ∧ r.index.val = 1) := by
  obtain ⟨hi, hm, hval⟩ := triple_ray_cases r
  rw [hval] at h
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hm' : r.index.val = 0 ∨ r.index.val = 1 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hm' with h' | h' <;> rw [h'] at h
  · exact .inl ⟨rfl, h'⟩
  · exact absurd (Or.inl rfl) h
  · exact absurd (Or.inl rfl) h
  · exact absurd (Or.inl rfl) h
  · exact absurd (Or.inl rfl) h
  · exact .inr ⟨rfl, h'⟩

/-- **A port of the triple's diagram is free exactly when it is `α_u` or `α_v`.** -/
theorem triple_freePort_iff (p : RayPort (tripleDiagram hxy hu hv).diagram.presentation.graph) :
    FreePort (tripleDiagram hxy hu hv) p ↔
      (p.vertex = tripleV0 ∧ p.position = 0) ∨ (p.vertex = tripleV2 ∧ p.position = 1) := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (tripleDiagram hxy hu hv).rawRayAtAvailablePort p hp.1
    have hsel := (RawConstellation.componentDiagram_freePort_iff triple_supportBelow
      (triple_uniquePartners hxy hu hv) triple_zero p r hr).mp hp
    rcases triple_unselected r hsel with ⟨hi, hm⟩ | ⟨hi, hm⟩
    · exact .inl ⟨eq_tripleV0 hxy hu hv hi, hr ▸ hm⟩
    · exact .inr ⟨eq_tripleV2 hxy hu hv hi, hr ▸ hm⟩
  · rintro (⟨hvx, hpos⟩ | ⟨hvx, hpos⟩)
    · obtain ⟨w, m⟩ := p
      change w = tripleV0 at hvx
      change m = 0 at hpos
      subst hvx hpos
      exact (RawConstellation.componentDiagram_freePort_iff triple_supportBelow
        (triple_uniquePartners hxy hu hv) triple_zero ⟨tripleV0, 0⟩
        (atLabel (tripleV0_label hxy hu hv) (tripleCanon 0 0 (by decide) (by decide))) rfl).mpr
        hu.not_selected
    · obtain ⟨w, m⟩ := p
      change w = tripleV2 at hvx
      change m = 1 at hpos
      subst hvx hpos
      exact (RawConstellation.componentDiagram_freePort_iff triple_supportBelow
        (triple_uniquePartners hxy hu hv) triple_zero ⟨tripleV2, 1⟩
        (atLabel (tripleV2_label hxy hu hv) (tripleCanon 2 1 (by decide) (by decide))) rfl).mpr
        hv.not_selected

/-- The free port `α_u`. -/
noncomputable def triplePortU :
    {p : RayPort (tripleDiagram hxy hu hv).diagram.presentation.graph //
      FreePort (tripleDiagram hxy hu hv) p} :=
  ⟨⟨tripleV0, 0⟩, (triple_freePort_iff hxy hu hv _).mpr (.inl ⟨rfl, rfl⟩)⟩

/-- The free port `α_v`. -/
noncomputable def triplePortV :
    {p : RayPort (tripleDiagram hxy hu hv).diagram.presentation.graph //
      FreePort (tripleDiagram hxy hu hv) p} :=
  ⟨⟨tripleV2, 1⟩, (triple_freePort_iff hxy hu hv _).mpr (.inr ⟨rfl, rfl⟩)⟩

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  have := j.isLt
  by_cases h : j.val = 0
  · exact .inl (Fin.ext h)
  · exact .inr (Fin.ext (by omega))

open Classical in
/-- The free ports of the triple's diagram, `α_u` first. -/
noncomputable def tripleOrder :
    IndexBijection (Fin 2)
      {p : RayPort (tripleDiagram hxy hu hv).diagram.presentation.graph //
        FreePort (tripleDiagram hxy hu hv) p} where
  forward j := if j.val = 0 then triplePortU hxy hu hv else triplePortV hxy hu hv
  backward p := if p.val.vertex = tripleV0 then 0 else 1
  leftInv j := by
    rcases fin_two_cases j with rfl | rfl
    · exact ite_eq_left_iff.mpr fun h => absurd rfl h
    · exact ite_eq_right_iff.mpr fun h => absurd h (Ne.symm tripleV0_ne_tripleV2)
  rightInv p := by
    rcases (triple_freePort_iff hxy hu hv p.val).mp p.property with ⟨hvx, hpos⟩ | ⟨hvx, hpos⟩
    · have hb : (if p.val.vertex = tripleV0 then (0 : Fin 2) else 1) = 0 :=
        ite_eq_left_iff.mpr fun h => absurd hvx h
      show (if (if p.val.vertex = tripleV0 then (0 : Fin 2) else 1).val = 0 then
        triplePortU hxy hu hv else triplePortV hxy hu hv) = p
      rw [hb]
      obtain ⟨⟨w, m⟩, hp⟩ := p
      change w = tripleV0 at hvx
      change m = 0 at hpos
      subst hvx hpos
      rfl
    · have hne : p.val.vertex ≠ tripleV0 := hvx ▸ Ne.symm tripleV0_ne_tripleV2
      have hb : (if p.val.vertex = tripleV0 then (0 : Fin 2) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h => absurd h hne
      show (if (if p.val.vertex = tripleV0 then (0 : Fin 2) else 1).val = 0 then
        triplePortU hxy hu hv else triplePortV hxy hu hv) = p
      rw [hb]
      obtain ⟨⟨w, m⟩, hp⟩ := p
      change w = tripleV2 at hvx
      change m = 1 at hpos
      subst hvx hpos
      rfl

/-- **The class of the triple's component.** -/
noncomputable abbrev tripleClass :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (triple k x y αu αv)) (selectCut k) :=
  (triple k x y αu αv).componentClass triple_supportBelow (triple_uniquePartners hxy hu hv)
    (RawConstellation.EqualLinked.renamingLinked (triple_equalLinked hxy hu hv)) ⟨0, triple_zero⟩

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The entry of the triple's class is its contraction `[α_u, α_v]`**: its free rays,
by `rayInjectiveExecution_oneVariable_eq`. -/
theorem triple_entry :
    rayInjectiveExecution hMGU (tripleClass hxy hu hv) = Quotient.mk _ (contraction αu αv) := by
  refine rayInjectiveExecution_oneVariable_eq hMGU (tripleDiagram hxy hu hv) rfl
    (triple_oneVariable hu hv) (triple_equalLinked hxy hu hv) (contraction αu αv).2
    (tripleOrder hxy hu hv) fun j => ?_
  rcases fin_two_cases j with rfl | rfl
  · exact (tripleDiagram hxy hu hv).freeRayValue_eq (triplePortU hxy hu hv)
      (atLabel (tripleV0_label hxy hu hv) (tripleCanon 0 0 (by decide) (by decide))) rfl
  · exact (tripleDiagram hxy hu hv).freeRayValue_eq (triplePortV hxy hu hv)
      (atLabel (tripleV2_label hxy hu hv) (tripleCanon 2 1 (by decide) (by decide))) rfl

/-- One star at `0`, as a family over one index. -/
theorem ofFamily_unit (c : RawStar signature) :
    RawConstellation.ofFamily (fun _ : Unit => 0) (fun _ => c) = RawConstellation.ofList [c] := by
  funext j
  unfold RawConstellation.ofFamily RawConstellation.ofList
  cases j with
  | zero => simp
  | succ m => simp

include hxy hu hv in
/-- **Executing the cut's colour contracts the triple**: `Ex_{c_k}` of the triple is the
one axiom `[α_u, α_v]`, up to equivalence of presentations, by #207's census of its one
component, a tree. -/
theorem triple_execution :
    (rayInjectiveExecutionRaw hMGU (triple k x y αu αv) (selectCut k)).PresentationEquivalent
      (RawConstellation.ofList [contraction αu αv]) := by
  have h := rayInjectiveExecutionRaw_presentationEquivalent_components hMGU triple_supportBelow
    (triple_uniquePartners hxy hu hv)
    (RawConstellation.EqualLinked.renamingLinked (triple_equalLinked hxy hu hv))
    (fun o => (triple_acyclic hxy hu hv).treeComponent 3 o.val)
    (fun _ : Unit => (⟨0, triple_zero⟩ : (triple k x y αu αv).Occurrence))
    (fun o => ⟨(), triple_reach (triple_supportBelow _ o.property)⟩) (fun _ _ _ => rfl)
    (code := fun _ => 0) (fun _ _ _ => rfl) (star := fun _ => contraction αu αv)
    (fun _ => (triple_entry hxy hu hv hMGU).symm)
  rwa [ofFamily_unit] at h

include hu hv in
/-- The contraction has no ray with the colour `c_k`. -/
theorem contraction_noSelectedRay :
    (RawConstellation.ofList [contraction αu αv]).NoSelectedRay (selectCut k) := by
  intro j r
  have hj : j = 0 := by
    have := RawConstellation.ofList_isSome_iff.mp r.isSome
    simp at this
    exact this
  subst hj
  rw [IndexedRay.value_of_binaryStar r rfl]
  by_cases h : r.index.val = 0
  · simp only [h, ite_true]
    exact hu.not_selected
  · simp only [h, ite_false]
    exact hv.not_selected

include hxy hu hv in
/-- **The contraction step, beside any constellation with no ray coloured `c_k`**: the
triple and its contraction, each with `Φ` beside it, have the same entries when every
colour is executed. This is #195's Lemma 3.17 with `Φ′ = Φ`, whose hypotheses H1′ and H2
are needed on the triple alone, with `Ex_{c_k}` of the triple computed above. -/
theorem triple_union_entries {Φ : RawConstellation signature}
    (hΦ : Φ.NoSelectedRay (selectCut k)) (hΦo : Φ.Objective) :
    rayInjectiveExecutionEntries hMGU ((triple k x y αu αv).disjointUnion Φ) selectPerCut =
      rayInjectiveExecutionEntries hMGU
        ((RawConstellation.ofList [contraction αu αv]).disjointUnion Φ) selectPerCut := by
  obtain ⟨e⟩ := triple_execution hxy hu hv hMGU
  rw [selectPerCut_eq_or k]
  rw [← rayInjectiveExecutionEntries_stages_disjointUnion hMGU (triple_objective hu hv) hΦo
    (opClosed_selectOther k) (opClosed_selectCut k) (selectOther_not_selectCut k)
    (triple_renamesSelected hxy hu hv) (triple_normalising hxy hu hv) hΦ]
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
    (e.disjointUnion (RawConstellation.PresentationEquiv.refl Φ))]
  exact rayInjectiveExecutionEntries_reselect hMGU
    (RawConstellation.NoSelectedRay.sameLinks_or
      (RawConstellation.NoSelectedRay.disjointUnion (contraction_noSelectedRay hu hv) hΦ))

end TripleExecution

/-! ## Counting the links at a position -/

section Counting

/-- The sum of `w` over a list. -/
private def total {α : Type} (w : α → Nat) : List α → Nat
  | [] => 0
  | a :: as => w a + total w as

private theorem le_total {α : Type} (w : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    w a ≤ total w l := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      cases h with
      | head => simp only [total]; omega
      | tail _ h => have := ih h; simp only [total]; omega

private theorem total_erase {α : Type} [BEq α] [LawfulBEq α] (w : α → Nat) {l : List α}
    {a : α} (h : a ∈ l) : total w l = w a + total w (l.erase a) := by
  induction l with
  | nil => exact absurd h List.not_mem_nil
  | cons b l ih =>
      rw [List.erase_cons]
      by_cases hb : b = a
      · subst hb
        simp only [beq_self_eq_true, ite_true, total]
      · have hba : (b == a) = false := beq_eq_false_iff_ne.mpr hb
        simp only [hba, Bool.false_eq_true, ite_false, total]
        rw [ih (List.mem_of_ne_of_mem (Ne.symm hb) h)]
        omega

/-- A member and a member of the rest count separately, even if they are equal. -/
private theorem add_le_total_erase {α : Type} [BEq α] [LawfulBEq α] (w : α → Nat) {l : List α}
    {a b : α} (ha : a ∈ l) (hb : b ∈ l.erase a) : w a + w b ≤ total w l := by
  rw [total_erase w ha]
  have := le_total w hb
  omega

/-- The ends of the link `e` at `v`. -/
private def ends (e : Edge n) (v : Fin n) : Nat :=
  (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)

/-- Whether the link `l` concludes at `v`. -/
private def heads (l : BinaryLink n) (v : Fin n) : Nat :=
  if l.principal = v then 1 else 0

private theorem foldl_ends (es : List (Edge n)) (v : Fin n) (k : Nat) :
    es.foldl (fun k e => k + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) k =
      k + total (fun e => ends e v) es := by
  induction es generalizing k with
  | nil => rfl
  | cons e es ih =>
      rw [List.foldl_cons, ih]
      simp only [total, ends]
      omega

private theorem length_filter_heads (ls : List (BinaryLink n)) (v : Fin n) :
    (ls.filter (fun l => l.principal == v)).length = total (fun l => heads l v) ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
      by_cases h : l.principal = v
      · simp [h, total, heads, ih]
        omega
      · simp [h, total, heads, ih]

private theorem introCount_ge (p : ProofStructure n) (v : Fin n) :
    total (fun e => ends e v) p.axioms + total (fun l => heads l v) p.tensors +
      total (fun l => heads l v) p.pars = p.introCount v := by
  unfold ProofStructure.introCount
  rw [foldl_ends, length_filter_heads, length_filter_heads, Nat.zero_add]

private theorem useCount_ge (p : ProofStructure n) (v : Fin n) :
    total (fun e => ends e v) p.cuts ≤ p.useCount v := by
  unfold ProofStructure.useCount
  rw [foldl_ends (p.cuts) v 0, Nat.zero_add]
  omega

private theorem ends_left {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a)) :
    1 ≤ ends e a := by
  rcases h with rfl | rfl <;> simp [ends]

private theorem ends_right {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a)) :
    1 ≤ ends e b := by
  rcases h with rfl | rfl <;> simp [ends]

private theorem ends_eq_zero {e : Edge n} {w : Fin n} (h : ends e w = 0) : e.1 ≠ w ∧ e.2 ≠ w := by
  unfold ends at h
  constructor
  · intro h₁
    simp [h₁] at h
  · intro h₂
    simp [h₂] at h

end Counting

/-! ## An ax/cut redex -/

section Redex

variable {p : ProofStructure n} {x u y v : Fin n}

/-- The link of a list with ends `a` and `b`, in either order, and the list without it. -/
theorem eraseUndirectedEdge_spec {es : List (Edge n)} {a b : Fin n}
    (h : ProofStructure.hasUndirectedEdge es a b = true) :
    ∃ e ∈ es, (e = (a, b) ∨ e = (b, a)) ∧ ProofStructure.eraseUndirectedEdge es a b = es.erase e := by
  unfold ProofStructure.eraseUndirectedEdge
  by_cases hab : (a, b) ∈ es
  · exact ⟨(a, b), hab, Or.inl rfl, by simp [hab]⟩
  · have hba : (b, a) ∈ es := by
      unfold ProofStructure.hasUndirectedEdge at h
      simpa [hab] using h
    exact ⟨(b, a), hba, Or.inr rfl, by simp [hab]⟩

/-- **An ax/cut redex**, as its links are stored: the axioms `e₁ = Ax(x, u)` and
`e₂ = Ax(y, v)` and the cut `e₃ = (x, y)`, each in either orientation, and the lists of
the reduct. -/
structure AxiomCutRedex (p : ProofStructure n) (x u y v : Fin n) where
  e₁ : Edge n
  e₂ : Edge n
  e₃ : Edge n
  mem₁ : e₁ ∈ p.axioms
  mem₂ : e₂ ∈ p.axioms.erase e₁
  mem₃ : e₃ ∈ p.cuts
  or₁ : e₁ = (x, u) ∨ e₁ = (u, x)
  or₂ : e₂ = (y, v) ∨ e₂ = (v, y)
  or₃ : e₃ = (x, y) ∨ e₃ = (y, x)
  axioms_eq : (p.reduceAxiom x u y v).axioms = (p.axioms.erase e₁).erase e₂ ++ [(u, v)]
  cuts_eq : (p.reduceAxiom x u y v).cuts = p.cuts.erase e₃

/-- A cut's ends are live. -/
private theorem cut_live (hwf : p.WellFormed = true) {e : Edge n} (he : e ∈ p.cuts) :
    e.1 ∈ p.live ∧ e.2 ∈ p.live :=
  let h := ((ProofStructure.wellFormed_iff p).mp hwf).2.2.2.1 e he
  ⟨h.1, h.2.1⟩

/-- Def 4.1's counts at a live position. -/
private theorem counts (hwf : p.WellFormed = true) {w : Fin n} (hw : w ∈ p.live) :
    p.introCount w = 1 ∧ p.useCount w ≤ 1 :=
  ((ProofStructure.wellFormed_iff p).mp hwf).2.2.2.2 w hw

/-- **The two ends of a cut differ** in a well-formed structure. -/
theorem cut_ends_ne (hwf : p.WellFormed = true) {e : Edge n} (he : e ∈ p.cuts) : e.1 ≠ e.2 := by
  intro h
  have hl := (cut_live hwf he).1
  have hu := (counts hwf hl).2
  have h₁ := le_total (fun e' => ends e' e.1) he
  have h₂ := useCount_ge p e.1
  have h₃ : ends e e.1 = 2 := by
    simp [ends, h]
  omega

/-- **The redex exists**, given the step's hypotheses. -/
theorem AxiomCutRedex.exists (hwf : p.WellFormed = true)
    (hLeft : ProofStructure.hasUndirectedEdge p.axioms x u = true)
    (hRight : ProofStructure.hasUndirectedEdge p.axioms y v = true)
    (hCut : ProofStructure.hasUndirectedEdge p.cuts x y = true) (hCircle : u ≠ y) :
    Nonempty (AxiomCutRedex p x u y v) := by
  obtain ⟨e₃, h₃, ho₃, hc₃⟩ := eraseUndirectedEdge_spec hCut
  have hxy : x ≠ y := by
    have := cut_ends_ne hwf h₃
    rcases ho₃ with rfl | rfl
    · exact this
    · exact Ne.symm this
  obtain ⟨e₁, h₁, ho₁, hc₁⟩ := eraseUndirectedEdge_spec hLeft
  obtain ⟨e₂', h₂', ho₂', -⟩ := eraseUndirectedEdge_spec hRight
  have hne : e₂' ≠ e₁ := by
    rintro rfl
    rcases ho₂' with rfl | rfl <;> rcases ho₁ with h | h <;> injection h <;> simp_all
  have hRight' : ProofStructure.hasUndirectedEdge (p.axioms.erase e₁) y v = true := by
    unfold ProofStructure.hasUndirectedEdge
    rcases ho₂' with rfl | rfl
    · simp [(List.mem_erase_of_ne hne).mpr h₂']
    · simp [(List.mem_erase_of_ne hne).mpr h₂']
  obtain ⟨e₂, h₂, ho₂, hc₂⟩ := eraseUndirectedEdge_spec hRight'
  refine ⟨⟨e₁, e₂, e₃, h₁, h₂, h₃, ho₁, ho₂, ho₃, ?_, hc₃⟩⟩
  show ProofStructure.eraseUndirectedEdge (ProofStructure.eraseUndirectedEdge p.axioms x u) y v ++
    [(u, v)] = _
  rw [hc₁, hc₂]

namespace AxiomCutRedex

variable (hwf : p.WellFormed = true) (r : AxiomCutRedex p x u y v)

include hwf r in
theorem x_live : x ∈ p.live := by
  have h := cut_live hwf r.mem₃
  rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at h
  · exact h.1
  · exact h.2

include hwf r in
theorem y_live : y ∈ p.live := by
  have h := cut_live hwf r.mem₃
  rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at h
  · exact h.2
  · exact h.1

include hwf r in
/-- **The cut's ends differ.** -/
theorem x_ne_y : x ≠ y := by
  have := cut_ends_ne hwf r.mem₃
  rcases r.or₃ with h | h <;> rw [h] at this
  · exact this
  · exact Ne.symm this

include hwf r in
private theorem axioms_x : total (fun e => ends e x) p.axioms ≤ 1 := by
  have h := introCount_ge p x
  have := (counts hwf (r.x_live hwf)).1
  omega

include hwf r in
private theorem axioms_y : total (fun e => ends e y) p.axioms ≤ 1 := by
  have h := introCount_ge p y
  have := (counts hwf (r.y_live hwf)).1
  omega

include hwf r in
/-- **No other axiom has `x` as an end.** -/
theorem not_x_of_mem {e : Edge n} (he : e ∈ p.axioms.erase r.e₁) : e.1 ≠ x ∧ e.2 ≠ x := by
  have h₁ := add_le_total_erase (fun e => ends e x) r.mem₁ he
  have h₂ := ends_left r.or₁
  have h₃ := r.axioms_x hwf
  exact ends_eq_zero (by omega)

include hwf r in
/-- **No axiom but the two of the redex has `y` as an end.** -/
theorem not_y_of_mem {e : Edge n} (he : e ∈ (p.axioms.erase r.e₁).erase r.e₂) :
    e.1 ≠ y ∧ e.2 ≠ y := by
  have h₀ := total_erase (fun e => ends e y) r.mem₁
  have h₁ := add_le_total_erase (fun e => ends e y) r.mem₂ he
  have h₂ := ends_left r.or₂
  have h₃ := r.axioms_y hwf
  exact ends_eq_zero (by omega)

include hwf r in
/-- **The other axioms avoid both ends of the cut.** -/
theorem not_xy_of_mem {e : Edge n} (he : e ∈ (p.axioms.erase r.e₁).erase r.e₂) :
    e.1 ≠ x ∧ e.2 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ y :=
  have hx := r.not_x_of_mem hwf (List.mem_of_mem_erase he)
  have hy := r.not_y_of_mem hwf he
  ⟨hx.1, hx.2, hy.1, hy.2⟩

include hwf r in
/-- `u` is neither end of the cut. -/
theorem u_ne_x : u ≠ x := by
  rintro rfl
  have h₂ : ends r.e₁ u = 2 := by rcases r.or₁ with h | h <;> rw [h] <;> simp [ends]
  have h₁ := le_total (fun e => ends e u) r.mem₁
  have h₃ := r.axioms_x hwf
  omega

include hwf r in
theorem v_ne_x : v ≠ x := by
  rintro rfl
  have h₁ := add_le_total_erase (fun e => ends e v) r.mem₁ r.mem₂
  have h₂ := ends_left r.or₁
  have h₃ := ends_right r.or₂
  have h₄ := r.axioms_x hwf
  omega

include hwf r in
theorem v_ne_y : v ≠ y := by
  rintro rfl
  have h₂ : ends r.e₂ v = 2 := by rcases r.or₂ with h | h <;> rw [h] <;> simp [ends]
  have h₁ := le_total (fun e => ends e v) (List.mem_of_mem_erase r.mem₂)
  have h₃ := r.axioms_y hwf
  omega

include hwf r in
/-- **No other cut has an end of this one.** -/
theorem cut_not_xy {e : Edge n} (he : e ∈ p.cuts.erase r.e₃) :
    e.1 ≠ x ∧ e.2 ≠ x ∧ e.1 ≠ y ∧ e.2 ≠ y := by
  have hx₁ := add_le_total_erase (fun e => ends e x) r.mem₃ he
  have hx₂ := ends_left r.or₃
  have hx₃ := useCount_ge p x
  have hx₄ := (counts hwf (r.x_live hwf)).2
  have hy₁ := add_le_total_erase (fun e => ends e y) r.mem₃ he
  have hy₂ := ends_right r.or₃
  have hy₃ := useCount_ge p y
  have hy₄ := (counts hwf (r.y_live hwf)).2
  have hx := ends_eq_zero (e := e) (w := x) (by omega)
  have hy := ends_eq_zero (e := e) (w := y) (by omega)
  exact ⟨hx.1, hx.2, hy.1, hy.2⟩

include hwf r in
/-- **No tensor or par link concludes at an end of the cut**: both are atoms. -/
theorem not_principal {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) :
    l.principal ≠ x ∧ l.principal ≠ y := by
  have key : ∀ w, w ∈ p.live → 1 ≤ total (fun e => ends e w) p.axioms → l.principal ≠ w := by
    intro w hw ha hpw
    have h := introCount_ge p w
    have hc := (counts hwf hw).1
    rcases List.mem_append.mp hl with ht | hp'
    · have := le_total (fun l => heads l w) ht
      have hh : heads l w = 1 := by simp [heads, hpw]
      omega
    · have := le_total (fun l => heads l w) hp'
      have hh : heads l w = 1 := by simp [heads, hpw]
      omega
  refine ⟨key x (r.x_live hwf) ?_, key y (r.y_live hwf) ?_⟩
  · exact Nat.le_trans (ends_left r.or₁) (le_total (fun e => ends e x) r.mem₁)
  · exact Nat.le_trans (ends_left r.or₂)
      (le_total (fun e => ends e y) (List.mem_of_mem_erase r.mem₂))

end AxiomCutRedex

end Redex

/-! ## Addresses and colours around a redex -/

section Addresses

/-- An element without the property, erased, leaves the first with it alone. -/
theorem List.find?_erase_of_false {α : Type} [BEq α] [LawfulBEq α] {P : α → Bool} {a : α}
    (ha : P a = false) : ∀ l : List α, (l.erase a).find? P = l.find? P
  | [] => rfl
  | b :: l => by
      rw [List.erase_cons]
      by_cases hb : b = a
      · subst hb
        simp [ha]
      · have hba : (b == a) = false := beq_eq_false_iff_ne.mpr hb
        simp only [hba, Bool.false_eq_true, ite_false, List.find?_cons]
        rw [List.find?_erase_of_false ha l]

variable {p : ProofStructure n}

/-- The parent of a position is the conclusion of a tensor or par link. -/
theorem parent?_principal {z w : Fin n} {b : Branch} (h : p.parent? z = some (w, b)) :
    ∃ l ∈ p.tensors ++ p.pars, l.principal = w := by
  unfold ProofStructure.parent? at h
  cases hf : (p.tensors ++ p.pars).find? (fun l => l.left == z || l.right == z) with
  | none => simp [hf] at h
  | some l =>
      simp only [hf, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨l, List.mem_of_find?_eq_some hf, h.1⟩

/-- **A climb ends where it starts, or at the conclusion of a tensor or par link.** -/
theorem climb_root : ∀ (fuel : Nat) (a : Fin n) (path : List Branch) {w : Fin n}
    {π : List Branch}, p.climb fuel a path = some (w, π) →
      w = a ∨ ∃ l ∈ p.tensors ++ p.pars, l.principal = w
  | 0, a, path, w, π, h => by
      unfold ProofStructure.climb at h
      cases hp : p.parent? a with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          exact .inl h.1.symm
      | some _ => simp [hp] at h
  | fuel + 1, a, path, w, π, h => by
      unfold ProofStructure.climb at h
      cases hp : p.parent? a with
      | none =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
          exact .inl h.1.symm
      | some wb =>
          obtain ⟨w', b⟩ := wb
          simp only [hp] at h
          rcases climb_root fuel w' (b :: path) h with h' | h'
          · exact .inr (h' ▸ parent?_principal hp)
          · exact .inr h'

/-- **The address of an atom is at the atom itself, or at the conclusion of a tensor or
par link.** -/
theorem address?_root {a w : Fin n} {π : List Branch} (h : p.address? a = some (w, π)) :
    w = a ∨ ∃ l ∈ p.tensors ++ p.pars, l.principal = w := by
  unfold ProofStructure.address? at h
  by_cases ha : p.IsAtom a = true
  · simp only [ha, ite_true] at h
    exact climb_root n a [] h
  · simp [ha] at h

/-- At a position with no parent, the climb stops at once. -/
theorem climb_of_parent?_none {a : Fin n} (h : p.parent? a = none) (fuel : Nat)
    (path : List Branch) : p.climb fuel a path = some (a, path) := by
  cases fuel <;> simp [ProofStructure.climb, h]

variable {x u y v : Fin n}

/-- **The reduct climbs as the structure does**: the ax/cut step keeps the tensor and par
links. -/
theorem climb_reduceAxiom (fuel : Nat) (a : Fin n) (path : List Branch) :
    (p.reduceAxiom x u y v).climb fuel a path = p.climb fuel a path := by
  induction fuel generalizing a path with
  | zero => rfl
  | succ fuel ih =>
      show (match (p.reduceAxiom x u y v).parent? a with
        | none => some (a, path)
        | some (w, b) => (p.reduceAxiom x u y v).climb fuel w (b :: path)) =
        (match p.parent? a with
        | none => some (a, path)
        | some (w, b) => p.climb fuel w (b :: path))
      cases h : p.parent? a with
      | none =>
          have h' : (p.reduceAxiom x u y v).parent? a = none := h
          rw [h']
      | some wb =>
          obtain ⟨w, b⟩ := wb
          have h' : (p.reduceAxiom x u y v).parent? a = some (w, b) := h
          rw [h']
          exact ih w (b :: path)

/-- **An atom of both has the same address in the reduct.** -/
theorem address?_reduceAxiom {a : Fin n} (hq : (p.reduceAxiom x u y v).IsAtom a = true)
    (hp : p.IsAtom a = true) : (p.reduceAxiom x u y v).address? a = p.address? a := by
  unfold ProofStructure.address?
  simp only [hq, hp, ite_true]
  exact climb_reduceAxiom n a []

/-- **The colour `c_k` at a position comes from a cut keyed by `k` at that position.** -/
theorem colourAt_eq_cutColour {w : Fin n} {k : Nat} (h : p.colourAt w = cutColour k) :
    ∃ e ∈ p.cuts, (e.1 = w ∨ e.2 = w) ∧ e.1.val = k := by
  unfold ProofStructure.colourAt at h
  cases hf : p.cuts.find? (fun e => e.1 == w || e.2 == w) with
  | none =>
      simp only [hf] at h
      change 0 = 7 + 4 * k at h
      omega
  | some e =>
      simp only [hf] at h
      exact ⟨e, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, cutColour_inj h⟩

namespace AxiomCutRedex

variable (hwf : p.WellFormed = true) (r : AxiomCutRedex p x u y v)

/-- The key of the redex's cut, its first stored end. -/
def key : Nat := r.e₃.1.val

include hwf r in
/-- **The cut's ends are atoms**, at their own addresses. -/
theorem address?_x : p.address? x = some (x, []) := by
  have hpx : p.parent? x = none := ProofStructure.parent?_eq_none_of_mem_cuts hwf r.mem₃
    (by rcases r.or₃ with h | h <;> rw [h] <;> simp)
  have hat : p.IsAtom x = true := by
    unfold ProofStructure.IsAtom
    exact List.any_eq_true.mpr ⟨r.e₁, r.mem₁, by rcases r.or₁ with h | h <;> rw [h] <;> simp⟩
  unfold ProofStructure.address?
  simp only [hat, ite_true]
  exact climb_of_parent?_none hpx n []

include hwf r in
theorem address?_y : p.address? y = some (y, []) := by
  have hpy : p.parent? y = none := ProofStructure.parent?_eq_none_of_mem_cuts hwf r.mem₃
    (by rcases r.or₃ with h | h <;> rw [h] <;> simp)
  have hat : p.IsAtom y = true := by
    unfold ProofStructure.IsAtom
    exact List.any_eq_true.mpr ⟨r.e₂, List.mem_of_mem_erase r.mem₂,
      by rcases r.or₂ with h | h <;> rw [h] <;> simp⟩
  unfold ProofStructure.address?
  simp only [hat, ite_true]
  exact climb_of_parent?_none hpy n []

include hwf r in
/-- **An atom other than the cut's ends has its address elsewhere**: only the atom itself
or a tensor or par conclusion can carry it, and the cut's ends are neither. -/
theorem root_ne {a w : Fin n} {π : List Branch} (h : p.address? a = some (w, π)) (hx : a ≠ x)
    (hy : a ≠ y) : w ≠ x ∧ w ≠ y := by
  rcases address?_root h with rfl | ⟨l, hl, hlw⟩
  · exact ⟨hx, hy⟩
  · rw [← hlw]
    exact r.not_principal hwf hl

include hwf r in
/-- **The cut's ends take its colour.** -/
theorem colourAt_x : p.colourAt x = cutColour r.key := by
  have h := ProofStructure.colourAt_of_mem_cuts hwf r.mem₃
  show p.colourAt x = cutColour r.e₃.1.val
  rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at h ⊢
  · exact h.1
  · exact h.2

include hwf r in
theorem colourAt_y : p.colourAt y = cutColour r.key := by
  have h := ProofStructure.colourAt_of_mem_cuts hwf r.mem₃
  show p.colourAt y = cutColour r.e₃.1.val
  rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at h ⊢
  · exact h.2
  · exact h.1

include hwf r in
/-- **No other position has the cut's colour.** -/
theorem colourAt_ne {w : Fin n} (hx : w ≠ x) (hy : w ≠ y) : p.colourAt w ≠ cutColour r.key := by
  intro h
  obtain ⟨e, he, hw, hk⟩ := colourAt_eq_cutColour h
  have hek : e.1 = r.e₃.1 := Fin.ext hk
  by_cases heq : e = r.e₃
  · subst heq
    rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at hw <;> rcases hw with hw | hw <;> simp_all
  · have hne := r.cut_not_xy hwf ((List.mem_erase_of_ne heq).mpr he)
    rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at hek <;> simp_all

include r in
/-- **Away from the cut's ends, the reduct's colours are the structure's.** -/
theorem colourAt_reduceAxiom {w : Fin n} (hx : w ≠ x) (hy : w ≠ y) :
    (p.reduceAxiom x u y v).colourAt w = p.colourAt w := by
  have hf : (r.e₃.1 == w || r.e₃.2 == w) = false := by
    rcases r.or₃ with h₃ | h₃ <;> rw [h₃] <;> simp [Ne.symm hx, Ne.symm hy]
  unfold ProofStructure.colourAt
  rw [r.cuts_eq, List.find?_erase_of_false (P := fun e : Edge n => e.1 == w || e.2 == w)
    (a := r.e₃) hf]

end AxiomCutRedex

end Addresses

/-! ## Stars -/

section Stars

/-- The two positions of a binary star, swapped. -/
def swapTwo : IndexBijection (Fin 2) (Fin 2) where
  forward i := ⟨1 - i.val, by omega⟩
  backward i := ⟨1 - i.val, by omega⟩
  leftInv i := Fin.ext (by show 1 - (1 - i.val) = i.val; omega)
  rightInv i := Fin.ext (by show 1 - (1 - i.val) = i.val; omega)

/-- A binary star with its two rays swapped is a variant of it. -/
def binaryStarSwap (a b : Term signature) : (binaryStar a b).VariantMap (binaryStar b a) where
  rays := swapTwo
  permutation := VariablePermutation.identity
  maps i := by
    rw [show VariablePermutation.identity.forward = id from rfl, Term.rename_id]
    change (if i.val = 0 then a else b) = (if 1 - i.val = 0 then b else a)
    have : i.val < 2 := i.isLt
    by_cases h : i.val = 0
    · simp [h]
    · have h' : 1 - i.val = 0 := by omega
      simp [h, h']

/-- One star and a variant of it, as constellations. -/
noncomputable def ofListSingle {a a' : RawStar signature} (f : a.VariantMap a') :
    (RawConstellation.ofList [a]).PresentationEquiv (RawConstellation.ofList [a']) where
  occurrence :=
    { forward := fun o => ⟨o.val, RawConstellation.ofList_isSome_iff.mpr
        (by simpa using RawConstellation.ofList_isSome_iff.mp o.property)⟩
      backward := fun o => ⟨o.val, RawConstellation.ofList_isSome_iff.mpr
        (by simpa using RawConstellation.ofList_isSome_iff.mp o.property)⟩
      leftInv := fun _ => rfl
      rightInv := fun _ => rfl }
  star o := (RawStar.VariantMap.ofEq ((RawConstellation.ofList_starAt o).trans
    (List.getElem_singleton _))).trans (f.trans (RawStar.VariantMap.ofEq
      ((RawConstellation.ofList_starAt _).trans (List.getElem_singleton _)).symm))

/-- Three stars and variants of them, as constellations. -/
noncomputable def ofListThree {a b c a' b' c' : RawStar signature} (fa : a.VariantMap a')
    (fb : b.VariantMap b') (fc : c.VariantMap c') :
    (RawConstellation.ofList [a, b, c]).PresentationEquiv (RawConstellation.ofList [a', b', c']) :=
  (RawConstellation.ofListAppend [a] [b, c]).trans
    (((ofListSingle fa).disjointUnion ((RawConstellation.ofListAppend [b] [c]).trans
      (((ofListSingle fb).disjointUnion (ofListSingle fc)).trans
        (RawConstellation.ofListAppend [b'] [c']).symm))).trans
      (RawConstellation.ofListAppend [a'] [b', c']).symm)

/-- A star whose rays are objective and lack the colour `c_k`. -/
def CleanStar (k : Nat) (s : RawStar signature) : Prop :=
  ∀ j, ObjectiveRay (s.2 j) ∧ ¬ HasSelectedColour (selectCut k) (s.2 j)

theorem cleanStar_binary {k : Nat} {a b : Term signature}
    (ha : ObjectiveRay a ∧ ¬ HasSelectedColour (selectCut k) a)
    (hb : ObjectiveRay b ∧ ¬ HasSelectedColour (selectCut k) b) : CleanStar k (binaryStar a b) := by
  intro j
  change ObjectiveRay (if j.val = 0 then a else b) ∧
    ¬ HasSelectedColour (selectCut k) (if j.val = 0 then a else b)
  by_cases h : j.val = 0
  · simp only [h, ite_true]
    exact ha
  · simp only [h, ite_false]
    exact hb

/-- **A list of clean stars gives an objective constellation with no ray coloured
`c_k`.** -/
theorem ofList_clean {k : Nat} {L : List (RawStar signature)} (h : ∀ s ∈ L, CleanStar k s) :
    (RawConstellation.ofList L).Objective ∧ (RawConstellation.ofList L).NoSelectedRay (selectCut k) :=
  ⟨fun r => (h _ (List.mem_of_getElem? r.found) r.index).1,
    fun r => (h _ (List.mem_of_getElem? r.found) r.index).2⟩

/-- A ray `±f.p_w(t)`, with `t` plain and `f ≠ c_k`, is clean. -/
theorem clean_colouredBy {k f : Nat} {hf : signature.colourable f} {b : Bool} {w : Fin n}
    {t : Term signature} (ht : PlainTerm t) (hfk : f ≠ cutColour k) :
    ObjectiveRay (colouredBy f hf b (located w t)) ∧
      ¬ HasSelectedColour (selectCut k) (colouredBy f hf b (located w t)) :=
  ⟨objectiveRay_colouredBy (plainTerm_located w ht),
    fun h => hfk ((hasSelectedColour_colouredBy (plainTerm_located w ht)).mp h)⟩

/-- `mapM` with functions that agree on the list. -/
theorem List.mapM_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ a ∈ l, g a = f a) → l.mapM g = l.mapM f
  | [], _ => rfl
  | a :: l, h => by
      rw [List.mapM_cons, List.mapM_cons, h a List.mem_cons_self,
        List.mapM_congr_mem (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- What `mapM` returns in `Option` holds a value of every member. -/
theorem List.mapM_some_of_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → ∀ {a : α}, a ∈ l → ∃ b, f a = some b
  | [], _, _, _, ha => absurd ha List.not_mem_nil
  | a₀ :: l, M, h, a, ha => by
      obtain ⟨b, bs, hb, hbs, -⟩ := SourceStellar.List.mapM_cons_eq_some.mp h
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact ⟨b, hb⟩
      · exact List.mapM_some_of_mem hbs ha'

/-- And every value it returns comes from a member. -/
theorem List.mem_of_mapM_some {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {M : List β}, l.mapM f = some M → ∀ {b : β}, b ∈ M → ∃ a ∈ l, f a = some b
  | [], M, h, b, hb => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      exact absurd hb List.not_mem_nil
  | a₀ :: l, M, h, b, hb => by
      obtain ⟨b₀, bs, hb₀, hbs, rfl⟩ := SourceStellar.List.mapM_cons_eq_some.mp h
      rcases List.mem_cons.mp hb with rfl | hb'
      · exact ⟨a₀, List.mem_cons_self, hb₀⟩
      · obtain ⟨a, ha, hfa⟩ := List.mem_of_mapM_some hbs hb'
        exact ⟨a, List.mem_cons_of_mem _ ha, hfa⟩

variable {p : ProofStructure n}

/-- **The computational content coloured per cut**, as the union of its axioms' and cuts'
stars. -/
theorem perCutContent?_eq {P : RawConstellation signature} (h : p.perCutContent? = some P) :
    ∃ V, p.axioms.mapM p.perCutAxiomStar? = some V ∧
      P = (RawConstellation.ofList V).disjointUnion
        (RawConstellation.ofList (p.cuts.map ProofStructure.perCutCutStar)) := by
  unfold ProofStructure.perCutContent? ProofStructure.perCutVehicle? at h
  obtain ⟨Φ, hΦ, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨V, hV, rfl⟩ := Option.map_eq_some_iff.mp hΦ
  exact ⟨V, hV, rfl⟩

/-- An axiom's star coloured per cut, when both its ends have addresses. -/
theorem perCutAxiomStar?_eq_some {e : Edge n} {s : RawStar signature}
    (h : p.perCutAxiomStar? e = some s) :
    ∃ c₁ π₁ c₂ π₂, p.address? e.1 = some (c₁, π₁) ∧ p.address? e.2 = some (c₂, π₂) ∧
      s = binaryStar (p.perCutRay true c₁ (pathTerm π₁)) (p.perCutRay true c₂ (pathTerm π₂)) := by
  cases h₁ : p.address? e.1 with
  | none => simp [ProofStructure.perCutAxiomStar?, h₁] at h
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none => simp [ProofStructure.perCutAxiomStar?, h₁, h₂] at h
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          refine ⟨c₁, π₁, c₂, π₂, rfl, rfl, ?_⟩
          simp only [ProofStructure.perCutAxiomStar?, h₁, h₂] at h
          exact (Option.some.inj h).symm

/-- An axiom's star coloured per cut, from its ends' addresses. -/
theorem perCutAxiomStar?_of_address {e : Edge n} {c₁ c₂ : Fin n} {π₁ π₂ : List Branch}
    (h₁ : p.address? e.1 = some (c₁, π₁)) (h₂ : p.address? e.2 = some (c₂, π₂)) :
    p.perCutAxiomStar? e =
      some (binaryStar (p.perCutRay true c₁ (pathTerm π₁)) (p.perCutRay true c₂ (pathTerm π₂))) := by
  simp [ProofStructure.perCutAxiomStar?, h₁, h₂]

end Stars

/-! ## The stars of a redex -/

section RedexStars

variable {p : ProofStructure n} {x u y v : Fin n}

/-- Two structures' stars of an axiom agree when its ends have the same addresses and their
conclusions the same colours. -/
theorem perCutAxiomStar?_congr {q : ProofStructure n} {e : Edge n}
    (h₁ : q.address? e.1 = p.address? e.1) (h₂ : q.address? e.2 = p.address? e.2)
    (hc₁ : ∀ c π, p.address? e.1 = some (c, π) → q.colourAt c = p.colourAt c)
    (hc₂ : ∀ c π, p.address? e.2 = some (c, π) → q.colourAt c = p.colourAt c) :
    q.perCutAxiomStar? e = p.perCutAxiomStar? e := by
  cases ha : p.address? e.1 with
  | none =>
      rw [ha] at h₁
      simp [ProofStructure.perCutAxiomStar?, h₁, ha]
  | some cπ₁ =>
      cases hb : p.address? e.2 with
      | none =>
          rw [hb] at h₂
          simp [ProofStructure.perCutAxiomStar?, h₂, hb]
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          rw [ha] at h₁
          rw [hb] at h₂
          rw [perCutAxiomStar?_of_address h₁ h₂, perCutAxiomStar?_of_address ha hb]
          unfold ProofStructure.perCutRay
          rw [colouredBy_congr (hc₁ c₁ π₁ ha), colouredBy_congr (hc₂ c₂ π₂ hb)]

namespace AxiomCutRedex

variable (hwf : p.WellFormed = true) (r : AxiomCutRedex p x u y v)

/-- The axioms, the redex's two first. -/
theorem axioms_perm : p.axioms.Perm (r.e₁ :: r.e₂ :: (p.axioms.erase r.e₁).erase r.e₂) :=
  (List.perm_cons_erase r.mem₁).trans (List.Perm.cons r.e₁ (List.perm_cons_erase r.mem₂))

include r in
/-- The ends of the redex's axioms are atoms. -/
theorem isAtom_u : p.IsAtom u = true := by
  unfold ProofStructure.IsAtom
  exact List.any_eq_true.mpr ⟨r.e₁, r.mem₁, by rcases r.or₁ with h | h <;> rw [h] <;> simp⟩

include r in
theorem isAtom_v : p.IsAtom v = true := by
  unfold ProofStructure.IsAtom
  exact List.any_eq_true.mpr ⟨r.e₂, List.mem_of_mem_erase r.mem₂,
    by rcases r.or₂ with h | h <;> rw [h] <;> simp⟩

/-- An end of an axiom of a structure is an atom of it. -/
theorem isAtom_of_mem {q : ProofStructure n} {e : Edge n} (he : e ∈ q.axioms) :
    q.IsAtom e.1 = true ∧ q.IsAtom e.2 = true := by
  unfold ProofStructure.IsAtom
  exact ⟨List.any_eq_true.mpr ⟨e, he, by simp⟩, List.any_eq_true.mpr ⟨e, he, by simp⟩⟩

include r in
/-- The new axiom is an axiom of the reduct. -/
theorem mem_new : (u, v) ∈ (p.reduceAxiom x u y v).axioms := by
  rw [r.axioms_eq]
  exact List.mem_append_right _ List.mem_cons_self

theorem mem_rest {e : Edge n} (he : e ∈ (p.axioms.erase r.e₁).erase r.e₂) :
    e ∈ (p.reduceAxiom x u y v).axioms := by
  rw [r.axioms_eq]
  exact List.mem_append_left _ he

include r in
/-- **The ends of the redex's axioms have addresses**, when the content is constructed. -/
theorem exists_address_u {V : List (RawStar signature)}
    (hV : p.axioms.mapM p.perCutAxiomStar? = some V) : ∃ w π, p.address? u = some (w, π) := by
  obtain ⟨s, hs⟩ := List.mapM_some_of_mem hV r.mem₁
  obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, -⟩ := perCutAxiomStar?_eq_some hs
  rcases r.or₁ with h | h <;> rw [h] at h₁ h₂
  · exact ⟨c₂, π₂, h₂⟩
  · exact ⟨c₁, π₁, h₁⟩

include r in
theorem exists_address_v {V : List (RawStar signature)}
    (hV : p.axioms.mapM p.perCutAxiomStar? = some V) : ∃ w π, p.address? v = some (w, π) := by
  obtain ⟨s, hs⟩ := List.mapM_some_of_mem hV (List.mem_of_mem_erase r.mem₂)
  obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, -⟩ := perCutAxiomStar?_eq_some hs
  rcases r.or₂ with h | h <;> rw [h] at h₁ h₂
  · exact ⟨c₂, π₂, h₂⟩
  · exact ⟨c₁, π₁, h₁⟩

include hwf in
/-- **The rays of `u` and `v` lie outside the cut.** -/
theorem outerRay_of_address {a w : Fin n} {π : List Branch} (h : p.address? a = some (w, π))
    (hx : a ≠ x) (hy : a ≠ y) : OuterRay r.key (p.perCutRay true w (pathTerm π)) :=
  have hw := r.root_ne hwf h hx hy
  ⟨objectiveRay_colouredBy (plainTerm_located w (plainTerm_pathTerm π)),
    fun hs => r.colourAt_ne hwf hw.1 hw.2
      ((hasSelectedColour_colouredBy (plainTerm_located w (plainTerm_pathTerm π))).mp hs),
    (oneVariable_colouredBy w π).1, (oneVariable_colouredBy w π).2⟩

include hwf in
/-- The ray of the cut's end `x` in its axiom's star is `+c_k.p_x(X)`. -/
theorem perCutRay_x : p.perCutRay true x (pathTerm []) = cutRay r.key true x := by
  unfold ProofStructure.perCutRay cutRay
  rw [colouredBy_congr (r.colourAt_x hwf)]
  rfl

include hwf in
theorem perCutRay_y : p.perCutRay true y (pathTerm []) = cutRay r.key true y := by
  unfold ProofStructure.perCutRay cutRay
  rw [colouredBy_congr (r.colourAt_y hwf)]
  rfl

include hwf in
/-- **The first axiom's star is the triple's first star**, up to the order of its rays. -/
theorem star_e₁ {wu : Fin n} {πu : List Branch} {αv : Term signature}
    (hu : p.address? u = some (wu, πu)) :
    ∃ s, p.perCutAxiomStar? r.e₁ = some s ∧
      Nonempty (s.VariantMap (tripleStar r.key x y (p.perCutRay true wu (pathTerm πu)) αv 0)) := by
  rcases r.or₁ with h | h <;> rw [h]
  · refine ⟨_, perCutAxiomStar?_of_address (r.address?_x hwf) hu, ⟨?_⟩⟩
    rw [r.perCutRay_x hwf]
    exact binaryStarSwap _ _
  · refine ⟨_, perCutAxiomStar?_of_address hu (r.address?_x hwf), ⟨?_⟩⟩
    rw [r.perCutRay_x hwf]
    exact RawStar.VariantMap.refl _

include hwf in
/-- **The second axiom's star is the triple's last star**, up to the order of its rays. -/
theorem star_e₂ {wv : Fin n} {πv : List Branch} {αu : Term signature}
    (hv : p.address? v = some (wv, πv)) :
    ∃ s, p.perCutAxiomStar? r.e₂ = some s ∧
      Nonempty (s.VariantMap (tripleStar r.key x y αu (p.perCutRay true wv (pathTerm πv)) 2)) := by
  rcases r.or₂ with h | h <;> rw [h]
  · refine ⟨_, perCutAxiomStar?_of_address (r.address?_y hwf) hv, ⟨?_⟩⟩
    rw [r.perCutRay_y hwf]
    exact RawStar.VariantMap.refl _
  · refine ⟨_, perCutAxiomStar?_of_address hv (r.address?_y hwf), ⟨?_⟩⟩
    rw [r.perCutRay_y hwf]
    exact binaryStarSwap _ _

/-- **The cut's star is the triple's middle star**, up to the order of its rays. -/
theorem star_e₃ {αu αv : Term signature} : Nonempty ((ProofStructure.perCutCutStar r.e₃).VariantMap
    (tripleStar r.key x y αu αv 1)) := by
  show Nonempty ((ProofStructure.perCutCutStar r.e₃).VariantMap
    (tripleStar r.e₃.1.val x y αu αv 1))
  rcases r.or₃ with h | h <;> rw [h]
  · exact ⟨RawStar.VariantMap.refl _⟩
  · exact ⟨binaryStarSwap _ _⟩

include hwf in
/-- **The other axioms' stars are the same in the reduct**: their ends' addresses and
their conclusions' colours do not change. -/
theorem star_rest {e : Edge n} (he : e ∈ (p.axioms.erase r.e₁).erase r.e₂) :
    (p.reduceAxiom x u y v).perCutAxiomStar? e = p.perCutAxiomStar? e := by
  have hne := r.not_xy_of_mem hwf he
  have hq := isAtom_of_mem (r.mem_rest he)
  have hp := isAtom_of_mem (List.mem_of_mem_erase (List.mem_of_mem_erase he))
  refine perCutAxiomStar?_congr (address?_reduceAxiom hq.1 hp.1) (address?_reduceAxiom hq.2 hp.2)
    (fun c π h => ?_) (fun c π h => ?_)
  · have hc := r.root_ne hwf h hne.1 hne.2.2.1
    exact r.colourAt_reduceAxiom hc.1 hc.2
  · have hc := r.root_ne hwf h hne.2.1 hne.2.2.2
    exact r.colourAt_reduceAxiom hc.1 hc.2

include hwf r in
/-- **The new axiom's star in the reduct is the contraction** `[α_u, α_v]`. -/
theorem star_new (hCircle : u ≠ y) {wu wv : Fin n} {πu πv : List Branch}
    (hu : p.address? u = some (wu, πu)) (hv : p.address? v = some (wv, πv)) :
    (p.reduceAxiom x u y v).perCutAxiomStar? (u, v) = some (contraction
      (p.perCutRay true wu (pathTerm πu)) (p.perCutRay true wv (pathTerm πv))) := by
  have hq := isAtom_of_mem r.mem_new
  have hu' : (p.reduceAxiom x u y v).address? u = some (wu, πu) :=
    (address?_reduceAxiom hq.1 r.isAtom_u).trans hu
  have hv' : (p.reduceAxiom x u y v).address? v = some (wv, πv) :=
    (address?_reduceAxiom hq.2 r.isAtom_v).trans hv
  rw [perCutAxiomStar?_of_address hu' hv']
  have hcu := r.root_ne hwf hu (r.u_ne_x hwf) hCircle
  have hcv := r.root_ne hwf hv (r.v_ne_x hwf) (r.v_ne_y hwf)
  unfold ProofStructure.perCutRay contraction
  rw [colouredBy_congr (r.colourAt_reduceAxiom hcu.1 hcu.2),
    colouredBy_congr (r.colourAt_reduceAxiom hcv.1 hcv.2)]

include hwf in
/-- **The other stars are clean**: their rays are objective and lack the cut's colour. -/
theorem clean_rest {W : List (RawStar signature)}
    (hW : ((p.axioms.erase r.e₁).erase r.e₂).mapM p.perCutAxiomStar? = some W) :
    ∀ s ∈ W ++ (p.cuts.erase r.e₃).map ProofStructure.perCutCutStar, CleanStar r.key s := by
  intro s hs
  rcases List.mem_append.mp hs with hs | hs
  · obtain ⟨e, he, hfe⟩ := List.mem_of_mapM_some hW hs
    obtain ⟨c₁, π₁, c₂, π₂, h₁, h₂, rfl⟩ := perCutAxiomStar?_eq_some hfe
    have hne := r.not_xy_of_mem hwf he
    have hc₁ := r.root_ne hwf h₁ hne.1 hne.2.2.1
    have hc₂ := r.root_ne hwf h₂ hne.2.1 hne.2.2.2
    exact cleanStar_binary (clean_colouredBy (plainTerm_pathTerm π₁) (r.colourAt_ne hwf hc₁.1 hc₁.2))
      (clean_colouredBy (plainTerm_pathTerm π₂) (r.colourAt_ne hwf hc₂.1 hc₂.2))
  · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hs
    have hne := r.cut_not_xy hwf he
    have hk : cutColour e.1.val ≠ cutColour r.key := by
      intro h
      have h' : e.1 = r.e₃.1 := Fin.ext (cutColour_inj h)
      rcases r.or₃ with h₃ | h₃ <;> rw [h₃] at h' <;> simp_all
    exact cleanStar_binary (clean_colouredBy plainTerm_X hk) (clean_colouredBy plainTerm_X hk)

end AxiomCutRedex

end RedexStars

/-! ## Lemma 4.18's ax/cut case -/

section Main

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Lemma 4.18, the ax/cut case, as sets of entries**: in a well-formed structure,
the ax/cut step `Ax(x, u)`, cut `(x, y)`, `Ax(y, v)` ↝ `Ax(u, v)` keeps the entries of the
computational content's execution. Coloured per cut (#208), the content is the redex's
axiom–cut–axiom triple beside stars with no ray of the cut's colour; executing that colour
contracts the triple into `[α_u, α_v]`, the new axiom's star in the reduct (#207, #209); and
#195's Lemma 3.17 with `Φ′` then gives the same entries for every colour. -/
theorem executionEntries_reduceAxiom {p : ProofStructure n} {x u y v : Fin n}
    (hwf : p.WellFormed = true)
    (hLeft : ProofStructure.hasUndirectedEdge p.axioms x u = true)
    (hRight : ProofStructure.hasUndirectedEdge p.axioms y v = true)
    (hCut : ProofStructure.hasUndirectedEdge p.cuts x y = true) (hCircle : u ≠ y)
    {R R' : RawConstellation signature} (hR : p.computationalContent? = some R)
    (hR' : (p.reduceAxiom x u y v).computationalContent? = some R') :
    rayInjectiveExecutionEntries hMGU R selectC = rayInjectiveExecutionEntries hMGU R' selectC := by
  obtain ⟨r⟩ := AxiomCutRedex.exists hwf hLeft hRight hCut hCircle
  have hwf' := ProofStructure.reduceAxiom_wellFormed p x u y v hwf hLeft hRight hCut hCircle
  obtain ⟨P, hP⟩ : ∃ P, p.perCutContent? = some P :=
    Option.isSome_iff_exists.mp (by rw [ProofStructure.perCutContent?_isSome, hR]; rfl)
  obtain ⟨P', hP'⟩ : ∃ P', (p.reduceAxiom x u y v).perCutContent? = some P' :=
    Option.isSome_iff_exists.mp (by rw [ProofStructure.perCutContent?_isSome, hR']; rfl)
  rw [ProofStructure.executionEntries_perCutContent hMGU hwf hR hP,
    ProofStructure.executionEntries_perCutContent hMGU hwf' hR' hP']
  obtain ⟨V, hV, rfl⟩ := perCutContent?_eq hP
  obtain ⟨V', hV', rfl⟩ := perCutContent?_eq hP'
  obtain ⟨wu, πu, hau⟩ := r.exists_address_u hV
  obtain ⟨wv, πv, hav⟩ := r.exists_address_v hV
  have hu := r.outerRay_of_address hwf hau (r.u_ne_x hwf) hCircle
  have hv := r.outerRay_of_address hwf hav (r.v_ne_x hwf) (r.v_ne_y hwf)
  -- The axioms' stars, the redex's two first.
  obtain ⟨M, hM, hVM⟩ := List.Perm.mapM_some r.axioms_perm hV
  obtain ⟨s₁, rest, hs₁, hrest, rfl⟩ := List.mapM_cons_eq_some.mp hM
  obtain ⟨s₂, W, hs₂, hW, rfl⟩ := List.mapM_cons_eq_some.mp hrest
  obtain ⟨s₁', hs₁', ⟨f₁⟩⟩ := r.star_e₁ hwf (αv := p.perCutRay true wv (pathTerm πv)) hau
  obtain rfl : s₁ = s₁' := Option.some.inj (hs₁.symm.trans hs₁')
  obtain ⟨s₂', hs₂', ⟨f₂⟩⟩ := r.star_e₂ hwf (αu := p.perCutRay true wu (pathTerm πu)) hav
  obtain rfl : s₂ = s₂' := Option.some.inj (hs₂.symm.trans hs₂')
  obtain ⟨fK⟩ := r.star_e₃ (αu := p.perCutRay true wu (pathTerm πu))
    (αv := p.perCutRay true wv (pathTerm πv))
  -- The reduct's axioms' stars: the others, then the new one.
  have hV'eq : V' = W ++ [contraction (p.perCutRay true wu (pathTerm πu))
      (p.perCutRay true wv (pathTerm πv))] := by
    rw [r.axioms_eq, List.mapM_append, List.mapM_congr_mem (fun e he => r.star_rest hwf he), hW,
      List.mapM_cons, r.star_new hwf hCircle hau hav] at hV'
    simpa using hV'.symm
  subst hV'eq
  -- The stars beside the redex.
  have hclean := ofList_clean (r.clean_rest hwf hW)
  -- The presentations.
  rw [r.cuts_eq]
  obtain ⟨e₁⟩ := RawConstellation.ofList_perm (σ := signature)
    (L := (s₁ :: s₂ :: W) ++ (ProofStructure.perCutCutStar r.e₃ ::
      (p.cuts.erase r.e₃).map ProofStructure.perCutCutStar))
    (L' := [s₁, ProofStructure.perCutCutStar r.e₃, s₂] ++
      (W ++ (p.cuts.erase r.e₃).map ProofStructure.perCutCutStar))
    (List.Perm.cons s₁ ((List.Perm.cons s₂ List.perm_middle).trans (List.Perm.swap _ _ _)))
  obtain ⟨e₀⟩ := RawConstellation.ofList_perm (σ := signature)
    (List.Perm.append hVM ((List.perm_cons_erase r.mem₃).map ProofStructure.perCutCutStar))
  obtain ⟨e₂⟩ := RawConstellation.ofList_perm (σ := signature)
    (L := (W ++ [contraction (p.perCutRay true wu (pathTerm πu))
      (p.perCutRay true wv (pathTerm πv))]) ++ (p.cuts.erase r.e₃).map ProofStructure.perCutCutStar)
    (L' := [contraction (p.perCutRay true wu (pathTerm πu)) (p.perCutRay true wv (pathTerm πv))] ++
      (W ++ (p.cuts.erase r.e₃).map ProofStructure.perCutCutStar))
    (by rw [List.append_assoc]; exact List.perm_middle)
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU
      ((((RawConstellation.ofListAppend _ _).symm.trans e₀).trans e₁).trans
        ((RawConstellation.ofListAppend _ _).trans
          ((ofListThree f₁ fK f₂).disjointUnion (RawConstellation.PresentationEquiv.refl _)))),
    rayInjectiveExecutionEntries_presentationEquiv hMGU
      (((RawConstellation.ofListAppend _ _).symm.trans e₂).trans (RawConstellation.ofListAppend _ _))]
  exact triple_union_entries (r.x_ne_y hwf) hu hv hMGU hclean.2 hclean.1

end Main

end TranscendentalSyntax.MLL
