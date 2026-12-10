import TranscendentalSyntax.Composition.Expansion
import TranscendentalSyntax.Examples.Cycles
import TranscendentalSyntax.Examples.Shapes

/-!
# Witness symmetry

The paper's witness-symmetry example. The clause executed first is

  `Ψ = [+b, −b, +e]`,

and the clauses kept for the second stage are `Ψ' = [−e, a] + [−e, d]`, where `a` and `d` are
constants. A literal without an argument is written with the empty list `nil` as its argument
(`docs/reconstruction.md`, §2.1–2.2), so every literal here is ground.

The results hold in two settings: structural maximality on all symbols in both stages
(`Setting.maximal`), and closure, first on `{b}` and then on `{b, e}` (`Setting.closed`). The symbol
`b` occurs only in `Ψ`.

**The first stage.**

* Every accepted interaction over `Ψ` is isomorphic to the cycle with as many instances
  (`isomorphic_cycle`), and the cycle of `k ≥ 1` instances is accepted (`cycle_accepted`). Cycles
  of different lengths are not isomorphic (`Examples.Cycles.cycleAt_not_isomorphic`). So the
  classes are the cycles `C_k`, `k ≥ 1`.
* The resolvent of an accepted interaction with `k` instances is `k` copies of `+e`
  (`resolvent_first`, `resolvent_cycle`).

**The resolvent `[a, d]`.**

* The direct programme `Ψ' + Ψ` has exactly one class with a resolvent that is a variant of
  `[a, d]` (`direct_classes`): the 2-cycle, each `+e` capped by `[−e, a]` or by `[−e, d]`
  (`Examples.Shapes.cappedPair`). Its two placements of the caps are isomorphic, by exchanging
  the two instances of `[+b, −b, +e]` (`Examples.Shapes.isomorphic_cappedPairSwap`).
* The staged programme, `Ψ'` and the resolvent of each class of the first stage, has exactly two
  classes with a resolvent that is a variant of `[a, d]` (`staged_classes`): the resolvent
  `[+e, +e]` of the 2-cycle, its position `0` capped by `[−e, a]` and its position `1` by
  `[−e, d]`, or the converse (`Examples.Shapes.capped`). They are not isomorphic, because an
  isomorphism keeps positions (`Examples.Shapes.capped_not_isomorphic`).
* **Expansion is not injective on classes** (`expand_not_injective`): the expansions of the two
  staged classes are isomorphic, while the staged classes are not. The expansions are accepted
  (`expand_accepted`): `Composition/Expansion.lean`'s `Staging.expand_spec` gives admissibility,
  solvability and the resolvent, and completeness holds because a resolvent without literals
  leaves no literal unlinked (`Interaction.mem_endpoints_of_noLiteral`).

So the resolvent `[a, d]` has one class in the direct execution and two in the staged one, under
structural maximality and under closure alike.

Sources. The paper's Example 3.6 (`ex:symmetry`, items F13 and F15 of its appendix on Lean
declarations): "Let Ψ = [+b, −b, +e] and Ψ' = [−e, a] ⊎ [−e, d]. The classes of Ψ are the directed
cycles C_k of k ≥ 1 copies, each +b linked to the next copy's −b; […] and Ex(Ψ) = {[+e^k] : k ≥ 1}
[…]. But the entry [a, d] has multiplicity 1 in U and 2 in S", and Table 2 (`tab:irredundance`),
row 7. The paper states the example for ES2022's saturation, which is structural maximality here,
with the first stage on all symbols; here also under closure, first on `{b}`: witness symmetry
survives closure (`docs/reconstruction.md`, §4.2, item 5). The automorphisms of the cycles (the
rotations) are `Examples/Loop.lean`'s; the multiplicities of the other resolvents (such as
`[a, a, d]`, three times staged) are not formalised here.
-/

namespace TranscendentalSyntax

namespace Examples

namespace WitnessSymmetry

open Interaction Staging Shapes Cycles

/-! ## The programmes -/

/-- The symbols: `b` and `e` head literals; `a` and `d` are constants, and `nil` is the empty
list, the argument of a literal without arguments. -/
inductive Sym where
  | b
  | e
  | a
  | d
  | nil
  deriving DecidableEq, Repr

/-- `+b` -/
def plusB : Literal Sym := ⟨.pos, .b, .symbol .nil⟩

/-- `−b` -/
def minusB : Literal Sym := ⟨.neg, .b, .symbol .nil⟩

/-- `+e` -/
def plusE : Literal Sym := ⟨.pos, .e, .symbol .nil⟩

/-- `−e` -/
def minusE : Literal Sym := ⟨.neg, .e, .symbol .nil⟩

/-- The clause executed first, `Ψ = [+b, −b, +e]`. -/
def Ψ : Unit → Clause Sym :=
  fun _ => [.literal plusB, .literal minusB, .literal plusE]

/-- The caps, kept for the second stage. -/
inductive Cap where
  /-- `[−e, a]` -/
  | a
  /-- `[−e, d]` -/
  | d
  deriving DecidableEq, Repr

/-- The constant of a cap. -/
def Cap.sym : Cap → Sym
  | .a => .a
  | .d => .d

/-- The caps `Ψ' = [−e, a] + [−e, d]`. -/
def Ψ' (c : Cap) : Clause Sym :=
  [.literal minusE, .term (.symbol c.sym)]

/-- The resolvent `[a, d]`. -/
def ad : Clause Sym :=
  [.term (.symbol .a), .term (.symbol .d)]

/-- All symbols. -/
def all : Sym → Prop := fun _ => True

/-- The symbol `b` alone, executed first under closure. -/
def onlyB : Sym → Prop := (· = .b)

/-- The symbols `b` and `e`, executed in the second stage under closure. -/
def bAndE : Sym → Prop := fun s => s = .b ∨ s = .e

theorem complementary_plusB_minusB : plusB.Complementary minusB :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

theorem complementary_plusE_minusE : plusE.Complementary minusE :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

theorem ground_ad : Clause.Ground ad := by
  intro x hx ρ
  simp only [ad, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

theorem noLiteral_ad : Clause.NoLiteral ad := by
  intro x hx
  simp only [ad, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> rfl

/-! ## The first stage -/

/-- **The literals of `Ψ`.** -/
theorem first_literal {i : Unit} {k : Nat} {x : Literal Sym}
    (h : (Ψ i)[k]? = some (.literal x)) :
    (k = 0 ∧ x = plusB) ∨ (k = 1 ∧ x = minusB) ∨ (k = 2 ∧ x = plusE) := by
  rcases k with _ | _ | _ | k <;> simp [Ψ] at h <;> subst h <;> simp

theorem literal_first {δ : Interaction Unit} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal Ψ o = some x) :
    (o.pos = 0 ∧ x = plusB) ∨ (o.pos = 1 ∧ x = minusB) ∨ (o.pos = 2 ∧ x = plusE) := by
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 h)
  exact first_literal hi

theorem ground_first (i : Unit) (k : Nat) (x : Literal Sym) (h : (Ψ i)[k]? = some (.literal x))
    (ρ : Nat → Term Sym) : x.arg.subst ρ = x.arg := by
  rcases first_literal h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> rfl

/-- `+e` has no complementary literal in `Ψ`. -/
theorem not_hasPartner_plusE : ¬ HasPartner Ψ plusE := by
  rintro ⟨i, k, y, hy, hc⟩
  rcases first_literal hy with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;>
    simp [Literal.Complementary, plusE, plusB, minusB] at hc

/-- The completions of the first stage: `+b` and `−b` are required, and `+e` is not. -/
structure FirstOK (A : Sym → Prop) (c : Completion) : Prop where
  hb : A .b
  plusB : c.Requires Ψ A plusB
  minusB : c.Requires Ψ A minusB
  plusE : ¬ c.Requires Ψ A plusE

theorem firstOK_maximal : FirstOK all .maximal where
  hb := trivial
  plusB := ⟨trivial, (), 1, minusB, rfl, complementary_plusB_minusB⟩
  minusB := ⟨trivial, (), 0, plusB, rfl, complementary_plusB_minusB.symm⟩
  plusE h := not_hasPartner_plusE h.2

theorem firstOK_closed : FirstOK onlyB .closed where
  hb := rfl
  plusB := rfl
  minusB := rfl
  plusE h := absurd (show Sym.e = Sym.b from h) (by decide)

section First

variable {A : Sym → Prop} {c : Completion}

/-- In an accepted interaction over `Ψ`, positions `0` and `1` of every instance are linked. -/
theorem first_linked (hok : FirstOK A c) {δ : Interaction Unit} (h : δ.Accepted Ψ A c) {m : Nat}
    (hm : m < δ.instances.length) :
    (⟨m, 0⟩ : Occurrence) ∈ δ.endpoints ∧ (⟨m, 1⟩ : Occurrence) ∈ δ.endpoints := by
  have hm' : δ.instances[m]? = some () := List.getElem?_eq_getElem hm
  exact ⟨h.complete ⟨m, 0⟩ plusB (by simp [literal, item, hm', Ψ]) hok.plusB,
    h.complete ⟨m, 1⟩ minusB (by simp [literal, item, hm', Ψ]) hok.minusB⟩

/-- **Every accepted interaction over `Ψ` is a cycle**: it is isomorphic to the cycle with as many
instances. -/
theorem isomorphic_cycle (hok : FirstOK A c) {δ : Interaction Unit} (h : δ.Accepted Ψ A c) :
    Isomorphic (cycleAt () δ.instances.length) δ := by
  have hadm := h.admissible
  refine isomorphic_cycleAt (fun m hm => List.getElem?_eq_getElem hm) ?_
    (fun l hl => hadm.inst_lt_of_mem_links hl) (fun m hm => first_linked hok h hm)
    hadm.disjoint hadm.connected hadm.nonempty
  intro l hl
  obtain ⟨x, y, hx, hy, -, hxy⟩ := hadm.complementary l hl
  rcases literal_first hx with ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ | ⟨h₁, rfl⟩ <;>
    rcases literal_first hy with ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩ | ⟨h₂, rfl⟩
  all_goals first
    | exact Or.inl ⟨h₁, h₂⟩
    | exact Or.inr ⟨h₁, h₂⟩
    | (exfalso; simp [Literal.Complementary, plusB, minusB, plusE] at hxy)

/-- The loop: one instance of `Ψ`, its `+b` linked to its `−b`. -/
theorem loop_accepted (hok : FirstOK A c) : (loopAt ()).Accepted Ψ A c := by
  have hadm : (loopAt ()).Admissible Ψ A :=
    { nonempty := by simp [loopAt]
      complementary := by
        intro l hl
        simp only [loopAt, List.mem_singleton] at hl
        subst hl
        exact ⟨plusB, minusB, rfl, rfl, hok.hb, complementary_plusB_minusB⟩
      disjoint := by decide
      connected := loopAt_connected () }
  refine ⟨hadm, hadm.solvable_of_ground ground_first, fun o a ha hreq => ?_⟩
  have hinst : o.inst = 0 := by
    have := inst_lt_of_literal_eq_some ha
    simp only [loopAt, List.length_singleton] at this
    omega
  rcases literal_first ha with ⟨hp, -⟩ | ⟨hp, -⟩ | ⟨-, rfl⟩
  · rw [Occurrence.eq_mk hinst hp]
    decide
  · rw [Occurrence.eq_mk hinst hp]
    decide
  · exact absurd hreq hok.plusE

/-- **The cycles are accepted.** -/
theorem cycle_accepted (hok : FirstOK A c) {k : Nat} (hk : 0 < k) :
    (cycleAt () k).Accepted Ψ A c :=
  cycleAt_accepted (loop_accepted hok) hk

/-- In an accepted interaction over `Ψ`, the unlinked occurrences are the positions `2`. -/
theorem mem_unlinked_first (hok : FirstOK A c) {δ : Interaction Unit} (h : δ.Accepted Ψ A c)
    {o : Occurrence} : o ∈ δ.unlinked Ψ ↔ o.inst < δ.instances.length ∧ o.pos = 2 := by
  constructor
  · intro ho
    obtain ⟨⟨x, hx⟩, hn⟩ := mem_unlinked_iff.1 ho
    have hlt := inst_lt_of_item_eq_some hx
    refine ⟨hlt, ?_⟩
    obtain ⟨i, -, hi⟩ := item_eq_some.1 hx
    have hp : o.pos < 3 := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      simpa [Ψ] using this
    have h01 := first_linked hok h hlt
    rcases (by omega : o.pos = 0 ∨ o.pos = 1 ∨ o.pos = 2) with h0 | h1 | h2
    · exact (hn (by rw [Occurrence.eq_mk rfl h0]; exact h01.1)).elim
    · exact (hn (by rw [Occurrence.eq_mk rfl h1]; exact h01.2)).elim
    · exact h2
  · rintro ⟨hlt, hp⟩
    have hm' : δ.instances[o.inst]? = some () := List.getElem?_eq_getElem hlt
    have hlit : δ.literal Ψ o = some plusE := by
      rw [Occurrence.eq_mk rfl hp]
      simp [literal, item, hm', Ψ]
    exact mem_unlinked_iff.2 ⟨⟨_, literal_eq_some.1 hlit⟩, fun hmem =>
      not_hasPartner_plusE (h.admissible.hasPartner hmem hlit)⟩

/-- **The resolvent of an accepted interaction over `Ψ` with `k` instances is `k` copies of
`+e`.** -/
theorem resolvent_first (hok : FirstOK A c) {δ : Interaction Unit} (h : δ.Accepted Ψ A c) :
    δ.resolvent Ψ = List.replicate δ.instances.length (.literal plusE) := by
  have hperm : (δ.unlinked Ψ).Perm
      ((List.range δ.instances.length).map fun m => (⟨m, 2⟩ : Occurrence)) := by
    refine (List.perm_ext_iff_of_nodup unlinked_nodup ?_).2 fun o => ?_
    · rw [List.Nodup, List.pairwise_map]
      exact List.Pairwise.imp (fun hab e => hab (congrArg Occurrence.inst e)) List.nodup_range
    · rw [mem_unlinked_first hok h]
      simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨hlt, hp⟩
        exact ⟨o.inst, hlt, (Occurrence.eq_mk rfl hp).symm⟩
      · rintro ⟨m, hm, rfl⟩
        exact ⟨hm, rfl⟩
  refine List.eq_replicate_iff.2 ⟨?_, fun x hx => ?_⟩
  · rw [resolvent, length_resolventWith, hperm.length_eq, List.length_map, List.length_range]
  · obtain ⟨o, ho, y, hy, rfl⟩ := mem_resolventWith.1 hx
    obtain ⟨hlt, hp⟩ := (mem_unlinked_first hok h).1 ho
    have hm' : δ.instances[o.inst]? = some () := List.getElem?_eq_getElem hlt
    rw [Occurrence.eq_mk rfl hp] at hy
    have hy' : y = .literal plusE := by
      simp only [item, hm', Option.bind_some, Ψ, List.getElem?_cons_succ,
        List.getElem?_cons_zero, Option.some.injEq] at hy
      exact hy.symm
    subst hy'
    rfl

/-- **The resolvent of the cycle of `k` instances is `k` copies of `+e`.** -/
theorem resolvent_cycle (hok : FirstOK A c) {k : Nat} (hk : 0 < k) :
    (cycleAt () k).resolvent Ψ = List.replicate k (.literal plusE) := by
  rw [resolvent_first hok (cycle_accepted hok hk), cycleAt_length]

/-- The class of the cycle of `k ≥ 1` instances. -/
noncomputable def cycleClass (hok : FirstOK A c) (k : Nat) (hk : 0 < k) : Execution Ψ A c :=
  Execution.mk Ψ A c (cycleAt () k) (cycle_accepted hok hk)

/-- The class of the 2-cycle. -/
noncomputable def κ₂ (hok : FirstOK A c) : Execution Ψ A c :=
  cycleClass hok 2 (by decide)

/-- **Every class of the first stage is the class of a cycle**: of the cycle with as many
instances as its representative. -/
theorem eq_cycleClass (hok : FirstOK A c) (κ : Execution Ψ A c) {k : Nat}
    (hk : (Execution.rep Ψ A c κ).instances.length = k) (hk' : 0 < k) :
    κ = cycleClass hok k hk' := by
  subst hk
  exact Execution.eq_mk_of_isomorphic _
    (isomorphic_cycle hok (Execution.rep_accepted Ψ A c κ)).symm

theorem length_rep_κ₂ (hok : FirstOK A c) :
    (Execution.rep Ψ A c (κ₂ hok)).instances.length = 2 := by
  obtain ⟨e⟩ := Execution.isomorphic_rep Ψ A c (cycleAt () 2) (cycle_accepted hok (by decide))
  have e' := e.instances_length_eq
  rw [cycleAt_length] at e'
  exact e'.symm

end First

/-! ## The direct programme -/

theorem direct_literal {s : Cap ⊕ Unit} {k : Nat} {x : Literal Sym}
    (h : (direct Ψ' Ψ s)[k]? = some (.literal x)) :
    (s = .inr () ∧ ((k = 0 ∧ x = plusB) ∨ (k = 1 ∧ x = minusB) ∨ (k = 2 ∧ x = plusE))) ∨
      ((s = .inl .a ∨ s = .inl .d) ∧ k = 0 ∧ x = minusE) := by
  rcases s with c' | u
  · right
    rcases k with _ | _ | k
    · simp only [direct, Sum.elim_inl, Ψ', List.getElem?_cons_zero, Option.some.injEq,
        Item.literal.injEq] at h
      subst h
      cases c' <;> simp
    · simp [direct, Ψ'] at h
    · simp [direct, Ψ'] at h
  · exact Or.inl ⟨rfl, first_literal (i := u) h⟩

/-- **The literals of the direct programme.** -/
theorem literal_direct {δ : Interaction (Cap ⊕ Unit)} {o : Occurrence} {x : Literal Sym}
    (h : δ.literal (direct Ψ' Ψ) o = some x) :
    (δ.instances[o.inst]? = some (.inr ()) ∧
        ((o.pos = 0 ∧ x = plusB) ∨ (o.pos = 1 ∧ x = minusB) ∨ (o.pos = 2 ∧ x = plusE))) ∨
      ((δ.instances[o.inst]? = some (.inl .a) ∨ δ.instances[o.inst]? = some (.inl .d)) ∧
        o.pos = 0 ∧ x = minusE) := by
  obtain ⟨s, hs, hk⟩ := item_eq_some.1 (literal_eq_some.1 h)
  rcases direct_literal hk with ⟨rfl, h'⟩ | ⟨hc, h'⟩
  · exact Or.inl ⟨hs, h'⟩
  · rcases hc with rfl | rfl
    · exact Or.inr ⟨Or.inl hs, h'⟩
    · exact Or.inr ⟨Or.inr hs, h'⟩

theorem ground_direct (i : Cap ⊕ Unit) (k : Nat) (x : Literal Sym)
    (h : (direct Ψ' Ψ i)[k]? = some (.literal x)) (ρ : Nat → Term Sym) :
    x.arg.subst ρ = x.arg := by
  rcases direct_literal h with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, rfl⟩ <;> rfl

/-- The completions of the direct programme: every literal is required. -/
structure DirectOK (C : Sym → Prop) (c : Completion) : Prop where
  hb : C .b
  he : C .e
  req : ∀ x, x = plusB ∨ x = minusB ∨ x = plusE ∨ x = minusE → c.Requires (direct Ψ' Ψ) C x

theorem directOK_maximal : DirectOK all .maximal where
  hb := trivial
  he := trivial
  req := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact ⟨trivial, .inr (), 1, minusB, rfl, complementary_plusB_minusB⟩
    · exact ⟨trivial, .inr (), 0, plusB, rfl, complementary_plusB_minusB.symm⟩
    · exact ⟨trivial, .inl .a, 0, minusE, rfl, complementary_plusE_minusE⟩
    · exact ⟨trivial, .inr (), 2, plusE, rfl, complementary_plusE_minusE.symm⟩

theorem directOK_closed : DirectOK bAndE .closed where
  hb := Or.inl rfl
  he := Or.inr rfl
  req := by
    rintro x (rfl | rfl | rfl | rfl)
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl

/-! ## Caps and the resolvent `[a, d]` -/

section Caps

variable {J : Type} {P : Cap ⊕ J → Clause Sym} {C : Sym → Prop}

/-- **A resolvent `[a, d]` has one cap of each kind.** In an admissible interaction over a
programme with the caps, whose literals are all linked and whose only terms are the constants of
the caps, a resolvent that is a variant of `[a, d]` comes from exactly one instance of `[−e, a]`
and one of `[−e, d]`. -/
theorem caps_of_resolvent (hP : ∀ c, P (.inl c) = Ψ' c) {δ : Interaction (Cap ⊕ J)}
    (hδ : δ.Admissible P C)
    (hlit : ∀ o x, δ.literal P o = some x → o ∈ δ.endpoints)
    (hterm : ∀ o t, δ.item P o = some (.term t) →
      ∃ c, δ.instances[o.inst]? = some (.inl c) ∧ o.pos = 1)
    (hres : Clause.Variant (δ.resolvent P) ad) :
    ∃ ma md : Nat, δ.instances[ma]? = some (.inl .a) ∧ δ.instances[md]? = some (.inl .d) ∧
      (∀ m : Nat, δ.instances[m]? = some (.inl .a) → m = ma) ∧
      (∀ m : Nat, δ.instances[m]? = some (.inl .d) → m = md) := by
  have hperm := (Clause.variant_iff_perm_of_ground ground_ad).1 hres
  have hlen : (δ.unlinked P).length = 2 := by
    rw [← length_resolventWith P δ ((δ.unifier P).getD Term.var)]
    exact hperm.length_eq
  have hunl : ∀ o ∈ δ.unlinked P, ∃ c, δ.instances[o.inst]? = some (.inl c) ∧ o.pos = 1 := by
    intro o ho
    obtain ⟨⟨y, hy⟩, hn⟩ := mem_unlinked_iff.1 ho
    cases y with
    | term t => exact hterm o t hy
    | literal x => exact absurd (hlit o x (literal_eq_some.2 hy)) hn
  have hitem : ∀ (m : Nat) (c : Cap), δ.instances[m]? = some (.inl c) →
      δ.item P ⟨m, 1⟩ = some (.term (.symbol c.sym)) := by
    intro m c hm
    simp [item, hm, hP, Ψ']
  have hcapunl : ∀ (m : Nat) (c : Cap), δ.instances[m]? = some (.inl c) →
      (⟨m, 1⟩ : Occurrence) ∈ δ.unlinked P := fun m c hm =>
    mem_unlinked_iff.2 ⟨⟨_, hitem m c hm⟩, hδ.not_mem_endpoints_of_term (hitem m c hm)⟩
  have hex : ∀ c : Cap, ∃ m : Nat, δ.instances[m]? = some (.inl c) := by
    intro c
    have hmem : Item.term (.symbol c.sym) ∈ δ.resolvent P :=
      hperm.symm.subset (by cases c <;> simp [ad, Cap.sym])
    obtain ⟨o, ho, y, hy, hxy⟩ := mem_resolventWith.1 hmem
    obtain ⟨c', hc', hp⟩ := hunl o ho
    rw [Occurrence.eq_mk rfl hp, hitem _ _ hc', Option.some.injEq] at hy
    subst hy
    have : c = c' := by
      cases c <;> cases c' <;> simp_all [Item.rename, Item.subst, Cap.sym]
    subst this
    exact ⟨o.inst, hc'⟩
  obtain ⟨ma, hma⟩ := hex .a
  obtain ⟨md, hmd⟩ := hex .d
  have hne : (⟨ma, 1⟩ : Occurrence) ≠ ⟨md, 1⟩ := fun h => by
    have e : ma = md := congrArg Occurrence.inst h
    subst e
    rw [hma] at hmd
    exact nomatch hmd
  have huniq : ∀ (m : Nat) (c : Cap), δ.instances[m]? = some (.inl c) → m = ma ∨ m = md := by
    intro m c hm
    rcases List.eq_or_eq_of_length_eq_two hlen (hcapunl _ _ hma) (hcapunl _ _ hmd) hne
      (hcapunl _ _ hm) with h | h
    · exact Or.inl (congrArg Occurrence.inst h)
    · exact Or.inr (congrArg Occurrence.inst h)
  refine ⟨ma, md, hma, hmd, fun m hm => ?_, fun m hm => ?_⟩
  · rcases huniq m _ hm with h | h
    · exact h
    · subst h
      rw [hmd] at hm
      exact nomatch hm
  · rcases huniq m _ hm with h | h
    · subst h
      rw [hma] at hm
      exact nomatch hm
    · exact h

end Caps

/-! ## The direct execution -/

section Direct

variable {C : Sym → Prop} {c : Completion}

/-- **The class of `[a, d]` in the direct execution**: the 2-cycle, its first `+e` capped by
`[−e, a]` and its second by `[−e, d]`. -/
def U₀ : Interaction (Cap ⊕ Unit) :=
  cappedPair (.inr ()) (.inl .a) (.inl .d)

theorem unlinked_U₀ : U₀.unlinked (direct Ψ' Ψ) = [⟨2, 1⟩, ⟨3, 1⟩] := by
  decide

theorem U₀_accepted (hok : DirectOK C c) : U₀.Accepted (direct Ψ' Ψ) C c := by
  have hadm : U₀.Admissible (direct Ψ' Ψ) C :=
    { nonempty := by simp [U₀, cappedPair]
      complementary := by
        intro l hl
        simp only [U₀, cappedPair, List.mem_cons, List.not_mem_nil, or_false] at hl
        rcases hl with rfl | rfl | rfl | rfl
        · exact ⟨plusB, minusB, rfl, rfl, hok.hb, complementary_plusB_minusB⟩
        · exact ⟨plusB, minusB, rfl, rfl, hok.hb, complementary_plusB_minusB⟩
        · exact ⟨plusE, minusE, rfl, rfl, hok.he, complementary_plusE_minusE⟩
        · exact ⟨plusE, minusE, rfl, rfl, hok.he, complementary_plusE_minusE⟩
      disjoint := by decide
      connected := by
        intro n hn
        simp only [U₀, cappedPair, List.length_cons, List.length_nil] at hn
        have h01 : U₀.Reaches 0 1 :=
          .single ⟨(⟨0, 0⟩, ⟨1, 1⟩), by simp [U₀, cappedPair], Or.inl ⟨rfl, rfl⟩⟩
        match n, hn with
        | 0, _ => exact .refl 0
        | 1, _ => exact h01
        | 2, _ => exact .single ⟨(⟨0, 2⟩, ⟨2, 0⟩), by simp [U₀, cappedPair], Or.inl ⟨rfl, rfl⟩⟩
        | 3, _ => exact h01.tail ⟨(⟨1, 2⟩, ⟨3, 0⟩), by simp [U₀, cappedPair], Or.inl ⟨rfl, rfl⟩⟩ }
  refine ⟨hadm, hadm.solvable_of_ground ground_direct, complete_of_unlinked fun o ho a ha => ?_⟩
  rw [unlinked_U₀] at ho
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl <;> simp [literal, item, U₀, cappedPair, direct, Ψ'] at ha

theorem resolvent_U₀ : U₀.resolvent (direct Ψ' Ψ) = ad := by
  rw [resolvent, resolventWith, unlinked_U₀]
  simp [item, U₀, cappedPair, direct, Ψ', Cap.sym, Item.rename, Item.subst, ad]

/-- **Every accepted interaction over the direct programme with a resolvent `[a, d]` is the capped
2-cycle.** -/
theorem isomorphic_U₀ (hok : DirectOK C c) {δ : Interaction (Cap ⊕ Unit)}
    (h : δ.Accepted (direct Ψ' Ψ) C c) (hE : Clause.Variant (δ.resolvent (direct Ψ' Ψ)) ad) :
    Isomorphic U₀ δ := by
  have hadm := h.admissible
  have hlit : ∀ o x, δ.literal (direct Ψ' Ψ) o = some x → o ∈ δ.endpoints := by
    intro o x hx
    refine h.complete o x hx (hok.req x ?_)
    rcases literal_direct hx with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hterm : ∀ o t, δ.item (direct Ψ' Ψ) o = some (.term t) →
      ∃ c, δ.instances[o.inst]? = some (.inl c) ∧ o.pos = 1 := by
    intro o t ht
    obtain ⟨s, hs, hk⟩ := item_eq_some.1 ht
    rcases o with ⟨n, k⟩
    rcases s with c' | u
    · refine ⟨c', hs, ?_⟩
      rcases k with _ | _ | k <;> simp [direct, Ψ'] at hk ⊢
    · rcases k with _ | _ | _ | k <;> simp [direct, Ψ] at hk
  obtain ⟨ma, md, hma, hmd, hua, hud⟩ :=
    caps_of_resolvent (P := direct Ψ' Ψ) (fun _ => rfl) hadm hlit hterm hE
  refine isomorphic_cappedPair (by decide) (by decide) (by decide) ?_ ?_ ?_ hma hmd hua hud
    (fun l hl => (hadm.inst_lt_of_mem_links hl).1) hadm.disjoint hadm.connected
  · intro l hl
    obtain ⟨x, y, hx, hy, -, hxy⟩ := hadm.complementary l hl
    rcases literal_direct hx with ⟨h₁, ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩ | ⟨p₁, rfl⟩⟩ | ⟨h₁, p₁, rfl⟩ <;>
      rcases literal_direct hy with ⟨h₂, ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩ | ⟨p₂, rfl⟩⟩ | ⟨h₂, p₂, rfl⟩
    all_goals first
      | exact Or.inl (Or.inl ⟨h₁, p₁, h₂, p₂⟩)
      | exact Or.inr (Or.inl ⟨h₂, p₂, h₁, p₁⟩)
      | exact Or.inl (Or.inr ⟨h₁, p₁, h₂, p₂⟩)
      | exact Or.inr (Or.inr ⟨h₂, p₂, h₁, p₁⟩)
      | (exfalso; simp [Literal.Complementary, plusB, minusB, plusE, minusE] at hxy)
  · intro m hm j hj
    match j, hj with
    | 0, _ => exact hlit ⟨m, 0⟩ plusB (by simp [literal, item, hm, direct, Ψ])
    | 1, _ => exact hlit ⟨m, 1⟩ minusB (by simp [literal, item, hm, direct, Ψ])
    | 2, _ => exact hlit ⟨m, 2⟩ plusE (by simp [literal, item, hm, direct, Ψ])
  · intro m hm
    rcases hm with hm | hm
    · exact hlit ⟨m, 0⟩ minusE (by simp [literal, item, hm, direct, Ψ'])
    · exact hlit ⟨m, 0⟩ minusE (by simp [literal, item, hm, direct, Ψ'])

/-- **The direct execution has exactly one class with the resolvent `[a, d]`**, the capped
2-cycle. -/
theorem direct_classes (hok : DirectOK C c) :
    Execution.ListsClasses (direct Ψ' Ψ) C c (Clause.Variant · ad) [U₀] where
  accepted δ hδ := by
    rw [List.mem_singleton] at hδ
    subst hδ
    exact U₀_accepted hok
  resolvent δ hδ := by
    rw [List.mem_singleton] at hδ
    subst hδ
    rw [resolvent_U₀]
    exact Clause.Variant.refl _
  pairwise := List.pairwise_singleton _ _
  complete δ hδ hE := ⟨U₀, List.mem_singleton_self _, (isomorphic_U₀ hok hδ hE).symm⟩

end Direct

end WitnessSymmetry

end Examples

end TranscendentalSyntax
