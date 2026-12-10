import TranscendentalSyntax.Composition.Completeness
import TranscendentalSyntax.Composition.Conditions
import TranscendentalSyntax.Composition.Expansion
import TranscendentalSyntax.Composition.Instantiation
import TranscendentalSyntax.Composition.Staging
import TranscendentalSyntax.Execution.Completion
import TranscendentalSyntax.Execution.Degree
import TranscendentalSyntax.Execution.Execution
import TranscendentalSyntax.Execution.Invariance
import TranscendentalSyntax.Execution.Maximality
import TranscendentalSyntax.Execution.Readings
import TranscendentalSyntax.Interactions.Connectivity
import TranscendentalSyntax.Interactions.Interaction
import TranscendentalSyntax.Interactions.Invariance
import TranscendentalSyntax.Interactions.Literals
import TranscendentalSyntax.Interactions.Occurrences
import TranscendentalSyntax.Interactions.Solvability
import TranscendentalSyntax.Interactions.Transfer
import TranscendentalSyntax.Interactions.Variants
import TranscendentalSyntax.Terms.FiniteUnification
import TranscendentalSyntax.Terms.Term

/-!
# Irredundance: the rows where only (L1) or only (L2) fails

Every symbol is selected and the completion is structural maximality, the paper's saturation. The
first part `Ψ` and the rest `Ψ'` are compared through the direct programme `Staging.direct Ψ' Ψ`
(the paper's union, with classes `U`) and the staged programme `Staging.staged Ψ' Ψ
(Execution.rep Ψ all .maximal)` (the paper's `Ψ' ⊎ Ex(Ψ)`, with classes `S`). The conditions are
those of `Composition/Conditions.lean`: (Sep) is `Separated`, (L1) `KeepsPartners`, (L2)
`FindsPartners`.

* **Only (L1) fails** (`KeepsPartnersFails`): `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]` and
  `Ψ' = [−e(b)] + [d]`. (Sep) holds (`KeepsPartnersFails.separated`). (L1) fails
  (`KeepsPartnersFails.not_keepsPartners`): in the class where `−c(X)` is linked to `+c(a)`, the
  unlinked `+e(X)` is complementary to `−e(b)`, but the item at its place in the resolvent is
  `+e(a)`, complementary to no literal of `Ψ'`. (L2) holds (`KeepsPartnersFails.findsPartners`):
  the clause `[+e(b)]` is a class by itself, whose resolvent `[+e(b)]` is complementary to `−e(b)`.
  The resolvent `[+e(a)]` is the resolvent of a class of `S` (`KeepsPartnersFails.staged_has`)
  and of no class of `U` (`KeepsPartnersFails.direct_lacks`).
* **Only (L2) fails** (`FindsPartnersFails`): `Ψ = [−c(X), +e(X)] + [+c(a)]` and
  `Ψ' = [−e(b)] + [−e(a)] + [d]`. (Sep) holds (`FindsPartnersFails.separated`), and (L1) holds
  (`FindsPartnersFails.keepsPartners`): every literal of the resolvent of a class of `Ψ` is
  `+e(a)`, complementary to `−e(a)`. (L2) fails at `−e(b)`
  (`FindsPartnersFails.not_findsPartners`): `−e(b)` has the complementary literal `+e(X)` in `Ψ`,
  none in `Ψ'`, and none in the resolvents. The resolvent `[−e(b)]` is the resolvent of a class of
  `S` (`FindsPartnersFails.staged_has`) and of no class of `U` (`FindsPartnersFails.direct_lacks`).

Each row ends with its summary (`KeepsPartnersFails.row`, `FindsPartnersFails.row`), and the two
executions do not have the same resolvents (`KeepsPartnersFails.not_sameResolvents`,
`FindsPartnersFails.not_sameResolvents`).

The common step is the value of `X` (`unifier_slot_clauseCE`). In an accepted interaction over a
programme in which `−c(X)` has complementary literals, all with argument `a`, the literal `−c(X)`
of each instance of `[−c(X), +e(X)]` is linked, and the unifier sends that instance's `X` to `a`.
So the item that the unlinked `+e(X)` shows in a resolvent is `+e(a)`.

Sources. The paper's Proposition 4.20 (`prop:irredundance`), Table `tab:irredundance`, rows 5
("(L1) only") and 6 ("(L2) only, by instantiation"), with entries
`U = {[ ], [d]}`, `S = {[ ], [+e(a)], [d]}` for row 5 and `U = {[ ], [d]}`,
`S = {[ ], [−e(b)], [d]}` for row 6; and the paragraph after the table: "In the row where only
(L1) fails, the added star `[+e(b)]` is a class of `Ψ` by itself and keeps `−e(b)` eligible, so
(L2) holds; but the template `+e(X)` is dual to `−e(b)` while its exposed value `+e(a)` is dual to
no ray of `Ψ'`. In the row where only (L2) fails, `+e(a)` is dual to `−e(a)`, so (L1) holds, but no
exposed value is dual to `−e(b)`." This is part of item F14 of the paper's appendix on Lean
declarations (rows 2, 5 and 6: "the conditions hold and fail as the row says, and the row's
differing entry is an entry of one side and not of the other"). The table's caption also says that
(Rig) holds in these rows; (Rig) is not checked here, nor are the entries other than the differing
one.
-/

namespace TranscendentalSyntax

namespace Examples

namespace Irredundance

open Interaction Staging FiniteUnification

/-! ## Symbols, literals and clauses -/

/-- The symbols: `c` and `e` head literals, and `a`, `b` and `d` are constants. -/
inductive Sym where
  | c
  | e
  | a
  | b
  | d
  deriving DecidableEq, Repr

/-- Every symbol is selected. -/
abbrev all : Sym → Prop := fun _ => True

/-- `−c(X)` -/
def minusCX : Literal Sym := ⟨.neg, .c, .var 0⟩

/-- `+e(X)` -/
def plusEX : Literal Sym := ⟨.pos, .e, .var 0⟩

/-- `+c(a)` -/
def plusCA : Literal Sym := ⟨.pos, .c, .symbol .a⟩

/-- `+e(a)` -/
def plusEA : Literal Sym := ⟨.pos, .e, .symbol .a⟩

/-- `+e(b)` -/
def plusEB : Literal Sym := ⟨.pos, .e, .symbol .b⟩

/-- `−e(a)` -/
def minusEA : Literal Sym := ⟨.neg, .e, .symbol .a⟩

/-- `−e(b)` -/
def minusEB : Literal Sym := ⟨.neg, .e, .symbol .b⟩

/-- The clause `[−c(X), +e(X)]`. -/
def clauseCE : Clause Sym := [.literal minusCX, .literal plusEX]

theorem minusCX_plusCA : minusCX.Complementary plusCA :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .a, Term.var, rfl⟩

theorem plusEX_minusEB : plusEX.Complementary minusEB :=
  ⟨(fun h => nomatch h), rfl, fun _ => .symbol .b, Term.var, rfl⟩

theorem plusEB_minusEB : plusEB.Complementary minusEB :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

theorem plusEA_minusEA : plusEA.Complementary minusEA :=
  ⟨(fun h => nomatch h), rfl, Term.var, Term.var, rfl⟩

/-- `+e(a)` is not complementary to `−e(b)`. -/
theorem not_plusEA_minusEB : ¬ plusEA.Complementary minusEB := by
  rintro ⟨-, -, ρ, τ, h⟩
  exact nomatch h

/-- The instance of `+e(X)` that sends `X` to `a` is `+e(a)`. -/
theorem plusEX_subst {σ : Nat → Term Sym} (h : σ 0 = .symbol .a) : plusEX.subst σ = plusEA := by
  simp [plusEX, plusEA, Literal.subst, h]

/-! ## General steps -/

section General

variable {ι : Type} {P : ι → Clause Sym}

/-- Under a solution, the arguments of two linked literals are equal. -/
private theorem subst_eq_of_linked {δ : Interaction ι} {o o' : Occurrence} (hl : δ.Linked o o')
    {s t : Term Sym} (hs : δ.argument P o = some s) (ht : δ.argument P o' = some t)
    {ρ : Nat → Term Sym} (hρ : Solves (δ.equations P) ρ) : s.subst ρ = t.subst ρ := by
  rcases hl with hl | hl
  · exact hρ _ (mem_equations_of_mem_links hl hs ht)
  · exact (hρ _ (mem_equations_of_mem_links hl ht hs)).symm

/-- **The value of `X`.** In an accepted interaction over a programme in which `−c(X)` has a
complementary literal and every complementary literal has argument `a`, the unifier sends the
variable `X` of each instance of `[−c(X), +e(X)]` to `a`: the literal `−c(X)` is required, so
linked, and its link gives the equation `X = a`. -/
theorem unifier_slot_clauseCE {δ : Interaction ι} (hδ : δ.Accepted P all .maximal) {n : Nat}
    {i : ι} (hn : δ.instances[n]? = some i) (hi : P i = clauseCE)
    (hpartner : HasPartner P minusCX)
    (harg : ∀ j (k : Nat) y, (P j)[k]? = some (.literal y) → minusCX.Complementary y →
      y.arg = .symbol .a) :
    (δ.unifier P).getD Term.var (slot n 0) = .symbol .a := by
  have hlit : δ.literal P ⟨n, 0⟩ = some minusCX :=
    literal_eq_some.2 (item_eq_some.2 ⟨i, hn, by rw [hi]; rfl⟩)
  obtain ⟨o', hlink⟩ := hδ.complete.exists_linked hlit ⟨trivial, hpartner⟩
  obtain ⟨x, y, hx, hy, -, hxy⟩ := hδ.admissible.linked hlink
  rw [hlit] at hx
  cases hx
  obtain ⟨j, -, hj⟩ := item_eq_some.1 (literal_eq_some.1 hy)
  have hya := harg j o'.pos y hj hxy
  obtain ⟨μ, hμ⟩ := solvable_iff_unifier.1 hδ.solvable
  have h₁ : δ.argument P ⟨n, 0⟩ = some (.var (slot n 0)) :=
    argument_eq_some.2 ⟨minusCX, hlit, rfl⟩
  have h₂ : δ.argument P o' = some (.symbol .a) :=
    argument_eq_some.2 ⟨y, hy, by rw [hya]; rfl⟩
  have := subst_eq_of_linked hlink h₁ h₂ (unifier_principal hμ).1
  rw [hμ]
  exact this

/-- Each literal of a resolvent is the instance, under the unifier, of the literal at an unlinked
occurrence. -/
private theorem exists_unlinked_of_resolvent {δ : Interaction ι} {p : Nat} {b : Literal Sym}
    (h : (δ.resolvent P)[p]? = some (.literal b)) :
    ∃ u ∈ δ.unlinked P, ∃ b', δ.literal P u = some b' ∧
      b = b'.subst fun y => (δ.unifier P).getD Term.var (slot u.inst y) := by
  unfold resolvent at h
  rw [getElem?_resolventWith] at h
  obtain ⟨u, hu, hw⟩ := Option.bind_eq_some_iff.1 h
  unfold itemWith at hw
  obtain ⟨x, hx, hxb⟩ := Option.map_eq_some_iff.1 hw
  clear hw
  rw [Item.rename_subst] at hxb
  obtain ⟨b', rfl, rfl⟩ := Item.subst_eq_literal hxb
  exact ⟨u, List.mem_iff_getElem?.2 ⟨p, hu⟩, b', literal_eq_some.2 hx, rfl⟩

/-- In an accepted interaction, the literal at an unlinked occurrence has no complementary
literal in the programme. -/
private theorem not_hasPartner_of_unlinked {δ : Interaction ι}
    (hδ : δ.Accepted P all .maximal) {u : Occurrence} (hu : u ∈ δ.unlinked P) {b : Literal Sym}
    (hb : δ.literal P u = some b) : ¬ HasPartner P b :=
  fun hp => (mem_unlinked.1 hu).2 (hδ.complete u b hb ⟨trivial, hp⟩)

/-- A clause that is a variant of a one-item clause that no substitution changes is that
clause. -/
private theorem eq_of_variant_singleton {R : Clause Sym} {x : Item Sym}
    (hx : ∀ ρ : Nat → Term Sym, x.subst ρ = x) (h : Clause.Variant R [x]) : R = [x] := by
  obtain ⟨ρ, hρ⟩ := h.2
  have hs : Clause.subst ρ [x] = [x] := by simp [Clause.subst, hx]
  rw [hs] at hρ
  exact (List.singleton_perm.1 hρ).symm

/-- The resolvent of a single instance of a one-item clause, with no link. -/
private theorem resolventWith_single {i : ι} {x : Item Sym} (hi : P i = [x])
    (μ : Nat → Term Sym) :
    (⟨[i], []⟩ : Interaction ι).resolventWith P μ = [(x.rename (slot 0)).subst μ] := by
  simp [resolventWith, unlinked, occurrences, endpoints, item, hi]

/-- A single instance of a one-item clause holding a literal, with no link, is accepted when no
literal of the programme is complementary to that literal. -/
private theorem single_accepted {i : ι} {b : Literal Sym} (hi : P i = [.literal b])
    (hb : ¬ HasPartner P b) : (⟨[i], []⟩ : Interaction ι).Accepted P all .maximal where
  admissible :=
    { nonempty := by simp
      complementary := by
        intro l hl
        simp at hl
      disjoint := by simp [endpoints]
      connected := by
        intro n hn
        simp only [List.length_cons, List.length_nil] at hn
        obtain rfl : n = 0 := by omega
        exact .refl 0 }
  solvable := ⟨Term.var, fun q hq => by simp [equations] at hq⟩
  complete := by
    intro o x hx hreq
    obtain ⟨j, hj, hk⟩ := item_eq_some.1 (literal_eq_some.1 hx)
    obtain ⟨n, k⟩ := o
    rcases n with _ | n
    · simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst hj
      rw [hi] at hk
      rcases k with _ | k
      · simp only [List.getElem?_cons_zero, Option.some.injEq, Item.literal.injEq] at hk
        subst hk
        exact absurd hreq.2 hb
      · simp at hk
    · simp at hj

/-- The resolvent of the single instance of `[ℓ]`, for a literal `ℓ` that no substitution
changes, is `[ℓ]`. -/
private theorem resolvent_single {i : ι} {b : Literal Sym} (hi : P i = [.literal b])
    (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b) :
    (⟨[i], []⟩ : Interaction ι).resolvent P = [.literal b] := by
  unfold resolvent
  rw [resolventWith_single hi, Item.rename_subst]
  simp [Item.subst, hb]

/-- An execution has a class with resolvent `[ℓ]` when the single instance of a clause `[ℓ]` is
accepted, for a literal `ℓ` that no substitution changes. -/
private theorem exists_class_single {i : ι} {b : Literal Sym} (hi : P i = [.literal b])
    (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b) (hp : ¬ HasPartner P b) :
    ∃ κ : Execution P all .maximal,
      Clause.Variant (Execution.resolvent P all .maximal κ) [.literal b] := by
  have hacc := single_accepted hi hp
  refine ⟨Execution.mk P all .maximal _ hacc, ?_⟩
  have := Execution.resolvent_mk_variant hacc
  rwa [resolvent_single hi hb] at this

/-- The representative of the class of an accepted interaction whose resolvent is `[ℓ]`, for a
literal `ℓ` that no substitution changes, has resolvent `[ℓ]`. -/
private theorem resolvent_rep_of {δ : Interaction ι} (hδ : δ.Accepted P all .maximal)
    {b : Literal Sym} (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b)
    (hres : δ.resolvent P = [.literal b]) :
    (Execution.rep P all .maximal (Execution.mk P all .maximal δ hδ)).resolvent P =
      [.literal b] := by
  have := Execution.resolvent_mk_variant hδ
  rw [hres] at this
  exact eq_of_variant_singleton (fun ρ => by simp [Item.subst, hb]) this

/-- No resolvent of a class of an execution is a variant of `[ℓ]` when every literal at an
occurrence of the programme with an instance `ℓ` has a complementary literal in the programme. -/
private theorem not_variant_of_required {b : Literal Sym}
    (hb : ∀ ρ : Nat → Term Sym, b.subst ρ = b)
    (hreq : ∀ i (k : Nat) y (σ : Nat → Term Sym), (P i)[k]? = some (.literal y) →
      b = y.subst σ → HasPartner P y)
    (κ : Execution P all .maximal) :
    ¬ Clause.Variant (Execution.resolvent P all .maximal κ) [.literal b] := by
  intro hv
  have hR := eq_of_variant_singleton (fun ρ => by simp [Item.subst, hb]) hv
  have h0 : ((Execution.rep P all .maximal κ).resolvent P)[0]? = some (.literal b) := by
    show (Execution.resolvent P all .maximal κ)[0]? = _
    rw [hR]
    rfl
  obtain ⟨u, hu, y, hy, hby⟩ := exists_unlinked_of_resolvent h0
  obtain ⟨i, -, hi⟩ := item_eq_some.1 (literal_eq_some.1 hy)
  exact not_hasPartner_of_unlinked (Execution.rep_accepted P all .maximal κ) hu hy
    (hreq i u.pos y _ hi hby)

end General

/-! ## Only (L1) fails -/

namespace KeepsPartnersFails

/-- The clauses of `Ψ`. -/
inductive First where
  /-- `[−c(X), +e(X)]` -/
  | ce
  /-- `[+c(a)]` -/
  | ca
  /-- `[+e(b)]` -/
  | eb
  deriving DecidableEq, Repr

/-- The clauses of `Ψ'`. -/
inductive Rest where
  /-- `[−e(b)]` -/
  | eb
  /-- `[d]` -/
  | d
  deriving DecidableEq, Repr

/-- `Ψ = [−c(X), +e(X)] + [+c(a)] + [+e(b)]`. -/
def Ψ : First → Clause Sym
  | .ce => clauseCE
  | .ca => [.literal plusCA]
  | .eb => [.literal plusEB]

/-- `Ψ' = [−e(b)] + [d]`. -/
def Ψ' : Rest → Clause Sym
  | .eb => [.literal minusEB]
  | .d => [.term (.symbol .d)]

/-- The literals of `Ψ`. -/
theorem literal_Ψ {i : First} {k : Nat} {y : Literal Sym} (h : (Ψ i)[k]? = some (.literal y)) :
    (i = .ce ∧ k = 0 ∧ y = minusCX) ∨ (i = .ce ∧ k = 1 ∧ y = plusEX) ∨
      (i = .ca ∧ k = 0 ∧ y = plusCA) ∨ (i = .eb ∧ k = 0 ∧ y = plusEB) := by
  cases i <;> rcases k with _ | _ | k <;> simp [Ψ, clauseCE] at h <;> subst h <;> simp

/-- The literals of `Ψ'`. -/
theorem literal_Ψ' {j : Rest} {k : Nat} {y : Literal Sym}
    (h : (Ψ' j)[k]? = some (.literal y)) : j = .eb ∧ k = 0 ∧ y = minusEB := by
  cases j <;> rcases k with _ | k <;> simp [Ψ'] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

theorem hasPartner_minusCX : HasPartner Ψ minusCX := ⟨.ca, 0, plusCA, rfl, minusCX_plusCA⟩

/-- The literals of `Ψ` complementary to `−c(X)` have argument `a`. -/
theorem arg_of_complementary_minusCX {j : First} {k : Nat} {y : Literal Sym}
    (h : (Ψ j)[k]? = some (.literal y)) (hc : minusCX.Complementary y) : y.arg = .symbol .a := by
  rcases literal_Ψ h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd rfl hc.1
  · exact absurd hc.2.1 (fun h => nomatch h)
  · rfl
  · exact absurd hc.2.1 (fun h => nomatch h)

/-- No literal of `Ψ` is complementary to a positive literal of `e`. -/
theorem not_hasPartner_Ψ_pos_e {t : Term Sym} : ¬ HasPartner Ψ ⟨.pos, .e, t⟩ := by
  rintro ⟨j, k, y, hy, hc⟩
  rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1

/-- **(Sep) holds.** -/
theorem separated : Separated Ψ' Ψ all := by
  intro i p a ha _ hΨ hΨ'
  obtain ⟨j, k, y, hy, hc⟩ := hΨ'
  obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
  rcases literal_Ψ ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact not_hasPartner_Ψ_pos_e hΨ
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact not_hasPartner_Ψ_pos_e hΨ

/-- The interaction linking `−c(X)` in `[−c(X), +e(X)]` to `+c(a)`. -/
def pair : Interaction First :=
  ⟨[.ce, .ca], [(⟨0, 0⟩, ⟨1, 0⟩)]⟩

theorem pair_accepted : pair.Accepted Ψ all .maximal where
  admissible :=
    { nonempty := by simp [pair]
      complementary := by
        intro l hl
        simp only [pair, List.mem_singleton] at hl
        subst hl
        exact ⟨_, _, rfl, rfl, trivial, minusCX_plusCA⟩
      disjoint := by decide
      connected := by
        intro n hn
        simp only [pair, List.length_cons, List.length_nil] at hn
        match n, hn with
        | 0, _ => exact .refl 0
        | 1, _ => exact .single ⟨_, List.mem_singleton.mpr rfl, Or.inl ⟨rfl, rfl⟩⟩ }
  solvable := ⟨fun _ => .symbol .a, by
    intro q hq
    have hq' : q = (.var (slot 0 0), .symbol .a) := List.mem_singleton.1 hq
    subst hq'
    rfl⟩
  complete := by
    intro o x hx hreq
    obtain ⟨n, k⟩ := o
    match n, k, hx with
    | 0, 0, _ => decide
    | 0, 1, hx =>
        have h : pair.literal Ψ ⟨0, 1⟩ = some plusEX := rfl
        rw [h] at hx
        cases hx
        exact absurd hreq.2 not_hasPartner_Ψ_pos_e
    | 0, k + 2, hx => simp [pair, literal, item, Ψ, clauseCE] at hx
    | 1, 0, _ => decide
    | 1, k + 1, hx => simp [pair, literal, item, Ψ] at hx
    | n + 2, k, hx => simp [pair, literal, item] at hx

/-- The resolvent of `pair` is `[+e(a)]`. -/
theorem pair_resolvent : pair.resolvent Ψ = [.literal plusEA] := by
  have hX := unifier_slot_clauseCE pair_accepted (n := 0) (i := .ce) rfl rfl hasPartner_minusCX
    (fun _ _ _ => arg_of_complementary_minusCX)
  have h : ∀ μ : Nat → Term Sym,
      pair.resolventWith Ψ μ = [.literal (plusEX.subst fun y => μ (slot 0 y))] := fun _ => rfl
  rw [resolvent, h, plusEX_subst hX]

/-- The class of `pair`. -/
noncomputable def pairClass : Execution Ψ all .maximal :=
  Execution.mk Ψ all .maximal pair pair_accepted

theorem resolvent_rep_pairClass :
    (Execution.rep Ψ all .maximal pairClass).resolvent Ψ = [.literal plusEA] :=
  resolvent_rep_of pair_accepted (fun _ => rfl) pair_resolvent

/-- **(L1) fails.** In the class of `pair`, the unlinked `+e(X)` is complementary to `−e(b)`,
while the item at its place in the resolvent is `+e(a)`, complementary to no literal of `Ψ'`. -/
theorem not_keepsPartners : ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro h
  have hacc := Execution.rep_accepted Ψ all .maximal pairClass
  obtain ⟨e⟩ := Execution.isomorphic_rep Ψ all .maximal pair pair_accepted
  have hn : (Execution.rep Ψ all .maximal pairClass).instances[e.toFun 0]? = some .ce :=
    (e.label 0 (by decide)).trans rfl
  have hlit : (Execution.rep Ψ all .maximal pairClass).literal Ψ ⟨e.toFun 0, 1⟩ = some plusEX :=
    literal_eq_some.2 (item_eq_some.2 ⟨.ce, hn, rfl⟩)
  have hun :
      (⟨e.toFun 0, 1⟩ : Occurrence) ∈ (Execution.rep Ψ all .maximal pairClass).unlinked Ψ := by
    refine mem_unlinked.2 ⟨mem_occurrences_of_item_eq_some (literal_eq_some.1 hlit), fun he => ?_⟩
    obtain ⟨a, ha, -, ha'⟩ := hacc.admissible.hasPartner_of_mem_endpoints he
    rw [hlit] at ha
    cases ha
    exact not_hasPartner_Ψ_pos_e ha'
  obtain ⟨p, hp⟩ := List.mem_iff_getElem?.1 hun
  have hres := getElem?_resolventWith_literal
    (μ := ((Execution.rep Ψ all .maximal pairClass).unifier Ψ).getD Term.var) hp hlit
  have hX := unifier_slot_clauseCE hacc hn rfl hasPartner_minusCX
    (fun _ _ _ => arg_of_complementary_minusCX)
  rw [plusEX_subst hX] at hres
  obtain ⟨j, k, y, hy, hc⟩ := h pairClass p _ plusEX plusEA hp hlit hres trivial
    ⟨.eb, 0, minusEB, rfl, plusEX_minusEB⟩
  obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
  exact not_plusEA_minusEB hc

/-- The single instance of `[+e(b)]`. -/
def singleEB : Interaction First := ⟨[.eb], []⟩

/-- **(L2) holds.** The only literal of `Ψ'` is `−e(b)`, and the class of `[+e(b)]` alone has
resolvent `[+e(b)]`. -/
theorem findsPartners : FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro j p s hs _ _ _
  obtain ⟨-, -, rfl⟩ := literal_Ψ' hs
  have hacc : singleEB.Accepted Ψ all .maximal := single_accepted rfl not_hasPartner_Ψ_pos_e
  have hR := resolvent_rep_of hacc (fun _ => rfl) (resolvent_single rfl fun _ => rfl)
  exact ⟨Execution.mk Ψ all .maximal singleEB hacc, 0, plusEB, by simp [hR],
    plusEB_minusEB.symm⟩

/-- **`[+e(a)]` is a resolvent of the staged execution**: the resolvent of the class of `pair`,
alone, is complementary to no literal of the staged programme. -/
theorem staged_has :
    ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
      Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA] := by
  refine exists_class_single (P := staged Ψ' Ψ (Execution.rep Ψ all .maximal))
    (i := Sum.inr pairClass) resolvent_rep_pairClass (fun _ => rfl) ?_
  intro hp
  rcases hasPartner_sumElim.1 hp with ⟨j, k, y, hy, hc⟩ | hp
  · obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
    exact not_plusEA_minusEB hc
  · exact not_hasPartner_Ψ_pos_e (hasPartner_of_resolvents hp)

/-- **`[+e(a)]` is the resolvent of no class of the direct execution.** Its only possible
sources are `+e(X)`, complementary to `−e(b)` and so linked in every class, and `+e(b)`, which
has no instance `+e(a)`. -/
theorem direct_lacks (κ : Execution (direct Ψ' Ψ) all .maximal) :
    ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA] := by
  refine not_variant_of_required (fun _ => rfl) ?_ κ
  intro i k y σ hy hb
  cases i with
  | inl j =>
      obtain ⟨-, -, rfl⟩ := literal_Ψ' hy
      exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
  | inr i =>
      rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
      · exact hasPartner_sumElim.2 (Or.inl ⟨.eb, 0, minusEB, rfl, plusEX_minusEB⟩)
      · exact absurd (congrArg Literal.symbol hb) (fun h => nomatch h)
      · exact absurd (congrArg Literal.arg hb) (fun h => nomatch h)

/-- The direct and the staged execution do not have the same resolvents. -/
theorem not_sameResolvents :
    ¬ Execution.SameResolvents (direct Ψ' Ψ) all .maximal
      (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal := by
  intro h
  obtain ⟨κ, hκ⟩ := staged_has
  obtain ⟨κ', hv⟩ := h.2 κ
  exact direct_lacks κ' (hv.symm.trans hκ)

/-- **Row 5 of Table `tab:irredundance`.** (Sep) and (L2) hold, (L1) fails, and `[+e(a)]` is a
resolvent of the staged execution and of no class of the direct execution. -/
theorem row :
    Separated Ψ' Ψ all ∧ ¬ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      (∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
        Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA]) ∧
      ∀ κ : Execution (direct Ψ' Ψ) all .maximal,
        ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal plusEA] :=
  ⟨separated, not_keepsPartners, findsPartners, staged_has, direct_lacks⟩

end KeepsPartnersFails

/-! ## Only (L2) fails -/

namespace FindsPartnersFails

/-- The clauses of `Ψ`. -/
inductive First where
  /-- `[−c(X), +e(X)]` -/
  | ce
  /-- `[+c(a)]` -/
  | ca
  deriving DecidableEq, Repr

/-- The clauses of `Ψ'`. -/
inductive Rest where
  /-- `[−e(b)]` -/
  | eb
  /-- `[−e(a)]` -/
  | ea
  /-- `[d]` -/
  | d
  deriving DecidableEq, Repr

/-- `Ψ = [−c(X), +e(X)] + [+c(a)]`. -/
def Ψ : First → Clause Sym
  | .ce => clauseCE
  | .ca => [.literal plusCA]

/-- `Ψ' = [−e(b)] + [−e(a)] + [d]`. -/
def Ψ' : Rest → Clause Sym
  | .eb => [.literal minusEB]
  | .ea => [.literal minusEA]
  | .d => [.term (.symbol .d)]

/-- The literals of `Ψ`. -/
theorem literal_Ψ {i : First} {k : Nat} {y : Literal Sym} (h : (Ψ i)[k]? = some (.literal y)) :
    (i = .ce ∧ k = 0 ∧ y = minusCX) ∨ (i = .ce ∧ k = 1 ∧ y = plusEX) ∨
      (i = .ca ∧ k = 0 ∧ y = plusCA) := by
  cases i <;> rcases k with _ | _ | k <;> simp [Ψ, clauseCE] at h <;> subst h <;> simp

/-- The literals of `Ψ'`. -/
theorem literal_Ψ' {j : Rest} {k : Nat} {y : Literal Sym}
    (h : (Ψ' j)[k]? = some (.literal y)) :
    (j = .eb ∧ k = 0 ∧ y = minusEB) ∨ (j = .ea ∧ k = 0 ∧ y = minusEA) := by
  cases j <;> rcases k with _ | k <;> simp [Ψ'] at h <;> subst h <;> simp

theorem hasPartner_minusCX : HasPartner Ψ minusCX := ⟨.ca, 0, plusCA, rfl, minusCX_plusCA⟩

/-- The literals of `Ψ` complementary to `−c(X)` have argument `a`. -/
theorem arg_of_complementary_minusCX {j : First} {k : Nat} {y : Literal Sym}
    (h : (Ψ j)[k]? = some (.literal y)) (hc : minusCX.Complementary y) : y.arg = .symbol .a := by
  rcases literal_Ψ h with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd rfl hc.1
  · exact absurd hc.2.1 (fun h => nomatch h)
  · rfl

/-- No literal of `Ψ` is complementary to a positive literal of `e`. -/
theorem not_hasPartner_Ψ_pos_e {t : Term Sym} : ¬ HasPartner Ψ ⟨.pos, .e, t⟩ := by
  rintro ⟨j, k, y, hy, hc⟩
  rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · exact absurd hc.2.1 (fun h => nomatch h)
  · exact absurd rfl hc.1
  · exact absurd rfl hc.1

/-- **Every literal of the resolvent of an accepted interaction over `Ψ` is `+e(a)`.** The
literals `−c(X)` and `+c(a)` are complementary to each other, so they are linked; the unlinked
`+e(X)` shows `+e(a)`. -/
theorem resolvent_literal {δ : Interaction First} (hδ : δ.Accepted Ψ all .maximal) {p : Nat}
    {b : Literal Sym} (h : (δ.resolvent Ψ)[p]? = some (.literal b)) : b = plusEA := by
  obtain ⟨u, hu, y, hy, rfl⟩ := exists_unlinked_of_resolvent h
  have hnp := not_hasPartner_of_unlinked hδ hu hy
  obtain ⟨i, hi, hk⟩ := item_eq_some.1 (literal_eq_some.1 hy)
  rcases literal_Ψ hk with ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩ | ⟨rfl, -, rfl⟩
  · exact absurd hasPartner_minusCX hnp
  · exact plusEX_subst (unifier_slot_clauseCE hδ hi rfl hasPartner_minusCX
      (fun _ _ _ => arg_of_complementary_minusCX))
  · exact absurd ⟨.ce, 0, minusCX, rfl, minusCX_plusCA.symm⟩ hnp

/-- **(Sep) holds.** -/
theorem separated : Separated Ψ' Ψ all := by
  intro i p a ha _ hΨ hΨ'
  obtain ⟨j, k, y, hy, hc⟩ := hΨ'
  rcases literal_Ψ ha with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
  · rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd hc.2.1 (fun h => nomatch h)
  · exact not_hasPartner_Ψ_pos_e hΨ
  · rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd hc.2.1 (fun h => nomatch h)

/-- **(L1) holds.** Every literal of a resolvent is `+e(a)`, complementary to `−e(a)`. -/
theorem keepsPartners : KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro κ p u r a _ _ ha _ _
  rw [resolvent_literal (Execution.rep_accepted Ψ all .maximal κ) ha]
  exact ⟨.ea, 0, minusEA, rfl, plusEA_minusEA⟩

/-- No literal of the resolvent of a class of `Ψ` is complementary to `−e(b)`. -/
theorem not_hasPartner_resolvents_minusEB :
    ¬ HasPartner (fun κ => (Execution.rep Ψ all .maximal κ).resolvent Ψ) minusEB := by
  rintro ⟨κ, k, y, hy, hc⟩
  rw [resolvent_literal (Execution.rep_accepted Ψ all .maximal κ) hy] at hc
  exact not_plusEA_minusEB hc.symm

/-- **(L2) fails at `−e(b)`.** It has the complementary literal `+e(X)` in `Ψ`, none in `Ψ'`,
and none in the resolvents of the classes of `Ψ`. -/
theorem not_findsPartners : ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all := by
  intro h
  refine not_hasPartner_resolvents_minusEB (h .eb 0 minusEB rfl trivial ?_
    ⟨.ce, 1, plusEX, rfl, plusEX_minusEB.symm⟩)
  rintro ⟨j, k, y, hy, hc⟩
  rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd rfl hc.1

/-- **`[−e(b)]` is a resolvent of the staged execution**: the clause `[−e(b)]` of `Ψ'`, alone,
is complementary to no literal of the staged programme. -/
theorem staged_has :
    ∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
      Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB] := by
  refine exists_class_single (P := staged Ψ' Ψ (Execution.rep Ψ all .maximal))
    (i := Sum.inl Rest.eb) rfl (fun _ => rfl) ?_
  intro hp
  rcases hasPartner_sumElim.1 hp with ⟨j, k, y, hy, hc⟩ | hp
  · rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact absurd rfl hc.1
  · exact not_hasPartner_resolvents_minusEB hp

/-- **`[−e(b)]` is the resolvent of no class of the direct execution.** Its only possible
source is the literal `−e(b)` itself, complementary to `+e(X)` and so linked in every class. -/
theorem direct_lacks (κ : Execution (direct Ψ' Ψ) all .maximal) :
    ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB] := by
  refine not_variant_of_required (fun _ => rfl) ?_ κ
  intro i k y σ hy hb
  cases i with
  | inl j =>
      rcases literal_Ψ' hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact hasPartner_sumElim.2 (Or.inr ⟨.ce, 1, plusEX, rfl, plusEX_minusEB.symm⟩)
      · exact absurd (congrArg Literal.arg hb) (fun h => nomatch h)
  | inr i =>
      rcases literal_Ψ hy with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
      · exact absurd (congrArg Literal.symbol hb) (fun h => nomatch h)
      · exact absurd (congrArg Literal.sign hb) (fun h => nomatch h)
      · exact absurd (congrArg Literal.symbol hb) (fun h => nomatch h)

/-- The direct and the staged execution do not have the same resolvents. -/
theorem not_sameResolvents :
    ¬ Execution.SameResolvents (direct Ψ' Ψ) all .maximal
      (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal := by
  intro h
  obtain ⟨κ, hκ⟩ := staged_has
  obtain ⟨κ', hv⟩ := h.2 κ
  exact direct_lacks κ' (hv.symm.trans hκ)

/-- **Row 6 of Table `tab:irredundance`.** (Sep) and (L1) hold, (L2) fails, and `[−e(b)]` is a
resolvent of the staged execution and of no class of the direct execution. -/
theorem row :
    Separated Ψ' Ψ all ∧ KeepsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      ¬ FindsPartners Ψ' Ψ (Execution.rep Ψ all .maximal) all ∧
      (∃ κ : Execution (staged Ψ' Ψ (Execution.rep Ψ all .maximal)) all .maximal,
        Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB]) ∧
      ∀ κ : Execution (direct Ψ' Ψ) all .maximal,
        ¬ Clause.Variant (Execution.resolvent _ all .maximal κ) [.literal minusEB] :=
  ⟨separated, keepsPartners, not_findsPartners, staged_has, direct_lacks⟩

end FindsPartnersFails

end Irredundance

end Examples

end TranscendentalSyntax
