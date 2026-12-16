import TranscendentalSyntax.Composition.Hiding.SymmetricAcceptance
import TranscendentalSyntax.Composition.Hiding.SymmetricFiniteness
import TranscendentalSyntax.Terms.FiniteUnification
import TranscendentalSyntax.Terms.TotalExecutableUnifier

/-!
# Finite equations and principal symmetric solutions

A finite covering list of ports induces a finite list of equations. Its
order, duplicate entries and choice are immaterial to the solution
predicate. The equivalence is stated for presentations with literal
values on linked endpoints; arbitrary raw matchings may violate this.
In particular every solvable presentation satisfies the endpoint
condition. The solver is the existing certified finite solver, not a
new unification algorithm. Classical choice of enumeration and symbol
equality here establishes existence, not an executable solver on
arbitrary proposition-valued matching relations.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Symmetric.Presentation

variable {C : Type u} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol}

/-- Every link joins literal values. This condition is independent of
the existence of a common solution. -/
def LiteralLinks (D : Presentation X) : Prop :=
  ∀ p q, D.linked p q → ∃ a b : Literal Symbol,
    D.value p = .literal a ∧ D.value q = .literal b

theorem Solves.literalLinks {D : Presentation X} {μ : Nat → Term Symbol}
    (h : D.Solves μ) : D.LiteralLinks := by
  intro p q hpq
  obtain ⟨a, b, ha, hb, _⟩ := h p q hpq
  exact ⟨a, b, ha, hb⟩

/-- An ordered pair of ports contributes an equation exactly when linked
and both values are literals. Both orientations may be enumerated. -/
noncomputable def equationAt (D : Presentation X)
    (p q : Family.Ports X D.family) : Option (FiniteUnification.Equation Symbol) := by
  classical
  exact if D.linked p q then
    (D.value p).literal?.bind fun a =>
      (D.value q).literal?.map fun b =>
        (a.arg.rename (slot p.1.val), b.arg.rename (slot q.1.val))
  else none

theorem equationAt_eq_some_iff (D : Presentation X)
    (p q : Family.Ports X D.family) (e : FiniteUnification.Equation Symbol) :
    D.equationAt p q = some e ↔
      D.linked p q ∧ ∃ a b : Literal Symbol, D.value p = .literal a ∧
        D.value q = .literal b ∧
        (a.arg.rename (slot p.1.val), b.arg.rename (slot q.1.val)) = e := by
  classical
  by_cases hl : D.linked p q
  · cases hp : D.value p <;> cases hq : D.value q <;>
      simp [equationAt, hl, hp, hq]
  · simp [equationAt, hl]

/-- Use any covering list of the actual ports. No enumeration enters
the definition of a presentation or of its arrows. -/
noncomputable def equationsFrom (D : Presentation X)
    (L : List (Family.Ports X D.family)) : List (FiniteUnification.Equation Symbol) :=
  L.flatMap fun p => L.filterMap (D.equationAt p)

theorem mem_equationsFrom_iff (D : Presentation X)
    (L : List (Family.Ports X D.family)) (hL : ∀ p, p ∈ L)
    (e : FiniteUnification.Equation Symbol) :
    e ∈ D.equationsFrom L ↔ ∃ p q, D.equationAt p q = some e := by
  constructor
  · intro h
    obtain ⟨p, _, hp⟩ := List.mem_flatMap.mp h
    obtain ⟨q, _, hq⟩ := List.mem_filterMap.mp hp
    exact ⟨p, q, hq⟩
  · rintro ⟨p, q, hq⟩
    exact List.mem_flatMap.mpr ⟨p, hL p, List.mem_filterMap.mpr ⟨q, hL q, hq⟩⟩

theorem solves_equationsFrom_iff (D : Presentation X)
    (L : List (Family.Ports X D.family)) (hL : ∀ p, p ∈ L)
    (hl : D.LiteralLinks) (μ : Nat → Term Symbol) :
    FiniteUnification.Solves (D.equationsFrom L) μ ↔ D.Solves μ := by
  constructor
  · intro h p q hpq
    obtain ⟨a, b, ha, hb⟩ := hl p q hpq
    let e := (a.arg.rename (slot p.1.val), b.arg.rename (slot q.1.val))
    have he : D.equationAt p q = some e :=
      (D.equationAt_eq_some_iff p q e).mpr ⟨hpq, a, b, ha, hb, rfl⟩
    exact ⟨a, b, ha, hb, h e ((D.mem_equationsFrom_iff L hL e).mpr ⟨p, q, he⟩)⟩
  · intro h e he
    obtain ⟨p, q, hpq⟩ := (D.mem_equationsFrom_iff L hL e).mp he
    obtain ⟨hl', a, b, ha, hb, hab⟩ := (D.equationAt_eq_some_iff p q e).mp hpq
    obtain ⟨a', b', ha', hb', hs⟩ := h p q hl'
    have hea : a' = a := Item.literal.inj (ha'.symm.trans ha)
    have heb : b' = b := Item.literal.inj (hb'.symm.trans hb)
    subst a'
    subst b'
    rw [← hab]
    exact hs

/-- Principality phrased solely in terms of the independent symmetric
solution predicate. The universal factor is on the whole substitution. -/
def Principal (D : Presentation X) (μ : Nat → Term Symbol) : Prop :=
  D.Solves μ ∧ ∀ ν, D.Solves ν → FiniteUnification.FactorsThrough ν μ

theorem principal_equationsFrom_iff (D : Presentation X)
    (L : List (Family.Ports X D.family)) (hL : ∀ p, p ∈ L)
    (hl : D.LiteralLinks) (μ : Nat → Term Symbol) :
    FiniteUnification.Principal (D.equationsFrom L) μ ↔ D.Principal μ := by
  have h := D.solves_equationsFrom_iff L hL hl
  exact ⟨fun hp => ⟨(h μ).mp hp.1, fun ν hn => hp.2 ν ((h ν).mpr hn)⟩,
    fun hp => ⟨(h μ).mpr hp.1, fun ν hn => hp.2 ν ((h ν).mp hn)⟩⟩

/-- The certified first-order solver supplies a principal solution of
every solvable symmetric presentation. -/
theorem exists_principal {D : Presentation X} (h : D.Solvable) :
    ∃ μ, D.Principal μ := by
  classical
  obtain ⟨ν, hν⟩ := h
  obtain ⟨L, hL⟩ := Family.finite_ports X D.family
  have he := D.solves_equationsFrom_iff L hL hν.literalLinks
  cases TotalExecutableUnifier.solve (D.equationsFrom L) with
  | solved μ cert =>
    exact ⟨μ, (D.principal_equationsFrom_iff L hL hν.literalLinks μ).mp cert.principal⟩
  | impossible refutation =>
    exact False.elim (refutation ν ((he ν).mpr hν))

end Symmetric.Presentation

end TranscendentalSyntax
