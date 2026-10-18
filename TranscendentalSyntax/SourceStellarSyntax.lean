import Lean

/-!
# Eng–Seiller (2022), §2.2: source stellar syntax

An independent mathematical signature, not an encoding of the existing
\`TranscendentalSyntax.Term\`, \`Ray\`, \`Star\`, or \`OccurrenceDiagram\`.

Source: Eng and Seiller, *Multiplicative Linear Logic from a
Resolution-Based Tile System*, arXiv:2207.08465v1, Definitions 2.1–2.6.
The paper permits colours nested inside rays, arbitrary symbol arities,
finite indexed stars (including repeated rays), and countably indexed
constellations (including repeated stars). All four features are
primitive here; no "all rays must have a polarised head" assumption.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A countable signature is coded by natural-number symbol identities;
    \`arity\` covers plain and signed symbols via their underlying symbol.
    The colours are the selected underlying function symbols. Variables
    likewise range over natural numbers (Definition 2.1). -/
structure Signature where
  arity : Nat → Nat
  colourable : Nat → Prop

/-- Plain symbols and the two polarities of a colour are *disjoint
    constructors*, as required by Definition 2.1. -/
inductive Head (σ : Signature) where
  | plain (f : Nat)
  | colour (positive : Bool) (f : Nat) (h : σ.colourable f)

namespace Head

def underlying {σ : Signature} : Head σ → Nat
  | .plain f => f
  | .colour _ f _ => f

def arity {σ : Signature} (s : Head σ) : Nat :=
  σ.arity s.underlying

/-- Opposite polarity on colours; ordinary function symbols stay fixed. -/
def opposite {σ : Signature} : Head σ → Head σ
  | .plain f => .plain f
  | .colour pol f h => .colour (!pol) f h

theorem opposite_involutive {σ : Signature} (s : Head σ) :
    opposite (opposite s) = s := by
  cases s with
  | plain f => rfl
  | colour p f h => cases p <;> rfl

@[simp] theorem underlying_opposite {σ : Signature} (s : Head σ) :
    (opposite s).underlying = s.underlying := by
  cases s with
  | plain f => rfl
  | colour p f h => rfl

@[simp] theorem arity_opposite {σ : Signature} (s : Head σ) :
    (opposite s).arity = s.arity := by
  simp [arity]

end Head

/-- A general ray is an arity-correct first-order term whose colours
    can occur **anywhere**, including below plain function symbols
    (Definition 2.2). No executable representation is assumed. -/
inductive Term (σ : Signature) where
  | var (x : Nat)
  | app (head : Head σ) (args : Fin head.arity → Term σ)

namespace Term

/-- Flip *all* colour polarities, not only the outermost one. -/
def opposite {σ : Signature} : Term σ → Term σ
  | .var x => .var x
  | .app head args =>
      .app head.opposite (fun i => opposite (args (Fin.cast (Head.arity_opposite head) i)))

/-- Underlying (uncoloured) term; this preserves arity exactly. -/
def underlying {σ : Signature} : Term σ → Term σ
  | .var x => .var x
  | .app head args =>
      .app (.plain head.underlying) (fun i => underlying (args i))

/-- All renamings act uniformly on variables, preserving ray structure,
    positions and internal colours (Notation 2.4). -/
def rename {σ : Signature} (ρ : Nat → Nat) : Term σ → Term σ
  | .var x => .var (ρ x)
  | .app head args => .app head (fun i => rename ρ (args i))

/-- A general first-order substitution, including inside coloured terms. -/
def subst {σ : Signature} (θ : Nat → Term σ) : Term σ → Term σ
  | .var x => θ x
  | .app head args => .app head (fun i => subst θ (args i))

end Term

/-- Finite *indexed* rays, so two equal rays at distinct indices remain
    two distinct ray occurrences (Definition 2.3). -/
abbrev Star (σ : Signature) (n : Nat) := Fin n → Term σ

/-- A variable renaming of a star acts on every indexed ray. -/
def renameStar {σ : Signature} {n : Nat}
    (ρ : Nat → Nat) (s : Star σ n) : Star σ n :=
  fun i => Term.rename ρ (s i)

/-- An indexed star of unspecified finite cardinality. -/
abbrev RawStar (σ : Signature) := Sigma (fun n : Nat => Star σ n)

/-- A constellation is a family whose domain is some subset of the
    countable index set Nat (Definition 2.6). Absence is distinct from
    the **empty star**, and equal stars at distinct indices stay distinct.
    No finiteness assumption is imposed on the support. -/
abbrev RawConstellation (σ : Signature) := Nat → Option (RawStar σ)

/-- Star occurrence identities are determined by the *index*, not
    by structural equality of their rays. -/
def Occurs {σ : Signature} (Φ : RawConstellation σ) (i : Nat) : Prop :=
  (Φ i).isSome

/-- A finite constellation is an indexed family on Fin n; repeated
    equal stars are deliberately retained. -/
abbrev FiniteConstellation (σ : Signature) (n : Nat) :=
  Fin n → RawStar σ

/-- The empty constellation has empty support (Definition 2.6). -/
def emptyConstellation (σ : Signature) : RawConstellation σ :=
  fun _ => none

theorem not_occurs_empty (σ : Signature) (i : Nat) :
    ¬ Occurs (emptyConstellation σ) i := by
  simp [Occurs, emptyConstellation]

/-!
## Definition 2.3 and Convention 2.5: alpha-equivalence

Variable renamings for alpha-equivalence are bijections of the countable
variable supply. This formalises the intended invertible-renaming
equivalence relation on raw finite indexed stars, without forgetting
ray indices or treating the star as a set of ray values.
-/

namespace Term

theorem rename_id {σ : Signature} (t : Term σ) :
    rename id t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      unfold rename
      congr 1
      funext i
      exact ih i

theorem rename_comp {σ : Signature}
    (ρ τ : Nat → Nat) (t : Term σ) :
    rename τ (rename ρ t) = rename (τ ∘ ρ) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      unfold rename
      congr 1
      funext i
      exact ih i

theorem rename_inverse {σ : Signature}
    (ρ : Nat ≃ Nat) (t : Term σ) :
    rename ρ.symm (rename ρ t) = t := by
  rw [rename_comp]
  have hid : (ρ.symm ∘ (ρ : Nat → Nat)) = id := by
    funext x
    exact ρ.symm_apply_apply x
  rw [hid]
  exact rename_id t

end Term

theorem renameStar_id {σ : Signature} {n : Nat}
    (s : Star σ n) : renameStar id s = s := by
  funext i
  exact Term.rename_id (s i)

theorem renameStar_comp {σ : Signature} {n : Nat}
    (ρ τ : Nat → Nat) (s : Star σ n) :
    renameStar τ (renameStar ρ s) =
      renameStar (τ ∘ ρ) s := by
  funext i
  exact Term.rename_comp ρ τ (s i)

/-- Two same-index-shape stars are alpha-equivalent when a bijective
    variable renaming carries all corresponding rays (Convention 2.5). -/
def AlphaEq {σ : Signature} {n : Nat}
    (a b : Star σ n) : Prop :=
  ∃ ρ : Nat ≃ Nat, renameStar ρ a = b

theorem alphaEq_refl {σ : Signature} {n : Nat}
    (a : Star σ n) : AlphaEq a a :=
  ⟨Equiv.refl Nat, renameStar_id a⟩

theorem alphaEq_symm {σ : Signature} {n : Nat}
    {a b : Star σ n} (h : AlphaEq a b) : AlphaEq b a := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨ρ.symm, ?_⟩
  rw [← hρ, renameStar_comp]
  have hid : ((ρ.symm : Nat → Nat) ∘ (ρ : Nat → Nat)) = id := by
    funext x
    exact ρ.symm_apply_apply x
  rw [hid]
  exact renameStar_id a

theorem alphaEq_trans {σ : Signature} {n : Nat}
    {a b c : Star σ n}
    (hab : AlphaEq a b) (hbc : AlphaEq b c) : AlphaEq a c := by
  obtain ⟨ρ, hρ⟩ := hab
  obtain ⟨τ, hτ⟩ := hbc
  refine ⟨ρ.trans τ, ?_⟩
  rw [← hρ] at hτ
  rw [renameStar_comp] at hτ
  exact hτ

def alphaSetoid (σ : Signature) (n : Nat) : Setoid (Star σ n) where
  r := AlphaEq
  iseqv := ⟨alphaEq_refl, (fun h => alphaEq_symm h),
    (fun h₁ h₂ => alphaEq_trans h₁ h₂)⟩

/-- The mathematical star up to bijective alpha-renaming. -/
abbrev AlphaStar (σ : Signature) (n : Nat) :=
  Quotient (alphaSetoid σ n)

abbrev IndexedAlphaStar (σ : Signature) :=
  Sigma (fun n : Nat => AlphaStar σ n)

/-- The countably indexed family of alpha-equivalence classes prescribed
    by Definition 2.6; a separate raw presentation is useful for diagrams
    because individual source ray positions must still be named. -/
abbrev Constellation (σ : Signature) :=
  Nat → Option (IndexedAlphaStar σ)


end TranscendentalSyntax.SourceStellar
