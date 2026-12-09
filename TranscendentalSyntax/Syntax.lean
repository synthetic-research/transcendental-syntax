/-!
# Eng–Seiller (2022), §2.2: source stellar syntax

An independent mathematical signature, not an encoding of the retained
legacy binary term algebra `TranscendentalSyntax.Term`.

Source: Eng and Seiller, *Multiplicative Linear Logic from a
Resolution-Based Tile System*, arXiv:2207.08465v1, Definitions 2.1–2.6.
The paper permits colours nested inside rays, arbitrary symbol arities,
finite indexed stars (including repeated rays), and countably indexed
constellations (including repeated stars). All four features are
primitive here; no "all rays must have a polarised head" assumption.

Also: equal stars have equal rays at positions matched by `Fin.cast`
(`RawStar.ray_cast`, moved here from `StagedExecutionExpansion` by
#58 record 7540818610).
-/

namespace TranscendentalSyntax.SourceStellar

/-- A countable signature is coded by natural-number symbol identities;
    `arity` covers plain and signed symbols via their underlying symbol.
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

/-- Substituting each variable by itself changes nothing. -/
theorem subst_var {σ : Signature} (t : Term σ) :
    subst (fun x => .var x) t = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => subst (fun x => .var x) (args i)) =
        Term.app head args
      exact congrArg (Term.app head) (funext ih)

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
      change Term.app head (fun i => rename τ (rename ρ (args i))) =
        Term.app head (fun i => rename (τ ∘ ρ) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

end Term

/-- Bijections of variable names, expressed with both inverses to avoid
    assuming a potentially non-invertible substitution is alpha-renaming. -/
structure VariablePermutation where
  forward : Nat → Nat
  backward : Nat → Nat
  leftInv : ∀ x, backward (forward x) = x
  rightInv : ∀ x, forward (backward x) = x

namespace VariablePermutation

def identity : VariablePermutation where
  forward := id
  backward := id
  leftInv := by intro x; rfl
  rightInv := by intro x; rfl

def symm (ρ : VariablePermutation) : VariablePermutation where
  forward := ρ.backward
  backward := ρ.forward
  leftInv := ρ.rightInv
  rightInv := ρ.leftInv

def trans (ρ τ : VariablePermutation) : VariablePermutation where
  forward := τ.forward ∘ ρ.forward
  backward := ρ.backward ∘ τ.backward
  leftInv := by
    intro x
    change ρ.backward (τ.backward (τ.forward (ρ.forward x))) = x
    rw [τ.leftInv, ρ.leftInv]
  rightInv := by
    intro x
    change τ.forward (ρ.forward (ρ.backward (τ.backward x))) = x
    rw [ρ.rightInv, τ.rightInv]

/-- The transposition of two variables, as a function. -/
private def swapFun (a b x : Nat) : Nat :=
  if x = a then b else if x = b then a else x

private theorem swapFun_swapFun (a b x : Nat) : swapFun a b (swapFun a b x) = x := by
  unfold swapFun
  by_cases h1 : x = a <;> by_cases h2 : x = b <;> by_cases h3 : b = a <;> simp_all

/-- The transposition of two variables. -/
private def swap (a b : Nat) : VariablePermutation where
  forward := swapFun a b
  backward := swapFun a b
  leftInv := swapFun_swapFun a b
  rightInv := swapFun_swapFun a b

/-- **A finite partial bijection of the variables extends to a permutation of
    all of them.** The pairs of `L` agree in their first components exactly
    when they agree in their second ones. -/
theorem exists_extending :
    ∀ L : List (Nat × Nat), (∀ p ∈ L, ∀ q ∈ L, p.1 = q.1 ↔ p.2 = q.2) →
      ∃ ρ : VariablePermutation, ∀ p ∈ L, ρ.forward p.1 = p.2
  | [], _ => ⟨identity, fun _ h => nomatch h⟩
  | (a, b) :: L, hL => by
    obtain ⟨ρ, hρ⟩ := exists_extending L fun p hp q hq =>
      hL p (List.mem_cons_of_mem _ hp) q (List.mem_cons_of_mem _ hq)
    by_cases hold : ∃ q ∈ L, q.1 = a
    · obtain ⟨q, hq, hqa⟩ := hold
      have hqb : q.2 = b :=
        (hL q (List.mem_cons_of_mem _ hq) (a, b) List.mem_cons_self).mp hqa
      refine ⟨ρ, fun p hp => ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · change ρ.forward a = b
        rw [← hqa, hρ q hq, hqb]
      · exact hρ p hp
    · refine ⟨ρ.trans (swap (ρ.forward a) b), fun p hp => ?_⟩
      change swapFun (ρ.forward a) b (ρ.forward p.1) = p.2
      rcases List.mem_cons.mp hp with rfl | hp
      · simp [swapFun]
      · have hpa : p.1 ≠ a := fun h => hold ⟨p, hp, h⟩
        have h1 : p.2 ≠ ρ.forward a := by
          rw [← hρ p hp]
          intro h
          apply hpa
          have := congrArg ρ.backward h
          rwa [ρ.leftInv, ρ.leftInv] at this
        have h2 : p.2 ≠ b := fun h =>
          hpa ((hL p (List.mem_cons_of_mem _ hp) (a, b) List.mem_cons_self).mpr h)
        rw [hρ p hp]
        simp [swapFun, h1, h2]

end VariablePermutation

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
  ∃ ρ : VariablePermutation, renameStar ρ.forward a = b

theorem alphaEq_refl {σ : Signature} {n : Nat}
    (a : Star σ n) : AlphaEq a a :=
  ⟨VariablePermutation.identity, renameStar_id a⟩

theorem alphaEq_symm {σ : Signature} {n : Nat}
    {a b : Star σ n} (h : AlphaEq a b) : AlphaEq b a := by
  obtain ⟨ρ, hρ⟩ := h
  refine ⟨ρ.symm, ?_⟩
  change renameStar ρ.backward b = a
  rw [← hρ, renameStar_comp]
  have hid : (ρ.backward ∘ ρ.forward) = id := by
    funext x
    exact ρ.leftInv x
  rw [hid]
  exact renameStar_id a

theorem alphaEq_trans {σ : Signature} {n : Nat}
    {a b c : Star σ n}
    (hab : AlphaEq a b) (hbc : AlphaEq b c) : AlphaEq a c := by
  obtain ⟨ρ, hρ⟩ := hab
  obtain ⟨τ, hτ⟩ := hbc
  refine ⟨ρ.trans τ, ?_⟩
  change renameStar (τ.forward ∘ ρ.forward) a = c
  rw [← renameStar_comp, hρ]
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


/-- The quotient-level star presented by a raw finite indexed star. -/
def alphaClassOfRaw {σ : Signature}
    (s : RawStar σ) : IndexedAlphaStar σ :=
  ⟨s.1, Quotient.mk (alphaSetoid σ s.1) s.2⟩

/-- Every concrete constellation presentation induces a countably
    indexed constellation of alpha-classes. A later theorem must show
    that source dependency/diagram semantics are independent of
    *which* presentation of these classes is chosen. -/
def quotientOfRaw {σ : Signature}
    (Φ : RawConstellation σ) : Constellation σ :=
  fun i => (Φ i).map alphaClassOfRaw

/-! ## Rays of equal stars -/

section RayCast

variable {σ : Signature}

/-- **Equal stars have equal rays at matched positions.** -/
theorem RawStar.ray_cast {s t : RawStar σ} (h : s = t) (k : Fin s.1) :
    t.2 (Fin.cast (congrArg Sigma.fst h) k) = s.2 k := by
  subst h
  rfl

end RayCast

end TranscendentalSyntax.SourceStellar
