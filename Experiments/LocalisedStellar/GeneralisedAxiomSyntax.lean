import TranscendentalSyntax.ProofStructures
import Experiments.LocalisedStellar.StarPolycategoryLaws

/-!
# The localised stellar model: the syntax of the calculus G of generalised axioms

**The calculus G** (`GDeriv`). Sequents are lists of formulas, as in the library's `Derivation`.
The rules are the library's, with the generalised axiom in place of the axiom, and cut in place of
MIX.
- **Generalised axiom** (`GAxiom`). A list of entries (`GEntry`): a sign `s`, an atom index `i`
  and a variable `z`. Each entry is the literal `Xᵢ` when `s` is `+`, `Xᵢ^⊥` when it is `−`
  (`lit`). The axiom concludes its literals (`GAxiom.sequent`) and carries its variables. Its
  conditions are that
  - the entries of one variable have one atom index (`GAxiom.index`);
  - at most one of them is positive (`GAxiom.positive`);
  - some variable has a positive and a negative entry (`GAxiom.polar`).
- **⅋, ⊗ and adjacent exchange**, as in `Derivation`; and **cut**. A cut-free derivation is
  `GDeriv.CutFree`.
- **The degree of a derivation** (`GDeriv.degree`) is the sum of `|axiom| − 2` over its axioms.
- **The axiom `⊢ Xᵢ, Xᵢ^⊥`**, with one variable (`binaryAxiom`, `binaryAxiom_gAxiom`), and **the
  adjacent exchange** as an isomorphism of lists (`exchIso`), the permutation that the exchange
  rule performs.

All of this is syntax: no constellation and no execution. The module imports only the library's
formulas (`ProofStructures`) and the isomorphisms of lists
(`LocalisedStellar.StarPolycategoryLaws`), so G's proof theory can be stated over it without the
model's execution. That the degree is the defect of the conclusion, MLL in G, and G's stellar
interpretation are in `LocalisedStellar.GeneralisedAxioms`; what G proves is in
`LocalisedStellar.GeneralisedAxiomProvability`.

In the localised stellar model ((V0) in #58, C3). Like the rest of the model, this is an
experimental alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the
established reconstruction in the main library. The calculus G is not in the sources: its axioms
are read off the model's sign test.

**Moved, unchanged** (#58, C3, promotion package 8, PR 8A). These declarations were in
`LocalisedStellar.GeneralisedAxioms` (promotion package 7, PR 7A), with the same names,
statements, docstrings and proofs; `exchIso` was in its interpretation section. They come from the
probe `Probe/PolycategoryGenAxioms.lean` of branch `research/c3-v0-multiplicative` at d10a4f5,
whose changes are listed in `LocalisedStellar.GeneralisedAxioms`.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of the library's
`ProofStructures` and of `LocalisedStellar.StarPolycategoryLaws`, through their definitions
(`Formula`, `ListIso`).

**Scope.** Syntax only: MLL formulas without units, the calculus G and its degree. No semantics is
stated here.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-! ## Generalised axioms -/

section Axioms

/-- **A literal**: `Xᵢ` for `+`, `Xᵢ^⊥` for `−`. -/
def lit : Bool → Nat → Formula
  | true, i => .atom i
  | false, i => .negAtom i

/-- **An entry of a generalised axiom**: the sign of its literal, its atom index, its variable. -/
abbrev GEntry : Type := Bool × Nat × Nat

/-- **A generalised axiom**: entries whose variables have one atom index each, are positive at most
once each, and of which one is both positive and negative. -/
structure GAxiom (e : List GEntry) : Prop where
  index : ∀ c ∈ e, ∀ c' ∈ e, c.2.2 = c'.2.2 → c.2.1 = c'.2.1
  positive : e.Pairwise fun c c' => c.2.2 = c'.2.2 → c.1 = true → c'.1 = true → False
  polar : ∃ i z, (true, i, z) ∈ e ∧ (false, i, z) ∈ e

/-- **The conclusion of a generalised axiom**: the literals of its entries. -/
def GAxiom.sequent (e : List GEntry) : List Formula := e.map fun c => lit c.1 c.2.1

variable {e : List GEntry}

theorem gSequent_length : (GAxiom.sequent e).length = e.length := List.length_map _

end Axioms

/-! ## The calculus -/

section Calculus

/-- **The derivations with generalised axioms**: the library's rules (`Derivation`), with the
generalised axiom in place of the axiom and cut in place of MIX. -/
inductive GDeriv : List Formula → Type where
  | ax (e : List GEntry) : GAxiom e → GDeriv (GAxiom.sequent e)
  | par {A B : Formula} {Γ : List Formula} : GDeriv (A :: B :: Γ) → GDeriv (.par A B :: Γ)
  | tensor {A B : Formula} {Γ Δ : List Formula} :
      GDeriv (A :: Γ) → GDeriv (B :: Δ) → GDeriv (.tensor A B :: (Γ ++ Δ))
  | exch (Γ : List Formula) {A B : Formula} {Δ : List Formula} :
      GDeriv (Γ ++ A :: B :: Δ) → GDeriv (Γ ++ B :: A :: Δ)
  | cut {A : Formula} {Γ Δ : List Formula} :
      GDeriv (A :: Γ) → GDeriv (A.dual :: Δ) → GDeriv (Γ ++ Δ)

/-- **The degree of a derivation**: the sum of `|axiom| − 2` over its axioms. -/
def GDeriv.degree : {Γ : List Formula} → GDeriv Γ → Int
  | _, .ax e _ => (e.length : Int) - 2
  | _, .par d => d.degree
  | _, .tensor d d' => d.degree + d'.degree
  | _, .exch _ d => d.degree
  | _, .cut d d' => d.degree + d'.degree

/-- **A cut-free derivation.** -/
def GDeriv.CutFree : {Γ : List Formula} → GDeriv Γ → Prop
  | _, .ax _ _ => True
  | _, .par d => d.CutFree
  | _, .tensor d d' => d.CutFree ∧ d'.CutFree
  | _, .exch _ d => d.CutFree
  | _, .cut _ _ => False

/-- **The axiom `⊢ Xᵢ, Xᵢ^⊥`**, with one variable. -/
def binaryAxiom (i : Nat) : List GEntry := [(true, i, 0), (false, i, 0)]

theorem binaryAxiom_gAxiom (i : Nat) : GAxiom (binaryAxiom i) where
  index := by
    intro c hc c' hc' _
    simp only [binaryAxiom, List.mem_cons, List.not_mem_nil, or_false] at hc hc'
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;> rfl
  positive := by simp [binaryAxiom]
  polar := ⟨i, 0, by simp [binaryAxiom], by simp [binaryAxiom]⟩

end Calculus

/-! ## The adjacent exchange -/

/-- The adjacent exchange. -/
def exchIso (Γ : List Formula) (A B : Formula) (Δ : List Formula) :
    ListIso (Γ ++ A :: B :: Δ) (Γ ++ B :: A :: Δ) :=
  (ListIso.swap Γ [A] [B] Δ).cast (by simp) (by simp)

end TranscendentalSyntax.MLL.LocalisedStellar
