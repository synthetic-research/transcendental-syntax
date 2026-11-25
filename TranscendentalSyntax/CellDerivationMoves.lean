import TranscendentalSyntax.CellNets
import TranscendentalSyntax.CellDerivationPermutation
import TranscendentalSyntax.CoxeterWords

/-!
# Cell derivations: exchange words, o-derivations, and the moves of proof identity

The interface of the proof identity of cell derivations (#58, C3): two derivations placed at an
apart placement have the same cells, up to order, exactly when they are related by exchange moves
and by MLL commutations. This module has definitions only, with the three theorems as
propositions (`ExchangeLayer`, `CommutationLayer`, `ProofIdentity`); its one proof,
`swapAt_eq_coxeter`, identifies the two copies of `swapAt`. `CellDerivationExchange` proves the
exchange layer, `CellDerivationCommutation` the commutation layer, and `CellProofIdentity`
assembles them.

- **Exchanges and words** (`CDeriv.exchAt`, `CDeriv.exchWord`). The exchange at positions `i` and
  `i + 1` is total: it is the identity, up to a cast, when `i + 1` is not a position. A word of
  exchanges acts in functional order, as `Coxeter.swapWord` does.
- **The exchange moves** (`CDeriv.XEquiv`). The Coxeter moves on consecutive exchanges (M3a); an
  exchange of two context positions of one premise moving past ⅋ or ⊗ (M3b); and congruence.
  Sides are typed up to the list identities of `CoxeterWords`, through `CDeriv.cast`. The braid
  move needs `i + 2` to be a position.
- **O-derivations** (`ODeriv`, `ODeriv.cells`, `ODeriv.Of`). Rule trees whose exchanges are
  erased and whose occurrences are named by addresses, with a placed cell at each axiom.
  `ODeriv.Of` says which placement an o-derivation derives, up to order.
- **Erasure** (`CDeriv.erase`). The recursion of `CDeriv.cellsAt`, keeping the rules. Its two
  branches at `[]` are never reached when the placement has the conclusion's length.
- **The commutations** (`ODeriv.Comm`, `ODeriv.StepIn`, `ODeriv.Equiv`). The MLL commutations as
  syntactic patterns (M1), taken in context between two o-derivations of one placement.
- **Proof identity** (`CDeriv.Equiv`). Exchange moves, and one commutation between the two
  erasures.

The generic moves leave out G's two decoration moves, variable renaming (M2) and an exchange into
an axiom (M3c). A placed cell keeps its cell's own conclusion order, so they are symmetries of
G's decorated cells, not of cells in general.

**Sources and labels.** The commutations are those of van Glabbeek and Hughes, *MALL proof nets
identify proofs modulo rule commutation*, arXiv:1609.04693, §4 and Tables 2–3, restricted to the
multiplicatives [reading]. O-derivations are their sequents as labelled forests, with occurrences
named by addresses and a placed cell at each axiom [derived].
-/

namespace TranscendentalSyntax.MLL.CellNets

variable {S : CellSig}

/-! ## Exchanges at any position, and words -/

/-- Layer 2's `swapAt` is the Coxeter one (same equations). -/
theorem swapAt_eq_coxeter {α : Type} : ∀ (n : Nat) (l : List α), swapAt n l = Coxeter.swapAt n l
  | 0, [] | 0, [_] | 0, _ :: _ :: _ | _ + 1, [] => rfl
  | n + 1, a :: l => congrArg (a :: ·) (swapAt_eq_coxeter n l)

/-- **The exchange at positions `i`, `i + 1`**, total:
- `exch (L.take i)` when `i + 1 < L.length`, cast;
- `d`, cast, otherwise. -/
def CDeriv.exchAt (i : Nat) {L : List Formula} (d : CDeriv S L) : CDeriv S (Coxeter.swapAt i L) :=
  if h : i + 1 < L.length then
    (CDeriv.exch (L.take i) (d.cast (Coxeter.take_append_getElem h).symm)).cast
      (Coxeter.swapAt_eq_take_append h).symm
  else d.cast (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm

/-- **A word of exchanges**, in functional order:
`exchWord (i :: V) d = exchAt i (exchWord V d)`. -/
def CDeriv.exchWord : (V : Coxeter.Word) → {L : List Formula} → CDeriv S L →
    CDeriv S (Coxeter.swapWord V L)
  | [], _, d => d
  | i :: V, _, d => (d.exchWord V).exchAt i

/-! ## The exchange moves (M3a), (M3b) -/

/-- **The exchange equivalence**: the Coxeter moves on consecutive exchanges, an exchange of two
context positions moving past ⅋ or ⊗, and congruence. Casts are by list identities on `swapAt`. -/
inductive CDeriv.XEquiv : {L : List Formula} → CDeriv S L → CDeriv S L → Prop
  | refl {L} (d : CDeriv S L) : XEquiv d d
  | symm {L} {d d' : CDeriv S L} : XEquiv d d' → XEquiv d' d
  | trans {L} {d d' d'' : CDeriv S L} : XEquiv d d' → XEquiv d' d'' → XEquiv d d''
  | invol {L} (i : Nat) (d : CDeriv S L) :
      XEquiv (((d.exchAt i).exchAt i).cast (Coxeter.swapAt_swapAt i L)) d
  | braid {L} (i : Nat) (h : i + 2 < L.length) (d : CDeriv S L) :
      XEquiv ((((d.exchAt i).exchAt (i + 1)).exchAt i).cast (Coxeter.swapAt_braid i L h))
        (((d.exchAt (i + 1)).exchAt i).exchAt (i + 1))
  | far {L} (i j : Nat) (h : i + 1 < j) (d : CDeriv S L) :
      XEquiv (((d.exchAt j).exchAt i).cast (Coxeter.swapAt_far h L)) ((d.exchAt i).exchAt j)
  | par {A B : Formula} {Γ : List Formula} (j : Nat) (d : CDeriv S (A :: B :: Γ)) :
      XEquiv (CDeriv.par ((d.exchAt (j + 2)).cast (Coxeter.swapAt_cons₂ j A B Γ)))
        (((CDeriv.par d).exchAt (j + 1)).cast (Coxeter.swapAt_cons j (.par A B) Γ))
  | tensorL {A B : Formula} {Γ Δ : List Formula} (j : Nat) (h : j + 1 < Γ.length)
      (d₁ : CDeriv S (A :: Γ)) (d₂ : CDeriv S (B :: Δ)) :
      XEquiv (CDeriv.tensor ((d₁.exchAt (j + 1)).cast (Coxeter.swapAt_cons j A Γ)) d₂)
        (((CDeriv.tensor d₁ d₂).exchAt (j + 1)).cast (Coxeter.swapAt_tensorL h))
  | tensorR {A B : Formula} {Γ Δ : List Formula} (j : Nat)
      (d₁ : CDeriv S (A :: Γ)) (d₂ : CDeriv S (B :: Δ)) :
      XEquiv (CDeriv.tensor d₁ ((d₂.exchAt (j + 1)).cast (Coxeter.swapAt_cons j B Δ)))
        (((CDeriv.tensor d₁ d₂).exchAt (Γ.length + 1 + j)).cast (Coxeter.swapAt_tensorR j))
  | congrPar {A B : Formula} {Γ : List Formula} {d d' : CDeriv S (A :: B :: Γ)} :
      XEquiv d d' → XEquiv (CDeriv.par d) (CDeriv.par d')
  | congrTensor {A B : Formula} {Γ Δ : List Formula} {d₁ d₁' : CDeriv S (A :: Γ)}
      {d₂ d₂' : CDeriv S (B :: Δ)} :
      XEquiv d₁ d₁' → XEquiv d₂ d₂' → XEquiv (CDeriv.tensor d₁ d₂) (CDeriv.tensor d₁' d₂')
  | congrExch {L} (i : Nat) {d d' : CDeriv S L} : XEquiv d d' → XEquiv (d.exchAt i) (d'.exchAt i)

/-! ## O-derivations: exchanges erased, occurrences named by addresses -/

/-- **An o-derivation** (vGH's sequents as labelled forests, `lit/a2-exchange-v2.md` §1.2, with a
placed cell at each axiom). -/
inductive ODeriv (S : CellSig) where
  | ax (c : S.Cell) (addrs : List Addr)
  | par (x : Addr) (T : ODeriv S)
  | tensor (x : Addr) (T₁ T₂ : ODeriv S)

/-- Its placed cells, left to right. -/
def ODeriv.cells : ODeriv S → List (PCell S)
  | .ax c addrs => [⟨c, addrs⟩]
  | .par _ T => T.cells
  | .tensor _ T₁ T₂ => T₁.cells ++ T₂.cells

/-- **`T` derives the placement `Θ`**, whose order does not matter. -/
inductive ODeriv.Of : ODeriv S → Plc → Prop
  | ax (c : S.Cell) (ws : List Addr) (h : ws.length = (S.concl c).length) :
      Of (.ax c ws) ((S.concl c).zip ws)
  | par {T : ODeriv S} {A B : Formula} {x : Addr} {Θ : Plc} :
      Of T ((A, x.child .l) :: (B, x.child .r) :: Θ) → Of (.par x T) ((.par A B, x) :: Θ)
  | tensor {T₁ T₂ : ODeriv S} {A B : Formula} {x : Addr} {Θ₁ Θ₂ : Plc} :
      Of T₁ ((A, x.child .l) :: Θ₁) → Of T₂ ((B, x.child .r) :: Θ₂) →
        Of (.tensor x T₁ T₂) ((.tensor A B, x) :: (Θ₁ ++ Θ₂))
  | perm {T : ODeriv S} {Θ Θ' : Plc} : Of T Θ → Θ.Perm Θ' → Of T Θ'

/-- **The erasure** of a derivation placed at `ws`: `cellsAt`'s recursion, keeping the rules. -/
def CDeriv.erase : {Γ : List Formula} → CDeriv S Γ → List Addr → ODeriv S
  | _, .ax c, ws => .ax c ws
  | _, .par d, w :: ws => .par w (d.erase (w.child .l :: w.child .r :: ws))
  | _, .tensor (Γ := Γ) d d', w :: ws =>
      .tensor w (d.erase (w.child .l :: ws.take Γ.length))
        (d'.erase (w.child .r :: ws.drop Γ.length))
  | _, .exch Γ d, ws => d.erase (swapAt Γ.length ws)
  | _, .par d, [] => .par (0, []) (d.erase [])                    -- unreachable when lengths match
  | _, .tensor d d', [] => .tensor (0, []) (d.erase []) (d'.erase [])   -- unreachable

/-! ## The commutations (M1) -/

/-- **The MLL commutations**, as syntactic patterns (vGH Tables 2–3;
`lit/a2-exchange-v2.md` §6.1). -/
inductive ODeriv.Comm : ODeriv S → ODeriv S → Prop
  | parPar (x y : Addr) (T : ODeriv S) : Comm (.par x (.par y T)) (.par y (.par x T))
  | tensorPar₁ (x y : Addr) (T₁ T₂ : ODeriv S) :
      Comm (.tensor x (.par y T₁) T₂) (.par y (.tensor x T₁ T₂))
  | tensorPar₂ (x y : Addr) (T₁ T₂ : ODeriv S) :
      Comm (.tensor x T₁ (.par y T₂)) (.par y (.tensor x T₁ T₂))
  | tensorTensor₁₁ (x y : Addr) (T₁ T₂ T₃ : ODeriv S) :
      Comm (.tensor x (.tensor y T₁ T₂) T₃) (.tensor y (.tensor x T₁ T₃) T₂)
  | tensorTensor₁₂ (x y : Addr) (T₁ T₂ T₃ : ODeriv S) :
      Comm (.tensor x (.tensor y T₁ T₂) T₃) (.tensor y T₁ (.tensor x T₂ T₃))
  | tensorTensor₂₁ (x y : Addr) (T₁ T₂ T₃ : ODeriv S) :
      Comm (.tensor x T₃ (.tensor y T₁ T₂)) (.tensor y (.tensor x T₃ T₁) T₂)
  | tensorTensor₂₂ (x y : Addr) (T₁ T₂ T₃ : ODeriv S) :
      Comm (.tensor x T₃ (.tensor y T₁ T₂)) (.tensor y T₁ (.tensor x T₃ T₂))

/-- **One commutation in context.** At the root, both sides must derive one placement; this is
vGH's side condition: the upper rule's formula is passive in the lower one, and a ⅋ moves only into
the premise holding both its arguments. -/
inductive ODeriv.StepIn : ODeriv S → ODeriv S → Prop
  | root {T T' : ODeriv S} {Θ : Plc} : T.Of Θ → T'.Of Θ → ODeriv.Comm T T' → StepIn T T'
  | par (x : Addr) {T T' : ODeriv S} : StepIn T T' → StepIn (.par x T) (.par x T')
  | tensorL (x : Addr) {T₁ T₁' : ODeriv S} (T₂ : ODeriv S) :
      StepIn T₁ T₁' → StepIn (.tensor x T₁ T₂) (.tensor x T₁' T₂)
  | tensorR (x : Addr) (T₁ : ODeriv S) {T₂ T₂' : ODeriv S} :
      StepIn T₂ T₂' → StepIn (.tensor x T₁ T₂) (.tensor x T₁ T₂')

/-- **The commutation equivalence** of o-derivations: the equivalence generated by `StepIn`. -/
inductive ODeriv.Equiv : ODeriv S → ODeriv S → Prop
  | refl (T : ODeriv S) : Equiv T T
  | symm {T T' : ODeriv S} : Equiv T T' → Equiv T' T
  | trans {T T' T'' : ODeriv S} : Equiv T T' → Equiv T' T'' → Equiv T T''
  | step {T T' : ODeriv S} : StepIn T T' → Equiv T T'

/-! ## Proof identity on derivations -/

/-- **The equivalence of derivations placed at `ws`**: exchange moves, and commutations of their
erasures. -/
inductive CDeriv.Equiv (ws : List Addr) {Γ : List Formula} : CDeriv S Γ → CDeriv S Γ → Prop
  | exch {d d' : CDeriv S Γ} : CDeriv.XEquiv d d' → Equiv ws d d'
  | comm {d d' : CDeriv S Γ} : ODeriv.StepIn (d.erase ws) (d'.erase ws) → Equiv ws d d'
  | symm {d d' : CDeriv S Γ} : Equiv ws d d' → Equiv ws d' d
  | trans {d d' d'' : CDeriv S Γ} : Equiv ws d d' → Equiv ws d' d'' → Equiv ws d d''

/-! ## The theorems, as propositions -/

/-- **Theorem X**, the exchange layer. -/
def ExchangeLayer : Prop :=
  ∀ (S : CellSig) (Γ : List Formula) (ws : List Addr), ws.length = Γ.length →
    Plc.Apart (Γ.zip ws) → ∀ d d' : CDeriv S Γ, d.erase ws = d'.erase ws ↔ CDeriv.XEquiv d d'

/-- **Theorem K**, the commutation layer, on o-derivations. -/
def CommutationLayer : Prop :=
  ∀ (S : CellSig) (Θ : Plc), Θ.Apart → ∀ T T' : ODeriv S, T.Of Θ → T'.Of Θ →
    (T.cells.Perm T'.cells ↔ ODeriv.Equiv T T')

/-- **Proof identity**: derivations with the same cells are the same proof up to the moves. -/
def ProofIdentity : Prop :=
  ∀ (S : CellSig) (Γ : List Formula) (ws : List Addr), ws.length = Γ.length →
    Plc.Apart (Γ.zip ws) → ∀ d d' : CDeriv S Γ,
      (d.cellsAt ws).Perm (d'.cellsAt ws) ↔ CDeriv.Equiv ws d d'

end TranscendentalSyntax.MLL.CellNets
