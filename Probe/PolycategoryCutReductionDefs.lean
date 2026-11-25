import Probe.PolycategoryAtomicMerge
import Probe.PolycategoryCorrespondence

/-!
# Probe (research only, #58 C3): the cut reductions of the calculus G (interface)

A day-1 interface of the static-composition design (`lit/static-composition-design.md` §4.1–4.3,
§9). It holds definitions only. Packages P2 and P3 start from it; P2 proves weak normalisation in
`Probe/PolycategoryCutReduction.lean`. The file is frozen: changes go through the coordinator.

**Syntactic cut elimination, defined syntactically.** Nothing here uses fusion, a net, execution or
a correctness result: the rules are rules on derivations, and the only non-syntactic ingredient is
P0's merge of two generalised axioms (`cutMerge`, `Probe/PolycategoryAtomicMerge.lean`). This file
does not import the static fusion or the static net (`Probe/PolycategoryStaticFusionDefs.lean`).

**The positional cut** (`GDeriv.cutAt`, §4.1). The cut of `d₁ : ⊢ L₁` at position `k` against
`d₂ : ⊢ L₂` at position `l`, with `L₂[l] = L₁[k]^⊥`, concluding `L₁ ∖ k, L₂ ∖ l`. It is the cut-form
`cutForm` read over the two lists, so that `GDeriv.interp_cutForm` gives its interpretation.
`GDeriv`'s `cut`, `par` and `tensor` act at position `0`; positions make every case of the
strategy a rule.

**Moves of blocks of positions** (`blockWord`). `blockWord o m n` is a word of adjacent exchanges
taking `X ++ P ++ Q ++ Y` to `X ++ Q ++ P ++ Y` when `|X| = o`, `|P| = m` and `|Q| = n`
(`swapWord_blockWord`): each entry of `Q` in turn, by `Coxeter.swapWord_range'_append`.

**Rules at a position**, for the right-hand mirror rules: `GDeriv.parAt X`, `GDeriv.tensorAtL X`
and `GDeriv.tensorAtR X` apply `⅋` or `⊗` to formulas at position `|X|`, each a block move to the
front, the rule, and a block move back.

**The thirteen rules** (`GDeriv.CutRed`, §4.2), at the root of a redex `cutAt d₁ k d₂ l`:
- left commutations: `exchL` and `exchLCut` (an exchange of `d₁`, away from the cut formula or
  moving it), `parL`, `tensorLL` and `tensorLR` (`⅋` or `⊗` of `d₁`, the cut formula in its
  context);
- the mirror right commutations: `exchR`, `exchRCut`, `parR`, `tensorRL`, `tensorRR`;
- the key cases: `tensorPar` and `parTensor`, cutting the components;
- the axiom case: `axAx`, the merge of the two axioms, cast along `sequent_cutMerge`.

Each rule takes the side facts of its reduct (bounds, duality of the new cut formulas, and the
list equation of its cast) as arguments; any proof does, by proof irrelevance. Exchange rules act in
range (`i + 1 < |L|`). Exchange positions in reducts are fixed by the rule (`if i < k then i else
i - 1`), never chosen, so a rule cannot reorder equal formulas wrongly. Cut/cut commutation and
η-expansion are not rules (§4.2).

**Reduction in context** (`GDeriv.Step`, §4.3): a rule at the root, under any rule of `GDeriv`
(`par`, `tensor` on either side, `exch`, `cut` on either side), and along a cast. `GDeriv.Steps` is
its reflexive-transitive closure (core Lean has no `ReflTransGen`).

Scope: the calculus G of `Probe/PolycategoryGenAxioms.lean` with cut, unchanged. No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

/-! ## The positional cut -/

section CutAt

/-- **A list split at a position.** -/
theorem take_getElem_drop {α : Type} {L : List α} {k : Nat} (hk : k < L.length) :
    L = L.take k ++ L[k] :: L.drop (k + 1) := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- **The cut at positions `k` and `l`**: the cut-form `cutForm`, read over the two lists. -/
def GDeriv.cutAt {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
    (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual) :
    GDeriv (L₁.eraseIdx k ++ L₂.eraseIdx l) :=
  (cutForm L₁[k] (Ψ₁ := L₂.take l) (Ψ₂ := L₂.drop (l + 1)) (Δ₁ := L₁.take k)
    (Δ₂ := L₁.drop (k + 1)) (d₂.cast (by rw [← hd]; exact take_getElem_drop hl))
    (d₁.cast (take_getElem_drop hk))).cast
    (by rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ]
        simp only [List.append_assoc])

end CutAt

/-! ## Moves of blocks of positions, and the rules at a position -/

section AtPosition

/-- **The word moving a block of `n` entries before a block of `m` entries**, behind a prefix of
`o` entries: each entry of the second block in turn, the first one first. -/
def blockWord : Nat → Nat → Nat → Coxeter.Word
  | _, _, 0 => []
  | o, m, n + 1 => blockWord (o + 1) m n ++ List.range' o m

/-- **The action of `blockWord`**: `X ++ P ++ Q ++ Y` becomes `X ++ Q ++ P ++ Y`. -/
theorem swapWord_blockWord {α : Type} (P Y : List α) :
    ∀ (Q X : List α), Coxeter.swapWord (blockWord X.length P.length Q.length) (X ++ P ++ Q ++ Y) =
      X ++ Q ++ P ++ Y
  | [], X => by simp [blockWord]
  | q :: Q, X => by
      have hlet : Coxeter.Letters (X ++ P ++ [q]).length (List.range' X.length P.length) := by
        intro a ha
        rw [List.mem_range'_1] at ha
        simp only [List.length_append, List.length_singleton]
        omega
      have h₁ : Coxeter.swapWord (List.range' X.length P.length) (X ++ P ++ q :: Q ++ Y) =
          (X ++ [q]) ++ P ++ Q ++ Y := by
        rw [show X ++ P ++ q :: Q ++ Y = (X ++ P ++ [q]) ++ (Q ++ Y) by simp,
          Coxeter.swapWord_append_of_letters (Q ++ Y) hlet,
          Coxeter.swapWord_range'_append X P q rfl rfl]
        simp
      have h₂ := swapWord_blockWord P Y Q (X ++ [q])
      rw [List.length_append, List.length_singleton] at h₂
      rw [List.length_cons, blockWord, Coxeter.swapWord_append, h₁, h₂]
      simp

theorem parAt_front (X : List Formula) (A B : Formula) (Y : List Formula) :
    Coxeter.swapWord (blockWord 0 X.length 2) (X ++ A :: B :: Y) = A :: B :: (X ++ Y) := by
  have h := swapWord_blockWord X Y [A, B] []
  simp only [List.length_nil, List.length_cons, List.nil_append] at h
  simpa using h

theorem front_back (C : Formula) (X Y : List Formula) :
    Coxeter.swapWord (blockWord 0 1 X.length) (C :: (X ++ Y)) = X ++ C :: Y := by
  have h := swapWord_blockWord [C] Y X []
  simp only [List.length_nil, List.length_singleton, List.nil_append] at h
  simpa using h

theorem tensorAtL_front (X : List Formula) (A : Formula) (Y : List Formula) :
    Coxeter.swapWord (blockWord 0 X.length 1) (X ++ A :: Y) = A :: (X ++ Y) := by
  have h := swapWord_blockWord X Y [A] []
  simp only [List.length_nil, List.length_singleton, List.nil_append] at h
  simpa using h

theorem tensorAtL_back (C : Formula) (X Y Z : List Formula) :
    Coxeter.swapWord (blockWord 0 1 X.length) (C :: ((X ++ Y) ++ Z)) = X ++ C :: (Y ++ Z) := by
  rw [List.append_assoc]
  exact front_back C X (Y ++ Z)

theorem tensorAtR_back (C : Formula) (X Y Z : List Formula) :
    Coxeter.swapWord (blockWord 0 (Y.length + 1) X.length) (C :: (Y ++ (X ++ Z))) =
      X ++ C :: (Y ++ Z) := by
  have h := swapWord_blockWord (C :: Y) Z X []
  simp only [List.length_nil, List.length_cons, List.nil_append] at h
  simpa using h

/-- **`⅋` at position `|X|`**: `A` and `B` moved to the front, `⅋`, and `A ⅋ B` moved back. -/
def GDeriv.parAt (X : List Formula) {A B : Formula} {Y : List Formula}
    (d : GDeriv (X ++ A :: B :: Y)) : GDeriv (X ++ .par A B :: Y) :=
  ((GDeriv.par ((d.exchWord (blockWord 0 X.length 2)).cast (parAt_front X A B Y))).exchWord
    (blockWord 0 1 X.length)).cast (front_back (.par A B) X Y)

/-- **`⊗` at position `|X|`, the left premise in place**: `A` moved to the front, `⊗` with `e`,
and `A ⊗ B` moved back. -/
def GDeriv.tensorAtL (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (d : GDeriv (X ++ A :: Y)) (e : GDeriv (B :: Z)) : GDeriv (X ++ .tensor A B :: (Y ++ Z)) :=
  ((GDeriv.tensor ((d.exchWord (blockWord 0 X.length 1)).cast (tensorAtL_front X A Y)) e).exchWord
    (blockWord 0 1 X.length)).cast (tensorAtL_back (.tensor A B) X Y Z)

/-- **`⊗` at position `|X|`, the right premise in place**: `B` moved to the front, `⊗` after `e`,
and `X` moved back before `A ⊗ B`. -/
def GDeriv.tensorAtR (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (e : GDeriv (A :: Y)) (d : GDeriv (X ++ B :: Z)) : GDeriv (X ++ .tensor A B :: (Y ++ Z)) :=
  ((GDeriv.tensor e ((d.exchWord (blockWord 0 X.length 1)).cast (tensorAtL_front X B Z))).exchWord
    (blockWord 0 (Y.length + 1) X.length)).cast (tensorAtR_back (.tensor A B) X Y Z)

end AtPosition

/-! ## The thirteen rules -/

section Rules

/-- **One cut reduction at the root of a redex `cutAt d₁ k d₂ l`**: the thirteen rules of §4.2.
Each takes the side facts of its reduct as arguments. -/
inductive GDeriv.CutRed : {L : List Formula} → GDeriv L → GDeriv L → Prop
  /-- An exchange of the left premise, away from the cut formula, passes below the cut. -/
  | exchL {L L₂ : List Formula} (d₁ : GDeriv L) (i : Nat) (hi : i + 1 < L.length) (k : Nat)
      (hk : k < (Coxeter.swapAt i L).length) (hki : k ≠ i ∧ k ≠ i + 1) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Coxeter.swapAt i L)[k].dual)
      (hk' : k < L.length) (hd' : L₂[l] = L[k].dual)
      (h : Coxeter.swapAt (if i < k then i else i - 1) (L.eraseIdx k ++ L₂.eraseIdx l) =
        (Coxeter.swapAt i L).eraseIdx k ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (d₁.exchAt i) k hk d₂ l hl hd)
        (((GDeriv.cutAt d₁ k hk' d₂ l hl hd').exchAt (if i < k then i else i - 1)).cast h)
  /-- An exchange of the left premise moving the cut formula: the cut at its other position. -/
  | exchLCut {L L₂ : List Formula} (d₁ : GDeriv L) (i : Nat) (hi : i + 1 < L.length) (k : Nat)
      (hk : k < (Coxeter.swapAt i L).length) (hki : k = i ∨ k = i + 1) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Coxeter.swapAt i L)[k].dual)
      (hk' : (if k = i then i + 1 else i) < L.length)
      (hd' : L₂[l] = L[if k = i then i + 1 else i].dual)
      (h : L.eraseIdx (if k = i then i + 1 else i) ++ L₂.eraseIdx l =
        (Coxeter.swapAt i L).eraseIdx k ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (d₁.exchAt i) k hk d₂ l hl hd)
        ((GDeriv.cutAt d₁ (if k = i then i + 1 else i) hk' d₂ l hl hd').cast h)
  /-- A `⅋` of the left premise, away from the cut formula, passes below the cut. -/
  | parL {A B : Formula} {Γ L₂ : List Formula} (d₁ : GDeriv (A :: B :: Γ)) (k : Nat)
      (hk : k + 1 < (Formula.par A B :: Γ).length) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Formula.par A B :: Γ)[k + 1].dual)
      (hk' : k + 2 < (A :: B :: Γ).length) (hd' : L₂[l] = (A :: B :: Γ)[k + 2].dual) :
      CutRed (GDeriv.cutAt (.par d₁) (k + 1) hk d₂ l hl hd)
        (GDeriv.par (GDeriv.cutAt d₁ (k + 2) hk' d₂ l hl hd'))
  /-- A `⊗` of the left premise, the cut formula in the context of its left premise, passes below
  the cut; the cut's other formulas are then moved past the right premise's context. -/
  | tensorLL {A B : Formula} {Γa Γb L₂ : List Formula} (d₁a : GDeriv (A :: Γa))
      (d₁b : GDeriv (B :: Γb)) (k : Nat) (hka : k < Γa.length)
      (hk : k + 1 < (Formula.tensor A B :: (Γa ++ Γb)).length) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1].dual)
      (hk' : k + 1 < (A :: Γa).length) (hd' : L₂[l] = (A :: Γa)[k + 1].dual)
      (h : Coxeter.swapWord
          (blockWord ((Γa.eraseIdx k).length + 1) (L₂.eraseIdx l).length Γb.length)
          (Formula.tensor A B :: ((Γa.eraseIdx k ++ L₂.eraseIdx l) ++ Γb)) =
        (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd)
        (((GDeriv.tensor (GDeriv.cutAt d₁a (k + 1) hk' d₂ l hl hd') d₁b).exchWord
          (blockWord ((Γa.eraseIdx k).length + 1) (L₂.eraseIdx l).length Γb.length)).cast h)
  /-- A `⊗` of the left premise, the cut formula in the context of its right premise, passes below
  the cut. -/
  | tensorLR {A B : Formula} {Γa Γb L₂ : List Formula} (d₁a : GDeriv (A :: Γa))
      (d₁b : GDeriv (B :: Γb)) (k : Nat) (hka : Γa.length ≤ k)
      (hk : k + 1 < (Formula.tensor A B :: (Γa ++ Γb)).length) (d₂ : GDeriv L₂) (l : Nat)
      (hl : l < L₂.length) (hd : L₂[l] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1].dual)
      (hk' : k - Γa.length + 1 < (B :: Γb).length)
      (hd' : L₂[l] = (B :: Γb)[k - Γa.length + 1].dual)
      (h : Formula.tensor A B :: (Γa ++ (Γb.eraseIdx (k - Γa.length) ++ L₂.eraseIdx l)) =
        (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l) :
      CutRed (GDeriv.cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd)
        ((GDeriv.tensor d₁a (GDeriv.cutAt d₁b (k - Γa.length + 1) hk' d₂ l hl hd')).cast h)
  /-- An exchange of the right premise, away from the cut formula, passes below the cut. -/
  | exchR {L₁ L : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) (d₂ : GDeriv L)
      (i : Nat) (hi : i + 1 < L.length) (l : Nat) (hl : l < (Coxeter.swapAt i L).length)
      (hli : l ≠ i ∧ l ≠ i + 1) (hd : (Coxeter.swapAt i L)[l] = L₁[k].dual)
      (hl' : l < L.length) (hd' : L[l] = L₁[k].dual)
      (h : Coxeter.swapAt ((L₁.eraseIdx k).length + (if i < l then i else i - 1))
          (L₁.eraseIdx k ++ L.eraseIdx l) = L₁.eraseIdx k ++ (Coxeter.swapAt i L).eraseIdx l) :
      CutRed (GDeriv.cutAt d₁ k hk (d₂.exchAt i) l hl hd)
        (((GDeriv.cutAt d₁ k hk d₂ l hl' hd').exchAt
          ((L₁.eraseIdx k).length + (if i < l then i else i - 1))).cast h)
  /-- An exchange of the right premise moving the cut formula: the cut at its other position. -/
  | exchRCut {L₁ L : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) (d₂ : GDeriv L)
      (i : Nat) (hi : i + 1 < L.length) (l : Nat) (hl : l < (Coxeter.swapAt i L).length)
      (hli : l = i ∨ l = i + 1) (hd : (Coxeter.swapAt i L)[l] = L₁[k].dual)
      (hl' : (if l = i then i + 1 else i) < L.length)
      (hd' : L[if l = i then i + 1 else i] = L₁[k].dual)
      (h : L₁.eraseIdx k ++ L.eraseIdx (if l = i then i + 1 else i) =
        L₁.eraseIdx k ++ (Coxeter.swapAt i L).eraseIdx l) :
      CutRed (GDeriv.cutAt d₁ k hk (d₂.exchAt i) l hl hd)
        ((GDeriv.cutAt d₁ k hk d₂ (if l = i then i + 1 else i) hl' hd').cast h)
  /-- A `⅋` of the right premise, away from the cut formula, passes below the cut, at position
  `|L₁ ∖ k|`. -/
  | parR {C D : Formula} {L₁ Θ : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
      (d₂ : GDeriv (C :: D :: Θ)) (l : Nat) (hl : l + 1 < (Formula.par C D :: Θ).length)
      (hd : (Formula.par C D :: Θ)[l + 1] = L₁[k].dual)
      (hl' : l + 2 < (C :: D :: Θ).length) (hd' : (C :: D :: Θ)[l + 2] = L₁[k].dual) :
      CutRed (GDeriv.cutAt d₁ k hk (.par d₂) (l + 1) hl hd)
        (GDeriv.parAt (L₁.eraseIdx k) (GDeriv.cutAt d₁ k hk d₂ (l + 2) hl' hd'))
  /-- A `⊗` of the right premise, the cut formula in the context of its left premise, passes below
  the cut, at position `|L₁ ∖ k|`. -/
  | tensorRL {C D : Formula} {L₁ Θa Θb : List Formula} (d₁ : GDeriv L₁) (k : Nat)
      (hk : k < L₁.length) (d₂a : GDeriv (C :: Θa)) (d₂b : GDeriv (D :: Θb)) (l : Nat)
      (hla : l < Θa.length) (hl : l + 1 < (Formula.tensor C D :: (Θa ++ Θb)).length)
      (hd : (Formula.tensor C D :: (Θa ++ Θb))[l + 1] = L₁[k].dual)
      (hl' : l + 1 < (C :: Θa).length) (hd' : (C :: Θa)[l + 1] = L₁[k].dual)
      (h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa.eraseIdx l ++ Θb) =
        L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1)) :
      CutRed (GDeriv.cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd)
        ((GDeriv.tensorAtL (L₁.eraseIdx k) (GDeriv.cutAt d₁ k hk d₂a (l + 1) hl' hd') d₂b).cast h)
  /-- A `⊗` of the right premise, the cut formula in the context of its right premise, passes
  below the cut, at position `|L₁ ∖ k|`. -/
  | tensorRR {C D : Formula} {L₁ Θa Θb : List Formula} (d₁ : GDeriv L₁) (k : Nat)
      (hk : k < L₁.length) (d₂a : GDeriv (C :: Θa)) (d₂b : GDeriv (D :: Θb)) (l : Nat)
      (hla : Θa.length ≤ l) (hl : l + 1 < (Formula.tensor C D :: (Θa ++ Θb)).length)
      (hd : (Formula.tensor C D :: (Θa ++ Θb))[l + 1] = L₁[k].dual)
      (hl' : l - Θa.length + 1 < (D :: Θb).length)
      (hd' : (D :: Θb)[l - Θa.length + 1] = L₁[k].dual)
      (h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa ++ Θb.eraseIdx (l - Θa.length)) =
        L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1)) :
      CutRed (GDeriv.cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd)
        ((GDeriv.tensorAtR (L₁.eraseIdx k) d₂a
          (GDeriv.cutAt d₁ k hk d₂b (l - Θa.length + 1) hl' hd')).cast h)
  /-- **The key case `⊗` against `⅋`**: cut `C` against `C^⊥`, then `B` against `B^⊥`. -/
  | tensorPar {B C : Formula} {Γ Δ Θ : List Formula} (d₁a : GDeriv (B :: Γ))
      (d₁b : GDeriv (C :: Δ)) (d₂ : GDeriv (B.dual :: C.dual :: Θ))
      (hk : 0 < (Formula.tensor B C :: (Γ ++ Δ)).length)
      (hl : 0 < (Formula.par B.dual C.dual :: Θ).length)
      (hd : (Formula.par B.dual C.dual :: Θ)[0] = (Formula.tensor B C :: (Γ ++ Δ))[0].dual)
      (hk₁ : 0 < (C :: Δ).length) (hl₁ : 1 < (B.dual :: C.dual :: Θ).length)
      (hd₁ : (B.dual :: C.dual :: Θ)[1] = (C :: Δ)[0].dual)
      (hk₂ : 0 < (B :: Γ).length) (hl₂ : Δ.length < (Δ ++ B.dual :: Θ).length)
      (hd₂ : (Δ ++ B.dual :: Θ)[Δ.length] = (B :: Γ)[0].dual)
      (h : Γ ++ (Δ ++ B.dual :: Θ).eraseIdx Δ.length = (Γ ++ Δ) ++ Θ) :
      CutRed (GDeriv.cutAt (.tensor d₁a d₁b) 0 hk (.par d₂) 0 hl hd)
        ((GDeriv.cutAt d₁a 0 hk₂ (GDeriv.cutAt d₁b 0 hk₁ d₂ 1 hl₁ hd₁) Δ.length hl₂ hd₂).cast h)
  /-- **The key case `⅋` against `⊗`**: cut `B` against `B^⊥`, then `C` against `C^⊥`. -/
  | parTensor {B C : Formula} {Γ Θ Θ' : List Formula} (d₁ : GDeriv (B :: C :: Γ))
      (d₂a : GDeriv (B.dual :: Θ)) (d₂b : GDeriv (C.dual :: Θ'))
      (hk : 0 < (Formula.par B C :: Γ).length)
      (hl : 0 < (Formula.tensor B.dual C.dual :: (Θ ++ Θ')).length)
      (hd : (Formula.tensor B.dual C.dual :: (Θ ++ Θ'))[0] = (Formula.par B C :: Γ)[0].dual)
      (hk₁ : 0 < (B :: C :: Γ).length) (hl₁ : 0 < (B.dual :: Θ).length)
      (hd₁ : (B.dual :: Θ)[0] = (B :: C :: Γ)[0].dual)
      (hk₂ : 0 < (C :: (Γ ++ Θ)).length) (hl₂ : 0 < (C.dual :: Θ').length)
      (hd₂ : (C.dual :: Θ')[0] = (C :: (Γ ++ Θ))[0].dual)
      (h : (Γ ++ Θ) ++ Θ' = Γ ++ (Θ ++ Θ')) :
      CutRed (GDeriv.cutAt (.par d₁) 0 hk (.tensor d₂a d₂b) 0 hl hd)
        ((GDeriv.cutAt (GDeriv.cutAt d₁ 0 hk₁ d₂a 0 hl₁ hd₁) 0 hk₂ d₂b 0 hl₂ hd₂).cast h)
  /-- **The axiom case**: the merge of the two generalised axioms (P0), read over the conclusion of
  the cut. -/
  | axAx (e₁ e₂ : List GEntry) (h₁ : GAxiom e₁) (h₂ : GAxiom e₂) (k l : Nat)
      (hk : k < (GAxiom.sequent e₁).length) (hl : l < (GAxiom.sequent e₂).length)
      (hd : (GAxiom.sequent e₂)[l] = ((GAxiom.sequent e₁)[k]).dual) :
      CutRed (GDeriv.cutAt (.ax e₁ h₁) k hk (.ax e₂ h₂) l hl hd)
        ((GDeriv.ax (cutMerge e₁ k e₂ l) (gAxiom_cutMerge_of_dual h₁ h₂ hk hl hd)).cast
          (sequent_cutMerge e₁ e₂ k l))

end Rules

/-! ## Reduction in context -/

section Context

/-- **One reduction step**: a rule at the root of a subderivation, in any context, and along a
cast. -/
inductive GDeriv.Step : {L : List Formula} → GDeriv L → GDeriv L → Prop
  | root {L : List Formula} {D D' : GDeriv L} : CutRed D D' → Step D D'
  | par {A B : Formula} {Γ : List Formula} {D D' : GDeriv (A :: B :: Γ)} :
      Step D D' → Step (.par D) (.par D')
  | tensorL {A B : Formula} {Γ Δ : List Formula} {D D' : GDeriv (A :: Γ)} (E : GDeriv (B :: Δ)) :
      Step D D' → Step (.tensor D E) (.tensor D' E)
  | tensorR {A B : Formula} {Γ Δ : List Formula} (D : GDeriv (A :: Γ)) {E E' : GDeriv (B :: Δ)} :
      Step E E' → Step (.tensor D E) (.tensor D E')
  | exch (Γ : List Formula) {A B : Formula} {Δ : List Formula} {D D' : GDeriv (Γ ++ A :: B :: Δ)} :
      Step D D' → Step (.exch Γ D) (.exch Γ D')
  | cutL {A : Formula} {Γ Δ : List Formula} {D D' : GDeriv (A :: Γ)} (E : GDeriv (A.dual :: Δ)) :
      Step D D' → Step (.cut D E) (.cut D' E)
  | cutR {A : Formula} {Γ Δ : List Formula} (D : GDeriv (A :: Γ)) {E E' : GDeriv (A.dual :: Δ)} :
      Step E E' → Step (.cut D E) (.cut D E')
  | cast {L L' : List Formula} (h : L = L') {D D' : GDeriv L} :
      Step D D' → Step (D.cast h) (D'.cast h)

/-- **Reduction sequences**: the reflexive-transitive closure of `GDeriv.Step` (core Lean has no
`ReflTransGen`). -/
inductive GDeriv.Steps {L : List Formula} : GDeriv L → GDeriv L → Prop
  | refl (D : GDeriv L) : Steps D D
  | tail {D D' D'' : GDeriv L} : Steps D D' → Step D' D'' → Steps D D''

end Context

end TranscendentalSyntax.MLL.ProbeMultiplicative
