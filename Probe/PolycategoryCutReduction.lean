import Probe.PolycategoryCutReductionDefs

/-!
# Probe (research only, #58 C3): weak normalisation of the calculus G (P2)

Package P2 of the static-composition design (`lit/static-composition-design.md` §4.1–4.4), on the
interface `Probe/PolycategoryCutReductionDefs.lean`. Every result is [Lean].

**Syntactic, and only syntactic.** The file imports the cut reductions' interface and nothing of
fusion, of the static net, of execution or of correctness. The termination measure is the size of
the cut formula (`Formula.size`), then the total size of the premises (`GDeriv.size`).

**The calculus, read at positions** (§4.1).
- `GDeriv.size` counts the rules. Casts keep it (`GDeriv.size_cast`), and an exchange in range
  adds one (`GDeriv.size_exchAt`).
- The rule `exch` is the exchange at its position, read over equal lists
  (`GDeriv.exch_eq_exchAt`), and the rule `cut` is the positional cut at `0` and `0`, with no cast
  (`GDeriv.cut_eq_cutAt`). A cast in either premise of a positional cut comes out
  (`GDeriv.cutAt_cast_left`, `GDeriv.cutAt_cast_right`).
- Lists: an exchange commutes with erasing a position away from it, at the shifted position
  (`swapAt_eraseIdx`), and erasing an exchanged entry is erasing the other one
  (`eraseIdx_swapAt_other`). These give the casts of the exchange rules.

**Reduction in context** (§4.3). `GDeriv.Steps` is a congruence for every rule of `GDeriv` and every
derived rule: `par`, `tensor` on either side, `exch`, `cut` on either side, casts, `exchAt`,
`exchWord`, the positional cut in either premise (`GDeriv.Steps.cutAtL`, `GDeriv.Steps.cutAtR`),
`parAt`, `tensorAtL` and `tensorAtR`. Each comes from the same fact for one step, through the
contexts of `GDeriv.Step` (`GDeriv.Steps.lift`). The derived rules keep cut-freeness
(`GDeriv.cutFree_parAt`, …).

**Weak normalisation** (§4.4), by a topmost-cut strategy.
- `cutNormalisesBelow`: every positional cut between cut-free derivations normalises, by induction
  on the size of the cut formula, then on the total size of the premises. Each case is one of the
  thirteen rules, applied at the root, followed by the normalisation of its new redexes:
  - the left rules (`normalises_exchLeft`, `normalises_parLeft`, `normalises_tensorLeft`) when the
    left premise ends with an exchange, or with `⅋` or `⊗` away from the cut formula;
  - otherwise the right rules (`normalises_exchRight`, `normalises_parRight`,
    `normalises_tensorRight`) in the same cases;
  - otherwise both cut formulas are principal or axiom literals: `axAx` (`normalises_axAx`), or the
    key cases `tensorPar` and `parTensor`. The other pairs are impossible, since a literal's dual is a
    literal, `⅋` is dual to `⊗`, and duality is injective (`dual_inj'`).
- The commutation rules remove one rule from a premise and keep the cut formula, read back through
  the duality hypotheses. The key cases cut the two components: the inner cut normalises by the
  induction on formulas, its normal form goes under the outer cut by congruence, and the outer cut
  normalises by the same induction, whatever the size of its premises.
- `GDeriv.cutAt_normalises`: the statement of the design for one positional cut.
- `GDeriv.exists_cutFree_steps`: every derivation, with cuts anywhere, reduces in finitely many
  steps to a cut-free one. Structural: the premises of a cut first, by congruence, then the cut,
  read as the positional cut at `0` and `0`.

Every one of the thirteen rules is used, each with its side facts proved from the redex alone. So the
rules of the interface apply in the generality the strategy needs.

**Not claimed**: strong normalisation, confluence, a canonical normal form, a normalising function.
The strategy is the proof.

Scope: the calculus G of `Probe/PolycategoryGenAxioms.lean` with cut, unchanged. No `hMGU`.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

/-! ## Size, casts and exchanges -/

section Size

/-- **The size of a derivation**: the number of its rules. -/
def GDeriv.size : {Γ : List Formula} → GDeriv Γ → Nat
  | _, .ax _ _ => 1
  | _, .par d => d.size + 1
  | _, .tensor d d' => d.size + d'.size + 1
  | _, .exch _ d => d.size + 1
  | _, .cut d d' => d.size + d'.size + 1

theorem GDeriv.size_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).size = d.size := by
  subst h
  rfl

theorem GDeriv.cast_heq {L L' : List Formula} (h : L = L') (d : GDeriv L) : HEq (d.cast h) d := by
  subst h
  rfl

theorem GDeriv.cast_cast {L L' L'' : List Formula} (h : L = L') (h' : L' = L'') (d : GDeriv L) :
    (d.cast h).cast h' = d.cast (h.trans h') := by
  subst h h'
  rfl

theorem GDeriv.exch_heq {Γ Γ' : List Formula} {A A' B B' : Formula} {Δ Δ' : List Formula}
    (hΓ : Γ = Γ') (hA : A = A') (hB : B = B') (hΔ : Δ = Δ')
    {d : GDeriv (Γ ++ A :: B :: Δ)} {d' : GDeriv (Γ' ++ A' :: B' :: Δ')} (h : HEq d d') :
    HEq (GDeriv.exch Γ d) (GDeriv.exch Γ' d') := by
  subst hΓ hA hB hΔ
  cases h
  rfl

theorem swapAt_exch (Γ : List Formula) (A B : Formula) (Δ : List Formula) :
    Coxeter.swapAt Γ.length (Γ ++ A :: B :: Δ) = Γ ++ B :: A :: Δ := by
  have h := Coxeter.swapAt_append_shift Γ 0 (A :: B :: Δ)
  rw [Nat.zero_add] at h
  exact h

/-- **The exchange rule is the exchange at its position**, read over equal lists. -/
theorem GDeriv.exch_eq_exchAt {Γ : List Formula} {A B : Formula} {Δ : List Formula}
    (d : GDeriv (Γ ++ A :: B :: Δ)) :
    GDeriv.exch Γ d = (d.exchAt Γ.length).cast (swapAt_exch Γ A B Δ) := by
  have hlt : Γ.length + 1 < (Γ ++ A :: B :: Δ).length := by simp
  apply eq_of_heq
  refine HEq.trans ?_ (GDeriv.cast_heq _ _).symm
  unfold GDeriv.exchAt
  rw [dite_eq_left hlt]
  refine HEq.trans ?_ (GDeriv.cast_heq _ _).symm
  exact GDeriv.exch_heq (by simp) (by simp) (by simp) (by simp) (GDeriv.cast_heq _ _).symm

/-- **An exchange in range adds one rule.** -/
theorem GDeriv.size_exchAt {L : List Formula} (i : Nat) (d : GDeriv L) (hi : i + 1 < L.length) :
    (d.exchAt i).size = d.size + 1 := by
  unfold GDeriv.exchAt
  rw [dite_eq_left hi, GDeriv.size_cast]
  show (d.cast _).size + 1 = d.size + 1
  rw [GDeriv.size_cast]

end Size

/-! ## The positional cut, read over equal lists -/

section CutAtCast

theorem GDeriv.cutAt_cast_left {L₁ L₁' L₂ : List Formula} (h : L₁ = L₁') (d₁ : GDeriv L₁)
    (k : Nat) (hk : k < L₁'.length) (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length)
    (hd : L₂[l] = L₁'[k].dual) :
    GDeriv.cutAt (d₁.cast h) k hk d₂ l hl hd =
      (GDeriv.cutAt d₁ k (h ▸ hk) d₂ l hl (by subst h; exact hd)).cast (by subst h; rfl) := by
  subst h
  rfl

theorem GDeriv.cutAt_cast_right {L₁ L₂ L₂' : List Formula} (d₁ : GDeriv L₁) (k : Nat)
    (hk : k < L₁.length) (h : L₂ = L₂') (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂'.length)
    (hd : L₂'[l] = L₁[k].dual) :
    GDeriv.cutAt d₁ k hk (d₂.cast h) l hl hd =
      (GDeriv.cutAt d₁ k hk d₂ l (h ▸ hl) (by subst h; exact hd)).cast (by subst h; rfl) := by
  subst h
  rfl

/-- **The rule `cut` is the positional cut at `0` and `0`.** -/
theorem GDeriv.cut_eq_cutAt {A : Formula} {Γ Δ : List Formula} (d₁ : GDeriv (A :: Γ))
    (d₂ : GDeriv (A.dual :: Δ)) :
    GDeriv.cut d₁ d₂ = GDeriv.cutAt d₁ 0 (by simp) d₂ 0 (by simp) rfl := by
  unfold GDeriv.cutAt cutForm
  rw [GDeriv.cast_cast]
  rfl

end CutAtCast

/-! ## Reduction sequences, and congruence -/

section Congruence

/-- **`D` normalises**: it reduces in finitely many steps to a cut-free derivation. -/
def GDeriv.Normalises {L : List Formula} (D : GDeriv L) : Prop :=
  ∃ d : GDeriv L, d.CutFree ∧ GDeriv.Steps D d

namespace GDeriv.Steps

theorem single {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Step D D') : GDeriv.Steps D D' :=
  .tail (.refl D) h

theorem trans {L : List Formula} {D D' D'' : GDeriv L} (h : GDeriv.Steps D D')
    (h' : GDeriv.Steps D' D'') : GDeriv.Steps D D'' := by
  induction h' with
  | refl => exact h
  | tail _ hs ih => exact .tail ih hs

/-- **A context preserving single steps preserves reduction sequences.** -/
theorem lift {L L' : List Formula} {F : GDeriv L → GDeriv L'}
    (hF : ∀ {D D' : GDeriv L}, GDeriv.Step D D' → GDeriv.Step (F D) (F D'))
    {D D' : GDeriv L} (h : GDeriv.Steps D D') : GDeriv.Steps (F D) (F D') := by
  induction h with
  | refl => exact .refl _
  | tail _ hs ih => exact .tail ih (hF hs)

end GDeriv.Steps

theorem GDeriv.Step.exchAt (i : Nat) {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Step D D') :
    GDeriv.Step (D.exchAt i) (D'.exchAt i) := by
  unfold GDeriv.exchAt
  split
  · exact .cast _ (.exch _ (.cast _ h))
  · exact .cast _ h

theorem GDeriv.Step.exchWord : ∀ (V : Coxeter.Word) {L : List Formula} {D D' : GDeriv L},
    GDeriv.Step D D' → GDeriv.Step (D.exchWord V) (D'.exchWord V)
  | [], _, _, _, h => h
  | i :: V, _, _, _, h => GDeriv.Step.exchAt i (GDeriv.Step.exchWord V h)

theorem GDeriv.Step.cutAtL {L₁ L₂ : List Formula} {D D' : GDeriv L₁} (k : Nat)
    (hk : k < L₁.length) (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length)
    (hd : L₂[l] = L₁[k].dual) (h : GDeriv.Step D D') :
    GDeriv.Step (GDeriv.cutAt D k hk d₂ l hl hd) (GDeriv.cutAt D' k hk d₂ l hl hd) := by
  unfold GDeriv.cutAt cutForm
  exact .cast _ (.cast _ (.cutL _ (.cast _ (.exchWord _ (.cast _ h)))))

theorem GDeriv.Step.cutAtR {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (k : Nat)
    (hk : k < L₁.length) {D D' : GDeriv L₂} (l : Nat) (hl : l < L₂.length)
    (hd : L₂[l] = L₁[k].dual) (h : GDeriv.Step D D') :
    GDeriv.Step (GDeriv.cutAt d₁ k hk D l hl hd) (GDeriv.cutAt d₁ k hk D' l hl hd) := by
  unfold GDeriv.cutAt cutForm
  exact .cast _ (.cast _ (.cutR _ (.cast _ (.exchWord _ (.cast _ h)))))

theorem GDeriv.Step.parAt (X : List Formula) {A B : Formula} {Y : List Formula}
    {D D' : GDeriv (X ++ A :: B :: Y)} (h : GDeriv.Step D D') :
    GDeriv.Step (GDeriv.parAt X D) (GDeriv.parAt X D') := by
  unfold GDeriv.parAt
  exact .cast _ (.exchWord _ (.par (.cast _ (.exchWord _ h))))

theorem GDeriv.Step.tensorAtL (X : List Formula) {A B : Formula} {Y Z : List Formula}
    {D D' : GDeriv (X ++ A :: Y)} (e : GDeriv (B :: Z)) (h : GDeriv.Step D D') :
    GDeriv.Step (GDeriv.tensorAtL X D e) (GDeriv.tensorAtL X D' e) := by
  unfold GDeriv.tensorAtL
  exact .cast _ (.exchWord _ (.tensorL _ (.cast _ (.exchWord _ h))))

theorem GDeriv.Step.tensorAtR (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (e : GDeriv (A :: Y)) {D D' : GDeriv (X ++ B :: Z)} (h : GDeriv.Step D D') :
    GDeriv.Step (GDeriv.tensorAtR X e D) (GDeriv.tensorAtR X e D') := by
  unfold GDeriv.tensorAtR
  exact .cast _ (.exchWord _ (.tensorR _ (.cast _ (.exchWord _ h))))

theorem GDeriv.cutFree_parAt (X : List Formula) {A B : Formula} {Y : List Formula}
    {d : GDeriv (X ++ A :: B :: Y)} (hd : d.CutFree) : (GDeriv.parAt X d).CutFree :=
  GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _
    (show (GDeriv.par _).CutFree from GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd)))

theorem GDeriv.cutFree_tensorAtL (X : List Formula) {A B : Formula} {Y Z : List Formula}
    {d : GDeriv (X ++ A :: Y)} {e : GDeriv (B :: Z)} (hd : d.CutFree) (he : e.CutFree) :
    (GDeriv.tensorAtL X d e).CutFree :=
  GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _
    (show (GDeriv.tensor _ _).CutFree from ⟨GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd), he⟩))

theorem GDeriv.cutFree_tensorAtR (X : List Formula) {A B : Formula} {Y Z : List Formula}
    {e : GDeriv (A :: Y)} {d : GDeriv (X ++ B :: Z)} (he : e.CutFree) (hd : d.CutFree) :
    (GDeriv.tensorAtR X e d).CutFree :=
  GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _
    (show (GDeriv.tensor _ _).CutFree from ⟨he, GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd)⟩))

/-- **Normalisation along one step.** -/
theorem GDeriv.Normalises.of_step {L : List Formula} {D R : GDeriv L} (hs : GDeriv.Step D R)
    (hR : R.Normalises) : D.Normalises := by
  obtain ⟨d, hd, h⟩ := hR
  exact ⟨d, hd, (GDeriv.Steps.single hs).trans h⟩

/-- **Normalisation in a context** that preserves single steps and cut-freeness. -/
theorem GDeriv.Normalises.lift {L L' : List Formula} {F : GDeriv L → GDeriv L'}
    (hF : ∀ {D D' : GDeriv L}, GDeriv.Step D D' → GDeriv.Step (F D) (F D'))
    (hc : ∀ d : GDeriv L, d.CutFree → (F d).CutFree) {X : GDeriv L} (hX : X.Normalises) :
    (F X).Normalises := by
  obtain ⟨d, hd, h⟩ := hX
  exact ⟨F d, hc d hd, GDeriv.Steps.lift hF h⟩

theorem GDeriv.Normalises.cast {L L' : List Formula} (e : L = L') {X : GDeriv L}
    (hX : X.Normalises) : (X.cast e).Normalises :=
  GDeriv.Normalises.lift (F := fun D => D.cast e) (fun h => .cast e h)
    (fun _ hd => GDeriv.cutFree_cast e hd) hX

end Congruence

/-! ## Lists: exchanges, erasures and positions -/

section Lists

variable {α : Type}

theorem swapAt_nil : ∀ i : Nat, Coxeter.swapAt i ([] : List α) = []
  | 0 | _ + 1 => rfl

theorem getElem?_swapAt_of_ne : ∀ (L : List α) (i k : Nat), k ≠ i → k ≠ i + 1 →
    (Coxeter.swapAt i L)[k]? = L[k]?
  | [], i, _, _, _ => by cases i <;> rfl
  | [_], 0, _, _, _ => rfl
  | _ :: _ :: _, 0, k, h₁, h₂ => by
      match k, h₁, h₂ with
      | 0, h, _ => exact absurd rfl h
      | 1, _, h => exact absurd rfl h
      | _ + 2, _, _ => rfl
  | _ :: l, i + 1, k, h₁, h₂ => by
      match k with
      | 0 => rfl
      | k + 1 =>
          show (Coxeter.swapAt i l)[k]? = l[k]?
          exact getElem?_swapAt_of_ne l i k (by omega) (by omega)

theorem getElem?_swapAt_left : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L)[i]? = L[i + 1]?
  | _ :: _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
      show (Coxeter.swapAt i l)[i]? = l[i + 1]?
      exact getElem?_swapAt_left l i (by simp only [List.length_cons] at h; omega)
  | [], _, h | [_], 0, h => by simp at h

theorem getElem?_swapAt_right : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L)[i + 1]? = L[i]?
  | _ :: _ :: _, 0, _ => rfl
  | _ :: l, i + 1, h => by
      show (Coxeter.swapAt i l)[i + 1]? = l[i]?
      exact getElem?_swapAt_right l i (by simp only [List.length_cons] at h; omega)
  | [], _, h | [_], 0, h => by simp at h

theorem getElem_of_getElem?_eq {L L' : List α} {k k' : Nat} (h : L[k]? = L'[k']?)
    (hk : k < L.length) (hk' : k' < L'.length) : L[k] = L'[k'] := by
  rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk'] at h
  exact Option.some.inj h

theorem eraseIdx_swapAt_of_lt : ∀ (L : List α) (i k : Nat), i + 1 < k →
    (Coxeter.swapAt i L).eraseIdx k = Coxeter.swapAt i (L.eraseIdx k)
  | [], i, _, _ => by cases i <;> rfl
  | [_], 0, k, h => by
      match k, h with
      | _ + 2, _ => rfl
  | _ :: _ :: _, 0, k, h => by
      match k, h with
      | _ + 2, _ => rfl
  | a :: l, i + 1, k, h => by
      match k, h with
      | k + 1, h =>
          show a :: (Coxeter.swapAt i l).eraseIdx k = a :: Coxeter.swapAt i (l.eraseIdx k)
          rw [eraseIdx_swapAt_of_lt l i k (by omega)]

theorem eraseIdx_swapAt_of_gt : ∀ (L : List α) (i k : Nat), k < i →
    (Coxeter.swapAt i L).eraseIdx k = Coxeter.swapAt (i - 1) (L.eraseIdx k)
  | [], _, _, _ => by simp only [swapAt_nil, List.eraseIdx_nil]
  | _ :: _, 0, _, h => absurd h (Nat.not_lt_zero _)
  | _ :: _, _ + 1, 0, _ => rfl
  | a :: l, i + 1, k + 1, h => by
      match i, h with
      | i + 1, h =>
          show a :: (Coxeter.swapAt (i + 1) l).eraseIdx k = a :: Coxeter.swapAt i (l.eraseIdx k)
          rw [eraseIdx_swapAt_of_gt l (i + 1) k (by omega)]
          rfl

theorem eraseIdx_swapAt_left : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L).eraseIdx i = L.eraseIdx (i + 1)
  | _ :: _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
      show a :: (Coxeter.swapAt i l).eraseIdx i = a :: l.eraseIdx (i + 1)
      rw [eraseIdx_swapAt_left l i (by simp only [List.length_cons] at h; omega)]
  | [], _, h | [_], 0, h => by simp at h

theorem eraseIdx_swapAt_right : ∀ (L : List α) (i : Nat), i + 1 < L.length →
    (Coxeter.swapAt i L).eraseIdx (i + 1) = L.eraseIdx i
  | _ :: _ :: _, 0, _ => rfl
  | a :: l, i + 1, h => by
      show a :: (Coxeter.swapAt i l).eraseIdx (i + 1) = a :: l.eraseIdx i
      rw [eraseIdx_swapAt_right l i (by simp only [List.length_cons] at h; omega)]
  | [], _, h | [_], 0, h => by simp at h

/-- **An exchange away from an erased position**, at its new position. -/
theorem swapAt_eraseIdx {L : List α} {i k : Nat} (hki : k ≠ i ∧ k ≠ i + 1) :
    Coxeter.swapAt (if i < k then i else i - 1) (L.eraseIdx k) =
      (Coxeter.swapAt i L).eraseIdx k := by
  split
  · rw [eraseIdx_swapAt_of_lt L i k (by omega)]
  · rw [eraseIdx_swapAt_of_gt L i k (by omega)]

/-- **The same, before a suffix.** -/
theorem swapAt_eraseIdx_append {L : List α} {i k : Nat} (hi : i + 1 < L.length) (hk : k < L.length)
    (hki : k ≠ i ∧ k ≠ i + 1) (R : List α) :
    Coxeter.swapAt (if i < k then i else i - 1) (L.eraseIdx k ++ R) =
      (Coxeter.swapAt i L).eraseIdx k ++ R := by
  rw [← swapAt_eraseIdx hki]
  refine Coxeter.swapAt_append_of_lt R ?_
  rw [List.length_eraseIdx_of_lt hk]
  split <;> omega

/-- **The same, behind a prefix.** -/
theorem swapAt_append_eraseIdx (P : List α) {L : List α} {i l : Nat} (hli : l ≠ i ∧ l ≠ i + 1) :
    Coxeter.swapAt (P.length + (if i < l then i else i - 1)) (P ++ L.eraseIdx l) =
      P ++ (Coxeter.swapAt i L).eraseIdx l := by
  rw [Nat.add_comm, Coxeter.swapAt_append_shift, swapAt_eraseIdx hli]

/-- **Erasing an exchanged entry is erasing the other one.** -/
theorem eraseIdx_swapAt_other {L : List α} {i k : Nat} (hi : i + 1 < L.length)
    (hki : k = i ∨ k = i + 1) :
    L.eraseIdx (if k = i then i + 1 else i) = (Coxeter.swapAt i L).eraseIdx k := by
  rcases hki with rfl | rfl
  · rw [ite_eq_left rfl, eraseIdx_swapAt_left L k hi]
  · rw [ite_eq_right (by omega), eraseIdx_swapAt_right L i hi]

theorem getElem_swapAt_other {L : List α} {i k : Nat} (hi : i + 1 < L.length)
    (hki : k = i ∨ k = i + 1) (hk : k < (Coxeter.swapAt i L).length)
    (hk' : (if k = i then i + 1 else i) < L.length) :
    (Coxeter.swapAt i L)[k] = L[if k = i then i + 1 else i] := by
  refine getElem_of_getElem?_eq ?_ hk hk'
  rcases hki with rfl | rfl
  · rw [ite_eq_left rfl, getElem?_swapAt_left L k hi]
  · rw [ite_eq_right (by omega), getElem?_swapAt_right L i hi]

theorem getElem_swapAt_of_ne {L : List α} {i k : Nat} (hki : k ≠ i ∧ k ≠ i + 1)
    (hk : k < (Coxeter.swapAt i L).length) (hk' : k < L.length) :
    (Coxeter.swapAt i L)[k] = L[k] :=
  getElem_of_getElem?_eq (getElem?_swapAt_of_ne L i k hki.1 hki.2) hk hk'

end Lists

/-! ## Normalisation in context -/

section NormalisesContext

theorem GDeriv.Normalises.of_steps {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Steps D D')
    (h' : D'.Normalises) : D.Normalises := by
  obtain ⟨d, hd, h''⟩ := h'
  exact ⟨d, hd, h.trans h''⟩

theorem GDeriv.Normalises.par {A B : Formula} {Γ : List Formula} {X : GDeriv (A :: B :: Γ)}
    (h : X.Normalises) : (GDeriv.par X).Normalises := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨GDeriv.par d, hd, GDeriv.Steps.lift (F := GDeriv.par) (fun h => .par h) hs⟩

theorem GDeriv.Normalises.tensorL {A B : Formula} {Γ Δ : List Formula} {X : GDeriv (A :: Γ)}
    (e : GDeriv (B :: Δ)) (he : e.CutFree) (h : X.Normalises) : (GDeriv.tensor X e).Normalises := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨GDeriv.tensor d e, And.intro hd he,
    GDeriv.Steps.lift (F := fun D => GDeriv.tensor D e) (fun h => .tensorL e h) hs⟩

theorem GDeriv.Normalises.tensorR {A B : Formula} {Γ Δ : List Formula} (d : GDeriv (A :: Γ))
    (hd : d.CutFree) {X : GDeriv (B :: Δ)} (h : X.Normalises) :
    (GDeriv.tensor d X).Normalises := by
  obtain ⟨e, he, hs⟩ := h
  exact ⟨GDeriv.tensor d e, And.intro hd he,
    GDeriv.Steps.lift (F := fun D => GDeriv.tensor d D) (fun h => .tensorR d h) hs⟩

theorem GDeriv.Normalises.exch (Γ : List Formula) {A B : Formula} {Δ : List Formula}
    {X : GDeriv (Γ ++ A :: B :: Δ)} (h : X.Normalises) : (GDeriv.exch Γ X).Normalises := by
  obtain ⟨d, hd, hs⟩ := h
  exact ⟨GDeriv.exch Γ d, hd, GDeriv.Steps.lift (F := GDeriv.exch Γ) (fun h => .exch Γ h) hs⟩

theorem GDeriv.Normalises.exchAt (i : Nat) {L : List Formula} {X : GDeriv L} (h : X.Normalises) :
    (X.exchAt i).Normalises :=
  GDeriv.Normalises.lift (F := fun D => D.exchAt i) (fun h => GDeriv.Step.exchAt i h)
    (fun _ hd => GDeriv.cutFree_exchAt i hd) h

theorem GDeriv.Normalises.exchWord (V : Coxeter.Word) {L : List Formula} {X : GDeriv L}
    (h : X.Normalises) : (X.exchWord V).Normalises :=
  GDeriv.Normalises.lift (F := fun D => D.exchWord V) (fun h => GDeriv.Step.exchWord V h)
    (fun _ hd => GDeriv.cutFree_exchWord V hd) h

theorem GDeriv.Normalises.parAt (P : List Formula) {A B : Formula} {Y : List Formula}
    {X : GDeriv (P ++ A :: B :: Y)} (h : X.Normalises) : (GDeriv.parAt P X).Normalises :=
  GDeriv.Normalises.lift (F := GDeriv.parAt P) (fun h => GDeriv.Step.parAt P h)
    (fun _ hd => GDeriv.cutFree_parAt P hd) h

theorem GDeriv.Normalises.tensorAtL (P : List Formula) {A B : Formula} {Y Z : List Formula}
    {X : GDeriv (P ++ A :: Y)} (e : GDeriv (B :: Z)) (he : e.CutFree) (h : X.Normalises) :
    (GDeriv.tensorAtL P X e).Normalises :=
  GDeriv.Normalises.lift (F := fun D => GDeriv.tensorAtL P D e)
    (fun h => GDeriv.Step.tensorAtL P e h) (fun _ hd => GDeriv.cutFree_tensorAtL P hd he) h

theorem GDeriv.Normalises.tensorAtR (P : List Formula) {A B : Formula} {Y Z : List Formula}
    (e : GDeriv (A :: Y)) (he : e.CutFree) {X : GDeriv (P ++ B :: Z)} (h : X.Normalises) :
    (GDeriv.tensorAtR P e X).Normalises :=
  GDeriv.Normalises.lift (F := fun D => GDeriv.tensorAtR P e D)
    (fun h => GDeriv.Step.tensorAtR P e h) (fun _ hd => GDeriv.cutFree_tensorAtR P he hd) h

end NormalisesContext

/-! ## Reduction sequences in context -/

section StepsContext

namespace GDeriv.Steps

theorem par {A B : Formula} {Γ : List Formula} {D D' : GDeriv (A :: B :: Γ)}
    (h : GDeriv.Steps D D') : GDeriv.Steps (GDeriv.par D) (GDeriv.par D') :=
  lift (F := GDeriv.par) (fun h => .par h) h

theorem tensorL {A B : Formula} {Γ Δ : List Formula} {D D' : GDeriv (A :: Γ)}
    (E : GDeriv (B :: Δ)) (h : GDeriv.Steps D D') :
    GDeriv.Steps (GDeriv.tensor D E) (GDeriv.tensor D' E) :=
  lift (F := fun X => GDeriv.tensor X E) (fun h => .tensorL E h) h

theorem tensorR {A B : Formula} {Γ Δ : List Formula} (D : GDeriv (A :: Γ))
    {E E' : GDeriv (B :: Δ)} (h : GDeriv.Steps E E') :
    GDeriv.Steps (GDeriv.tensor D E) (GDeriv.tensor D E') :=
  lift (F := fun X => GDeriv.tensor D X) (fun h => .tensorR D h) h

theorem exch (Γ : List Formula) {A B : Formula} {Δ : List Formula}
    {D D' : GDeriv (Γ ++ A :: B :: Δ)} (h : GDeriv.Steps D D') :
    GDeriv.Steps (GDeriv.exch Γ D) (GDeriv.exch Γ D') :=
  lift (F := GDeriv.exch Γ) (fun h => .exch Γ h) h

theorem cutL {A : Formula} {Γ Δ : List Formula} {D D' : GDeriv (A :: Γ)}
    (E : GDeriv (A.dual :: Δ)) (h : GDeriv.Steps D D') :
    GDeriv.Steps (GDeriv.cut D E) (GDeriv.cut D' E) :=
  lift (F := fun X => GDeriv.cut X E) (fun h => .cutL E h) h

theorem cutR {A : Formula} {Γ Δ : List Formula} (D : GDeriv (A :: Γ))
    {E E' : GDeriv (A.dual :: Δ)} (h : GDeriv.Steps E E') :
    GDeriv.Steps (GDeriv.cut D E) (GDeriv.cut D E') :=
  lift (F := fun X => GDeriv.cut D X) (fun h => .cutR D h) h

theorem cast {L L' : List Formula} (e : L = L') {D D' : GDeriv L} (h : GDeriv.Steps D D') :
    GDeriv.Steps (D.cast e) (D'.cast e) :=
  lift (F := fun X => X.cast e) (fun h => .cast e h) h

theorem exchAt (i : Nat) {L : List Formula} {D D' : GDeriv L} (h : GDeriv.Steps D D') :
    GDeriv.Steps (D.exchAt i) (D'.exchAt i) :=
  lift (F := fun X => X.exchAt i) (fun h => GDeriv.Step.exchAt i h) h

theorem exchWord (V : Coxeter.Word) {L : List Formula} {D D' : GDeriv L}
    (h : GDeriv.Steps D D') : GDeriv.Steps (D.exchWord V) (D'.exchWord V) :=
  lift (F := fun X => X.exchWord V) (fun h => GDeriv.Step.exchWord V h) h

/-- **Congruence of the positional cut in its left premise.** -/
theorem cutAtL {L₁ L₂ : List Formula} {D D' : GDeriv L₁} (k : Nat) (hk : k < L₁.length)
    (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual)
    (h : GDeriv.Steps D D') :
    GDeriv.Steps (GDeriv.cutAt D k hk d₂ l hl hd) (GDeriv.cutAt D' k hk d₂ l hl hd) :=
  lift (F := fun X => GDeriv.cutAt X k hk d₂ l hl hd)
    (fun h => GDeriv.Step.cutAtL k hk d₂ l hl hd h) h

/-- **Congruence of the positional cut in its right premise.** -/
theorem cutAtR {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
    {E E' : GDeriv L₂} (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual)
    (h : GDeriv.Steps E E') :
    GDeriv.Steps (GDeriv.cutAt d₁ k hk E l hl hd) (GDeriv.cutAt d₁ k hk E' l hl hd) :=
  lift (F := fun X => GDeriv.cutAt d₁ k hk X l hl hd)
    (fun h => GDeriv.Step.cutAtR d₁ k hk l hl hd h) h

theorem parAt (X : List Formula) {A B : Formula} {Y : List Formula}
    {D D' : GDeriv (X ++ A :: B :: Y)} (h : GDeriv.Steps D D') :
    GDeriv.Steps (GDeriv.parAt X D) (GDeriv.parAt X D') :=
  lift (F := GDeriv.parAt X) (fun h => GDeriv.Step.parAt X h) h

theorem tensorAtL (X : List Formula) {A B : Formula} {Y Z : List Formula}
    {D D' : GDeriv (X ++ A :: Y)} (e : GDeriv (B :: Z)) (h : GDeriv.Steps D D') :
    GDeriv.Steps (GDeriv.tensorAtL X D e) (GDeriv.tensorAtL X D' e) :=
  lift (F := fun Q => GDeriv.tensorAtL X Q e) (fun h => GDeriv.Step.tensorAtL X e h) h

theorem tensorAtR (X : List Formula) {A B : Formula} {Y Z : List Formula}
    (e : GDeriv (A :: Y)) {D D' : GDeriv (X ++ B :: Z)} (h : GDeriv.Steps D D') :
    GDeriv.Steps (GDeriv.tensorAtR X e D) (GDeriv.tensorAtR X e D') :=
  lift (F := fun Q => GDeriv.tensorAtR X e Q) (fun h => GDeriv.Step.tensorAtR X e h) h

end GDeriv.Steps

end StepsContext

/-! ## The rules, case by case -/

section Cases

theorem dual_inj' {A B : Formula} (h : A.dual = B.dual) : A = B := by
  rw [← Formula.dual_dual A, h, Formula.dual_dual]

theorem par_ne_sequent_dual (e : List GEntry) (k : Nat) (hk : k < (GAxiom.sequent e).length)
    (C D : Formula) : Formula.par C D ≠ ((GAxiom.sequent e)[k]).dual := by
  simp only [GAxiom.sequent, List.getElem_map]
  cases (e[k]'(by simpa [GAxiom.sequent] using hk)).1 <;> simp [lit, Formula.dual]

theorem tensor_ne_sequent_dual (e : List GEntry) (k : Nat) (hk : k < (GAxiom.sequent e).length)
    (C D : Formula) : Formula.tensor C D ≠ ((GAxiom.sequent e)[k]).dual := by
  simp only [GAxiom.sequent, List.getElem_map]
  cases (e[k]'(by simpa [GAxiom.sequent] using hk)).1 <;> simp [lit, Formula.dual]

theorem sequent_ne_tensor (e : List GEntry) (k : Nat) (hk : k < (GAxiom.sequent e).length)
    (C D : Formula) : (GAxiom.sequent e)[k] ≠ Formula.tensor C D := by
  simp only [GAxiom.sequent, List.getElem_map]
  cases (e[k]'(by simpa [GAxiom.sequent] using hk)).1 <;> simp [lit]

theorem sequent_ne_par (e : List GEntry) (k : Nat) (hk : k < (GAxiom.sequent e).length)
    (C D : Formula) : (GAxiom.sequent e)[k] ≠ Formula.par C D := by
  simp only [GAxiom.sequent, List.getElem_map]
  cases (e[k]'(by simpa [GAxiom.sequent] using hk)).1 <;> simp [lit]

/-- **Every redex below the bounds normalises**: a cut formula of size below `n`, cut-free
premises of total size below `s`. -/
def CutNormalisesBelow (n s : Nat) : Prop :=
  ∀ {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (d₂ : GDeriv L₂) (k : Nat) (hk : k < L₁.length)
    (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = L₁[k].dual),
    (L₁[k]).size < n → d₁.size + d₂.size < s → d₁.CutFree → d₂.CutFree →
      (GDeriv.cutAt d₁ k hk d₂ l hl hd).Normalises

theorem GDeriv.cutAt_exch_left {Γ₀ : List Formula} {A B : Formula} {Δ L₂ : List Formula}
    (d₁ : GDeriv (Γ₀ ++ A :: B :: Δ)) (k : Nat) (hk : k < (Γ₀ ++ B :: A :: Δ).length)
    (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length) (hd : L₂[l] = (Γ₀ ++ B :: A :: Δ)[k].dual)
    (hk₀ : k < (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ)).length)
    (hd₀ : L₂[l] = (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ))[k].dual) :
    GDeriv.cutAt (GDeriv.exch Γ₀ d₁) k hk d₂ l hl hd =
      (GDeriv.cutAt (d₁.exchAt Γ₀.length) k hk₀ d₂ l hl hd₀).cast
        (congrArg (fun L => L.eraseIdx k ++ L₂.eraseIdx l) (swapAt_exch Γ₀ A B Δ)) := by
  rw [GDeriv.exch_eq_exchAt, GDeriv.cutAt_cast_left]

theorem GDeriv.cutAt_exch_right {L₁ : List Formula} {Γ₀ : List Formula} {A B : Formula}
    {Δ : List Formula} (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length)
    (d₂ : GDeriv (Γ₀ ++ A :: B :: Δ)) (l : Nat) (hl : l < (Γ₀ ++ B :: A :: Δ).length)
    (hd : (Γ₀ ++ B :: A :: Δ)[l] = L₁[k].dual)
    (hl₀ : l < (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ)).length)
    (hd₀ : (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ))[l] = L₁[k].dual) :
    GDeriv.cutAt d₁ k hk (GDeriv.exch Γ₀ d₂) l hl hd =
      (GDeriv.cutAt d₁ k hk (d₂.exchAt Γ₀.length) l hl₀ hd₀).cast
        (congrArg (fun L => L₁.eraseIdx k ++ L.eraseIdx l) (swapAt_exch Γ₀ A B Δ)) := by
  rw [GDeriv.exch_eq_exchAt, GDeriv.cutAt_cast_right]

/-- **Left exchange**: `exchL` or `exchLCut`. -/
theorem normalises_exchLeft {n s : Nat} (ih : CutNormalisesBelow n s) {Γ₀ : List Formula}
    {A B : Formula} {Δ L₂ : List Formula} (d₁ : GDeriv (Γ₀ ++ A :: B :: Δ)) (k : Nat)
    (hk : k < (Γ₀ ++ B :: A :: Δ).length) (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length)
    (hd : L₂[l] = (Γ₀ ++ B :: A :: Δ)[k].dual) (hn : ((Γ₀ ++ B :: A :: Δ)[k]).size < n)
    (hs : (GDeriv.exch Γ₀ d₁).size + d₂.size < s + 1) (h₁ : d₁.CutFree) (h₂ : d₂.CutFree) :
    (GDeriv.cutAt (GDeriv.exch Γ₀ d₁) k hk d₂ l hl hd).Normalises := by
  have hk₀ : k < (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ)).length := by simpa using hk
  have hd₀ : L₂[l] = (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ))[k].dual := by
    rw [List.getElem_of_eq (swapAt_exch Γ₀ A B Δ) hk₀]
    exact hd
  rw [GDeriv.cutAt_exch_left d₁ k hk d₂ l hl hd hk₀ hd₀]
  apply GDeriv.Normalises.cast
  have hsz : d₁.size + d₂.size < s := by simp only [GDeriv.size] at hs; omega
  have hi : Γ₀.length + 1 < (Γ₀ ++ A :: B :: Δ).length := by simp
  by_cases hki : k = Γ₀.length ∨ k = Γ₀.length + 1
  · have hk' : (if k = Γ₀.length then Γ₀.length + 1 else Γ₀.length) <
        (Γ₀ ++ A :: B :: Δ).length := by split <;> simp
    have hd' : L₂[l] =
        (Γ₀ ++ A :: B :: Δ)[if k = Γ₀.length then Γ₀.length + 1 else Γ₀.length].dual := by
      rw [hd₀, getElem_swapAt_other hi hki hk₀ hk']
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.exchLCut d₁ Γ₀.length hi k hk₀ hki d₂
      l hl hd₀ hk' hd' (by rw [eraseIdx_swapAt_other hi hki]))) ?_
    refine GDeriv.Normalises.cast _ (ih d₁ d₂ _ hk' l hl hd' ?_ hsz h₁ h₂)
    rw [dual_inj' (hd'.symm.trans hd)]
    exact hn
  · have hki' : k ≠ Γ₀.length ∧ k ≠ Γ₀.length + 1 :=
      ⟨fun h => hki (.inl h), fun h => hki (.inr h)⟩
    have hk' : k < (Γ₀ ++ A :: B :: Δ).length := by simpa using hk
    have hd' : L₂[l] = (Γ₀ ++ A :: B :: Δ)[k].dual := by
      rw [hd₀, getElem_swapAt_of_ne hki' hk₀ hk']
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.exchL d₁ Γ₀.length hi k hk₀ hki' d₂ l
      hl hd₀ hk' hd' (swapAt_eraseIdx_append hi hk' hki' _))) ?_
    refine GDeriv.Normalises.cast _ (GDeriv.Normalises.exchAt _ (ih d₁ d₂ k hk' l hl hd' ?_ hsz h₁ h₂))
    rw [dual_inj' (hd'.symm.trans hd)]
    exact hn

/-- **Right exchange**: `exchR` or `exchRCut`. -/
theorem normalises_exchRight {n s : Nat} (ih : CutNormalisesBelow n s) {L₁ : List Formula}
    (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) {Γ₀ : List Formula} {A B : Formula}
    {Δ : List Formula} (d₂ : GDeriv (Γ₀ ++ A :: B :: Δ)) (l : Nat)
    (hl : l < (Γ₀ ++ B :: A :: Δ).length) (hd : (Γ₀ ++ B :: A :: Δ)[l] = L₁[k].dual)
    (hn : (L₁[k]).size < n) (hs : d₁.size + (GDeriv.exch Γ₀ d₂).size < s + 1)
    (h₁ : d₁.CutFree) (h₂ : d₂.CutFree) :
    (GDeriv.cutAt d₁ k hk (GDeriv.exch Γ₀ d₂) l hl hd).Normalises := by
  have hl₀ : l < (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ)).length := by simpa using hl
  have hd₀ : (Coxeter.swapAt Γ₀.length (Γ₀ ++ A :: B :: Δ))[l] = L₁[k].dual := by
    rw [List.getElem_of_eq (swapAt_exch Γ₀ A B Δ) hl₀]
    exact hd
  rw [GDeriv.cutAt_exch_right d₁ k hk d₂ l hl hd hl₀ hd₀]
  apply GDeriv.Normalises.cast
  have hsz : d₁.size + d₂.size < s := by simp only [GDeriv.size] at hs; omega
  have hi : Γ₀.length + 1 < (Γ₀ ++ A :: B :: Δ).length := by simp
  by_cases hli : l = Γ₀.length ∨ l = Γ₀.length + 1
  · have hl' : (if l = Γ₀.length then Γ₀.length + 1 else Γ₀.length) <
        (Γ₀ ++ A :: B :: Δ).length := by split <;> simp
    have hd' : (Γ₀ ++ A :: B :: Δ)[if l = Γ₀.length then Γ₀.length + 1 else Γ₀.length] =
        L₁[k].dual := by
      rw [← hd₀, getElem_swapAt_other hi hli hl₀ hl']
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.exchRCut d₁ k hk d₂ Γ₀.length hi l hl₀
      hli hd₀ hl' hd' (by rw [eraseIdx_swapAt_other hi hli]))) ?_
    exact GDeriv.Normalises.cast _ (ih d₁ d₂ k hk _ hl' hd' hn hsz h₁ h₂)
  · have hli' : l ≠ Γ₀.length ∧ l ≠ Γ₀.length + 1 :=
      ⟨fun h => hli (.inl h), fun h => hli (.inr h)⟩
    have hl' : l < (Γ₀ ++ A :: B :: Δ).length := by simpa using hl
    have hd' : (Γ₀ ++ A :: B :: Δ)[l] = L₁[k].dual := by
      rw [← hd₀, getElem_swapAt_of_ne hli' hl₀ hl']
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.exchR d₁ k hk d₂ Γ₀.length hi l hl₀
      hli' hd₀ hl' hd' (swapAt_append_eraseIdx _ hli'))) ?_
    exact GDeriv.Normalises.cast _ (GDeriv.Normalises.exchAt _ (ih d₁ d₂ k hk l hl' hd' hn hsz h₁ h₂))

/-- **Left `⅋`**: `parL`. -/
theorem normalises_parLeft {n s : Nat} (ih : CutNormalisesBelow n s) {A B : Formula}
    {Γ L₂ : List Formula} (d₁ : GDeriv (A :: B :: Γ)) (k : Nat)
    (hk : k + 1 < (Formula.par A B :: Γ).length) (d₂ : GDeriv L₂) (l : Nat) (hl : l < L₂.length)
    (hd : L₂[l] = (Formula.par A B :: Γ)[k + 1].dual)
    (hn : ((Formula.par A B :: Γ)[k + 1]).size < n) (hs : (GDeriv.par d₁).size + d₂.size < s + 1)
    (h₁ : d₁.CutFree) (h₂ : d₂.CutFree) :
    (GDeriv.cutAt (.par d₁) (k + 1) hk d₂ l hl hd).Normalises := by
  have hk' : k + 2 < (A :: B :: Γ).length := by simp only [List.length_cons] at hk ⊢; omega
  refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.parL d₁ k hk d₂ l hl hd hk' hd)) ?_
  exact (ih d₁ d₂ (k + 2) hk' l hl hd hn (by simp only [GDeriv.size] at hs; omega) h₁ h₂).par

/-- **Left `⊗`**: `tensorLL` or `tensorLR`. -/
theorem normalises_tensorLeft {n s : Nat} (ih : CutNormalisesBelow n s) {A B : Formula}
    {Γa Γb L₂ : List Formula} (d₁a : GDeriv (A :: Γa)) (d₁b : GDeriv (B :: Γb)) (k : Nat)
    (hk : k + 1 < (Formula.tensor A B :: (Γa ++ Γb)).length) (d₂ : GDeriv L₂) (l : Nat)
    (hl : l < L₂.length) (hd : L₂[l] = (Formula.tensor A B :: (Γa ++ Γb))[k + 1].dual)
    (hn : ((Formula.tensor A B :: (Γa ++ Γb))[k + 1]).size < n)
    (hs : (GDeriv.tensor d₁a d₁b).size + d₂.size < s + 1) (h₁a : d₁a.CutFree)
    (h₁b : d₁b.CutFree) (h₂ : d₂.CutFree) :
    (GDeriv.cutAt (.tensor d₁a d₁b) (k + 1) hk d₂ l hl hd).Normalises := by
  by_cases hka : k < Γa.length
  · have hk' : k + 1 < (A :: Γa).length := by simp only [List.length_cons]; omega
    have hd' : L₂[l] = (A :: Γa)[k + 1].dual := by
      rw [hd]
      simp only [List.getElem_cons_succ, List.getElem_append_left hka]
    have h : Coxeter.swapWord
          (blockWord ((Γa.eraseIdx k).length + 1) (L₂.eraseIdx l).length Γb.length)
          (Formula.tensor A B :: ((Γa.eraseIdx k ++ L₂.eraseIdx l) ++ Γb)) =
        (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l := by
      have e := swapWord_blockWord (L₂.eraseIdx l) [] Γb (Formula.tensor A B :: Γa.eraseIdx k)
      simp only [List.length_cons, List.append_nil, List.cons_append] at e
      rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_lt_length hka, List.cons_append,
        List.append_assoc, ← e, List.append_assoc]
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.tensorLL d₁a d₁b k hka hk d₂ l hl hd
      hk' hd' h)) ?_
    refine GDeriv.Normalises.cast _ (GDeriv.Normalises.exchWord _ (GDeriv.Normalises.tensorL d₁b h₁b
      (ih d₁a d₂ (k + 1) hk' l hl hd' ?_ (by simp only [GDeriv.size] at hs; omega) h₁a h₂)))
    rw [dual_inj' (hd'.symm.trans hd)]
    exact hn
  · have hka' : Γa.length ≤ k := by omega
    have hk' : k - Γa.length + 1 < (B :: Γb).length := by
      simp only [List.length_cons, List.length_append] at hk ⊢; omega
    have hd' : L₂[l] = (B :: Γb)[k - Γa.length + 1].dual := by
      rw [hd]
      simp only [List.getElem_cons_succ, List.getElem_append_right hka']
    have h : Formula.tensor A B :: (Γa ++ (Γb.eraseIdx (k - Γa.length) ++ L₂.eraseIdx l)) =
        (Formula.tensor A B :: (Γa ++ Γb)).eraseIdx (k + 1) ++ L₂.eraseIdx l := by
      rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_length_le hka']
      simp only [List.cons_append, List.append_assoc]
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.tensorLR d₁a d₁b k hka' hk d₂ l hl hd
      hk' hd' h)) ?_
    refine GDeriv.Normalises.cast _ (GDeriv.Normalises.tensorR d₁a h₁a
      (ih d₁b d₂ _ hk' l hl hd' ?_ (by simp only [GDeriv.size] at hs; omega) h₁b h₂))
    rw [dual_inj' (hd'.symm.trans hd)]
    exact hn

/-- **Right `⅋`**: `parR`. -/
theorem normalises_parRight {n s : Nat} (ih : CutNormalisesBelow n s) {L₁ : List Formula}
    (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) {C D : Formula} {Θ : List Formula}
    (d₂ : GDeriv (C :: D :: Θ)) (l : Nat) (hl : l + 1 < (Formula.par C D :: Θ).length)
    (hd : (Formula.par C D :: Θ)[l + 1] = L₁[k].dual) (hn : (L₁[k]).size < n)
    (hs : d₁.size + (GDeriv.par d₂).size < s + 1) (h₁ : d₁.CutFree) (h₂ : d₂.CutFree) :
    (GDeriv.cutAt d₁ k hk (.par d₂) (l + 1) hl hd).Normalises := by
  have hl' : l + 2 < (C :: D :: Θ).length := by simp only [List.length_cons] at hl ⊢; omega
  refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.parR d₁ k hk d₂ l hl hd hl' hd)) ?_
  exact (ih d₁ d₂ k hk (l + 2) hl' hd hn (by simp only [GDeriv.size] at hs; omega) h₁ h₂).parAt _

/-- **Right `⊗`**: `tensorRL` or `tensorRR`. -/
theorem normalises_tensorRight {n s : Nat} (ih : CutNormalisesBelow n s) {L₁ : List Formula}
    (d₁ : GDeriv L₁) (k : Nat) (hk : k < L₁.length) {C D : Formula} {Θa Θb : List Formula}
    (d₂a : GDeriv (C :: Θa)) (d₂b : GDeriv (D :: Θb)) (l : Nat)
    (hl : l + 1 < (Formula.tensor C D :: (Θa ++ Θb)).length)
    (hd : (Formula.tensor C D :: (Θa ++ Θb))[l + 1] = L₁[k].dual) (hn : (L₁[k]).size < n)
    (hs : d₁.size + (GDeriv.tensor d₂a d₂b).size < s + 1) (h₁ : d₁.CutFree)
    (h₂a : d₂a.CutFree) (h₂b : d₂b.CutFree) :
    (GDeriv.cutAt d₁ k hk (.tensor d₂a d₂b) (l + 1) hl hd).Normalises := by
  by_cases hla : l < Θa.length
  · have hl' : l + 1 < (C :: Θa).length := by simp only [List.length_cons]; omega
    have hd' : (C :: Θa)[l + 1] = L₁[k].dual := by
      rw [← hd]
      simp only [List.getElem_cons_succ, List.getElem_append_left hla]
    have h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa.eraseIdx l ++ Θb) =
        L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1) := by
      rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_lt_length hla]
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.tensorRL d₁ k hk d₂a d₂b l hla hl hd
      hl' hd' h)) ?_
    exact GDeriv.Normalises.cast _ (GDeriv.Normalises.tensorAtL _ d₂b h₂b
      (ih d₁ d₂a k hk (l + 1) hl' hd' hn (by simp only [GDeriv.size] at hs; omega) h₁ h₂a))
  · have hla' : Θa.length ≤ l := by omega
    have hl' : l - Θa.length + 1 < (D :: Θb).length := by
      simp only [List.length_cons, List.length_append] at hl ⊢; omega
    have hd' : (D :: Θb)[l - Θa.length + 1] = L₁[k].dual := by
      rw [← hd]
      simp only [List.getElem_cons_succ, List.getElem_append_right hla']
    have h : L₁.eraseIdx k ++ Formula.tensor C D :: (Θa ++ Θb.eraseIdx (l - Θa.length)) =
        L₁.eraseIdx k ++ (Formula.tensor C D :: (Θa ++ Θb)).eraseIdx (l + 1) := by
      rw [List.eraseIdx_cons_succ, List.eraseIdx_append_of_length_le hla']
    refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.tensorRR d₁ k hk d₂a d₂b l hla' hl hd
      hl' hd' h)) ?_
    exact GDeriv.Normalises.cast _ (GDeriv.Normalises.tensorAtR _ d₂a h₂a
      (ih d₁ d₂b k hk _ hl' hd' hn (by simp only [GDeriv.size] at hs; omega) h₁ h₂b))

/-- **The key case `⊗` against `⅋`**: `tensorPar`, then the two smaller cuts, the inner one first,
its normal form placed under the outer one by congruence. -/
theorem normalises_tensorPar {n : Nat} (ihn : ∀ s, CutNormalisesBelow n s) {B C : Formula}
    {Γ Δ Θ : List Formula} (d₁a : GDeriv (B :: Γ)) (d₁b : GDeriv (C :: Δ))
    (d₂ : GDeriv (B.dual :: C.dual :: Θ)) (hk : 0 < (Formula.tensor B C :: (Γ ++ Δ)).length)
    (hl : 0 < (Formula.par B.dual C.dual :: Θ).length)
    (hd : (Formula.par B.dual C.dual :: Θ)[0] = (Formula.tensor B C :: (Γ ++ Δ))[0].dual)
    (hn : (Formula.tensor B C).size < n + 1) (h₁a : d₁a.CutFree) (h₁b : d₁b.CutFree)
    (h₂ : d₂.CutFree) :
    (GDeriv.cutAt (.tensor d₁a d₁b) 0 hk (.par d₂) 0 hl hd).Normalises := by
  have hk₁ : 0 < (C :: Δ).length := by simp
  have hl₁ : 1 < (B.dual :: C.dual :: Θ).length := by simp
  have hk₂ : 0 < (B :: Γ).length := by simp
  have hl₂ : Δ.length < (Δ ++ B.dual :: Θ).length := by simp
  have hd₂ : (Δ ++ B.dual :: Θ)[Δ.length] = (B :: Γ)[0].dual := by simp
  have h : Γ ++ (Δ ++ B.dual :: Θ).eraseIdx Δ.length = (Γ ++ Δ) ++ Θ := by
    rw [List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self, List.eraseIdx_cons_zero,
      List.append_assoc]
  have hsB : B.size < n := by simp only [Formula.size] at hn; omega
  have hsC : C.size < n := by simp only [Formula.size] at hn; omega
  refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.tensorPar d₁a d₁b d₂ hk hl hd hk₁ hl₁ rfl
    hk₂ hl₂ hd₂ h)) ?_
  apply GDeriv.Normalises.cast
  obtain ⟨d', hd'c, hsteps⟩ := ihn _ d₁b d₂ 0 hk₁ 1 hl₁ rfl hsC (Nat.lt_succ_self _) h₁b h₂
  refine GDeriv.Normalises.of_steps
    (GDeriv.Steps.lift (fun h => GDeriv.Step.cutAtR d₁a 0 hk₂ Δ.length hl₂ hd₂ h) hsteps) ?_
  exact ihn _ d₁a d' 0 hk₂ Δ.length hl₂ hd₂ hsB (Nat.lt_succ_self _) h₁a hd'c

/-- **The key case `⅋` against `⊗`**: `parTensor`, then the two smaller cuts, the inner one first,
its normal form placed under the outer one by congruence. -/
theorem normalises_parTensor {n : Nat} (ihn : ∀ s, CutNormalisesBelow n s) {B C : Formula}
    {Γ Θ Θ' : List Formula} (d₁ : GDeriv (B :: C :: Γ)) (d₂a : GDeriv (B.dual :: Θ))
    (d₂b : GDeriv (C.dual :: Θ')) (hk : 0 < (Formula.par B C :: Γ).length)
    (hl : 0 < (Formula.tensor B.dual C.dual :: (Θ ++ Θ')).length)
    (hd : (Formula.tensor B.dual C.dual :: (Θ ++ Θ'))[0] = (Formula.par B C :: Γ)[0].dual)
    (hn : (Formula.par B C).size < n + 1) (h₁ : d₁.CutFree) (h₂a : d₂a.CutFree)
    (h₂b : d₂b.CutFree) :
    (GDeriv.cutAt (.par d₁) 0 hk (.tensor d₂a d₂b) 0 hl hd).Normalises := by
  have hk₁ : 0 < (B :: C :: Γ).length := by simp
  have hl₁ : 0 < (B.dual :: Θ).length := by simp
  have hk₂ : 0 < (C :: (Γ ++ Θ)).length := by simp
  have hl₂ : 0 < (C.dual :: Θ').length := by simp
  have hsB : B.size < n := by simp only [Formula.size] at hn; omega
  have hsC : C.size < n := by simp only [Formula.size] at hn; omega
  refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.parTensor d₁ d₂a d₂b hk hl hd hk₁ hl₁ rfl
    hk₂ hl₂ rfl (List.append_assoc _ _ _))) ?_
  apply GDeriv.Normalises.cast
  obtain ⟨d', hd'c, hsteps⟩ := ihn _ d₁ d₂a 0 hk₁ 0 hl₁ rfl hsB (Nat.lt_succ_self _) h₁ h₂a
  refine GDeriv.Normalises.of_steps
    (GDeriv.Steps.lift (fun h => GDeriv.Step.cutAtL 0 hk₂ d₂b 0 hl₂ rfl h) hsteps) ?_
  exact ihn _ d' d₂b 0 hk₂ 0 hl₂ rfl hsC (Nat.lt_succ_self _) hd'c h₂b

/-- **The axiom case**: `axAx`, one step to a cut-free derivation. -/
theorem normalises_axAx (e₁ e₂ : List GEntry) (h₁ : GAxiom e₁) (h₂ : GAxiom e₂) (k l : Nat)
    (hk : k < (GAxiom.sequent e₁).length) (hl : l < (GAxiom.sequent e₂).length)
    (hd : (GAxiom.sequent e₂)[l] = ((GAxiom.sequent e₁)[k]).dual) :
    (GDeriv.cutAt (.ax e₁ h₁) k hk (.ax e₂ h₂) l hl hd).Normalises := by
  refine GDeriv.Normalises.of_step (.root (GDeriv.CutRed.axAx e₁ e₂ h₁ h₂ k l hk hl hd))
    ⟨_, ?_, .refl _⟩
  exact GDeriv.cutFree_cast _ trivial

end Cases

/-! ## Weak normalisation -/

section Normalisation

/-- **Every redex with cut-free premises normalises**, by induction on the size of the cut formula,
then on the total size of the premises. Every case is a rule: a left rule when the left premise
ends with an exchange, or with `⅋` or `⊗` away from the cut formula; otherwise a right rule in the
same cases; otherwise both cut formulas are principal or axiom literals, and the case is `axAx`,
`tensorPar` or `parTensor` (a literal's dual is a literal, and `⊗` is dual to `⅋`). -/
theorem cutNormalisesBelow : ∀ n s : Nat, CutNormalisesBelow n s := by
  intro n
  induction n with
  | zero => intro s L₁ L₂ d₁ d₂ k hk l hl hd hn; exact absurd hn (Nat.not_lt_zero _)
  | succ n ihn =>
    intro s
    induction s with
    | zero => intro L₁ L₂ d₁ d₂ k hk l hl hd _ hs; exact absurd hs (Nat.not_lt_zero _)
    | succ s ihs =>
      intro L₁ L₂ d₁ d₂ k hk l hl hd hn hs h₁ h₂
      cases d₁ with
      | cut _ _ => exact False.elim h₁
      | exch Γ₀ d₁ => exact normalises_exchLeft ihs d₁ k hk d₂ l hl hd hn hs h₁ h₂
      | @par A B Γ d₁ =>
        cases k with
        | succ k => exact normalises_parLeft ihs d₁ k hk d₂ l hl hd hn hs h₁ h₂
        | zero =>
          cases d₂ with
          | cut _ _ => exact False.elim h₂
          | exch Γ₀ d₂ => exact normalises_exchRight ihs _ 0 hk d₂ l hl hd hn hs h₁ h₂
          | par d₂ =>
            cases l with
            | succ l => exact normalises_parRight ihs _ 0 hk d₂ l hl hd hn hs h₁ h₂
            | zero => exact absurd hd (by simp [Formula.dual])
          | @tensor C D Θa Θb d₂a d₂b =>
            cases l with
            | succ l =>
              exact normalises_tensorRight ihs _ 0 hk d₂a d₂b l hl hd hn hs h₁ h₂.1 h₂.2
            | zero =>
              have hCD : C = A.dual ∧ D = B.dual := by simpa [Formula.dual] using hd
              obtain ⟨rfl, rfl⟩ := hCD
              exact normalises_parTensor ihn d₁ d₂a d₂b hk hl hd hn h₁ h₂.1 h₂.2
          | ax e₂ _ => exact absurd hd (sequent_ne_tensor e₂ l hl _ _)
      | @tensor A B Γa Γb d₁a d₁b =>
        cases k with
        | succ k => exact normalises_tensorLeft ihs d₁a d₁b k hk d₂ l hl hd hn hs h₁.1 h₁.2 h₂
        | zero =>
          cases d₂ with
          | cut _ _ => exact False.elim h₂
          | exch Γ₀ d₂ => exact normalises_exchRight ihs _ 0 hk d₂ l hl hd hn hs h₁ h₂
          | @par C D Θ d₂ =>
            cases l with
            | succ l => exact normalises_parRight ihs _ 0 hk d₂ l hl hd hn hs h₁ h₂
            | zero =>
              have hCD : C = A.dual ∧ D = B.dual := by simpa [Formula.dual] using hd
              obtain ⟨rfl, rfl⟩ := hCD
              exact normalises_tensorPar ihn d₁a d₁b d₂ hk hl hd hn h₁.1 h₁.2 h₂
          | tensor d₂a d₂b =>
            cases l with
            | succ l =>
              exact normalises_tensorRight ihs _ 0 hk d₂a d₂b l hl hd hn hs h₁ h₂.1 h₂.2
            | zero => exact absurd hd (by simp [Formula.dual])
          | ax e₂ _ => exact absurd hd (sequent_ne_par e₂ l hl _ _)
      | ax e₁ he₁ =>
        cases d₂ with
        | cut _ _ => exact False.elim h₂
        | exch Γ₀ d₂ => exact normalises_exchRight ihs _ k hk d₂ l hl hd hn hs h₁ h₂
        | par d₂ =>
          cases l with
          | succ l => exact normalises_parRight ihs _ k hk d₂ l hl hd hn hs h₁ h₂
          | zero => exact absurd hd (par_ne_sequent_dual e₁ k hk _ _)
        | tensor d₂a d₂b =>
          cases l with
          | succ l => exact normalises_tensorRight ihs _ k hk d₂a d₂b l hl hd hn hs h₁ h₂.1 h₂.2
          | zero => exact absurd hd (tensor_ne_sequent_dual e₁ k hk _ _)
        | ax e₂ he₂ => exact normalises_axAx e₁ e₂ he₁ he₂ k l hk hl hd

/-- **Weak normalisation of a positional cut between cut-free derivations.** -/
theorem GDeriv.cutAt_normalises {L₁ L₂ : List Formula} (d₁ : GDeriv L₁) (d₂ : GDeriv L₂)
    (h₁ : d₁.CutFree) (h₂ : d₂.CutFree) (k l : Nat) (hk : k < L₁.length) (hl : l < L₂.length)
    (hd : L₂[l] = L₁[k].dual) :
    ∃ d, d.CutFree ∧ GDeriv.Steps (GDeriv.cutAt d₁ k hk d₂ l hl hd) d :=
  cutNormalisesBelow _ _ d₁ d₂ k hk l hl hd (Nat.lt_succ_self _) (Nat.lt_succ_self _) h₁ h₂

/-- **Weak normalisation**: every derivation of G, with cuts anywhere, reduces in finitely many
steps to a cut-free derivation. Structural: normalise the premises of a cut by congruence, read the
cut as the positional cut at `0` and `0` (`GDeriv.cut_eq_cutAt`), and normalise it. -/
theorem GDeriv.exists_cutFree_steps : ∀ {Γ : List Formula} (D : GDeriv Γ),
    ∃ d, d.CutFree ∧ GDeriv.Steps D d
  | _, .ax e h => ⟨.ax e h, trivial, .refl _⟩
  | _, .par D => GDeriv.Normalises.par (GDeriv.exists_cutFree_steps D)
  | _, .tensor D E => by
      obtain ⟨d, hd, hD⟩ := GDeriv.exists_cutFree_steps D
      obtain ⟨e, he, hE⟩ := GDeriv.exists_cutFree_steps E
      exact ⟨.tensor d e, And.intro hd he, (GDeriv.Steps.tensorL E hD).trans (GDeriv.Steps.tensorR d hE)⟩
  | _, .exch Γ D => GDeriv.Normalises.exch Γ (GDeriv.exists_cutFree_steps D)
  | _, .cut D E => by
      obtain ⟨d, hd, hD⟩ := GDeriv.exists_cutFree_steps D
      obtain ⟨e, he, hE⟩ := GDeriv.exists_cutFree_steps E
      refine GDeriv.Normalises.of_steps ((GDeriv.Steps.cutL E hD).trans (GDeriv.Steps.cutR d hE)) ?_
      rw [GDeriv.cut_eq_cutAt]
      exact GDeriv.cutAt_normalises d e hd he 0 0 _ _ rfl

end Normalisation

end TranscendentalSyntax.MLL.ProbeMultiplicative
