/-!
# The localised stellar model: Shulman's Definition 7.2 for right-sided sequents, as an interface

A transcription of Shulman's Definition 7.2 (arXiv 1806.06082, §7) for `X = {0} × N`, the
right-sided case: of its data only the hom-sets `P(; Δ)`, the identities `1^r_A ∈ P(; A, A•)` and
the compositions `∘^r_A` exist. This is an experimental interface for the model's laws: the records
are the form in which `LocalisedStellar.ArrowStarPolycategory` states the laws of the arrows of the
localised stellar model ((V0) in #58, C3), and the facts on permutations exist only to state those
laws, not as a general theory of `∗`-polycategories. They are in a module of their own because they
are not the records of `LocalisedStellar.CyclicOperadLaws`: those are Curien and Obradović's, with
named entries, renamings and a partial composition; these transcribe Definition 7.2, which builds
on lists of objects, the action of their permutations and a total composition, positions and not
names. The module does not import the model. Like the model, it is in the experiments (role X).

**Isomorphisms of lists** (`ListIso Γ Γ'`): the object-preserving permutations of Shulman's §2,
given as the entries of `Γ`, in order, each with its position in `Γ'`. They are `refl`, `trans`
(through `renameBy`), `ofEq` (how an equality of lists is read), `cast`, and `swap` (two adjacent
blocks exchanged). The permutations of the axioms are made of `swap`: `unitLeft`, `unitRight`,
`composites`, `parallelOutBA`, `parallelOutAB`, `parallelInAB`, `parallelInBA`. That of equivariance
is `cutSum σ ρ`, for permutations `σ` and `ρ` of the two operands that keep the cut entries.

**The definition** (`RightStarPolycategory`, and `RightStarPolycategoryUnits` with identities). The
bullets of Definition 7.2, for `i = j = r`:
- a strict involution on the objects (`dual_dual`);
- a hom-set `Hom Δ` for every list, the `(0, 0)`-ary one included, as `(0, 0) ∈ {0} × N`;
- an action of the isomorphisms of lists, functorial (`act_refl`, `act_trans`);
- the composition `comp A`, from `Hom (Ψ₁, A•, Ψ₂) × Hom (Δ₁, A, Δ₂)` to `Hom (Δ₁, Δ₂, Ψ₁, Ψ₂)`;
- the clause on composites: of the six composites in Shulman's list only `g ∘^r_A f` and
  `(f ∘^r_{A•} g)^τ` exist, and they are equal (`composites`);
- (2.4), (2.5), (2.6), each in the two orders of the two cut entries of the arrow that has both
  (`assoc_after`, `assoc_before`, `parallel_out_ba`, `parallel_out_ab`, `parallel_in_ab`,
  `parallel_in_ba`), and (2.7) (`equivariance`);
- with identities, the unit laws. Shulman states them where both sides make sense: `1_A ∘ f = f`
  when `A` is the last entry of `f`, and `f ∘ 1_A = f` when `A•` is the first. These are his axioms,
  `unit_left_last` and `unit_right_first`. The fields `unit_left` and `unit_right` are stronger
  forms: the laws at every position of the cut entry, with the permutation that puts the identity's
  remaining entry where the cut entry was. By (2.7) and functoriality they follow from the literal
  ones [hand].

**Where the transcription differs from the letter of the definition.**
- *Equal lists.* Shulman's lists are equal as lists. Ours, such as `(Γ ++ Δ) ++ Λ` and
  `Γ ++ (Δ ++ Λ)`, or `Δ₁ ++ A•• :: Δ₂` and `Δ₁ ++ A :: Δ₂`, are equal after a proof, and an arrow
  is read over the equal list by the identity permutation `ListIso.ofEq`. The axioms carry these
  where the two sides need them. The involution is strict as an equation (`dual_dual`), not by
  definition.
- *The action.* Shulman's action is indexed by the isomorphisms `Δ• ≅ Σ•`, ours by `Δ ≅ Σ`. They
  correspond one to one, since `•` acts entry by entry and is an involution [hand].
- *Occurrences.* A composite along `A` is taken at a given occurrence of `A` (the split
  `Δ₁, A, Δ₂`), as in Shulman's notation. Equivariance asks the permutations to take the cut
  occurrences to the cut occurrences (`hσ`, `hρ`).

**Transfer and isomorphisms.** The laws pass along a surjective map that commutes with the
action and the composition (`RightStarPolycategory.of_surjective`): a quotient of the hom-sets
inherits them. An isomorphism of `∗`-polycategories with units on the same objects (`StarIsoUnits`)
is a bijection on each hom-set, given with its inverse, that commutes with the action, the
composition and the identities; on objects it is the identity, which commutes with `dual`. Its
inverse commutes with them too (`StarIsoUnits.inv_act`, `StarIsoUnits.inv_comp`,
`StarIsoUnits.inv_ident`), and two such isomorphisms compose (`StarIsoUnits.trans`).
`LocalisedStellar.ErasedArrowClasses` uses the transfer and the isomorphisms,
`LocalisedStellar.GNetStarPolycategory` the inverse's laws, and
`LocalisedStellar.CompositionAgreement` the composite.

**What it does not say.** Only `X = {0} × N`, with `i = r`: the compositions of other sides and the
passage to `N × N` (Shulman's Theorem 7.9), that is to Hyland's `∗`-polycategories, are not
transcribed. No freeness, no coherence law, no units of a tensor.

**Changes from the research proofs.** The probe `Probe/PolycategoryStarDef.lean`, of branch
`research/c3-v0-multiplicative` at `425e24c`, unchanged but for the core's `List.zipIdx_map_fst` and
`List.zipIdx_map_snd`, for the probe's `map_fst_zipIdx` and `map_snd_zipIdx`. It is a third abstract
module, beside `LocalisedStellar.LawRecords` and `LocalisedStellar.CyclicOperadLaws`, for size and
focus. `RightStarPolycategory.of_surjective` and `StarIsoUnits` are those of the probe
`Probe/PolycategoryKernelStar.lean`, of branch `research/c3-v0-profiles` at 2a1c06f, unchanged; they
are here, apart from that probe's kernel, since layer 15d of #58's promotion.
`StarIsoUnits.toFun_injective`, `StarIsoUnits.inv_act`, `StarIsoUnits.inv_comp` and
`StarIsoUnits.inv_ident`, of the same probe at `research/c3-v0-multiplicative` d10a4f5, are here,
unchanged, since PR 7B of promotion package 7. `StarIsoUnits.trans`, of the probe
`Probe/PolycategoryCorrespondence.lean` at a415129, is here, unchanged, since PR 8H of promotion
package 8.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-! ## Isomorphisms of lists -/

section ListIsos

variable {α : Type}

/-- **A list with its indices, re-indexed** by a map that moves the indices by a constant. -/
theorem zipIdx_map_index : ∀ (l : List α) (s t : Nat) (g : Nat → Nat),
    (∀ j, j < l.length → g (s + j) = t + j) → (l.zipIdx s).map (fun c => (c.1, g c.2)) = l.zipIdx t
  | [], _, _, _, _ => rfl
  | a :: l, s, t, g, h => by
      rw [List.zipIdx_cons, List.zipIdx_cons, List.map_cons]
      have h₀ : g s = t := by simpa using h 0 (by simp)
      rw [h₀, zipIdx_map_index l (s + 1) (t + 1) g fun j hj => by
        have := h (j + 1) (by simp; omega)
        rw [show s + (j + 1) = s + 1 + j by omega, show t + (j + 1) = t + 1 + j by omega] at this
        exact this]

/-- **An isomorphism of lists** `Γ ≅ Γ'`, an object-preserving permutation (Shulman, §2): the
entries of `Γ`, in order, each with the position that it takes in `Γ'`. As a multiset these are the
entries of `Γ'` with their positions. -/
structure ListIso (Γ Γ' : List α) where
  /-- The entries of `Γ`, with their positions in `Γ'`. -/
  pos : List (α × Nat)
  fst : pos.map Prod.fst = Γ
  perm : pos.Perm (Γ'.zipIdx)

namespace ListIso

variable {Γ Γ' Γ'' Γ₁ Γ₂ Γ₁' Γ₂' : List α}

theorem ext {σ τ : ListIso Γ Γ'} (h : σ.pos = τ.pos) : σ = τ := by
  cases σ
  cases τ
  cases h
  rfl

/-- **The identity.** -/
def refl (Γ : List α) : ListIso Γ Γ := ⟨Γ.zipIdx, List.zipIdx_map_fst 0 Γ, .refl _⟩

/-- **The identity of a list and an equal one.** It is how an equality of lists is read: Shulman's
lists are equal as lists, ours are equal as terms after a proof. -/
def ofEq (h : Γ = Γ') : ListIso Γ Γ' :=
  ⟨Γ'.zipIdx, by rw [List.zipIdx_map_fst]; exact h.symm, .refl _⟩

/-- **The same permutation between equal lists.** -/
def cast (h : Γ₁ = Γ₂) (h' : Γ₁' = Γ₂') (σ : ListIso Γ₁ Γ₁') : ListIso Γ₂ Γ₂' :=
  ⟨σ.pos, h ▸ σ.fst, h' ▸ σ.perm⟩

/-- **An entry renamed through a list**: its index `k` replaced by the index of the `k`-th entry of
the list. -/
def renameBy (P : List (α × Nat)) (c : α × Nat) : α × Nat :=
  (c.1, ((P[c.2]?).map Prod.snd).getD 0)

/-- **A segment of indices, renamed through a list, is the segment of the list.** -/
theorem zipIdx_map_renameBy : ∀ (X : List α) (P₁ PX P₂ : List (α × Nat)),
    PX.map Prod.fst = X → (X.zipIdx P₁.length).map (renameBy (P₁ ++ (PX ++ P₂))) = PX
  | [], _, [], _, _ => rfl
  | [], _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, h => by simp at h
  | x :: X, P₁, p :: PX, P₂, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      rw [List.zipIdx_cons, List.map_cons]
      have e₁ : renameBy (P₁ ++ (p :: PX ++ P₂)) (x, P₁.length) = p := by
        unfold renameBy
        rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.cons_append]
        simp only [List.getElem?_cons_zero, Option.map_some, Option.getD_some]
        rw [← h.1]
      have e₂ := zipIdx_map_renameBy X (P₁ ++ [p]) PX P₂ h.2
      rw [List.length_append, List.length_singleton, List.append_assoc, List.singleton_append]
        at e₂
      rw [e₁, List.cons_append, e₂]

/-- **Composition.** -/
def trans (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'') : ListIso Γ Γ'' where
  pos := σ.pos.map (renameBy τ.pos)
  fst := by
    rw [List.map_map]
    exact σ.fst
  perm := by
    have h := σ.perm.map (renameBy τ.pos)
    have e : (Γ'.zipIdx).map (renameBy τ.pos) = τ.pos := by
      have := zipIdx_map_renameBy Γ' [] τ.pos [] τ.fst
      simpa using this
    rw [e] at h
    exact h.trans τ.perm

/-- **The exchange of two adjacent blocks** `X` and `Y`, with `P` before and `R` after. -/
def swap (P X Y R : List α) : ListIso (P ++ X ++ Y ++ R) (P ++ Y ++ X ++ R) where
  pos := P.zipIdx ++ X.zipIdx (P.length + Y.length) ++ Y.zipIdx P.length ++
    R.zipIdx (P.length + Y.length + X.length)
  fst := by simp only [List.map_append, List.zipIdx_map_fst]
  perm := by
    simp only [List.zipIdx_append, List.length_append, Nat.zero_add]
    rw [List.append_assoc (P.zipIdx) (X.zipIdx _), List.append_assoc (P.zipIdx) (Y.zipIdx _)]
    exact (List.perm_append_comm.append_left _).append_right _

/-! ### The permutations of the axioms -/

/-- **The permutation of the left unit law**: `f`'s entry `A`, which the identity puts last. -/
def unitLeft (Δ₁ Δ₂ : List α) (A : α) : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁ ++ Δ₂ ++ [A] ++ []) :=
  (swap Δ₁ [A] Δ₂ []).cast (by simp) rfl

/-- **The permutation of the right unit law**: `f`'s entry `B`, which the identity puts first. -/
def unitRight (Ψ₁ Ψ₂ : List α) (B : α) : ListIso (Ψ₁ ++ B :: Ψ₂) ([] ++ [B] ++ Ψ₁ ++ Ψ₂) :=
  (swap [] Ψ₁ [B] Ψ₂).cast (by simp) rfl

/-- **The permutation of the clause on composites**: the entries of the two operands exchanged. -/
def composites (Δ₁ Δ₂ Ψ₁ Ψ₂ : List α) :
    ListIso (Ψ₁ ++ Ψ₂ ++ Δ₁ ++ Δ₂) (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  (swap [] (Ψ₁ ++ Ψ₂) (Δ₁ ++ Δ₂) []).cast (by simp) (by simp)

/-- **The permutation of (2.5)**, with `B•` before `A•` in `h`: the entries of `g` and of `f`
exchanged. -/
def parallelOutBA (Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List α) :
    ListIso (Λ₁ ++ Λ₂ ++ (Δ₁ ++ Δ₂ ++ Ω₁) ++ (Ω₂ ++ Ω₃))
      (Δ₁ ++ Δ₂ ++ (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) ++ Ω₃) :=
  (swap [] (Λ₁ ++ Λ₂) (Δ₁ ++ Δ₂) (Ω₁ ++ Ω₂ ++ Ω₃)).cast (by simp) (by simp)

/-- **The permutation of (2.5)**, with `A•` before `B•` in `h`. -/
def parallelOutAB (Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List α) :
    ListIso (Λ₁ ++ Λ₂ ++ (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) ++ Ω₃)
      (Δ₁ ++ Δ₂ ++ (Λ₁ ++ Λ₂ ++ Ω₁) ++ (Ω₂ ++ Ω₃)) :=
  (swap [] (Λ₁ ++ Λ₂) (Δ₁ ++ Δ₂) (Ω₁ ++ Ω₂ ++ Ω₃)).cast (by simp) (by simp)

/-- **The permutation of (2.6)**, with `A` before `B` in `f`: the entries of `h` and of `g`
exchanged. -/
def parallelInAB (Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List α) :
    ListIso (Δ₁ ++ (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂) ++ Ψ₁ ++ Ψ₂)
      ((Δ₁ ++ Δ₂) ++ (Δ₃ ++ Ψ₁ ++ Ψ₂) ++ Ω₁ ++ Ω₂) :=
  (swap (Δ₁ ++ Δ₂ ++ Δ₃) (Ω₁ ++ Ω₂) (Ψ₁ ++ Ψ₂) []).cast (by simp) (by simp)

/-- **The permutation of (2.6)**, with `B` before `A` in `f`. -/
def parallelInBA (Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List α) :
    ListIso ((Δ₁ ++ Δ₂) ++ (Δ₃ ++ Ω₁ ++ Ω₂) ++ Ψ₁ ++ Ψ₂)
      (Δ₁ ++ (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂) ++ Ω₁ ++ Ω₂) :=
  (swap (Δ₁ ++ Δ₂ ++ Δ₃) (Ω₁ ++ Ω₂) (Ψ₁ ++ Ψ₂) []).cast (by simp) (by simp)

/-! ### The permutation of equivariance -/

/-- **The index of an entry once the entry at `k` is removed.** -/
def skipIdx (k i : Nat) : Nat := if i < k then i else i - 1

/-- **Removing an entry, and the map of the others.** -/
theorem map_eraseIdx {β : Type} (f : α → β) (l : List α) (i : Nat) :
    (l.eraseIdx i).map f = (l.map f).eraseIdx i := by
  rw [List.eraseIdx_eq_take_drop_succ, List.eraseIdx_eq_take_drop_succ, List.map_append,
    List.map_take, List.map_drop]

/-- **A list with an entry singled out.** -/
theorem eq_take_cons_drop {l : List α} {i : Nat} {x : α} (h : l[i]? = some x) :
    l = l.take i ++ x :: l.drop (i + 1) := by
  obtain ⟨hi, hx⟩ := List.getElem?_eq_some_iff.mp h
  rw [← hx, ← List.drop_eq_getElem_cons hi, List.take_append_drop]

/-- **A permutation that keeps a cut entry, without it**: its other entries are the entries of the
target without the cut entry, with their indices closed up and shifted by `off`. -/
theorem eraseIdx_cut_perm {Δ₁ Δ₂ Δ₁' Δ₂' : List α} {A : α}
    (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length)) (off : Nat) :
    ((σ.pos.eraseIdx Δ₁.length).map (fun c => (c.1, off + skipIdx Δ₁'.length c.2))).Perm
      (Δ₁'.zipIdx off ++ Δ₂'.zipIdx (off + Δ₁'.length)) := by
  have h₁ : σ.pos.Perm ((A, Δ₁'.length) :: σ.pos.eraseIdx Δ₁.length) := by
    rw [List.eraseIdx_eq_take_drop_succ]
    conv => lhs; rw [eq_take_cons_drop hσ]
    exact List.perm_middle
  have h₂ : (Δ₁' ++ A :: Δ₂').zipIdx.Perm
      ((A, Δ₁'.length) :: (Δ₁'.zipIdx ++ Δ₂'.zipIdx (Δ₁'.length + 1))) := by
    rw [List.zipIdx_append, List.zipIdx_cons, Nat.zero_add]
    exact List.perm_middle
  have h₃ : (σ.pos.eraseIdx Δ₁.length).Perm (Δ₁'.zipIdx ++ Δ₂'.zipIdx (Δ₁'.length + 1)) :=
    (h₁.symm.trans (σ.perm.trans h₂)).cons_inv
  refine (h₃.map _).trans (List.Perm.of_eq ?_)
  rw [List.map_append]
  congr 1
  · exact zipIdx_map_index Δ₁' 0 off (fun i => off + skipIdx Δ₁'.length i) fun j hj => by
      simp only [skipIdx]
      split <;> omega
  · exact zipIdx_map_index Δ₂' (Δ₁'.length + 1) (off + Δ₁'.length)
      (fun i => off + skipIdx Δ₁'.length i) fun j hj => by
      simp only [skipIdx]
      split <;> omega

/-- **The permutation of equivariance** (Shulman's (2.7)): for permutations `σ` of `f`'s entries and
`ρ` of `g`'s entries that keep the cut entries, the permutation of the composite that moves the
entries of `f` as `σ` does and those of `g` as `ρ` does. -/
def cutSum {Δ₁ Δ₂ Δ₁' Δ₂' Ψ₁ Ψ₂ Ψ₁' Ψ₂' : List α} {A B : α}
    (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ B :: Ψ₂) (Ψ₁' ++ B :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (B, Ψ₁'.length)) :
    ListIso (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) (Δ₁' ++ Δ₂' ++ Ψ₁' ++ Ψ₂') where
  pos := (σ.pos.eraseIdx Δ₁.length).map (fun c => (c.1, 0 + skipIdx Δ₁'.length c.2)) ++
    (ρ.pos.eraseIdx Ψ₁.length).map
      (fun c => (c.1, (Δ₁'.length + Δ₂'.length) + skipIdx Ψ₁'.length c.2))
  fst := by
    rw [List.map_append, List.map_map, List.map_map]
    have e₁ : (σ.pos.eraseIdx Δ₁.length).map Prod.fst = Δ₁ ++ Δ₂ := by
      rw [map_eraseIdx, σ.fst, List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self,
        List.eraseIdx_cons_zero]
    have e₂ : (ρ.pos.eraseIdx Ψ₁.length).map Prod.fst = Ψ₁ ++ Ψ₂ := by
      rw [map_eraseIdx, ρ.fst, List.eraseIdx_append_of_length_le (Nat.le_refl _), Nat.sub_self,
        List.eraseIdx_cons_zero]
    have k₁ : (σ.pos.eraseIdx Δ₁.length).map
        (Prod.fst ∘ fun c : α × Nat => (c.1, 0 + skipIdx Δ₁'.length c.2)) =
        (σ.pos.eraseIdx Δ₁.length).map Prod.fst := rfl
    have k₂ : (ρ.pos.eraseIdx Ψ₁.length).map
        (Prod.fst ∘ fun c : α × Nat =>
          (c.1, (Δ₁'.length + Δ₂'.length) + skipIdx Ψ₁'.length c.2)) =
        (ρ.pos.eraseIdx Ψ₁.length).map Prod.fst := rfl
    rw [k₁, k₂, e₁, e₂]
    simp
  perm := by
    refine ((eraseIdx_cut_perm σ hσ 0).append (eraseIdx_cut_perm ρ hρ _)).trans ?_
    simp only [List.zipIdx_append, Nat.zero_add, List.append_assoc]
    exact List.Perm.refl _

/-! ### Renaming through a naming with a cut entry -/

/-- **An index renamed through a naming that puts the cut entry at `m`**: the other entries are
closed up from `off`. -/
theorem renameBy_cut {X Y : List α} {C D : α} {off m j : Nat} (hj : j ≠ X.length)
    (hj' : j < X.length + 1 + Y.length) :
    renameBy (X.zipIdx off ++ (C, m) :: Y.zipIdx (off + X.length)) (D, j) =
      (D, off + skipIdx X.length j) := by
  unfold renameBy skipIdx
  by_cases h : j < X.length
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h]
  · have h₁ : X.length < j := by omega
    rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_zipIdx]
    rw [show j - X.length = (j - X.length - 1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_zipIdx, List.getElem?_eq_getElem (show j - X.length - 1 < Y.length by omega)]
    simp only [Option.map_some, Option.getD_some, h, ite_false, Prod.mk.injEq, true_and]
    omega

/-- **A permutation that keeps a cut entry, renamed through such a naming**: the cut entry goes to
`m`, the others are closed up from `off`, in the order of `σ`. -/
theorem map_renameBy_cut {Δ₁ Δ₂ Δ₁' Δ₂' : List α} {A : α}
    (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length)) (off m : Nat) (L : List (α × Nat))
    (hL : L = Δ₁'.zipIdx off ++ (A, m) :: Δ₂'.zipIdx (off + Δ₁'.length)) :
    σ.pos.map (renameBy L) =
      (σ.pos.take Δ₁.length).map (fun c => (c.1, off + skipIdx Δ₁'.length c.2)) ++
        (A, m) :: (σ.pos.drop (Δ₁.length + 1)).map
          (fun c => (c.1, off + skipIdx Δ₁'.length c.2)) := by
  subst hL
  have hn : (σ.pos.map Prod.snd).Nodup := (σ.perm.map Prod.snd).nodup_iff.mpr (by
    rw [List.zipIdx_map_snd]
    exact List.nodup_range')
  have e := eq_take_cons_drop hσ
  have hmem : ∀ c ∈ σ.pos, c.2 < Δ₁'.length + 1 + Δ₂'.length := by
    intro c hc
    have := List.mem_zipIdx (σ.perm.mem_iff.mp hc)
    simp only [List.length_append, List.length_cons, Nat.zero_add] at this
    omega
  rw [e] at hn
  simp only [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons,
    List.mem_cons, List.mem_map] at hn
  conv => lhs; rw [e]
  rw [List.map_append, List.map_cons]
  have kA : renameBy (Δ₁'.zipIdx off ++ (A, m) :: Δ₂'.zipIdx (off + Δ₁'.length))
      (A, Δ₁'.length) = (A, m) := by
    unfold renameBy
    rw [List.getElem?_append_right (by simp)]
    simp
  rw [kA]
  congr 1
  · refine List.map_congr_left fun c hc => ?_
    have hc' : c ∈ σ.pos := List.mem_of_mem_take hc
    have hne : c.2 ≠ Δ₁'.length := by
      intro h
      exact hn.2.2 c.2 ⟨c, hc, rfl⟩ Δ₁'.length (Or.inl rfl) h
    exact renameBy_cut hne (hmem c hc')
  · congr 1
    refine List.map_congr_left fun c hc => ?_
    have hc' : c ∈ σ.pos := List.mem_of_mem_drop hc
    have hne : c.2 ≠ Δ₁'.length := by
      intro h
      exact hn.2.1.1 ⟨c, hc, h⟩
    exact renameBy_cut hne (hmem c hc')

/-- **The entries of `f` before the cut entry, in the order of `σ`.** -/
theorem map_fst_take {Δ₁ Δ₂ Γ' : List α} {A : α} (σ : ListIso (Δ₁ ++ A :: Δ₂) Γ') :
    (σ.pos.take Δ₁.length).map Prod.fst = Δ₁ := by
  rw [List.map_take, σ.fst]
  simp

/-- **And after it.** -/
theorem map_fst_drop {Δ₁ Δ₂ Γ' : List α} {A : α} (σ : ListIso (Δ₁ ++ A :: Δ₂) Γ') :
    (σ.pos.drop (Δ₁.length + 1)).map Prod.fst = Δ₂ := by
  rw [List.map_drop, σ.fst]
  simp

end ListIso

end ListIsos

/-! ## Shulman's definition, for right-sided sequents -/

section Definition

variable {α : Type}

/-- **The laws of an `X`-ary `∗`-polycategory for `X = {0} × N`** (Shulman, arXiv 1806.06082,
Definition 7.2), with no identities. The objects carry the strict involution `dual`; there is a
hom-set `Hom Δ` (Shulman's `P(; Δ)`) for every list of objects; `act` is the action of the
permutations; `comp A` is Shulman's `∘^r_A`, from `P(; Ψ₁, A•, Ψ₂) × P(; Δ₁, A, Δ₂)` to
`P(; Δ₁, Δ₂, Ψ₁, Ψ₂)`. Where Shulman's lists are equal as lists, ours are equal after a proof, and
an arrow is read over the equal list by the identity permutation (`ListIso.ofEq`). -/
structure RightStarPolycategory (dual : α → α) (Hom : List α → Type)
    (act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ')
    (comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
      Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)) : Prop where
  /-- The involution is strict. -/
  dual_dual : ∀ A, dual (dual A) = A
  /-- The action is functorial: the identity permutation. -/
  act_refl : ∀ {Γ : List α} (f : Hom Γ), act (ListIso.refl Γ) f = f
  /-- And composition. -/
  act_trans : ∀ {Γ Γ' Γ'' : List α} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'') (f : Hom Γ),
    act (σ.trans τ) f = act τ (act σ f)
  /-- The two composites that exist, `g ∘^r_A f` and `(f ∘^r_{A•} g)^τ`, are equal. -/
  composites : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α} (g : Hom (Ψ₁ ++ dual A :: Ψ₂))
    (f : Hom (Δ₁ ++ A :: Δ₂)),
    comp A g f = act (ListIso.composites Δ₁ Δ₂ Ψ₁ Ψ₂)
      (comp (dual A) (act (ListIso.ofEq (Γ' := Δ₁ ++ dual (dual A) :: Δ₂) (by rw [dual_dual A]))
        f) g)
  /-- (2.4), `(h ∘_B g) ∘_A f = h ∘_B (g ∘_A f)`, with `B` after `A•` in `g`. -/
  assoc_after : ∀ (A B : α) {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List α} (f : Hom (Δ₁ ++ A :: Δ₂))
    (g : Hom (Ψ₁ ++ dual A :: (Ψ₂ ++ B :: Ψ₃))) (h : Hom (Ω₁ ++ dual B :: Ω₂)),
    comp A (act (ListIso.ofEq (Γ' := Ψ₁ ++ dual A :: (Ψ₂ ++ Ψ₃ ++ Ω₁ ++ Ω₂)) (by simp))
        (comp B h (act (ListIso.ofEq (Γ' := (Ψ₁ ++ dual A :: Ψ₂) ++ B :: Ψ₃) (by simp)) g))) f =
      act (ListIso.ofEq (by simp))
        (comp B h (act (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) ++ B :: Ψ₃) (by simp))
          (comp A g f)))
  /-- (2.4), with `B` before `A•` in `g`. -/
  assoc_before : ∀ (A B : α) {Δ₁ Δ₂ Ψ₁ Ψ₂ Ψ₃ Ω₁ Ω₂ : List α} (f : Hom (Δ₁ ++ A :: Δ₂))
    (g : Hom ((Ψ₁ ++ B :: Ψ₂) ++ dual A :: Ψ₃)) (h : Hom (Ω₁ ++ dual B :: Ω₂)),
    comp A (act (ListIso.ofEq (Γ' := (Ψ₁ ++ Ψ₂) ++ dual A :: (Ψ₃ ++ Ω₁ ++ Ω₂)) (by simp))
        (comp B h (act (ListIso.ofEq (Γ' := Ψ₁ ++ B :: (Ψ₂ ++ dual A :: Ψ₃)) (by simp)) g))) f =
      act (ListIso.ofEq (by simp))
        (comp B h (act (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ψ₁) ++ B :: (Ψ₂ ++ Ψ₃)) (by simp))
          (comp A g f)))
  /-- (2.5), `(h ∘_B g) ∘_A f = ((h ∘_A f) ∘_B g)^σ`, with `B•` before `A•` in `h`. -/
  parallel_out_ba : ∀ (A B : α) {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List α} (f : Hom (Δ₁ ++ A :: Δ₂))
    (g : Hom (Λ₁ ++ B :: Λ₂)) (h : Hom (Ω₁ ++ dual B :: (Ω₂ ++ dual A :: Ω₃))),
    comp A (act (ListIso.ofEq (Γ' := (Λ₁ ++ Λ₂ ++ Ω₁ ++ Ω₂) ++ dual A :: Ω₃) (by simp))
        (comp B h g)) f =
      act (ListIso.parallelOutBA Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃)
        (comp B (act (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ω₁) ++ dual B :: (Ω₂ ++ Ω₃)) (by simp))
          (comp A (act (ListIso.ofEq (Γ' := (Ω₁ ++ dual B :: Ω₂) ++ dual A :: Ω₃) (by simp)) h)
            f)) g)
  /-- (2.5), with `A•` before `B•` in `h`. -/
  parallel_out_ab : ∀ (A B : α) {Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃ : List α} (f : Hom (Δ₁ ++ A :: Δ₂))
    (g : Hom (Λ₁ ++ B :: Λ₂)) (h : Hom (Ω₁ ++ dual A :: (Ω₂ ++ dual B :: Ω₃))),
    comp A (act (ListIso.ofEq (Γ' := (Λ₁ ++ Λ₂ ++ Ω₁) ++ dual A :: (Ω₂ ++ Ω₃)) (by simp))
        (comp B (act (ListIso.ofEq (Γ' := (Ω₁ ++ dual A :: Ω₂) ++ dual B :: Ω₃) (by simp)) h)
          g)) f =
      act (ListIso.parallelOutAB Δ₁ Δ₂ Λ₁ Λ₂ Ω₁ Ω₂ Ω₃)
        (comp B (act (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂ ++ Ω₁ ++ Ω₂) ++ dual B :: Ω₃) (by simp))
          (comp A h f)) g)
  /-- (2.6), `h ∘_B (g ∘_A f) = (g ∘_A (h ∘_B f))^σ`, with `A` before `B` in `f`. -/
  parallel_in_ab : ∀ (A B : α) {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List α}
    (f : Hom (Δ₁ ++ A :: (Δ₂ ++ B :: Δ₃))) (g : Hom (Ψ₁ ++ dual A :: Ψ₂))
    (h : Hom (Ω₁ ++ dual B :: Ω₂)),
    comp B h (act (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ B :: (Δ₃ ++ Ψ₁ ++ Ψ₂)) (by simp))
        (comp A g f)) =
      act (ListIso.parallelInAB Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂)
        (comp A g (act (ListIso.ofEq (Γ' := Δ₁ ++ A :: (Δ₂ ++ Δ₃ ++ Ω₁ ++ Ω₂)) (by simp))
          (comp B h (act (ListIso.ofEq (Γ' := (Δ₁ ++ A :: Δ₂) ++ B :: Δ₃) (by simp)) f))))
  /-- (2.6), with `B` before `A` in `f`. -/
  parallel_in_ba : ∀ (A B : α) {Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂ : List α}
    (f : Hom (Δ₁ ++ B :: (Δ₂ ++ A :: Δ₃))) (g : Hom (Ψ₁ ++ dual A :: Ψ₂))
    (h : Hom (Ω₁ ++ dual B :: Ω₂)),
    comp B h (act (ListIso.ofEq (Γ' := Δ₁ ++ B :: (Δ₂ ++ Δ₃ ++ Ψ₁ ++ Ψ₂)) (by simp))
        (comp A g (act (ListIso.ofEq (Γ' := (Δ₁ ++ B :: Δ₂) ++ A :: Δ₃) (by simp)) f))) =
      act (ListIso.parallelInBA Δ₁ Δ₂ Δ₃ Ψ₁ Ψ₂ Ω₁ Ω₂)
        (comp A g (act (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ A :: (Δ₃ ++ Ω₁ ++ Ω₂)) (by simp))
          (comp B h f)))
  /-- (2.7), equivariance: `g^ρ ∘_A f^σ = (g ∘_A f)^τ`, for permutations that keep the cut entries,
  and `τ` the permutation that they induce. -/
  equivariance : ∀ (A : α) {Δ₁ Δ₂ Δ₁' Δ₂' Ψ₁ Ψ₂ Ψ₁' Ψ₂' : List α}
    (σ : ListIso (Δ₁ ++ A :: Δ₂) (Δ₁' ++ A :: Δ₂'))
    (ρ : ListIso (Ψ₁ ++ dual A :: Ψ₂) (Ψ₁' ++ dual A :: Ψ₂'))
    (hσ : σ.pos[Δ₁.length]? = some (A, Δ₁'.length))
    (hρ : ρ.pos[Ψ₁.length]? = some (dual A, Ψ₁'.length))
    (f : Hom (Δ₁ ++ A :: Δ₂)) (g : Hom (Ψ₁ ++ dual A :: Ψ₂)),
    comp A (act ρ g) (act σ f) = act (ListIso.cutSum σ ρ hσ hρ) (comp A g f)

/-- **The laws with the identities** `1^r_A ∈ P(; A, A•)`: the unit laws at every position of the
cut entry, with the permutation that puts the identity's remaining entry in its place. -/
structure RightStarPolycategoryUnits (dual : α → α) (Hom : List α → Type)
    (act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ')
    (comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
      Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂))
    (ident : ∀ A, Hom [A, dual A]) : Prop extends RightStarPolycategory dual Hom act comp where
  /-- `1^r_A ∘^r_A f = f`, with `f`'s entry `A` put last, where the identity's remaining entry
  is. -/
  unit_left : ∀ (A : α) {Δ₁ Δ₂ : List α} (f : Hom (Δ₁ ++ A :: Δ₂)),
    comp A (Ψ₁ := [A]) (Ψ₂ := []) (ident A) f = act (ListIso.unitLeft Δ₁ Δ₂ A) f
  /-- `f ∘^r_A 1^r_A = f`, with `f`'s entry `A•` put first. -/
  unit_right : ∀ (A : α) {Ψ₁ Ψ₂ : List α} (f : Hom (Ψ₁ ++ dual A :: Ψ₂)),
    comp A (Δ₁ := []) (Δ₂ := [dual A]) f (ident A) = act (ListIso.unitRight Ψ₁ Ψ₂ (dual A)) f

namespace RightStarPolycategoryUnits

variable {dual : α → α} {Hom : List α → Type}
  {act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ'}
  {comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {ident : ∀ A, Hom [A, dual A]}

/-- **Shulman's left unit axiom**: when `A` is the last entry of `f` both sides make sense, and
`1_A ∘ f = f`, read over the equal list. -/
theorem unit_left_last (P : RightStarPolycategoryUnits dual Hom act comp ident) (A : α)
    {Δ₁ : List α} (f : Hom (Δ₁ ++ [A])) :
    comp A (Ψ₁ := [A]) (Ψ₂ := []) (ident A) f = act (ListIso.ofEq (by simp)) f := by
  rw [P.unit_left]
  congr 1
  exact ListIso.ext (by
    simp [ListIso.unitLeft, ListIso.cast, ListIso.swap, ListIso.ofEq, List.zipIdx_append])

/-- **Shulman's right unit axiom**: when `A•` is the first entry of `f` both sides make sense, and
`f ∘ 1_A = f`, read over the equal list. -/
theorem unit_right_first (P : RightStarPolycategoryUnits dual Hom act comp ident) (A : α)
    {Ψ₂ : List α} (f : Hom ([] ++ dual A :: Ψ₂)) :
    comp A (Δ₁ := []) (Δ₂ := [dual A]) f (ident A) = act (ListIso.ofEq (by simp)) f := by
  rw [P.unit_right]
  rfl

end RightStarPolycategoryUnits

end Definition

/-! ## Transfer along a surjective map, and isomorphisms with units -/

section Transfer

variable {α : Type} {dual : α → α} {Hom Hom' : List α → Type}
  {act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ'}
  {act' : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom' Γ → Hom' Γ'}
  {comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {comp' : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom' (Ψ₁ ++ dual A :: Ψ₂) → Hom' (Δ₁ ++ A :: Δ₂) → Hom' (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}

/-- **The laws pass along a surjective map that commutes with the action and the composition.** -/
theorem RightStarPolycategory.of_surjective (P : RightStarPolycategory dual Hom act comp)
    (π : ∀ {Γ : List α}, Hom Γ → Hom' Γ) (hπ : ∀ {Γ : List α} (b : Hom' Γ), ∃ a, π a = b)
    (hact : ∀ {Γ Γ' : List α} (σ : ListIso Γ Γ') (a : Hom Γ), act' σ (π a) = π (act σ a))
    (hcomp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α} (g : Hom (Ψ₁ ++ dual A :: Ψ₂))
      (f : Hom (Δ₁ ++ A :: Δ₂)), comp' A (π g) (π f) = π (comp A g f)) :
    RightStarPolycategory dual Hom' act' comp' where
  dual_dual := P.dual_dual
  act_refl := fun b => by
    obtain ⟨a, rfl⟩ := hπ b
    rw [hact, P.act_refl]
  act_trans := fun σ τ b => by
    obtain ⟨a, rfl⟩ := hπ b
    rw [hact, hact, hact, P.act_trans]
  composites := fun A _ _ _ _ g' f' => by
    obtain ⟨g, rfl⟩ := hπ g'
    obtain ⟨f, rfl⟩ := hπ f'
    simp only [hact, hcomp]
    exact congrArg π (P.composites A g f)
  assoc_after := fun A B _ _ _ _ _ _ _ f' g' h' => by
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    obtain ⟨h, rfl⟩ := hπ h'
    simp only [hact, hcomp]
    exact congrArg π (P.assoc_after A B f g h)
  assoc_before := fun A B _ _ _ _ _ _ _ f' g' h' => by
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    obtain ⟨h, rfl⟩ := hπ h'
    simp only [hact, hcomp]
    exact congrArg π (P.assoc_before A B f g h)
  parallel_out_ba := fun A B _ _ _ _ _ _ _ f' g' h' => by
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    obtain ⟨h, rfl⟩ := hπ h'
    simp only [hact, hcomp]
    exact congrArg π (P.parallel_out_ba A B f g h)
  parallel_out_ab := fun A B _ _ _ _ _ _ _ f' g' h' => by
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    obtain ⟨h, rfl⟩ := hπ h'
    simp only [hact, hcomp]
    exact congrArg π (P.parallel_out_ab A B f g h)
  parallel_in_ab := fun A B _ _ _ _ _ _ _ f' g' h' => by
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    obtain ⟨h, rfl⟩ := hπ h'
    simp only [hact, hcomp]
    exact congrArg π (P.parallel_in_ab A B f g h)
  parallel_in_ba := fun A B _ _ _ _ _ _ _ f' g' h' => by
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    obtain ⟨h, rfl⟩ := hπ h'
    simp only [hact, hcomp]
    exact congrArg π (P.parallel_in_ba A B f g h)
  equivariance := fun A _ _ _ _ _ _ _ _ σ ρ hσ hρ f' g' => by
    obtain ⟨f, rfl⟩ := hπ f'
    obtain ⟨g, rfl⟩ := hπ g'
    simp only [hact, hcomp]
    exact congrArg π (P.equivariance A σ ρ hσ hρ f g)

variable {ident : ∀ A, Hom [A, dual A]} {ident' : ∀ A, Hom' [A, dual A]}

variable (dual Hom Hom' act act' comp comp' ident ident') in
/-- **An isomorphism of `∗`-polycategories with units, on the same objects**: on each list a
bijection, given with its inverse, that commutes with the action, the composition and the
identities. On objects it is the identity, which commutes with `dual`. -/
structure StarIsoUnits where
  /-- The map on each hom-set. -/
  toFun : ∀ {Γ : List α}, Hom Γ → Hom' Γ
  /-- Its inverse. -/
  invFun : ∀ {Γ : List α}, Hom' Γ → Hom Γ
  left_inv : ∀ {Γ : List α} (a : Hom Γ), invFun (toFun a) = a
  right_inv : ∀ {Γ : List α} (b : Hom' Γ), toFun (invFun b) = b
  map_act : ∀ {Γ Γ' : List α} (σ : ListIso Γ Γ') (a : Hom Γ), toFun (act σ a) = act' σ (toFun a)
  map_comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α} (g : Hom (Ψ₁ ++ dual A :: Ψ₂))
    (f : Hom (Δ₁ ++ A :: Δ₂)), toFun (comp A g f) = comp' A (toFun g) (toFun f)
  map_ident : ∀ A : α, toFun (ident A) = ident' A

namespace StarIsoUnits

variable (F : StarIsoUnits dual Hom Hom' act act' comp comp' ident ident')

theorem toFun_injective {Γ : List α} : Function.Injective (F.toFun (Γ := Γ)) := fun a b h => by
  rw [← F.left_inv a, ← F.left_inv b, h]

/-- **The inverse commutes with the action**, **the composition** and **the identities**: it is an
isomorphism the other way. -/
theorem inv_act {Γ Γ' : List α} (σ : ListIso Γ Γ') (b : Hom' Γ) :
    F.invFun (act' σ b) = act σ (F.invFun b) :=
  F.toFun_injective (by rw [F.right_inv, F.map_act, F.right_inv])

theorem inv_comp (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α} (g : Hom' (Ψ₁ ++ dual A :: Ψ₂))
    (f : Hom' (Δ₁ ++ A :: Δ₂)) : F.invFun (comp' A g f) = comp A (F.invFun g) (F.invFun f) :=
  F.toFun_injective (by rw [F.right_inv, F.map_comp, F.right_inv, F.right_inv])

theorem inv_ident (A : α) : F.invFun (ident' A) = ident A :=
  F.toFun_injective (by rw [F.right_inv, F.map_ident])

end StarIsoUnits

end Transfer

/-! ## Composite isomorphisms -/

section Composite

variable {α : Type} {dual : α → α} {Hom Hom' Hom'' : List α → Type}
  {act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ'}
  {act' : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom' Γ → Hom' Γ'}
  {act'' : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom'' Γ → Hom'' Γ'}
  {comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {comp' : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom' (Ψ₁ ++ dual A :: Ψ₂) → Hom' (Δ₁ ++ A :: Δ₂) → Hom' (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {comp'' : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom'' (Ψ₁ ++ dual A :: Ψ₂) → Hom'' (Δ₁ ++ A :: Δ₂) → Hom'' (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {ident : ∀ A, Hom [A, dual A]} {ident' : ∀ A, Hom' [A, dual A]}
  {ident'' : ∀ A, Hom'' [A, dual A]}

/-- **Isomorphisms of `∗`-polycategories with units compose.** -/
def StarIsoUnits.trans (F : StarIsoUnits dual Hom Hom' act act' comp comp' ident ident')
    (G : StarIsoUnits dual Hom' Hom'' act' act'' comp' comp'' ident' ident'') :
    StarIsoUnits dual Hom Hom'' act act'' comp comp'' ident ident'' where
  toFun a := G.toFun (F.toFun a)
  invFun c := F.invFun (G.invFun c)
  left_inv := fun a => by rw [G.left_inv, F.left_inv]
  right_inv := fun c => by rw [F.right_inv, G.right_inv]
  map_act := fun σ a => by rw [F.map_act, G.map_act]
  map_comp := fun A _ _ _ _ g f => by rw [F.map_comp, G.map_comp]
  map_ident := fun A => by rw [F.map_ident, G.map_ident]

end Composite

end TranscendentalSyntax.MLL.LocalisedStellar
