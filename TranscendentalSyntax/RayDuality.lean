import TranscendentalSyntax.Syntax

/-!
# Duality between rays

Duality between rays (`Dual`, ES2022 Def 2.11), for a selection `A` of
signed colours: each ray carries a colour of `A` (`HasSelectedColour`), and
the first ray unifies with the opposite of the second once the two are
renamed apart. ES2020 Def 15 and thesis §49.10 state the colour condition
differently; `Dual`'s docstring compares them.

- **Renaming.** Duality does not depend on the names of the variables of
  either star, under the bijective reading of α-renaming
  (`dual_rename_iff`).
- **Selections and instances.** A link for a selection is a link for every
  larger one (`Dual.mono`), and duality between substitution instances of
  two rays with selected colours gives duality between the rays
  (`SourceDualDescent.dual_of_subst`).
- **ES2022 Prop 2.12.** Duality is symmetric (`Dual.symm`), and no ray is
  dual to itself (`not_dual_self`), which is stronger than the printed
  "not reflexive".
- **The head of a partner.** The partner of a ray with a colour at its head
  has the opposite colour at its head (`Dual.opposite_head`), moved here from
  `EnrichedExecutionComponents` by #58 record 7552934197.
-/

namespace TranscendentalSyntax.SourceStellar

/-- A ray containing a colour from a selected set of *signed* colours;
    colours below plain symbols count, as in Definition 2.2. -/
def HasSelectedColour {σ : Signature}
    (A : Bool → Nat → Prop) : Term σ → Prop
  | .var _ => False
  | .app (.plain _) args =>
      ∃ i, HasSelectedColour A (args i)
  | .app (.colour p f _) args =>
      A p f ∨ ∃ i, HasSelectedColour A (args i)

/-- Substitution keeps every constructor of a term, so it keeps a
selected colour. -/
theorem HasSelectedColour.subst {σ : Signature} {A : Bool → Nat → Prop}
    (μ : Nat → Term σ) {t : Term σ}
    (h : HasSelectedColour A t) : HasSelectedColour A (Term.subst μ t) := by
  induction t with
  | var x => exact h.elim
  | app head args ih =>
      cases head with
      | plain f =>
          obtain ⟨i, hi⟩ := h
          exact ⟨i, ih i hi⟩
      | colour p f hf =>
          rcases h with hp | ⟨i, hi⟩
          · exact Or.inl hp
          · exact Or.inr ⟨i, ih i hi⟩

/-- **Duality between rays**, ES2022 Def 2.11: each ray has a colour of
    the selection `A`, and `r` unifies with the opposite of `s`. The two
    variable sets are freshly renamed into disjoint even/odd namespaces
    *before* first-order unification, which is how #58 reads ES2022
    Example 2.13; a solution is stated semantically rather than by an
    executable solver. `A` can distinguish signed colours.

    ES2020 Def 15 asks instead for one colour shared by the two rays, with
    opposite polarities at their heads, and thesis §49.10 for every colour
    of both rays to be in the selection. All three agree on objective rays
    with selections closed under `op`. `Dual` differs from §49.10 on rays
    with internal colours, and from ES2020's shared colour on selections
    not closed under `op`. -/
def Dual {σ : Signature} (A : Bool → Nat → Prop)
    (r s : Term σ) : Prop :=
  HasSelectedColour A r ∧
  HasSelectedColour A s ∧
  ∃ θ : Nat → Term σ,
    Term.subst θ (Term.rename (fun x => 2 * x) r) =
    Term.subst θ (Term.opposite
      (Term.rename (fun x => 2 * x + 1) s))

/-- A selected colour stays selected in a larger selection. -/
theorem HasSelectedColour.mono {σ : Signature} {A B : Bool → Nat → Prop}
    (h : ∀ p f, A p f → B p f) :
    {t : Term σ} → HasSelectedColour A t → HasSelectedColour B t
  | .var _, ht => ht
  | .app (.plain _) _, ⟨i, hi⟩ => ⟨i, HasSelectedColour.mono h hi⟩
  | .app (.colour p f _) _, ht => by
      rcases ht with hp | ⟨i, hi⟩
      · exact Or.inl (h p f hp)
      · exact Or.inr ⟨i, HasSelectedColour.mono h hi⟩

/-- **A link for a selection is a link for any larger one.** -/
theorem Dual.mono {σ : Signature} {A B : Bool → Nat → Prop} (h : ∀ p f, A p f → B p f)
    {r s : Term σ} (hd : Dual A r s) : Dual B r s :=
  ⟨HasSelectedColour.mono h hd.1, HasSelectedColour.mono h hd.2.1, hd.2.2⟩

namespace Term

theorem subst_rename {σ : Signature} (t : Term σ)
    (ρ : Nat → Nat) (θ : Nat → Term σ) :
    subst θ (rename ρ t) =
      subst (fun x => θ (ρ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => subst θ (rename ρ (args i))) =
        Term.app head (fun i => subst (fun x => θ (ρ x)) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

theorem opposite_rename {σ : Signature} (t : Term σ)
    (ρ : Nat → Nat) :
    opposite (rename ρ t) = rename ρ (opposite t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        Term.app head.opposite
          (fun i => opposite (rename ρ
            (args (Fin.cast (Head.arity_opposite head) i)))) =
        Term.app head.opposite
          (fun i => rename ρ (opposite
            (args (Fin.cast (Head.arity_opposite head) i))))
      apply congrArg (Term.app head.opposite)
      funext i
      exact ih _

end Term

theorem hasSelectedColour_rename {σ : Signature}
    (A : Bool → Nat → Prop) (ρ : Nat → Nat)
    (r : Term σ) :
    HasSelectedColour A (Term.rename ρ r) ↔ HasSelectedColour A r := by
  induction r with
  | var x => rfl
  | app head args ih =>
      have h :
          (∃ i, HasSelectedColour A (Term.rename ρ (args i))) ↔
          (∃ i, HasSelectedColour A (args i)) :=
        exists_congr (fun i => ih i)
      cases head with
      | plain f =>
          simpa only [Term.rename, HasSelectedColour] using h
      | colour pol f hc =>
          simpa only [Term.rename, HasSelectedColour] using
            (or_congr Iff.rfl h)

/-- Transport a joint scoped unification substitution backwards through
    *independent* bijections on the left and right variable namespaces. -/
private def transportSubst {σ : Signature}
    (ρ τ : VariablePermutation) (θ : Nat → Term σ) :
    Nat → Term σ :=
  fun n => if n % 2 = 0 then
    θ (2 * ρ.backward (n / 2))
  else
    θ (2 * τ.backward (n / 2) + 1)

private theorem transport_even {σ : Signature}
    (ρ τ : VariablePermutation) (θ : Nat → Term σ)
    (x : Nat) :
    transportSubst ρ τ θ (2 * ρ.forward x) = θ (2 * x) := by
  have he : (2 * ρ.forward x) % 2 = 0 := by omega
  have hd : (2 * ρ.forward x) / 2 = ρ.forward x := by omega
  simp [transportSubst, he, hd, ρ.leftInv]

private theorem transport_odd {σ : Signature}
    (ρ τ : VariablePermutation) (θ : Nat → Term σ)
    (x : Nat) :
    transportSubst ρ τ θ (2 * τ.forward x + 1) =
      θ (2 * x + 1) := by
  have ho : (2 * τ.forward x + 1) % 2 = 1 := by omega
  have hd : (2 * τ.forward x + 1) / 2 = τ.forward x := by omega
  simp [transportSubst, ho, hd, τ.leftInv]

/-- Duality is invariant when the two participating stars are renamed
    independently by bijections. Direction shown here; the other
    direction follows by applying the inverses. -/
theorem dual_rename {σ : Signature}
    (A : Bool → Nat → Prop) (r s : Term σ)
    (ρ τ : VariablePermutation)
    (h : Dual A r s) :
    Dual A (Term.rename ρ.forward r) (Term.rename τ.forward s) := by
  obtain ⟨hcolr, hcols, θ, heq⟩ := h
  refine ⟨(hasSelectedColour_rename A ρ.forward r).mpr hcolr,
          (hasSelectedColour_rename A τ.forward s).mpr hcols,
          transportSubst ρ τ θ, ?_⟩
  have hl :
      Term.subst (transportSubst ρ τ θ)
        (Term.rename (fun x => 2 * x) (Term.rename ρ.forward r)) =
      Term.subst θ (Term.rename (fun x => 2 * x) r) := by
    rw [Term.rename_comp,
        Term.subst_rename r ((fun x => 2 * x) ∘ ρ.forward)
          (transportSubst ρ τ θ),
        Term.subst_rename r (fun x => 2 * x) θ]
    have eqf :
        (fun x => transportSubst ρ τ θ (2 * ρ.forward x)) =
        (fun x => θ (2 * x)) := by
      funext x
      exact transport_even ρ τ θ x
    exact congrArg (fun f : Nat → Term σ => Term.subst f r) eqf
  have hr :
      Term.subst (transportSubst ρ τ θ)
        (Term.opposite
          (Term.rename (fun x => 2 * x + 1)
            (Term.rename τ.forward s))) =
      Term.subst θ
        (Term.opposite (Term.rename (fun x => 2 * x + 1) s)) := by
    rw [Term.opposite_rename
      (Term.rename τ.forward s) (fun x => 2 * x + 1),
      Term.opposite_rename s τ.forward,
      Term.opposite_rename s (fun x => 2 * x + 1),
      Term.rename_comp]
    rw [Term.subst_rename (Term.opposite s)
      ((fun x => 2 * x + 1) ∘ τ.forward)
      (transportSubst ρ τ θ),
      Term.subst_rename (Term.opposite s)
      (fun x => 2 * x + 1) θ]
    have eqf :
        (fun x => transportSubst ρ τ θ (2 * τ.forward x + 1)) =
        (fun x => θ (2 * x + 1)) := by
      funext x
      exact transport_odd ρ τ θ x
    exact congrArg (fun f : Nat → Term σ => Term.subst f (Term.opposite s)) eqf
  exact hl.trans (heq.trans hr.symm)

theorem dual_rename_iff {σ : Signature}
    (A : Bool → Nat → Prop) (r s : Term σ)
    (ρ τ : VariablePermutation) :
    Dual A (Term.rename ρ.forward r) (Term.rename τ.forward s) ↔
      Dual A r s := by
  constructor
  · intro h
    have h' := dual_rename A _ _ ρ.symm τ.symm h
    have hrId : (ρ.symm.forward ∘ ρ.forward) = id := by
      funext x
      exact ρ.leftInv x
    have hsId : (τ.symm.forward ∘ τ.forward) = id := by
      funext x
      exact τ.leftInv x
    rw [Term.rename_comp, Term.rename_comp, hrId, hsId,
      Term.rename_id, Term.rename_id] at h'
    exact h'
  · exact dual_rename A r s ρ τ

/-! ## Duality descends from substitution instances

Once two rays carry selected colours, `Dual` between substitution instances of
them gives `Dual` between them (`SourceDualDescent.dual_of_subst`). -/

namespace SourceDualDescent

variable {σ : Signature}

theorem rename_subst (ρ : Nat → Nat) (μ : Nat → Term σ) (t : Term σ) :
    Term.rename ρ (Term.subst μ t) =
      Term.subst (fun x => Term.rename ρ (μ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.rename ρ (Term.subst μ (args i))) =
        Term.app head (fun i => Term.subst (fun x => Term.rename ρ (μ x)) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

theorem subst_subst (θ μ : Nat → Term σ) (t : Term σ) :
    Term.subst θ (Term.subst μ t) =
      Term.subst (fun x => Term.subst θ (μ x)) t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change Term.app head (fun i => Term.subst θ (Term.subst μ (args i))) =
        Term.app head (fun i => Term.subst (fun x => Term.subst θ (μ x)) (args i))
      apply congrArg (Term.app head)
      funext i
      exact ih i

theorem opposite_subst (ν : Nat → Term σ) (t : Term σ) :
    Term.opposite (Term.subst ν t) =
      Term.subst (fun x => Term.opposite (ν x)) (Term.opposite t) := by
  induction t with
  | var x => rfl
  | app head args ih =>
      change
        Term.app head.opposite
          (fun i => Term.opposite (Term.subst ν
            (args (Fin.cast (Head.arity_opposite head) i)))) =
        Term.app head.opposite
          (fun i => Term.subst (fun x => Term.opposite (ν x))
            (Term.opposite (args (Fin.cast (Head.arity_opposite head) i))))
      apply congrArg (Term.app head.opposite)
      funext i
      exact ih _

/-- `Dual` survives undoing a substitution at either endpoint, provided
the uninstantiated rays still carry selected colours. -/
theorem dual_of_subst (A : Bool → Nat → Prop) (μ ν : Nat → Term σ)
    (r s : Term σ) (hr : HasSelectedColour A r) (hs : HasSelectedColour A s)
    (h : Dual A (Term.subst μ r) (Term.subst ν s)) : Dual A r s := by
  obtain ⟨_, _, θ, heq⟩ := h
  let θ' : Nat → Term σ := fun x =>
    if x % 2 = 0 then Term.subst θ (Term.rename (fun y => 2 * y) (μ (x / 2)))
    else Term.subst θ (Term.opposite (Term.rename (fun y => 2 * y + 1) (ν (x / 2))))
  refine ⟨hr, hs, θ', ?_⟩
  have hl : Term.subst θ' (Term.rename (fun x => 2 * x) r) =
      Term.subst θ (Term.rename (fun x => 2 * x) (Term.subst μ r)) := by
    rw [Term.subst_rename, rename_subst, subst_subst]
    congr 1
    funext x
    have h2 : (2 * x) % 2 = 0 := by omega
    have h3 : (2 * x) / 2 = x := by omega
    simp only [θ', h2, h3, ite_true]
  have hr' : Term.subst θ' (Term.opposite (Term.rename (fun x => 2 * x + 1) s)) =
      Term.subst θ (Term.opposite
        (Term.rename (fun x => 2 * x + 1) (Term.subst ν s))) := by
    rw [Term.opposite_rename, Term.subst_rename, rename_subst,
      opposite_subst, subst_subst]
    congr 1
    funext x
    have h2 : (2 * x + 1) % 2 ≠ 0 := by omega
    have h3 : (2 * x + 1) / 2 = x := by omega
    simp only [θ', h2, h3, ite_false]
  rw [hl, hr']
  exact heq

end SourceDualDescent

/-! ## Symmetry and irreflexivity of duality -/

/-- **Flipping every polarity twice changes nothing.** -/
theorem Term.opposite_opposite {σ : Signature} (t : Term σ) :
    Term.opposite (Term.opposite t) = t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      cases head with
      | plain f =>
          exact congrArg (Term.app (.plain f)) (funext fun i => ih i)
      | colour p f hf =>
          cases p
          · exact congrArg (Term.app (.colour false f hf)) (funext fun i => ih i)
          · exact congrArg (Term.app (.colour true f hf)) (funext fun i => ih i)

/-- **Duality is symmetric** (ES2022 Prop 2.12): a unifier of `r` with the
opposite of `s` gives one of `s` with the opposite of `r`, by flipping every
polarity and exchanging the even and odd variables. -/
theorem Dual.symm {σ : Signature} {A : Bool → Nat → Prop} {r s : Term σ}
    (h : Dual A r s) : Dual A s r := by
  obtain ⟨hr, hs, θ, hθ⟩ := h
  refine ⟨hs, hr, fun x => Term.opposite (θ (if x % 2 = 0 then x + 1 else x - 1)), ?_⟩
  have h1 : Term.subst (fun x => θ (2 * x)) r =
      Term.subst (fun x => θ (2 * x + 1)) (Term.opposite s) := by
    have h := hθ
    rw [Term.subst_rename, Term.opposite_rename, Term.subst_rename] at h
    exact h
  have h2 := congrArg Term.opposite h1
  rw [SourceDualDescent.opposite_subst, SourceDualDescent.opposite_subst,
    Term.opposite_opposite] at h2
  rw [Term.subst_rename, Term.opposite_rename, Term.subst_rename]
  have e1 : (fun x => Term.opposite (θ (if (2 * x) % 2 = 0 then 2 * x + 1 else 2 * x - 1))) =
      fun x => Term.opposite (θ (2 * x + 1)) := by
    funext x
    have hx : (2 * x) % 2 = 0 := by omega
    simp only [hx, ite_true]
  have e2 : (fun x =>
      Term.opposite (θ (if (2 * x + 1) % 2 = 0 then 2 * x + 1 + 1 else 2 * x + 1 - 1))) =
      fun x => Term.opposite (θ (2 * x)) := by
    funext x
    have hx : (2 * x + 1) % 2 ≠ 0 := by omega
    have hx' : 2 * x + 1 - 1 = 2 * x := by omega
    simp only [hx, ite_false, hx']
  rw [e1, e2]
  exact h2.symm

/-- A term with a colour selected by `A` is never unified with its own opposite:
the two have the same shape, and at a coloured head their polarities differ. -/
private theorem subst_rename_ne_opposite {σ : Signature} {A : Bool → Nat → Prop}
    (θ : Nat → Term σ) (f g : Nat → Nat) :
    (t : Term σ) → HasSelectedColour A t →
      Term.subst θ (Term.rename f t) ≠ Term.subst θ (Term.rename g (Term.opposite t))
  | .var _, ht => ht.elim
  | .app (.plain h) args, ⟨i, hi⟩ => fun heq => by
      have heq' : Term.app (.plain h) (fun j => Term.subst θ (Term.rename f (args j))) =
          Term.app (.plain h) (fun j => Term.subst θ (Term.rename g (Term.opposite (args j)))) :=
        heq
      injection heq' with _ hargs
      exact subst_rename_ne_opposite θ f g (args i) hi (congrFun hargs i)
  | .app (.colour p h hh) args, _ => fun heq => by
      cases p
      · injection heq with hhead
        injection hhead with hp
        cases hp
      · injection heq with hhead
        injection hhead with hp
        cases hp

/-- **No ray is dual to itself.** -/
theorem not_dual_self {σ : Signature} (A : Bool → Nat → Prop) (r : Term σ) : ¬ Dual A r r := by
  rintro ⟨hr, -, θ, hθ⟩
  rw [Term.opposite_rename] at hθ
  exact subst_rename_ne_opposite θ _ _ r hr hθ

/-! ## The head of a partner -/

section OppositeHead

variable {σ : Signature}

/-- **The partner of a ray with a colour at its head has the opposite colour at its head**: a
unifier of the two keeps heads, and `opposite` flips the colour at the head. -/
theorem Dual.opposite_head {S : Bool → Nat → Prop} {p : Bool} {f : Nat} {hf : σ.colourable f}
    {args : Fin (σ.arity f) → Term σ} {s : Term σ} (h : Dual S (.app (.colour p f hf) args) s) :
    ∃ args' : Fin (σ.arity f) → Term σ, s = .app (.colour (!p) f hf) args' := by
  obtain ⟨-, hs, θ, heq⟩ := h
  match s, hs, heq with
  | .var _, hs, _ => exact hs.elim
  | .app (.colour q g hg) args', _, heq =>
      injection heq with hhead
      injection hhead with h1 h2
      subst h2
      exact ⟨args', by rw [h1, Bool.not_not]⟩
  | .app (.plain g) _, _, heq =>
      injection heq with hhead
      cases hhead

end OppositeHead

end TranscendentalSyntax.SourceStellar
