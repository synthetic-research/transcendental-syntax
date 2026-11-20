import TranscendentalSyntax.DependencyContraction

/-!
# Contracting connected tree components keeps acyclicity, both ways

The preserving direction of #314's `DependencyContraction`, for #58's C3 programme: with the
hypotheses of a contraction (`Contraction`), and two more, a closed walk of the contracted
constellation lifts to one of the original. So acyclicity goes both ways: `D[R; S]` is acyclic
exactly when `D[R'; S']` is (`Contraction.dependencyAcyclic_iff`). Like #314's direction, this is
graph theory on the library's dependency graphs (ES2022 Def 2.14, read by `DependencyAcyclic`: no
non-backtracking closed walk of positive length), not a result of the sources, and not an
execution or presentation equivalence. It is part of a reconstruction (#58's evidence label 6).

**The two hypotheses.**
- **Every link of `R'` lifts** (`Contraction.Lifts`): two linked rays of `R'` are the images,
  by `f`, of two linked external rays of `R`.
- **Each component is connected** (`Contraction.Connected`): two external rays whose stars `c`
  sends to one star of `R'` are joined by internal links (`InternallyJoined`).

With #314's hypothesis that the internal links make no cycle (`Contraction.internal_acyclic`),
each component is a connected tree; the tree part is used only by #314's reflecting direction.
The injectivity of `f` on external rays (`Contraction.inj`) is also used only there.

**The lifting** (`Contraction.dependencyAcyclic_of_lifts`). Each traversal of a closed walk of `R'`
lifts to a traversal of `R` between external rays. Between two consecutive ones, and from the last
back to the first, the stars of `R` are joined by internal links, and so by a walk of internal
traversals that does not go back (`InternallyJoined.walk`: an internal step followed by its own
reversal cancels). The joined walk does not go back: an external traversal followed by an internal
one, or the reverse, cannot be a traversal and its reversal, as the rays differ in colour; and two
consecutive lifts that went back would give two consecutive traversals of `R'` that went back.

**What is not claimed.** Anything about execution, classes or entries; the hypotheses are not
derived here for any constellation. The instance for the located switching tests is
`LocatedSwitchingConverse`.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

section Lift

variable {R R' : RawConstellation σ} {S I S' : Bool → Nat → Prop}

/-- **An internal link from the star `i` to the star `j`**: a ray of `i` with a colour of `I`,
linked to a ray of `j`. -/
def InternalStep (R : RawConstellation σ) (S I : Bool → Nat → Prop) (i j : Nat) : Prop :=
  ∃ (a b : Nat × Nat) (v w : Term σ), a.1 = i ∧ b.1 = j ∧ R.rayRef a.1 a.2 = some v ∧
    R.rayRef b.1 b.2 = some w ∧ Dual S v w ∧ HasSelectedColour I v

/-- **Two stars joined by internal links**, in a chain of internal steps. -/
inductive InternallyJoined (R : RawConstellation σ) (S I : Bool → Nat → Prop) : Nat → Nat → Prop
  | refl (i : Nat) : InternallyJoined R S I i i
  | step {i j k : Nat} (h : InternalStep R S I i j) (rest : InternallyJoined R S I j k) :
      InternallyJoined R S I i k

/-- **A walk of internal traversals** that does not go back. -/
inductive InternalWalk (I : Bool → Nat → Prop) : DependencyDart R S → DependencyDart R S → Prop
  | single {t : DependencyDart R S} (ht : t.Internal I) : InternalWalk I t t
  | cons {t u l : DependencyDart R S} (ht : t.Internal I) (chain : u.tail = t.head)
      (forward : ¬ t.Reverses u) (rest : InternalWalk I u l) : InternalWalk I t l

theorem InternalWalk.toWalk {t l : DependencyDart R S} (w : InternalWalk I t l) :
    DependencyWalk t l := by
  induction w with
  | single => exact .single _
  | cons _ chain forward _ ih => exact .cons chain forward ih

theorem InternalWalk.last {t l : DependencyDart R S} (w : InternalWalk I t l) : l.Internal I := by
  induction w with
  | single ht => exact ht
  | cons _ _ _ _ ih => exact ih

theorem InternalWalk.first {t l : DependencyDart R S} (w : InternalWalk I t l) : t.Internal I := by
  cases w with
  | single ht => exact ht
  | cons ht _ _ _ => exact ht

/-- **Two walks joined**, the second leaving where the first arrives without going back. -/
theorem DependencyWalk.join {t k u l : DependencyDart R S} (w₁ : DependencyWalk t k)
    (chain : u.tail = k.head) (forward : ¬ k.Reverses u) (w₂ : DependencyWalk u l) :
    DependencyWalk t l := by
  induction w₁ with
  | single => exact .cons chain forward w₂
  | cons c f _ ih => exact .cons c f (ih chain forward)

theorem InternallyJoined.trans {i j k : Nat} (h₁ : InternallyJoined R S I i j)
    (h₂ : InternallyJoined R S I j k) : InternallyJoined R S I i k := by
  induction h₁ with
  | refl => exact h₂
  | step h _ ih => exact .step h (ih h₂)

theorem InternallyJoined.single {i j : Nat} (h : InternalStep R S I i j) :
    InternallyJoined R S I i j :=
  .step h (.refl j)

/-- **Internal links are symmetric**, when a link at an internal ray ends at an internal ray. -/
theorem InternalStep.symm
    (closed : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → Dual S v w → HasSelectedColour I v → HasSelectedColour I w)
    {i j : Nat} (h : InternalStep R S I i j) : InternalStep R S I j i := by
  obtain ⟨a, b, v, w, ha, hb, hv, hw, hd, hI⟩ := h
  exact ⟨b, a, w, v, hb, ha, hw, hv, hd.symm, closed a b v w hv hw hd hI⟩

theorem InternallyJoined.symm
    (closed : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → Dual S v w → HasSelectedColour I v → HasSelectedColour I w)
    {i j : Nat} (h : InternallyJoined R S I i j) : InternallyJoined R S I j i := by
  induction h with
  | refl => exact .refl _
  | step h _ ih => exact ih.trans (.single (h.symm closed))

/-- **Joined stars are equal, or joined by a walk of internal traversals that does not go back**:
an internal step followed by its own reversal cancels. -/
theorem InternallyJoined.walk {i j : Nat} (h : InternallyJoined R S I i j) :
    i = j ∨ ∃ t l : DependencyDart R S, InternalWalk I t l ∧ t.tail = i ∧ l.head = j := by
  induction h with
  | refl => exact .inl rfl
  | @step i j k hs _ ih =>
      obtain ⟨a, b, v, w, ha, hb, hv, hw, hd, hI⟩ := hs
      obtain ⟨d, e₁, e₂⟩ := DependencyDart.exists_of_linked hv hw hd
      have hdI : d.Internal I := ⟨v, by rw [e₁]; exact hv, hI⟩
      have dt : d.tail = i := (congrArg Prod.fst e₁).trans ha
      have dh : d.head = j := (congrArg Prod.fst e₂).trans hb
      rcases ih with rfl | ⟨t, l, w, ht, hl⟩
      · exact .inr ⟨d, d, .single hdI, dt, dh⟩
      · by_cases hr : d.Reverses t
        · have hti : t.head = i := hr.2.2.1.trans dt
          cases w with
          | single _ => exact .inl (hti.symm.trans hl)
          | cons _ chain _ rest => exact .inr ⟨_, _, rest, chain.trans hti, hl⟩
        · exact .inr ⟨d, l, .cons hdI (ht.trans dh.symm) hr w, dt, hl⟩

/-- **Every link of `R'` lifts**: two linked rays of `R'` are the images, by `f`, of two linked
rays of `R` that are not internal. -/
def Contraction.Lifts (R : RawConstellation σ) (S I : Bool → Nat → Prop) (R' : RawConstellation σ)
    (S' : Bool → Nat → Prop) (f : Nat × Nat → Nat × Nat) : Prop :=
  ∀ (a' b' : Nat × Nat) (v' w' : Term σ), R'.rayRef a'.1 a'.2 = some v' →
    R'.rayRef b'.1 b'.2 = some w' → Dual S' v' w' →
      ∃ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v ∧ R.rayRef b.1 b.2 = some w ∧
        Dual S v w ∧ ¬ HasSelectedColour I v ∧ f a = a' ∧ f b = b'

/-- **Each component is connected**: two selected external rays whose stars `c` sends to one star
are joined by internal links. -/
def Contraction.Connected (R : RawConstellation σ) (S I : Bool → Nat → Prop)
    (c : Nat × Nat → Nat) : Prop :=
  ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v → R.rayRef b.1 b.2 = some w →
    HasSelectedColour S v → HasSelectedColour S w → ¬ HasSelectedColour I v →
      ¬ HasSelectedColour I w → c a = c b → InternallyJoined R S I a.1 b.1

namespace Contraction

variable {f : Nat × Nat → Nat × Nat} {c : Nat × Nat → Nat} (H : Contraction R S I R' S' f c)
include H

/-- **An external traversal arrives by an external ray.** -/
theorem head_external {d : DependencyDart R S} (hd : ¬ d.Internal I) :
    ∃ w, R.rayRef d.headRef.1 d.headRef.2 = some w ∧ HasSelectedColour S w ∧
      ¬ HasSelectedColour I w := by
  obtain ⟨v, w, hv, hw, hvw⟩ := d.linkedRefs
  exact ⟨w, hw, hvw.2.1, fun h => hd ⟨v, hv, H.closed _ _ _ _ hw hv hvw.symm h⟩⟩

/-- **An internal traversal arrives by an internal ray.** -/
theorem head_internal {d : DependencyDart R S} (hd : d.Internal I) :
    ∃ w, R.rayRef d.headRef.1 d.headRef.2 = some w ∧ HasSelectedColour I w := by
  obtain ⟨v, w, hv, hw, hvw⟩ := d.linkedRefs
  obtain ⟨v', hv', hI⟩ := hd
  rw [hv] at hv'
  cases hv'
  exact ⟨w, hw, H.closed _ _ _ _ hv hw hvw hI⟩

/-- **An external traversal is not traversed back by an internal one.** -/
theorem not_reverses_ext_int {d t : DependencyDart R S} (hd : ¬ d.Internal I)
    (ht : t.Internal I) : ¬ d.Reverses t := fun hr => by
  obtain ⟨w, hw, -, hwI⟩ := H.head_external hd
  obtain ⟨v, hv, hI⟩ := ht
  rw [(DependencyDart.reverses_iff.mp hr).1, hw] at hv
  cases hv
  exact hwI hI

/-- **An internal traversal is not traversed back by an external one.** -/
theorem not_reverses_int_ext {k d : DependencyDart R S} (hk : k.Internal I)
    (hd : ¬ d.Internal I) : ¬ k.Reverses d := fun hr => by
  obtain ⟨w, hw, hI⟩ := H.head_internal hk
  apply hd
  refine ⟨w, ?_, hI⟩
  rw [(DependencyDart.reverses_iff.mp hr).1]
  exact hw

omit H in
/-- **Every traversal of `R'` lifts** to an external traversal of `R`. -/
theorem lift (hl : Lifts R S I R' S' f) (d' : DependencyDart R' S') :
    ∃ d : DependencyDart R S, ¬ d.Internal I ∧ f d.tailRef = d'.tailRef ∧
      f d.headRef = d'.headRef := by
  obtain ⟨v', w', hv', hw', hd'⟩ := d'.linkedRefs
  obtain ⟨a, b, v, w, hv, hw, hd, hvI, ha, hb⟩ := hl _ _ _ _ hv' hw' hd'
  obtain ⟨d, e₁, e₂⟩ := DependencyDart.exists_of_linked hv hw hd
  refine ⟨d, fun ⟨v₀, hv₀, hI⟩ => ?_, by rw [e₁, ha], by rw [e₂, hb]⟩
  rw [e₁, hv] at hv₀
  cases hv₀
  exact hvI hI

/-- **A lift arrives at the star `c` sends to where its image arrives.** -/
theorem c_head {d : DependencyDart R S} {d' : DependencyDart R' S'} (hd : ¬ d.Internal I)
    (h : f d.headRef = d'.headRef) : c d.headRef = d'.head := by
  obtain ⟨w, hw, hwS, hwI⟩ := H.head_external hd
  rw [← H.star _ _ hw hwS hwI, h]
  rfl

/-- **A lift leaves from the star `c` sends to where its image leaves.** -/
theorem c_tail {d : DependencyDart R S} {d' : DependencyDart R' S'} (hd : ¬ d.Internal I)
    (h : f d.tailRef = d'.tailRef) : c d.tailRef = d'.tail := by
  obtain ⟨v, w, hv, -, hvw⟩ := d.linkedRefs
  rw [← H.star _ _ hv hvw.1 fun hI => hd ⟨v, hv, hI⟩, h]
  rfl

/-- **Joining a lift to the stars joined to where it arrives**: a walk from the lift `u` of the
first traversal of a walk of `R'` to a star `e` joined to where every lift of its last traversal
arrives. -/
theorem lift_walk (hl : Lifts R S I R' S' f) (hc : Connected R S I c) {u' l' : DependencyDart R' S'}
    (w' : DependencyWalk u' l') :
    ∀ (u : DependencyDart R S), ¬ u.Internal I → f u.tailRef = u'.tailRef →
      f u.headRef = u'.headRef → ∀ e : Nat,
        (∀ l : DependencyDart R S, ¬ l.Internal I → f l.tailRef = l'.tailRef →
          f l.headRef = l'.headRef → InternallyJoined R S I l.head e) →
        ∃ l : DependencyDart R S, DependencyWalk u l ∧ l.head = e := by
  induction w' with
  | single u' =>
      intro u hu hu₁ hu₂ e he
      rcases (he u hu hu₁ hu₂).walk with h | ⟨t, l, w, ht, hl'⟩
      · exact ⟨u, .single _, h⟩
      · exact ⟨l, .cons ht (H.not_reverses_ext_int hu w.first) w.toWalk, hl'⟩
  | @cons u' v' l' chain' forward' _ ih =>
      intro u hu hu₁ hu₂ e he
      obtain ⟨d, hd, hd₁, hd₂⟩ := Contraction.lift hl v'
      obtain ⟨l, w, hle⟩ := ih d hd hd₁ hd₂ e he
      obtain ⟨wu, hwu, hwuS, hwuI⟩ := H.head_external hu
      obtain ⟨vd, wd, hvd, -, hvwd⟩ := d.linkedRefs
      have hcc : c u.headRef = c d.tailRef := by
        rw [H.c_head hu hu₂, H.c_tail hd hd₁]
        exact chain'.symm
      have hj := hc _ _ _ _ hwu hvd hwuS hvwd.1 hwuI (fun hI => hd ⟨vd, hvd, hI⟩) hcc
      rcases hj.walk with h | ⟨t, k, wk, ht, hk⟩
      · refine ⟨l, .cons h.symm (fun hr => forward' ?_) w, hle⟩
        rw [DependencyDart.reverses_iff] at hr ⊢
        rw [← hd₁, ← hd₂, hr.1, hr.2, hu₁, hu₂]
        exact ⟨rfl, rfl⟩
      · exact ⟨l, .cons ht (H.not_reverses_ext_int hu wk.first)
          (wk.toWalk.join hk.symm (H.not_reverses_int_ext wk.last hd) w), hle⟩

/-- **Contracting connected tree components keeps acyclicity** (preserved): if `D[R; S]` is
acyclic, so is `D[R'; S']`, when every link of `R'` lifts and each component is connected. -/
theorem dependencyAcyclic_of_lifts (hl : Lifts R S I R' S' f) (hc : Connected R S I c)
    (hacyc : DependencyAcyclic R S) : DependencyAcyclic R' S' := by
  intro t' l' w' hcl
  obtain ⟨t, ht, ht₁, ht₂⟩ := Contraction.lift hl t'
  obtain ⟨vt, wt, hvt, hwt, hdt⟩ := t.linkedRefs
  refine absurd ?_ (fun h => (H.lift_walk hl hc w' t ht ht₁ ht₂ t.tail h).elim
    fun l ⟨w, hle⟩ => hacyc t l w hle)
  intro l hlI hl₁ hl₂
  obtain ⟨wl, hwl, hwlS, hwlI⟩ := H.head_external hlI
  have hcc : c l.headRef = c t.tailRef := by
    rw [H.c_head hlI hl₂, H.c_tail ht ht₁]
    exact hcl
  exact hc _ _ _ _ hwl hvt hwlS hdt.1 hwlI (fun hI => ht ⟨vt, hvt, hI⟩) hcc

/-- **Contracting connected tree components keeps acyclicity, both ways**: with every link of
`R'` lifting and each component connected, `D[R; S]` is acyclic exactly when `D[R'; S']` is. -/
theorem dependencyAcyclic_iff (hl : Lifts R S I R' S' f) (hc : Connected R S I c) :
    DependencyAcyclic R S ↔ DependencyAcyclic R' S' :=
  ⟨H.dependencyAcyclic_of_lifts hl hc, H.dependencyAcyclic⟩

end Contraction

end Lift

end TranscendentalSyntax.SourceStellar
