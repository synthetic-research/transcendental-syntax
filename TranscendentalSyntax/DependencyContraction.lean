import TranscendentalSyntax.LinearAssociativity

/-!
# Contracting tree components keeps acyclicity

A general fact about dependency graphs (ES2022 Def 2.14, read by the library's `DependencyAcyclic`:
no non-backtracking closed walk of positive length), for the bridge that #310's review (section 2)
asked for in #58's C3 programme: contracting each tree of internal links to one star, which keeps
only the external rays. What is proved is one-way: acyclicity of the contracted graph implies
acyclicity of the original. The other direction would need lifting data (connected components,
and links of the contracted graph that come from the original), and is not proved here. It is
graph theory on the library's dependency graphs, not a result of the sources, and not an
execution or presentation equivalence: the contraction changes the number and shape of the stars.

**The setting** (`Contraction`). A constellation `R`, with the colours `S`, has internal colours
`I`: a link of `R` joins two internal rays or two external ones (`Contraction.closed`), and the
links between internal rays form an acyclic graph (`Contraction.internal_acyclic`, the links being
those of `D[R; I]`). A map `c` sends the references of `R`'s selected rays to the stars of a second
constellation `R'`, with the colours `S'`: rays of one star go to one star (`Contraction.same`),
and so do the two ends of an internal link (`Contraction.inside`). So each component of internal
links, a tree, goes to one star of `R'`. Each external ray goes to a ray of `R'`, by a map `f` on
references, at the star `c` gives (`Contraction.star`); linked external rays go to linked rays
(`Contraction.link`), and distinct external rays with partners to distinct rays
(`Contraction.inj`).

**The result** (`Contraction.dependencyAcyclic`). If `D[R'; S']` is acyclic, so is `D[R; S]`. A
closed walk of `R` either keeps to internal links, which their acyclicity forbids, or crosses an
external link; its external links, in order, are then a closed walk of `R'`, joined through the
internal stretches between them, which `c` sends to one star. That walk does not go back: an
external link followed, after an internal stretch, by itself traversed back would make the
stretch a closed walk of internal links, or, with no stretch, make the walk of `R` go back.

**Along the same links** (`DependencyAcyclic.of_linkedRefs`): the case with no internal colours,
each reference going to itself, reflects acyclicity between two constellations whose linked
references agree, for different colours on each side.

**What is not claimed.** The converse (a closed walk of `R'` lifts to one of `R`), which needs each
component to be connected and `R'` to have nothing beyond the contraction; any statement about
execution, classes or entries.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

section Contraction

variable {R R' : RawConstellation σ} {S I S' : Bool → Nat → Prop}

/-- **A traversal along an internal link**: the ray it leaves by has a colour of `I`. -/
def DependencyDart.Internal (I : Bool → Nat → Prop) (d : DependencyDart R S) : Prop :=
  ∃ v, R.rayRef d.tailRef.1 d.tailRef.2 = some v ∧ HasSelectedColour I v

/-- **Contracting the trees of internal links of `R` into stars of `R'`**: the hypotheses of the
module docstring. `f` carries the references of external rays, and `c` sends references to stars
of `R'`. -/
structure Contraction (R : RawConstellation σ) (S I : Bool → Nat → Prop) (R' : RawConstellation σ)
    (S' : Bool → Nat → Prop) (f : Nat × Nat → Nat × Nat) (c : Nat × Nat → Nat) : Prop where
  /-- A link at an internal ray ends at an internal ray. -/
  closed : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
    R.rayRef b.1 b.2 = some w → Dual S v w → HasSelectedColour I v → HasSelectedColour I w
  /-- The internal links make no cycle. -/
  internal_acyclic : DependencyAcyclic R I
  /-- Linked external rays go to linked rays. -/
  link : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
    R.rayRef b.1 b.2 = some w → Dual S v w → ¬ HasSelectedColour I v →
    ∃ v' w', R'.rayRef (f a).1 (f a).2 = some v' ∧ R'.rayRef (f b).1 (f b).2 = some w' ∧
      Dual S' v' w'
  /-- An external ray goes to the star `c` gives. -/
  star : ∀ (a : Nat × Nat) (v : Term σ), R.rayRef a.1 a.2 = some v → HasSelectedColour S v →
    ¬ HasSelectedColour I v → (f a).1 = c a
  /-- Selected rays of one star go to one star. -/
  same : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
    R.rayRef b.1 b.2 = some w → HasSelectedColour S v → HasSelectedColour S w → a.1 = b.1 →
    c a = c b
  /-- The two ends of an internal link go to one star. -/
  inside : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
    R.rayRef b.1 b.2 = some w → Dual S v w → HasSelectedColour I v → c a = c b
  /-- Distinct external rays with partners go to distinct rays. -/
  inj : ∀ (a b a₀ b₀ : Nat × Nat) (v w v₀ w₀ : Term σ), R.rayRef a.1 a.2 = some v →
    R.rayRef b.1 b.2 = some w → R.rayRef a₀.1 a₀.2 = some v₀ → R.rayRef b₀.1 b₀.2 = some w₀ →
    Dual S v v₀ → Dual S w w₀ → ¬ HasSelectedColour I v → ¬ HasSelectedColour I w →
    f a = f b → a = b

namespace Contraction

variable {f : Nat × Nat → Nat × Nat} {c : Nat × Nat → Nat} (H : Contraction R S I R' S' f c)
include H

/-- **An internal traversal is a traversal for `I`**, with the same references. -/
theorem toInternal {d : DependencyDart R S} (hd : d.Internal I) :
    ∃ d₀ : DependencyDart R I, d₀.tailRef = d.tailRef ∧ d₀.headRef = d.headRef := by
  obtain ⟨v, w, hv, hw, hvw⟩ := d.linkedRefs
  obtain ⟨v', hv', hI⟩ := hd
  rw [hv] at hv'
  cases hv'
  exact DependencyDart.exists_of_linked hv hw ⟨hI, H.closed _ _ _ _ hv hw hvw hI, hvw.2.2⟩

/-- **An external traversal goes to a traversal of `R'`**, between the stars `c` gives. -/
theorem image {d : DependencyDart R S} (hd : ¬ d.Internal I) :
    ∃ d' : DependencyDart R' S', d'.tailRef = f d.tailRef ∧ d'.headRef = f d.headRef ∧
      d'.tail = c d.tailRef ∧ d'.head = c d.headRef := by
  obtain ⟨v, w, hv, hw, hvw⟩ := d.linkedRefs
  have hvI : ¬ HasSelectedColour I v := fun h => hd ⟨v, hv, h⟩
  have hwI : ¬ HasSelectedColour I w := fun h => hvI (H.closed _ _ _ _ hw hv hvw.symm h)
  obtain ⟨v', w', hv', hw', hd'⟩ := H.link _ _ _ _ hv hw hvw hvI
  obtain ⟨d', e₁, e₂⟩ := DependencyDart.exists_of_linked hv' hw' hd'
  refine ⟨d', e₁, e₂, ?_, ?_⟩
  · show d'.tailRef.1 = _
    rw [e₁]
    exact H.star _ _ hv hvw.1 hvI
  · show d'.headRef.1 = _
    rw [e₂]
    exact H.star _ _ hw hvw.2.1 hwI

/-- **An internal traversal stays at one star of `R'`.** -/
theorem c_internal {d : DependencyDart R S} (hd : d.Internal I) : c d.tailRef = c d.headRef := by
  obtain ⟨v, w, hv, hw, hvw⟩ := d.linkedRefs
  obtain ⟨v', hv', hI⟩ := hd
  rw [hv] at hv'
  cases hv'
  exact H.inside _ _ _ _ hv hw hvw hI

/-- **A traversal leaving where another arrived stays at one star of `R'`.** -/
theorem c_step {d u : DependencyDart R S} (h : u.tail = d.head) : c d.headRef = c u.tailRef := by
  obtain ⟨_, w, _, hw, hd⟩ := d.linkedRefs
  obtain ⟨v, _, hv, _, hu⟩ := u.linkedRefs
  exact H.same _ _ _ _ hw hv hd.2.1 hu.1 h.symm

end Contraction

/-- **An external traversal `t`, then internal ones, then `u`**, each leaving where the one before
it arrived, and none traversing back the one before it. -/
inductive Contraction.Bridge (I : Bool → Nat → Prop) (t : DependencyDart R S) :
    DependencyDart R S → Prop
  | direct {u : DependencyDart R S} (chain : u.tail = t.head) (forward : ¬ t.Reverses u) :
      Contraction.Bridge I t u
  | via {k u : DependencyDart R S} (hk : k.Internal I) (rest : Contraction.Bridge I t k)
      (chain : u.tail = k.head) (forward : ¬ k.Reverses u) : Contraction.Bridge I t u

namespace Contraction

variable {f : Nat × Nat → Nat × Nat} {c : Nat × Nat → Nat} (H : Contraction R S I R' S' f c)
include H

/-- **Across a bridge, one star of `R'`.** -/
theorem c_bridge {t u : DependencyDart R S} (b : Bridge I t u) : c t.headRef = c u.tailRef := by
  induction b with
  | direct chain => exact H.c_step chain
  | via hk _ chain _ ih => exact ih.trans ((H.c_internal hk).trans (H.c_step chain))

/-- **The internal traversals of a bridge are a walk for `I`**, from the star `t` arrives at. -/
theorem bridge_walk {t k : DependencyDart R S} (b : Bridge I t k) (hk : k.Internal I) :
    ∃ k₁ k₀ : DependencyDart R I, DependencyWalk k₁ k₀ ∧ k₁.tail = t.head ∧
      k₀.tailRef = k.tailRef ∧ k₀.headRef = k.headRef := by
  induction b with
  | direct chain _ =>
      obtain ⟨k₀, e₁, e₂⟩ := H.toInternal hk
      refine ⟨k₀, k₀, .single _, ?_, e₁, e₂⟩
      show k₀.tailRef.1 = _
      rw [e₁]
      exact chain
  | @via k' k hk' _ chain forward ih =>
      obtain ⟨k₁, k₀', w, h₁, e₁', e₂'⟩ := ih hk'
      obtain ⟨k₀, e₁, e₂⟩ := H.toInternal hk
      refine ⟨k₁, k₀, w.snoc ?_ ?_, h₁, e₁, e₂⟩
      · show k₀.tailRef.1 = k₀'.headRef.1
        rw [e₁, e₂']
        exact chain
      · rw [DependencyDart.reverses_iff, e₁, e₂, e₁', e₂']
        rwa [DependencyDart.reverses_iff] at forward

/-- **The images of an external traversal and of the next external one, across a bridge, do not
go back**: going back would make the bridge's internal stretch closed, or, with no stretch, the walk
of `R` go back. -/
theorem not_reverses {t u : DependencyDart R S} (b : Bridge I t u) (ht : ¬ t.Internal I)
    (hu : ¬ u.Internal I) {t' u' : DependencyDart R' S'} (ht₁ : t'.tailRef = f t.tailRef)
    (ht₂ : t'.headRef = f t.headRef) (hu₁ : u'.tailRef = f u.tailRef)
    (hu₂ : u'.headRef = f u.headRef) : ¬ t'.Reverses u' := by
  rw [DependencyDart.reverses_iff, hu₁, hu₂, ht₁, ht₂]
  rintro ⟨k₁, k₂⟩
  obtain ⟨vt, wt, hvt, hwt, hdt⟩ := t.linkedRefs
  obtain ⟨vu, wu, hvu, hwu, hdu⟩ := u.linkedRefs
  have hvtI : ¬ HasSelectedColour I vt := fun h => ht ⟨vt, hvt, h⟩
  have hwtI : ¬ HasSelectedColour I wt := fun h => hvtI (H.closed _ _ _ _ hwt hvt hdt.symm h)
  have hvuI : ¬ HasSelectedColour I vu := fun h => hu ⟨vu, hvu, h⟩
  have hwuI : ¬ HasSelectedColour I wu := fun h => hvuI (H.closed _ _ _ _ hwu hvu hdu.symm h)
  have r₁ := H.inj _ _ _ _ _ _ _ _ hvu hwt hwu hvt hdu hdt.symm hvuI hwtI k₁
  have r₂ := H.inj _ _ _ _ _ _ _ _ hwu hvt hvu hwt hdu.symm hdt hwuI hvtI k₂
  have hrev : t.Reverses u := DependencyDart.reverses_iff.mpr ⟨r₁, r₂⟩
  cases b with
  | direct _ forward => exact forward hrev
  | @via k _ hk rest chain _ =>
      obtain ⟨k₁, k₀, w, h₁, -, e₂⟩ := H.bridge_walk rest hk
      refine H.internal_acyclic k₁ k₀ w ?_
      show k₀.headRef.1 = k₁.tail
      rw [e₂, h₁]
      show k.head = t.head
      rw [← chain]
      exact congrArg Prod.fst r₁

/-- **After an external traversal, a walk of `R` gives a walk of `R'`** from its image, ending at
the star `c` gives for where the walk of `R` ends. -/
theorem walk_after {u l : DependencyDart R S} (w : DependencyWalk u l) :
    ∀ (t : DependencyDart R S) (t' : DependencyDart R' S'), ¬ t.Internal I →
      t'.tailRef = f t.tailRef → t'.headRef = f t.headRef → t'.head = c t.headRef →
      Bridge I t u → ∃ l' : DependencyDart R' S', DependencyWalk t' l' ∧ l'.head = c l.headRef := by
  induction w with
  | single u =>
      intro t t' ht ht₁ ht₂ ht₃ b
      by_cases hu : u.Internal I
      · exact ⟨t', .single _, ht₃.trans ((H.c_bridge b).trans (H.c_internal hu))⟩
      · obtain ⟨u', hu₁, hu₂, hu₃, hu₄⟩ := H.image hu
        refine ⟨u', .cons ?_ (H.not_reverses b ht hu ht₁ ht₂ hu₁ hu₂) (.single _), hu₄⟩
        rw [hu₃, ht₃]
        exact (H.c_bridge b).symm
  | @cons u v l chain forward _ ih =>
      intro t t' ht ht₁ ht₂ ht₃ b
      by_cases hu : u.Internal I
      · exact ih t t' ht ht₁ ht₂ ht₃ (.via hu b chain forward)
      · obtain ⟨u', hu₁, hu₂, hu₃, hu₄⟩ := H.image hu
        obtain ⟨l', w', hl'⟩ := ih u u' hu hu₁ hu₂ hu₄ (.direct chain forward)
        refine ⟨l', .cons ?_ (H.not_reverses b ht hu ht₁ ht₂ hu₁ hu₂) w', hl'⟩
        rw [hu₃, ht₃]
        exact (H.c_bridge b).symm

/-- **A walk of `R` starting with an external traversal gives a walk of `R'`** between the stars
`c` gives for its two ends. -/
theorem walk_start {u l : DependencyDart R S} (w : DependencyWalk u l) (hu : ¬ u.Internal I) :
    ∃ u' l' : DependencyDart R' S', DependencyWalk u' l' ∧ u'.tail = c u.tailRef ∧
      l'.head = c l.headRef := by
  obtain ⟨u', hu₁, hu₂, hu₃, hu₄⟩ := H.image hu
  cases w with
  | single => exact ⟨u', u', .single _, hu₃, hu₄⟩
  | cons chain forward rest =>
      obtain ⟨l', w', hl'⟩ := H.walk_after rest u u' hu hu₁ hu₂ hu₄ (.direct chain forward)
      exact ⟨u', l', w', hu₃, hl'⟩

/-- **A walk of `R` starting with an internal traversal** is internal throughout, a walk for `I`,
or reaches an external traversal and gives a walk of `R'`. -/
theorem walk_internal {u l : DependencyDart R S} (w : DependencyWalk u l) (hu : u.Internal I) :
    (∃ u₀ l₀ : DependencyDart R I, DependencyWalk u₀ l₀ ∧ u₀.tailRef = u.tailRef ∧
        u₀.headRef = u.headRef ∧ l₀.headRef = l.headRef) ∨
      ∃ e' l' : DependencyDart R' S', DependencyWalk e' l' ∧ e'.tail = c u.tailRef ∧
        l'.head = c l.headRef := by
  induction w with
  | single u =>
      obtain ⟨u₀, e₁, e₂⟩ := H.toInternal hu
      exact .inl ⟨u₀, u₀, .single _, e₁, e₂, e₂⟩
  | @cons u v l chain forward rest ih =>
      have hc : c v.tailRef = c u.tailRef := ((H.c_internal hu).trans (H.c_step chain)).symm
      by_cases hv : v.Internal I
      · rcases ih hv with ⟨v₀, l₀, w₀, e₁, e₁', e₂⟩ | ⟨e', l', w', he', hl'⟩
        · obtain ⟨u₀, d₁, d₂⟩ := H.toInternal hu
          refine .inl ⟨u₀, l₀, .cons ?_ ?_ w₀, d₁, d₂, e₂⟩
          · show v₀.tailRef.1 = u₀.headRef.1
            rw [e₁, d₂]
            exact chain
          · rw [DependencyDart.reverses_iff, e₁, e₁', d₁, d₂]
            rwa [DependencyDart.reverses_iff] at forward
        · exact .inr ⟨e', l', w', he'.trans hc, hl'⟩
      · obtain ⟨v', l', w', hv₃, hl'⟩ := H.walk_start rest hv
        exact .inr ⟨v', l', w', hv₃.trans hc, hl'⟩

/-- **Contracting tree components keeps acyclicity** (reflected): if `D[R'; S']` is acyclic, so is
`D[R; S]`. -/
theorem dependencyAcyclic (hacyc : DependencyAcyclic R' S') : DependencyAcyclic R S := by
  intro t l w hcl
  have hc : c l.headRef = c t.tailRef := by
    obtain ⟨_, w₁, _, hw₁, hd₁⟩ := l.linkedRefs
    obtain ⟨v₂, _, hv₂, _, hd₂⟩ := t.linkedRefs
    exact H.same _ _ _ _ hw₁ hv₂ hd₁.2.1 hd₂.1 hcl
  by_cases ht : t.Internal I
  · rcases H.walk_internal w ht with ⟨u₀, l₀, w₀, e₁, -, e₂⟩ | ⟨e', l', w', he', hl'⟩
    · refine H.internal_acyclic u₀ l₀ w₀ ?_
      show l₀.headRef.1 = u₀.tailRef.1
      rw [e₁, e₂]
      exact hcl
    · exact hacyc e' l' w' (hl'.trans (hc.trans he'.symm))
  · obtain ⟨u', l', w', hu', hl'⟩ := H.walk_start w ht
    exact hacyc u' l' w' (hl'.trans (hc.trans hu'.symm))

end Contraction

/-- **No colour is selected by the empty selection.** -/
theorem not_hasSelectedColour_none : ∀ {v : Term σ}, ¬ HasSelectedColour (fun _ _ => False) v
  | .var _, h => h
  | .app (.plain _) _, ⟨_, h⟩ => not_hasSelectedColour_none h
  | .app (.colour _ _ _) _, h => by
      rcases h with h | ⟨_, h⟩
      · exact h
      · exact not_hasSelectedColour_none h

/-- **Acyclicity is reflected along the same links, with other colours**: if every pair of linked
references of `R`, for `S`, is linked in `R'`, for `S'`, a closed walk of `R` is one of `R'`. The
contraction with no internal colours, each reference going to itself. -/
theorem DependencyAcyclic.of_linkedRefs {R R' : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (h : ∀ (a b : Nat × Nat) (v w : Term σ), R.rayRef a.1 a.2 = some v →
      R.rayRef b.1 b.2 = some w → Dual S v w →
        ∃ v' w', R'.rayRef a.1 a.2 = some v' ∧ R'.rayRef b.1 b.2 = some w' ∧ Dual S' v' w')
    (hacyc : DependencyAcyclic R' S') : DependencyAcyclic R S :=
  have hI : ∀ {v : Term σ}, ¬ HasSelectedColour (fun _ _ => False) v := not_hasSelectedColour_none
  Contraction.dependencyAcyclic (I := fun _ _ => False) (f := id) (c := Prod.fst)
    { closed := fun _ _ _ _ _ _ _ hv => absurd hv hI
      internal_acyclic := fun t => absurd t.link.dual.1 hI
      link := fun a b v w ha hb hd _ => h a b v w ha hb hd
      star := fun _ _ _ _ _ => rfl
      same := fun _ _ _ _ _ _ _ _ h => h
      inside := fun _ _ _ _ _ _ _ hv => absurd hv hI
      inj := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => h } hacyc

end Contraction

end TranscendentalSyntax.SourceStellar
