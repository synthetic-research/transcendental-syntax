import TranscendentalSyntax.Composition.Hiding.SymmetricTemplates

/-!
# Eligibility under independent label renaming

The alpha closure of the old obligations changes their representation,
not the linkability predicate. This is the first semantic compatibility
lemma for the discrete embedding; it is not yet the embedding of
accepted interactions.
-/

namespace TranscendentalSyntax

universe u v w z

namespace Item

variable {Symbol : Type v}

/-- Renaming does not turn a literal into a term. -/
theorem Alpha.exists_literal {a : Literal Symbol} {x : Item Symbol}
    (h : Alpha (.literal a) x) :
    ∃ b : Literal Symbol, x = .literal b := by
  obtain ⟨r, _, hr, _⟩ := h
  exact ⟨a.rename r, hr.symm⟩

/-- Complementarity is invariant under independent alpha-renaming of the
two labels. It uses separate substitutions on the two arguments. -/
theorem Alpha.complementary {a a' b b' : Literal Symbol}
    (ha : Alpha (.literal a) (.literal a'))
    (hb : Alpha (.literal b) (.literal b'))
    (h : a.Complementary b) : a'.Complementary b' := by
  obtain ⟨_, s, _, hs⟩ := ha
  obtain ⟨_, t, _, ht⟩ := hb
  have hsa : a'.subst (fun x => .var (s x)) = a := Item.literal.inj hs
  have htb : b'.subst (fun x => .var (t x)) = b := Item.literal.inj ht
  apply Literal.Complementary.of_subst
    (σ := fun x => .var (s x)) (τ := fun x => .var (t x))
  rwa [hsa, htb]

theorem Alpha.complementary_iff {a a' b b' : Literal Symbol}
    (ha : Alpha (.literal a) (.literal a'))
    (hb : Alpha (.literal b) (.literal b')) :
    a.Complementary b ↔ a'.Complementary b' :=
  ⟨ha.complementary hb, ha.symm.complementary hb.symm⟩

end Item

namespace Symmetric

namespace Object

variable {C : Type u} {Symbol : Type v}
variable (X : Object.{u, v, w, z} C Symbol)

/-- The completion requirement on a literal label in the symmetric domain. -/
def Linkable (A : Symbol → Prop) (a : Literal Symbol) : Prop :=
  A a.symbol ∧ ∃ b, X.obligation (.literal b) ∧ a.Complementary b

theorem linkable_of_alpha (A : Symbol → Prop) {a a' : Literal Symbol}
    (h : Item.Alpha (.literal a) (.literal a')) :
    X.Linkable A a → X.Linkable A a' := by
  rintro ⟨hA, b, hO, hc⟩
  obtain ⟨r, s, hr, hs⟩ := h
  have he : a.rename r = a' := Item.literal.inj hr
  refine ⟨?_, b, hO, ?_⟩
  · rw [← he]
    exact hA
  · exact (show Item.Alpha (.literal a) (.literal a') from ⟨r, s, hr, hs⟩).complementary
      (Item.Alpha.refl (.literal b)) hc

theorem linkable_alpha_iff (A : Symbol → Prop) {a a' : Literal Symbol}
    (h : Item.Alpha (.literal a) (.literal a')) :
    X.Linkable A a ↔ X.Linkable A a' :=
  ⟨X.linkable_of_alpha A h, X.linkable_of_alpha A h.symm⟩

end Object

variable {C : Type u} {Symbol : Type v}

/-- On literals the unsaturated predicate is exactly the old obligation. -/
theorem ordinaryObligation_literal_iff (X : EnrichedObject C Symbol)
    (a : Literal Symbol) :
    ordinaryObligation X (.literal a) ↔ X.Obligation a := by
  constructor
  · intro h
    rcases h with h | ⟨b, hb, he⟩
    · exact Or.inl h
    · have hab : a = b := Item.literal.inj he
      exact Or.inr (hab.symm ▸ hb)
  · intro h
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨a, h, rfl⟩

/-- Saturating the obligations by independent alpha-renaming preserves
exactly the old linkable literals, including obligations not used as
labels of any current template. -/
theorem ofEnriched_linkable_iff (X : EnrichedObject C Symbol)
    (A : Symbol → Prop) (a : Literal Symbol) :
    (ofEnriched X).Linkable A a ↔ X.Linkable A a := by
  constructor
  · rintro ⟨hA, b, ⟨x, hx, hxb⟩, hab⟩
    obtain ⟨c, rfl⟩ := hxb.symm.exists_literal
    exact ⟨hA, c, (ordinaryObligation_literal_iff X c).mp hx,
      (Item.Alpha.refl (.literal a)).complementary hxb.symm hab⟩
  · rintro ⟨hA, b, hb, hab⟩
    exact ⟨hA, b, ⟨.literal b, (ordinaryObligation_literal_iff X b).mpr hb,
      Item.Alpha.refl (.literal b)⟩, hab⟩

end Symmetric

end TranscendentalSyntax
