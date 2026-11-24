/-!
# The localised stellar model: records of laws, with no quotient

Records of the laws of a category and of a contravariant involution, for arrows given as a predicate
and compared by a given relation. They are not about the localised stellar model ((V0) in #58, C3):
its instances are in the modules of the model, `admissible_category`
(`LocalisedStellar.AdmissibleCategory`) and `morphism_duality`, `admissible_duality`
(`LocalisedStellar.MorphismDuality`). Like the model, they are in the experiments (role X).

**What it defines.**
- `CategoryLaws Hom Same comp ident`: for objects `Obj` and arrows `Arr`, a notion of arrow from an
  object to another (`Hom A B f`), an equality of arrows (`Same`), a composition through a middle
  object (`comp B f g`, first `f`, then `g`), and identities (`ident B`). `Same` is an equivalence
  relation, which `Hom` and the composition respect; the composite of arrows is an arrow, and the
  identities are arrows; associativity and the two unit laws hold for arrows, up to `Same`.
- `DualityLaws Hom Same comp ident dualObj dualArr`: the laws of a contravariant involution. The map
  of the objects is an involution, and the map of the arrows exchanges the two ends, respects
  `Same`, reverses the composition up to `Same`, sends the identities to the identities up to
  `Same`, and is its own inverse on arrows, as an equality of arrows (`=`).

**What it does not say.** This is an experimental interface for the model's laws: for stating the
laws that the model's modules prove, not a library of generic category theory, and it is not meant
to compete with one. These are laws, not a category in the sense of a type of hom-sets: no quotient
is taken, the composition is a total function whose laws are asked of arrows only, and nothing is
asked beyond the fields (no coherence laws, no monoidal structure, no units of a tensor).
`DualityLaws` does not ask that `ident` be a unit: it applies to a semicategory with chosen
identities as well.

**Changes from the research proofs.** The records are those of the probes
`Probe/AdmissibleCategory.lean` (`CategoryLaws`) and `Probe/MorphismDuality.lean` (`DualityLaws`),
of branch `research/c3-v0-formula-associativity`, unchanged, here in a module of their own, apart
from their instances.

**Not here.** The records of a coloured cyclic operad, of its tensors and cotensors, of arrows over
lists of colours and of the arrows up to the equality, with what follows from them, are in
`LocalisedStellar.CyclicOperadLaws`, the second module of records; those of Shulman's
Definition 7.2, for right-sided sequents, in `LocalisedStellar.StarPolycategoryLaws`, the third.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-- **The laws of a category, with no quotient**: for objects `Obj` and arrows `Arr`, a notion of
arrow from an object to another, an equality of arrows, a composition through a middle object, and
identities. The equality is an equivalence relation that the notion of arrow and the composition
respect, and associativity and the unit laws hold up to it. -/
structure CategoryLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop)
    (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr) : Prop where
  refl : ∀ f, Same f f
  symm : ∀ {f g}, Same f g → Same g f
  trans : ∀ {f g h}, Same f g → Same g h → Same f h
  hom_congr : ∀ {A B f f'}, Same f f' → (Hom A B f ↔ Hom A B f')
  ident_mem : ∀ B, Hom B B (ident B)
  comp_mem : ∀ {A B C f g}, Hom A B f → Hom B C g → Hom A C (comp B f g)
  comp_congr : ∀ {B f f' g g'}, Same f f' → Same g g' → Same (comp B f g) (comp B f' g')
  assoc : ∀ {A B C D f g h}, Hom A B f → Hom B C g → Hom C D h →
    Same (comp C (comp B f g) h) (comp B f (comp C g h))
  comp_ident : ∀ {A B f}, Hom A B f → Same (comp B f (ident B)) f
  ident_comp : ∀ {A B f}, Hom A B f → Same (comp A (ident A) f) f

/-- **The laws of a contravariant involution**, with no quotient: an involution of the objects, and
a map of the arrows that exchanges the two ends, respects the equality, reverses the composition,
sends the identities to the identities, and is its own inverse on the nose. -/
structure DualityLaws {Obj Arr : Type} (Hom : Obj → Obj → Arr → Prop) (Same : Arr → Arr → Prop)
    (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr) (dualObj : Obj → Obj) (dualArr : Arr → Arr) :
    Prop where
  dual_dual : ∀ A, dualObj (dualObj A) = A
  mem : ∀ {A B f}, Hom A B f → Hom (dualObj B) (dualObj A) (dualArr f)
  congr : ∀ {f f'}, Same f f' → Same (dualArr f) (dualArr f')
  reverses_comp : ∀ {A B C f g}, Hom A B f → Hom B C g →
    Same (dualArr (comp B f g)) (comp (dualObj B) (dualArr g) (dualArr f))
  respects_ident : ∀ B, Same (dualArr (ident B)) (ident (dualObj B))
  involutive : ∀ {A B f}, Hom A B f → dualArr (dualArr f) = f

end TranscendentalSyntax.MLL.LocalisedStellar
