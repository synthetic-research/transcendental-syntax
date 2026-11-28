/-!
# The localised stellar model: records of laws, with no quotient

Records of the laws of a category, of a contravariant involution, of a retraction of a semicategory
onto a category, and of a map of a class of arrows to a category, for arrows given as a predicate
and compared by a given relation. They are not about the localised stellar model ((V0) in #58, C3):
its instances are in the modules of the model, `admissible_category`
(`LocalisedStellar.AdmissibleCategory`), `morphism_duality`, `admissible_duality`
(`LocalisedStellar.MorphismDuality`) and `canonical_retraction`, with the maps that use it
(`LocalisedStellar.MorphismRetraction`). Like the model, they are in the experiments (role X).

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
- `RetractionLaws All Hom Same comp ident N`: the laws of a retraction `N` of a semicategory of all
  the arrows (`All`) onto a category of some of them (`Hom`). `Hom` is a part of `All`, which the
  composition respects; `N` sends every arrow of `All` to an arrow of `Hom`, and an arrow of `All`
  is the same as its image exactly when it is an arrow of `Hom`; `N` respects `Same`, the
  composition and the identities, and is idempotent, up to `Same`.
- `MapLaws Class Same comp ident Hom' Same' comp' ident' O F`: the laws of a map `F` of a class of
  arrows (`Class`) to a category given by its `CategoryLaws`, with the map `O` of the objects. The
  class is that of a source with its equality `Same`, composition and identities. `F` respects the
  typing, the equality, the composition and the identities, up to the target's `Same'`; nothing is
  asked of the target but its laws.

**What it does not say.** This is an experimental interface for the model's laws: for stating the
laws that the model's modules prove, not a library of generic category theory, and it is not meant
to compete with one. These are laws, not a category in the sense of a type of hom-sets: no quotient
is taken, the composition is a total function whose laws are asked of arrows only, and nothing is
asked beyond the fields (no coherence laws, no monoidal structure, no units of a tensor).
`DualityLaws` does not ask that `ident` be a unit: it applies to a semicategory with chosen
identities as well.

**Changes from the research proofs.** The records are those of the probes
`Probe/AdmissibleCategory.lean` (`CategoryLaws`), `Probe/MorphismDuality.lean` (`DualityLaws`),
`Probe/CanonicalRetraction.lean` (`RetractionLaws`) and `Probe/RetractionKernel.lean` (`MapLaws`),
of branch `research/c3-v0-formula-associativity`, here in a module of their own, apart from their
instances. `RetractionLaws` is unchanged; `MapLaws` has the source's equality, composition and
identities as arguments, where the probe has the model's.

**Not here.** The records of a coloured cyclic operad, of its tensors and cotensors, of arrows over
lists of colours and of the arrows up to the equality, with what follows from them, are in
`LocalisedStellar.CyclicOperadLaws`, the second module of records; those of Shulman's
Definition 7.2, for right-sided sequents, in `LocalisedStellar.StarPolycategoryLaws`, the third.
Categories with hom-types and their universal properties are in `LocalisedStellar.CarrableTransfer`.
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

/-- **The laws of a retraction** of a semicategory onto a category of some of its arrows, with no
quotient: `N` sends every arrow to an arrow of the category, respects the equality, composition and
the identities, and is the identity exactly on the arrows of the category. -/
structure RetractionLaws {Obj Arr : Type} (All Hom : Obj → Obj → Arr → Prop)
    (Same : Arr → Arr → Prop) (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr)
    (N : Obj → Obj → Arr → Arr) : Prop where
  sub : ∀ {A B f}, Hom A B f → All A B f
  all_comp : ∀ {A B C f g}, All A B f → All B C g → All A C (comp B f g)
  mem : ∀ {A B f}, All A B f → Hom A B (N A B f)
  congr : ∀ {A B f f'}, Same f f' → Same (N A B f) (N A B f')
  fixed_iff : ∀ {A B f}, All A B f → (Same (N A B f) f ↔ Hom A B f)
  idem : ∀ {A B f}, All A B f → Same (N A B (N A B f)) (N A B f)
  respects_comp : ∀ {A B C f g}, All A B f → All B C g →
    Same (N A C (comp B f g)) (comp B (N A B f) (N B C g))
  respects_ident : ∀ B, Same (N B B (ident B)) (ident B)

/-- **The laws of a map of a class of arrows to a category**, with no quotient: a map `O` of the
objects and `F` of the arrows of the class, which respects the typing, the equality of the source
and the composition, and sends the identities of the source to the identities of the target. The
class may be a part of the arrows of the source, whose composition and identities the source gives;
the target is given by its laws (`CategoryLaws`). -/
structure MapLaws {Obj Arr Obj' Arr' : Type} (Class : Obj → Obj → Arr → Prop)
    (Same : Arr → Arr → Prop) (comp : Obj → Arr → Arr → Arr) (ident : Obj → Arr)
    (Hom' : Obj' → Obj' → Arr' → Prop) (Same' : Arr' → Arr' → Prop)
    (comp' : Obj' → Arr' → Arr' → Arr') (ident' : Obj' → Arr') (O : Obj → Obj')
    (F : Obj → Obj → Arr → Arr') : Prop where
  typing : ∀ {A B f}, Class A B f → Hom' (O A) (O B) (F A B f)
  congr : ∀ {A B f f'}, Class A B f → Class A B f' → Same f f' → Same' (F A B f) (F A B f')
  respects_comp : ∀ {A B C f g}, Class A B f → Class B C g →
    Same' (F A C (comp B f g)) (comp' (O B) (F A B f) (F B C g))
  respects_ident : ∀ B, Same' (F B B (ident B)) (ident' (O B))

end TranscendentalSyntax.MLL.LocalisedStellar
