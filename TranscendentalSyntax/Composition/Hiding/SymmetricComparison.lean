import TranscendentalSyntax.Composition.Hiding.SymmetricTemplates

/-!
# Decorated groupoid comparisons

A comparison transports actual arrows, with natural bijections of the
finite port sets. It preserves joint value alpha classes, independent label
alpha classes, and exactly the obligation predicate. Equivalence adds full
faithfulness on the original hom types and essential surjectivity.

Neither the comparison nor its equivalence condition refers to hiding,
expansion, matching, or a quotient of arrows by their port actions.
-/

namespace TranscendentalSyntax

universe u u' u'' v w w' w'' z z' z''

namespace Symmetric

namespace Groupoid

/-- A functor between the underlying groupoids. -/
structure Functor {C : Type u} {D : Type u'}
    (G : Groupoid.{u, w} C) (K : Groupoid.{u', w'} D) where
  obj : C → D
  map : {c d : C} → G.hom c d → K.hom (obj c) (obj d)
  map_id : ∀ c, map (G.id c) = K.id (obj c)
  map_comp : ∀ {c d e} (h : G.hom c d) (k : G.hom d e),
    map (G.comp h k) = K.comp (map h) (map k)

namespace Functor

variable {C : Type u} {D : Type u'} {E : Type u''}
variable {G : Groupoid.{u, w} C} {K : Groupoid.{u', w'} D}
variable {L : Groupoid.{u'', w''} E}

def id (G : Groupoid.{u, w} C) : Functor G G where
  obj c := c
  map h := h
  map_id _ := rfl
  map_comp _ _ := rfl

def comp (f : Functor G K) (g : Functor K L) : Functor G L where
  obj c := g.obj (f.obj c)
  map h := g.map (f.map h)
  map_id c := by rw [f.map_id, g.map_id]
  map_comp h k := by rw [f.map_comp, g.map_comp]

def Faithful (f : Functor G K) : Prop :=
  ∀ c d (h k : G.hom c d), f.map h = f.map k → h = k

def Full (f : Functor G K) : Prop :=
  ∀ c d (k : K.hom (f.obj c) (f.obj d)), ∃ h : G.hom c d, f.map h = k

def EssentiallySurjective (f : Functor G K) : Prop :=
  ∀ d, ∃ c, Nonempty (K.hom (f.obj c) d)

def IsEquivalence (f : Functor G K) : Prop :=
  f.Faithful ∧ f.Full ∧ f.EssentiallySurjective

theorem id_isEquivalence (G : Groupoid.{u, w} C) : (id G).IsEquivalence :=
  ⟨fun _ _ _ _ h => h, fun _ _ k => ⟨k, rfl⟩, fun c => ⟨c, ⟨G.id c⟩⟩⟩

theorem IsEquivalence.comp {f : Functor G K} {g : Functor K L}
    (hf : f.IsEquivalence) (hg : g.IsEquivalence) : (f.comp g).IsEquivalence := by
  refine ⟨?_, ?_, ?_⟩
  · intro c d h k he
    exact hf.1 c d h k (hg.1 _ _ _ _ he)
  · intro c d k
    obtain ⟨j, hj⟩ := hg.2.1 (f.obj c) (f.obj d) k
    obtain ⟨h, hh⟩ := hf.2.1 c d j
    exact ⟨h, (congrArg (fun a => g.map a) hh).trans hj⟩
  · intro e
    obtain ⟨d, ⟨k⟩⟩ := hg.2.2 e
    obtain ⟨c, ⟨h⟩⟩ := hf.2.2 d
    exact ⟨c, ⟨L.comp (g.map h) k⟩⟩

end Functor

end Groupoid

/-- Decorated comparison. Bijections are given as forward port maps with
injectivity and surjectivity, so inverse choices are not identity data. -/
structure Comparison {C : Type u} {D : Type u'} {Symbol : Type v}
    (X : Object.{u, v, w, z} C Symbol)
    (Y : Object.{u', v, w', z'} D Symbol) where
  functor : Groupoid.Functor X.groupoid Y.groupoid
  port : (c : C) → X.port c → Y.port (functor.obj c)
  port_injective : ∀ c p q, port c p = port c q → p = q
  port_surjective : ∀ c q, ∃ p, port c p = q
  naturality : ∀ {c d} (h : X.groupoid.hom c d) p,
    port d (X.portMap h p) = Y.portMap (functor.map h) (port c p)
  value_alpha : ∀ c,
    PortTuple.Alpha (fun p => some (X.item c p).value)
      (fun p => some (Y.item (functor.obj c) (port c p)).value)
  label_alpha : ∀ c p,
    Item.Alpha (X.item c p).label (Y.item (functor.obj c) (port c p)).label
  obligation_iff : ∀ a, X.obligation a ↔ Y.obligation a

namespace Comparison

variable {C : Type u} {D : Type u'} {E : Type u''} {Symbol : Type v}
variable {X : Object.{u, v, w, z} C Symbol}
variable {Y : Object.{u', v, w', z'} D Symbol}
variable {Z : Object.{u'', v, w'', z''} E Symbol}

def IsEquivalence (f : Comparison X Y) : Prop := f.functor.IsEquivalence

def id (X : Object.{u, v, w, z} C Symbol) : Comparison X X where
  functor := Groupoid.Functor.id X.groupoid
  port _ p := p
  port_injective _ _ _ h := h
  port_surjective _ q := ⟨q, rfl⟩
  naturality _ _ := rfl
  value_alpha _ := PortTuple.Alpha.refl _
  label_alpha _ _ := Item.Alpha.refl _
  obligation_iff _ := Iff.rfl

def comp (f : Comparison X Y) (g : Comparison Y Z) : Comparison X Z where
  functor := f.functor.comp g.functor
  port c p := g.port (f.functor.obj c) (f.port c p)
  port_injective c p q h := f.port_injective c p q (g.port_injective _ _ _ h)
  port_surjective c q := by
    obtain ⟨p, hp⟩ := g.port_surjective (f.functor.obj c) q
    obtain ⟨r, hr⟩ := f.port_surjective c p
    exact ⟨r, (congrArg (g.port (f.functor.obj c)) hr).trans hp⟩
  naturality h p := by
    rw [f.naturality, g.naturality]
    rfl
  value_alpha c := (f.value_alpha c).trans
    ((g.value_alpha (f.functor.obj c)).reindex (f.port c))
  label_alpha c p := (f.label_alpha c p).trans (g.label_alpha _ _)
  obligation_iff a := (f.obligation_iff a).trans (g.obligation_iff a)

theorem id_isEquivalence (X : Object.{u, v, w, z} C Symbol) :
    (id X).IsEquivalence := Groupoid.Functor.id_isEquivalence X.groupoid

theorem IsEquivalence.comp {f : Comparison X Y} {g : Comparison Y Z}
    (hf : f.IsEquivalence) (hg : g.IsEquivalence) : (f.comp g).IsEquivalence :=
  Groupoid.Functor.IsEquivalence.comp hf hg

end Comparison

end Symmetric

end TranscendentalSyntax
