import TranscendentalSyntax.Execution.Rigidity

/-!
# Finite-domain arrows of interactions

The existing `Interaction.Iso` uses total maps on Nat, whose values outside
the instance ranges are not constrained. Its raw structure equality is not
the equality of arrows we need for a groupoid of accepted presentations.

This first adapter retains only the forward map on valid indices. Existence
of an old isomorphism realising it is a proposition, so choice of extension
and proof data do not distinguish arrows. Inverses and composition use the
existing isomorphism operations; their laws hold on the finite domain.

This is a bridge to the existing library, not yet the independent symmetric
interaction or expansion groupoid. For the graph interpretation restrict to
admissible interactions (see the docstring of `Interaction.Iso`).
-/

namespace TranscendentalSyntax

universe u v

namespace Interaction

variable {ι : Type u}

/-- A finite-domain map realised by an existing interaction isomorphism. -/
structure FiniteIso (δ δ' : Interaction ι) where
  toFun : Fin δ.instances.length → Fin δ'.instances.length
  realises : ∃ e : Iso δ δ', ∀ n : Fin δ.instances.length,
    (toFun n).val = e.toFun n.val

namespace FiniteIso

variable {δ δ' δ'' δ''' : Interaction ι}

/-- Restrict an old isomorphism to its actual instance domain. -/
def ofIso (e : Iso δ δ') : FiniteIso δ δ' where
  toFun n := ⟨e.toFun n.val, e.toFun_lt n.val n.isLt⟩
  realises := ⟨e, fun _ => rfl⟩

/-- Choose a total representative. Equality of arrows does not use this choice. -/
noncomputable def toIso (f : FiniteIso δ δ') : Iso δ δ' :=
  Classical.choose f.realises

theorem toIso_spec (f : FiniteIso δ δ') (n : Fin δ.instances.length) :
    (f.toFun n).val = f.toIso.toFun n.val :=
  Classical.choose_spec f.realises n

/-- Forward finite maps completely determine arrows. -/
theorem eq_of_toFun_eq {f g : FiniteIso δ δ'} (h : f.toFun = g.toFun) :
    f = g := by
  cases f with
  | mk f hf =>
    cases g with
    | mk g hg =>
      cases h
      rfl

theorem ofIso_eq_iff (e e' : Iso δ δ') :
    ofIso e = ofIso e' ↔ ∀ n < δ.instances.length, e.toFun n = e'.toFun n := by
  constructor
  · intro h n hn
    exact congrArg (fun f : FiniteIso δ δ' => (f.toFun ⟨n, hn⟩).val) h
  · intro h
    apply eq_of_toFun_eq
    funext n
    apply Fin.ext
    exact h n.val n.isLt

theorem ofIso_toIso (f : FiniteIso δ δ') : ofIso f.toIso = f := by
  apply eq_of_toFun_eq
  funext n
  apply Fin.ext
  exact (f.toIso_spec n).symm

/-- The new hom type has exactly the old existence relation. -/
theorem nonempty_iff : Nonempty (FiniteIso δ δ') ↔ δ.Isomorphic δ' :=
  ⟨fun ⟨f⟩ => ⟨f.toIso⟩, fun ⟨e⟩ => ⟨ofIso e⟩⟩

def refl (δ : Interaction ι) : FiniteIso δ δ :=
  ofIso (Iso.refl δ)

/-- Composition acts directly on finite forward maps. -/
def trans (f : FiniteIso δ δ') (g : FiniteIso δ' δ'') : FiniteIso δ δ'' where
  toFun n := g.toFun (f.toFun n)
  realises := by
    obtain ⟨e, he⟩ := f.realises
    obtain ⟨e', he'⟩ := g.realises
    refine ⟨e.trans e', fun n => ?_⟩
    change (g.toFun (f.toFun n)).val = e'.toFun (e.toFun n.val)
    rw [he' (f.toFun n), he n]

noncomputable def symm (f : FiniteIso δ δ') : FiniteIso δ' δ :=
  ofIso f.toIso.symm

theorem symm_apply_apply (f : FiniteIso δ δ') (n : Fin δ.instances.length) :
    f.symm.toFun (f.toFun n) = n := by
  apply Fin.ext
  change f.toIso.invFun (f.toFun n).val = n.val
  rw [f.toIso_spec n]
  exact f.toIso.left_inv n.val n.isLt

theorem apply_symm_apply (f : FiniteIso δ δ') (n : Fin δ'.instances.length) :
    f.toFun (f.symm.toFun n) = n := by
  apply Fin.ext
  rw [f.toIso_spec (f.symm.toFun n)]
  exact f.toIso.right_inv n.val n.isLt

theorem refl_trans (f : FiniteIso δ δ') : (refl δ).trans f = f := by
  apply eq_of_toFun_eq
  funext n
  have h : (refl δ).toFun n = n := Fin.ext rfl
  change f.toFun ((refl δ).toFun n) = f.toFun n
  rw [h]

theorem trans_refl (f : FiniteIso δ δ') : f.trans (refl δ') = f := by
  apply eq_of_toFun_eq
  funext n
  apply Fin.ext
  rfl

theorem trans_assoc (f : FiniteIso δ δ') (g : FiniteIso δ' δ'')
    (h : FiniteIso δ'' δ''') : (f.trans g).trans h = f.trans (g.trans h) :=
  eq_of_toFun_eq rfl

theorem trans_symm (f : FiniteIso δ δ') : f.trans f.symm = refl δ := by
  apply eq_of_toFun_eq
  funext n
  apply Fin.ext
  exact congrArg Fin.val (f.symm_apply_apply n)

theorem symm_trans (f : FiniteIso δ δ') : f.symm.trans f = refl δ' := by
  apply eq_of_toFun_eq
  funext n
  apply Fin.ext
  exact congrArg Fin.val (f.apply_symm_apply n)

/-- Agreement at a single valid instance determines the entire arrow from an
admissible interaction. This is the extensional form of fixed-instance rigidity,
and applies to cyclic interactions as well as trees. -/
theorem eq_of_apply_eq {Symbol : Type v} {P : ι → Clause Symbol} {A : Symbol → Prop}
    (hδ : δ.Admissible P A) {f g : FiniteIso δ δ'}
    (n : Fin δ.instances.length) (h : f.toFun n = g.toFun n) : f = g := by
  let e := f.toIso.trans g.toIso.symm
  have hn : e.toFun n.val = n.val := by
    change g.toIso.invFun (f.toIso.toFun n.val) = n.val
    rw [← f.toIso_spec n, h, g.toIso_spec n]
    exact g.toIso.left_inv n.val n.isLt
  have he := Iso.toFun_eq_self_of_fixes hδ e n.isLt hn
  apply eq_of_toFun_eq
  funext m
  apply Fin.ext
  rw [f.toIso_spec m, g.toIso_spec m]
  have hm := he m.val m.isLt
  change g.toIso.invFun (f.toIso.toFun m.val) = m.val at hm
  calc
    f.toIso.toFun m.val = g.toIso.toFun (g.toIso.invFun (f.toIso.toFun m.val)) :=
      (g.toIso.right_inv _ (f.toIso.toFun_lt m.val m.isLt)).symm
    _ = g.toIso.toFun m.val := by rw [hm]

end FiniteIso

end Interaction

end TranscendentalSyntax
