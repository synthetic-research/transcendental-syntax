import Probe.PolycategoryNets

/-!
# Probe (research only, #58 C3): the arrows up to the equality, with the laws as equalities (P7)

Track P, stage P7. For any model of the laws of `Probe/PolycategoryLaws.lean`, the arrows over a
list of entries `Θ` up to the equality are the quotient `Arrows Θ` of `{f // D.Over Θ f}` by
`D.Same` (`cls_eq_iff`: two classes are equal exactly when the arrows are the same).

**The operations.**
- *Renaming* (`renameQ`), along a renaming that moves `Θ` onto `Θ'`; it depends on `Θ` and `Θ'` only
  (`renameQ_eq`).
- *Exchange* (`permQ`), along a permutation of the entries. It keeps the arrow. An equality of lists
  is a permutation, so this is also how an arrow is read over an equal list: `(Γ ++ Δ) ++ Λ` and
  `Γ ++ (Δ ++ Λ)`, or a colour and its double dual. There is no cast.
- *Composition* (`compQ`), from `Arrows ((A, w) :: Γ)` and `Arrows ((dual A, v) :: Δ)` to
  `Arrows (Γ ++ Δ)`, for names that are apart.
- *Identities* (`identQ`), in `Arrows [(dual A, x), (A, y)]`, for `x` and `y` apart.

**The laws, as equalities.**
- Renaming is functorial (`renameQ_id`, `renameQ_renameQ`), exchange too (`permQ_refl`,
  `permQ_permQ`), and they commute (`renameQ_permQ`); composition commutes with exchange of the
  other entries (`compQ_permQ`).
- (A1) `compQ_assoc`, (A2) `compQ_parallel`, (CO) `compQ_comm`, (EQ) `compQ_renameQ`, and the
  independence of the names of the cut entries (`compQ_independent`).
- (U1) `compQ_identQ`, (U2) `identQ_compQ`, (U3) `renameQ_identQ`, and the symmetry of the
  identities, with the dual colour (`permQ_identQ`).
In each, exchanges bring the cut entries first and put the entries of the two sides in one order.

**In the model**: `ArrowsQ`, `AdmissibleArrowsQ`, `DefinableArrowsQ` over a placement. The arrows
of a smaller class inject in those of a larger one (`inclQ_injective`), with renaming, exchange,
composition and identities (`inclQ_renameQ`, `inclQ_permQ`, `inclQ_compQ`, `inclQ_identQ`). So the
definable arrows are a sub-structure of the admissible ones (`definableInclQ_injective`), whose
image is the classes of the wire-shaped arrows (`mem_definableInclQ_iff`). And over the root
placement of `Γ` they are the correct linkings of `⊢ Γ` up to the orientation and order of their
pairs: the map `vehicleQ` is injective and surjective (`vehicleQ_injective`, `vehicleQ_surjective`).

**What this still is not.**
- *Composition is partial*: it is defined when the names of the two cut entries and of all the other
  entries are pairwise apart. In Curien and Obradović (arXiv 1602.07502, Definition 1) it is partial
  too, with a weaker condition (`X \ {x}` and `Y \ {y}` disjoint); in Shulman (arXiv 1806.06082,
  Definition 7.2) it is total.
- *Entries are lists*. Curien and Obradović have a functor on finite sets and bijections: here an
  arrow over a set of entries would be one over any list of them, the lists being identified by
  exchange, and the functor would be renaming with exchange. Shulman has sets `P(; Γ)` for lists of
  objects, with permutations: here that would be the arrows over the root placement of `Γ`, with
  the permutations acting by renaming with exchange. Neither is built
  (`Probe/PolycategoryLists.lean` has what the second needs).

`hMGU` appears where a composite or an interpretation does. **Not claimed:** freeness, coherence
laws, units of the tensor. Scope: abstract, and the localised stellar model of
`Experiments/LocalisedStellar`, unchanged; MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeDerivations (WireShaped)

/-! ## The arrows up to the equality -/

section Quotients

namespace CyclicOperadLaws

variable {Colour Name Arr Ren : Type} {D : CyclicOperadData Colour Name Arr Ren}
  (L : CyclicOperadLaws D)

/-- **The equality of the arrows over a list of entries.** -/
def setoid (Θ : List (Colour × Name)) : Setoid {f : Arr // D.Over Θ f} where
  r f g := D.Same f.1 g.1
  iseqv := ⟨fun f => L.refl f.1, fun h => L.symm h, fun h h' => L.trans h h'⟩

/-- **The arrows over a list of entries, up to the equality.** -/
def Arrows (Θ : List (Colour × Name)) : Type := Quotient (L.setoid Θ)

variable {A B : Colour} {w w' v v' u z x y x' y' : Name}
  {Γ Γ' Δ Δ' Λ Θ Θ' Θ₁ Ξ Ξ' : List (Colour × Name)} {f g : Arr} {ρ σ τ σ₁ σ₂ : Ren}

/-- **The class of an arrow.** -/
def cls (hf : D.Over Θ f) : L.Arrows Θ := Quotient.mk (L.setoid Θ) ⟨f, hf⟩

theorem cls_eq_iff (hf : D.Over Θ f) (hg : D.Over Θ g) : L.cls hf = L.cls hg ↔ D.Same f g :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem cls_eq (hf : D.Over Θ f) (hg : D.Over Θ g) (h : D.Same f g) : L.cls hf = L.cls hg :=
  (L.cls_eq_iff hf hg).mpr h

@[elab_as_elim]
theorem arrows_ind {P : L.Arrows Θ → Prop} (h : ∀ (f : Arr) (hf : D.Over Θ f), P (L.cls hf))
    (a : L.Arrows Θ) : P a := Quotient.ind (fun f => h f.1 f.2) a

/-! ### The operations -/

/-- **Renaming**, along a renaming that moves the entries. -/
def renameQ (h : D.Moves ρ Θ Θ') : L.Arrows Θ → L.Arrows Θ' :=
  Quotient.lift (fun f => L.cls (L.rename_over h f.2)) fun _ _ e =>
    L.cls_eq _ _ (L.rename_congr e)

/-- **Exchange**, along a permutation of the entries. It keeps the arrow. -/
def permQ (p : Θ.Perm Θ') : L.Arrows Θ → L.Arrows Θ' :=
  Quotient.lift (fun f => L.cls (L.exchange p f.2)) fun _ _ e => L.cls_eq _ _ e

/-- **Composition**, along an entry `(A, w)` of the first arrow and an entry `(dual A, v)` of the
second one, for names that are apart. -/
def compQ (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ))) :
    L.Arrows ((A, w) :: Γ) → L.Arrows ((D.dual A, v) :: Δ) → L.Arrows (Γ ++ Δ) :=
  Quotient.lift₂ (fun f g => L.cls (L.comp_over hap f.2 g.2)) fun _ _ _ _ e e' =>
    L.cls_eq _ _ (L.comp_congr e e')

/-! ### Renaming is functorial, and exchange -/

/-- **Identity.** -/
theorem renameQ_id (h : D.Moves ρ Θ Θ) (a : L.Arrows Θ) : L.renameQ h a = a :=
  L.arrows_ind (fun _ hf => L.cls_eq _ _ (L.rename_id h hf)) a

/-- **Composition.** -/
theorem renameQ_renameQ (h : D.Moves ρ Θ Θ₁) (h₁ : D.Moves σ Θ₁ Θ') (h' : D.Moves τ Θ Θ')
    (a : L.Arrows Θ) : L.renameQ h₁ (L.renameQ h a) = L.renameQ h' a :=
  L.arrows_ind (fun _ hf => L.cls_eq _ _ (L.rename_comp h h₁ h' hf)) a

/-- **Renaming depends on the two lists of entries only.** -/
theorem renameQ_eq (h : D.Moves ρ Θ Θ') (h' : D.Moves σ Θ Θ') : L.renameQ h = L.renameQ h' :=
  funext fun a => L.arrows_ind (fun _ hf => L.cls_eq _ _ (L.rename_independent h h' hf)) a

theorem permQ_refl (a : L.Arrows Θ) : L.permQ (List.Perm.refl Θ) a = a :=
  L.arrows_ind (fun _ _ => rfl) a

theorem permQ_permQ (p : Θ.Perm Θ₁) (q : Θ₁.Perm Θ') (a : L.Arrows Θ) :
    L.permQ q (L.permQ p a) = L.permQ (p.trans q) a := L.arrows_ind (fun _ _ => rfl) a

/-- **Exchange and renaming commute.** -/
theorem renameQ_permQ (p : Θ.Perm Ξ) (p' : Θ'.Perm Ξ') (h : D.Moves ρ Θ Θ')
    (h' : D.Moves ρ Ξ Ξ') (a : L.Arrows Θ) :
    L.renameQ h' (L.permQ p a) = L.permQ p' (L.renameQ h a) := L.arrows_ind (fun _ _ => rfl) a

/-- **Exchange and composition commute**: the composition does not see the order of the other
entries. -/
theorem compQ_permQ (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ' ++ Δ'))) (p : Γ.Perm Γ') (q : Δ.Perm Δ')
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.compQ hap' (L.permQ (p.cons _) a) (L.permQ (q.cons _) b) =
      L.permQ (p.append q) (L.compQ hap a b) :=
  L.arrows_ind (fun _ _ => L.arrows_ind (fun _ _ => rfl) b) a

/-! ### The laws of the composition -/

include L in
/-- The entries of the four compositions of (A1). -/
theorem assoc_disjoint
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ)))) :
    D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ ((B, u) :: Δ))) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: ((Γ ++ Δ) ++ Λ)) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: (((D.dual A, v) :: Δ) ++ Λ)) ∧
      D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ (Δ ++ Λ))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h₁ : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (Γ ++ Δ)) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ((List.Sublist.refl _).append
        (List.sublist_append_left _ _)))))
    exact L.disjoint_perm (.cons _ (.cons _ List.perm_middle.symm)) h₁
  · rw [List.append_assoc]
    exact disjoint_of_snd_sublist (.cons _ (.cons _ (List.Sublist.refl _))) hap
  · have h₁ : D.Disjoint ((D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Δ ++ Λ)) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons _ (.cons_cons _ (.cons_cons _ (.cons_cons _ (List.sublist_append_right _ _))))
    exact L.disjoint_perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) h₁
  · refine disjoint_of_snd_sublist ?_ hap
    simp only [List.map_cons]
    exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))

/-- **(A1), sequential associativity**, an equality. The exchanges bring the cut entries first, and
rebracket the list of the entries. -/
theorem compQ_assoc
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ))))
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((D.dual A, v) :: (B, u) :: Δ))
    (c : L.Arrows ((D.dual B, z) :: Λ)) :
    L.permQ (List.Perm.of_eq (List.append_assoc Γ Δ Λ))
        (L.compQ (L.assoc_disjoint hap).2.1
          (L.permQ List.perm_middle (L.compQ (L.assoc_disjoint hap).1 a b)) c) =
      L.compQ (L.assoc_disjoint hap).2.2.2 a
        (L.compQ (L.assoc_disjoint hap).2.2.1 (L.permQ (List.Perm.swap _ _ _) b) c) :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg => L.arrows_ind (fun _ hh =>
    L.cls_eq _ _ (L.assoc hap hf hg hh)) c) b) a

include L in
/-- The entries of the composition read on the other side. -/
theorem comm_disjoint (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ))) :
    D.Disjoint ((D.dual A, v) :: (D.dual (D.dual A), w) :: (Δ ++ Γ)) := by
  refine disjoint_of_snd_sublist ?_ (L.disjoint_perm
    ((List.Perm.swap _ _ _).trans ((List.perm_append_comm.cons _).cons _)) hap)
  simp only [List.map_cons, List.map_append]
  exact List.Sublist.refl _

include L in
/-- A list of entries, with the colour of the first read as a double dual. -/
theorem dual_dual_perm (A : Colour) (w : Name) (Γ : List (Colour × Name)) :
    ((A, w) :: Γ).Perm ((D.dual (D.dual A), w) :: Γ) := by rw [L.dual_dual]

/-- **(CO), commutativity**, an equality: the first arrow is read over the double dual, and the list
of the entries of the composite is exchanged. -/
theorem compQ_comm (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.permQ List.perm_append_comm (L.compQ hap a b) =
      L.compQ (L.comm_disjoint hap) b (L.permQ (L.dual_dual_perm A w Γ) a) :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg => L.cls_eq _ _ (L.comm hap hf hg)) b) a

/-- **(EQ), equivariance**, an equality. -/
theorem compQ_renameQ (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w') :: (D.dual A, v') :: (Γ' ++ Δ')))
    (h₁ : D.Moves σ₁ ((A, w) :: Γ) ((A, w') :: Γ'))
    (h₂ : D.Moves σ₂ ((D.dual A, v) :: Δ) ((D.dual A, v') :: Δ'))
    (h : D.Moves σ (Γ ++ Δ) (Γ' ++ Δ')) (a : L.Arrows ((A, w) :: Γ))
    (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.compQ hap' (L.renameQ h₁ a) (L.renameQ h₂ b) = L.renameQ h (L.compQ hap a b) :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg =>
    L.cls_eq _ _ (L.equivariance hap hap' hf hg h₁ h₂ h)) b) a

/-- **The composition does not depend on the names of the cut entries.** -/
theorem compQ_independent (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ Δ)))
    (hap' : D.Disjoint ((A, w') :: (D.dual A, v') :: (Γ ++ Δ)))
    (h₁ : D.Moves σ₁ ((A, w) :: Γ) ((A, w') :: Γ))
    (h₂ : D.Moves σ₂ ((D.dual A, v) :: Δ) ((D.dual A, v') :: Δ)) (a : L.Arrows ((A, w) :: Γ))
    (b : L.Arrows ((D.dual A, v) :: Δ)) :
    L.compQ hap' (L.renameQ h₁ a) (L.renameQ h₂ b) = L.compQ hap a b :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg =>
    L.cls_eq _ _ (L.comp_independent hap hap' hf hg h₁ h₂)) b) a

include L in
/-- The entries of the four compositions of (A2). -/
theorem parallel_disjoint
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ)))) :
    D.Disjoint ((A, w) :: (D.dual A, v) :: (((B, u) :: Γ) ++ Δ)) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: ((Γ ++ Δ) ++ Λ)) ∧
      D.Disjoint ((B, u) :: (D.dual B, z) :: (((A, w) :: Γ) ++ Λ)) ∧
      D.Disjoint ((A, w) :: (D.dual A, v) :: ((Γ ++ Λ) ++ Δ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine disjoint_of_snd_sublist ?_ hap
    simp only [List.map_cons, List.map_append, List.cons_append]
    exact .cons_cons _ (.cons_cons _ (.cons_cons _ (.cons _ ((List.Sublist.refl _).append
      (List.sublist_append_left _ _)))))
  · rw [List.append_assoc]
    exact disjoint_of_snd_sublist (.cons _ (.cons _ (List.Sublist.refl _))) hap
  · have h₁ : D.Disjoint ((A, w) :: (B, u) :: (D.dual B, z) :: (Γ ++ Λ)) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons _ (.cons_cons _ (.cons_cons _ ((List.Sublist.refl _).append
        (List.sublist_append_right _ _)))))
    exact L.disjoint_perm ((List.Perm.swap _ _ _).trans ((List.Perm.swap _ _ _).cons _)) h₁
  · have h₁ : D.Disjoint ((A, w) :: (D.dual A, v) :: (Γ ++ (Δ ++ Λ))) := by
      refine disjoint_of_snd_sublist ?_ hap
      simp only [List.map_cons, List.map_append]
      exact .cons_cons _ (.cons_cons _ (.cons _ (.cons _ (List.Sublist.refl _))))
    refine L.disjoint_perm (.cons _ (.cons _ ?_)) h₁
    rw [List.append_assoc]
    exact List.perm_append_comm.append_left Γ

/-- The entries of the two sides of (A2), in their orders. -/
theorem parallel_perm (Γ Δ Λ : List (Colour × Name)) :
    ((Γ ++ Δ) ++ Λ).Perm ((Γ ++ Λ) ++ Δ) := by
  rw [List.append_assoc, List.append_assoc]
  exact List.perm_append_comm.append_left Γ

/-- **(A2), parallel associativity**, an equality. -/
theorem compQ_parallel
    (hap : D.Disjoint ((A, w) :: (D.dual A, v) :: (B, u) :: (D.dual B, z) :: (Γ ++ (Δ ++ Λ))))
    (a : L.Arrows ((A, w) :: (B, u) :: Γ)) (b : L.Arrows ((D.dual A, v) :: Δ))
    (c : L.Arrows ((D.dual B, z) :: Λ)) :
    L.permQ (parallel_perm Γ Δ Λ) (L.compQ (L.parallel_disjoint hap).2.1
        (L.compQ (L.parallel_disjoint hap).1 a b) c) =
      L.compQ (L.parallel_disjoint hap).2.2.2
        (L.compQ (L.parallel_disjoint hap).2.2.1 (L.permQ (List.Perm.swap _ _ _) a) c) b :=
  L.arrows_ind (fun _ hf => L.arrows_ind (fun _ hg => L.arrows_ind (fun _ hh =>
    L.cls_eq _ _ (L.parallel hap hf hg hh)) c) b) a

end CyclicOperadLaws

/-! ### The identities -/

namespace CyclicOperadUnitLaws

variable {Colour Name Arr Ren : Type} {D : CyclicOperadData Colour Name Arr Ren}
  {ident : Colour → Name → Name → Arr} (U : CyclicOperadUnitLaws D ident) {A : Colour}
  {w x y x' y' : Name} {Γ : List (Colour × Name)} {ρ : Ren}

/-- **The identity**, at two names that are apart. -/
def identQ (hxy : D.apart x y) : U.Arrows [(D.dual A, x), (A, y)] := U.cls (U.ident_over hxy)

include U in
/-- The entries of the composition of an arrow with an identity. -/
theorem unit_disjoint (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ)) :
    D.Disjoint ((A, w) :: (D.dual A, x) :: (Γ ++ [(A, y)])) :=
  U.disjoint_perm (((List.perm_append_singleton (A, y) Γ).symm.cons _).cons _) hap

/-- The names of the identity are apart. -/
theorem unit_apart (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ)) : D.apart x y :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp hap).2).1 (A, y) List.mem_cons_self

/-- **(U1)**, an equality. -/
theorem compQ_identQ (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ))
    (hρ : D.Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) (a : U.Arrows ((A, w) :: Γ)) :
    U.permQ (List.perm_append_singleton (A, y) Γ)
        (U.compQ (U.unit_disjoint hap) a (U.identQ (unit_apart hap))) =
      U.renameQ hρ a :=
  U.arrows_ind (fun _ hf => U.cls_eq _ _ (U.unit hap hf hρ)) a

include U in
/-- The entries of the composition of an identity with an arrow. -/
theorem unit_left_disjoint (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ)) :
    D.Disjoint ((D.dual A, x) :: (D.dual (D.dual A), w) :: ([(A, y)] ++ Γ)) := by
  refine CyclicOperadLaws.disjoint_of_snd_sublist ?_ (U.disjoint_perm (List.Perm.swap _ _ _) hap)
  exact List.Sublist.refl _

/-- **(U2)**, an equality: the arrow is read over the double dual. -/
theorem identQ_compQ (hap : D.Disjoint ((A, w) :: (D.dual A, x) :: (A, y) :: Γ))
    (hρ : D.Moves ρ ((A, w) :: Γ) ((A, y) :: Γ)) (a : U.Arrows ((A, w) :: Γ)) :
    U.compQ (U.unit_left_disjoint hap) (U.identQ (unit_apart hap))
        (U.permQ (U.dual_dual_perm A w Γ) a) =
      U.renameQ hρ a :=
  U.arrows_ind (fun _ hf => U.cls_eq _ _ (U.unit_left hap hf hρ)) a

/-- **(U3)**, an equality. -/
theorem renameQ_identQ (hxy : D.apart x y) (hxy' : D.apart x' y')
    (h : D.Moves ρ [(D.dual A, x), (A, y)] [(D.dual A, x'), (A, y')]) :
    U.renameQ h (U.identQ hxy) = U.identQ hxy' := U.cls_eq _ _ (U.rename_ident h)

include U in
theorem ident_perm (A : Colour) (x y : Name) :
    [(D.dual A, x), (A, y)].Perm [(D.dual (D.dual A), y), (D.dual A, x)] := by
  rw [U.dual_dual]
  exact List.Perm.swap _ _ _

/-- **The symmetry of the identities**, with the dual colour, an equality. -/
theorem permQ_identQ (hxy : D.apart x y) :
    U.permQ (U.ident_perm A x y) (U.identQ hxy) = U.identQ (A := D.dual A) (U.apart_symm hxy) :=
  U.cls_eq _ _ (U.ident_symm A x y)

end CyclicOperadUnitLaws

end Quotients

/-! ## The arrows of the model -/

section Model

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The arrows of the model over a placement**, up to `PlainSiteEquivalent`. -/
abbrev ArrowsQ (Θ : Placement) : Type := (arrow_laws hMGU).Arrows Θ

/-- **The admissible arrows.** -/
abbrev AdmissibleArrowsQ (Θ : Placement) : Type := (admissible_arrow_laws hMGU).Arrows Θ

/-- **The definable arrows.** -/
abbrev DefinableArrowsQ (Θ : Placement) : Type := (definable_arrow_laws hMGU).Arrows Θ

variable {hMGU} {Over Over' : Placement → RawConstellation signature → Prop}
  (L : CyclicOperadLaws (arrowData hMGU Over)) (L' : CyclicOperadLaws (arrowData hMGU Over'))
  (hs : ∀ {Θ : Placement} {Φ : RawConstellation signature}, Over Θ Φ → Over' Θ Φ)
  {A : Formula} {w v : SequentVertex} {Γ Δ Θ Θ' : Placement} {ρ : SiteRelocation}

/-- **The arrows of a smaller class, in a larger one.** -/
noncomputable def inclQ : L.Arrows Θ → L'.Arrows Θ :=
  Quotient.lift (fun f => L'.cls (hs f.2)) fun _ _ e => L'.cls_eq _ _ e

/-- **It is injective**: the two have the same equality. -/
theorem inclQ_injective {a b : L.Arrows Θ} (h : inclQ L L' hs a = inclQ L L' hs b) : a = b := by
  revert h
  refine L.arrows_ind (fun f hf => ?_) a
  refine L.arrows_ind (fun g hg => ?_) b
  exact fun h => L.cls_eq _ _ ((L'.cls_eq_iff (hs hf) (hs hg)).mp h)

/-- **It commutes with renaming.** -/
theorem inclQ_renameQ (h : (arrowData hMGU Over).Moves ρ Θ Θ')
    (h' : (arrowData hMGU Over').Moves ρ Θ Θ') (a : L.Arrows Θ) :
    inclQ L L' hs (L.renameQ h a) = L'.renameQ h' (inclQ L L' hs a) :=
  L.arrows_ind (fun _ _ => rfl) a

/-- **With exchange.** -/
theorem inclQ_permQ (p : Θ.Perm Θ') (a : L.Arrows Θ) :
    inclQ L L' hs (L.permQ p a) = L'.permQ p (inclQ L L' hs a) := L.arrows_ind (fun _ _ => rfl) a

/-- **With composition.** -/
theorem inclQ_compQ
    (hap : (arrowData hMGU Over).Disjoint ((A, w) :: (A.dual, v) :: (Γ ++ Δ)))
    (a : L.Arrows ((A, w) :: Γ)) (b : L.Arrows ((A.dual, v) :: Δ)) :
    inclQ L L' hs (L.compQ hap a b) = L'.compQ hap (inclQ L L' hs a) (inclQ L L' hs b) :=
  L.arrows_ind (fun _ _ => L.arrows_ind (fun _ _ => rfl) b) a

/-- **With the identities**, when the two classes have them. -/
theorem inclQ_identQ {ident : Formula → SequentVertex → SequentVertex → RawConstellation signature}
    (U : CyclicOperadUnitLaws (arrowData hMGU Over) ident)
    (U' : CyclicOperadUnitLaws (arrowData hMGU Over') ident) {x y : SequentVertex}
    (hxy : MLL.Apart (Below x) (Below y)) :
    inclQ U.toCyclicOperadLaws U'.toCyclicOperadLaws hs (U.identQ (A := A) hxy) =
      U'.identQ (A := A) hxy := rfl

end Model

/-! ## The definable arrows in the admissible ones, and the correct linkings -/

section Definable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Θ : Placement} {Γ : List Formula} {f : RawConstellation signature}

/-- **The definable arrows, in the admissible ones.** -/
noncomputable def definableInclQ : DefinableArrowsQ hMGU Θ → AdmissibleArrowsQ hMGU Θ :=
  inclQ (definable_arrow_laws hMGU).toCyclicOperadLaws
    (admissible_arrow_laws hMGU).toCyclicOperadLaws fun h => h.admissible

/-- **It is injective.** With `inclQ_renameQ`, `inclQ_permQ`, `inclQ_compQ` and `inclQ_identQ` the
definable arrows are a sub-structure of the admissible ones. -/
theorem definableInclQ_injective {a b : DefinableArrowsQ hMGU Θ}
    (h : definableInclQ hMGU a = definableInclQ hMGU b) : a = b :=
  inclQ_injective _ _ _ h

/-- **Its image** is the classes of the wire-shaped arrows. -/
theorem mem_definableInclQ_iff (hf : IsAdmissibleArrow Θ f) :
    (∃ a : DefinableArrowsQ hMGU Θ,
        definableInclQ hMGU a = (admissible_arrow_laws hMGU).cls hf) ↔ WireShaped f := by
  constructor
  · rintro ⟨a, ha⟩
    revert ha
    refine (definable_arrow_laws hMGU).arrows_ind (fun g hg => ?_) a
    intro h
    have e : PlainSiteEquivalent g f :=
      ((admissible_arrow_laws hMGU).cls_eq_iff hg.admissible hf).mp h
    exact (wireShaped_plainSite e).mp hg.wires
  · exact fun hw => ⟨(definable_arrow_laws hMGU).cls ⟨hf, hw⟩, rfl⟩

/-- **Linkings up to the orientation and order of their pairs.** -/
def linkingSetoid (Γ : List Formula) : Setoid {L : Links // IsCorrectLinking Γ L} where
  r L L' := LinkEquiv L.1 L'.1
  iseqv := ⟨fun L => LinkEquiv.refl L.1, fun h => h.symm, fun h h' => h.trans h'⟩

/-- **The correct linkings of `⊢ Γ`, up to the orientation and order of their pairs.** -/
def CorrectLinkings (Γ : List Formula) : Type := Quotient (linkingSetoid Γ)

/-- **The vehicle of a correct linking, as a definable arrow.** -/
noncomputable def vehicleQ : CorrectLinkings Γ → DefinableArrowsQ hMGU (rootPlacement Γ 0) :=
  Quotient.lift (fun L => (definable_arrow_laws hMGU).cls (vehicle_isDefinableArrow hMGU L.2))
    fun L L' h => (definable_arrow_laws hMGU).cls_eq _ _
      ((vehicle_plainSiteEquivalent_iff L.2 L'.2).mpr h)

/-- **It is injective.** -/
theorem vehicleQ_injective {a b : CorrectLinkings Γ} (h : vehicleQ hMGU a = vehicleQ hMGU b) :
    a = b := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep (s := linkingSetoid Γ) a
  obtain ⟨L', rfl⟩ := Quotient.exists_rep (s := linkingSetoid Γ) b
  exact Quotient.sound ((vehicle_plainSiteEquivalent_iff L.2 L'.2).mp
    (((definable_arrow_laws hMGU).cls_eq_iff _ _).mp h))

/-- **And surjective**: the definable arrows over the root placement of `Γ`, up to the equality, are
the correct linkings of `⊢ Γ`, up to the orientation and order of their pairs. -/
theorem vehicleQ_surjective (a : DefinableArrowsQ hMGU (rootPlacement Γ 0)) :
    ∃ b : CorrectLinkings Γ, vehicleQ hMGU b = a := by
  refine (definable_arrow_laws hMGU).arrows_ind (fun g hg => ?_) a
  obtain ⟨L, hL, e⟩ := exists_correctLinking hMGU hg
  exact ⟨Quotient.mk (linkingSetoid Γ) ⟨L, hL⟩, (definable_arrow_laws hMGU).cls_eq _ _
    (PlainSiteEquivalent.of_equivalent e).symm⟩

end Definable

end TranscendentalSyntax.MLL.ProbeMultiplicative
