import Probe.PolycategoryStar
import Probe.ResidualKernelArrows
import Probe.ResidualRepresentable

/-!
# Probe (research only, #58 C3): all arrows up to `~N`, a `∗`-polycategory with units (P10)

Track P, stage P10. P8 (`Probe/PolycategoryStar.lean`) made the classes of arrows over the root
placements into Shulman's `X`-ary `∗`-polycategory for `X = {0} × N`, Definition 7.2 of
arXiv 1806.06082 as transcribed in `Probe/PolycategoryStarDef.lean`: all arrows without the
identities (`arrows_rightStar`), the admissible arrows with them
(`admissibleArrows_rightStarUnits`). Here P8's hom-sets of all arrows are divided further by
`~N` (`KerNorm`, track A), the kernel of the normalisation `N` of track B, and the result is
compared with the admissible arrows. Every result below is [Lean] unless labelled otherwise.

**Target 1: all arrows up to `~N` satisfy Definition 7.2 with the identities.**
- `HomN Γ` is P8's `Hom (isArrow_closed hMGU) Γ`, that is P7's `Arrows` over the root placement
  of `Γ`, divided by `KerRel`, which is `~N` on representatives. The operations are P8's, passed
  to the classes: the action `homActN`, well defined by `kerNorm_act` (`N` commutes with P8's
  naming, `norm_named`, from `norm_relocate`); the composition `homCompN`, the wired cut after
  naming, well defined by `kerNorm_compRep` (from `kerNorm_wiredCut`); the identity `homIdentN`,
  the canonical identity `etaWires A` at the roots `0` and `1`.
- `kernelArrows_rightStar`: the axioms without the identities, transferred from P8's
  `arrows_rightStar` along the quotient map (`RightStarPolycategory.of_surjective`).
- `kernelArrows_rightStarUnits`: with the identities. For P8 the unit law holds for an arrow
  exactly at its admissible entries (`comp_identity_iff`); up to `~N` it holds for all arrows, by
  track A's `kerNorm_unit` (`kerNorm_unit_moved`, `kerNorm_compRep_unit_left`,
  `kerNorm_compRep_unit_right`). Shulman's unit axioms as he states them:
  `kernelArrows_unit_left_last`, `kernelArrows_unit_right_first`.

**Target 2: `N` is an isomorphism onto the admissible arrows** (`kernelIso`).
- The map sends the class of `f` up to `~N` to the class of `N f` up to the equality
  (`kernelToAdmissible`); `N f` is admissible (`norm_isAdmissibleArrow`), and the map is well
  defined because `~N` is the kernel of `N`. The inverse sends the class of an admissible arrow to
  its class up to `~N` (`admissibleToKernel`).
- They are inverse: every arrow is `~N` to its normal form (`norm_idem`), and on an admissible
  arrow `N` is the identity up to presentation (`norm_equivalent`). So on admissible arrows `~N`
  is the equality (`admissibleToKernel_eq_iff`; track A's `kerNorm_iff_of_admissible` is the same
  fact on representatives).
- The map commutes with the action (`norm_act`, from `norm_perm` and `norm_named`), with the
  composition (`norm_comp`, from `norm_wiredCut` through `norm_compRep`) and with the identities
  (`norm_equivalent`).
- *What is preserved, exactly* (`StarIsoUnits`). Both sides have the same objects, the formulas,
  and the same duality, `Formula.dual`; the map on objects is the identity. On each list `Γ`,
  `[]` included, the map is a bijection from `HomN Γ` to `Hom (isAdmissibleArrow_closed hMGU) Γ`,
  given with its inverse, and it commutes with the action of every `ListIso`, with the
  composition `∘^r_A` at every `A, Ψ₁, Ψ₂, Δ₁, Δ₂`, and with the identities. The inverse commutes
  with them too (`StarIsoUnits.inv_act`, `inv_comp`, `inv_ident`).
- *Duality.* Shulman's involution `(−)•` acts on objects only; here it is `Formula.dual` on both
  sides, and the map on objects is the identity. For `X = {0} × N` the dual of a morphism is the
  same polyarrow under the action [hand, reading of Shulman's §7]. So preserving the action covers
  it.
- *The `(0, 0)`-ary hom-set* is covered by the same map, at `Γ = []`. Over the empty placement
  `N` is the identity (`norm_nil`, by definition), every arrow is admissible
  (`isAdmissibleArrow_nil`), `~N` is the equality (`kerNorm_nil`, `clsN_nil_eq_iff`), and the map
  and its inverse keep each representative (`kernelIso_nil`, `kernelIso_nil_inv`).
- *Representability.* The chosen tensor of `C` and `D` at the roots, the wires of `C ⊗ D` over
  `C ⊗ D, C^⊥, D^⊥`, is a tensor for the admissible arrows up to the equality
  (`rootTensor_isTensor`, from `tensorArrow_isTensor`) and for all arrows up to `~N`
  (`rootTensor_isTensorN`, by `isTensorN_of_isTensor`). The map sends its class to its class
  (`kernelIso_tensor`, `kernelIso_tensor_inv`), and composing with it corresponds on the two
  sides (`kernelIso_comp_tensor`). The same for the chosen cotensor, the wires of `C ⅋ D` over
  `(C ⅋ D)^⊥, C, D` (`rootCotensor_isCotensor`, `rootCotensor_isCotensorN`, `kernelIso_cotensor`,
  `kernelIso_cotensor_inv`, `kernelIso_comp_cotensor`). The universal properties are P7's, on
  arrows over any apart placements (`IsTensor`, `IsTensorN`); they are not restated on the
  hom-sets here.

**What this does not claim.**
- *Nothing about the `(0, 0)`-ary hom-set beyond P8*, apart from the three facts above about `N`,
  admissibility and the map there. What `Hom K []` is in the model is still not studied.
- *Nothing about Theorem 7.9*: the passage from `X = {0} × N` to `N × N`, to Hyland's
  `∗`-polycategories, is not built, here or in P8.
- Not claimed: coherence laws, freeness, units of the tensor, that an admissible arrow comes from
  a derivation. The transcription's own differences are P8's. `hMGU` appears wherever a composite
  or `N` does. Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged;
  MLL without units.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.CutWiring (etaWires)
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent Moves)
open ProbeFrozenCut (wiredCut exists_moves comp_congr)
open ProbeNormalisation (norm norm_congr norm_perm norm_relocate norm_wiredCut norm_isArrow
  norm_isAdmissibleArrow norm_equivalent norm_idem cutIdentity_isArrow)
open ProbeResidual (KerNorm kerNorm_of_same kerNorm_wiredCut kerNorm_unit kerNorm_perm IsTensorN
  IsCotensorN isTensorN_of_isTensor isCotensorN_of_isCotensor)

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

theorem invFun_injective {Γ : List α} : Function.Injective (F.invFun (Γ := Γ)) := fun a b h => by
  rw [← F.right_inv a, ← F.right_inv b, h]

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

/-! ## `N` and the operations of P8 -/

section Naming

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Γ Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula} {Q : List (Formula × Nat)}
  {f f' g g' : RawConstellation signature}

/-- **`N` commutes with naming**, up to the sites of plain rays: a naming is a relocation of the
roots. -/
theorem norm_named (hf : IsArrow (rootsAt Γ.zipIdx) f) (hQ : Q.map Prod.fst = Γ)
    (hn : (Q.map Prod.snd).Nodup) :
    PlainSiteEquivalent (norm hMGU (rootsAt Q) (named Q f))
      (named Q (norm hMGU (rootsAt Γ.zipIdx) f)) :=
  norm_relocate hMGU hf (named_moves' hQ hn)

/-- **`~N` passes through a naming.** -/
theorem kerNorm_named (hf : IsArrow (rootsAt Γ.zipIdx) f) (hf' : IsArrow (rootsAt Γ.zipIdx) f')
    (hQ : Q.map Prod.fst = Γ) (hn : (Q.map Prod.snd).Nodup)
    (e : KerNorm hMGU (rootsAt Γ.zipIdx) f f') :
    KerNorm hMGU (rootsAt Q) (named Q f) (named Q f') :=
  (norm_named hMGU hf hQ hn).trans ((e.relocate _).trans (norm_named hMGU hf' hQ hn).symm)

/-- **`~N` over the root placement of a list and over a permutation of it.** -/
theorem kerNorm_rootPlacement {Θ : Placement} (p : Θ.Perm (rootPlacement Γ 0))
    (hf : IsArrow Θ f) (hf' : IsArrow Θ f') (e : KerNorm hMGU Θ f f') :
    KerNorm hMGU (rootPlacement Γ 0) f f' :=
  kerNorm_perm hMGU p hf hf' e

/-- **The placement of a composite, as the cut leaves it**, is its root placement. -/
theorem compRep_placement (Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula) :
    rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) ++
      rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
        Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length)) =
      rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0 := by
  rw [rootPlacement_eq_rootsAt, zipIdx_four, ← rootsAt_append]
  simp only [List.append_assoc]

/-- **The operands of a composite, named and with their cut entries first.** -/
theorem compRep_operands (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    IsArrow ((A, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂, []) : SequentVertex)) ::
        rootsAt (Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length)) (named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) f) ∧
      IsArrow ((A.dual, ((cutIdx Δ₁ Δ₂ Ψ₁ Ψ₂ + 1, []) : SequentVertex)) ::
        rootsAt (Ψ₁.zipIdx (Δ₁.length + Δ₂.length) ++
          Ψ₂.zipIdx (Δ₁.length + Δ₂.length + Ψ₁.length))) (named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) g) :=
  ⟨(hf.naming (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂)).perm
      (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂),
    (hg.naming (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂)).perm
      (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)⟩

/-- **`~N` is a congruence for the composition of P8.** -/
theorem kerNorm_compRep (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hg' : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g')
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)
    (hf' : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f')
    (eg : KerNorm hMGU (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g g')
    (ef : KerNorm hMGU (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f f') :
    KerNorm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0) (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f)
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g' f') := by
  obtain ⟨hF, hG⟩ := compRep_operands hg hf
  obtain ⟨hF', hG'⟩ := compRep_operands hg' hf'
  have eF := kerNorm_perm hMGU (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (hf.naming (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (hf'.naming (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (kerNorm_named hMGU hf hf' (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) ef)
  have eG := kerNorm_perm hMGU (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    (hg.naming (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (hg'.naming (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
    (kerNorm_named hMGU hg hg' (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂) eg)
  have h := kerNorm_wiredCut hMGU (compRep_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) hF hF' hG hG' eF eG
  rw [compRep_placement] at h
  exact h

/-- **`N` commutes with the composition of P8**, up to the sites of plain rays. -/
theorem norm_compRep (hg : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
    (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    PlainSiteEquivalent (norm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0)
        (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f))
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ (norm hMGU (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g)
        (norm hMGU (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f)) := by
  obtain ⟨hF, hG⟩ := compRep_operands hg hf
  have h := norm_wiredCut hMGU (compRep_apart A Ψ₁ Ψ₂ Δ₁ Δ₂) hF hG
  rw [compRep_placement] at h
  refine h.trans (comp_congr hMGU ?_ ?_)
  · exact (norm_perm hMGU (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂).symm hF).trans
      (norm_named hMGU hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  · exact (norm_perm hMGU (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂).symm hG).trans
      (norm_named hMGU hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))

end Naming

/-! ## The unit laws for all arrows, up to `~N` -/

section Units

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The canonical identity is a unit up to `~N`, with the entry moved to the identity's far
end**: the form of `kerNorm_unit` that the unit laws of P8 use. -/
theorem kerNorm_unit_moved {C : Formula} {w x y : SequentVertex} {Γ : Placement}
    {F : RawConstellation signature} {σ : SiteRelocation} (hF : IsArrow ((C, w) :: Γ) F)
    (hap : PlacedApart ((C, w) :: (C, x) :: (C, y) :: Γ))
    (hσ : Moves σ ((C, w) :: Γ) ((C, y) :: Γ)) :
    KerNorm hMGU ((C, y) :: Γ) (wiredCut hMGU C w x F (etaWires C.dual x y)) (σ.relocate F) := by
  have hZ : IsArrow ((C, y) :: Γ) (wiredCut hMGU C w x F (etaWires C.dual x y)) :=
    (cutIdentity_isArrow hMGU hap hF).perm (List.perm_append_singleton _ _)
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := (C, y) :: Γ) (Θ' := (C, w) :: Γ) rfl hZ.apart hF.apart
  have e₁ := kerNorm_unit hMGU (List.Perm.refl _) hF hap hρ
  have e₂ : KerNorm hMGU ((C, y) :: Γ)
      (σ.relocate (ρ.relocate (wiredCut hMGU C w x F (etaWires C.dual x y)))) (σ.relocate F) :=
    (norm_relocate hMGU (hZ.relocate hρ) hσ).trans
      ((e₁.relocate _).trans (norm_relocate hMGU hF hσ).symm)
  obtain ⟨τ, hτ⟩ := exists_moves (Θ := (C, y) :: Γ) (Θ' := (C, y) :: Γ) rfl hZ.apart hZ.apart
  rw [hZ.relocate_relocate hρ hσ hτ, hZ.relocate_self hτ] at e₂
  exact e₂

variable {A : Formula} {Δ₁ Δ₂ Ψ₁ Ψ₂ : List Formula} {f : RawConstellation signature}

/-- **The left unit law of P8, for all arrows, up to `~N`.** -/
theorem kerNorm_compRep_unit_left (hf : IsArrow (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f) :
    KerNorm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ [A] ++ []) 0)
      (compRep hMGU A [A] [] Δ₁ Δ₂ (etaWires A (0, []) (1, [])) f)
      (named (ListIso.unitLeft Δ₁ Δ₂ A).pos f) := by
  have hR : rightNames A [A] [] Δ₁ Δ₂ =
      [(A, Δ₁.length + Δ₂.length), (A.dual, cutIdx Δ₁ Δ₂ [A] [] + 1)] := by
    simp [rightNames]
  have hpos : (ListIso.unitLeft Δ₁ Δ₂ A).pos =
      Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length := by
    simp [ListIso.unitLeft, ListIso.cast, ListIso.swap]
  have eη : etaWires A ((Δ₁.length + Δ₂.length, []) : SequentVertex)
      (cutIdx Δ₁ Δ₂ [A] [] + 1, []) =
      etaWires A.dual (cutIdx Δ₁ Δ₂ [A] [] + 1, []) (Δ₁.length + Δ₂.length, []) := by
    rw [ProbeMultiplicative.etaWires_dual, Formula.dual_dual]
  have hab : Δ₁.length + Δ₂.length ≠ cutIdx Δ₁ Δ₂ [A] [] + 1 := by
    unfold cutIdx
    simp only [List.length_cons, List.length_nil]
    omega
  rw [compRep_eq, hR, named_etaWires hab, eη, hpos]
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := rootsAt (leftNames A [A] [] Δ₁ Δ₂))
    (Θ' := rootsAt (Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length))
    (by simp [map_fst_rootsAt, leftNames]) (rootsAt_apart (leftNames_nodup A [A] [] Δ₁ Δ₂))
    (rootsAt_apart (by idx_nodup))
  have hnQ : ((Δ₁.zipIdx ++ (A, Δ₁.length + Δ₂.length) :: Δ₂.zipIdx Δ₁.length).map
      Prod.snd).Nodup := by idx_nodup
  rw [← relocate_named hf (map_fst_leftNames A [A] [] Δ₁ Δ₂) (by simp)
    (leftNames_nodup A [A] [] Δ₁ Δ₂) hnQ hρ]
  have hρ' := moves_cut_front (by
    rw [leftNames, rootsAt_append, rootsAt_cons] at hρ
    rw [rootsAt_append, rootsAt_cons] at hρ
    exact hρ) (by simp [rootsAt])
  rw [← rootsAt_append] at hρ'
  have hF := (hf.naming (map_fst_leftNames A [A] [] Δ₁ Δ₂) (leftNames_nodup A [A] [] Δ₁ Δ₂)).perm
    (rootsAt_leftNames_perm A [A] [] Δ₁ Δ₂)
  have hap := rootsAt_apart_cut₃ (A := A) (B := A) (C := A) (a := cutIdx Δ₁ Δ₂ [A] [])
    (b := cutIdx Δ₁ Δ₂ [A] [] + 1) (c := Δ₁.length + Δ₂.length)
    (X := Δ₁.zipIdx ++ Δ₂.zipIdx Δ₁.length) (by idx_nodup)
  have e := kerNorm_unit_moved hMGU hF hap hρ'
  have hZ := (cutIdentity_isArrow hMGU hap hF).perm (List.perm_append_singleton _ _)
  refine kerNorm_perm hMGU ?_ hZ (hF.relocate hρ') e
  rw [rootPlacement_eq_rootsAt]
  simp only [List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, List.length_append,
    rootsAt_append, rootsAt_cons, Nat.zero_add, List.append_nil]
  exact (List.perm_append_singleton _ _).symm.trans (List.Perm.of_eq (by simp [rootsAt]))

/-- **The right unit law of P8, for all arrows, up to `~N`**: the identity on the left of the cut,
exchanged by (CO). -/
theorem kerNorm_compRep_unit_right (hf : IsArrow (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) f) :
    KerNorm hMGU (rootPlacement ([] ++ [A.dual] ++ Ψ₁ ++ Ψ₂) 0)
      (compRep hMGU A Ψ₁ Ψ₂ [] [A.dual] f (etaWires A (0, []) (1, [])))
      (named (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos f) := by
  have hL : leftNames A Ψ₁ Ψ₂ [] [A.dual] = [(A, cutIdx [] [A.dual] Ψ₁ Ψ₂), (A.dual, 0)] := by
    simp [leftNames]
  have hpos : (ListIso.unitRight Ψ₁ Ψ₂ A.dual).pos =
      Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
        Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length) := by
    simp [ListIso.unitRight, ListIso.cast, ListIso.swap]
  have hab : cutIdx [] [A.dual] Ψ₁ Ψ₂ ≠ 0 := by
    unfold cutIdx
    simp only [List.length_cons, List.length_nil]
    omega
  rw [compRep_eq, hL, named_etaWires hab, hpos]
  have hR : rightNames A Ψ₁ Ψ₂ [] [A.dual] =
      Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++
        (A.dual, cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1) ::
          Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length) := rfl
  obtain ⟨ρ, hρ⟩ := exists_moves (Θ := rootsAt (rightNames A Ψ₁ Ψ₂ [] [A.dual]))
    (Θ' := rootsAt (Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
        Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length)))
    (by simp [map_fst_rootsAt, rightNames]) (rootsAt_apart (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual]))
    (rootsAt_apart (by idx_nodup))
  have hnQ : ((Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++ (A.dual, 0) ::
      Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length)).map
        Prod.snd).Nodup := by idx_nodup
  rw [← relocate_named hf (map_fst_rightNames A Ψ₁ Ψ₂ [] [A.dual]) (by simp)
    (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual]) hnQ hρ]
  have hρ' := moves_cut_front (by
    rw [hR, rootsAt_append, rootsAt_cons] at hρ
    rw [rootsAt_append, rootsAt_cons] at hρ
    exact hρ) (by simp [rootsAt])
  rw [← rootsAt_append] at hρ'
  have hF := (hf.naming (map_fst_rightNames A Ψ₁ Ψ₂ [] [A.dual])
    (rightNames_nodup A Ψ₁ Ψ₂ [] [A.dual])).perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ [] [A.dual])
  have hap := rootsAt_apart_cut₃ (A := A.dual) (B := A.dual) (C := A.dual)
    (a := cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1) (b := cutIdx [] [A.dual] Ψ₁ Ψ₂) (c := 0)
    (X := Ψ₁.zipIdx (([] : List Formula).length + [A.dual].length) ++
      Ψ₂.zipIdx (([] : List Formula).length + [A.dual].length + Ψ₁.length)) (by idx_nodup)
  have e := kerNorm_unit_moved hMGU hF hap hρ'
  rw [Formula.dual_dual] at e
  -- the identity on the left, exchanged
  have hE : IsArrow ((A, ((cutIdx [] [A.dual] Ψ₁ Ψ₂, []) : SequentVertex)) ::
      [(A.dual, ((0, []) : SequentVertex))])
      (etaWires A (cutIdx [] [A.dual] Ψ₁ Ψ₂, []) (0, [])) := by
    have h := (etaWires_isAdmissibleArrow A.dual
      (hap.tail.head (A.dual, ((0, []) : SequentVertex)) List.mem_cons_self)).arrow
    rw [Formula.dual_dual] at h
    exact h
  have hc := ProbeMultiplicative.comp_comm hMGU (A := A)
    (w := ((cutIdx [] [A.dual] Ψ₁ Ψ₂, []) : SequentVertex))
    (v := ((cutIdx [] [A.dual] Ψ₁ Ψ₂ + 1, []) : SequentVertex))
    (ProbeFrozenCut.placedApart_of_snd_perm hap (by
      simp only [List.map_cons, List.map_append, List.map_nil]
      exact List.Perm.swap _ _ _)) hE hF
  have hZ := (cutIdentity_isArrow hMGU hap hF).perm (List.perm_append_singleton _ _)
  rw [Formula.dual_dual] at hZ
  refine kerNorm_perm hMGU ?_ ?_ (hF.relocate hρ')
    ((kerNorm_of_same hMGU (PlainSiteEquivalent.of_equivalent hc)).trans e)
  · rw [rootPlacement_eq_rootsAt]
    simp only [List.zipIdx_append, List.zipIdx_cons, List.zipIdx_nil, List.length_append,
      List.length_cons, List.length_nil, rootsAt_append, rootsAt_cons, Nat.zero_add,
      List.nil_append]
    exact List.Perm.of_eq (by simp [rootsAt])
  · exact (IsArrow.congr (PlainSiteEquivalent.of_equivalent hc)).mpr hZ

end Units

/-! ## All arrows up to `~N`: P8's hom-sets of all arrows, divided by `~N` -/

section KernelHom

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula} {f g : RawConstellation signature}

/-- **`~N` on P8's classes of all arrows over the root placement of `Γ`.** It does not depend on
the representatives, since it contains the equality (`kerNorm_of_same`). -/
def KerRel (Γ : List Formula) :
    Hom (isArrow_closed hMGU) Γ → Hom (isArrow_closed hMGU) Γ → Prop :=
  Quotient.lift₂ (fun f g => KerNorm hMGU (rootPlacement Γ 0) f.1 g.1) fun _ _ _ _ e₁ e₂ =>
    propext ⟨fun h => ((kerNorm_of_same hMGU (Θ := rootPlacement Γ 0) e₁).symm.trans h).trans
        (kerNorm_of_same hMGU e₂),
      fun h => ((kerNorm_of_same hMGU (Θ := rootPlacement Γ 0) e₁).trans h).trans
        (kerNorm_of_same hMGU e₂).symm⟩

theorem kerRel_equivalence (Γ : List Formula) : Equivalence (KerRel hMGU Γ) where
  refl a := Quotient.inductionOn a fun _ => PlainSiteEquivalent.refl _
  symm {a b} := Quotient.inductionOn₂ a b fun _ _ h => PlainSiteEquivalent.symm h
  trans {a b c} := Quotient.inductionOn₃ a b c fun _ _ _ h h' => PlainSiteEquivalent.trans h h'

/-- **The setoid of `~N`**, on P8's hom-set of all arrows. -/
def kerSetoid (Γ : List Formula) : Setoid (Hom (isArrow_closed hMGU) Γ) :=
  ⟨KerRel hMGU Γ, kerRel_equivalence hMGU Γ⟩

/-- **All arrows over the root placement of `Γ`, up to `~N`**: P8's `Hom` of all arrows, divided
by `~N`. -/
def HomN (Γ : List Formula) : Type := Quotient (kerSetoid hMGU Γ)

/-- **The class up to `~N` of a class up to the equality.** -/
def clsN (a : Hom (isArrow_closed hMGU) Γ) : HomN hMGU Γ := Quotient.mk (kerSetoid hMGU Γ) a

theorem clsN_eq_iff {a b : Hom (isArrow_closed hMGU) Γ} :
    clsN hMGU a = clsN hMGU b ↔ KerRel hMGU Γ a b :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

/-- **Two arrows have the same class up to `~N` exactly when they are related by `~N`.** -/
theorem clsN_cls_eq_iff (hf : IsArrow (rootPlacement Γ 0) f) (hg : IsArrow (rootPlacement Γ 0) g) :
    clsN hMGU ((isArrow_closed hMGU).laws.cls hf) = clsN hMGU ((isArrow_closed hMGU).laws.cls hg) ↔
      KerNorm hMGU (rootPlacement Γ 0) f g :=
  clsN_eq_iff hMGU

@[elab_as_elim]
theorem homN_ind {P : HomN hMGU Γ → Prop}
    (h : ∀ f (hf : IsArrow (rootPlacement Γ 0) f),
      P (clsN hMGU ((isArrow_closed hMGU).laws.cls hf)))
    (a : HomN hMGU Γ) : P a :=
  Quotient.ind (fun b => (isArrow_closed hMGU).laws.arrows_ind
    (P := fun b => P (clsN hMGU b)) h b) a

/-- **`~N` is a congruence for P8's action**, on representatives: a naming is a relocation, which
`N` commutes with (`kerNorm_named`). -/
theorem kerNorm_act (σ : ListIso Γ Γ') (hf : IsArrow (rootPlacement Γ 0) f)
    (hg : IsArrow (rootPlacement Γ 0) g) (e : KerNorm hMGU (rootPlacement Γ 0) f g) :
    KerNorm hMGU (rootPlacement Γ' 0) (named σ.pos f) (named σ.pos g) := by
  simp only [rootPlacement_eq_rootsAt] at hf hg e ⊢
  exact kerNorm_perm hMGU (σ.perm.map _) (hf.naming σ.fst σ.nodup) (hg.naming σ.fst σ.nodup)
    (kerNorm_named hMGU hf hg σ.fst σ.nodup e)

theorem kerRel_homAct (σ : ListIso Γ Γ') {a b : Hom (isArrow_closed hMGU) Γ}
    (e : KerRel hMGU Γ a b) :
    KerRel hMGU Γ' (homAct (isArrow_closed hMGU) σ a) (homAct (isArrow_closed hMGU) σ b) := by
  revert e
  refine (isArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (isArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  exact kerNorm_act hMGU σ hf hg

/-- **`~N` is a congruence for P8's composition** (`kerNorm_compRep`). -/
theorem kerRel_homComp (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    {b b' : Hom (isArrow_closed hMGU) (Ψ₁ ++ A.dual :: Ψ₂)}
    {a a' : Hom (isArrow_closed hMGU) (Δ₁ ++ A :: Δ₂)}
    (eb : KerRel hMGU _ b b') (ea : KerRel hMGU _ a a') :
    KerRel hMGU _ (homComp (isArrow_closed hMGU) A b a)
      (homComp (isArrow_closed hMGU) A b' a') := by
  revert eb ea
  refine (isArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  refine (isArrow_closed hMGU).laws.arrows_ind (fun g' hg' => ?_) b'
  refine (isArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (isArrow_closed hMGU).laws.arrows_ind (fun f' hf' => ?_) a'
  intro eg ef
  have eg' : KerNorm hMGU (rootsAt (Ψ₁ ++ A.dual :: Ψ₂).zipIdx) g g' := by
    rw [← rootPlacement_eq_rootsAt]
    exact eg
  have ef' : KerNorm hMGU (rootsAt (Δ₁ ++ A :: Δ₂).zipIdx) f f' := by
    rw [← rootPlacement_eq_rootsAt]
    exact ef
  exact kerNorm_compRep hMGU ((isArrow_closed hMGU).isArrow hg)
    ((isArrow_closed hMGU).isArrow hg') ((isArrow_closed hMGU).isArrow hf)
    ((isArrow_closed hMGU).isArrow hf') eg' ef'

/-- **The action, up to `~N`**: P8's action on classes. -/
noncomputable def homActN (σ : ListIso Γ Γ') : HomN hMGU Γ → HomN hMGU Γ' :=
  Quotient.lift (fun a => clsN hMGU (homAct (isArrow_closed hMGU) σ a)) fun _ _ e =>
    Quotient.sound (kerRel_homAct hMGU σ e)

/-- **The composition, up to `~N`**: P8's composition on classes, the wired cut after naming. -/
noncomputable def homCompN (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    HomN hMGU (Ψ₁ ++ A.dual :: Ψ₂) → HomN hMGU (Δ₁ ++ A :: Δ₂) →
      HomN hMGU (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun b a => clsN hMGU (homComp (isArrow_closed hMGU) A b a))
    fun _ _ _ _ eb ea => Quotient.sound (kerRel_homComp hMGU A eb ea)

/-- **The identities, up to `~N`**: P8's canonical identity `etaWires A` at the roots `0` and
`1`. -/
noncomputable def homIdentN (A : Formula) : HomN hMGU [A, A.dual] :=
  clsN hMGU (homIdent (isArrow_closed hMGU) (fun A => (etaWires_roots_admissible A).arrow) A)

theorem homActN_clsN (σ : ListIso Γ Γ') (a : Hom (isArrow_closed hMGU) Γ) :
    homActN hMGU σ (clsN hMGU a) = clsN hMGU (homAct (isArrow_closed hMGU) σ a) := rfl

theorem homCompN_clsN (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (b : Hom (isArrow_closed hMGU) (Ψ₁ ++ A.dual :: Ψ₂))
    (a : Hom (isArrow_closed hMGU) (Δ₁ ++ A :: Δ₂)) :
    homCompN hMGU A (clsN hMGU b) (clsN hMGU a) =
      clsN hMGU (homComp (isArrow_closed hMGU) A b a) := rfl

/-- **Target 1, without the identities**: all arrows up to `~N` satisfy Shulman's Definition 7.2
for `X = {0} × N`, as transcribed, transferred from P8's `arrows_rightStar` along the quotient
map, which commutes with the operations by definition. -/
theorem kernelArrows_rightStar :
    RightStarPolycategory Formula.dual (HomN hMGU) (homActN hMGU) (homCompN hMGU) :=
  (arrows_rightStar hMGU).of_surjective (clsN hMGU) (fun b => Quotient.exists_rep b)
    (fun _ _ => rfl) (fun _ _ _ _ _ _ _ => rfl)

/-- **Target 1**: with the canonical identities. The unit laws hold for all arrows up to `~N`
(`kerNorm_compRep_unit_left`, `kerNorm_compRep_unit_right`, from `kerNorm_unit`). -/
theorem kernelArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual (HomN hMGU) (homActN hMGU) (homCompN hMGU)
      (homIdentN hMGU) where
  toRightStarPolycategory := kernelArrows_rightStar hMGU
  unit_left := fun A _ _ a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact Quotient.sound (kerNorm_compRep_unit_left hMGU ((isArrow_closed hMGU).isArrow hf))
  unit_right := fun A _ _ a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact Quotient.sound (kerNorm_compRep_unit_right hMGU ((isArrow_closed hMGU).isArrow hf))

/-- **Shulman's left unit axiom, literally**, for all arrows up to `~N`: when `A` is the last entry
of `f`, `1_A ∘ f = f`. -/
theorem kernelArrows_unit_left_last (A : Formula) {Δ₁ : List Formula}
    (a : HomN hMGU (Δ₁ ++ [A])) :
    homCompN hMGU A (Ψ₁ := [A]) (Ψ₂ := []) (homIdentN hMGU A) a =
      homActN hMGU (ListIso.ofEq (by simp)) a :=
  (kernelArrows_rightStarUnits hMGU).unit_left_last A a

/-- **Shulman's right unit axiom, literally**: when `A•` is the first entry of `f`,
`f ∘ 1_A = f`. -/
theorem kernelArrows_unit_right_first (A : Formula) {Ψ₂ : List Formula}
    (a : HomN hMGU ([] ++ A.dual :: Ψ₂)) :
    homCompN hMGU A (Δ₁ := []) (Δ₂ := [A.dual]) a (homIdentN hMGU A) =
      homActN hMGU (ListIso.ofEq (by simp)) a :=
  (kernelArrows_rightStarUnits hMGU).unit_right_first A a

end KernelHom

/-! ## Target 2: `N` is an isomorphism onto the admissible arrows -/

section Iso

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Γ Γ' : List Formula} {f g : RawConstellation signature}

/-- **`N` on P8's classes of all arrows**: the class of `N f`, an admissible arrow
(`norm_isAdmissibleArrow`). -/
noncomputable def normHom (Γ : List Formula) :
    Hom (isArrow_closed hMGU) Γ → Hom (isAdmissibleArrow_closed hMGU) Γ :=
  Quotient.lift (fun f => (isAdmissibleArrow_closed hMGU).laws.cls
      (norm_isAdmissibleArrow hMGU (Θ := rootPlacement Γ 0) f.2))
    fun _ _ e => (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (norm_congr hMGU e)

/-- **The map of the isomorphism**: the class of `f` up to `~N` goes to the class of `N f` up to
the equality. It is well defined because `~N` is the kernel of `N`. -/
noncomputable def kernelToAdmissible : HomN hMGU Γ → Hom (isAdmissibleArrow_closed hMGU) Γ :=
  Quotient.lift (normHom hMGU Γ) fun a b => by
    refine (isArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
    refine (isArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
    exact fun e => (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ e

/-- **The inclusion of the admissible arrows**, on P8's classes. -/
noncomputable def admissibleHom (Γ : List Formula) :
    Hom (isAdmissibleArrow_closed hMGU) Γ → Hom (isArrow_closed hMGU) Γ :=
  Quotient.lift (fun f => (isArrow_closed hMGU).laws.cls (Θ := rootPlacement Γ 0) f.2.arrow)
    fun _ _ e => (isArrow_closed hMGU).laws.cls_eq _ _ e

/-- **The inverse**: an admissible arrow, up to `~N`. -/
noncomputable def admissibleToKernel (a : Hom (isAdmissibleArrow_closed hMGU) Γ) : HomN hMGU Γ :=
  clsN hMGU (admissibleHom hMGU Γ a)

theorem kernelToAdmissible_cls (hf : IsArrow (rootPlacement Γ 0) f) :
    kernelToAdmissible hMGU (clsN hMGU ((isArrow_closed hMGU).laws.cls hf)) =
      (isAdmissibleArrow_closed hMGU).laws.cls (norm_isAdmissibleArrow hMGU hf) := rfl

theorem admissibleToKernel_cls (hf : IsAdmissibleArrow (rootPlacement Γ 0) f) :
    admissibleToKernel hMGU ((isAdmissibleArrow_closed hMGU).laws.cls hf) =
      clsN hMGU ((isArrow_closed hMGU).laws.cls hf.arrow) := rfl

/-- **`N` commutes with P8's action**, up to the sites of plain rays. -/
theorem norm_act (σ : ListIso Γ Γ') (hf : IsArrow (rootPlacement Γ 0) f) :
    PlainSiteEquivalent (norm hMGU (rootPlacement Γ' 0) (named σ.pos f))
      (named σ.pos (norm hMGU (rootPlacement Γ 0) f)) := by
  simp only [rootPlacement_eq_rootsAt] at hf ⊢
  exact (norm_perm hMGU (σ.perm.map _) (hf.naming σ.fst σ.nodup)).symm.trans
    (norm_named hMGU hf σ.fst σ.nodup)

/-- **`N` commutes with P8's composition**, over the root placements. -/
theorem norm_comp {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (hg : IsArrow (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
    (hf : IsArrow (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f) :
    PlainSiteEquivalent (norm hMGU (rootPlacement (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) 0)
        (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ g f))
      (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ (norm hMGU (rootPlacement (Ψ₁ ++ A.dual :: Ψ₂) 0) g)
        (norm hMGU (rootPlacement (Δ₁ ++ A :: Δ₂) 0) f)) := by
  have h := norm_compRep hMGU (A := A) (Δ₁ := Δ₁) (Δ₂ := Δ₂) (Ψ₁ := Ψ₁) (Ψ₂ := Ψ₂)
    (by rw [← rootPlacement_eq_rootsAt]; exact hg) (by rw [← rootPlacement_eq_rootsAt]; exact hf)
  rw [← rootPlacement_eq_rootsAt, ← rootPlacement_eq_rootsAt] at h
  exact h

/-- **Target 2: `N` is an isomorphism of `∗`-polycategories with units**, from all arrows up to
`~N` onto the admissible arrows up to the equality (P8's `admissibleArrows_rightStarUnits`), with
the inclusion of the admissible arrows as its inverse. -/
noncomputable def kernelIso :
    StarIsoUnits Formula.dual (HomN hMGU) (Hom (isAdmissibleArrow_closed hMGU)) (homActN hMGU)
      (homAct (isAdmissibleArrow_closed hMGU)) (homCompN hMGU)
      (homComp (isAdmissibleArrow_closed hMGU)) (homIdentN hMGU)
      (homIdent (isAdmissibleArrow_closed hMGU) etaWires_roots_admissible) where
  toFun := kernelToAdmissible hMGU
  invFun := admissibleToKernel hMGU
  left_inv := fun a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact Quotient.sound (PlainSiteEquivalent.of_equivalent (norm_idem hMGU hf))
  right_inv := fun b => by
    refine (isAdmissibleArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) b
    exact (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _
      (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU hf))
  map_act := fun σ a => by
    refine homN_ind hMGU (fun f hf => ?_) a
    exact (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (norm_act hMGU σ hf)
  map_comp := fun A _ _ _ _ b a => by
    refine homN_ind hMGU (fun g hg => ?_) b
    refine homN_ind hMGU (fun f hf => ?_) a
    exact (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (norm_comp hMGU hg hf)
  map_ident := fun A =>
    (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _
      (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU (etaWires_roots_admissible A)))

/-- **On admissible arrows `~N` is the equality**, read through the isomorphism: two admissible
arrows have the same class up to `~N` exactly when they have the same class up to the equality. -/
theorem admissibleToKernel_eq_iff {a b : Hom (isAdmissibleArrow_closed hMGU) Γ} :
    admissibleToKernel hMGU a = admissibleToKernel hMGU b ↔ a = b :=
  ⟨fun h => (kernelIso hMGU).invFun_injective h, fun h => h ▸ rfl⟩

end Iso

/-! ## The `(0, 0)`-ary hom-set -/

section Nil

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {f g : RawConstellation signature}

/-- **Over the empty placement `N` is the identity**, by definition. -/
theorem norm_nil (f : RawConstellation signature) : norm hMGU [] f = f := rfl

/-- **Every arrow over the empty placement is admissible**: admissibility is asked at the
entries, and there are none. -/
theorem isAdmissibleArrow_nil (hf : IsArrow [] f) : IsAdmissibleArrow [] f :=
  ⟨hf, fun _ h => nomatch h⟩

/-- **So `~N` is the equality there.** -/
theorem kerNorm_nil : KerNorm hMGU [] f g ↔ PlainSiteEquivalent f g := Iff.rfl

/-- **At the `(0, 0)`-ary hom-set, dividing by `~N` identifies nothing.** -/
theorem clsN_nil_eq_iff {a b : Hom (isArrow_closed hMGU) []} :
    clsN hMGU a = clsN hMGU b ↔ a = b := by
  refine (clsN_eq_iff hMGU).trans ?_
  revert a b
  intro a b
  refine (isArrow_closed hMGU).laws.arrows_ind (fun f hf => ?_) a
  refine (isArrow_closed hMGU).laws.arrows_ind (fun g hg => ?_) b
  exact ((isArrow_closed hMGU).laws.cls_eq_iff hf hg).symm

/-- **And the isomorphism keeps each representative**: the class of `f` up to `~N` goes to the
class of `f` itself, an admissible arrow; the inverse is the inclusion. -/
theorem kernelIso_nil (hf : IsArrow (rootPlacement [] 0) f) :
    (kernelIso hMGU).toFun (clsN hMGU ((isArrow_closed hMGU).laws.cls hf)) =
      (isAdmissibleArrow_closed hMGU).laws.cls (Θ := rootPlacement [] 0)
        (isAdmissibleArrow_nil hf) := rfl

theorem kernelIso_nil_inv (hf : IsAdmissibleArrow (rootPlacement [] 0) f) :
    (kernelIso hMGU).invFun ((isAdmissibleArrow_closed hMGU).laws.cls hf) =
      clsN hMGU ((isArrow_closed hMGU).laws.cls hf.arrow) := rfl

end Nil

/-! ## The chosen tensors and cotensors correspond -/

section Representable

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  (C D : Formula)

/-- **The roots `0`, `1`, `2` are apart.** -/
theorem roots_apart₃ {P Q R : Formula} :
    PlacedApart [(P, ((0, []) : SequentVertex)), (Q, ((1, []) : SequentVertex)),
      (R, ((2, []) : SequentVertex))] :=
  rootsAt_apart (l := [(P, 0), (Q, 1), (R, 2)]) (by simp)

/-- **The chosen tensor of `C` and `D`, at the roots**: the wires of `C ⊗ D` over the root
placement of `C ⊗ D, C^⊥, D^⊥`, a tensor for the admissible arrows (`tensorArrow_isTensor`). -/
theorem rootTensor_isTensor :
    IsTensor (arrowData hMGU IsAdmissibleArrow) C D (.tensor C D) (1, []) (2, []) (0, [])
      (tensorArrow C D (1, []) (2, []) (0, [])) :=
  tensorArrow_isTensor hMGU roots_apart₃

/-- **The same arrow is a tensor for all arrows up to `~N`** (`isTensorN_of_isTensor`). -/
theorem rootTensor_isTensorN :
    IsTensorN hMGU C D (.tensor C D) (1, []) (2, []) (0, [])
      (tensorArrow C D (1, []) (2, []) (0, [])) :=
  isTensorN_of_isTensor hMGU (rootTensor_isTensor hMGU C D)

/-- **Its class up to `~N`.** -/
noncomputable def tensorClassN : HomN hMGU [.tensor C D, C.dual, D.dual] :=
  clsN hMGU ((isArrow_closed hMGU).laws.cls (Θ := rootPlacement [.tensor C D, C.dual, D.dual] 0)
    (rootTensor_isTensorN hMGU C D).over)

/-- **Its class up to the equality, among the admissible arrows.** -/
noncomputable def tensorClass : Hom (isAdmissibleArrow_closed hMGU) [.tensor C D, C.dual, D.dual] :=
  (isAdmissibleArrow_closed hMGU).laws.cls (Θ := rootPlacement [.tensor C D, C.dual, D.dual] 0)
    (rootTensor_isTensor hMGU C D).over

/-- **The chosen tensors correspond**: the isomorphism sends the one class to the other, and its
inverse sends it back. -/
theorem kernelIso_tensor : (kernelIso hMGU).toFun (tensorClassN hMGU C D) = tensorClass hMGU C D :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _
    (PlainSiteEquivalent.of_equivalent (norm_equivalent hMGU (rootTensor_isTensor hMGU C D).over))

theorem kernelIso_tensor_inv :
    (kernelIso hMGU).invFun (tensorClass hMGU C D) = tensorClassN hMGU C D :=
  rfl

/-- **Composing with the chosen tensor corresponds on the two sides**: at its entry `C ⊗ D`, with
any arrow over `Ψ₁, (C ⊗ D)^⊥, Ψ₂`. -/
theorem kernelIso_comp_tensor {Ψ₁ Ψ₂ : List Formula}
    (g : HomN hMGU (Ψ₁ ++ (Formula.tensor C D).dual :: Ψ₂)) :
    (kernelIso hMGU).toFun
        (homCompN hMGU (.tensor C D) (Δ₁ := []) (Δ₂ := [C.dual, D.dual]) g
          (tensorClassN hMGU C D)) =
      homComp (isAdmissibleArrow_closed hMGU) (.tensor C D) ((kernelIso hMGU).toFun g)
        (tensorClass hMGU C D) := by
  rw [(kernelIso hMGU).map_comp]
  exact congrArg _ (kernelIso_tensor hMGU C D)

/-- **The chosen cotensor of `C` and `D`, at the roots**: the wires of `C ⅋ D` over the root
placement of `(C ⅋ D)^⊥, C, D` (`tensorArrow_isCotensor`). -/
theorem rootCotensor_isCotensor :
    IsCotensor (arrowData hMGU IsAdmissibleArrow) C D (.par C D) (1, []) (2, []) (0, [])
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) :=
  tensorArrow_isCotensor hMGU roots_apart₃

theorem rootCotensor_isCotensorN :
    IsCotensorN hMGU C D (.par C D) (1, []) (2, []) (0, [])
      (tensorArrow C.dual D.dual (1, []) (2, []) (0, [])) :=
  isCotensorN_of_isCotensor hMGU (rootCotensor_isCotensor hMGU C D)

noncomputable def cotensorClassN : HomN hMGU [(Formula.par C D).dual, C, D] :=
  clsN hMGU ((isArrow_closed hMGU).laws.cls (Θ := rootPlacement [(Formula.par C D).dual, C, D] 0)
    (rootCotensor_isCotensorN hMGU C D).over)

noncomputable def cotensorClass :
    Hom (isAdmissibleArrow_closed hMGU) [(Formula.par C D).dual, C, D] :=
  (isAdmissibleArrow_closed hMGU).laws.cls (Θ := rootPlacement [(Formula.par C D).dual, C, D] 0)
    (rootCotensor_isCotensor hMGU C D).over

/-- **The chosen cotensors correspond.** -/
theorem kernelIso_cotensor :
    (kernelIso hMGU).toFun (cotensorClassN hMGU C D) = cotensorClass hMGU C D :=
  (isAdmissibleArrow_closed hMGU).laws.cls_eq _ _ (PlainSiteEquivalent.of_equivalent
    (norm_equivalent hMGU (rootCotensor_isCotensor hMGU C D).over))

theorem kernelIso_cotensor_inv :
    (kernelIso hMGU).invFun (cotensorClass hMGU C D) = cotensorClassN hMGU C D :=
  rfl

/-- **Composing with the chosen cotensor corresponds on the two sides**: at its entry
`(C ⅋ D)^⊥`, with any arrow over `Ψ₁, C ⅋ D, Ψ₂`. -/
theorem kernelIso_comp_cotensor {Ψ₁ Ψ₂ : List Formula}
    (g : HomN hMGU (Ψ₁ ++ (Formula.par C D).dual.dual :: Ψ₂)) :
    (kernelIso hMGU).toFun (homCompN hMGU (Formula.par C D).dual (Δ₁ := []) (Δ₂ := [C, D]) g
        (cotensorClassN hMGU C D)) =
      homComp (isAdmissibleArrow_closed hMGU) (Formula.par C D).dual ((kernelIso hMGU).toFun g)
        (cotensorClass hMGU C D) := by
  rw [(kernelIso hMGU).map_comp]
  exact congrArg _ (kernelIso_cotensor hMGU C D)

end Representable

end TranscendentalSyntax.MLL.ProbeMultiplicative
