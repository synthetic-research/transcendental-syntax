import Experiments.LocalisedStellar.NormalisationLaws
import Experiments.LocalisedStellar.MorphismDuality
import Experiments.LocalisedStellar.LawRecords

/-!
# The localised stellar model: the retraction of morphisms onto the admissible ones

At the roots, the canonical composite `N f` of a morphism `f`, the composite of `f` with the
canonical identities before and after it (`rootRetract`), is a retraction of the semicategory of all
morphisms onto the category of the admissible ones, in the localised stellar model ((V0) in #58,
C3), under the library's assumption on unification (`hMGU`). The laws of the retraction are derived
from those of normalisation (`LocalisedStellar.ArrowNormalisation`,
`LocalisedStellar.NormalisationLaws`), through the statement that the retraction at the roots is `N`
of the arrow over its two entries (`rootRetract_same_norm`); its kernel, through the half of that
statement at the output (`comp_rootIdent_same_normAt`), with the laws of the category
(`LocalisedStellar.AdmissibleCategory`). Like the rest of the model, this is an experimental
alternative in the blueprint's sense (role X), not ES2022 as printed; (c) stays the established
reconstruction in the main library.

**The retraction and normalisation.**
- `rootRetract hMGU A B f` is `f`, with the canonical identity of `A` before it and the one of `B`
  after it, composed at the roots (`rootComp`, `rootIdent`, `LocalisedStellar.AdmissibleCategory`).
- *At an entry* (`identity_comp_same_normAt`). The composite of an arrow with the canonical identity
  of its input is `N` of it at that entry, relocated, **up to `PlainSiteEquivalent`**; at the roots,
  before a morphism (`rootIdent_comp_same_normAt`) and after it (`comp_rootIdent_same_normAt`).
- *At all the entries* (`rootRetract_same_norm`): the retraction at the roots is `N` of the
  morphism, as an arrow over the entries at the roots `0` and `1`, **up to `PlainSiteEquivalent`**.

**The laws** (`canonical_retraction`, a record `RetractionLaws` of `LocalisedStellar.LawRecords`).
For all morphisms, **up to `PlainSiteEquivalent`**: `N f` is admissible (`rootRetract_isAdmissible`,
from `norm_isAdmissibleArrow`) and is the same as `f` exactly when `f` is admissible
(`rootRetract_fixed_iff`, from `norm_same_iff`), so `N` is idempotent and keeps the identities; it
respects composition (`rootRetract_comp`, from `norm_wiredCut`, with the relocation of the operands
by `norm_relocate` and the exchange of the first by `norm_perm`). It respects the equality with no
hypothesis (`rootRetract_congr`, the congruence of the composition).

**The kernel of `N`** (K1, `rootRetract_same_iff`). For morphisms `f` and `f'` from `A` to `B`,
`N f` and `N f'` are the same exactly when `f` and `f'` are *contextually equivalent*
(`ContextEquivalent`): for all morphisms `k` into `A` and `h` from `B`, the composites `(k ; f) ; h`
and `(k ; f') ; h` are the same, **up to `PlainSiteEquivalent`**. One way, between two morphisms
`N f` can be replaced by `f` (`rootComp_rootRetract_comp`): the canonical identity after a morphism
can be removed before another (`rootComp_insert`), since it is `N` of the morphism at its output and
`N` does nothing at a cut entry (`wiredCut_normAt_left`), and so can the one before a morphism,
after another (`rootComp_ident_comp`). The other way, `k` and `h` are the canonical identities.
One-sided forms (`ident_comp_same_iff`, `comp_ident_same_iff`): `e_A ; f` and `e_A ; f'` are the
same exactly when `k ; f` and `k ; f'` are, for all `k`, and dually at the output. So `N f` is
contextually equivalent to `f` (`contextEquivalent_rootRetract`), and it is the only admissible
morphism that is, up to the equality (`same_rootRetract_of_contextEquivalent`).

**The factorisation through `N`** (K2, `MapLaws` of `LocalisedStellar.LawRecords`). Let a category
be given by its laws (`CategoryLaws`), and let `F` be a map of all morphisms to it, at the roots,
which respects the typing, the equality and the composition, and sends each canonical identity to
the identity. Then `F f` is the same as `F (N f)` (`MapLaws.same_retract`), so `F` is its
restriction to the admissible morphisms (`MapLaws.restrict`), after `N`; that is the only such
factorisation (`MapLaws.factor_unique`), and every map of the admissible morphisms, after `N`, is
such an `F` (`MapLaws.extend`).

**The duality** (`rootDual_rootRetract`): `N` commutes with the duality of morphisms of
`LocalisedStellar.MorphismDuality`, **up to `PlainSiteEquivalent`**, from the relocation and
exchange laws of normalisation.

**What it does not say.** Two entries only (arrows with more are
`LocalisedStellar.ArrowNormalisation`). No universal property of `N f` beyond the kernel and the
factorisation, and no relation of `N` to other completions. The contexts of K1 are the compositions
with a morphism on each side, at the roots, and the observation is the equality of morphisms: the
kernel is not a coarsest observational equivalence, and no completeness is claimed for other
contexts or other observations. The maps of K2 are on representatives, with no quotient, and no
adjunction is stated. Nothing is stated up to presentation at chosen addresses. The composition is
the wired cut, whose cuts freeze what the saturated classes leave; freezing is the model's
operation, not ES2022's. The closest precedent is Girard's explicit forms (Transcendental syntax I,
revised 2016, §2.4), which replace residual colours by uncoloured duplicates: there for the residues
of all correct diagrams, with one duplicate for each colour, here only for what the saturated
classes leave, with the site kept and the sign dropped. With them Girard states the Church–Rosser
property for several cuts and anticipates the compositionality of cut (§4.2). The model realises
that programme locally: it is neither the explicit-form construction nor ES2022's semantics, and it
is not a proof of the result that Eng and Seiller state and omit (a ∗-autonomous category of
conducts and vehicles, ES2020, p. 17).

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.NormalisationLaws` and `LocalisedStellar.AdmissibleCategory`,
`LocalisedStellar.MorphismDuality` for the duality, through their theorems.

**Changes from the research proofs.** The laws of the probes `Probe/CanonicalRetraction.lean` and
`Probe/RetractionKernel.lean`, and the commutation with the duality of `Probe/MorphismDuality.lean`,
of branch `research/c3-v0-formula-associativity`, with their statements, derived from the laws of
normalisation instead of from the probes' own proofs.
- `rootRetract_same_norm` and the comparison at an entry that gives it (`identity_comp_same_normAt`)
  are the last section of `Probe/ArrowNormalisationLaws.lean`, unchanged but for library forms. The
  two comparisons at the roots (`rootIdent_comp_same_normAt`, `comp_rootIdent_same_normAt`) are
  steps of the probe's proof of `rootRetract_same_norm`; they are stated on their own because K1
  uses the one at the output.
- The probe derives the admissibility of `N f`, its fixed morphisms and the respect of composition
  from the canonical composite at chosen addresses, and the commutation with the duality from the
  duality of that composite; here they are derived through `rootRetract_same_norm`.
- K1 is the probe's argument, with `rootComp_insert` from the law of normalisation at a cut entry.
  In the probe it is from the insertion of a canonical identity between two wirings
  (`wiredCut_insert_identity`), which is not ported; in arbitrary contexts it is
  `insert_identity_ctx` (`LocalisedStellar.UnitLaws`).
- K2 is unchanged, with `MapLaws` of `LocalisedStellar.LawRecords` for the probe's record, which has
  the model's composition, identities and equality in its fields.
- `AllArrows` and `AdmissibleArrows` are `IsRootMorphism` and `IsRootAdmissible`
  (`LocalisedStellar.AdmissibleCategory`).

Not ported: the canonical composite at chosen addresses (`canonicalComposite`), with its statements,
some of them up to presentation (`canonicalComposite_same_norm`, `canonicalComposite_equivalent`,
`canonicalComposite_comp`, `canonicalComposite_dual` and others); the criterion for the composite at
the roots to be admissible (`isAdmissible_rootComp_iff`), an instance of `isAdmissible_wiredCut_iff`
(`LocalisedStellar.Admissibility`); and the retraction of the tensor and the par of morphisms
(`Probe/MultiplicativeRetraction.lean`, claim 2.7), which need the tensor of morphisms.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## The retraction at the roots, and normalisation -/

section Retraction

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C : Formula} {a a₀ a₁ b b' c : SequentVertex} {f f' g : RawConstellation signature}
  {ρ : SiteRelocation}

/-- **`N f` at the roots**: the composite of `f` with the canonical identities of `A` and of `B`. -/
noncomputable def rootRetract (A B : Formula) (f : RawConstellation signature) :
    RawConstellation signature :=
  rootComp hMGU B (rootComp hMGU A (rootIdent A) f) (rootIdent B)

/-- **The composite of an arrow with the canonical identity of its input** is `N` of it at that
entry, relocated, up to the sites of plain rays. -/
theorem identity_comp_same_normAt {n : Nat} {σ τ : SiteRelocation} {a' : SequentVertex}
    {Γ Γ' : Placement} (hn : IndexLt n ((A.dual, a) :: Γ)) (hf : IsArrow ((A.dual, a) :: Γ) f)
    (hap : PlacedApart ((A, a₁) :: (A, a') :: ([(A.dual, a₀)] ++ Γ')))
    (hσ : MovesPlacement σ ((A.dual, a) :: Γ) ((A.dual, a') :: Γ'))
    (hτ : MovesPlacement τ ((A.dual, a) :: Γ) ((A.dual, a₀) :: Γ')) :
    PlainSiteEquivalent (wiredCut hMGU A a₁ a' (etaWires A.dual a₀ a₁) (σ.relocate f))
      (τ.relocate (normAt hMGU n A.dual a f)) := by
  have haa : Apart (Below a₀) (Below a₁) :=
    apart_comm (hap.head (A.dual, a₀) (List.mem_cons_of_mem _ List.mem_cons_self))
  have hη : IsArrow ((A, a₁) :: [(A.dual, a₀)]) (etaWires A.dual a₀ a₁) :=
    (etaWires_isAdmissibleArrow A haa).arrow.perm (List.Perm.swap _ _ _)
  have hap' : PlacedApart ((A.dual, a') :: (A.dual, a₁) :: (A.dual, a₀) :: Γ') :=
    placedApart_of_addresses hap
  refine (PlainSiteEquivalent.of_equivalent (comp_comm hMGU hap hη (hf.relocate hσ))).trans ?_
  rw [etaWires_dual A a₀ a₁]
  exact cutIdentity_same hMGU hn hf hap' hσ hτ

/-- **The canonical identity before a morphism is `N` of it at the input entry**, at the roots, up
to the sites of plain rays. -/
theorem rootIdent_comp_same_normAt {n : Nat} (hn : IndexLt n [(A.dual, (0, [])), (B, (1, []))])
    (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootComp hMGU A (rootIdent A) f) (normAt hMGU n A.dual (0, []) f) := by
  have hf' : IsArrow ((A.dual, (0, [])) :: [(B, (1, []))]) f := isMorphism_iff_isArrow.mp hf
  have hN := normAt_isArrow hMGU hn hf'
  have hap₁ : PlacedApart ((A, ((2, []) : SequentVertex)) :: (A, (3, [])) ::
      ([(A.dual, (0, []))] ++ [(B, (1, []))])) :=
    placedApart_roots [(A, 2), (A, 3), (A.dual, 0), (B, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide)
  have e := identity_comp_same_normAt hMGU hn hf' hap₁ (rootIn_moves A.dual B)
    (moves_id _)
  rw [(moves_id _).relocate_self hN.mem.1.2,
    ← relocate_identity (rootOut_moves A.dual A)] at e
  exact e

/-- **The canonical identity after a morphism is `N` of it at the output entry**, at the roots, up
to the sites of plain rays. -/
theorem comp_rootIdent_same_normAt {n : Nat} (hn : IndexLt n [(A.dual, (0, [])), (B, (1, []))])
    (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootComp hMGU B f (rootIdent B)) (normAt hMGU n B (1, []) f) := by
  have hf' : IsArrow [(A.dual, (0, [])), (B, (1, []))] f := isMorphism_iff_isArrow.mp hf
  have hZ : IsArrow ((B, (1, [])) :: [(A.dual, (0, []))]) f := hf'.perm (List.Perm.swap _ _ _)
  have hn' : IndexLt n ((B, (1, [])) :: [(A.dual, (0, []))]) := hn.perm (List.Perm.swap _ _ _)
  have hap₂ : PlacedApart ((B, ((2, []) : SequentVertex)) :: (B, (3, [])) :: (B, (1, [])) ::
      [(A.dual, (0, []))]) :=
    placedApart_roots [(B, 2), (B, 3), (B, 1), (A.dual, 0)]
      (by show ([2, 3, 1, 0] : List Nat).Nodup; decide)
  have hσ : MovesPlacement rootOut ((B, (1, [])) :: [(A.dual, (0, []))])
      ((B, (2, [])) :: [(A.dual, (0, []))]) :=
    .cons B (rootOut_moves A.dual B).tail.head
      (.cons A.dual (rootOut_moves A.dual B).head .nil)
  have e := cutIdentity_same hMGU hn' hZ hap₂ hσ (moves_id _)
  rw [(moves_id _).relocate_self (normAt_isArrow hMGU hn' hZ).mem.1.2,
    ← relocate_identity (rootIn_moves B.dual B)] at e
  exact e

/-- **The retraction at the roots is `N`**, as an arrow over the two entries at the roots `0` and
`1`, up to the sites of plain rays. -/
theorem rootRetract_same_norm (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootRetract hMGU A B f)
      (norm hMGU [(A.dual, (0, [])), (B, (1, []))] f) := by
  have hf' : IsArrow ((A.dual, (0, [])) :: [(B, (1, []))]) f := isMorphism_iff_isArrow.mp hf
  have hn := indexLt_freshIndex [(A.dual, ((0, []) : SequentVertex)), (B, (1, []))]
  have hN := normAt_isArrow hMGU hn hf'
  exact (rootComp_congr hMGU (rootIdent_comp_same_normAt hMGU hn hf)
    (PlainSiteEquivalent.refl _)).trans (comp_rootIdent_same_normAt hMGU hn
      (isMorphism_iff_isArrow.mpr hN))

/-! ### Its laws, from those of normalisation -/

/-- **It respects the equality of morphisms.** -/
theorem rootRetract_congr (h : PlainSiteEquivalent f f') :
    PlainSiteEquivalent (rootRetract hMGU A B f) (rootRetract hMGU A B f') :=
  rootComp_congr hMGU (rootComp_congr hMGU (PlainSiteEquivalent.refl _) h)
    (PlainSiteEquivalent.refl _)

/-- **`N f` is an admissible morphism.** -/
theorem rootRetract_isAdmissible (hf : IsMorphism A B (0, []) (1, []) f) :
    IsAdmissible A B (0, []) (1, []) (rootRetract hMGU A B f) :=
  (IsAdmissible.congr (rootRetract_same_norm hMGU hf)).mpr
    (isAdmissible_iff_isAdmissibleArrow.mpr
      (norm_isAdmissibleArrow hMGU (isMorphism_iff_isArrow.mp hf)))

/-- **`N f` is `f` exactly when `f` is admissible**, at the roots, with no relocation. -/
theorem rootRetract_fixed_iff (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootRetract hMGU A B f) f ↔ IsAdmissible A B (0, []) (1, []) f :=
  ⟨fun e => (IsAdmissible.congr e).mp (rootRetract_isAdmissible hMGU hf), fun h =>
    (rootRetract_same_norm hMGU hf).trans ((norm_same_iff hMGU (isMorphism_iff_isArrow.mp hf)).mpr
      (isAdmissible_iff_isAdmissibleArrow.mp h))⟩

/-- **`N` respects composition, at the roots**, for all morphisms. From the composition law of
normalisation (`norm_wiredCut`), with the relocation of the two operands. -/
theorem rootRetract_comp (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsMorphism B C (0, []) (1, []) g) :
    PlainSiteEquivalent (rootRetract hMGU A C (rootComp hMGU B f g))
      (rootComp hMGU B (rootRetract hMGU A B f) (rootRetract hMGU B C g)) := by
  have hf' : IsArrow [(A.dual, (0, [])), (B, (1, []))] f := isMorphism_iff_isArrow.mp hf
  have hg' : IsArrow [(B.dual, (0, [])), (C, (1, []))] g := isMorphism_iff_isArrow.mp hg
  have hF : IsArrow ((B, (2, [])) :: [(A.dual, (0, []))]) (rootOut.relocate f) :=
    (hf'.relocate (rootOut_moves A.dual B)).perm (List.Perm.swap _ _ _)
  have hG : IsArrow ((B.dual, (3, [])) :: [(C, (1, []))]) (rootIn.relocate g) :=
    hg'.relocate (rootIn_moves B.dual C)
  have hap : PlacedApart ((B, (2, [])) :: (B, (3, [])) :: ([(A.dual, (0, []))] ++
      [(C, (1, []))])) := placedApart_of_addresses (rootComp_apart A.dual B B.dual C)
  have e₁ := rootRetract_same_norm hMGU (rootComp_isMorphism hMGU hf hg)
  have e₂ := norm_wiredCut hMGU hap hF hG
  have e₃ := (norm_perm hMGU (List.Perm.swap (B, (2, [])) (A.dual, (0, [])) [])
    (hf'.relocate (rootOut_moves A.dual B))).symm
  have e₄ := norm_relocate hMGU hf' (rootOut_moves A.dual B)
  have e₅ := norm_relocate hMGU hg' (rootIn_moves B.dual C)
  have e₆ := PlainSiteEquivalent.wiredCut hMGU (A := B) (w := (2, [])) (w' := (3, []))
    (e₃.trans e₄) e₅
  exact e₁.trans (e₂.trans (e₆.trans (rootComp_congr hMGU (rootRetract_same_norm hMGU hf).symm
    (rootRetract_same_norm hMGU hg).symm)))

end Retraction

/-! ## The kernel of the retraction (K1) -/

section Kernel

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B C X Y : Formula} {f f' g h k : RawConstellation signature}

/-- **The middle insertion at the roots**, for all morphisms: the canonical identity after a
morphism can be removed before another, up to the sites of plain rays. It is `N` of the morphism at
its output (`comp_rootIdent_same_normAt`), and at a cut entry `N` does nothing inside the composite
(`wiredCut_normAt_left`). -/
theorem rootComp_insert (hf : IsMorphism A B (0, []) (1, []) f)
    (hh : IsMorphism B Y (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU B (rootComp hMGU B f (rootIdent B)) h)
      (rootComp hMGU B f h) := by
  have hf' : IsArrow [(A.dual, (0, [])), (B, (1, []))] f := isMorphism_iff_isArrow.mp hf
  have hh' : IsArrow [(B.dual, (0, [])), (Y, (1, []))] h := isMorphism_iff_isArrow.mp hh
  have hZ : IsArrow ((B, (1, [])) :: [(A.dual, (0, []))]) f := hf'.perm (List.Perm.swap _ _ _)
  have hσ : MovesPlacement rootOut ((B, (1, [])) :: [(A.dual, (0, []))])
      ((B, (2, [])) :: [(A.dual, (0, []))]) :=
    .cons B (rootOut_moves A.dual B).tail.head (.cons A.dual (rootOut_moves A.dual B).head .nil)
  have hF : IsArrow ((B, (2, [])) :: [(A.dual, (0, []))]) (rootOut.relocate f) := hZ.relocate hσ
  have hH : IsArrow ((B.dual, (3, [])) :: [(Y, (1, []))]) (rootIn.relocate h) :=
    hh'.relocate (rootIn_moves B.dual Y)
  have hn₀ : IndexLt 4 ((B, ((1 : Nat), ([] : List Branch))) :: [(A.dual, (0, []))]) := by
    simp [IndexLt]
  have hn₁ : IndexLt 4 ((B, (2, [])) :: [(A.dual, (0, []))]) := by simp [IndexLt]
  have hn₂ : IndexLt 4 ((B, (2, [])) :: (B, (3, [])) :: ([(A.dual, (0, []))] ++
      [(Y, (1, []))])) := by simp [IndexLt]
  have hn₃ : IndexLt 4 [(A.dual, (0, [])), (B, (1, []))] := by simp [IndexLt]
  have hap : PlacedApart ((B, (2, [])) :: (B, (3, [])) ::
      ([(A.dual, (0, []))] ++ [(Y, (1, []))])) :=
    placedApart_roots [(B, 2), (B, 3), (A.dual, 0), (Y, 1)]
      (by show ([2, 3, 0, 1] : List Nat).Nodup; decide)
  have e₁ := (comp_rootIdent_same_normAt hMGU hn₃ hf).relocate rootOut
  have e₂ := normAt_relocate hMGU hn₀ hn₁ hZ hσ
  have e₃ := PlainSiteEquivalent.wiredCut hMGU (A := B) (w := (2, [])) (w' := (3, []))
    (e₁.trans e₂.symm) (PlainSiteEquivalent.refl (rootIn.relocate h))
  exact e₃.trans (wiredCut_normAt_left hMGU hap hn₂ hF hH)

/-- **After any morphism**, the canonical identity can be removed at the input. -/
theorem rootComp_ident_comp (hk : IsMorphism X A (0, []) (1, []) k)
    (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootComp hMGU A k (rootComp hMGU A (rootIdent A) f))
      (rootComp hMGU A k f) :=
  (rootComp_assoc hMGU hk (rootIdent_isAdmissible A).morphism hf).symm.trans
    (rootComp_insert hMGU hk hf)

/-- **Between two morphisms**, `N f` can be replaced by `f`, up to the sites of plain rays. -/
theorem rootComp_rootRetract_comp (hk : IsMorphism X A (0, []) (1, []) k)
    (hf : IsMorphism A B (0, []) (1, []) f) (hh : IsMorphism B Y (0, []) (1, []) h) :
    PlainSiteEquivalent (rootComp hMGU B (rootComp hMGU A k (rootRetract hMGU A B f)) h)
      (rootComp hMGU B (rootComp hMGU A k f) h) := by
  have hA := (rootIdent_isAdmissible A).morphism
  have hB := (rootIdent_isAdmissible B).morphism
  have hW := rootComp_isMorphism hMGU hA hf
  have e₁ := rootComp_assoc hMGU hk hW hB
  have e₂ := rootComp_insert hMGU (rootComp_isMorphism hMGU hk hW) hh
  exact (rootComp_congr hMGU e₁.symm (PlainSiteEquivalent.refl _)).trans
    (e₂.trans (rootComp_congr hMGU (rootComp_ident_comp hMGU hk hf)
      (PlainSiteEquivalent.refl _)))

/-- **Two-sided contextual equivalence** of `f` and `f'`, for the contexts that compose with a
morphism on each side, observed up to the equality of morphisms. -/
def ContextEquivalent (A B : Formula) (f f' : RawConstellation signature) : Prop :=
  ∀ (X Y : Formula) (k h : RawConstellation signature), IsMorphism X A (0, []) (1, []) k →
    IsMorphism B Y (0, []) (1, []) h →
      PlainSiteEquivalent (rootComp hMGU B (rootComp hMGU A k f) h)
        (rootComp hMGU B (rootComp hMGU A k f') h)

/-- **K1: the kernel of `N` is the two-sided contextual equivalence.** -/
theorem rootRetract_same_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A B (0, []) (1, []) f') :
    PlainSiteEquivalent (rootRetract hMGU A B f) (rootRetract hMGU A B f') ↔
      ContextEquivalent hMGU A B f f' :=
  ⟨fun e _ _ _ _ hk hh => (rootComp_rootRetract_comp hMGU hk hf hh).symm.trans
      ((rootComp_congr hMGU (rootComp_congr hMGU (PlainSiteEquivalent.refl _) e)
        (PlainSiteEquivalent.refl _)).trans (rootComp_rootRetract_comp hMGU hk hf' hh)),
    fun e => e A B _ _ (rootIdent_isAdmissible A).morphism (rootIdent_isAdmissible B).morphism⟩

/-- **The one-sided form at the input**: `e_A` before `f` and before `f'` are the same exactly when
`k` before `f` and before `f'` are, for every morphism `k` into `A`. -/
theorem ident_comp_same_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A B (0, []) (1, []) f') :
    PlainSiteEquivalent (rootComp hMGU A (rootIdent A) f) (rootComp hMGU A (rootIdent A) f') ↔
      ∀ (X : Formula) (k : RawConstellation signature), IsMorphism X A (0, []) (1, []) k →
        PlainSiteEquivalent (rootComp hMGU A k f) (rootComp hMGU A k f') :=
  ⟨fun e _ _ hk => (rootComp_ident_comp hMGU hk hf).symm.trans
      ((rootComp_congr hMGU (PlainSiteEquivalent.refl _) e).trans
        (rootComp_ident_comp hMGU hk hf')),
    fun e => e A _ (rootIdent_isAdmissible A).morphism⟩

/-- **The one-sided form at the output.** -/
theorem comp_ident_same_iff (hf : IsMorphism A B (0, []) (1, []) f)
    (hf' : IsMorphism A B (0, []) (1, []) f') :
    PlainSiteEquivalent (rootComp hMGU B f (rootIdent B)) (rootComp hMGU B f' (rootIdent B)) ↔
      ∀ (Y : Formula) (h : RawConstellation signature), IsMorphism B Y (0, []) (1, []) h →
        PlainSiteEquivalent (rootComp hMGU B f h) (rootComp hMGU B f' h) :=
  ⟨fun e _ _ hh => (rootComp_insert hMGU hf hh).symm.trans
      ((rootComp_congr hMGU e (PlainSiteEquivalent.refl _)).trans
        (rootComp_insert hMGU hf' hh)),
    fun e => e B _ (rootIdent_isAdmissible B).morphism⟩

/-- **`N f` is contextually equivalent to `f`.** -/
theorem contextEquivalent_rootRetract (hf : IsMorphism A B (0, []) (1, []) f) :
    ContextEquivalent hMGU A B (rootRetract hMGU A B f) f :=
  fun _ _ _ _ hk hh => rootComp_rootRetract_comp hMGU hk hf hh

/-- **And it is the only admissible morphism that is**, up to the equality of morphisms. -/
theorem same_rootRetract_of_contextEquivalent (hf : IsMorphism A B (0, []) (1, []) f)
    (hg : IsAdmissible A B (0, []) (1, []) g) (e : ContextEquivalent hMGU A B g f) :
    PlainSiteEquivalent g (rootRetract hMGU A B f) :=
  ((rootRetract_fixed_iff hMGU hg.morphism).mpr hg).symm.trans
    ((rootRetract_same_iff hMGU hg.morphism hf).mpr e)

end Kernel

/-! ## The retraction, as a record of laws, and its factorisation (K2) -/

section Laws

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The canonical retraction**: at the roots, `N` is a retraction of the semicategory of all
morphisms onto the category of the admissible ones, with the composition and the identities of
`LocalisedStellar.AdmissibleCategory`. -/
theorem canonical_retraction : RetractionLaws IsRootMorphism IsRootAdmissible PlainSiteEquivalent
    (rootComp hMGU) rootIdent (rootRetract hMGU) where
  sub hf := hf.morphism
  all_comp hf hg := rootComp_isMorphism hMGU hf hg
  mem hf := rootRetract_isAdmissible hMGU hf
  congr e := rootRetract_congr hMGU e
  fixed_iff hf := rootRetract_fixed_iff hMGU hf
  idem hf := (rootRetract_fixed_iff hMGU (rootRetract_isAdmissible hMGU hf).morphism).mpr
    (rootRetract_isAdmissible hMGU hf)
  respects_comp hf hg := rootRetract_comp hMGU hf hg
  respects_ident B := (rootRetract_fixed_iff hMGU (rootIdent_isAdmissible B).morphism).mpr
    (rootIdent_isAdmissible B)

variable {Obj' Arr' : Type} {Hom' : Obj' → Obj' → Arr' → Prop} {Same' : Arr' → Arr' → Prop}
  {comp' : Obj' → Arr' → Arr' → Arr'} {ident' : Obj' → Arr'} {O : Formula → Obj'}
  {F G : Formula → Formula → RawConstellation signature → Arr'}

/-- **K2: a map of all morphisms to a category does not distinguish `f` from `N f`**: it is its
restriction to the admissible morphisms, after `N`. -/
theorem MapLaws.same_retract (L : CategoryLaws Hom' Same' comp' ident')
    (M : MapLaws IsRootMorphism PlainSiteEquivalent (rootComp hMGU) rootIdent Hom' Same' comp'
      ident' O F) {A B : Formula} {f : RawConstellation signature} (hf : IsRootMorphism A B f) :
    Same' (F A B (rootRetract hMGU A B f)) (F A B f) := by
  have hA := (rootIdent_isAdmissible A).morphism
  have hB := (rootIdent_isAdmissible B).morphism
  have hX := rootComp_isMorphism hMGU hA hf
  have e₁ := L.trans (M.respects_comp hA hf)
    (L.trans (L.comp_congr (M.respects_ident A) (L.refl _)) (L.ident_comp (M.typing hf)))
  exact L.trans (M.respects_comp hX hB)
    (L.trans (L.comp_congr e₁ (M.respects_ident B)) (L.comp_ident (M.typing hf)))

/-- **The restriction to the admissible morphisms** of a map of all morphisms. -/
theorem MapLaws.restrict
    (M : MapLaws IsRootMorphism PlainSiteEquivalent (rootComp hMGU) rootIdent Hom' Same' comp'
      ident' O F) :
    MapLaws IsRootAdmissible PlainSiteEquivalent (rootComp hMGU) rootIdent Hom' Same' comp' ident'
      O F where
  typing hf := M.typing hf.morphism
  congr hf hf' e := M.congr hf.morphism hf'.morphism e
  respects_comp hf hg := M.respects_comp hf.morphism hg.morphism
  respects_ident B := M.respects_ident B

/-- **The factorisation is unique**: a map of the admissible morphisms that respects their equality,
and which, after `N`, is the same as `F` on all morphisms, is the same as `F` on the admissible
ones. -/
theorem MapLaws.factor_unique (L : CategoryLaws Hom' Same' comp' ident')
    (hG : ∀ {A B f f'}, IsRootAdmissible A B f → IsRootAdmissible A B f' →
      PlainSiteEquivalent f f' → Same' (G A B f) (G A B f'))
    (e : ∀ {A B f}, IsRootMorphism A B f → Same' (G A B (rootRetract hMGU A B f)) (F A B f))
    {A B : Formula} {f : RawConstellation signature} (hf : IsRootAdmissible A B f) :
    Same' (G A B f) (F A B f) :=
  L.trans (hG hf (rootRetract_isAdmissible hMGU hf.morphism)
    ((rootRetract_fixed_iff hMGU hf.morphism).mpr hf).symm) (e hf.morphism)

/-- **And every map of the admissible morphisms factors so**: after `N`, it is a map of all
morphisms. -/
theorem MapLaws.extend (L : CategoryLaws Hom' Same' comp' ident')
    (M : MapLaws IsRootAdmissible PlainSiteEquivalent (rootComp hMGU) rootIdent Hom' Same' comp'
      ident' O G) :
    MapLaws IsRootMorphism PlainSiteEquivalent (rootComp hMGU) rootIdent Hom' Same' comp' ident' O
      (fun A B f => G A B (rootRetract hMGU A B f)) where
  typing hf := M.typing (rootRetract_isAdmissible hMGU hf)
  congr hf hf' e := M.congr (rootRetract_isAdmissible hMGU hf) (rootRetract_isAdmissible hMGU hf')
    (rootRetract_congr hMGU e)
  respects_comp hf hg := L.trans
    (M.congr (rootRetract_isAdmissible hMGU (rootComp_isMorphism hMGU hf hg))
      (rootComp_isAdmissible hMGU (rootRetract_isAdmissible hMGU hf)
        (rootRetract_isAdmissible hMGU hg)) (rootRetract_comp hMGU hf hg))
    (M.respects_comp (rootRetract_isAdmissible hMGU hf) (rootRetract_isAdmissible hMGU hg))
  respects_ident B := L.trans
    (M.congr (rootRetract_isAdmissible hMGU (rootIdent_isAdmissible B).morphism)
      (rootIdent_isAdmissible B) ((rootRetract_fixed_iff hMGU
        (rootIdent_isAdmissible B).morphism).mpr (rootIdent_isAdmissible B)))
    (M.respects_ident B)

end Laws

/-! ## Duality -/

section Duality

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A B : Formula} {f : RawConstellation signature}

/-- **`N` commutes with the duality of morphisms**, up to the sites of plain rays. From the
relocation and exchange laws of normalisation. -/
theorem rootDual_rootRetract (hf : IsMorphism A B (0, []) (1, []) f) :
    PlainSiteEquivalent (rootDual (rootRetract hMGU A B f))
      (rootRetract hMGU B.dual A.dual (rootDual f)) := by
  have hf' : IsArrow [(A.dual, (0, [])), (B, (1, []))] f := isMorphism_iff_isArrow.mp hf
  have hswap := rootSwap_moves A.dual B
  have e₁ := (rootRetract_same_norm hMGU hf).relocate rootSwap
  have e₂ := norm_relocate hMGU hf' hswap
  have e₃ := norm_perm hMGU (List.Perm.swap (B, (0, [])) (A.dual, (1, [])) [])
    (hf'.relocate hswap)
  have e₄ := rootRetract_same_norm hMGU (rootDual_isMorphism hf)
  rw [Formula.dual_dual] at e₄
  exact e₁.trans (e₂.symm.trans (e₃.trans e₄.symm))

end Duality

end TranscendentalSyntax.MLL.LocalisedStellar
