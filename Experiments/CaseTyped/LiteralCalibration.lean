import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.LiteralCopyLaw
import Experiments.CaseTyped.DeterminacyCalibration

/-!
# R_c⁺: the literal copy law's calibration

(Module docstring: to be completed.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

/-! ## VDT's padded identity -/

section PaddedIdentity

/-- **VDT's padded identity is #492's** (calibration; ledger G1.D4): `idArrowPadded`, the
`Fixtures` statement's datum, is `calPaddedIdentity`, `CaseTyped.DeterminacyCalibration`'s. -/
theorem idArrowPadded_eq : Fixtures.idArrowPadded = calPaddedIdentity := by
  funext k
  match k with
  | 0 =>
    exact congrArg some (Sigma.ext rfl (heq_of_eq (funext fun j => match j with
      | ⟨0, _⟩ => rfl
      | ⟨1, _⟩ => rfl
      | ⟨2, _⟩ => rfl)))
  | k + 1 => rfl

/-- **The padded identity has a pad** (calibration; ledger G1.D4): its third ray, `l`. -/
theorem not_padFree_idArrowPadded : ¬ PadFree Fixtures.idArrowPadded :=
  fun h => h 0 2 Fixtures.lTerm rfl (plainTerm_branchTerm _)

/-- **The padded identity is R_c-admissible, exhaustive and a member, at every assignment of `2` to
the arrow's atoms** (calibration; ledger G1.D4; VDT report l. 199: "It is a typed, determinate,
exhaustive member"): `calPaddedIdentity_caseArrow`'s argument, at any `κ`, `a`, `b`. -/
theorem idArrowPadded_admissible {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some Fixtures.two) (hb : κ b = some Fixtures.two) :
    RcAdmissible κ (arrowPlacement a b) Fixtures.idArrowPadded ∧
      ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) Fixtures.two
        Fixtures.idArrowPadded ∧
      arrowSequent κ a b Fixtures.idArrowPadded := by
  rw [idArrowPadded_eq]
  have hpads : ∀ r ∈ [branchTerm Branch.left],
      R00Payload genSignature (calCtx Fixtures.two Fixtures.two) r := fun r hr => by
    rw [List.mem_singleton.mp hr]
    exact ⟨plainTerm_branchTerm _, fun y hy => absurd hy
      (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm _) y), noGenCtor_branchTerm _⟩
  have hsh : RcShaped κ (arrowPlacement a b) calPaddedIdentity :=
    rcShaped_calOneStar (Γ := calCtx Fixtures.two Fixtures.two) ha hb
      (.var ⟨rfl, sortInhabited_gen _⟩) (.var ⟨rfl, sortInhabited_gen _⟩) hpads
  have hadm : RcAdmissible κ (arrowPlacement a b) calPaddedIdentity := by
    refine ⟨hsh, fun k s hs Γ _ x τ j _ hx => ?_⟩
    obtain ⟨rfl, rfl⟩ := eq_of_calOneStar hs
    refine ⟨⟨0, by decide⟩, rootSite 0, .var 0, inputSite_arrow_iff.mpr rfl, rfl, ?_⟩
    match j, hx with
    | ⟨0, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨1, _⟩, hx => exact hasVar_of_hasVar_siteRay hx
    | ⟨2, _⟩, hx =>
      exact (Term.ground_iff_forall_not_hasVar.mp (ground_branchTerm .left) x hx).elim
    | ⟨n + 3, hn⟩, _ => exact absurd hn (by simp [calArrowStar])
  have hex : ExhaustiveAt genSignature (arrowLocation κ a b) (rootSite 0) Fixtures.two
      calPaddedIdentity := fun v hv =>
    ⟨0, _, calCtx Fixtures.two Fixtures.two, ⟨0, by decide⟩, .var 0, rfl,
      calArrowStar_typed ha hb (.var ⟨rfl, sortInhabited_gen _⟩)
        (.var ⟨rfl, sortInhabited_gen _⟩) hpads, rfl, fun _ => v, (fun x s hx => by
          unfold calCtx at hx
          split at hx
          · cases hx
            exact hv
          · split at hx
            · cases hx
              exact hv
            · cases hx), rfl⟩
  exact ⟨hadm, hex, (arrowSequent_iff_exhaustiveAt ha hb hsh).mpr hex⟩

/-- **VDT's padded identity, in `⅋` form: its copy composites are `≃_c` and `~E`, but not `~ps`**
(calibration; ledger G1.D4; VDT report ll. 198–205: "(f⅋f)∘δ carries pad(l) twice, δ∘f once";
"The two sides are not ~ps. They are equal up to ~E and ≃_c"): the `⅋` clause of
`Fixtures.fixturePaddedIdentity`. Both composites have executions (`parPair_executions`); every two
are `≃_c`, `R_f` being functional (`copy_law`), `~E`, `f` being literally determinate
(`parPair_erasedEquivalent_iff`), and not `~ps`, `f` having a pad
(`parPair_plainSiteEquivalent_iff`): each pair, not only the composites. -/
theorem idArrowPadded_par (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
        (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
      (∃ E₂, WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
        (parTwice ρ₀ ρ₁ Fixtures.idArrowPadded) E₂) ∧
      ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) Fixtures.idArrowPadded
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ Fixtures.idArrowPadded) E₂ →
        EquivC ((Location.single (rootSite 0) Fixtures.two).union
            ((Location.single (leafSite 3 .left) Fixtures.two).union
              (Location.single (leafSite 3 .right) Fixtures.two))) E₁ E₂ ∧
          LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa Fixtures.two Fixtures.two 0 = some Fixtures.two := rfl
  have hb : calKappa Fixtures.two Fixtures.two 1 = some Fixtures.two := rfl
  obtain ⟨hadm, -, -⟩ := idArrowPadded_admissible ha hb
  have hne : ∃ k, (Fixtures.idArrowPadded k).isSome = true := ⟨0, rfl⟩
  obtain ⟨hE₁, hE₂⟩ := parPair_executions hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb
    hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o
  refine ⟨hE₁, hE₂, fun E₁ E₂ h₁ h₂ => ⟨?_, ?_, fun h => ?_⟩⟩
  · exact (copy_law hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb hadm.toRcShaped hne
      hρ₀i hρ₀o hρ₁i hρ₁o).mpr (functional_of_rcAdmissible ha hb hadm) E₁ E₂ h₁ h₂
  · exact (parPair_erasedEquivalent_iff ha hb hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mpr
      hadm.determinate
  · exact not_padFree_idArrowPadded
      ((parPair_plainSiteEquivalent_iff ha hb hadm.toRcShaped hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mp h).1

end PaddedIdentity

/-! ## DT's `P`: no R_c shape, and no `P × P` -/

section StarP

/-- **The rays of `P`** (calibration; ledger G1.D4): `+i(x)`, then `−o(⋆)` twice. -/
theorem starP_rayRef {j p : Nat} {x : Term signature} (h : Fixtures.starP.rayRef j p = some x) :
    j = 0 ∧ ((p = 0 ∧ x = LocalisedStellar.siteRay true (rootSite 0) X) ∨
      (p = 1 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm) ∨
      (p = 2 ∧ x = LocalisedStellar.siteRay false (rootSite 1) unitTerm)) := by
  have e : Fixtures.starP.rayRef j p = if j = 0 then
      [LocalisedStellar.siteRay true (rootSite 0) X,
        LocalisedStellar.siteRay false (rootSite 1) unitTerm,
        LocalisedStellar.siteRay false (rootSite 1) unitTerm][p]? else none :=
    rayRef_ofList_listStar _ j p
  rw [e] at h
  split at h
  · refine ⟨‹_›, ?_⟩
    match p, h with
    | 0, h => exact .inl ⟨rfl, (Option.some.inj h).symm⟩
    | 1, h => exact .inr (.inl ⟨rfl, (Option.some.inj h).symm⟩)
    | 2, h => exact .inr (.inr ⟨rfl, (Option.some.inj h).symm⟩)
    | n + 3, h => simp at h
  · cases h

/-- **`P` has two rays at its output** (calibration; ledger G1.D4). -/
theorem starP_rayRef_output (p : Fin 2) :
    Fixtures.starP.rayRef 0 (p.val + 1) =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := by
  rw [show Fixtures.starP.rayRef 0 (p.val + 1) = _ from rayRef_ofList_listStar _ 0 (p.val + 1)]
  match p with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- **`P` is not R_c-shaped** (calibration; ledger G1.D4; DT report l. 335, "Beyond R_c shape"): an
R_c-shaped arrow has one ray at its output in each star (`arrow_ray_unique`), and `P` has two. -/
theorem not_rcShaped_starP {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some .one) : ¬ RcShaped κ (arrowPlacement a b) Fixtures.starP := fun hf =>
  absurd (arrow_ray_unique ha hf (starP_rayRef_output 0) (starP_rayRef_output 1)) (by decide)

/-- **`P` is the arrow side of the projections' cut** (calibration; ledger G1.D4): its input at
`(0, [])`, once, and its outputs at `(1, [])`, apart from the cut and from the projections' input;
the hub chains' upstream arrows need no more (`UpArrow`). -/
theorem upArrow_starP : UpArrow (6, []) (0, []) (rootSite 5) Fixtures.starP where
  rays j p x hx := by
    obtain ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ := starP_rayRef hx
    · exact .inl ⟨X, rfl, .var 0⟩
    · exact .inr (.inl ⟨rootSite 1, unitTerm, rfl, InTWith.plainTerm (S := genSignature)
        (V := fun _ _ => False) .unit, by decide, by decide, by decide⟩)
    · exact .inr (.inl ⟨rootSite 1, unitTerm, rfl, InTWith.plainTerm (S := genSignature)
        (V := fun _ _ => False) .unit, by decide, by decide, by decide⟩)
  input j hj := by
    match j, hj with
    | 0, _ => exact ⟨0, X, rayRef_ofList_listStar _ 0 0⟩
    | j + 1, hj => exact absurd hj (by simp [Occurs, Fixtures.starP, Fixtures.stars,
        RawConstellation.ofList])
  uniq j p p' π π' h h' := by
    obtain ⟨-, ⟨rfl, -⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ := starP_rayRef h
    · obtain ⟨-, ⟨rfl, -⟩ | ⟨-, e'⟩ | ⟨-, e'⟩⟩ := starP_rayRef h'
      · rfl
      · cases (LocalisedStellar.siteRay_inj e').1
      · cases (LocalisedStellar.siteRay_inj e').1
    · cases (LocalisedStellar.siteRay_inj e).1
    · cases (LocalisedStellar.siteRay_inj e).1

/-- **There is no `P × P`** (calibration; ledger G1.D4; VDT report l. 220: "The × form is undefined
for P: the joint refinement needs one output per star"), unconditionally: a joint refinement reads
every star of its execution of `P ∘ π₁` as an arrow star, with one ray at the output and pads
besides; but `P ∘ π₁` is a hub chain (`upArrow_starP`), and the class of each of its executions
through `P`'s star, which exists, has both of `P`'s output rays free, unfrozen, so the star of that
class, a variant, has two rays at the output and no arrow shape. -/
theorem not_prodTwice_starP (F : RawConstellation signature) :
    ¬ ProdTwice (.negAtom 0) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3)
      Fixtures.starP F := by
  rintro ⟨G₁, -, hG₁, -, hJR, -⟩
  let H := upChain (a := 0) upArrow_starP ⟨0, rfl⟩ (by decide) (by decide) (by decide)
    plainTerm_pairXY (.var 0)
  obtain ⟨rep, hcs, -, hcov, hvar⟩ := hG₁
  have hθ : ∃ θ, H.C.ChainSolves θ (H.key (2 * 0 + 1)) :=
    H.exists_chainSolves_key (upCut_isSome_arrow (j := 0) rfl)
      (show H.C.slot (2 * 0 + 1) = 0 from rfl)
      (α := Term.var) (β := fun _ => X) fun p t q u hR hL => by
        have hR' := upChain_rPort_arrow.mp hR
        obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
        obtain ⟨-, ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩⟩ := starP_rayRef hR'
        · rw [(LocalisedStellar.siteRay_inj e).2.2]
          rfl
        · cases (LocalisedStellar.siteRay_inj e).1
        · cases (LocalisedStellar.siteRay_inj e).1
  obtain ⟨o, l, hl⟩ := H.exists_occurrence_of_key hcs hcov (upCut_isSome_arrow (j := 0) rfl)
    (show H.C.slot (2 * 0 + 1) = 0 from rfl) hθ
  obtain ⟨u, hu⟩ := hvar o
  have hsat := (hcs o).2
  have hcut : ¬ cutSites (.negAtom 0) (6, []) (0, []) (rootSite 1) := fun hc =>
    hc.elim (show rootSite 1 ≠ rootSite 6 by decide) (show rootSite 1 ≠ rootSite 0 by decide)
  -- the output star has a ray `−o(⋆)` for each of `P`'s outputs, at distinct positions
  have hout : ∀ p : Fin 2, ∃ j,
      ((rep o).freePortAt u (cutSites (.negAtom 0) (6, []) (0, [])) j).2.val = p.val + 1 ∧
      ((rep o).outputStar u (cutSites (.negAtom 0) (6, []) (0, []))).2 j =
        LocalisedStellar.siteRay false (rootSite 1) unitTerm := by
    intro p
    have hr : (projCut 0 false Fixtures.starP).rayRef ((rep o).map.vertex l.v₀) (p.val + 1) =
        some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := by
      rw [hl]
      exact (upCut_rayRef_arrow 0 (p.val + 1)).trans (starP_rayRef_output p)
    obtain ⟨i, hi, hix⟩ := (rep o).exists_port_of_rayRef l.v₀ hr
    have hq : (⟨l.v₀, i⟩ : (rep o).Port) ∈ (rep o).freePorts := by
      refine (l.mem_freePorts_iff hsat).mpr (.inl ⟨rfl, fun t ht => ?_⟩)
      rw [hl] at ht
      have ht' := upChain_rPort_arrow.mp ht
      rw [hi, starP_rayRef_output p] at ht'
      cases (LocalisedStellar.siteRay_inj (Option.some.inj ht')).1
    obtain ⟨j, hj⟩ := (rep o).exists_freePortAt u (cutSites (.negAtom 0) (6, []) (0, [])) hq
    refine ⟨j, by rw [hj]; exact hi, ?_⟩
    rw [LinkDiagram.outputStar_apply, hj, LinkDiagram.outputRay_eq]
    dsimp only
    rw [hix, LocalisedStellar.subst_siteRay, subst_unitTerm]
    exact freezeRay_siteRay hcut (InTWith.plainTerm (S := genSignature) (V := fun _ _ => False)
      .unit)
  obtain ⟨j₁, hj₁, hr₁⟩ := hout 0
  obtain ⟨j₂, hj₂, hr₂⟩ := hout 1
  have hne : j₁ ≠ j₂ := fun e => by
    rw [e, hj₂] at hj₁
    cases hj₁
  obtain ⟨π, t, p₀, q₀, hp₀, -, hplain⟩ := hJR o
  obtain ⟨e, ν, hν⟩ := hu.symm
  have hray : ∀ {j}, ((rep o).outputStar u (cutSites (.negAtom 0) (6, []) (0, []))).2 j =
      LocalisedStellar.siteRay false (rootSite 1) unitTerm →
      (G₁.starAt o).2 (e.forward j) =
        LocalisedStellar.siteRay false (rootSite 1) (Term.rename ν.forward unitTerm) := fun h => by
    rw [← hν, h, LocalisedStellar.rename_siteRay]
  have hnp : ∀ {j}, ((rep o).outputStar u (cutSites (.negAtom 0) (6, []) (0, []))).2 j =
      LocalisedStellar.siteRay false (rootSite 1) unitTerm → e.forward j ≠ p₀ := fun h e' => by
    have h' := hray h
    rw [e', hp₀] at h'
    cases (LocalisedStellar.siteRay_inj h').1
  have hinj : e.forward j₁ ≠ e.forward j₂ := fun h' => hne (by
    have := congrArg e.backward h'
    rwa [e.leftInv, e.leftInv] at this)
  rcases Decidable.em (e.forward j₁ = q₀) with h₁ | h₁
  · have hpl := hplain (e.forward j₂) (hnp hr₂) (fun h₂ => hinj (h₁.trans h₂.symm))
    rw [hray hr₂] at hpl
    exact LocalisedStellar.siteRay_not_plain hpl
  · have hpl := hplain (e.forward j₁) (hnp hr₁) h₁
    rw [hray hr₁] at hpl
    exact LocalisedStellar.siteRay_not_plain hpl

/-- **`P` is typed with finite support at `{i : 1, o : 1}`** (calibration; ledger G1.D4): `x : 1`
at the input and `⋆` at the outputs. -/
theorem universeOne_starP :
    UniverseOne (Fixtures.locIO (S := genSignature) .one .one) Fixtures.starP := by
  refine ⟨fun k s hs => ?_, 1, fun i hi => ?_⟩
  · match k, hs with
    | 0, hs =>
      have e : Fixtures.starP 0 = some (listStar [LocalisedStellar.siteRay true (rootSite 0) X,
          LocalisedStellar.siteRay false (rootSite 1) unitTerm,
          LocalisedStellar.siteRay false (rootSite 1) unitTerm]) := rfl
      obtain rfl := Option.some.inj (e.symm.trans hs)
      refine ⟨fun n => if n = 0 then some .one else none, fun i => ?_⟩
      match i with
      | ⟨0, _⟩ => exact .inl ⟨true, rootSite 0, X, rfl, .inl rfl,
          .inl ⟨.one, union_single_sortAt_left, .var ⟨rfl, sortInhabited_gen _⟩⟩⟩
      | ⟨1, _⟩ => exact .inl ⟨false, rootSite 1, unitTerm, rfl, .inr rfl,
          .inl ⟨.one, union_single_sortAt_right (by decide), .unit⟩⟩
      | ⟨2, _⟩ => exact .inl ⟨false, rootSite 1, unitTerm, rfl, .inr rfl,
          .inl ⟨.one, union_single_sortAt_right (by decide), .unit⟩⟩
    | k + 1, hs => simp [Fixtures.starP, Fixtures.stars, RawConstellation.ofList] at hs
  · match i, hi with
    | 0, _ => exact Nat.zero_lt_one
    | i + 1, hi => simp [Fixtures.starP, Fixtures.stars, RawConstellation.ofList] at hi

/-- **`P` fails H3_c against `[−i(⋆)] ⊎ ε`, at every location** (calibration; ledger G1.D4; VDT
report l. 219: "Against [−i(⋆)]⊎ε, the consumer's ray has two partners, so H3_c fails"),
independently of `HMGU`: the consumer's ray `+o(w)` faces both of `P`'s rays `−o(⋆)` in its one
star, whose payloads unify, against H3_c's (iii). -/
theorem not_h3c_starP (L : Location genSignature) :
    ¬ H3c L Fixtures.starP Fixtures.pointDiscardTest := by
  intro h
  have hX : (pairUnion Fixtures.starP Fixtures.pointDiscardTest).rayRef 3 0 =
      some (LocalisedStellar.siteRay true (rootSite 1) X) := rfl
  have h₁ : (pairUnion Fixtures.starP Fixtures.pointDiscardTest).rayRef 0 1 =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := rfl
  have h₂ : (pairUnion Fixtures.starP Fixtures.pointDiscardTest).rayRef 0 2 =
      some (LocalisedStellar.siteRay false (rootSite 1) unitTerm) := rfl
  have hd : DualC L (LocalisedStellar.siteRay true (rootSite 1) X)
      (LocalisedStellar.siteRay false (rootSite 1) unitTerm) :=
    ⟨true, rootSite 1, X, unitTerm, rfl, rfl, .var 0,
      InTWith.plainTerm (S := genSignature) (V := fun _ _ => False) .unit,
      .inr ⟨fun _ => unitTerm, Term.var, (subst_unitTerm Term.var).symm⟩⟩
  exact absurd (h.oneRayPerStar 3 0 0 1 2 ⟨_, _, hX, h₁, hd⟩ ⟨_, _, hX, h₂, hd⟩) (by decide)

/-- **`P` fails `P_sh` against `[−i(⋆)] ⊎ ε`** (calibration; ledger G1.D4): the pole needs H3_c. -/
theorem not_psh_starP :
    ¬ PSh (Fixtures.locIO (S := genSignature) .one .one) Fixtures.starP Fixtures.pointDiscardTest :=
  fun h => not_h3c_starP _ h.1.core.h3c

/-- **The point `[−i(⋆)]` is a member of `⟦1⟧`** (calibration; ledger G1.D4): a basis point is in
the biorthogonal of the basis, by the polar Galois connection (`polarGalois_holds`). -/
theorem point_caseType_one :
    caseType (S := genSignature) .one (rootSite 0) (point (rootSite 0) unitTerm) := by
  have hG := polarGalois_holds genSignature (Location.single (rootSite 0) .one)
  have hA : ∀ M, basisPoints genSignature .one (rootSite 0) M →
      MemberUniverse (Location.single (S := genSignature) (rootSite 0) .one) M := by
    rintro _ ⟨v, hv, rfl⟩
    exact universeOne_point (isValue_iff_inT_none.mp hv)
  exact (hG.2.2.1 _ _ hA fun T hT => hG.1 _ T hT).mpr (fun T hT => hT) _
    ⟨unitTerm, .unit, rfl⟩

/-- **`[−i(⋆)] ⊎ ε` is a sequent test of `⊢ 1^⊥, 1`** (calibration; ledger G1.D4; VDT report
l. 219): a point of `⟦1⟧` and the co-point `ε` (`discardStar_coPoints`), in B18's shape
(`arrowSequentTests_holds`). -/
theorem placedTestsC_pointDiscardTest {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some .one) (hb : κ b = some .one) :
    placedTestsC κ (arrowPlacement a b) Fixtures.pointDiscardTest :=
  (arrowSequentTests_holds genSignature κ a b .one .one (fun _ => sortInhabited_gen _) ha hb
    _).mpr ⟨_, _, point_caseType_one, discardStar_coPoints (sortInhabited_gen _), rfl⟩

/-- **`P` is no member of `⊢ 1^⊥, 1`** (calibration; ledger G1.D4; DT report l. 83, "It ... is not
a member"): it fails the sequent test `[−i(⋆)] ⊎ ε` by H3_c (`not_h3c_starP`). -/
theorem not_arrowSequent_starP {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
    (ha : κ a = some .one) (hb : κ b = some .one) : ¬ arrowSequent κ a b Fixtures.starP :=
  fun h => not_h3c_starP _ (h.2 _ (placedTestsC_pointDiscardTest ha hb)).1.core.h3c

end StarP

/-! ## Regression: a fresh output of a singleton type -/

/-- **A singleton-type fresh output: its copy pairs are `≃_c` but neither `~E` nor `~ps`**
(calibration; ledger G1.D4; the review of #493, §3: "A variable permutation cannot identify the
two fresh images that the pre-copy side separates", at a singleton sort too; the review of #490's
suite, "a singleton-sort fresh output (observational copy yes but literal determinacy no)"):
`[+i(x), −o(v)]` at `1 → 1`, with principal unifiers. Both composites have executions; every two
are `≃_c` (`calFreshArrow_unit`), and no two are `~E`, nor `~ps`, since the arrow is not literally
determinate (`parPair_erasedEquivalent_iff`, `parPair_plainSiteEquivalent_iff`), although the
fresh variable `v` has one value. -/
theorem calFreshArrow_literal (hMGU : HMGU) {ρ₀ ρ₁ : SiteRelocation}
    (hρ₀i : ρ₀.map (rootSite 0) = leafSite 5 .left)
    (hρ₀o : ρ₀.map (rootSite 1) = leafSite 3 .left)
    (hρ₁i : ρ₁.map (rootSite 0) = leafSite 5 .right)
    (hρ₁o : ρ₁.map (rootSite 1) = leafSite 3 .right) :
    (∃ E₁, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
        (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁) ∧
      (∃ E₂, WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
        (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
        (parTwice ρ₀ ρ₁ calFreshArrow) E₂) ∧
      ∀ E₁ E₂, WiredCutExecution (.negAtom 1) (1, []) (2, []) calFreshArrow
          (copyStar (rootSite 2) (leafSite 3 .left) (leafSite 3 .right)) E₁ →
        WiredCutExecution (.par (.negAtom 0) (.negAtom 0)) (4, []) (5, [])
          (copyStar (rootSite 0) (leafSite 4 .left) (leafSite 4 .right))
          (parTwice ρ₀ ρ₁ calFreshArrow) E₂ →
        EquivC ((Location.single (S := genSignature) (rootSite 0) .one).union
            ((Location.single (S := genSignature) (leafSite 3 .left) .one).union
              (Location.single (S := genSignature) (leafSite 3 .right) .one))) E₁ E₂ ∧
          ¬ LocalisedStellar.ErasedEquivalent E₁ E₂ ∧
          ¬ LocalisedStellar.PlainSiteEquivalent E₁ E₂ := by
  have ha : calKappa .one .one 0 = some (CaseSort.one : CaseSort genSignature.Base) := rfl
  have hb : calKappa .one .one 1 = some (CaseSort.one : CaseSort genSignature.Base) := rfl
  have hf := calFreshArrow_rcShaped .one
  have hne : ∃ k, (calFreshArrow k).isSome = true := ⟨0, rfl⟩
  obtain ⟨hE₁, hE₂⟩ := parPair_executions hMGU SortOracle.gen SortCode.gen sortInhabited_gen ha hb
    hf hne hρ₀i hρ₀o hρ₁i hρ₁o
  refine ⟨hE₁, hE₂, fun E₁ E₂ h₁ h₂ => ⟨(calFreshArrow_unit hMGU hρ₀i hρ₀o hρ₁i hρ₁o).1 E₁ E₂ h₁ h₂,
    fun h => ?_, fun h => ?_⟩⟩
  · exact not_determinate_calFreshArrow
      ((parPair_erasedEquivalent_iff ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mp h)
  · exact not_determinate_calFreshArrow
      ((parPair_plainSiteEquivalent_iff ha hb hf hne hρ₀i hρ₀o hρ₁i hρ₁o h₁ h₂).mp h).2

end TranscendentalSyntax.MLL.CaseTyped
