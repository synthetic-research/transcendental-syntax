import Experiments.CaseTyped.Naturals.Conservativity
import Experiments.CaseTyped.Naturals.Constructors
import Experiments.CaseTyped.Members
import Experiments.CaseTyped.ErasureInvariance

/-!
# R_c⁺ with N: where the new constructor codes stand, conservativity's calibration

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the calibration that the review of #506 asks
for with conservativity (issuecomment-7339544419, its P2: "conservativity fixtures for new
constructor codes in old R00 payloads, pads and incompatible generated-type positions; R00 payloads
can interact unlike inert pads"). The codes are N's: `z` has the symbol `14` and `s` the symbol `16`
(`NatCtor.code`, `baseSymbol`), plain symbols of R00's signature, which the base keeps out of no R00
position (`NoGenCtor` excludes the generated constructors only).

**What it proves**, each in the base (`genSignature`) and in N's signature at the same generated
location (`liftGenLocation natSignature`), the second through `conservativeVerdicts_at`:
- *R00 payloads interact, and the verdict reads their codes* (`r00Code_typed`, `r00Code_links`,
  `r00Code_verdicts`): at the R00 site `r = (2, [])`, the point `[−r(z)]` and the consumers
  `[+r(x)]` and `[+r(s(z))]` are typed in both signatures; `[−r(z)]` links to `[+r(x)]` and the
  pair passes, while it has no link to `[+r(s(z))]`, `z` and `s(z)` not unifying, and that pair
  fails.
- *Pads are inert* (`pad_no_partner`, `paddedPoint_verdict`, `paddedPoint_codes`,
  `paddedPoint_equivC`, `paddedPoint_codes_equivC`): a pad has no partner under `D_c` at any
  location, and at `{o : 1}`, `o = (1, [])`, the point `[−o(⋆), c]` with a closed pad `c` passes
  `ε = [+o(x)]` whatever the pad's code, `z` or `s(z)`, as `[−o(⋆)]` does: `~E` erases the pad.
  After the review of #509 (issuecomment-7342955052, item 5), the full statement: two differently
  padded points are `≃_c`, the same verdict against every interface test, in both signatures.
- *Generated-type positions reject the codes* (`genPosition_rejects`): `z` is in no `T_1` and
  `inl(z)` in no `T_{1+1}`, under any sort context, in either signature; so the point `[−o(z)]`
  fails every test at `{o : 1}`, in both.

**Source contract.** IF report §1.11, ll. 423–426, IK report §1.9, ll. 443–444, and VIF report
§1.8, ll. 241–244, argue conservativity by excluding the codes from finite-type and R00 sites, "pads
included" (VIF); the Lean reading lets them stand at R00 positions and in pads (#506's reading
choice, "Pads"; `CaseTyped.Sorts`, `NoGenCtor`), in both signatures alike. These fixtures pin what
each kind of position does with them, as the review of #506 asks (its P2).

**What is not claimed.** That the sources compute these pairs: they are the review's calibration of
the Lean reading, not script verdicts.

**Choice.** `paddedPoint_verdict`, `paddedPoint_codes`, `paddedPoint_equivC` and
`paddedPoint_codes_equivC` use `Classical.choice`, through R00's erasure `~E`
(`LocalisedStellar.erasePlain`, `forgetSite`). The rest uses none.

**Ledger** (plan §4). Scope: naturals. Calibrations (kind calibration): the data `r00CodeLocation`,
`r00CodeSite`, `r00CodePoint`, `r00VarConsumer`, `r00SuccConsumer` and `paddedPoint`, and the
theorems above (G3.IC, proved). Support, proved: `noGenCtor_ctorTerm`, `noGenCtor_zeroTerm`,
`noGenCtor_succTerm`, `typed_oneRay_r00` and `not_inTWith_one_baseSymbol` (S0.universe, S0.sorts).

**Imports.** `CaseTyped.Naturals.Conservativity` (`conservativeVerdicts_at`,
`conservativeEquivC_at`);
`CaseTyped.Naturals.Constructors`, for N's values and constructors (`isValue_zeroTerm`,
`inTWith_succTerm`, `zeroTerm_ne_succTerm`); `CaseTyped.Members`,
for `not_shadowClassCount_one_of_isolated`, and through it `CaseTyped.Roles` (the one-edge diagram
of a point and a consumer, `pointConsumerDiagram`, `shadowEquiv_pointConsumerDiagram`,
`h3c_point_consumer`, `partnerC_point_consumer`, `psh_point_discardStar`, `typed_point`,
`typed_discardStar`) and `CaseTyped.Grounding` (`noGenCtor_branchTerm`);
`CaseTyped.ErasureInvariance`, for `psh_iff_of_erasedEquivalent` and `equivC_of_erasedEquivalent`.
No calibration module of the base is imported.
-/

namespace TranscendentalSyntax.MLL.CaseTyped.Naturals

open SourceStellar

/-! ## Closed payloads with the new codes -/

/-- (support; ledger S0.universe) -/
theorem noGenCtor_ctorTerm {f : Nat} {u : Term signature} (hf : ¬ IsGenSymbol f)
    (hu : NoGenCtor u) : NoGenCtor (ctorTerm f u) :=
  ⟨hf, fun _ => hu⟩

/-- **`z` has no generated constructor** (support; ledger S0.universe). -/
theorem noGenCtor_zeroTerm : NoGenCtor zeroTerm :=
  noGenCtor_ctorTerm (fun ⟨g, hg⟩ => GenCtor.symbol_ne_baseSymbol g _ hg) (noGenCtor_branchTerm _)

/-- **`s(t)` has no generated constructor when `t` has none** (support; ledger S0.universe). -/
theorem noGenCtor_succTerm {t : Term signature} (h : NoGenCtor t) : NoGenCtor (succTerm t) :=
  noGenCtor_ctorTerm (fun ⟨g, hg⟩ => GenCtor.symbol_ne_baseSymbol g _ hg) h

/-- **A one-ray constellation is typed when its ray is** (support; ledger S0.universe). -/
theorem typed_oneRay_r00 {S : SortSignature} {L : Location S} {b : Bool} {ℓ : StableSite}
    {t : Term signature} {Γ : SortCtx S} (h : RayTyped S L Γ (LocalisedStellar.siteRay b ℓ t)) :
    UniverseOne L (LocalisedStellar.oneRay b ℓ t) := by
  refine ⟨fun k s hs => ?_, 1, fun n hn => ?_⟩
  · cases k with
    | zero =>
        cases hs
        exact ⟨Γ, fun _ => h⟩
    | succ k => cases hs
  · have := RawConstellation.ofList_isSome_iff.mp hn
    simp at this
    omega

/-- **No term with a base constructor's symbol at its head is in `T_1`** (support; ledger S0.sorts):
`T_1` is `{⋆}` and its variables. -/
theorem not_inTWith_one_baseSymbol {S : SortSignature} {V : Nat → CaseSort S.Base → Prop}
    {k : Nat} {u : Term signature} : ¬ InTWith S V .one (ctorTerm (baseSymbol k) u) := by
  intro h
  rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨_, _, -, -, he, -⟩
  · exact GenCtor.symbol_ne_baseSymbol _ _ e.symm
  · exact GenCtor.symbol_ne_baseSymbol _ _ e.symm
  · exact GenCtor.symbol_ne_baseSymbol _ _ e.symm
  · exact GenCtor.symbol_ne_baseSymbol _ _ e.symm
  · cases he

/-! ## R00 payloads: they interact, and the verdict reads their codes -/

/-- **The R00 site `r = (2, [])`** (calibration; ledger G3.IC). -/
def r00CodeSite : StableSite := rootSite 2

/-- **The location `{r}`, one R00 site** (calibration; ledger G3.IC). -/
def r00CodeLocation : Location genSignature := Location.r00 r00CodeSite

/-- **The point `[−r(z)]`, the code of `z` in an R00 payload** (calibration; ledger G3.IC). -/
def r00CodePoint : RawConstellation signature := point r00CodeSite zeroTerm

/-- **The consumer `[+r(x)]`** (calibration; ledger G3.IC). -/
def r00VarConsumer : RawConstellation signature := consumer r00CodeSite X

/-- **The consumer `[+r(s(z))]`** (calibration; ledger G3.IC). -/
def r00SuccConsumer : RawConstellation signature := consumer r00CodeSite (succTerm zeroTerm)

/-- (support; ledger S0.universe) -/
private theorem r00Payload_none {S : SortSignature} {t : Term signature} (hp : PlainTerm t)
    (hn : NoGenCtor t) : R00Payload S (fun _ => none) t :=
  ⟨hp, fun _ _ => rfl, hn⟩

/-- (support; ledger S0.universe) -/
private theorem rayTyped_r00 {S : SortSignature} {L : Location S} {b : Bool} {t : Term signature}
    (hs : L.sites r00CodeSite) (hn : L.sortAt r00CodeSite = none) (hp : PlainTerm t)
    (hg : NoGenCtor t) :
    RayTyped S L (fun _ => none) (LocalisedStellar.siteRay b r00CodeSite t) :=
  .inl ⟨b, r00CodeSite, t, rfl, hs, .inr ⟨hn, r00Payload_none hp hg⟩⟩

private theorem plainTerm_zeroTerm : PlainTerm zeroTerm :=
  plainTerm_ctorTerm (plainTerm_branchTerm _)

private theorem plainTerm_succZero : PlainTerm (succTerm zeroTerm) :=
  plainTerm_ctorTerm plainTerm_zeroTerm

private theorem ground_zeroTerm : Term.Ground zeroTerm :=
  ground_of_isValue isValue_zeroTerm

private theorem ground_succZero : Term.Ground (succTerm zeroTerm) :=
  ground_of_isValue (inTWith_succTerm isValue_zeroTerm)

/-- **`[−r(z)]`, `[+r(x)]` and `[+r(s(z))]` are typed at `{r}`, in the base and in N's signature**
(calibration; ledger G3.IC): an R00 payload is plain, with no sorted variable and no generated
constructor, and `z` and `s` are base constructors. -/
theorem r00Code_typed :
    (UniverseOne r00CodeLocation r00CodePoint ∧ UniverseOne r00CodeLocation r00VarConsumer ∧
      UniverseOne r00CodeLocation r00SuccConsumer) ∧
    (UniverseOne (liftGenLocation natSignature r00CodeLocation) r00CodePoint ∧
      UniverseOne (liftGenLocation natSignature r00CodeLocation) r00VarConsumer ∧
      UniverseOne (liftGenLocation natSignature r00CodeLocation) r00SuccConsumer) := by
  have h₁ : ∀ {S : SortSignature} {L : Location S}, L.sites r00CodeSite →
      L.sortAt r00CodeSite = none →
      UniverseOne L r00CodePoint ∧ UniverseOne L r00VarConsumer ∧
        UniverseOne L r00SuccConsumer := fun hs hn =>
    ⟨typed_oneRay_r00 (rayTyped_r00 hs hn plainTerm_zeroTerm noGenCtor_zeroTerm),
      typed_oneRay_r00 (rayTyped_r00 hs hn plainTerm_X trivial),
      typed_oneRay_r00 (rayTyped_r00 hs hn plainTerm_succZero
        (noGenCtor_succTerm noGenCtor_zeroTerm))⟩
  exact ⟨h₁ rfl rfl, h₁ rfl rfl⟩

/-- **The links of the code `z` at an R00 site** (calibration; ledger G3.IC): `−r(z)` is dual to
`+r(x)`, the payloads unifying, and not to `+r(s(z))`, the codes of `z` and `s` clashing; so an R00
payload interacts, as no pad does (`pad_no_partner`). The duality reads no signature: the same
holds at the lifted location (`dualC_eq_of_caseTyped`). -/
theorem r00Code_links :
    DualC r00CodeLocation (LocalisedStellar.siteRay false r00CodeSite zeroTerm)
        (LocalisedStellar.siteRay true r00CodeSite X) ∧
      ¬ DualC r00CodeLocation (LocalisedStellar.siteRay false r00CodeSite zeroTerm)
        (LocalisedStellar.siteRay true r00CodeSite (succTerm zeroTerm)) := by
  refine ⟨⟨false, r00CodeSite, zeroTerm, X, rfl, rfl, plainTerm_zeroTerm, plainTerm_X,
    .inr ⟨fun _ => zeroTerm, fun _ => zeroTerm, ?_⟩⟩, ?_⟩
  · exact Term.subst_of_ground ground_zeroTerm _
  · rintro ⟨b, ℓ, t, u, hx, hy, -, -, hc⟩
    obtain ⟨rfl, rfl, rfl⟩ := LocalisedStellar.siteRay_inj hx
    obtain ⟨-, -, rfl⟩ := LocalisedStellar.siteRay_inj hy
    rcases hc with ⟨τ, -, hτ⟩ | hu
    · cases hτ
    · obtain ⟨α, hα⟩ := (LocalisedStellar.unifiable_ground_iff ground_succZero).mp hu
      exact zeroTerm_ne_succTerm _ ((Term.subst_of_ground ground_zeroTerm α).symm.trans hα)

/-- **`[−r(z)]` passes `[+r(x)]`** (support; ledger G3.IC): the one-edge diagram, as for `ε`
(`psh_point_discardStar`), here at an R00 site. -/
private theorem psh_r00CodePoint_var : PSh r00CodeLocation r00CodePoint r00VarConsumer := by
  have hlink := r00Code_links.1
  have hone : ShadowClassCount r00CodeLocation r00CodePoint r00VarConsumer 1 :=
    ⟨fun _ => pointConsumerDiagram hlink,
      fun _ => ⟨pointConsumerDiagram_correct hlink, pointConsumerDiagram_saturated hlink⟩,
      fun i j _ => Fin.ext (by have := i.isLt; have := j.isLt; omega),
      fun δ hδ => ⟨⟨0, Nat.one_pos⟩, shadowEquiv_pointConsumerDiagram hlink δ hδ.2⟩⟩
  exact ⟨⟨⟨r00Code_typed.1.1, r00Code_typed.1.2.1, h3c_point_consumer⟩, 1, hone⟩, hone⟩

/-- **`[−r(z)]` fails `[+r(s(z))]`** (support; ledger G3.IC): no ray has a partner, so each star
is a correct saturated diagram of its own, the consumer's apart from the point's. -/
private theorem not_psh_r00CodePoint_succ :
    ¬ PSh r00CodeLocation r00CodePoint r00SuccConsumer := by
  have hno : ∀ k p j q, ¬ PartnerC r00CodeLocation (pairUnion r00CodePoint r00SuccConsumer)
      k p j q := by
    intro k p j q h
    obtain ⟨-, -, hkj⟩ := partnerC_point_consumer h
    obtain ⟨x, y, hx, hy, hd⟩ := h
    have hp := (partnerC_point_consumer ⟨x, y, hx, hy, hd⟩).1
    have hq := (partnerC_point_consumer ⟨x, y, hx, hy, hd⟩).2.1
    subst hp hq
    rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases hx
      cases hy
      exact r00Code_links.2 hd
    · cases hx
      cases hy
      exact r00Code_links.2 hd.symm
  have hR : LinkEdge (pairUnion r00CodePoint r00SuccConsumer) (DualC r00CodeLocation) → False :=
    fun d => hno _ _ _ _ ⟨_, _, d.left.rayRef_eq, d.right.rayRef_eq, d.link⟩
  have h0 : Occurs (pairUnion r00CodePoint r00SuccConsumer) 0 := rfl
  have h1 : Occurs (pairUnion r00CodePoint r00SuccConsumer) 1 := rfl
  rintro ⟨-, hone⟩
  exact not_shadowClassCount_one_of_isolated h1 (fun p m q => hno 1 p m q)
    (fun d h => by rcases h with ⟨-, ⟨τ, -, hτ⟩, -⟩ | ⟨-, ⟨τ, -, hτ⟩, -⟩ <;> cases hτ)
    (LinkDiagram.single _ _ 0 h0) (LinkDiagram.single_correctSaturated hR 0 h0)
    (fun _ => Nat.zero_ne_one) hone

/-- **The verdicts at `{r}` read the codes, the same in both signatures** (calibration; ledger
G3.IC; the review of #506, its P2, "R00 payloads can interact"): `[−r(z)]` passes `[+r(x)]` and
fails `[+r(s(z))]`, in the base and, at the lifted location, in N's signature
(`conservativeVerdicts_at`). -/
theorem r00Code_verdicts :
    (PSh r00CodeLocation r00CodePoint r00VarConsumer ∧
      ¬ PSh r00CodeLocation r00CodePoint r00SuccConsumer) ∧
    (PSh (liftGenLocation natSignature r00CodeLocation) r00CodePoint r00VarConsumer ∧
      ¬ PSh (liftGenLocation natSignature r00CodeLocation) r00CodePoint r00SuccConsumer) :=
  ⟨⟨psh_r00CodePoint_var, not_psh_r00CodePoint_succ⟩,
    ⟨(conservativeVerdicts_at natSignature _ _ _).mpr psh_r00CodePoint_var,
      fun h => not_psh_r00CodePoint_succ ((conservativeVerdicts_at natSignature _ _ _).mp h)⟩⟩

/-! ## Pads: inert -/

/-- **A pad has no partner** (calibration; ledger G3.IC): `D_c` links site rays only, at every
location of every signature, whatever the pad's code. -/
theorem pad_no_partner {S : SortSignature} (L : Location S) {c : Term signature}
    (hc : PlainTerm c) (r : Term signature) : ¬ DualC L c r ∧ ¬ DualC L r c := by
  constructor
  · rintro ⟨b, ℓ, t, u, hx, -, -⟩
    exact LocalisedStellar.siteRay_not_plain (hx ▸ hc)
  · rintro ⟨b, ℓ, t, u, -, hy, -⟩
    exact LocalisedStellar.siteRay_not_plain (hy ▸ hc)

/-- **The point `[−o(⋆), c]` of `1`, with the pad `c`** (calibration; ledger G3.IC), at
`o = (1, [])`. -/
def paddedPoint (c : Term signature) : RawConstellation signature :=
  RawConstellation.ofList [listStar [LocalisedStellar.siteRay false (rootSite 1) unitTerm, c]]

/-- (support; ledger G3.IC) `~E` erases the pad. -/
private theorem erasePlain_paddedPoint {c : Term signature} (hc : PlainTerm c) :
    LocalisedStellar.erasePlain (paddedPoint c) =
      LocalisedStellar.erasePlain (point (rootSite 1) unitTerm) := by
  funext k
  cases k with
  | zero =>
      show some (listStar ((List.ofFn (listStar
          [LocalisedStellar.siteRay false (rootSite 1) unitTerm, c]).2).filter _)) =
        some (listStar ((List.ofFn (unaryStar
          (LocalisedStellar.siteRay false (rootSite 1) unitTerm)).2).filter _))
      rw [LocalisedStellar.ofFn_listStar, ← listStar_singleton, LocalisedStellar.ofFn_listStar]
      simp [LocalisedStellar.siteRay_not_plain, hc]
  | succ k => rfl

/-- **A closed pad changes no verdict, at `{o : 1}`, in either signature** (calibration; ledger
G3.IC; the review of #506, its P2, "inert pads"): with a pad `c`, plain, closed and with no
generated constructor, whatever its code, the point `[−o(⋆), c]` is typed and passes `ε`, as
`[−o(⋆)]` does, `~E` erasing the pad (`psh_iff_of_erasedEquivalent`); and so at the lifted
location. -/
theorem paddedPoint_verdict {c : Term signature} (hc : PlainTerm c) (hn : NoGenCtor c)
    (hcl : ∀ x, ¬ c.HasVar x) :
    PSh Fixtures.locUnit (paddedPoint c) (discardStar (rootSite 1)) ∧
      PSh (liftGenLocation natSignature Fixtures.locUnit) (paddedPoint c)
        (discardStar (rootSite 1)) := by
  have hinh : SortInhabited genSignature .one := sortInhabited_gen _
  have hT : Typed genSignature Fixtures.locUnit (paddedPoint c) := by
    intro k s hs
    cases k with
    | zero =>
        cases hs
        refine ⟨fun _ => none, fun i => ?_⟩
        match i with
        | ⟨0, _⟩ => exact .inl ⟨false, rootSite 1, unitTerm, rfl, rfl,
            .inl ⟨.one, rfl, InTWith.unit⟩⟩
        | ⟨1, _⟩ => exact .inr ⟨hc, fun x hx => absurd hx (hcl x), hn⟩
    | succ k => cases hs
  have hE : LocalisedStellar.ErasedEquivalent (paddedPoint c) (point (rootSite 1) unitTerm) := by
    unfold LocalisedStellar.ErasedEquivalent
    rw [erasePlain_paddedPoint hc]
    exact LocalisedStellar.PlainSiteEquivalent.refl _
  have hP : PSh Fixtures.locUnit (paddedPoint c) (discardStar (rootSite 1)) :=
    (psh_iff_of_erasedEquivalent hT (typed_discardStar hinh) (typed_point (τ := .one)
      (Γ := fun _ => none) InTWith.unit) (typed_discardStar hinh) hE
      (LocalisedStellar.ErasedEquivalent.refl _)).mpr
      (psh_point_discardStar hinh (Γ := fun _ => none) InTWith.unit)
  exact ⟨hP, (conservativeVerdicts_at natSignature _ _ _).mpr hP⟩

/-- **With the pad `z` or the pad `s(z)`, the point passes `ε`** (calibration; ledger G3.IC): both
points pass `ε` at `{o : 1}`, in both signatures. This states the discard verdict alone (the review
of #509, issuecomment-7342955052, item 5); that the two points have the same verdict against every
interface test, a pad's code being invisible to the pole, is `paddedPoint_codes_equivC`. -/
theorem paddedPoint_codes :
    (PSh Fixtures.locUnit (paddedPoint zeroTerm) (discardStar (rootSite 1)) ∧
      PSh (liftGenLocation natSignature Fixtures.locUnit) (paddedPoint zeroTerm)
        (discardStar (rootSite 1))) ∧
    (PSh Fixtures.locUnit (paddedPoint (succTerm zeroTerm)) (discardStar (rootSite 1)) ∧
      PSh (liftGenLocation natSignature Fixtures.locUnit) (paddedPoint (succTerm zeroTerm))
        (discardStar (rootSite 1))) :=
  ⟨paddedPoint_verdict plainTerm_zeroTerm noGenCtor_zeroTerm
      (Term.ground_iff_forall_not_hasVar.mp ground_zeroTerm),
    paddedPoint_verdict plainTerm_succZero (noGenCtor_succTerm noGenCtor_zeroTerm)
      (Term.ground_iff_forall_not_hasVar.mp ground_succZero)⟩

/-- **A padded point is typed at `{o : 1}`** (calibration; ledger G3.IC): its payload `⋆` is in
`T_1`, and a plain closed pad with no generated constructor is an R00 payload. -/
theorem paddedPoint_typed {c : Term signature} (hc : PlainTerm c) (hn : NoGenCtor c)
    (hcl : ∀ x, ¬ c.HasVar x) : Typed genSignature Fixtures.locUnit (paddedPoint c) := by
  intro k s hs
  cases k with
  | zero =>
      cases hs
      refine ⟨fun _ => none, fun i => ?_⟩
      match i with
      | ⟨0, _⟩ => exact .inl ⟨false, rootSite 1, unitTerm, rfl, rfl,
          .inl ⟨.one, rfl, InTWith.unit⟩⟩
      | ⟨1, _⟩ => exact .inr ⟨hc, fun x hx => absurd hx (hcl x), hn⟩
  | succ k => cases hs

/-- **Differently padded points are `≃_c`, at `{o : 1}`, in either signature** (calibration; ledger
G3.IC; the review of #509, issuecomment-7342955052, item 5: "Add the full EquivC for differently
padded points via ErasedEquivalent (all interface tests)"): two points `[−o(⋆), c]` and
`[−o(⋆), c']`, with plain closed pads with no generated constructor, are `~E`, both erasing to
`[−o(⋆)]` (`erasePlain_paddedPoint`), and typed (`paddedPoint_typed`), so they have the same
verdict against every interface test (F2's `equivC_of_erasedEquivalent`); and so at the lifted
location, in N's signature (`conservativeEquivC_at`). -/
theorem paddedPoint_equivC {c c' : Term signature} (hc : PlainTerm c) (hn : NoGenCtor c)
    (hcl : ∀ x, ¬ c.HasVar x) (hc' : PlainTerm c') (hn' : NoGenCtor c')
    (hcl' : ∀ x, ¬ c'.HasVar x) :
    EquivC Fixtures.locUnit (paddedPoint c) (paddedPoint c') ∧
      EquivC (liftGenLocation natSignature Fixtures.locUnit) (paddedPoint c) (paddedPoint c') := by
  have hE : LocalisedStellar.ErasedEquivalent (paddedPoint c) (paddedPoint c') := by
    unfold LocalisedStellar.ErasedEquivalent
    rw [erasePlain_paddedPoint hc, erasePlain_paddedPoint hc']
    exact LocalisedStellar.PlainSiteEquivalent.refl _
  have h := equivC_of_erasedEquivalent (paddedPoint_typed hc hn hcl)
    (paddedPoint_typed hc' hn' hcl') hE
  exact ⟨h, (conservativeEquivC_at natSignature _ _ _).mpr h⟩

/-- **The pads `z` and `s(z)` give `≃_c` points: the same verdict against every interface test**
(calibration; ledger G3.IC; the review of #509, item 5): `[−o(⋆), z] ≃_c [−o(⋆), s(z)]` at
`{o : 1}`, in the base and, at the lifted location, in N's signature (`paddedPoint_equivC`). A
pad's code is invisible to the pole. -/
theorem paddedPoint_codes_equivC :
    EquivC Fixtures.locUnit (paddedPoint zeroTerm) (paddedPoint (succTerm zeroTerm)) ∧
      EquivC (liftGenLocation natSignature Fixtures.locUnit) (paddedPoint zeroTerm)
        (paddedPoint (succTerm zeroTerm)) :=
  paddedPoint_equivC plainTerm_zeroTerm noGenCtor_zeroTerm
    (Term.ground_iff_forall_not_hasVar.mp ground_zeroTerm) plainTerm_succZero
    (noGenCtor_succTerm noGenCtor_zeroTerm) (Term.ground_iff_forall_not_hasVar.mp ground_succZero)

/-! ## Generated-type positions: the codes are rejected -/

/-- **Generated-type positions reject the new codes, in both signatures** (calibration; ledger
G3.IC; the review of #506, its P2, "incompatible generated-type positions"): `z` is in no `T_1` and
`inl(z)` in no `T_{1+1}`, under any sort context, in the base and in N's signature; so the point
`[−o(z)]` is in no universe at `{o : 1}` and fails every test there, in both signatures. -/
theorem genPosition_rejects :
    (∀ Γ : SortCtx genSignature, ¬ InT genSignature Γ .one zeroTerm ∧
      ¬ InT genSignature Γ (.sum .one .one) (inlTerm zeroTerm)) ∧
    (∀ Γ : SortCtx natSignature, ¬ InT natSignature Γ (liftGenSort natSignature .one) zeroTerm ∧
      ¬ InT natSignature Γ (liftGenSort natSignature (.sum .one .one)) (inlTerm zeroTerm)) ∧
    (∀ T, ¬ PSh Fixtures.locUnit (point (rootSite 1) zeroTerm) T) ∧
    ∀ T, ¬ PSh (liftGenLocation natSignature Fixtures.locUnit) (point (rootSite 1) zeroTerm) T := by
  have hinl : ∀ {S : SortSignature} {V : Nat → CaseSort S.Base → Prop},
      ¬ InTWith S V (.sum .one .one) (inlTerm zeroTerm) := by
    intro S V h
    rcases InTWith.inv_ctorTerm h with ⟨e, -⟩ | ⟨-, a, b, he, hu⟩ | ⟨e, -⟩ | ⟨e, -⟩ |
      ⟨c, _, e, -⟩
    · exact absurd e (by decide)
    · injection he with ha
      subst ha
      exact not_inTWith_one_baseSymbol hu
    · exact absurd e (by decide)
    · exact absurd e (by decide)
    · exact GenCtor.symbol_ne_baseSymbol _ _ e
  have hfail : ∀ T, ¬ PSh Fixtures.locUnit (point (rootSite 1) zeroTerm) T := by
    rintro T ⟨⟨⟨⟨hM, -⟩, -, -⟩, -⟩, -⟩
    obtain ⟨Γ, hΓ⟩ := hM 0 _ rfl
    exact not_inTWith_one_baseSymbol (inT_of_rayTyped (τ := .one) rfl (hΓ ⟨0, Nat.one_pos⟩))
  exact ⟨fun _ => ⟨not_inTWith_one_baseSymbol, hinl⟩, fun _ => ⟨not_inTWith_one_baseSymbol, hinl⟩,
    hfail, fun T h => hfail T ((conservativeVerdicts_at natSignature _ _ _).mp h)⟩

end TranscendentalSyntax.MLL.CaseTyped.Naturals
