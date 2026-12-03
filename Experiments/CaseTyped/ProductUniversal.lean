import Experiments.CaseTyped.ProductPairing
import Experiments.LocalisedStellar.CategoryData

/-!
# R_c⁺: the product's universal property in the bundled category of case-defined arrows

The case-typed regime R_c⁺ (#58, C3) is an experimental alternative in the blueprint's sense
(role X): semantics that the sources do not define, not ES2022 as printed; (c) stays the established
reconstruction in the main library. This module is the last item of TFb's R7 as the review of
#511, item 6, sets it, "the product universal property in #498's bundled quotient. FinSet is an
independent reference, not a substitute for operational pairing", and as the review of #507, §6,
does: "the product UP for the bundled case-defined category (#498), with actual execution
existence". In #498's bundled category of case-defined arrows up to `≃_c`
(`CaseTyped.ArrowCategory`: `CaseHom`, `CaseHom.id`, `CaseHom.comp`), read as
`LocalisedStellar.CategoryData`, `B × C` with the projections' classes is a product: the pairing
by execution (`CaseTyped.ProductPairing`) gives the factorisation, β its equations and η its
uniqueness. `HMGU` is an explicit argument of composition and of pairing, the existence of
their executions.

**What it proves.**
- *The projections' classes* (`CaseArrowRep.fst`, `CaseArrowRep.snd`, `CaseHom.fst`,
  `CaseHom.snd`): `π₁` and `π₂` at the arrows' placement (`projArrow`), case-defined
  (`caseArrow_projArrow_false`, `caseArrow_projArrow_true`).
- *Pairing on the classes* (`CaseHom.pair`): the class of a pairing execution of two
  representatives, chosen under `HMGU` (`CaseArrowRep.pair`, `CaseArrowRep.pair_spec`, from
  `exists_pairingExecution`), well defined by witness independence (`pairing_congr_arrowTyping`).
  Every actual pairing execution of any representatives, for every `f × g`, computes it
  (`CaseHom.pair_ofRep`).
- *β and η as equations of classes*: `π₁ ∘ ⟨f, g⟩ = f` and `π₂ ∘ ⟨f, g⟩ = g` (`CaseHom.pair_fst`,
  `CaseHom.pair_snd`, from `pairing_beta`), `⟨π₁ ∘ h, π₂ ∘ h⟩ = h` (`CaseHom.pair_eta`, from
  `pairing_eta`), and so uniqueness: a class `h` with `π₁ ∘ h = f` and `π₂ ∘ h = g` is `⟨f, g⟩`
  (`CaseHom.eq_pair`).
- *The bundled category as category data* (`caseArrowCategory`): the generated types as objects,
  the classes `CaseHom` as arrows, `CaseHom.id` as identities, and `comp g f` as #498's
  `CaseHom.comp hMGU f g`, with #498's laws (`CaseHom.id_comp`, `CaseHom.comp_id`,
  `CaseHom.comp_assoc`).
- *The universal property* (`caseArrowCategory_isProd`): for generated types `B` and `C`, `B × C`
  with `[π₁]` and `[π₂]` is a product relative to every object (`LocalisedStellar.CategoryData`'s
  `IsProd` with every object a test object): every pair of arrows `f : Z → B` and `g : Z → C`
  factors through the projections as `⟨f, g⟩` (`CaseHom.pair_fst`, `CaseHom.pair_snd`), uniquely
  (`CaseHom.eq_pair`). So the bundled category has binary products.
- *The independent check, through FinSet* (`caseArrowCategory_isProd_of_toFun`): the same
  property, derived without the pairing by execution, from FinSet's cartesian product through
  #498's comparison of hom-types with functions of values. The comparison keeps composition
  (`CaseHom.toFun_comp`), is faithful (`CaseHom.toFun_injective`) and full
  (`CaseHom.toFun_surjective`); `V_{B × C}` is the cartesian product `V_B × V_C` (`valuePair`,
  `valuePair_bijective`), and the projections go to the cartesian projections
  (`CaseHom.toFun_fst`, `CaseHom.toFun_snd`, `CaseHom.valuePair_toFun_fst_snd`). The factorisation
  it finds is the class whose function is `x ↦ pair(f x, g x)`, which is the pairing by
  execution's (`CaseHom.toFun_pair`): the two derivations agree.

**Source contract.** The #58 records by comment id, cited by the plan's labels (§0).
- TFb's record 7230026267, §2, ll. 57–58: "The universal properties: product, coproduct, terminal
  1. Existence is by membership, and uniqueness by separation." Here existence is by the pairing,
  a case-defined arrow, so a member (`pairing_caseArrow_arrowTyping`), and uniqueness by η, which
  compares relations through D1-b, a separation theorem (`equivC_iff_arrowRel_arrowTyping`).
- TFb's record 7230026267, §3, l. 103: "with FinSet as an oracle only", as
  `CaseTyped.ArrowCategory` cites it; the check through FinSet is not the proof.
- The DT/GC record 7236434619, §2, ll. 85–86: among members under GC's `Ex_sl`, "× is monoidal,
  not a product", while "The comonoid morphisms are exactly the functions, and they form
  M_c^gen": the arrows here are those functions' classes.
- The reviews of #511, item 6, and of #507, §6, quoted above; the review of #498, item 1, for the
  bundled interface, as `CaseTyped.ArrowCategory` records it.

**What is not claimed.**
- An `HMGU` discharge: the category data, the pairing on classes and every equation here take
  `HMGU` as an argument.
- A product among members: the arrows are the classes of case-defined arrows, the functions; among
  members, `×` is monoidal, not a product (the DT/GC record, l. 85).
- Coproducts, the terminal object, exponentials or other limits; a monoidal or Markov-category
  structure; anything beyond the generated types; anything unconditional or univalent.
- That FinSet proves the property: `caseArrowCategory_isProd` rests on the pairing by execution,
  β and η; `caseArrowCategory_isProd_of_toFun` is a second derivation, a check.

**Choices made here.**
- *The order of composition*: `LocalisedStellar.CategoryData`'s `comp g f` is `g ∘ f`, and #498's
  `CaseHom.comp hMGU f g` reads its factors in execution order, `f` first; `caseArrowCategory`
  swaps them, so its laws are #498's with the factors swapped.
- *Pairing on classes is chosen*, by `Classical.choose`, as #498's composition is; the actual
  executions stay apart from that choice, each computing the class (`CaseHom.pair_ofRep`).
- *Test objects*: every object (`fun _ => True`), so `IsProd` is the plain binary product.
- *The check through FinSet is a second derivation*, through the comparison's functor laws,
  faithfulness and fullness on the hom-types, not a transport along the equivalence
  `arrowCategoryEquivFinSet`, whose objects are syntax.

**Choice.** `Classical.choice` enters through the projections' membership proofs (IC6), the chosen
pairing (`CaseArrowRep.pair`, by `Classical.choose`), and #498's composition and comparison
(`CaseArrowRep.comp`, `CaseArrowRep.toFun`). Its users here: `CaseArrowRep.fst`,
`CaseArrowRep.snd`, `CaseArrowRep.pair`, `CaseArrowRep.pair_spec`, `CaseHom.fst`, `CaseHom.snd`,
`CaseHom.pair`, `CaseHom.pair_ofRep`, `CaseHom.pair_fst`, `CaseHom.pair_snd`, `CaseHom.pair_eta`,
`CaseHom.eq_pair`, `caseArrowCategory`, `caseArrowCategory_isProd`, `CaseHom.toFun_fst`,
`CaseHom.toFun_snd`, `CaseHom.toFun_pair`, `CaseHom.valuePair_toFun_fst_snd` and
`caseArrowCategory_isProd_of_toFun`. Choice-free: `valuePair` and `valuePair_bijective`.

**Ledger** (plan §4). Scope: base.
- Generated here:
  - `CaseHom.pair_ofRep`, `CaseHom.pair_fst`, `CaseHom.pair_snd`, `CaseHom.pair_eta`,
    `CaseHom.eq_pair` and `caseArrowCategory_isProd` (G1.comp, given S0.*, S1.syntax, S1.wire and
    L.hMGU);
  - `CaseHom.toFun_fst` and `CaseHom.toFun_snd` (G1.cmor, given S0.* and S1.syntax),
    `CaseHom.toFun_pair` and `caseArrowCategory_isProd_of_toFun` (G1.cmor, given S0.*, S1.syntax,
    S1.wire and L.hMGU), and `valuePair_bijective` (G1.cmor, given S0.sorts and S0.pres).
- Support, proved:
  - `CaseArrowRep.fst`, `CaseArrowRep.snd`, `CaseArrowRep.pair_spec`, `CaseHom.fst` and
    `CaseHom.snd` (G1.comp); `CaseArrowRep.pair` (G1.comp, given L.hMGU); `CaseHom.pair` (G1.comp,
    given S0.*, S1.syntax, S1.wire and L.hMGU); `caseArrowCategory` (G1.comp, given S0.*, S1.wire
    and L.hMGU);
  - `CaseHom.valuePair_toFun_fst_snd` (G1.cmor, given S0.* and S1.syntax) and `valuePair`
    (S0.pres).
- Supplied here: nothing.

**Imports.** `CaseTyped.ProductPairing`, for the pairing and its laws (`PairingExecution`,
`exists_pairingExecution`, `pairing_caseArrow_arrowTyping`, `pairing_congr_arrowTyping`,
`pairing_beta`, `pairing_eta`) and the projections (`projArrow`, `caseArrow_projArrow_false`,
`caseArrow_projArrow_true`, `arrowRel_projArrow`); through it `CaseTyped.ArrowCategory`, #498's
bundled category (`CaseArrowRep`, `CaseHom`, `CaseHom.ofRep`, `CaseHom.id`, `CaseHom.comp`,
`CaseArrowRep.comp_spec`, `CaseHom.id_comp`, `CaseHom.comp_id`, `CaseHom.comp_assoc`, `ValueSet`,
`CaseHom.toFun`, `CaseArrowRep.toFun_eq_iff`, `CaseHom.toFun_comp`, `CaseHom.toFun_injective`,
`CaseHom.toFun_surjective`), `CaseTyped.Exactness` (`isValue_prod_inv`) and
`CaseTyped.PointBiorthogonals` (`pairTerm_inj`). `LocalisedStellar.CategoryData`, for the
category interface and `IsProd`. Core's `Quotient` (`Quotient.lift₂`, `Quotient.inductionOn₂`,
`Quotient.sound`) and `Function.Injective`, `Function.Surjective`. No calibration module is
imported, and no foundation module imports this one.
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

section Bundled

variable {A B C : CaseSort genSignature.Base}

namespace CaseArrowRep

/-- **The first projection, as a representative** (support; ledger G1.comp): `π₁`, the
case-defined arrow `[+(0)(pair(x, y)), −(1)(x)] : B × C → B` (`caseArrow_projArrow_false`),
whose proof of membership uses `Classical.choice` (IC6). -/
def fst (B C : CaseSort genSignature.Base) : CaseArrowRep (.prod B C) B :=
  ⟨projArrow false, caseArrow_projArrow_false⟩

/-- **The second projection, as a representative** (support; ledger G1.comp): `π₂`, the
case-defined arrow `[+(0)(pair(x, y)), −(1)(y)] : B × C → C` (`caseArrow_projArrow_true`),
whose proof of membership uses `Classical.choice` (IC6). -/
def snd (B C : CaseSort genSignature.Base) : CaseArrowRep (.prod B C) C :=
  ⟨projArrow true, caseArrow_projArrow_true⟩

/-- **A pairing by execution, chosen** (support; ledger G1.comp, given L.hMGU): with principal
unifiers the pairing of `f` and `g` has an execution (`exists_pairingExecution`); one is chosen, by
`Classical.choose`, and it is a case-defined arrow `A → B × C` (`pairing_caseArrow_arrowTyping`).
-/
noncomputable def pair (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep A C) :
    CaseArrowRep A (.prod B C) :=
  ⟨Classical.choose (exists_pairingExecution hMGU f.2 g.2).2.2,
    (pairing_caseArrow_arrowTyping f.2 g.2
      (Classical.choose_spec (exists_pairingExecution hMGU f.2 g.2).2.2)).1⟩

/-- **The chosen pairing is a pairing execution** (support; ledger G1.comp). -/
theorem pair_spec (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep A C) :
    PairingExecution 0 f.1 g.1 (pair hMGU f g).1 :=
  Classical.choose_spec (exists_pairingExecution hMGU f.2 g.2).2.2

end CaseArrowRep

namespace CaseHom

/-- **The first projection's class** (support; ledger G1.comp). -/
def fst (B C : CaseSort genSignature.Base) : CaseHom (.prod B C) B :=
  ofRep (CaseArrowRep.fst B C)

/-- **The second projection's class** (support; ledger G1.comp). -/
def snd (B C : CaseSort genSignature.Base) : CaseHom (.prod B C) C :=
  ofRep (CaseArrowRep.snd B C)

/-- **Pairing on the classes, by execution, with principal unifiers** (support; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU): the class of the chosen pairing execution of two
representatives (`CaseArrowRep.pair`), the same for all representatives, by witness independence
(`pairing_congr_arrowTyping`). -/
noncomputable def pair (hMGU : HMGU) : CaseHom A B → CaseHom A C → CaseHom A (.prod B C) :=
  Quotient.lift₂ (fun f g => ofRep (CaseArrowRep.pair hMGU f g)) fun f g f' g' hf hg =>
    Quotient.sound (pairing_congr_arrowTyping f.2 f'.2 g.2 g'.2 hf hg
      (CaseArrowRep.pair_spec hMGU f g) (CaseArrowRep.pair_spec hMGU f' g'))

/-- **Every actual pairing execution computes the pairing class** (generated; ledger G1.comp,
given S0.*, S1.syntax, S1.wire and L.hMGU): for representatives `f` and `g`, every pairing
execution of theirs, for every `f × g`, lies in the class `pair hMGU [f] [g]`, whichever execution
`pair` chose (`pairing_congr_arrowTyping`). -/
theorem pair_ofRep (hMGU : HMGU) (f : CaseArrowRep A B) (g : CaseArrowRep A C)
    {P : RawConstellation signature} (hP : PairingExecution 0 f.1 g.1 P) :
    pair hMGU (ofRep f) (ofRep g) = ofRep ⟨P, (pairing_caseArrow_arrowTyping f.2 g.2 hP).1⟩ :=
  Quotient.sound (pairing_congr_arrowTyping f.2 f.2 g.2 g.2 (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) (CaseArrowRep.pair_spec hMGU f g) hP)

/-- **β, as equations of classes: `π₁ ∘ ⟨f, g⟩ = f`** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU): `pairing_beta` on the chosen pairing and the chosen composite. -/
theorem pair_fst (hMGU : HMGU) (f : CaseHom A B) (g : CaseHom A C) :
    comp hMGU (pair hMGU f g) (fst B C) = f :=
  Quotient.inductionOn₂ f g fun f g => Quotient.sound
    ((pairing_beta f.2 g.2 (CaseArrowRep.pair_spec hMGU f g)).1 _
      (CaseArrowRep.comp_spec hMGU (CaseArrowRep.pair hMGU f g) (CaseArrowRep.fst B C)))

/-- **β, as equations of classes: `π₂ ∘ ⟨f, g⟩ = g`** (generated; ledger G1.comp, given S0.*,
S1.syntax, S1.wire and L.hMGU). -/
theorem pair_snd (hMGU : HMGU) (f : CaseHom A B) (g : CaseHom A C) :
    comp hMGU (pair hMGU f g) (snd B C) = g :=
  Quotient.inductionOn₂ f g fun f g => Quotient.sound
    ((pairing_beta f.2 g.2 (CaseArrowRep.pair_spec hMGU f g)).2 _
      (CaseArrowRep.comp_spec hMGU (CaseArrowRep.pair hMGU f g) (CaseArrowRep.snd B C)))

/-- **η, as an equation of classes: `⟨π₁ ∘ h, π₂ ∘ h⟩ = h`** (generated; ledger G1.comp, given
S0.*, S1.syntax, S1.wire and L.hMGU): `pairing_eta` on the chosen composites and the chosen
pairing. -/
theorem pair_eta (hMGU : HMGU) (h : CaseHom A (.prod B C)) :
    pair hMGU (comp hMGU h (fst B C)) (comp hMGU h (snd B C)) = h :=
  Quotient.inductionOn h fun h => Quotient.sound
    (pairing_eta h.2 (CaseArrowRep.comp_spec hMGU h (CaseArrowRep.fst B C))
      (CaseArrowRep.comp_spec hMGU h (CaseArrowRep.snd B C))
      (CaseArrowRep.pair_spec hMGU (CaseArrowRep.comp hMGU h (CaseArrowRep.fst B C))
        (CaseArrowRep.comp hMGU h (CaseArrowRep.snd B C))))

/-- **Uniqueness, from η** (generated; ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU):
a class `h` with `π₁ ∘ h = f` and `π₂ ∘ h = g` is `⟨f, g⟩`, since `h = ⟨π₁ ∘ h, π₂ ∘ h⟩`
(`pair_eta`). -/
theorem eq_pair (hMGU : HMGU) {f : CaseHom A B} {g : CaseHom A C} {h : CaseHom A (.prod B C)}
    (h₁ : comp hMGU h (fst B C) = f) (h₂ : comp hMGU h (snd B C) = g) : h = pair hMGU f g := by
  rw [← h₁, ← h₂, pair_eta]

end CaseHom

/-- **The bundled category of case-defined arrows, as category data** (support; ledger G1.comp,
given S0.*, S1.wire and L.hMGU): #498's quotient interface (`CaseHom`, `CaseHom.id`,
`CaseHom.comp`, with its unit and associativity equations) read as `LocalisedStellar.CategoryData`,
whose `comp g f` is `g ∘ f`, so `CaseHom.comp hMGU f g`. Its objects are the generated types, its
arrows the `≃_c`-classes of case-defined arrows at the fixed typing. `HMGU` is its parameter, the
existence of composites. -/
noncomputable def caseArrowCategory (hMGU : HMGU) : LocalisedStellar.CategoryData where
  Obj := CaseSort genSignature.Base
  Hom := CaseHom
  comp g f := CaseHom.comp hMGU f g
  id := CaseHom.id
  id_comp f := CaseHom.comp_id hMGU f
  comp_id f := CaseHom.id_comp hMGU f
  assoc h g f := (CaseHom.comp_assoc hMGU f g h).symm

/-- **`B × C`, with the projections' classes, is a product in the bundled category** (generated;
ledger G1.comp, given S0.*, S1.syntax, S1.wire and L.hMGU; TFb record 7230026267 §2, l. 57: "The
universal properties: product, coproduct, terminal 1. Existence is by membership, and uniqueness
by separation"; the review of #511, item 6; the review of #507, §6): every pair of classes
`f : A → B` and `g : A → C` factors through `π₁` and `π₂`, by the pairing by execution
(`CaseHom.pair_fst`, `CaseHom.pair_snd`), and uniquely, by η (`CaseHom.eq_pair`): the
category's `IsProd`, relative to every object. So the bundled category has binary products. -/
theorem caseArrowCategory_isProd (hMGU : HMGU) (B C : CaseSort genSignature.Base) :
    (caseArrowCategory hMGU).IsProd (fun _ => True) (CaseHom.fst B C) (CaseHom.snd B C) :=
  fun _ _ f g => ⟨CaseHom.pair hMGU f g, ⟨CaseHom.pair_fst hMGU f g, CaseHom.pair_snd hMGU f g⟩,
    fun _ h₁ h₂ => CaseHom.eq_pair hMGU h₁ h₂⟩

/-! ## The independent check: FinSet's product, through #498's comparison -/

/-- **The pair of two values, a value of the product** (support; ledger S0.pres): `pair(b, c)`. No
choice. -/
def valuePair (b : ValueSet B) (c : ValueSet C) : ValueSet (.prod B C) :=
  ⟨pairTerm b.1 c.1, .pair b.2 c.2⟩

/-- **`V_{B × C}` is the cartesian product `V_B × V_C`** (generated; ledger G1.cmor, given
S0.sorts and S0.pres): `valuePair` is a bijection, by `pair`'s injectivity (`pairTerm_inj`) and
since every value of `B × C` is a pair of values (`isValue_prod_inv`). No choice. -/
theorem valuePair_bijective :
    Function.Injective (fun p : ValueSet B × ValueSet C => valuePair p.1 p.2) ∧
      Function.Surjective (fun p : ValueSet B × ValueSet C => valuePair p.1 p.2) := by
  refine ⟨fun p q h => ?_, fun v => ?_⟩
  · obtain ⟨e₁, e₂⟩ := pairTerm_inj (congrArg Subtype.val h)
    exact Prod.ext (Subtype.ext e₁) (Subtype.ext e₂)
  · obtain ⟨b, c, hv, hb, hc⟩ := isValue_prod_inv v.2
    exact ⟨(⟨b, hb⟩, ⟨c, hc⟩), Subtype.ext hv.symm⟩

namespace CaseHom

/-- **The comparison sends `π₁` to the first cartesian projection** (generated; ledger G1.cmor,
given S0.* and S1.syntax): `π₁`'s function sends `pair(b, c)` to `b` (`arrowRel_projArrow`). -/
theorem toFun_fst (b : ValueSet B) (c : ValueSet C) : toFun (fst B C) (valuePair b c) = b :=
  ((CaseArrowRep.fst B C).toFun_eq_iff (valuePair b c) b).mpr
    ((arrowRel_projArrow (C := C) false _ _).mpr ⟨b.1, c.1, rfl, b.2, c.2, rfl⟩)

/-- **The comparison sends `π₂` to the second cartesian projection** (generated; ledger G1.cmor,
given S0.* and S1.syntax). -/
theorem toFun_snd (b : ValueSet B) (c : ValueSet C) : toFun (snd B C) (valuePair b c) = c :=
  ((CaseArrowRep.snd B C).toFun_eq_iff (valuePair b c) c).mpr
    ((arrowRel_projArrow (B := B) true _ _).mpr ⟨b.1, c.1, rfl, b.2, c.2, rfl⟩)

/-- **The comparison sends the pairing by execution to the cartesian pairing** (generated; ledger
G1.cmor, given S0.*, S1.syntax, S1.wire and L.hMGU): the function of `⟨f, g⟩` sends `x` to
`pair(f x, g x)`, from the pairing's relation (`pairing_caseArrow_arrowTyping`). Pairing itself
stays execution; this equation is a theorem about its classes. -/
theorem toFun_pair (hMGU : HMGU) (f : CaseHom A B) (g : CaseHom A C) (x : ValueSet A) :
    toFun (pair hMGU f g) x = valuePair (toFun f x) (toFun g x) :=
  Quotient.inductionOn₂ f g fun f g => ((CaseArrowRep.pair hMGU f g).toFun_eq_iff x _).mpr
    (((pairing_caseArrow_arrowTyping f.2 g.2 (CaseArrowRep.pair_spec hMGU f g)).2 x.1 _).mpr
      ⟨_, _, rfl, f.arrowRel_toFun x, g.arrowRel_toFun x⟩)

/-- **A value of `B × C` is the pair of its projections' values** (support; ledger G1.cmor, given
S0.* and S1.syntax): through `valuePair`'s surjectivity and `toFun_fst`, `toFun_snd`. -/
theorem valuePair_toFun_fst_snd (v : ValueSet (.prod B C)) :
    valuePair (toFun (fst B C) v) (toFun (snd B C) v) = v := by
  obtain ⟨⟨b, c⟩, rfl⟩ := valuePair_bijective.2 v
  show valuePair (toFun (fst B C) (valuePair b c)) (toFun (snd B C) (valuePair b c)) = valuePair b c
  rw [toFun_fst, toFun_snd]

end CaseHom

/-- **The independent check: `B × C` is a product, through FinSet** (generated; ledger G1.cmor,
given S0.*, S1.syntax, S1.wire and L.hMGU; the review of #511, item 6: "FinSet is an independent
reference, not a substitute for operational pairing"): the same universal property as
`caseArrowCategory_isProd`, derived without the pairing by execution, from FinSet's cartesian
product through #498's comparison: it keeps composition (`CaseHom.toFun_comp`), is faithful
(`CaseHom.toFun_injective`) and full (`CaseHom.toFun_surjective`), and sends `B × C` and its
projections to `V_B × V_C` and the cartesian projections (`valuePair_bijective`,
`CaseHom.toFun_fst`, `CaseHom.toFun_snd`). The factorisation it finds is the class whose function
is `x ↦ pair(f x, g x)`, which is the pairing by execution's (`CaseHom.toFun_pair`). -/
theorem caseArrowCategory_isProd_of_toFun (hMGU : HMGU) (B C : CaseSort genSignature.Base) :
    (caseArrowCategory hMGU).IsProd (fun _ => True) (CaseHom.fst B C) (CaseHom.snd B C) := by
  intro Z _ f g
  obtain ⟨h, hh⟩ := CaseHom.toFun_surjective (A := Z) (B := .prod B C)
    fun x => valuePair (CaseHom.toFun f x) (CaseHom.toFun g x)
  have hcomp₁ : ∀ k : CaseHom Z (.prod B C), CaseHom.toFun (CaseHom.comp hMGU k (CaseHom.fst B C)) =
      fun x => CaseHom.toFun (CaseHom.fst B C) (CaseHom.toFun k x) := fun k =>
    CaseHom.toFun_comp hMGU k (CaseHom.fst B C)
  have hcomp₂ : ∀ k : CaseHom Z (.prod B C), CaseHom.toFun (CaseHom.comp hMGU k (CaseHom.snd B C)) =
      fun x => CaseHom.toFun (CaseHom.snd B C) (CaseHom.toFun k x) := fun k =>
    CaseHom.toFun_comp hMGU k (CaseHom.snd B C)
  refine ⟨h, ⟨CaseHom.toFun_injective ?_, CaseHom.toFun_injective ?_⟩, fun h' h₁ h₂ => ?_⟩
  · show CaseHom.toFun (CaseHom.comp hMGU h (CaseHom.fst B C)) = CaseHom.toFun f
    rw [hcomp₁, hh]
    exact funext fun x => CaseHom.toFun_fst _ _
  · show CaseHom.toFun (CaseHom.comp hMGU h (CaseHom.snd B C)) = CaseHom.toFun g
    rw [hcomp₂, hh]
    exact funext fun x => CaseHom.toFun_snd _ _
  · refine CaseHom.toFun_injective (funext fun x => ?_)
    have e₁ : CaseHom.toFun (CaseHom.fst B C) (CaseHom.toFun h' x) = CaseHom.toFun f x :=
      congrFun ((hcomp₁ h').symm.trans (congrArg CaseHom.toFun h₁)) x
    have e₂ : CaseHom.toFun (CaseHom.snd B C) (CaseHom.toFun h' x) = CaseHom.toFun g x :=
      congrFun ((hcomp₂ h').symm.trans (congrArg CaseHom.toFun h₂)) x
    rw [hh, ← CaseHom.valuePair_toFun_fst_snd (CaseHom.toFun h' x), e₁, e₂]

end Bundled

end TranscendentalSyntax.MLL.CaseTyped
