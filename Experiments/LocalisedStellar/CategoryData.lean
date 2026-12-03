import Experiments.LocalisedStellar.LawRecords

/-!
# The localised stellar model: categories as data, relative universal properties and their transfer

Categories with hom-types and Lean's equality: universal properties, and their transfer along fully
faithful functors between reindexed categories. For laws up to a relation with no quotient, see
`LocalisedStellar.LawRecords` (`CategoryLaws`, `MapLaws`). The two do different jobs, and one is a
case of the other: every category here is a `CategoryLaws` instance, on its arrows with their two
ends and with Lean's equality (`CategoryData.categoryLaws`, below).

The module is model-free. It imports only `LocalisedStellar.LawRecords`, for that link, and nothing
in it is about stellar resolution or the localised stellar model ((V0) in #58, C3). It serves the
bridge of the model's regime R00, `LocalisedStellar.TermCategoryBridge` (E12 of the promotion of
R00), which reads it in the model's categories; from #468's S2 on, R00's term category is read in it
below the bridge, by `LocalisedStellar.TermCategoryData`. It is not a library of general category
theory, and it is not meant to compete with one: it holds the record `CategoryData`, the universal
properties relative to a class of objects that the bridge and the adapters state (isomorphisms,
pullbacks and carrability, products, slices and terminal objects), and their transfer along fully
faithful functors, in the form in which they state them. The adapters are
`LocalisedStellar.TermCategoryData` and `LocalisedStellar.ComonoidCategoryData`. Like `LocalisedStellar.LawRecords`, it is in the
experiments (role X).

**Categories as data** (`CategoryData`): objects `Obj`, arrows `Hom X Y`, a composition `comp g f`
(`g ∘ f`), identities `id X`, and the two unit laws and associativity, as equalities. On it:
- isomorphisms (`IsIso`), arrows with a two-sided inverse: identities are isomorphisms (`isIso_id`),
  isomorphisms compose (`IsIso.comp`), and a one-sided inverse cancels (`cancel`);
- cones over a cospan `E →p Γ ←σ Δ` from a stage `D` (`Cone`), and a cone precomposed with an
  arrow into its apex (`Cone.precomp`);
- pullbacks relative to a class `Ob` of stages: a pullback cone (`IsPullback`: every cone from a
  stage in `Ob` factors through it, uniquely), having one with its apex in `Ob` (`HasPullback`), and
  carrability (`Carrable`: a pullback along every arrow into the codomain from a stage in `Ob`);
- no cone from a stage in `Ob` (`NoCone`); a weak pullback for a stage `S` (`Weak`: every cone from
  `S` factors through it, with no uniqueness asked); and no weak pullback for `S` with its apex in
  `Ob` (`NoWeak`);
- products relative to a class `Ob` of test objects (`IsProd`: every pair of arrows from an object
  of `Ob` factors through the two projections, uniquely);
- coproducts relative to a class `Ob` of test objects (`IsCoprod`, the dual of `IsProd`: every pair
  of arrows into an object of `Ob` factors through the two injections, uniquely), which R_c⁺'s
  bundled category of case-defined arrows states its binary coproducts with
  (`CaseTyped.Coproducts`);
- terminal objects relative to a class `Ob` of objects (#468's S4; `IsTerminal`: an object of `Ob`
  into which every object of `Ob` has exactly one arrow), those of the full subcategory on `Ob`;
- `Reach Ob Ob'`: every object of `Ob` receives an isomorphism from an object of `Ob'`;
- equivalences of cospans (`CospanEquiv`): mutually inverse arrows between the sources of two
  cospans that carry commuting squares to commuting squares, both ways. Each is an equivalence of
  the legs that preserves cones, not in general an isomorphism of cospans, since it has no
  isomorphism of the targets. They are given by isomorphisms of the sources (`CospanEquiv.ofIsos`)
  or of the target (`CospanEquiv.ofTarget`), and reversed by `CospanEquiv.symm`;
- slices over an object `B₀` (#468's S3), relative to a class `Ob` of stages as the pullbacks
  are, and read through their cones: a cone in the slice (`SliceCone`), from a stage `(D, d)` with
  `d : D → B₀`, over `p : (E, γ ∘ p) → (Γ, γ)` and `σ : (Δ, γ ∘ σ) → (Γ, γ)`, is a cone whose first
  leg is a map over `B₀`; a pullback cone in the slice (`SliceCone.IsPullback`: every cone in the
  slice from a stage in `Ob` factors through it by a unique map over `B₀`), having one with its
  apex in `Ob` (`HasSlicePullback`), and carrability in the slice (`SliceCarrable`).

**What is proved about them.**
- *The stages, up to isomorphism.* A pullback cone stays one for stages each isomorphic to one of
  the first class (`IsPullback.mono_test`). With `Reach` both ways, having a pullback and
  carrability do not depend on the class (`HasPullback.mono`, `Carrable.mono`). One way suffices for
  having no cone, having no weak pullback, and products (`NoCone.mono`, `NoWeak.mono`,
  `IsProd.mono`).
- *An object, up to isomorphism.* The apex of a pullback cone (`IsPullback.precomp_iso`); the stage
  of a weak pullback, and of having none (`Weak.of_iso`, `NoWeak.of_iso`); the object of a product
  and its first factor (`IsProd.comp_iso`, `IsProd.iso_comp`); the source and the target of a
  carrable arrow (`Carrable.comp_iso`, `Carrable.iso_comp`).
- *A cospan, up to equivalence.* Having a pullback, having no cone and having no weak pullback are
  carried along an equivalence of cospans (`HasPullback.transport`, `NoCone.transport`,
  `NoWeak.transport`).
- *Products and carrability.* Two products `P` and `P'` of the same two objects, with `P` and `P'`
  in `Ob`, are isomorphic over the projections (`IsProd.iso`). Isomorphisms are carrable
  (`carrable_of_isIso`). A product projection is carrable when every stage has a product with the
  other factor, in the stages (`carrable_of_isProd`).
- *Cancellation, and products exchanged and regrouped* (#468's S1). An isomorphism cancels on the
  left (`IsIso.cancel_left`). The factors of a product can be exchanged (`IsProd.swap`). If `P` is
  a product of `A` and `Q`, `Q` one of `B` and `C`, and `T` one of `A` and `B`, then `P` is a
  product of `T` and `C`, with the pairing `P → T` and `P → Q → C`, when `P` is in `Ob`: the
  pairing is `T`'s factorisation at the test object `P` (`IsProd.assoc`).
- *Slices* (#468's S3). The second leg of a cone in the slice is a map over `B₀` too
  (`SliceCone.over_snd`). Pullbacks in a slice are the pullbacks of the category
  (`hasSlicePullback_iff`), and so is carrability (`sliceCarrable_iff`), for the same class of
  stages; `B₀` need not be in it.

**Fully faithful functors between reindexed categories** (`FullyFaithfulTransfer 𝒜 ℬ`): indices
`I`, objects `a x` of `𝒜` and `b x` of `ℬ`, and maps `F x y : 𝒜.Hom (a x) (a y) → ℬ.Hom (b x) (b y)`
that are injective (`inj`) and surjective (`surj`) and preserve composition (`map_comp`) and
identities (`map_id`). Read literally, it is a fully faithful functor between the categories
reindexed on `I`: their objects are the indices `x`, their hom-sets are `𝒜.Hom (a x) (a y)` and
`ℬ.Hom (b x) (b y)`, and it is the identity on objects. It is not, in general, a functor between
the images of `a` and `b`. The record allows `a x = a y` with `b x ≠ b y`: take for `𝒜` the
terminal category and for `ℬ` the indiscrete groupoid on two objects, indexed by those two objects.
So a map of the image objects need not exist. No injectivity or coherence is asked, and the
theorems need none, since they reach their arrows and their stages through index witnesses. With
the indexed objects as the stages (`InA`, `InB`), it carries both ways commuting squares
(`comm_iff`), isomorphisms (`isIso_iff`), having a pullback (`hasPullback_iff`), carrability
(`carrable_iff`), having no cone (`noCone_iff`), and having no weak pullback for an indexed stage
(`noWeak_iff`); and it carries products one way (`isProd_map`).

**The link with `CategoryLaws`** (`CategoryData.categoryLaws`). Every `𝒞 : CategoryData` is a
`CategoryLaws` instance, with:
- as arrows, those of `𝒞` with their two ends, `Σ X Y, 𝒞.Hom X Y`;
- `f` an arrow from `A` to `B` exactly when its ends are `A` and `B`;
- Lean's equality as the equality of arrows, `Same := Eq`;
- as composite through `B` of `f` and `g` (first `f`, then `g`), `⟨X, Z, 𝒞.comp g f⟩` when `f` ends
  where `g` starts, and `f` otherwise;
- as identity at `B`, `⟨B, B, 𝒞.id B⟩`.

The composite of two arrows that do not meet is never used: `CategoryLaws` asks its laws of
composites only for arrows that meet, but for the congruence, which every function satisfies when
`Same` is `Eq`. Whether two ends meet is decided classically, since `Obj` has no decidable equality.
So the three laws of `CategoryData`, `id_comp`, `comp_id` and `assoc`, are `CategoryLaws`'
`comp_ident`, `ident_comp` and `assoc` read on hom-types, and its other fields hold for `Eq` and
the typing by the ends. What `CategoryData` adds is the hom-types, on which universal properties
and their transfer are stated with Lean's equality. The converse does not hold in general: a
`CategoryLaws` instance has no hom-types until a quotient by `Same` is taken, as for the admissible
morphisms of `LocalisedStellar.AdmissibleCategory`.

**The public API.** Every declaration here is public: the probe's 48 declarations named above
(`CategoryData` with 37 in its namespace, and `FullyFaithfulTransfer` with 9), with the fields of
its four structures, and the link lemma, as the promotion's rename map files them; the three
lemmas that #468's S1 adds to `CategoryData`'s namespace, `IsIso.cancel_left`, `IsProd.swap` and
`IsProd.assoc`; and the seven declarations that #468's S3 adds to it, the structure `SliceCone`
(with its field `over`, and its parent `Cone`'s fields), `SliceCone.over_snd`,
`SliceCone.IsPullback`, `HasSlicePullback`, `SliceCarrable`, `hasSlicePullback_iff` and
`sliceCarrable_iff`; the definition that #468's S4 adds to it, `IsTerminal`; and the definition
that R_c⁺'s coproducts add to it, `IsCoprod` (the last paragraph below). The headline
theorems are the transfer theorems of `FullyFaithfulTransfer` and the link lemma. The invariance
theorems are what the bridge uses to change the stages and the objects up to isomorphism, S1's
three are what the bridge's product lemmas wrap, `IsIso.comp`, `carrable_of_isIso` and
`Carrable.comp_iso` are what three of TermCategory's lemmas wrap, from #468's S2 on, S3's three
slice lemmas are what TermCategory's three slice lemmas and the bridge's two slice reductions wrap,
from #468's S3 on, `IsTerminal` is what E6's adapter proves its `Cotensor.IsTerminalIn` equivalent
to, from #468's S4 on (`LocalisedStellar.ComonoidCategoryData`), and the other declarations are the
definitions they are stated with and the lemmas of their proofs.

**Hypotheses.** Every type is in `Type`: `Obj`, each `Hom X Y`, and the indices `I` of a transfer.
Besides one category `𝒞`, or two, `𝒜` and `ℬ`, with a transfer `T`, and the objects, arrows and
classes their statements name, the theorems assume exactly the following:
- `isIso_id`, `CategoryData.categoryLaws`, and the transfer's `comm_iff`, `isIso_iff`,
  `hasPullback_iff`, `noCone_iff`, `carrable_iff` and `noWeak_iff`: nothing, for arrows between
  indexed objects in the transfer's case;
- `IsIso.comp`: `𝒞.IsIso g` and `𝒞.IsIso f`;
- `cancel`: `𝒞.comp a b = 𝒞.id X`; `IsIso.cancel_left`: `𝒞.IsIso u` and
  `𝒞.comp u a = 𝒞.comp u b`;
- `IsPullback.mono_test`: `𝒞.IsPullback Ob c` and `𝒞.Reach Ob' Ob`;
- `HasPullback.mono` and `Carrable.mono`: the property for `Ob`, `𝒞.Reach Ob Ob'` and
  `𝒞.Reach Ob' Ob`;
- `NoCone.mono`, `NoWeak.mono` and `IsProd.mono`: the property for `Ob`, and `𝒞.Reach Ob' Ob`;
- `IsPullback.precomp_iso`: `𝒞.IsPullback Ob c` and `𝒞.IsIso ψ`, for `ψ : P' → P`;
- `Weak.of_iso`: `𝒞.Weak c S'` and `𝒞.IsIso κ`, for `κ : S' → S`; `NoWeak.of_iso`:
  `𝒞.NoWeak Ob p σ S` and `𝒞.IsIso κ`, for `κ : S' → S`;
- `IsProd.comp_iso`: `𝒞.IsProd Ob π₁ π₂` and `𝒞.IsIso θ`, for `θ : E → P`; `IsProd.iso_comp`:
  `𝒞.IsProd Ob π₁ π₂` and `𝒞.IsIso ψ`, for `ψ : Γ → Γ'`;
- `IsProd.iso`: `𝒞.IsProd Ob π₁ π₂`, `𝒞.IsProd Ob π₁' π₂'`, `Ob P` and `Ob P'`;
- `IsProd.swap`: `𝒞.IsProd Ob π₁ π₂`; `IsProd.assoc`: `𝒞.IsProd Ob a q`, `𝒞.IsProd Ob b c`,
  `𝒞.IsProd Ob t₁ t₂` and `Ob P`, for `a : P → A` and `q : P → Q`;
- `carrable_of_isIso`: `𝒞.IsIso p`, for every class `Ob`;
- `carrable_of_isProd`: `𝒞.IsProd Ob p q`, and, for every `Δ` with `Ob Δ`, an object `Q` with
  `Ob Q` and arrows `ρ₁ : Q → Δ` and `ρ₂ : Q → B` with `𝒞.IsProd Ob ρ₁ ρ₂`;
- `HasPullback.transport`, `NoCone.transport` and `NoWeak.transport`: the property for `(p, σ)`, and
  `𝒞.CospanEquiv p σ p' σ'`;
- `Carrable.comp_iso`: `𝒞.Carrable Ob p` and `𝒞.IsIso α`, for `α : E' → E`; `Carrable.iso_comp`:
  `𝒞.Carrable Ob p` and `𝒞.IsIso ψ`, for `ψ : Γ → Γ'`;
- `SliceCone.over_snd`, `hasSlicePullback_iff` and `sliceCarrable_iff` (#468's S3): nothing, for
  every object `B₀`, in `Ob` or not;
- `isProd_map`: `𝒜.IsProd T.InA π₁ π₂`.

The definitions `CospanEquiv.ofIsos` and `CospanEquiv.ofTarget` take isomorphisms `α`, `β` of the
sources, with `𝒞.comp p α = p'` and `𝒞.comp σ β = σ'`, or an isomorphism `ψ` of the target, with
`𝒞.comp ψ p = p'` and `𝒞.comp ψ σ = σ'`. No `hMGU`.

**Axioms** (`#print axioms`): none, but `Classical.choice` for `CospanEquiv.ofIsos`,
`CospanEquiv.ofTarget`, `Carrable.iso_comp` and `Carrable.mono`, through `Classical.choose` in the
two definitions. For the probe's 48, these are the axioms on the research branch, but for
`Carrable.comp_iso`, which used `Classical.choice` there, through `CospanEquiv.ofIsos`, and uses
none from #468's S2 on (below). The link lemma uses `propext`, `Classical.choice` and `Quot.sound`,
through the classical decision of whether two ends meet. The three lemmas of #468's S1 use none,
and neither do the seven declarations of #468's S3, nor `IsTerminal`, of #468's S4.

**What is not claimed.**
- Nothing about stellar resolution, its execution, the localised stellar model or R00. The
  categories that the bridge reads this in, its transfers, its stages and the theorems it carries to
  R00's `C` are the bridge's (`LocalisedStellar.TermCategoryBridge`, E12).
- No general category theory: no functors between whole categories, no natural transformations, no
  universal properties but these, no adjunctions and no equivalences of categories. Pullbacks and
  products are relative to a given class of stages or test objects, and terminal objects to a
  given class of objects, not to all objects; the uniqueness of their factorisations, and of the
  arrow to a terminal object, is Lean's equality of arrows.
- No slice category and no general limits (#468's S3): a slice is read through its cones, its
  pullbacks and its carrable maps over a fixed `B₀`, and is not built as a `CategoryData`.
- No terminal category and no nullary or finite products (#468's S4): `IsTerminal` is a property
  of an object relative to a class, with the object in the class; no category record is added for
  it, and neither the product of no objects nor products of finitely many are defined.
- A `FullyFaithfulTransfer` is a functor between the categories reindexed on `I`, not in general
  between the images of `a` and `b`. It is asked nothing on objects: neither injectivity nor
  surjectivity, nor that `a x = a y` force `b x = b y`. Products are carried one way
  (`isProd_map`), and no converse is claimed.
- The link lemma goes one way, as above. It does not give a `CategoryLaws` instance hom-types, and
  its composite of two arrows that do not meet, `f`, is a junk value.
- `CospanEquiv.ofIsos` takes as inverses those that `Classical.choose` gives, so it is not
  computable.
- The types are in `Type`, not in an arbitrary universe, as on the research branch.

**Records** (#58).
- issuecomment-7231409837 is agent L2's phase 5 of review 29's probe: the bridge from `Fam_×(M)` to
  R00's `C`, complete. Its method is this core of cones, pullbacks, carrability, weak pullbacks and
  products, with their invariance under isomorphism, read in three categories and carried by two
  fully faithful transfers [Lean research, branch `research/c3-r00-products` at bbc692f].
- The promotion: the package (issuecomment-7236523004, PR G5, the model-free transfer core);
  review 33 (issuecomment-7236752909, which allows it only if it is model-independent and adds no
  competing categorical infrastructure); the addendum (issuecomment-7237456343, §2: E0, beside
  `LocalisedStellar.LawRecords`, with the coordinator's decision to include the link lemma); and
  issuecomment-7238176614, which makes the link lemma a row of the rename map.

**Changes from the research proofs.** The probe `Probe/R00BridgeTransport.lean` of branch
`research/c3-r00-products` at 408998d (blob 672c52a, unchanged since the file's first commit,
a643322, so the same at bbc692f), its §1 and §2 ("Categories as data" and "Fully faithful functors
on indexed objects"): its 48 declarations, with statements and proofs unchanged but for two
things.
- The namespace is `TranscendentalSyntax.MLL.LocalisedStellar`, for the probe's
  `TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00`.
- The names are `CategoryData` and `FullyFaithfulTransfer`, for the probe's `bt_Cat` and
  `bt_Transfer`, in every name made from them.

The docstrings no longer name the research declarations that the probe's notions follow, which are
not in the library: agent L4's in `Probe/FamM.lean`, `Probe/FamMCarrable.lean` and
`Probe/FamMZero.lean`, and those of R00's `C` in `Probe/R00BridgeStatements.lean`. Field for field,
`IsIso`, `Cone`, `IsPullback`, `HasPullback` and `Carrable` are L4's `Hom.IsIso`, `Cone`,
`Cone.IsPullback`, `HasPullback` and `Carrable`, and `C`'s `CIsIso`, `CCone`, `CCone.IsPullback`,
`CHasPullback` and `CCarrable`, read in a category given as data. The docstrings of
`FullyFaithfulTransfer` and `CospanEquiv`, and the title of §2, also say what the two are not: a
functor between the images of `a` and `b`, and an isomorphism of cospans.

The probe imports `Probe.R00BridgeStatements` and opens `SourceStellar`. Its §1 and §2 use neither,
and this module imports only `LocalisedStellar.LawRecords`, for the link lemma, which is new. The
rest of the probe, the three categories, the two transfers, the stages and the transported
theorems, is the bridge's. The main library has no categorical structure, and no declaration of
the three libraries has the statement of one here (by type hash).

**Changes in #468's S1** (the plan of #468's section 2, issuecomment-7278319056, S1, approved with
its constraints in issuecomment-7285254931): three lemmas in `CategoryData`'s namespace, new, with
no axiom. No other declaration changes, and the import is unchanged.
- `IsIso.cancel_left`, after `cancel`: an isomorphism cancels on the left, by `cancel` with its
  inverse.
- `IsProd.swap`, after `IsProd.iso`: the factors of a product can be exchanged, for the same test
  objects.
- `IsProd.assoc`, after it: a product of a product is a product of the regrouped factors. It is
  relative, as the other product lemmas are: its test objects are the class `Ob`, and it asks
  `Ob P` of the pairing's source `P`, since `T`'s universal property gives the pairing `P → T` at
  the test object `P`. It returns the pairing's two equations with the product, as `IsProd.iso`
  returns its equations over the projections.

They are the generic forms of the bridge's `TermCategoryBridge.cancel_left` and of the steps of
its `isProd_postIso` and `isProd_assoc`, which were proved on `C`'s arrows, over all objects. The
bridge's five product lemmas, `TermCategoryBridge.isIso_id`, `cancel_left`, `isProd_postIso`,
`isProd_iso` and `isProd_assoc`, are now wrappers of `isIso_id`, `IsIso.cancel_left`,
`IsProd.iso_comp` with `IsProd.swap`, `IsProd.iso` and `IsProd.assoc`, with their statements
unchanged (`LocalisedStellar.TermCategoryBridge`'s header). The module stays what it was, the
notions and lemmas that the bridge states and uses, not a library of general category theory.

**Changes in #468's S2** (the plan of #468's section 2, issuecomment-7278319056, S2, approved with
its constraints in issuecomment-7285254931). One proof changes; no statement, name or import does.
- *`Carrable.comp_iso` is proved without choice.* Its proof was `HasPullback.transport` along
  `CospanEquiv.ofIsos`, which takes the inverse of `α` by `Classical.choose`. It now takes the
  inverse apart from `hα` inside the proof, as TermCategory's direct proof of
  `Carrable.comp_isIso` did, and builds with it, explicitly, the equivalence of cospans from
  `(p, σ)` to `(p ∘ α, σ)`, the identity on the second source; then `HasPullback.transport`, as
  before. Its axioms shrink, from `Classical.choice` to none.
- *Why.* TermCategory's `Hom.IsIso.comp`, `carrable_of_isIso` and `Carrable.comp_isIso` become
  wrappers of `IsIso.comp`, `carrable_of_isIso` and `Carrable.comp_iso`, read in
  `TermCategoryBridge.termCat`, which moves to the new `LocalisedStellar.TermCategoryData`. The
  approval's constraints let no declaration gain an axiom through the consolidation, and
  TermCategory's direct proofs used `propext` and `Quot.sound` only, as `termCat` does: through
  the old `Carrable.comp_iso`, the wrapper of `Carrable.comp_isIso` would have gained
  `Classical.choice`.
- *Unchanged*, as the approval's constraints ask: `Carrable.iso_comp` and `Carrable.mono`, which go
  through `CospanEquiv.ofTarget` and `CospanEquiv.ofIsos`, with `Classical.choice`; and the two
  definitions themselves.

**Changes in #468's S3** (the plan of #468's section 2, issuecomment-7278319056, S3, approved with
its constraints in issuecomment-7285254931). Seven declarations are new, in `CategoryData`'s
namespace, with no axiom, and so is the generated API of the structure `SliceCone`; no other
declaration changes, and the import is unchanged. The modules that import this one,
`LocalisedStellar.ComonoidCategoryData` and `LocalisedStellar.TermCategoryData` among them, see the
new declarations, and nothing else changes for them.
- *Slices*, after `Carrable.mono`: `SliceCone`, `SliceCone.over_snd`, `SliceCone.IsPullback`,
  `HasSlicePullback`, `SliceCarrable`, `hasSlicePullback_iff` and `sliceCarrable_iff`. They are
  TermCategory's slice notions and the proofs of its three slice lemmas
  (`LocalisedStellar.TermCategoryCarrable`, its section on slices), read in a category given as
  data, with `𝒞.comp` and `𝒞.assoc` for TermCategory's `Hom.comp` and `Hom.comp_assoc`. Like
  `IsPullback`, `HasPullback` and `Carrable`, they are relative to a class `Ob` of stages, and the
  base `B₀` need not be in it.
- *Why.* The slice reduction was proved twice, in TermCategory's `hasSlicePullback_iff` and in the
  bridge's `TermCategoryBridge.cHasSlicePullback_iff`. Now TermCategory's three slice lemmas are
  these lemmas read in `TermCategoryBridge.termCat`, through a repacking of TermCategory's slice
  cones, and the bridge's two slice reductions are these lemmas in E6's adapter, of whose slice
  notions `C`'s are abbreviations (`LocalisedStellar.TermCategoryCarrable`'s and
  `LocalisedStellar.TermCategoryBridge`'s headers).
- *Scope.* Only what that needs: no slice category is built as a `CategoryData`, and no general
  limits are added. The module stays what it was, the notions and lemmas that the bridge states and
  uses, not a library of general category theory.

**Changes in #468's S4** (the plan of #468's section 2, issuecomment-7278319056, S4, approved with
its constraints in issuecomment-7285254931). One definition is new, in `CategoryData`'s namespace,
with no axiom, and no declaration of the three libraries has its type (by type hash); no other
declaration changes, and the import is unchanged. The modules that import this one see it, and
nothing else changes for them.
- *Terminal objects*, after `IsProd`: `IsTerminal Ob T₀` says that `T₀` is in `Ob` and that every
  object of `Ob` has exactly one arrow to it, written as the module's other universal properties
  are, an arrow and every arrow equal to it. It is relative, as the pullbacks and the products are:
  a terminal object of the full subcategory on `Ob`, the membership of `T₀` included, and nothing is
  asked of the objects outside `Ob`.
- *Why.* The review of #462 (issuecomment-7256397472, follow-up 2) asks for terminality through
  E6's adapter once `CategoryData` has it, relative to a full subcategory, with the candidate's
  membership, and with no other category record. `LocalisedStellar.ComonoidCategoryData` proves
  its predicate `Cotensor.IsTerminalIn` equivalent to `IsTerminal` in `comonoidCategory S`, and
  reads Theorem T through it.
- *Scope.* Only that: no category record, no nullary or finite products and no general limits are
  added. The module stays what it was, the notions and lemmas that the bridge states and uses, not
  a library of general category theory; `IsTerminal` is stated for E6's adapter, through which the
  bridge reads `C`, and the bridge itself states no terminal object.

**Changes in the rename after #468's S4** (the review of #476, issuecomment-7290546652, which
recommends it as a separate, mechanical PR). The module was `LocalisedStellar.CarrableTransfer`.
Section 2 made it the owner of `CategoryData` and of its relative universal properties, of which
carrability is one, so it now bears the record's name, as its adapters do. No declaration is
renamed or changed, and nothing is split or added: only the module's name, its title and its scope
sentence change, with the imports and the references to it.

**Changes for R_c⁺'s coproducts** (the review of #519, 6156069189, item 9: "then bundled
IsCoprod/IsTerminal and independent comparison"). One definition is new, in `CategoryData`'s
namespace, with no axiom; no other declaration changes, and the import is unchanged. The modules
that import this one see it, and nothing else changes for them.
- *Coproducts*, after `IsProd`: `IsCoprod Ob ι₁ ι₂` says that every pair of arrows from the two
  summands into an object of `Ob` factors through `(ι₁, ι₂)`, uniquely. It is `IsProd` with every
  arrow reversed, written as `IsProd` is, an arrow with its two equations and every such arrow
  equal to it, and relative to a class `Ob` of test objects as `IsProd` is.
- *Why.* R_c⁺'s bundled category of case-defined arrows (`CaseTyped.ArrowCategory`'s
  `caseArrowCategory`) has binary coproducts (`CaseTyped.Coproducts`'
  `caseArrowCategory_isCoprod`), stated in the record in which its products
  (`CaseTyped.ProductUniversal`) and its terminal object (`CaseTyped.TerminalObject`) are, with no
  other category record.
- *Scope.* Only what that statement needs: the definition. No lemma about coproducts is added, no
  invariance under isomorphism or change of test objects, no transfer along
  `FullyFaithfulTransfer`, and no initial object or general colimit. The module stays what it was,
  the notions that its consumers state and the lemmas they use, not a library of general category
  theory.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

/-! ## 1. Categories as data -/

/-- **A category, as plain data**: objects, arrows, composition and identities, with the laws. -/
structure CategoryData where
  /-- The objects. -/
  Obj : Type
  /-- The arrows. -/
  Hom : Obj → Obj → Type
  /-- Composition: `comp g f` is `g ∘ f`. -/
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  /-- The identities. -/
  id : (X : Obj) → Hom X X
  /-- The left unit law. -/
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  /-- The right unit law. -/
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  /-- Associativity. -/
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

namespace CategoryData

variable (𝒞 : CategoryData)

/-- **An isomorphism**: an arrow with a two-sided inverse. -/
def IsIso {X Y : 𝒞.Obj} (f : 𝒞.Hom X Y) : Prop :=
  ∃ g : 𝒞.Hom Y X, 𝒞.comp f g = 𝒞.id Y ∧ 𝒞.comp g f = 𝒞.id X

/-- **A cone** over the cospan `E →p Γ ←σ Δ`, from the stage `D`: a commuting square. -/
structure Cone {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) (D : 𝒞.Obj) where
  /-- The leg into `E`. -/
  fst : 𝒞.Hom D E
  /-- The leg into `Δ`. -/
  snd : 𝒞.Hom D Δ
  /-- The square commutes. -/
  comm : 𝒞.comp p fst = 𝒞.comp σ snd

/-- **A pullback cone**, relative to the class `Ob` of stages: every cone from a stage in `Ob`
factors through it, uniquely. -/
def IsPullback (Ob : 𝒞.Obj → Prop) {E Γ Δ P : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ}
    (c : 𝒞.Cone p σ P) : Prop :=
  ∀ D, Ob D → ∀ d : 𝒞.Cone p σ D, ∃ m : 𝒞.Hom D P,
    (𝒞.comp c.fst m = d.fst ∧ 𝒞.comp c.snd m = d.snd) ∧
      ∀ m' : 𝒞.Hom D P, 𝒞.comp c.fst m' = d.fst → 𝒞.comp c.snd m' = d.snd → m' = m

/-- **`p` has a pullback along `σ`**, relative to `Ob`: a pullback cone whose apex is in `Ob`. -/
def HasPullback (Ob : 𝒞.Obj → Prop) {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) : Prop :=
  ∃ P, Ob P ∧ ∃ c : 𝒞.Cone p σ P, 𝒞.IsPullback Ob c

/-- **`p` is carrable**, relative to `Ob`: it has a pullback along every arrow into its codomain
from an object of `Ob`. -/
def Carrable (Ob : 𝒞.Obj → Prop) {E Γ : 𝒞.Obj} (p : 𝒞.Hom E Γ) : Prop :=
  ∀ Δ, Ob Δ → ∀ σ : 𝒞.Hom Δ Γ, 𝒞.HasPullback Ob p σ

/-- **No stage in `Ob` has a cone** over `p` and `σ`. -/
def NoCone (Ob : 𝒞.Obj → Prop) {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) : Prop :=
  ∀ D, Ob D → 𝒞.Cone p σ D → False

/-- **`c` is a weak pullback for the stage `S`**: every cone from `S` factors through it, with no
uniqueness asked. -/
def Weak {E Γ Δ R : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} (c : 𝒞.Cone p σ R)
    (S : 𝒞.Obj) : Prop :=
  ∀ d : 𝒞.Cone p σ S, ∃ m : 𝒞.Hom S R, 𝒞.comp c.fst m = d.fst ∧ 𝒞.comp c.snd m = d.snd

/-- **No cone from an apex in `Ob` is a weak pullback for the stage `S`.** -/
def NoWeak (Ob : 𝒞.Obj → Prop) {E Γ Δ : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) (S : 𝒞.Obj) :
    Prop :=
  ∀ R, Ob R → ∀ c : 𝒞.Cone p σ R, 𝒞.Weak c S → False

/-- **A product** of `Γ` and `B`, relative to the class `Ob` of test objects: every pair of arrows
from an object of `Ob` factors through `(π₁, π₂)`, uniquely. -/
def IsProd (Ob : 𝒞.Obj → Prop) {P Γ B : 𝒞.Obj} (π₁ : 𝒞.Hom P Γ) (π₂ : 𝒞.Hom P B) : Prop :=
  ∀ Z, Ob Z → ∀ (f : 𝒞.Hom Z Γ) (g : 𝒞.Hom Z B), ∃ h : 𝒞.Hom Z P,
    (𝒞.comp π₁ h = f ∧ 𝒞.comp π₂ h = g) ∧
      ∀ h' : 𝒞.Hom Z P, 𝒞.comp π₁ h' = f → 𝒞.comp π₂ h' = g → h' = h

/-- **A coproduct** of `Γ` and `B`, relative to the class `Ob` of test objects: every pair of
arrows into an object of `Ob` factors through `(ι₁, ι₂)`, uniquely. The dual of `IsProd`. -/
def IsCoprod (Ob : 𝒞.Obj → Prop) {P Γ B : 𝒞.Obj} (ι₁ : 𝒞.Hom Γ P) (ι₂ : 𝒞.Hom B P) : Prop :=
  ∀ Z, Ob Z → ∀ (f : 𝒞.Hom Γ Z) (g : 𝒞.Hom B Z), ∃ h : 𝒞.Hom P Z,
    (𝒞.comp h ι₁ = f ∧ 𝒞.comp h ι₂ = g) ∧
      ∀ h' : 𝒞.Hom P Z, 𝒞.comp h' ι₁ = f → 𝒞.comp h' ι₂ = g → h' = h

/-- **A terminal object**, relative to the class `Ob` of objects: an object of `Ob` into which
every object of `Ob` has exactly one arrow, that is, a terminal object of the full subcategory on
`Ob`. -/
def IsTerminal (Ob : 𝒞.Obj → Prop) (T₀ : 𝒞.Obj) : Prop :=
  Ob T₀ ∧ ∀ Z, Ob Z → ∃ f : 𝒞.Hom Z T₀, ∀ f' : 𝒞.Hom Z T₀, f' = f

/-- **Every object of `Ob` is isomorphic to one of `Ob'`**: it receives an isomorphism from
one. -/
def Reach (Ob Ob' : 𝒞.Obj → Prop) : Prop :=
  ∀ X, Ob X → ∃ Y, Ob' Y ∧ ∃ θ : 𝒞.Hom Y X, 𝒞.IsIso θ

variable {𝒞}

/-- **A cone, precomposed** with an arrow into its apex. -/
abbrev Cone.precomp {E Γ Δ P D : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} (c : 𝒞.Cone p σ P)
    (m : 𝒞.Hom D P) : 𝒞.Cone p σ D :=
  ⟨𝒞.comp c.fst m, 𝒞.comp c.snd m, by rw [← 𝒞.assoc, c.comm, 𝒞.assoc]⟩

/-! ### Isomorphisms -/

/-- **Identities are isomorphisms.** -/
theorem isIso_id (X : 𝒞.Obj) : 𝒞.IsIso (𝒞.id X) :=
  ⟨𝒞.id X, 𝒞.id_comp _, 𝒞.id_comp _⟩

/-- **Isomorphisms compose.** -/
theorem IsIso.comp {X Y Z : 𝒞.Obj} {g : 𝒞.Hom Y Z} {f : 𝒞.Hom X Y} (hg : 𝒞.IsIso g)
    (hf : 𝒞.IsIso f) : 𝒞.IsIso (𝒞.comp g f) := by
  obtain ⟨g', hg₁, hg₂⟩ := hg
  obtain ⟨f', hf₁, hf₂⟩ := hf
  refine ⟨𝒞.comp f' g', ?_, ?_⟩
  · rw [𝒞.assoc, ← 𝒞.assoc f, hf₁, 𝒞.id_comp, hg₁]
  · rw [𝒞.assoc, ← 𝒞.assoc g', hg₂, 𝒞.id_comp, hf₂]

/-- **Cancellation** against a one-sided inverse: `a ∘ (b ∘ u) = u` when `a ∘ b = 1`. -/
theorem cancel {X Y Z : 𝒞.Obj} {a : 𝒞.Hom Y X} {b : 𝒞.Hom X Y} (h : 𝒞.comp a b = 𝒞.id X)
    (u : 𝒞.Hom Z X) : 𝒞.comp a (𝒞.comp b u) = u := by
  rw [← 𝒞.assoc, h, 𝒞.id_comp]

/-- **An isomorphism cancels on the left**: `u ∘ a = u ∘ b` gives `a = b` when `u` is an
isomorphism, by `cancel` with its inverse. -/
theorem IsIso.cancel_left {X Y Z : 𝒞.Obj} {u : 𝒞.Hom Y Z} (hu : 𝒞.IsIso u) {a b : 𝒞.Hom X Y}
    (e : 𝒞.comp u a = 𝒞.comp u b) : a = b := by
  obtain ⟨u', -, hu₂⟩ := hu
  exact (𝒞.cancel hu₂ a).symm.trans ((congrArg (𝒞.comp u') e).trans (𝒞.cancel hu₂ b))

/-! ### Changing the stages -/

/-- **A pullback cone stays one for other test stages**, if each of them is isomorphic to one of
the first class. -/
theorem IsPullback.mono_test {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ P : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} {c : 𝒞.Cone p σ P} (hc : 𝒞.IsPullback Ob c) (hr : 𝒞.Reach Ob' Ob) :
    𝒞.IsPullback Ob' c := by
  intro D' hD' d'
  obtain ⟨D, hD, θ, θ', hθ₁, hθ₂⟩ := hr D' hD'
  obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc D hD (d'.precomp θ)
  refine ⟨𝒞.comp m θ', ⟨?_, ?_⟩, fun m' h₁ h₂ => ?_⟩
  · rw [← 𝒞.assoc, hm₁, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · rw [← 𝒞.assoc, hm₂, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · have : 𝒞.comp m' θ = m := hu _ (by rw [← 𝒞.assoc, h₁]) (by rw [← 𝒞.assoc, h₂])
    rw [← this, 𝒞.assoc, hθ₁, 𝒞.comp_id]

/-- **A pullback cone stays one when its apex is replaced by an isomorphic one.** -/
theorem IsPullback.precomp_iso {Ob : 𝒞.Obj → Prop} {E Γ Δ P P' : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} {c : 𝒞.Cone p σ P} (hc : 𝒞.IsPullback Ob c) {ψ : 𝒞.Hom P' P}
    (hψ : 𝒞.IsIso ψ) : 𝒞.IsPullback Ob (c.precomp ψ) := by
  obtain ⟨ψ', hψ₁, hψ₂⟩ := hψ
  intro D hD d
  obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc D hD d
  refine ⟨𝒞.comp ψ' m, ⟨?_, ?_⟩, fun m' h₁ h₂ => ?_⟩
  · rw [𝒞.assoc, 𝒞.cancel hψ₁, hm₁]
  · rw [𝒞.assoc, 𝒞.cancel hψ₁, hm₂]
  · have : 𝒞.comp ψ m' = m := hu _ (by rw [← 𝒞.assoc]; exact h₁) (by rw [← 𝒞.assoc]; exact h₂)
    rw [← this, 𝒞.cancel hψ₂]

/-- **Having a pullback does not depend on the stages**, up to isomorphism both ways. -/
theorem HasPullback.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.HasPullback Ob p σ) (h₁ : 𝒞.Reach Ob Ob') (h₂ : 𝒞.Reach Ob' Ob) :
    𝒞.HasPullback Ob' p σ := by
  obtain ⟨P, hP, c, hc⟩ := h
  obtain ⟨P', hP', ψ, hψ⟩ := h₁ P hP
  exact ⟨P', hP', c.precomp ψ, (hc.precomp_iso hψ).mono_test h₂⟩

/-- **Having no cone passes to stages that receive arrows from the first ones.** -/
theorem NoCone.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.NoCone Ob p σ) (hr : 𝒞.Reach Ob' Ob) : 𝒞.NoCone Ob' p σ := by
  intro D' hD' d'
  obtain ⟨D, hD, θ, -⟩ := hr D' hD'
  exact h D hD (d'.precomp θ)

/-- **Having no weak pullback passes to apexes isomorphic to the first ones.** -/
theorem NoWeak.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ Δ S : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.NoWeak Ob p σ S) (hr : 𝒞.Reach Ob' Ob) : 𝒞.NoWeak Ob' p σ S := by
  intro R' hR' c' hw'
  obtain ⟨R, hR, θ, θ', hθ₁, -⟩ := hr R' hR'
  refine h R hR (c'.precomp θ) fun d => ?_
  obtain ⟨m, h₁, h₂⟩ := hw' d
  exact ⟨𝒞.comp θ' m, by rw [𝒞.assoc, 𝒞.cancel hθ₁, h₁], by rw [𝒞.assoc, 𝒞.cancel hθ₁, h₂]⟩

/-- **A weak pullback for a stage is one for every isomorphic stage.** -/
theorem Weak.of_iso {E Γ Δ R S S' : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ}
    {c : 𝒞.Cone p σ R} (h : 𝒞.Weak c S') {κ : 𝒞.Hom S' S} (hκ : 𝒞.IsIso κ) : 𝒞.Weak c S := by
  obtain ⟨κ', hκ₁, -⟩ := hκ
  intro d
  obtain ⟨m, h₁, h₂⟩ := h (d.precomp κ)
  refine ⟨𝒞.comp m κ', ?_, ?_⟩
  · rw [← 𝒞.assoc, h₁, 𝒞.assoc, hκ₁, 𝒞.comp_id]
  · rw [← 𝒞.assoc, h₂, 𝒞.assoc, hκ₁, 𝒞.comp_id]

/-- **Having no weak pullback for a stage passes to every isomorphic stage.** -/
theorem NoWeak.of_iso {Ob : 𝒞.Obj → Prop} {E Γ Δ S S' : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} (h : 𝒞.NoWeak Ob p σ S) {κ : 𝒞.Hom S' S} (hκ : 𝒞.IsIso κ) :
    𝒞.NoWeak Ob p σ S' :=
  fun R hR c hw => h R hR c (hw.of_iso hκ)

/-- **A product stays one for other test objects**, if each of them is isomorphic to one of the
first class. -/
theorem IsProd.mono {Ob Ob' : 𝒞.Obj → Prop} {P Γ B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ}
    {π₂ : 𝒞.Hom P B} (h : 𝒞.IsProd Ob π₁ π₂) (hr : 𝒞.Reach Ob' Ob) : 𝒞.IsProd Ob' π₁ π₂ := by
  intro Z' hZ' f g
  obtain ⟨Z, hZ, θ, θ', hθ₁, -⟩ := hr Z' hZ'
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h Z hZ (𝒞.comp f θ) (𝒞.comp g θ)
  refine ⟨𝒞.comp k θ', ⟨?_, ?_⟩, fun k' h₁ h₂ => ?_⟩
  · rw [← 𝒞.assoc, hk₁, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · rw [← 𝒞.assoc, hk₂, 𝒞.assoc, hθ₁, 𝒞.comp_id]
  · have : 𝒞.comp k' θ = k := hu _ (by rw [← 𝒞.assoc, h₁]) (by rw [← 𝒞.assoc, h₂])
    rw [← this, 𝒞.assoc, hθ₁, 𝒞.comp_id]

/-! ### Products -/

/-- **A product stays one when its object is replaced by an isomorphic one.** -/
theorem IsProd.comp_iso {Ob : 𝒞.Obj → Prop} {P E Γ B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ}
    {π₂ : 𝒞.Hom P B} (h : 𝒞.IsProd Ob π₁ π₂) {θ : 𝒞.Hom E P} (hθ : 𝒞.IsIso θ) :
    𝒞.IsProd Ob (𝒞.comp π₁ θ) (𝒞.comp π₂ θ) := by
  obtain ⟨θ', hθ₁, hθ₂⟩ := hθ
  intro Z hZ f g
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h Z hZ f g
  refine ⟨𝒞.comp θ' k, ⟨?_, ?_⟩, fun k' h₁ h₂ => ?_⟩
  · rw [𝒞.assoc, 𝒞.cancel hθ₁, hk₁]
  · rw [𝒞.assoc, 𝒞.cancel hθ₁, hk₂]
  · have : 𝒞.comp θ k' = k := hu _ (by rw [← 𝒞.assoc]; exact h₁) (by rw [← 𝒞.assoc]; exact h₂)
    rw [← this, 𝒞.cancel hθ₂]

/-- **A product stays one when its first factor is replaced by an isomorphic one.** -/
theorem IsProd.iso_comp {Ob : 𝒞.Obj → Prop} {P Γ Γ' B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ}
    {π₂ : 𝒞.Hom P B} (h : 𝒞.IsProd Ob π₁ π₂) {ψ : 𝒞.Hom Γ Γ'} (hψ : 𝒞.IsIso ψ) :
    𝒞.IsProd Ob (𝒞.comp ψ π₁) π₂ := by
  obtain ⟨ψ', hψ₁, hψ₂⟩ := hψ
  intro Z hZ f g
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h Z hZ (𝒞.comp ψ' f) g
  refine ⟨k, ⟨?_, hk₂⟩, fun k' h₁ h₂ => hu k' ?_ h₂⟩
  · rw [𝒞.assoc, hk₁, 𝒞.cancel hψ₁]
  · rw [← h₁, 𝒞.assoc, 𝒞.cancel hψ₂]

/-- **Two products of the same objects are isomorphic**, compatibly with the projections, when
both objects are test objects. -/
theorem IsProd.iso {Ob : 𝒞.Obj → Prop} {P P' Γ B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ} {π₂ : 𝒞.Hom P B}
    {π₁' : 𝒞.Hom P' Γ} {π₂' : 𝒞.Hom P' B} (h : 𝒞.IsProd Ob π₁ π₂) (h' : 𝒞.IsProd Ob π₁' π₂')
    (hP : Ob P) (hP' : Ob P') :
    ∃ θ : 𝒞.Hom P P', 𝒞.IsIso θ ∧ 𝒞.comp π₁' θ = π₁ ∧ 𝒞.comp π₂' θ = π₂ := by
  obtain ⟨θ, ⟨hθ₁, hθ₂⟩, -⟩ := h' P hP π₁ π₂
  obtain ⟨θ', ⟨hθ₁', hθ₂'⟩, -⟩ := h P' hP' π₁' π₂'
  obtain ⟨_, -, hu'⟩ := h' P' hP' π₁' π₂'
  obtain ⟨_, -, hu⟩ := h P hP π₁ π₂
  refine ⟨θ, ⟨θ', ?_, ?_⟩, hθ₁, hθ₂⟩
  · rw [hu' (𝒞.comp θ θ') (by rw [← 𝒞.assoc, hθ₁, hθ₁']) (by rw [← 𝒞.assoc, hθ₂, hθ₂']),
      hu' (𝒞.id P') (𝒞.comp_id _) (𝒞.comp_id _)]
  · rw [hu (𝒞.comp θ' θ) (by rw [← 𝒞.assoc, hθ₁', hθ₁]) (by rw [← 𝒞.assoc, hθ₂', hθ₂]),
      hu (𝒞.id P) (𝒞.comp_id _) (𝒞.comp_id _)]

/-- **The factors of a product can be exchanged**: `(π₂, π₁)` is a product of `B` and `Γ`, for the
same test objects. -/
theorem IsProd.swap {Ob : 𝒞.Obj → Prop} {P Γ B : 𝒞.Obj} {π₁ : 𝒞.Hom P Γ} {π₂ : 𝒞.Hom P B}
    (h : 𝒞.IsProd Ob π₁ π₂) : 𝒞.IsProd Ob π₂ π₁ := by
  intro Z hZ g f
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h Z hZ f g
  exact ⟨k, ⟨hk₂, hk₁⟩, fun k' h₂ h₁ => hu k' h₁ h₂⟩

/-- **A product of a product is a product of the regrouped factors**: if `P` is a product of `A`
and `Q`, with `a` and `q`, `Q` one of `B` and `C`, with `b` and `c`, and `T` one of `A` and `B`,
with `t₁` and `t₂`, then `P` is a product of `T` and `C`, with the pairing `r : P → T` of `a` and
`b ∘ q` (`t₁ ∘ r = a` and `t₂ ∘ r = b ∘ q`) and with `c ∘ q`. The test objects are those of `Ob`,
and `P` must be one of them: the pairing is `T`'s factorisation at the test object `P`. -/
theorem IsProd.assoc {Ob : 𝒞.Obj → Prop} {A B C P Q T : 𝒞.Obj} {a : 𝒞.Hom P A}
    {q : 𝒞.Hom P Q} (haq : 𝒞.IsProd Ob a q) {b : 𝒞.Hom Q B} {c : 𝒞.Hom Q C}
    (hbc : 𝒞.IsProd Ob b c) {t₁ : 𝒞.Hom T A} {t₂ : 𝒞.Hom T B} (ht : 𝒞.IsProd Ob t₁ t₂)
    (hP : Ob P) :
    ∃ r : 𝒞.Hom P T, (𝒞.comp t₁ r = a ∧ 𝒞.comp t₂ r = 𝒞.comp b q) ∧
      𝒞.IsProd Ob r (𝒞.comp c q) := by
  obtain ⟨r, ⟨er₁, er₂⟩, -⟩ := ht P hP a (𝒞.comp b q)
  refine ⟨r, ⟨er₁, er₂⟩, fun Z hZ f g => ?_⟩
  obtain ⟨k, ⟨ek₁, ek₂⟩, hk⟩ := hbc Z hZ (𝒞.comp t₂ f) g
  obtain ⟨m, ⟨em₁, em₂⟩, hm⟩ := haq Z hZ (𝒞.comp t₁ f) k
  obtain ⟨_, -, hu⟩ := ht Z hZ (𝒞.comp t₁ f) (𝒞.comp t₂ f)
  have erm : 𝒞.comp r m = f :=
    (hu (𝒞.comp r m) (by rw [← 𝒞.assoc, er₁, em₁])
      (by rw [← 𝒞.assoc, er₂, 𝒞.assoc, em₂, ek₁])).trans (hu f rfl rfl).symm
  refine ⟨m, ⟨erm, by rw [𝒞.assoc, em₂, ek₂]⟩, fun m' e₁ e₂ => hm m' ?_ ?_⟩
  · rw [← e₁, ← 𝒞.assoc, er₁]
  · exact hk (𝒞.comp q m') (by rw [← 𝒞.assoc, ← er₂, 𝒞.assoc, e₁]) (by rw [← 𝒞.assoc, e₂])

/-- **Isomorphisms are carrable**: the pullback along `σ` is the source of `σ`. -/
theorem carrable_of_isIso (Ob : 𝒞.Obj → Prop) {E Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (hp : 𝒞.IsIso p) : 𝒞.Carrable Ob p := by
  obtain ⟨q, hpq, hqp⟩ := hp
  intro Δ hΔ σ
  refine ⟨Δ, hΔ, ⟨𝒞.comp q σ, 𝒞.id Δ, ?_⟩, fun D _ d => ⟨d.snd, ⟨?_, 𝒞.id_comp _⟩,
    fun m' _ h₂ => ?_⟩⟩
  · rw [𝒞.cancel hpq, 𝒞.comp_id]
  · rw [𝒞.assoc, ← d.comm, 𝒞.cancel hqp]
  · rw [← h₂, 𝒞.id_comp]

/-- **The pullback of a product projection**, without a chosen product: if `(E, p, q)` is a product
of `Γ` and `B`, and every stage `Δ` has a product `Q` with `B` that is a stage too, then `p` is
carrable. Along `σ : Δ → Γ`, the pullback is `Q`, with the legs `⟨σ ∘ ρ₁, ρ₂⟩` and `ρ₁`. -/
theorem carrable_of_isProd {Ob : 𝒞.Obj → Prop} {E Γ B : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    {q : 𝒞.Hom E B} (hpq : 𝒞.IsProd Ob p q)
    (hprod : ∀ Δ, Ob Δ → ∃ Q, Ob Q ∧ ∃ (ρ₁ : 𝒞.Hom Q Δ) (ρ₂ : 𝒞.Hom Q B), 𝒞.IsProd Ob ρ₁ ρ₂) :
    𝒞.Carrable Ob p := by
  intro Δ hΔ σ
  obtain ⟨Q, hQ, ρ₁, ρ₂, hρ⟩ := hprod Δ hΔ
  obtain ⟨h₀, ⟨h₀₁, h₀₂⟩, -⟩ := hpq Q hQ (𝒞.comp σ ρ₁) ρ₂
  refine ⟨Q, hQ, ⟨h₀, ρ₁, h₀₁⟩, fun D hD d => ?_⟩
  obtain ⟨m, ⟨hm₁, hm₂⟩, hmu⟩ := hρ D hD d.snd (𝒞.comp q d.fst)
  obtain ⟨_, -, hu⟩ := hpq D hD (𝒞.comp p d.fst) (𝒞.comp q d.fst)
  have e₁ : 𝒞.comp p (𝒞.comp h₀ m) = 𝒞.comp p d.fst := by
    rw [← 𝒞.assoc, h₀₁, 𝒞.assoc, hm₁, d.comm]
  have e₂ : 𝒞.comp q (𝒞.comp h₀ m) = 𝒞.comp q d.fst := by
    rw [← 𝒞.assoc, h₀₂, hm₂]
  refine ⟨m, ⟨?_, hm₁⟩, fun m' h₁ h₂ => hmu m' h₂ ?_⟩
  · show 𝒞.comp h₀ m = d.fst
    rw [hu _ e₁ e₂, hu d.fst rfl rfl]
  · rw [← h₁, ← 𝒞.assoc, h₀₂]

/-! ### Equivalences of cospans -/

variable (𝒞) in
/-- **An equivalence of cospans**: mutually inverse arrows between the sources of `(p, σ)` and
those of `(p', σ')`, which carry commuting squares to commuting squares, both ways. It is an
equivalence of the legs that preserves cones, not in general an isomorphism of cospans: it has no
field for an isomorphism of the targets `Γ` and `Γ'`. -/
structure CospanEquiv {E Γ Δ E' Γ' Δ' : 𝒞.Obj} (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ)
    (p' : 𝒞.Hom E' Γ') (σ' : 𝒞.Hom Δ' Γ') where
  /-- The arrow between the first sources. -/
  α : 𝒞.Hom E E'
  /-- Its inverse. -/
  α' : 𝒞.Hom E' E
  /-- The arrow between the second sources. -/
  β : 𝒞.Hom Δ Δ'
  /-- Its inverse. -/
  β' : 𝒞.Hom Δ' Δ
  /-- `α ∘ α' = 1`. -/
  αα' : 𝒞.comp α α' = 𝒞.id E'
  /-- `α' ∘ α = 1`. -/
  α'α : 𝒞.comp α' α = 𝒞.id E
  /-- `β ∘ β' = 1`. -/
  ββ' : 𝒞.comp β β' = 𝒞.id Δ'
  /-- `β' ∘ β = 1`. -/
  β'β : 𝒞.comp β' β = 𝒞.id Δ
  /-- Commuting squares go to commuting squares. -/
  comm : ∀ {D : 𝒞.Obj} (u : 𝒞.Hom D E) (v : 𝒞.Hom D Δ), 𝒞.comp p u = 𝒞.comp σ v →
    𝒞.comp p' (𝒞.comp α u) = 𝒞.comp σ' (𝒞.comp β v)
  /-- And back. -/
  comm' : ∀ {D : 𝒞.Obj} (u : 𝒞.Hom D E') (v : 𝒞.Hom D Δ'), 𝒞.comp p' u = 𝒞.comp σ' v →
    𝒞.comp p (𝒞.comp α' u) = 𝒞.comp σ (𝒞.comp β' v)

section CospanEquiv

variable {E Γ Δ E' Γ' Δ' : 𝒞.Obj} {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} {p' : 𝒞.Hom E' Γ'}
  {σ' : 𝒞.Hom Δ' Γ'}

/-- **Pullbacks are carried along an equivalence of cospans**, with the same apex. -/
theorem HasPullback.transport {Ob : 𝒞.Obj → Prop} (h : 𝒞.HasPullback Ob p σ)
    (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.HasPullback Ob p' σ' := by
  obtain ⟨P, hP, c, hc⟩ := h
  refine ⟨P, hP, ⟨𝒞.comp e.α c.fst, 𝒞.comp e.β c.snd, e.comm _ _ c.comm⟩, fun D hD d => ?_⟩
  obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ :=
    hc D hD ⟨𝒞.comp e.α' d.fst, 𝒞.comp e.β' d.snd, e.comm' _ _ d.comm⟩
  refine ⟨m, ⟨?_, ?_⟩, fun m' h₁ h₂ => hu m' ?_ ?_⟩
  · show 𝒞.comp (𝒞.comp e.α c.fst) m = d.fst
    rw [𝒞.assoc, hm₁, 𝒞.cancel e.αα']
  · show 𝒞.comp (𝒞.comp e.β c.snd) m = d.snd
    rw [𝒞.assoc, hm₂, 𝒞.cancel e.ββ']
  · show 𝒞.comp c.fst m' = 𝒞.comp e.α' d.fst
    rw [← h₁, 𝒞.assoc, 𝒞.cancel e.α'α]
  · show 𝒞.comp c.snd m' = 𝒞.comp e.β' d.snd
    rw [← h₂, 𝒞.assoc, 𝒞.cancel e.β'β]

/-- **Having no cone is carried along an equivalence of cospans.** -/
theorem NoCone.transport {Ob : 𝒞.Obj → Prop} (h : 𝒞.NoCone Ob p σ)
    (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.NoCone Ob p' σ' :=
  fun D hD d => h D hD ⟨𝒞.comp e.α' d.fst, 𝒞.comp e.β' d.snd, e.comm' _ _ d.comm⟩

/-- **Having no weak pullback is carried along an equivalence of cospans.** -/
theorem NoWeak.transport {Ob : 𝒞.Obj → Prop} {S : 𝒞.Obj} (h : 𝒞.NoWeak Ob p σ S)
    (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.NoWeak Ob p' σ' S := by
  intro R hR c hw
  refine h R hR ⟨𝒞.comp e.α' c.fst, 𝒞.comp e.β' c.snd, e.comm' _ _ c.comm⟩ fun d => ?_
  obtain ⟨m, h₁, h₂⟩ := hw ⟨𝒞.comp e.α d.fst, 𝒞.comp e.β d.snd, e.comm _ _ d.comm⟩
  refine ⟨m, ?_, ?_⟩
  · show 𝒞.comp (𝒞.comp e.α' c.fst) m = d.fst
    rw [𝒞.assoc, h₁, 𝒞.cancel e.α'α]
  · show 𝒞.comp (𝒞.comp e.β' c.snd) m = d.snd
    rw [𝒞.assoc, h₂, 𝒞.cancel e.β'β]

/-- **The equivalence of cospans given by isomorphisms of the sources**: `(p, σ)` and
`(p ∘ α, σ ∘ β)`. -/
noncomputable def CospanEquiv.ofIsos {α : 𝒞.Hom E' E} {β : 𝒞.Hom Δ' Δ} (hα : 𝒞.IsIso α)
    (hβ : 𝒞.IsIso β) {p' : 𝒞.Hom E' Γ} {σ' : 𝒞.Hom Δ' Γ} (hp : 𝒞.comp p α = p')
    (hσ : 𝒞.comp σ β = σ') : 𝒞.CospanEquiv p σ p' σ' where
  α := Classical.choose hα
  α' := α
  β := Classical.choose hβ
  β' := β
  αα' := (Classical.choose_spec hα).2
  α'α := (Classical.choose_spec hα).1
  ββ' := (Classical.choose_spec hβ).2
  β'β := (Classical.choose_spec hβ).1
  comm u v h := by
    rw [← hp, ← hσ, 𝒞.assoc, 𝒞.cancel (Classical.choose_spec hα).1, 𝒞.assoc,
      𝒞.cancel (Classical.choose_spec hβ).1, h]
  comm' u v h := by
    rw [← hp, ← hσ] at h
    rw [← 𝒞.assoc, h, 𝒞.assoc]

/-- **The equivalence of cospans given by an isomorphism of the target**: `(p, σ)` and
`(ψ ∘ p, ψ ∘ σ)`, with the same cones. -/
noncomputable def CospanEquiv.ofTarget {ψ : 𝒞.Hom Γ Γ'} (hψ : 𝒞.IsIso ψ) {p' : 𝒞.Hom E Γ'}
    {σ' : 𝒞.Hom Δ Γ'} (hp : 𝒞.comp ψ p = p') (hσ : 𝒞.comp ψ σ = σ') :
    𝒞.CospanEquiv p σ p' σ' where
  α := 𝒞.id E
  α' := 𝒞.id E
  β := 𝒞.id Δ
  β' := 𝒞.id Δ
  αα' := 𝒞.id_comp _
  α'α := 𝒞.id_comp _
  ββ' := 𝒞.id_comp _
  β'β := 𝒞.id_comp _
  comm u v h := by
    rw [𝒞.id_comp, 𝒞.id_comp, ← hp, ← hσ, 𝒞.assoc, 𝒞.assoc, h]
  comm' u v h := by
    rw [𝒞.id_comp, 𝒞.id_comp, ← 𝒞.cancel (Classical.choose_spec hψ).2 (𝒞.comp p u),
      ← 𝒞.cancel (Classical.choose_spec hψ).2 (𝒞.comp σ v), ← 𝒞.assoc ψ, ← 𝒞.assoc ψ, hp, hσ,
      h]

/-- **The inverse equivalence of cospans.** -/
def CospanEquiv.symm (e : 𝒞.CospanEquiv p σ p' σ') : 𝒞.CospanEquiv p' σ' p σ where
  α := e.α'
  α' := e.α
  β := e.β'
  β' := e.β
  αα' := e.α'α
  α'α := e.αα'
  ββ' := e.β'β
  β'β := e.ββ'
  comm := e.comm'
  comm' := e.comm

end CospanEquiv

/-- **Carrability is invariant under an isomorphism of the source.** The equivalence of cospans
from `(p, σ)` to `(p ∘ α, σ)` is built with the inverse that `hα` gives, taken apart inside the
proof, so the proof chooses nothing (`CospanEquiv.ofIsos` would choose the inverse). -/
theorem Carrable.comp_iso {Ob : 𝒞.Obj → Prop} {E E' Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (hp : 𝒞.Carrable Ob p) {α : 𝒞.Hom E' E} (hα : 𝒞.IsIso α) : 𝒞.Carrable Ob (𝒞.comp p α) := by
  obtain ⟨α', hαα', hα'α⟩ := hα
  intro Δ hΔ σ
  refine (hp Δ hΔ σ).transport
    ⟨α', α, 𝒞.id Δ, 𝒞.id Δ, hα'α, hαα', 𝒞.id_comp _, 𝒞.id_comp _, fun u v h => ?_, fun u v h => ?_⟩
  · rw [𝒞.assoc, 𝒞.cancel hαα', 𝒞.id_comp, h]
  · rw [𝒞.id_comp, ← 𝒞.assoc, h]

/-- **Carrability is invariant under an isomorphism of the target.** -/
theorem Carrable.iso_comp {Ob : 𝒞.Obj → Prop} {E Γ Γ' : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (hp : 𝒞.Carrable Ob p) {ψ : 𝒞.Hom Γ Γ'} (hψ : 𝒞.IsIso ψ) : 𝒞.Carrable Ob (𝒞.comp ψ p) := by
  obtain ⟨ψ', hψ₁, -⟩ := _root_.id hψ
  intro Δ hΔ σ
  exact (hp Δ hΔ (𝒞.comp ψ' σ)).transport (CospanEquiv.ofTarget hψ rfl (𝒞.cancel hψ₁ σ))

/-- **Carrability does not depend on the stages**, up to isomorphism both ways. -/
theorem Carrable.mono {Ob Ob' : 𝒞.Obj → Prop} {E Γ : 𝒞.Obj} {p : 𝒞.Hom E Γ}
    (h : 𝒞.Carrable Ob p) (h₁ : 𝒞.Reach Ob Ob') (h₂ : 𝒞.Reach Ob' Ob) : 𝒞.Carrable Ob' p := by
  intro Δ' hΔ' σ'
  obtain ⟨Δ, hΔ, θ, θ', hθ₁, hθ₂⟩ := h₂ Δ' hΔ'
  exact ((h Δ hΔ (𝒞.comp σ' θ)).transport (CospanEquiv.ofIsos (isIso_id E) ⟨θ, hθ₂, hθ₁⟩
    (𝒞.comp_id p) (by rw [𝒞.assoc, hθ₁, 𝒞.comp_id]))).mono h₁ h₂

/-! ### Slices

The slice over an object `B₀`, through its cones: no slice category is built. Its pullbacks are
relative to a class `Ob` of stages, as the category's are, and `B₀` need not be in `Ob`. -/

variable (𝒞) in
/-- **A cone in the slice over `B₀`**, from the stage `(D, d)`, over `p : (E, γ ∘ p) → (Γ, γ)` and
`σ : (Δ, γ ∘ σ) → (Γ, γ)`: a cone whose first leg is a map over `B₀`. Its second leg then is one
too (`SliceCone.over_snd`). -/
structure SliceCone {E Γ Δ B₀ : 𝒞.Obj} (γ : 𝒞.Hom Γ B₀) (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ)
    (D : 𝒞.Obj) (d : 𝒞.Hom D B₀) extends 𝒞.Cone p σ D where
  /-- The first leg is a map over `B₀`. -/
  over : 𝒞.comp (𝒞.comp γ p) fst = d

/-- **The second leg of a cone in the slice is a map over `B₀` too**, since the square
commutes. -/
theorem SliceCone.over_snd {E Γ Δ B₀ D : 𝒞.Obj} {γ : 𝒞.Hom Γ B₀} {p : 𝒞.Hom E Γ}
    {σ : 𝒞.Hom Δ Γ} {d : 𝒞.Hom D B₀} (c : 𝒞.SliceCone γ p σ D d) :
    𝒞.comp (𝒞.comp γ σ) c.snd = d :=
  (show 𝒞.comp (𝒞.comp γ σ) c.snd = 𝒞.comp (𝒞.comp γ p) c.fst by
    rw [𝒞.assoc, 𝒞.assoc, c.comm]).trans c.over

/-- **A pullback cone in the slice over `B₀`**, relative to the class `Ob` of stages: every cone in
the slice from a stage `(D, d)`, with `D` in `Ob`, factors through it by a unique map over `B₀`. -/
def SliceCone.IsPullback (Ob : 𝒞.Obj → Prop) {E Γ Δ B₀ P : 𝒞.Obj} {γ : 𝒞.Hom Γ B₀}
    {p : 𝒞.Hom E Γ} {σ : 𝒞.Hom Δ Γ} {π : 𝒞.Hom P B₀} (c : 𝒞.SliceCone γ p σ P π) : Prop :=
  ∀ D, Ob D → ∀ (d : 𝒞.Hom D B₀) (e : 𝒞.SliceCone γ p σ D d), ∃ m : 𝒞.Hom D P,
    (𝒞.comp π m = d ∧ 𝒞.comp c.fst m = e.fst ∧ 𝒞.comp c.snd m = e.snd) ∧
      ∀ m' : 𝒞.Hom D P, 𝒞.comp π m' = d → 𝒞.comp c.fst m' = e.fst → 𝒞.comp c.snd m' = e.snd →
        m' = m

variable (𝒞) in
/-- **`p` has a pullback along `σ` in the slice over `B₀`**, relative to `Ob`: a pullback cone in
the slice whose apex is in `Ob`. -/
def HasSlicePullback (Ob : 𝒞.Obj → Prop) {E Γ Δ B₀ : 𝒞.Obj} (γ : 𝒞.Hom Γ B₀) (p : 𝒞.Hom E Γ)
    (σ : 𝒞.Hom Δ Γ) : Prop :=
  ∃ P, Ob P ∧ ∃ (π : 𝒞.Hom P B₀) (c : 𝒞.SliceCone γ p σ P π), c.IsPullback Ob

variable (𝒞) in
/-- **`p : (E, γ ∘ p) → (Γ, γ)` is carrable in the slice over `B₀`**, relative to `Ob`: it has a
pullback in the slice along every map `σ : (Δ, γ ∘ σ) → (Γ, γ)` from an object of `Ob`. -/
def SliceCarrable (Ob : 𝒞.Obj → Prop) {E Γ B₀ : 𝒞.Obj} (γ : 𝒞.Hom Γ B₀) (p : 𝒞.Hom E Γ) :
    Prop :=
  ∀ Δ, Ob Δ → ∀ σ : 𝒞.Hom Δ Γ, 𝒞.HasSlicePullback Ob γ p σ

/-- **Pullbacks in a slice are the pullbacks of the category**, for the same class of stages: a
pullback cone's first leg puts it over `B₀`, and a factorisation through a pullback cone is a map
over `B₀` automatically. -/
theorem hasSlicePullback_iff (Ob : 𝒞.Obj → Prop) {E Γ Δ B₀ : 𝒞.Obj} (γ : 𝒞.Hom Γ B₀)
    (p : 𝒞.Hom E Γ) (σ : 𝒞.Hom Δ Γ) : 𝒞.HasSlicePullback Ob γ p σ ↔ 𝒞.HasPullback Ob p σ := by
  constructor
  · rintro ⟨P, hP, π, c, hc⟩
    refine ⟨P, hP, c.toCone, fun D hD e => ?_⟩
    obtain ⟨m, ⟨-, hm₁, hm₂⟩, hu⟩ := hc D hD _ ⟨e, rfl⟩
    refine ⟨m, ⟨hm₁, hm₂⟩, fun m' h₁ h₂ => hu m' ?_ h₁ h₂⟩
    rw [← c.over, 𝒞.assoc]
    exact congrArg (fun f => 𝒞.comp (𝒞.comp γ p) f) h₁
  · rintro ⟨P, hP, c, hc⟩
    refine ⟨P, hP, 𝒞.comp (𝒞.comp γ p) c.fst, ⟨c, rfl⟩, fun D hD d e => ?_⟩
    obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc D hD e.toCone
    refine ⟨m, ⟨?_, hm₁, hm₂⟩, fun m' _ h₁ h₂ => hu m' h₁ h₂⟩
    rw [𝒞.assoc]
    change 𝒞.comp (𝒞.comp γ p) (𝒞.comp c.fst m) = d
    rw [hm₁]
    exact e.over

/-- **Carrability in a slice is carrability in the category**, for the same class of stages. -/
theorem sliceCarrable_iff (Ob : 𝒞.Obj → Prop) {E Γ B₀ : 𝒞.Obj} (γ : 𝒞.Hom Γ B₀)
    (p : 𝒞.Hom E Γ) : 𝒞.SliceCarrable Ob γ p ↔ 𝒞.Carrable Ob p :=
  ⟨fun h Δ hΔ σ => (hasSlicePullback_iff Ob γ p σ).mp (h Δ hΔ σ),
    fun h Δ hΔ σ => (hasSlicePullback_iff Ob γ p σ).mpr (h Δ hΔ σ)⟩

end CategoryData

/-! ## 2. Fully faithful functors between reindexed categories -/

/-- **A fully faithful functor between the categories reindexed on `I`**: objects `a x` of `𝒜` and
`b x` of `ℬ`, indexed by `I`, and a bijection on every hom-set between them that preserves
composition and identities. Its objects are the indices: `a x = a y` does not force `b x = b y`, so
it need not be a functor between the images of `a` and `b`. -/
structure FullyFaithfulTransfer (𝒜 ℬ : CategoryData) where
  /-- The indices. -/
  I : Type
  /-- The objects of `𝒜`. -/
  a : I → 𝒜.Obj
  /-- The objects of `ℬ`. -/
  b : I → ℬ.Obj
  /-- The functor on arrows. -/
  F : (x y : I) → 𝒜.Hom (a x) (a y) → ℬ.Hom (b x) (b y)
  /-- It is faithful. -/
  inj : ∀ x y, Function.Injective (F x y)
  /-- It is full. -/
  surj : ∀ x y, Function.Surjective (F x y)
  /-- It preserves composition. -/
  map_comp : ∀ x y z (g : 𝒜.Hom (a y) (a z)) (f : 𝒜.Hom (a x) (a y)),
    F x z (𝒜.comp g f) = ℬ.comp (F y z g) (F x y f)
  /-- It preserves identities. -/
  map_id : ∀ x, F x x (𝒜.id (a x)) = ℬ.id (b x)

namespace FullyFaithfulTransfer

variable {𝒜 ℬ : CategoryData} (T : FullyFaithfulTransfer 𝒜 ℬ)

/-- **The indexed objects of `𝒜`**, as a class of stages. -/
abbrev InA (D : 𝒜.Obj) : Prop := ∃ x, D = T.a x

/-- **The indexed objects of `ℬ`**, as a class of stages. -/
abbrev InB (D : ℬ.Obj) : Prop := ∃ x, D = T.b x

variable {T}

/-- **Commuting squares correspond**: the functor is faithful and preserves composition. -/
theorem comm_iff {x y z w : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y))
    (u : 𝒜.Hom (T.a w) (T.a x)) (v : 𝒜.Hom (T.a w) (T.a z)) :
    𝒜.comp p u = 𝒜.comp σ v ↔ ℬ.comp (T.F x y p) (T.F w x u) = ℬ.comp (T.F z y σ) (T.F w z v) := by
  rw [← T.map_comp, ← T.map_comp]
  exact ⟨congrArg _, fun h => T.inj _ _ h⟩

/-- **Isomorphisms correspond.** -/
theorem isIso_iff {x y : T.I} (f : 𝒜.Hom (T.a x) (T.a y)) :
    𝒜.IsIso f ↔ ℬ.IsIso (T.F x y f) := by
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨T.F y x g, by rw [← T.map_comp, h₁, T.map_id], by rw [← T.map_comp, h₂, T.map_id]⟩
  · rintro ⟨g', h₁, h₂⟩
    obtain ⟨g, rfl⟩ := T.surj y x g'
    exact ⟨g, T.inj _ _ (by rw [T.map_comp, h₁, T.map_id]),
      T.inj _ _ (by rw [T.map_comp, h₂, T.map_id])⟩

/-- **Pullbacks correspond**, with the indexed objects as the stages. -/
theorem hasPullback_iff {x y z : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y)) :
    𝒜.HasPullback T.InA p σ ↔ ℬ.HasPullback T.InB (T.F x y p) (T.F z y σ) := by
  constructor
  · rintro ⟨P, ⟨w, rfl⟩, c, hc⟩
    refine ⟨T.b w, ⟨w, rfl⟩, ⟨T.F w x c.fst, T.F w z c.snd, (comm_iff p σ _ _).mp c.comm⟩, ?_⟩
    rintro D ⟨v, rfl⟩ ⟨e₁, e₂, he⟩
    obtain ⟨d₁, rfl⟩ := T.surj v x e₁
    obtain ⟨d₂, rfl⟩ := T.surj v z e₂
    obtain ⟨m, ⟨hm₁, hm₂⟩, hu⟩ := hc (T.a v) ⟨v, rfl⟩ ⟨d₁, d₂, (comm_iff p σ d₁ d₂).mpr he⟩
    refine ⟨T.F v w m, ⟨?_, ?_⟩, fun m'' h₁ h₂ => ?_⟩
    · show ℬ.comp (T.F w x c.fst) (T.F v w m) = T.F v x d₁
      rw [← T.map_comp, hm₁]
    · show ℬ.comp (T.F w z c.snd) (T.F v w m) = T.F v z d₂
      rw [← T.map_comp, hm₂]
    · obtain ⟨m', rfl⟩ := T.surj v w m''
      refine congrArg (T.F v w) (hu m' (T.inj _ _ ?_) (T.inj _ _ ?_))
      · rw [T.map_comp]; exact h₁
      · rw [T.map_comp]; exact h₂
  · rintro ⟨P', ⟨w, rfl⟩, ⟨c₁', c₂', hc'⟩, hcu⟩
    obtain ⟨c₁, rfl⟩ := T.surj w x c₁'
    obtain ⟨c₂, rfl⟩ := T.surj w z c₂'
    refine ⟨T.a w, ⟨w, rfl⟩, ⟨c₁, c₂, (comm_iff p σ c₁ c₂).mpr hc'⟩, ?_⟩
    rintro D ⟨v, rfl⟩ d
    obtain ⟨m'', ⟨h₁, h₂⟩, hu⟩ :=
      hcu (T.b v) ⟨v, rfl⟩ ⟨T.F v x d.fst, T.F v z d.snd, (comm_iff p σ _ _).mp d.comm⟩
    obtain ⟨m, rfl⟩ := T.surj v w m''
    refine ⟨m, ⟨T.inj _ _ ?_, T.inj _ _ ?_⟩, fun m' h₁' h₂' => T.inj _ _ (hu _ ?_ ?_)⟩
    · rw [T.map_comp]; exact h₁
    · rw [T.map_comp]; exact h₂
    · show ℬ.comp (T.F w x c₁) (T.F v w m') = T.F v x d.fst
      rw [← T.map_comp, h₁']
    · show ℬ.comp (T.F w z c₂) (T.F v w m') = T.F v z d.snd
      rw [← T.map_comp, h₂']

/-- **Having no cone corresponds**, with the indexed objects as the stages. -/
theorem noCone_iff {x y z : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y)) :
    𝒜.NoCone T.InA p σ ↔ ℬ.NoCone T.InB (T.F x y p) (T.F z y σ) := by
  constructor
  · rintro h D ⟨v, rfl⟩ ⟨e₁, e₂, he⟩
    obtain ⟨d₁, rfl⟩ := T.surj v x e₁
    obtain ⟨d₂, rfl⟩ := T.surj v z e₂
    exact h (T.a v) ⟨v, rfl⟩ ⟨d₁, d₂, (comm_iff p σ d₁ d₂).mpr he⟩
  · rintro h D ⟨v, rfl⟩ d
    exact h (T.b v) ⟨v, rfl⟩ ⟨T.F v x d.fst, T.F v z d.snd, (comm_iff p σ _ _).mp d.comm⟩

/-- **Carrability corresponds**, with the indexed objects as the stages. -/
theorem carrable_iff {x y : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) :
    𝒜.Carrable T.InA p ↔ ℬ.Carrable T.InB (T.F x y p) := by
  constructor
  · rintro h Δ ⟨z, rfl⟩ σ'
    obtain ⟨σ, rfl⟩ := T.surj z y σ'
    exact (hasPullback_iff p σ).mp (h (T.a z) ⟨z, rfl⟩ σ)
  · rintro h Δ ⟨z, rfl⟩ σ
    exact (hasPullback_iff p σ).mpr (h (T.b z) ⟨z, rfl⟩ (T.F z y σ))

/-- **Products are carried to products**, with the indexed objects as the test objects. -/
theorem isProd_map {w y v : T.I} {π₁ : 𝒜.Hom (T.a w) (T.a y)} {π₂ : 𝒜.Hom (T.a w) (T.a v)}
    (h : 𝒜.IsProd T.InA π₁ π₂) : ℬ.IsProd T.InB (T.F w y π₁) (T.F w v π₂) := by
  rintro Z ⟨u, rfl⟩ f' g'
  obtain ⟨f, rfl⟩ := T.surj u y f'
  obtain ⟨g, rfl⟩ := T.surj u v g'
  obtain ⟨k, ⟨hk₁, hk₂⟩, hu⟩ := h (T.a u) ⟨u, rfl⟩ f g
  refine ⟨T.F u w k, ⟨by rw [← T.map_comp, hk₁], by rw [← T.map_comp, hk₂]⟩,
    fun k'' h₁ h₂ => ?_⟩
  obtain ⟨k', rfl⟩ := T.surj u w k''
  exact congrArg _ (hu k' (T.inj _ _ (by rw [T.map_comp]; exact h₁))
    (T.inj _ _ (by rw [T.map_comp]; exact h₂)))

/-- **Having no weak pullback corresponds**, with the indexed objects as the apexes and an
indexed stage. -/
theorem noWeak_iff {x y z s : T.I} (p : 𝒜.Hom (T.a x) (T.a y)) (σ : 𝒜.Hom (T.a z) (T.a y)) :
    𝒜.NoWeak T.InA p σ (T.a s) ↔ ℬ.NoWeak T.InB (T.F x y p) (T.F z y σ) (T.b s) := by
  constructor
  · rintro h R ⟨r, rfl⟩ ⟨c₁', c₂', hc'⟩ hw
    obtain ⟨c₁, rfl⟩ := T.surj r x c₁'
    obtain ⟨c₂, rfl⟩ := T.surj r z c₂'
    refine h (T.a r) ⟨r, rfl⟩ ⟨c₁, c₂, (comm_iff p σ c₁ c₂).mpr hc'⟩ fun d => ?_
    obtain ⟨m'', h₁, h₂⟩ := hw ⟨T.F s x d.fst, T.F s z d.snd, (comm_iff p σ _ _).mp d.comm⟩
    obtain ⟨m, rfl⟩ := T.surj s r m''
    exact ⟨m, T.inj _ _ (by rw [T.map_comp]; exact h₁), T.inj _ _ (by rw [T.map_comp]; exact h₂)⟩
  · rintro h R ⟨r, rfl⟩ c hw
    refine h (T.b r) ⟨r, rfl⟩ ⟨T.F r x c.fst, T.F r z c.snd, (comm_iff p σ _ _).mp c.comm⟩ ?_
    rintro ⟨e₁, e₂, he⟩
    obtain ⟨d₁, rfl⟩ := T.surj s x e₁
    obtain ⟨d₂, rfl⟩ := T.surj s z e₂
    obtain ⟨m, h₁, h₂⟩ := hw ⟨d₁, d₂, (comm_iff p σ d₁ d₂).mpr he⟩
    refine ⟨T.F s r m, ?_, ?_⟩
    · show ℬ.comp (T.F r x c.fst) (T.F s r m) = T.F s x d₁
      rw [← T.map_comp, h₁]
    · show ℬ.comp (T.F r z c.snd) (T.F s r m) = T.F s z d₂
      rw [← T.map_comp, h₂]

end FullyFaithfulTransfer

/-! ## 3. Every category here is a case of `CategoryLaws` -/

open Classical in
/-- **Every `CategoryData` is a `CategoryLaws` instance** (`LocalisedStellar.LawRecords`), with
Lean's equality as the equality of arrows. The arrows are those of `𝒞` with their two ends,
`Σ X Y, 𝒞.Hom X Y`, and `f` goes from `A` to `B` exactly when its ends are `A` and `B`. The
composite of `f` and `g`, first `f`, then `g`, is `⟨X, Z, 𝒞.comp g f⟩` when `f` ends where `g`
starts, and `f` otherwise; it does not need the middle object, which the ends give. The identity at
`B` is `⟨B, B, 𝒞.id B⟩`. -/
theorem CategoryData.categoryLaws (𝒞 : CategoryData) :
    CategoryLaws (Obj := 𝒞.Obj) (Arr := Σ X Y, 𝒞.Hom X Y)
      (fun A B f => f.1 = A ∧ f.2.1 = B) Eq
      (fun _ f g => if h : f.2.1 = g.1 then ⟨f.1, g.2.1, 𝒞.comp g.2.2 (h ▸ f.2.2)⟩ else f)
      (fun B => ⟨B, B, 𝒞.id B⟩) where
  refl _ := rfl
  symm := Eq.symm
  trans := Eq.trans
  hom_congr h := h ▸ Iff.rfl
  ident_mem _ := ⟨rfl, rfl⟩
  comp_mem := by
    rintro _ _ _ ⟨_, _, f⟩ ⟨_, _, g⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    dsimp only
    rw [dite_eq_left rfl]
    exact ⟨rfl, rfl⟩
  comp_congr h₁ h₂ := h₁ ▸ h₂ ▸ rfl
  assoc := by
    rintro _ _ _ _ ⟨_, _, f⟩ ⟨_, _, g⟩ ⟨_, _, h⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
    dsimp only
    rw [dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl, dite_eq_left rfl, 𝒞.assoc]
  comp_ident := by
    rintro _ _ ⟨_, _, f⟩ ⟨rfl, rfl⟩
    dsimp only
    rw [dite_eq_left rfl, 𝒞.id_comp]
  ident_comp := by
    rintro _ _ ⟨_, _, f⟩ ⟨rfl, rfl⟩
    dsimp only
    rw [dite_eq_left rfl, 𝒞.comp_id]

end TranscendentalSyntax.MLL.LocalisedStellar
