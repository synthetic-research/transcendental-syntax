import TranscendentalSyntax.AssembledStablePair
import TranscendentalSyntax.ExecutionFullHeadRenaming

/-!
# Relocation natural for execution, orthogonality and behaviours

The next step of #58's C3 programme, set by #294's review (section 2) and #295's (sections 1 and
3): execution and orthogonality transported up to the renaming of sites, for arbitrary
constellations at stable sites and for behaviours, not only for fully linked test and vehicle
pairs. This module is a reconstruction (#58's evidence label 6) of ES2022 Def 5.5's conjugation,
"a function replacing the rays of a constellation such that it preserves its structure, i.e.
D[µ(Φ)] ≃ D[Φ]", for #294's relocations of stable sites (`StableRelocation`). The library reads
`D[µ(Φ)] ≃ D[Φ]` as a link-for-link correspondence, whose classes correspond (#205's
`acrossBijection`).

- **Renamings of heads that keep the site colours** (`KeepsSites`, on `ExecutionFullHeadRenaming`'s
  `FullHeadRenaming`, which renames coloured heads too). A relocation is one: on every term it is
  the renaming of its colour heads by `colourMap` (`SiteRelocation.heads`,
  `SiteRelocation.ray_eq_heads`, `SiteRelocation.relocate_eq`). So is #295's full shift, roots
  and sites together (`SiteRelocation.fullHeads`, `SiteRelocation.fullRay_eq`,
  `SiteRelocation.fullShift_eq`).
- **The domain** (`SitePrefixed`): every ray with a site colour is a site colour over plain
  arguments; other rays are not constrained. Objective constellations are such, and so are
  constellations located at any set of sites, whose rays with a site colour are `±ℓ(y)`
  (`SitePrefixed.of_objective`, `SitePrefixed.of_locatedAt`, `eq_colouredBy_of_at`).
- **Links, with no hypothesis on partners** (`linkCorrespondence_term`): a site-prefixed
  constellation corresponds link for link to its renaming, whether or not a moved ray has a
  partner. #294's `SiteRelocation.recolouring` asked that every moved ray be linked.
- **Equivariant execution** (`recolouringUpToFull_term`, `execution_mapRays_class`,
  `entries_mapRays`, `SiteRelocation.entries_relocate`, `SiteRelocation.entries_fullShift_natural`).
  When every ray with no partner is an application (`UnlinkedApplications`), the renamed
  constellation is a recolouring up to the renaming, coloured heads included. Corresponding classes
  then have entries related by the renaming, so multiplicities correspond, and the entries of
  `Ex(ρΦ)` are those of `Ex(Φ)` renamed by `ρ`. A free coloured ray keeps its renamed colour in its
  entry, so this is equality up to `ρ` acting on entries, not equality
  (`RelocationNaturalityExamples.free_entry_renamed`). It is stated class by class and on sets of
  entries; no equivalence of presentations of the raw executions is built.
- **Orthogonality under joint relocation.** `⊥^fin`, `⊥^1` and `⊥^R` on sets of entries
  (`orthogonalFin_mapRays_iff`, `orthogonalOne_mapRays_iff`, `orthogonalRoots_mapRays_iff`), and
  `⊥^fin` and `⊥^1` counting classes, which need no condition on unlinked rays
  (`orthogonalFinClasses_mapRays_iff`, `orthogonalOneClasses_mapRays_iff`); for a relocation, the
  `SiteRelocation.…_relocate_natural` forms, and `⊥^R` under the full shift
  (`SiteRelocation.orthogonalRoots_fullShift_natural`). The observations do not see an injective
  renaming of entries. For `⊥^R`, `Roots(Φ ⊎ Ψ)` is renamed by the same renaming as the entries
  (`roots_mapRays`): a relocation leaves the uncoloured roots alone, and the full shift renames
  them by `rootShift k`.
- **Transport of behaviours** (`PreBehaviour.Transport`), for a map `F` of constellations from a
  universe `U` onto `U'`, whose relations correspond on a domain holding `U`: `(F A)^⊥ = F(A^⊥)`
  (`PreBehaviour.Transport.orthogonalIn_image`), and so bi-orthogonals; images of behaviours are
  behaviours and preimages of behaviours are behaviours (`isBehaviourIn_image`,
  `isBehaviourIn_preimage`); membership of a behaviour transports, though `F` need not be
  injective (`mem_image_iff`); and, when `F` commutes with unions and the domain holds unions, the
  relative tensor and par (`tensorIn_image`, `parIn_image`).
- **Located universes, relocated** (`SiteRelocation.transport`). For a base `B` that does not see a
  relocation of site-prefixed constellations, `ρ` transports the located universe over `B` at `L`
  (`𝒰_L`, #290) and its relation `O_L` onto those at the image of `L`
  (`SiteRelocation.imageSites`). A site-prefixed constellation is located at `L` exactly when its
  relocation is located at the image (`SiteRelocation.locatedAt_relocate_iff`); every constellation
  located at the image is a relocation, by sending its colours back
  (`SiteRelocation.colourUnmap`, `SiteRelocation.unterm`, `SiteRelocation.relocate_unterm`); and a
  relocation is injective on all constellations (`SiteRelocation.relocate_injective`). So `ρ` is a
  bijection from `𝒰_L` onto `𝒰` at the image of `L`, and `ρ Φ` lies in the image universe exactly
  when `Φ` lies in `𝒰_L`, whatever sites `Φ` uses (`SiteRelocation.universeAt_relocate_iff'`):
  constellations at other sites are not identified with members, and do not enter. The bases:
  counting classes (`SiteRelocation.transport_normalisingClassesAt`), #292's linear constellations
  (`SiteRelocation.transport_linearAt`), and, on sets of entries, the normalising constellations
  with no variable ray (`SiteRelocation.NormalisingEntriesApp`,
  `SiteRelocation.transport_normalisingEntriesAppAt`).
- **One operand against a fixed test** (`SiteRelocation.relocate_eq_self`,
  `SiteRelocation.orthogonalFin_relocate_left_iff`, `SiteRelocation.orthogonalOne_relocate_left_iff`,
  `SiteRelocation.orthogonalFinClasses_relocate_left_iff`, `SiteRelocation.image_eq_of_fixed`,
  `SiteRelocation.mem_orthogonalIn_fixed_iff`). A test located at sites that `ρ` fixes is not
  moved, so `O(ρΦ, Ψ) ↔ O(Φ, Ψ)` is the joint statement, and membership of `T^⊥` transports from
  `𝒰_L` to the image universe for such tests. Without that hypothesis it fails:
  `[+(0, ε)(X)]` has no link with the test `[−(1, ε)(X)]`, and its shift by one conclusion has one
  (`RelocationNaturalityExamples.fixed_test_fails`). A test at sites disjoint from both `L` and its
  image but moved by `ρ` is not treated. By hand, neither pair then has a link across, so each
  side executes apart; reducing it to the fixed case needs an injective relocation that agrees with
  `ρ` on `L` and fixes the test's sites, which is not built.
- **These one-operand results are for maps that fix all selected sites of the test**, and the
  shift used to make room for a second proof structure (#295's `SiteRelocation.shift k`, `k > 0`)
  fixes no site, so they do not apply to it. The contextual law that ES2022 §6's tensor and MIX
  cases need is open: one component relocated into sites fresh relative to another, possibly from
  overlapping local site names, against tests of the other or separately scoped tests, related to
  the assembled structure. One global injective map cannot keep a site fixed for one operand and
  move the same site for the other, so that needs separately scoped embeddings, as #295 performs
  syntactically, and a law for their interaction. Nothing here is that law.
- **Transport is not the source's basis law.** `PreBehaviour.Transport` is an isomorphism of
  relocated universes and their relations, not ES2022 Def 6.1's basis equation, which adds an
  adapter star (Defs 5.5–5.6) and executes; nor does it identify transported formula
  interpretations with the source connectives under context assembly. Coherence of site maps
  (identity, repeated shifts, reassociation) is not treated either.

**What is not proved.**
- **Variable rays.** The entry results ask that unlinked rays be applications, as #215 does: the
  output `θ(X)` of a free variable ray is not renamed where the map on entries renames heads.
  Whether `θ(X)` can have a site colour at its head for located constellations is not decided. So
  the universe on sets of entries is a further restriction, to constellations with no variable
  ray; #290's `Locations.NormalisingEntriesAt` itself is not transported here. Counting classes
  and the linear universes need no such condition.
- **Def 6.1's relocation**, `Ω(A, i, t) + [+t.p_A(t), +t.p_B(u)] = Ω(B, j, u)`, adds a star and
  executes; this module renames colours. Comparing the two, and Def 5.6's adapters, is a later
  item.
- Not treated: the typed-sequent correspondence, coherence of shifts (`k` then `l` against
  `k + l`), a basis satisfying Def 6.1, and Thm 6.7. These are results on the library's universes
  and relations; they say nothing of the interpretation of formulas.

Readings: sets of entries under `hMGU`, and counting classes. Scope: the library's ray-injective
execution, which ES2022 Def 2.16 does not ask for, so none of this is an instance of a printed
result. `RelocationNaturalityExamples` (`Calibration`) relocates a behaviour with a member that has
a free coloured ray.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Transport of orthogonals and behaviours along a map of constellations -/

section Transport

/-- **The image of a pre-behaviour** under a map of constellations. -/
def PreBehaviour.image (F : RawConstellation σ → RawConstellation σ) (A : PreBehaviour σ) :
    PreBehaviour σ :=
  fun Φ' => ∃ Φ, A Φ ∧ F Φ = Φ'

/-- **A transport** of the universe `U` with relation `O` onto `U'` with `O'` along `F`, on a
domain `D` that holds `U`: `F` maps `U` onto `U'`, and on `D` relates `F Φ` and `F Ψ` by `O'`
exactly when `O` relates `Φ` and `Ψ`. -/
structure PreBehaviour.Transport (F : RawConstellation σ → RawConstellation σ)
    (D U : PreBehaviour σ) (O : RawConstellation σ → RawConstellation σ → Prop)
    (U' : PreBehaviour σ) (O' : RawConstellation σ → RawConstellation σ → Prop) : Prop where
  /-- The universe lies in the domain. -/
  domain : ∀ Φ, U Φ → D Φ
  /-- `F` maps `U` into `U'`. -/
  maps : ∀ Φ, U Φ → U' (F Φ)
  /-- Every member of `U'` is the image of a member of `U`. -/
  onto : ∀ Φ', U' Φ' → ∃ Φ, U Φ ∧ F Φ = Φ'
  /-- On the domain, the relations correspond. -/
  rel_iff : ∀ Φ Ψ, D Φ → D Ψ → (O' (F Φ) (F Ψ) ↔ O Φ Ψ)

variable {F : RawConstellation σ → RawConstellation σ} {D U U' : PreBehaviour σ}
  {O O' : RawConstellation σ → RawConstellation σ → Prop}
  (hT : PreBehaviour.Transport F D U O U' O')
include hT

/-- **Membership of an image in the orthogonal of an image**: for `A` in the domain and `Φ` in
`U`, `F Φ` lies in `(F A)^⊥` relative to `U'` exactly when `Φ` lies in `A^⊥` relative to
`U`. -/
theorem PreBehaviour.Transport.mem_orthogonalIn_image_iff {A : PreBehaviour σ}
    (hA : ∀ Ψ, A Ψ → D Ψ) {Φ : RawConstellation σ} (hΦ : U Φ) :
    PreBehaviour.orthogonalIn U' O' (PreBehaviour.image F A) (F Φ) ↔
      PreBehaviour.orthogonalIn U O A Φ :=
  ⟨fun ⟨_, h⟩ => ⟨hΦ, fun Ψ hΨ =>
      (hT.rel_iff Ψ Φ (hA Ψ hΨ) (hT.domain Φ hΦ)).mp (h (F Ψ) ⟨Ψ, hΨ, rfl⟩)⟩,
    fun ⟨_, h⟩ => ⟨hT.maps Φ hΦ, fun _ ⟨Ψ, hΨ, e⟩ =>
      e ▸ (hT.rel_iff Ψ Φ (hA Ψ hΨ) (hT.domain Φ hΦ)).mpr (h Ψ hΨ)⟩⟩

/-- **`(F A)^⊥ = F(A^⊥)`**, the orthogonals relative to `U'` and `U`, for `A` in the domain. -/
theorem PreBehaviour.Transport.orthogonalIn_image {A : PreBehaviour σ} (hA : ∀ Ψ, A Ψ → D Ψ) :
    PreBehaviour.orthogonalIn U' O' (PreBehaviour.image F A) =
      PreBehaviour.image F (PreBehaviour.orthogonalIn U O A) :=
  funext fun Φ' => propext
    ⟨fun h => by
      obtain ⟨Φ, hΦ, rfl⟩ := hT.onto Φ' h.1
      exact ⟨Φ, (hT.mem_orthogonalIn_image_iff hA hΦ).mp h, rfl⟩,
    fun ⟨Φ, hΦ, e⟩ => e ▸ (hT.mem_orthogonalIn_image_iff hA hΦ.1).mpr hΦ⟩

/-- **The bi-orthogonal closure is transported.** -/
theorem PreBehaviour.Transport.biorthogonalIn_image {A : PreBehaviour σ} (hA : ∀ Ψ, A Ψ → D Ψ) :
    PreBehaviour.orthogonalIn U' O' (PreBehaviour.orthogonalIn U' O' (PreBehaviour.image F A)) =
      PreBehaviour.image F
        (PreBehaviour.orthogonalIn U O (PreBehaviour.orthogonalIn U O A)) := by
  rw [hT.orthogonalIn_image hA, hT.orthogonalIn_image fun Ψ h => hT.domain Ψ h.1]

/-- **The image of a behaviour relative to `U` is a behaviour relative to `U'`.** -/
theorem PreBehaviour.Transport.isBehaviourIn_image {B : PreBehaviour σ}
    (hB : PreBehaviour.IsBehaviourIn U O B) :
    PreBehaviour.IsBehaviourIn U' O' (PreBehaviour.image F B) := by
  obtain ⟨T, hTU, rfl⟩ := hB
  exact ⟨PreBehaviour.image F T, fun _ ⟨Ψ, hΨ, e⟩ => e ▸ hT.maps Ψ (hTU Ψ hΨ),
    (hT.orthogonalIn_image fun Ψ hΨ => hT.domain Ψ (hTU Ψ hΨ)).symm⟩

/-- **Membership in a behaviour is transported**: for `Φ` in `U`, `F Φ` lies in the image of a
behaviour exactly when `Φ` lies in it, though `F` need not be injective. -/
theorem PreBehaviour.Transport.mem_image_iff {B : PreBehaviour σ}
    (hB : PreBehaviour.IsBehaviourIn U O B) {Φ : RawConstellation σ} (hΦ : U Φ) :
    PreBehaviour.image F B (F Φ) ↔ B Φ := by
  obtain ⟨T, hTU, rfl⟩ := hB
  have hD : ∀ Ψ, T Ψ → D Ψ := fun Ψ hΨ => hT.domain Ψ (hTU Ψ hΨ)
  rw [← hT.orthogonalIn_image hD]
  exact hT.mem_orthogonalIn_image_iff hD hΦ

/-- **The members of `U` sent into a behaviour relative to `U'` form a behaviour relative to
`U`.** -/
theorem PreBehaviour.Transport.isBehaviourIn_preimage {B' : PreBehaviour σ}
    (hB' : PreBehaviour.IsBehaviourIn U' O' B') :
    PreBehaviour.IsBehaviourIn U O (fun Φ => U Φ ∧ B' (F Φ)) := by
  obtain ⟨T', hT'U', rfl⟩ := hB'
  have himg : PreBehaviour.image F (fun Ψ => U Ψ ∧ T' (F Ψ)) = T' :=
    funext fun Ψ' => propext
      ⟨fun ⟨_, ⟨_, h⟩, e⟩ => e ▸ h, fun h => by
        obtain ⟨Ψ, hΨ, rfl⟩ := hT.onto Ψ' (hT'U' Ψ' h)
        exact ⟨Ψ, ⟨hΨ, h⟩, rfl⟩⟩
  have key : ∀ {Φ}, U Φ → (PreBehaviour.orthogonalIn U' O' T' (F Φ) ↔
      PreBehaviour.orthogonalIn U O (fun Ψ => U Ψ ∧ T' (F Ψ)) Φ) := by
    intro Φ hΦ
    have h := hT.mem_orthogonalIn_image_iff (A := fun Ψ => U Ψ ∧ T' (F Ψ))
      (fun Ψ h => hT.domain Ψ h.1) hΦ
    rwa [himg] at h
  exact ⟨fun Ψ => U Ψ ∧ T' (F Ψ), fun _ h => h.1, funext fun Φ => propext
    ⟨fun ⟨hΦ, h⟩ => (key hΦ).mp h, fun h => ⟨h.1, (key h.1).mpr h⟩⟩⟩

omit hT in
/-- **The image of a pre-tensor is the pre-tensor of the images**, when `F` commutes with
unions. -/
theorem PreBehaviour.image_pretensor
    (hF : ∀ Φ Ψ, F (Φ.disjointUnion Ψ) = (F Φ).disjointUnion (F Ψ)) (A B : PreBehaviour σ) :
    PreBehaviour.image F (A.pretensor B) =
      (PreBehaviour.image F A).pretensor (PreBehaviour.image F B) :=
  funext fun _ => propext
    ⟨fun ⟨_, ⟨Φ₁, Φ₂, h₁, h₂, e⟩, e'⟩ =>
      ⟨F Φ₁, F Φ₂, ⟨Φ₁, h₁, rfl⟩, ⟨Φ₂, h₂, rfl⟩, by rw [← e', e, hF]⟩,
    fun ⟨_, _, ⟨Φ₁, h₁, e₁⟩, ⟨Φ₂, h₂, e₂⟩, e⟩ =>
      ⟨Φ₁.disjointUnion Φ₂, ⟨Φ₁, Φ₂, h₁, h₂, rfl⟩, by rw [e, hF, e₁, e₂]⟩⟩

/-- **The relative tensor is transported**, when `F` commutes with unions and the domain holds
unions. -/
theorem PreBehaviour.Transport.tensorIn_image
    (hF : ∀ Φ Ψ, F (Φ.disjointUnion Ψ) = (F Φ).disjointUnion (F Ψ))
    (hD : ∀ Φ Ψ, D Φ → D Ψ → D (Φ.disjointUnion Ψ)) {A B : PreBehaviour σ}
    (hA : ∀ Ψ, A Ψ → D Ψ) (hB : ∀ Ψ, B Ψ → D Ψ) :
    PreBehaviour.tensorIn U' O' (PreBehaviour.image F A) (PreBehaviour.image F B) =
      PreBehaviour.image F (PreBehaviour.tensorIn U O A B) := by
  unfold PreBehaviour.tensorIn
  rw [← PreBehaviour.image_pretensor hF]
  exact hT.biorthogonalIn_image fun _ ⟨Φ₁, Φ₂, h₁, h₂, e⟩ => e ▸ hD _ _ (hA Φ₁ h₁) (hB Φ₂ h₂)

/-- **And the relative par.** -/
theorem PreBehaviour.Transport.parIn_image
    (hF : ∀ Φ Ψ, F (Φ.disjointUnion Ψ) = (F Φ).disjointUnion (F Ψ))
    (hD : ∀ Φ Ψ, D Φ → D Ψ → D (Φ.disjointUnion Ψ)) {A B : PreBehaviour σ}
    (hA : ∀ Ψ, A Ψ → D Ψ) (hB : ∀ Ψ, B Ψ → D Ψ) :
    PreBehaviour.parIn U' O' (PreBehaviour.image F A) (PreBehaviour.image F B) =
      PreBehaviour.image F (PreBehaviour.parIn U O A B) := by
  unfold PreBehaviour.parIn
  have hU : ∀ {C : PreBehaviour σ}, ∀ Ψ, PreBehaviour.orthogonalIn U O C Ψ → D Ψ :=
    fun Ψ h => hT.domain Ψ h.1
  rw [hT.orthogonalIn_image hA, hT.orthogonalIn_image hB, hT.tensorIn_image hF hD hU hU,
    hT.orthogonalIn_image (A := PreBehaviour.tensorIn U O _ _) fun Ψ h => hT.domain Ψ h.1]

end Transport

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Renamings of heads that keep the site colours -/

section Heads

variable {μ : FullHeadRenaming signature} {Φ Ψ X Y : RawConstellation signature}

/-- **A renaming of heads keeps the site colours** when a colour is a site colour exactly when
its new name is. -/
def KeepsSites (μ : FullHeadRenaming signature) : Prop :=
  ∀ b f, selectStable b (μ.colour f) ↔ selectStable b f

/-- **Every ray with a site colour is a prefix ray**: a site colour over plain arguments. Other
rays are not constrained. Objective constellations are such, and so are located ones
(`SitePrefixed.of_locatedAt`). -/
def SitePrefixed (Φ : RawConstellation signature) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), HasSelectedColour selectStable r.value → PrefixRay r.value

/-- **Every ray with no partner is an application**, the condition #215 asks of an unlinkable
ray. -/
def UnlinkedApplications (Φ : RawConstellation signature) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i),
    (∀ (j : Nat) (s : IndexedRay Φ j), ¬ Dual selectStable r.value s.value) →
    ∃ (head : Head signature) (args : Fin head.arity → Term signature), r.value = .app head args

/-- **No ray is a variable.** -/
def NoVariableRay (Φ : RawConstellation signature) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i),
    ∃ (head : Head signature) (args : Fin head.arity → Term signature), r.value = .app head args

theorem NoVariableRay.unlinkedApplications (h : NoVariableRay Φ) : UnlinkedApplications Φ :=
  fun r _ => h r

theorem NoVariableRay.disjointUnion (hX : NoVariableRay X) (hY : NoVariableRay Y) :
    NoVariableRay (X.disjointUnion Y) := by
  intro k r
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact hX (r.relabel (RawConstellation.disjointUnion_of_even X Y hk).symm)
  · exact hY (r.relabel (RawConstellation.disjointUnion_of_odd X Y hk).symm)

theorem SitePrefixed.of_objective (h : Φ.Objective) : SitePrefixed Φ := fun r hs =>
  (h r).resolve_left fun hp => PlainTerm.not_hasSelectedColour hp hs

theorem SitePrefixed.disjointUnion (hX : SitePrefixed X) (hY : SitePrefixed Y) :
    SitePrefixed (X.disjointUnion Y) := by
  intro k r hr
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact hX (r.relabel (RawConstellation.disjointUnion_of_even X Y hk).symm) hr
  · exact hY (r.relabel (RawConstellation.disjointUnion_of_odd X Y hk).symm) hr

theorem underlying_eq_var {t : Term signature} {y : Nat} (h : Term.underlying t = .var y) :
    t = .var y := by
  cases t with
  | var x => exact h
  | app head args => cases h

/-- **A ray at a site with a site colour is `±ℓ(y)`**, the site's colour over a variable. -/
theorem eq_colouredBy_of_at {ℓ : StableSite} {r : Term signature}
    (hat : stableLocations.At ℓ r) (hsel : HasSelectedColour selectStable r) :
    ∃ (b : Bool) (hf : signature.colourable ℓ.colour) (y : Nat),
      r = colouredBy ℓ.colour hf b (.var y) := by
  obtain ⟨π, hπ⟩ := hat
  cases r with
  | var x => exact hsel.elim
  | app h args =>
    cases h with
    | plain f =>
      change Term.app (.plain f) (fun i => Term.underlying (args i)) =
        Term.app (.plain ℓ.colour) (fun _ => Term.var (π.forward 0)) at hπ
      injection hπ with hh ha
      injection hh with hfℓ
      subst hfℓ
      have ha' := eq_of_heq ha
      obtain ⟨i, hi⟩ := hsel
      rw [underlying_eq_var (congrFun ha' i)] at hi
      exact hi.elim
    | colour b f hf =>
      change Term.app (.plain f) (fun i => Term.underlying (args i)) =
        Term.app (.plain ℓ.colour) (fun _ => Term.var (π.forward 0)) at hπ
      injection hπ with hh ha
      injection hh with hfℓ
      subst hfℓ
      have ha' := eq_of_heq ha
      exact ⟨b, hf, π.forward 0, congrArg (Term.app (.colour b _ hf))
        (funext fun i => underlying_eq_var (congrFun ha' i))⟩

/-- **A coloured ray is at a site** exactly when its colour is the site's and its argument is a
variable, up to colours. -/
theorem at_colouredBy_iff {ℓ : StableSite} {f : Nat} {hf : signature.colourable f} {b : Bool}
    {u : Term signature} :
    stableLocations.At ℓ (colouredBy f hf b u) ↔
      f = ℓ.colour ∧ ∃ π : VariablePermutation, Term.underlying u = .var (π.forward 0) := by
  constructor
  · rintro ⟨π, hπ⟩
    change Term.app (.plain f) (fun _ => Term.underlying u) =
      Term.app (.plain ℓ.colour) (fun _ => Term.var (π.forward 0)) at hπ
    injection hπ with hh ha
    injection hh with hfℓ
    subst hfℓ
    exact ⟨rfl, π, congrFun (eq_of_heq ha)
      ⟨0, by show 0 < signature.arity ℓ.colour; rw [arity_of_colourable hf]; exact Nat.one_pos⟩⟩
  · rintro ⟨rfl, π, hπ⟩
    refine ⟨π, ?_⟩
    change Term.app (.plain ℓ.colour) (fun _ => Term.underlying u) =
      Term.app (.plain ℓ.colour) (fun _ => Term.var (π.forward 0))
    rw [hπ]

/-- **A located constellation is site-prefixed**, at any set of sites. -/
theorem SitePrefixed.of_locatedAt {L : StableSite → Prop}
    (h : stableLocations.LocatedAt L selectStable Φ) : SitePrefixed Φ := fun r hs => by
  obtain ⟨ℓ, -, hat⟩ := h r hs
  obtain ⟨b, hf, y, hy⟩ := eq_colouredBy_of_at hat hs
  rw [hy]
  exact ⟨b, ℓ.colour, hf, fun _ => .var y, rfl, fun _ => .var y⟩

theorem term_colouredBy (μ : FullHeadRenaming signature) {f : Nat}
    (hf : signature.colourable f) (b : Bool) (u : Term signature) :
    μ.term (colouredBy f hf b u) = colouredBy (μ.colour f) (μ.colourable_colour hf) b u :=
  rfl

/-- **Rays with site colours only as prefixes are linked exactly when their renamings are**, for
a renaming that keeps the site colours. -/
theorem dual_term_iff (hμ : KeepsSites μ) {r s : Term signature}
    (hr : HasSelectedColour selectStable r → PrefixRay r)
    (hs : HasSelectedColour selectStable s → PrefixRay s) :
    Dual selectStable r s ↔ Dual selectStable (μ.term r) (μ.term s) := by
  have hsel := μ.hasSelectedColour_term_iff (S := selectStable) hμ
  by_cases hr' : HasSelectedColour selectStable r
  · by_cases hs' : HasSelectedColour selectStable s
    · obtain ⟨b, f, hf, u, hu, rfl⟩ := SiteRelocation.prefixRay_cases (hr hr')
      obtain ⟨b', g, hg, u', hu', rfl⟩ := SiteRelocation.prefixRay_cases (hs hs')
      rw [term_colouredBy, term_colouredBy, dual_colouredBy_iff hu hu', dual_colouredBy_iff hu hu',
        hμ, hμ]
      constructor
      · rintro ⟨h₁, h₂, hb, rfl, hθ⟩
        exact ⟨h₁, h₂, hb, rfl, hθ⟩
      · rintro ⟨h₁, h₂, hb, hfg, hθ⟩
        exact ⟨h₁, h₂, hb, μ.colour_injective hfg, hθ⟩
    · exact ⟨fun h => absurd h.2.1 hs', fun h => absurd ((hsel s).mp h.2.1) hs'⟩
  · exact ⟨fun h => absurd h.1 hr', fun h => absurd ((hsel r).mp h.1) hr'⟩

/-- **Linked rays keep their solutions.** -/
theorem solutions_term {r s : Term signature}
    (hr : HasSelectedColour selectStable r → PrefixRay r)
    (hs : HasSelectedColour selectStable s → PrefixRay s) (hd : Dual selectStable r s) :
    SameLinkSolutions r s (μ.term r) (μ.term s) := by
  obtain ⟨b, f, hf, u, hu, rfl⟩ := SiteRelocation.prefixRay_cases (hr hd.1)
  obtain ⟨b', g, hg, u', hu', rfl⟩ := SiteRelocation.prefixRay_cases (hs hd.2.1)
  obtain ⟨-, -, -, rfl, -⟩ := (dual_colouredBy_iff hu hu').mp hd
  exact sameLinkSolutions_colouredBy hf (μ.colourable_colour hf) b b' u u'

/-- **A site-prefixed constellation corresponds link for link to its renaming** (#205), for a
renaming that keeps the site colours. No ray need be linked. -/
theorem linkCorrespondence_term (hμ : KeepsSites μ) (h : SitePrefixed Φ) :
    Φ.LinkCorrespondence (Φ.mapRays μ.term) selectStable selectStable where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact dual_term_iff hμ (h r) (h s)
  solutions r s r' s' hr hs hd := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact solutions_term (h r) (h s) hd

/-- **It is a recolouring up to the renaming, coloured heads included**, when every ray with no
partner is an application. Free coloured rays are allowed: they are renamed. -/
theorem recolouringUpToFull_term (hμ : KeepsSites μ) (h : SitePrefixed Φ)
    (happ : UnlinkedApplications Φ) :
    Φ.RecolouringUpToFull (Φ.mapRays μ.term) selectStable selectStable μ where
  toLinkCorrespondence := linkCorrespondence_term hμ h
  unlinkable r r' hpos _ := RawConstellation.mapRays_value r' r hpos.symm
  unlinkable_app := happ

private theorem starRays_map (f : Term signature → Term signature) :
    ∀ (m : Nat) (a : Fin m → Term signature),
      starRays m (fun i => f (a i)) = (starRays m a).map f
  | 0, _ => rfl
  | m + 1, a => by
      show f (a 0) :: starRays m (fun i => f (a i.succ)) = f (a 0) :: (starRays m _).map f
      rw [starRays_map f m]

/-- **The uncoloured rays of a renamed constellation are its uncoloured rays, renamed.** -/
theorem rootRays_mapRays (μ : FullHeadRenaming signature) (Φ : RawConstellation signature)
    (N : Nat) : (Φ.mapRays μ.term).rootRays N = (Φ.rootRays N).map μ.term := by
  unfold RawConstellation.rootRays
  rw [List.map_flatMap]
  congr 1
  funext i
  have e : Φ.mapRays μ.term i = (Φ i).map (RawStar.mapRays μ.term) := rfl
  rw [e]
  cases Φ i with
  | none => rfl
  | some s =>
      obtain ⟨m, a⟩ := s
      show (starRays m (fun j => μ.term (a j))).filter (fun t => !t.hasColour) =
        ((starRays m a).filter fun t => !t.hasColour).map μ.term
      rw [starRays_map, List.filter_map]
      congr 1
      exact List.filter_congr fun t _ => by simp only [Function.comp, μ.hasColour_term]

private theorem star_ofList_map (g : Term signature → Term signature) (L : List (Term signature)) :
    (⟨(L.map g).length, fun j => (L.map g).get j⟩ : RawStar signature) =
      ⟨L.length, fun j => g (L.get j)⟩ := by
  have key : ∀ {n n' : Nat} (h : n = n') (f : Fin n → Term signature)
      (f' : Fin n' → Term signature),
      (∀ i, f i = f' (Fin.cast h i)) → (⟨n, f⟩ : RawStar signature) = ⟨n', f'⟩ := by
    intro n n' h f f' H
    subst h
    exact congrArg (Sigma.mk n) (funext fun i => H i)
  exact key (List.length_map _) _ _ fun i => by simp

/-- **`Roots` of a renamed constellation are its `Roots`, renamed.** -/
theorem roots_mapRays (μ : FullHeadRenaming signature) (Φ : RawConstellation signature)
    (N : Nat) :
    (Φ.mapRays μ.term).roots N = UnorderedAlphaStar.mapFullHeads μ (Φ.roots N) := by
  unfold RawConstellation.roots
  rw [UnorderedAlphaStar.mapFullHeads_mk, rootRays_mapRays, star_ofList_map]
  rfl

end Heads

/-! ## Execution and orthogonality, natural in the renaming -/

section Natural

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {μ : FullHeadRenaming signature} {Φ Ψ : RawConstellation signature}

/-- **Equivariant execution, class by class**: the class of the renamed constellation
corresponding to a class (#205's `across`) has as entry the class's entry renamed, coloured
heads included. -/
theorem execution_mapRays_class (hμ : KeepsSites μ) (h : SitePrefixed Φ)
    (happ : UnlinkedApplications Φ)
    (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw Φ) selectStable) :
    rayInjectiveExecution hMGU (d.across (linkCorrespondence_term hμ h)) =
      UnorderedAlphaStar.mapFullHeads μ (rayInjectiveExecution hMGU d) :=
  rayInjectiveExecution_recolourUpToFullClass hMGU (recolouringUpToFull_term hμ h happ) d

/-- **Equivariant execution, on sets of entries**: the entries of the renamed constellation are
the renamed entries. -/
theorem entries_mapRays (hμ : KeepsSites μ) (h : SitePrefixed Φ) (happ : UnlinkedApplications Φ)
    (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU (Φ.mapRays μ.term) selectStable s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU Φ selectStable t ∧
        UnorderedAlphaStar.mapFullHeads μ t = s :=
  rayInjectiveExecutionEntries_recolourUpToFull hMGU (recolouringUpToFull_term hμ h happ) s

section Pair

variable (hμ : KeepsSites μ) (hpre : SitePrefixed (Φ.disjointUnion Ψ))
include hμ hpre

/-- **`⊥^fin`, counting classes, under joint renaming.** -/
theorem orthogonalFinClasses_mapRays_iff :
    OrthogonalFinClasses selectStable (Φ.mapRays μ.term) (Ψ.mapRays μ.term) ↔
      OrthogonalFinClasses selectStable Φ Ψ := by
  unfold OrthogonalFinClasses
  rw [← RawConstellation.mapRays_disjointUnion]
  exact ⟨(linkCorrespondence_term hμ hpre).symm.finiteClasses,
    (linkCorrespondence_term hμ hpre).finiteClasses⟩

/-- **`⊥^1`, counting classes, under joint renaming.** -/
theorem orthogonalOneClasses_mapRays_iff :
    OrthogonalOneClasses selectStable (Φ.mapRays μ.term) (Ψ.mapRays μ.term) ↔
      OrthogonalOneClasses selectStable Φ Ψ := by
  unfold OrthogonalOneClasses
  rw [← RawConstellation.mapRays_disjointUnion]
  exact ⟨(linkCorrespondence_term hμ hpre).symm.singleClass,
    (linkCorrespondence_term hμ hpre).singleClass⟩

variable (happ : UnlinkedApplications (Φ.disjointUnion Ψ))
include happ

/-- **`⊥^fin`, on sets of entries, under joint renaming**: the renaming is injective on
entries. -/
theorem orthogonalFin_mapRays_iff :
    OrthogonalFin hMGU selectStable (Φ.mapRays μ.term) (Ψ.mapRays μ.term) ↔
      OrthogonalFin hMGU selectStable Φ Ψ := by
  unfold OrthogonalFin
  rw [← RawConstellation.mapRays_disjointUnion]
  exact finiteEntries_recolourUpToFull_iff hMGU (recolouringUpToFull_term hμ hpre happ)

/-- **`⊥^1`, on sets of entries, under joint renaming.** -/
theorem orthogonalOne_mapRays_iff :
    OrthogonalOne hMGU selectStable (Φ.mapRays μ.term) (Ψ.mapRays μ.term) ↔
      OrthogonalOne hMGU selectStable Φ Ψ := by
  unfold OrthogonalOne
  rw [← RawConstellation.mapRays_disjointUnion]
  exact singleEntry_recolourUpToFull_iff hMGU (recolouringUpToFull_term hμ hpre happ)

/-- **`⊥^R`, on sets of entries, under joint renaming**: `Roots(Φ ⊎ Ψ)` is renamed as the
entries are, both being rays of the one union (`roots_mapRays`). -/
theorem orthogonalRoots_mapRays_iff :
    OrthogonalRoots hMGU selectStable (Φ.mapRays μ.term) (Ψ.mapRays μ.term) ↔
      OrthogonalRoots hMGU selectStable Φ Ψ := by
  unfold OrthogonalRoots
  rw [← RawConstellation.mapRays_disjointUnion]
  have hE := entries_mapRays hMGU hμ hpre happ
  constructor
  · rintro ⟨N, hN, hroots⟩
    refine ⟨N, SiteRelocation.supportBelow_mapRays_iff.mp hN, fun t => ?_⟩
    have ht := hroots (UnorderedAlphaStar.mapFullHeads μ t)
    rw [hE, roots_mapRays] at ht
    constructor
    · intro h
      exact UnorderedAlphaStar.mapFullHeads_injective _ (ht.mp ⟨t, h, rfl⟩)
    · rintro rfl
      obtain ⟨t', ht', he⟩ := ht.mpr rfl
      rwa [UnorderedAlphaStar.mapFullHeads_injective _ he] at ht'
  · rintro ⟨N, hN, hroots⟩
    refine ⟨N, SiteRelocation.supportBelow_mapRays hN, fun s => ?_⟩
    rw [hE s, roots_mapRays]
    constructor
    · rintro ⟨t, ht, rfl⟩
      rw [(hroots t).mp ht]
    · rintro rfl
      exact ⟨_, (hroots _).mpr rfl, rfl⟩

end Pair

end Natural

/-! ## A relocation, and the full shift, as renamings of heads -/

namespace SiteRelocation

variable (ρ : SiteRelocation)

theorem arity_colourMap (f : Nat) : signature.arity (ρ.colourMap f) = signature.arity f := by
  by_cases h : ∃ ℓ : StableSite, ℓ.colour = f
  · obtain ⟨ℓ, rfl⟩ := h
    rw [colourMap_colour, arity_of_colourable (StableSite.colour_colourable _),
      arity_of_colourable (StableSite.colour_colourable _)]
  · rw [colourMap_other ρ h]

/-- **A relocation as a renaming of heads**: the identity on plain symbols, `colourMap` on
colours. -/
noncomputable def heads : FullHeadRenaming signature where
  plain := HeadRenaming.id
  colour := ρ.colourMap
  colourable_colour h := ρ.colourMap_colourable h
  arity_colour := ρ.arity_colourMap
  colour_injective h := ρ.colourMap_injective h

theorem keepsSites_heads : KeepsSites ρ.heads := fun _ _ => ρ.selectStable_colourMap_iff

/-- **A relocated ray is the ray renamed at its head**, on every term. -/
theorem ray_eq_heads (t : Term signature) : ρ.ray t = ρ.heads.term t := by
  cases t with
  | var x => rfl
  | app h args =>
    cases h with
    | plain f => rfl
    | colour b f hf =>
      refine congrArg (Term.app (.colour b (ρ.colourMap f) (ρ.colourMap_colourable hf)))
        (funext fun i => congrArg args (Fin.ext ?_))
      have hi : i.val < signature.arity (ρ.colourMap f) := i.isLt
      rw [arity_of_colourable (ρ.colourMap_colourable hf)] at hi
      show 0 = i.val
      omega

theorem relocate_eq (Φ : RawConstellation signature) :
    ρ.relocate Φ = Φ.mapRays ρ.heads.term :=
  congrArg (fun f => Φ.mapRays f) (funext ρ.ray_eq_heads)

/-- **The full shift by `k` as a renaming of heads**: `rootShift k` on plain symbols, the
shift's `colourMap` on colours. -/
noncomputable def fullHeads (k : Nat) : FullHeadRenaming signature where
  plain := rootShift k
  colour := (shift k).colourMap
  colourable_colour h := (shift k).colourMap_colourable h
  arity_colour := (shift k).arity_colourMap
  colour_injective h := (shift k).colourMap_injective h

theorem keepsSites_fullHeads (k : Nat) : KeepsSites (fullHeads k) :=
  fun _ _ => (shift k).selectStable_colourMap_iff

theorem fullRay_eq (k : Nat) (t : Term signature) : fullRay k t = (fullHeads k).term t := by
  unfold fullRay
  rw [ray_eq_heads]
  cases t with
  | var x => rfl
  | app h args => cases h <;> rfl

theorem fullShift_eq (k : Nat) (Φ : RawConstellation signature) :
    fullShift k Φ = Φ.mapRays (fullHeads k).term :=
  congrArg (fun f => Φ.mapRays f) (funext (fullRay_eq k))

theorem hasSelectedColour_ray_iff (t : Term signature) :
    HasSelectedColour selectStable (ρ.ray t) ↔ HasSelectedColour selectStable t := by
  rw [ray_eq_heads]
  exact ρ.heads.hasSelectedColour_term_iff ρ.keepsSites_heads t

theorem app_colour_congr {b : Bool} {f g : Nat} (e : g = f) {hf : signature.colourable f}
    {hg : signature.colourable g} {args : Fin (signature.arity f) → Term signature}
    (c : signature.arity g = signature.arity f) :
    Term.app (.colour b g hg) (fun i => args (Fin.cast c i)) = Term.app (.colour b f hf) args := by
  subst e
  rfl

/-- **A ray with no site colour is not moved.** -/
theorem ray_of_not_selected {t : Term signature} (ht : ¬ HasSelectedColour selectStable t) :
    ρ.ray t = t := by
  rw [ray_eq_heads]
  cases t with
  | var x => rfl
  | app h args =>
    cases h with
    | plain f => rfl
    | colour b f hf =>
      exact app_colour_congr (ρ.colourMap_other fun ⟨ℓ, hℓ⟩ => ht (Or.inl ⟨ℓ, hℓ.symm⟩))
        (ρ.arity_colourMap f)

/-- **A relocation is injective on constellations**: renaming heads is. So it identifies no two
constellations, inside a located universe or outside it. -/
theorem relocate_injective {Φ Ψ : RawConstellation signature}
    (h : ρ.relocate Φ = ρ.relocate Ψ) : Φ = Ψ := funext fun i => by
  have hi := congrFun h i
  change (Φ i).map (RawStar.mapRays ρ.ray) = (Ψ i).map (RawStar.mapRays ρ.ray) at hi
  cases hΦ : Φ i with
  | none =>
    cases hΨ : Ψ i with
    | none => rfl
    | some _ => rw [hΦ, hΨ] at hi; cases hi
  | some a =>
    cases hΨ : Ψ i with
    | none => rw [hΦ, hΨ] at hi; cases hi
    | some b =>
      rw [hΦ, hΨ] at hi
      obtain ⟨m, a⟩ := a
      obtain ⟨n, b⟩ := b
      have e := Option.some.inj hi
      simp only [RawStar.mapRays, Sigma.mk.injEq] at e
      obtain ⟨rfl, e⟩ := e
      have e := eq_of_heq e
      exact congrArg some (congrArg (Sigma.mk m) (funext fun k => ρ.heads.term_injective (by
        rw [← ray_eq_heads, ← ray_eq_heads]
        exact congrFun e k)))

section Natural

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {Φ Ψ : RawConstellation signature}

/-- **`Ex(ρΦ)` is `ρ(Ex(Φ))` on entries**, with free coloured rays renamed, for any site-prefixed
`Φ` whose rays with no partner are applications. No ray need be linked. -/
theorem entries_relocate (h : SitePrefixed Φ) (happ : UnlinkedApplications Φ)
    (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU (ρ.relocate Φ) selectStable s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU Φ selectStable t ∧
        UnorderedAlphaStar.mapFullHeads ρ.heads t = s := by
  rw [relocate_eq]
  exact entries_mapRays hMGU ρ.keepsSites_heads h happ s

/-- **And for the full shift**, roots and sites together. -/
theorem entries_fullShift_natural {k : Nat} (h : SitePrefixed Φ) (happ : UnlinkedApplications Φ)
    (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU (fullShift k Φ) selectStable s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU Φ selectStable t ∧
        UnorderedAlphaStar.mapFullHeads (fullHeads k) t = s := by
  rw [fullShift_eq]
  exact entries_mapRays hMGU (keepsSites_fullHeads k) h happ s

section Pair

variable (hpre : SitePrefixed (Φ.disjointUnion Ψ))
include hpre

/-- **`⊥^fin`, counting classes, is kept by a joint relocation**, with no linking hypothesis. -/
theorem orthogonalFinClasses_relocate_natural :
    OrthogonalFinClasses selectStable (ρ.relocate Φ) (ρ.relocate Ψ) ↔
      OrthogonalFinClasses selectStable Φ Ψ := by
  rw [relocate_eq, relocate_eq]
  exact orthogonalFinClasses_mapRays_iff ρ.keepsSites_heads hpre

/-- **And `⊥^1`, counting classes.** -/
theorem orthogonalOneClasses_relocate_natural :
    OrthogonalOneClasses selectStable (ρ.relocate Φ) (ρ.relocate Ψ) ↔
      OrthogonalOneClasses selectStable Φ Ψ := by
  rw [relocate_eq, relocate_eq]
  exact orthogonalOneClasses_mapRays_iff ρ.keepsSites_heads hpre

variable (happ : UnlinkedApplications (Φ.disjointUnion Ψ))
include happ

/-- **`⊥^fin`, on sets of entries, is kept by a joint relocation**, with no linking
hypothesis. -/
theorem orthogonalFin_relocate_natural :
    OrthogonalFin hMGU selectStable (ρ.relocate Φ) (ρ.relocate Ψ) ↔
      OrthogonalFin hMGU selectStable Φ Ψ := by
  rw [relocate_eq, relocate_eq]
  exact orthogonalFin_mapRays_iff hMGU ρ.keepsSites_heads hpre happ

/-- **And `⊥^1`.** -/
theorem orthogonalOne_relocate_natural :
    OrthogonalOne hMGU selectStable (ρ.relocate Φ) (ρ.relocate Ψ) ↔
      OrthogonalOne hMGU selectStable Φ Ψ := by
  rw [relocate_eq, relocate_eq]
  exact orthogonalOne_mapRays_iff hMGU ρ.keepsSites_heads hpre happ

/-- **And `⊥^R`**: the roots, uncoloured, are not moved by a relocation, and are renamed as the
entries are in any case. -/
theorem orthogonalRoots_relocate_natural :
    OrthogonalRoots hMGU selectStable (ρ.relocate Φ) (ρ.relocate Ψ) ↔
      OrthogonalRoots hMGU selectStable Φ Ψ := by
  rw [relocate_eq, relocate_eq]
  exact orthogonalRoots_mapRays_iff hMGU ρ.keepsSites_heads hpre happ

omit hpre happ in
/-- **`⊥^R` under the full shift**, roots renamed with the sites, with no linking hypothesis. -/
theorem orthogonalRoots_fullShift_natural {k : Nat} (hpre : SitePrefixed (Φ.disjointUnion Ψ))
    (happ : UnlinkedApplications (Φ.disjointUnion Ψ)) :
    OrthogonalRoots hMGU selectStable (fullShift k Φ) (fullShift k Ψ) ↔
      OrthogonalRoots hMGU selectStable Φ Ψ := by
  rw [fullShift_eq, fullShift_eq]
  exact orthogonalRoots_mapRays_iff hMGU (keepsSites_fullHeads k) hpre happ

end Pair

end Natural

/-! ## Located universes, relocated -/

/-- **The image of a set of sites.** -/
def imageSites (L : StableSite → Prop) : StableSite → Prop :=
  fun ℓ' => ∃ ℓ, L ℓ ∧ ρ.map ℓ = ℓ'

variable {ρ} {L : StableSite → Prop} {Z : RawConstellation signature}

/-- **The image of one site** is its image. -/
theorem imageSites_singleton (ℓ : StableSite) : ρ.imageSites (· = ℓ) = (· = ρ.map ℓ) :=
  funext fun _ => propext ⟨fun ⟨_, h, e⟩ => h ▸ e.symm, fun h => ⟨ℓ, rfl, h.symm⟩⟩

/-- **A site-prefixed constellation is located at `L` exactly when its relocation is located at
the image of `L`**: a coloured ray at the image of a site has the image's colour, and the
renaming of colours is injective. -/
theorem locatedAt_relocate_iff (h : SitePrefixed Z) :
    stableLocations.LocatedAt (ρ.imageSites L) selectStable (ρ.relocate Z) ↔
      stableLocations.LocatedAt L selectStable Z := by
  constructor
  · intro hloc i r hsel
    have hsel' : HasSelectedColour selectStable (ρ.ray r.value) :=
      (ρ.hasSelectedColour_ray_iff _).mpr hsel
    have hv := RawConstellation.mapRays_value (r.across (RawConstellation.mapRays_shape ρ.ray Z))
      r rfl
    obtain ⟨_, ⟨ℓ, hL, rfl⟩, hat⟩ := hloc (r.across _) (hv ▸ hsel')
    rw [hv] at hat
    obtain ⟨b, f, hf, u, -, hr⟩ := prefixRay_cases (h r hsel)
    rw [hr, ray_colouredBy] at hat
    rw [hr]
    obtain ⟨e, hu⟩ := at_colouredBy_iff.mp hat
    exact ⟨ℓ, hL, at_colouredBy_iff.mpr
      ⟨ρ.colourMap_injective (e.trans (colourMap_colour ρ ℓ).symm), hu⟩⟩
  · intro hloc i r' hsel
    obtain ⟨r, -, hr⟩ := RawConstellation.mapRays_ray r'
    rw [hr] at hsel ⊢
    have hsel₀ := (ρ.hasSelectedColour_ray_iff _).mp hsel
    obtain ⟨ℓ, hL, hat⟩ := hloc r hsel₀
    exact ⟨ρ.map ℓ, ⟨ℓ, hL, rfl⟩, ρ.ray_at hat (h r hsel₀)⟩

/-- **Membership of the located universe over a base `B`**, when `B` does not see a relocation
of site-prefixed constellations. -/
theorem universeAt_relocate_iff {B : PreBehaviour signature}
    (hB : ∀ Z, SitePrefixed Z → (B (ρ.relocate Z) ↔ B Z)) (h : SitePrefixed Z) :
    stableLocations.UniverseAt selectStable B (ρ.imageSites L) (ρ.relocate Z) ↔
      stableLocations.UniverseAt selectStable B L Z :=
  and_congr (hB Z h) (locatedAt_relocate_iff h)

variable (ρ)

open Classical in
/-- **Colours sent back**: the colour of the image of a site goes to the site's; every other
symbol is kept. Not injective in general, and only used on located constellations. -/
noncomputable def colourUnmap (f : Nat) : Nat :=
  if h : ∃ ℓ : StableSite, (ρ.map ℓ).colour = f then h.choose.colour else f

theorem colourUnmap_image (ℓ : StableSite) : ρ.colourUnmap (ρ.map ℓ).colour = ℓ.colour := by
  unfold colourUnmap
  split
  · next h => rw [ρ.injective (StableSite.colour_injective h.choose_spec)]
  · next h => exact absurd ⟨ℓ, rfl⟩ h

theorem colourUnmap_colourable {f : Nat} (hf : signature.colourable f) :
    signature.colourable (ρ.colourUnmap f) := by
  unfold colourUnmap
  split
  · exact StableSite.colour_colourable _
  · exact hf

theorem arity_colourUnmap (f : Nat) : signature.arity (ρ.colourUnmap f) = signature.arity f := by
  unfold colourUnmap
  split
  · next h =>
      rw [arity_of_colourable (StableSite.colour_colourable _), ← h.choose_spec,
        arity_of_colourable (StableSite.colour_colourable _)]
  · rfl

theorem selectStable_colourUnmap {b : Bool} {f : Nat} (h : selectStable b (ρ.colourUnmap f)) :
    selectStable b f := by
  unfold colourUnmap at h
  split at h
  · next hex => exact ⟨ρ.map hex.choose, hex.choose_spec.symm⟩
  · exact h

/-- **A ray sent back**: the colour at its head sent back, its arguments kept. -/
noncomputable def unterm : Term signature → Term signature
  | .app (.colour b f hf) args =>
      .app (.colour b (ρ.colourUnmap f) (ρ.colourUnmap_colourable hf))
        fun i => args (Fin.cast (ρ.arity_colourUnmap f) i)
  | t => t

theorem hasSelectedColour_of_unterm {t : Term signature}
    (h : HasSelectedColour selectStable (ρ.unterm t)) : HasSelectedColour selectStable t := by
  cases t with
  | var x => exact h
  | app hd args =>
    cases hd with
    | plain f => exact h
    | colour b f hf =>
      rcases h with h | ⟨i, hi⟩
      · exact Or.inl (ρ.selectStable_colourUnmap h)
      · exact Or.inr ⟨_, hi⟩

/-- **Relocating a ray sent back gives the ray**, when a site colour at its head is the colour of
an image site. -/
theorem ray_unterm {t : Term signature}
    (ht : ∀ (b : Bool) (f : Nat) (hf : signature.colourable f)
      (args : Fin (signature.arity f) → Term signature), t = .app (.colour b f hf) args →
      (∃ ℓ : StableSite, ℓ.colour = f) → ∃ ℓ, (ρ.map ℓ).colour = f) :
    ρ.ray (ρ.unterm t) = t := by
  rw [ray_eq_heads]
  cases t with
  | var x => rfl
  | app hd args =>
    cases hd with
    | plain f => rfl
    | colour b f hf =>
      have e : ρ.colourMap (ρ.colourUnmap f) = f := by
        unfold colourUnmap
        split
        · next hex =>
            rw [colourMap_colour]
            exact hex.choose_spec
        · next hnot =>
            rw [colourMap_other ρ fun hsite => hnot (ht b f hf args rfl hsite)]
      exact app_colour_congr (args := args) e
        ((ρ.arity_colourMap _).trans (ρ.arity_colourUnmap f))

theorem mapRays_mapRays (f g : Term signature → Term signature) (Φ : RawConstellation signature) :
    (Φ.mapRays g).mapRays f = Φ.mapRays (fun t => f (g t)) := funext fun i => by
  unfold RawConstellation.mapRays
  cases Φ i <;> rfl

variable {ρ}

/-- **Sent back, a constellation located at the image of `L` is located at `L`.** -/
theorem locatedAt_unterm {Φ' : RawConstellation signature}
    (hloc : stableLocations.LocatedAt (ρ.imageSites L) selectStable Φ') :
    stableLocations.LocatedAt L selectStable (Φ'.mapRays ρ.unterm) := by
  intro i r hsel
  obtain ⟨r', -, hr⟩ := RawConstellation.mapRays_ray r
  rw [hr] at hsel ⊢
  have hsel' := ρ.hasSelectedColour_of_unterm hsel
  obtain ⟨_, ⟨ℓ, hL, rfl⟩, hat⟩ := hloc r' hsel'
  obtain ⟨b, hf, y, hy⟩ := eq_colouredBy_of_at hat hsel'
  rw [hy] at hat ⊢
  obtain ⟨-, π, hπ⟩ := at_colouredBy_iff.mp hat
  exact ⟨ℓ, hL, at_colouredBy_iff.mpr ⟨ρ.colourUnmap_image ℓ, π, hπ⟩⟩

/-- **Every constellation located at the image of `L` is the relocation of one located at
`L`.** -/
theorem relocate_unterm {Φ' : RawConstellation signature}
    (hloc : stableLocations.LocatedAt (ρ.imageSites L) selectStable Φ') :
    ρ.relocate (Φ'.mapRays ρ.unterm) = Φ' := by
  show (Φ'.mapRays ρ.unterm).mapRays ρ.ray = Φ'
  rw [mapRays_mapRays]
  refine RawConstellation.mapRays_eq_self fun r' => ρ.ray_unterm fun b f hf args hr hsite => ?_
  obtain ⟨ℓ, hℓ⟩ := hsite
  have hsel : HasSelectedColour selectStable r'.value := by
    rw [hr]
    exact Or.inl ⟨ℓ, hℓ.symm⟩
  obtain ⟨_, ⟨ℓ'', -, rfl⟩, hat⟩ := hloc r' hsel
  obtain ⟨b', hf', y, hy⟩ := eq_colouredBy_of_at hat hsel
  rw [hr] at hy
  unfold colouredBy at hy
  injection hy with hh
  injection hh with _ hfe
  exact ⟨ℓ'', hfe.symm⟩

/-- **A relocation transports the located universe over `B` at `L` onto the one at the image of
`L`**, with their relations `O_L`, on site-prefixed constellations, when `B` does not see the
relocation of site-prefixed constellations. -/
theorem transport {B : PreBehaviour signature}
    (hB : ∀ Z, SitePrefixed Z → (B (ρ.relocate Z) ↔ B Z)) (L : StableSite → Prop) :
    PreBehaviour.Transport ρ.relocate SitePrefixed
      (stableLocations.UniverseAt selectStable B L) (stableLocations.OrthogonalAt selectStable B L)
      (stableLocations.UniverseAt selectStable B (ρ.imageSites L))
      (stableLocations.OrthogonalAt selectStable B (ρ.imageSites L)) where
  domain _ h := SitePrefixed.of_locatedAt h.2
  maps _ h := (universeAt_relocate_iff hB (SitePrefixed.of_locatedAt h.2)).mpr h
  onto Φ' h := by
    have hloc : stableLocations.LocatedAt L selectStable (Φ'.mapRays ρ.unterm) :=
      locatedAt_unterm h.2
    have he := relocate_unterm h.2
    refine ⟨_, ⟨(hB _ (SitePrefixed.of_locatedAt hloc)).mp ?_, hloc⟩, he⟩
    rw [he]
    exact h.1
  rel_iff Φ Ψ hΦ hΨ := by
    show stableLocations.UniverseAt selectStable B (ρ.imageSites L)
        ((ρ.relocate Φ).disjointUnion (ρ.relocate Ψ)) ↔
      stableLocations.UniverseAt selectStable B L (Φ.disjointUnion Ψ)
    rw [← relocate_disjointUnion]
    exact universeAt_relocate_iff hB (hΦ.disjointUnion hΨ)

/-- **So a relocation is a bijection from `𝒰_L` onto `𝒰` at the image of `L`**: it is injective
(`relocate_injective`) and onto, and a constellation's relocation lies in the image universe
exactly when the constellation lies in `𝒰_L`, whatever sites it uses. -/
theorem universeAt_relocate_iff' {B : PreBehaviour signature}
    (hB : ∀ Z, SitePrefixed Z → (B (ρ.relocate Z) ↔ B Z)) (Φ : RawConstellation signature) :
    stableLocations.UniverseAt selectStable B (ρ.imageSites L) (ρ.relocate Φ) ↔
      stableLocations.UniverseAt selectStable B L Φ :=
  ⟨fun h => by
    obtain ⟨Ψ, hΨ, e⟩ := (transport hB L).onto _ h
    exact ρ.relocate_injective e ▸ hΨ,
    (transport hB L).maps Φ⟩

/-! ## The bases -/

/-- **Counting classes does not see a relocation**: the classes correspond (#205). -/
theorem normalisingClasses_relocate_iff (h : SitePrefixed Z) :
    NormalisingClasses selectStable (ρ.relocate Z) ↔ NormalisingClasses selectStable Z := by
  rw [relocate_eq]
  exact ⟨(linkCorrespondence_term ρ.keepsSites_heads h).symm.finiteClasses,
    (linkCorrespondence_term ρ.keepsSites_heads h).finiteClasses⟩

/-- **Nor do the linear constellations** (#292): support, partners and classes are kept. -/
theorem linearConstellations_relocate_iff (h : SitePrefixed Z) :
    LinearConstellations selectStable (ρ.relocate Z) ↔ LinearConstellations selectStable Z := by
  rw [relocate_eq]
  have lc := linkCorrespondence_term ρ.keepsSites_heads h
  exact ⟨fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, supportBelow_mapRays_iff.mp hN⟩,
      lc.symm.atMostOnePartner hone, lc.symm.finiteClasses hf⟩,
    fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, supportBelow_mapRays hN⟩, lc.atMostOnePartner hone,
      lc.finiteClasses hf⟩⟩

theorem ray_isApp_iff (t : Term signature) :
    (∃ (head : Head signature) (args : Fin head.arity → Term signature), ρ.ray t = .app head args) ↔
      ∃ (head : Head signature) (args : Fin head.arity → Term signature), t = .app head args := by
  rw [ray_eq_heads]
  cases t with
  | var x => exact ⟨fun ⟨_, _, h⟩ => (by cases h), fun ⟨_, _, h⟩ => (by cases h)⟩
  | app hd args => exact ⟨fun _ => ⟨_, _, rfl⟩, fun _ => ⟨_, _, rfl⟩⟩

theorem noVariableRay_relocate_iff : NoVariableRay (ρ.relocate Z) ↔ NoVariableRay Z := by
  constructor
  · intro h i r
    have hv := RawConstellation.mapRays_value (r.across (RawConstellation.mapRays_shape ρ.ray Z))
      r rfl
    obtain ⟨hd, args, e⟩ := h (r.across (RawConstellation.mapRays_shape ρ.ray Z))
    exact (ρ.ray_isApp_iff _).mp ⟨hd, args, hv ▸ e⟩
  · intro h i r'
    obtain ⟨r, -, hr⟩ := RawConstellation.mapRays_ray r'
    rw [hr]
    exact (ρ.ray_isApp_iff _).mpr (h r)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The normalising constellations with no variable ray, on sets of entries.** A further
restriction of `NormalisingEntries`: #215's argument needs unlinked rays to be applications. -/
def NormalisingEntriesApp : PreBehaviour signature :=
  fun Z => NormalisingEntries hMGU selectStable Z ∧ NoVariableRay Z

/-- **They do not see a relocation**: the entries are renamed injectively. -/
theorem normalisingEntriesApp_relocate_iff (h : SitePrefixed Z) :
    NormalisingEntriesApp hMGU (ρ.relocate Z) ↔ NormalisingEntriesApp hMGU Z := by
  unfold NormalisingEntriesApp
  rw [noVariableRay_relocate_iff]
  refine and_congr_left fun hV => ?_
  unfold NormalisingEntries
  rw [relocate_eq]
  exact finiteEntries_recolourUpToFull_iff hMGU
    (recolouringUpToFull_term ρ.keepsSites_heads h hV.unlinkedApplications)

variable (ρ)

/-- **The located universes counting classes are transported.** -/
theorem transport_normalisingClassesAt (L : StableSite → Prop) :
    PreBehaviour.Transport ρ.relocate SitePrefixed
      (stableLocations.NormalisingClassesAt selectStable L)
      (stableLocations.OrthogonalFinClassesAt selectStable L)
      (stableLocations.NormalisingClassesAt selectStable (ρ.imageSites L))
      (stableLocations.OrthogonalFinClassesAt selectStable (ρ.imageSites L)) :=
  transport (fun _ h => normalisingClasses_relocate_iff h) L

/-- **The linear located universes are transported** (#292's `𝒰_L`). -/
theorem transport_linearAt (L : StableSite → Prop) :
    PreBehaviour.Transport ρ.relocate SitePrefixed
      (stableLocations.LinearAt selectStable L) (stableLocations.OrthogonalLinearAt selectStable L)
      (stableLocations.LinearAt selectStable (ρ.imageSites L))
      (stableLocations.OrthogonalLinearAt selectStable (ρ.imageSites L)) :=
  transport (fun _ h => linearConstellations_relocate_iff h) L

/-- **The located universes over the normalising constellations with no variable ray, on sets
of entries, are transported.** -/
theorem transport_normalisingEntriesAppAt (L : StableSite → Prop) :
    PreBehaviour.Transport ρ.relocate SitePrefixed
      (stableLocations.UniverseAt selectStable (NormalisingEntriesApp hMGU) L)
      (stableLocations.OrthogonalAt selectStable (NormalisingEntriesApp hMGU) L)
      (stableLocations.UniverseAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L))
      (stableLocations.OrthogonalAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L)) :=
  transport (fun _ h => normalisingEntriesApp_relocate_iff hMGU h) L

/-! ## One operand against a fixed test -/

/-- **A constellation located at sites that `ρ` fixes is not moved.** -/
theorem relocate_eq_self {LT : StableSite → Prop} {Ψ : RawConstellation signature}
    (hloc : stableLocations.LocatedAt LT selectStable Ψ) (hfix : ∀ ℓ, LT ℓ → ρ.map ℓ = ℓ) :
    ρ.relocate Ψ = Ψ :=
  RawConstellation.mapRays_eq_self fun r => by
    by_cases hs : HasSelectedColour selectStable r.value
    · obtain ⟨ℓ, hℓ, hat⟩ := hloc r hs
      obtain ⟨b, hf, y, hy⟩ := eq_colouredBy_of_at hat hs
      rw [hy, ρ.ray_colouredBy]
      exact colouredBy_congr ((colourMap_colour ρ ℓ).trans (congrArg StableSite.colour (hfix ℓ hℓ)))
        b _
    · exact ρ.ray_of_not_selected hs

section Fixed

variable {Φ Ψ : RawConstellation signature} (hfixed : ρ.relocate Ψ = Ψ)
  (hpre : SitePrefixed (Φ.disjointUnion Ψ))
include hfixed hpre

/-- **Against a test that `ρ` does not move, relocating the other operand keeps `⊥^fin`,
counting classes.** -/
theorem orthogonalFinClasses_relocate_left_iff :
    OrthogonalFinClasses selectStable (ρ.relocate Φ) Ψ ↔ OrthogonalFinClasses selectStable Φ Ψ := by
  have h := ρ.orthogonalFinClasses_relocate_natural hpre
  rwa [hfixed] at h

variable (happ : UnlinkedApplications (Φ.disjointUnion Ψ))
include happ

/-- **And `⊥^fin` on sets of entries.** -/
theorem orthogonalFin_relocate_left_iff :
    OrthogonalFin hMGU selectStable (ρ.relocate Φ) Ψ ↔ OrthogonalFin hMGU selectStable Φ Ψ := by
  have h := ρ.orthogonalFin_relocate_natural hMGU hpre happ
  rwa [hfixed] at h

/-- **And `⊥^1` on sets of entries.** -/
theorem orthogonalOne_relocate_left_iff :
    OrthogonalOne hMGU selectStable (ρ.relocate Φ) Ψ ↔ OrthogonalOne hMGU selectStable Φ Ψ := by
  have h := ρ.orthogonalOne_relocate_natural hMGU hpre happ
  rwa [hfixed] at h

end Fixed

/-- **Tests that `ρ` does not move are their own image.** -/
theorem image_eq_of_fixed {T : PreBehaviour signature} (hT : ∀ Ψ, T Ψ → ρ.relocate Ψ = Ψ) :
    PreBehaviour.image ρ.relocate T = T :=
  funext fun Ψ => propext ⟨fun ⟨Ψ₀, h, e⟩ => e ▸ (hT Ψ₀ h).symm ▸ h,
    fun h => ⟨Ψ, h, hT Ψ h⟩⟩

/-- **Against tests that `ρ` does not move, membership of the orthogonal is transported**, from
the located universe over `B` at `L` to the one at the image of `L`. Only for maps fixing all
selected sites of the test: a shift by `k > 0` fixes none. -/
theorem mem_orthogonalIn_fixed_iff {B : PreBehaviour signature}
    (hB : ∀ Z, SitePrefixed Z → (B (ρ.relocate Z) ↔ B Z)) {L : StableSite → Prop}
    {T : PreBehaviour signature} (hT : ∀ Ψ, T Ψ → ρ.relocate Ψ = Ψ) (hTp : ∀ Ψ, T Ψ → SitePrefixed Ψ)
    {Φ : RawConstellation signature} (hΦ : stableLocations.UniverseAt selectStable B L Φ) :
    PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable B (ρ.imageSites L))
        (stableLocations.OrthogonalAt selectStable B (ρ.imageSites L)) T (ρ.relocate Φ) ↔
      PreBehaviour.orthogonalIn (stableLocations.UniverseAt selectStable B L)
        (stableLocations.OrthogonalAt selectStable B L) T Φ := by
  have h := (transport hB L).mem_orthogonalIn_image_iff hTp hΦ
  rwa [image_eq_of_fixed ρ hT] at h

end SiteRelocation

end TranscendentalSyntax.MLL
