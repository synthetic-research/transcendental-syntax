import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.RelativeConnectives

/-!
# Located universes for behaviours

Step 3a of #58's plan for C3. ES2022 §6 interprets formulas by "localised formulas", following
Seiller [98, Def 46]: the behaviour of an atom is indexed by its address (ES2022 Def 4.9), and
two occurrences at different addresses "represent the same atom at different locations". This
module states a reading of that: universes of constellations located at a set of locations. It
is a further restriction (#58's evidence label 6) of the universes of #287 and #288, themselves
a proposed repair, and it is a reading of §6, not printed in the sources.

- **Locations** (`Locations`, `Locations.At`): a pattern for each location, with at most one
  variable, such that the patterns of two distinct locations have no common instance; a ray is
  at a location when its colour-erased term is the pattern renamed by a permutation. These are
  the fields; (a)–(c) below are proved from them. ES2022 Def 4.9's addresses `p_c(f₁ ⋯ fₙ · X)`
  of the atoms of a proof-structure, with the colour of their rays, are such patterns, by
  inspection (one variable; two atoms' paths part at a branch or come from different
  conclusions); that is not formalised for proof-structures here.
  - (a) Rays at distinct locations are not dual, for any selection
    (`Locations.not_dual_of_ne`): the colour-erased terms of dual rays unify once renamed apart
    (`Dual.underlying_unify`), which would give the two patterns a common instance.
  - (b) Two rays at one location, dual ones in particular, are variants
    (`Locations.At.variant`).
  - (c) A ray at a location has at most one variable (`Locations.At.hasVar_eq`).
- **Located constellations** (`Locations.LocatedAt`): every ray with a colour in the selection
  is at a location in `L`. This does not depend on the presentation
  (`Locations.LocatedAt.of_presentationEquiv`), and unions keep it
  (`Locations.LocatedAt.disjointUnion`).
- **Renaming links and H1′.** A located constellation has renaming links
  (`Locations.LocatedAt.renamingLinked`, by (a) and (b)) and at most one variable in each ray
  with a selected colour (`Locations.LocatedAt.selectedAtMostOneVariable`, by (c)). So semantic
  separation (H1′, `RawConstellation.RenamesSelected`) holds for any two selections whose rays
  are located, at any locations (`Locations.LocatedAt.renamesSelected`, through
  `RawConstellation.RenamingLinked.renamesSelected`). That covers the recoloured part of #284's
  split (`RawConstellation.SplitsLinks`) whenever its rays are located, for a system of
  locations with the recoloured patterns; building the split for located behaviours is step 3b.
- **The located universes** (`Locations.UniverseAt`, `Locations.OrthogonalAt`): `𝒰_L` is the
  set of members of a base universe `U` located at `L`, and `O_L X Y` says that `X ⊎ Y` lies in
  `𝒰_L`. A base (`PreBehaviour.BaseUniverse`) does not see presentations, holds `∅`, and holds
  the union of two of its members with no link across. The normalising constellations are one,
  on sets of entries under `hMGU` and counting classes (`baseUniverse_normalisingEntries`,
  `baseUniverse_normalisingClasses`), which gives `𝒰_L = NormalisingEntries ∩ LocatedAt L`
  (`Locations.NormalisingEntriesAt`, `Locations.OrthogonalFinAt`) and its class-counting
  version (`Locations.NormalisingClassesAt`, `Locations.OrthogonalFinClassesAt`).
  - `𝒰_L` is the pole of `O_L` (`Locations.isPole_universeAt`, by #288's
    `PreBehaviour.IsPole.of_iff`; `Locations.isPole_normalisingEntriesAt`,
    `Locations.isPole_normalisingClassesAt`), so #287's and #288's results hold relative to it.
  - On constellations located at `L`, `O_L` is `U`'s relation (`Locations.orthogonalAt_iff`):
    on members of `𝒰_L`, `⊥^fin` on sets of entries (`Locations.orthogonalFinAt_iff`) and
    counting classes (`Locations.orthogonalFinClassesAt_iff`). So orthogonals and behaviours
    relative to `𝒰_L` are those of `⊥^fin` relative to `𝒰_L`
    (`Locations.orthogonalIn_orthogonalAt`, `Locations.isBehaviourIn_orthogonalAt_iff`,
    `Locations.isBehaviourIn_orthogonalFinAt_iff`).
- **Disjoint locations.** Constellations located at disjoint sets have no link across
  (`Locations.LocatedAt.noLinkAcross`, by (a)), so pre-behaviours located there are disjoint in
  the sense of #285 (`Locations.disjoint_of_locatedAt`), a reading of ES2022 Def 5.14. Members
  of `𝒰_{L₁}` and `𝒰_{L₂}` have their union in `𝒰_{L₁ ∪ L₂}`
  (`Locations.UniverseAt.disjointUnion`), and the pre-tensor (Def 5.15) of pre-behaviours of
  `𝒰_{L₁}` and `𝒰_{L₂}` lies in `𝒰_L` for every `L` containing both
  (`Locations.pretensor_universeAt`): the hypothesis that #288's results put on pre-tensors.
- **Tensors at disjoint locations** (Def 5.16), computed in `𝒰_L`, for `L₁` and `L₂` disjoint
  and contained in `L`. The tensor of pre-behaviours of `𝒰_{L₁}` and `𝒰_{L₂}` contains their
  pre-tensor (`Locations.pretensor_subset_tensorIn_universeAt`), and its orthogonal is the
  pre-tensor's, by the tri-orthogonal law (`Locations.orthogonalIn_tensorIn_universeAt`). The
  tensor of behaviours at `L₁`, `L₂` and `L₃`, contained in `L`, with `L₁`, `L₂` and `L₂`, `L₃`
  disjoint, is associative (ES2022 Prop 5.17(2), `Locations.tensorIn_assoc_universeAt`), by
  #288's steps (`PreBehaviour.IsPole.orthogonalIn_pretensor_biorthogonalIn`, its mirror, and
  `PreBehaviour.orthogonalIn_pretensor_assoc`), with no instance of Lemma 5.2.
- **Behaviours at `L₁` and `𝒰_L`**, for `L` containing `L₁`. A behaviour at `L₁`, that is
  relative to `𝒰_{L₁}`, lies in `𝒰_{L₁}` and so in `𝒰_L` (`PreBehaviour.lemma6_6_in`,
  `Locations.UniverseAt.mono`), and contains `∅` (`PreBehaviour.empty_mem_of_isBehaviourIn`):
  the results above use nothing else of it. It is the part at `L₁` of its bi-orthogonal relative
  to `𝒰_L` (`Locations.biorthogonalIn_universeAt_iff`). Whether it is itself a behaviour
  relative to `𝒰_L` is not settled here; #288's `PreBehaviour.IsPole.tensorIn_assoc` asks for
  behaviours relative to the universe of the tensor, which is why associativity is proved from
  its steps.
- **Where the tests of a linear implication are taken** (by hand, not in Lean). Prop 5.23's
  pre-tensor hypothesis `A ⊙ B^⊥ ⊆ U` amounts to `A ⊆ B` in one universe
  (`PreBehaviour.IsPole.pretensor_orthogonalIn_subset_iff`). For `A` at `L₁` and `B` at a
  disjoint `L₂`, it holds in `𝒰_{L₁ ∪ L₂}` when `B^⊥` is taken relative to `𝒰_{L₂}`
  (`Locations.pretensor_universeAt`). It can fail when `B^⊥` is taken relative to
  `𝒰_{L₁ ∪ L₂}`. Take a location in `L₁` with the pattern `c(X)`, `c` selected, and the
  normalising constellations on sets of entries. Then `[+c(X), +c(X)]` lies in `𝒰_{L₁}`, a
  behaviour at `L₁` (the orthogonal of `{∅}`), and `[−c(X), −c(X), Y]` lies in `B^⊥` relative
  to `𝒰_{L₁ ∪ L₂}` for every behaviour `B` at `L₂`, as it has no link with `B`'s members. Their
  union has a correct saturated class for each even cycle through copies of the two stars,
  whose entry has a free `Y` for each copy of the second star, so it has infinitely many
  entries.

Scope: a reading of ES2022 §6's localised formulas, with ES2022 Def 4.9's addresses read as ray
patterns, for Defs 5.14–5.16 and Prop 5.17(2); not the sources' semantics. On the library's
ray-injective execution, on sets of entries under `hMGU` and counting classes. Not treated:
- execution invariance, Lemma 5.2's conclusion, for located pairs through #284 (step 3b), where
  H2 for the part executed first is open, and with it that execution and recolouring keep
  constellations located. It would not be an instance of the printed lemma: by hand, the variable
  of an axiom-shaped star is reached from both sides of a located pair, so the pair does not meet
  the premise as Def 3.15 prints it;
- that the addresses of proof-structures give a system of `Locations`, and that a structure's
  vehicle and tests are located for it;
- ES2022 Prop 5.23 and Lemma 6.4 for located behaviours;
- the interpretation of formulas (Defs 6.1–6.2) and Thm 6.7 (step 4).

`LocatedBehavioursExamples` (`Calibration`) checks a behaviour at two locations with a member other
than `∅`, and that without renaming links execution invariance fails for a pair whose links split,
a pair that Lemma 5.2's printed premise excludes; the same stars refute ES2022 Cor 5.22 as printed.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Colour erasure, duality and renaming -/

section Erasure

/-- **Colour erasure forgets polarities**: it does not see `op`. -/
theorem Term.underlying_opposite (t : Term σ) :
    Term.underlying (Term.opposite t) = Term.underlying t := by
  induction t with
  | var x => rfl
  | app head args ih =>
      cases head with
      | plain f => exact congrArg (Term.app (.plain f)) (funext fun i => ih _)
      | colour p f hf => exact congrArg (Term.app (.plain f)) (funext fun i => ih _)

/-- **Colour erasure commutes with substitution**, the substituted terms being erased too. -/
theorem Term.underlying_subst (θ : Nat → Term σ) (t : Term σ) :
    Term.underlying (Term.subst θ t) =
      Term.subst (fun x => Term.underlying (θ x)) (Term.underlying t) := by
  induction t with
  | var x => rfl
  | app head args ih => exact congrArg (Term.app (.plain head.underlying)) (funext ih)

/-- **Dual rays have colour-erased terms that unify once renamed apart**, for any selection:
erasing the colours of `Dual`'s equation erases the polarities that `op` flips. -/
theorem Dual.underlying_unify {S : Bool → Nat → Prop} {r s : Term σ} (h : Dual S r s) :
    ∃ θ : Nat → Term σ,
      Term.subst θ (Term.rename (fun x => 2 * x) (Term.underlying r)) =
        Term.subst θ (Term.rename (fun x => 2 * x + 1) (Term.underlying s)) := by
  obtain ⟨-, -, θ, hθ⟩ := h
  refine ⟨fun x => Term.underlying (θ x), ?_⟩
  have h := congrArg Term.underlying hθ
  rwa [Term.underlying_subst, Term.underlying_subst, Term.underlying_opposite,
    Term.underlying_rename, Term.underlying_rename] at h

/-- **A variable of a term renamed by a permutation is the image of one of the term's.** -/
theorem Term.HasVar.of_rename {π : VariablePermutation} {t : Term σ} {y : Nat}
    (h : (Term.rename π.forward t).HasVar y) : t.HasVar (π.backward y) := by
  have h' := h.rename π.backward
  rwa [Term.rename_backward_forward] at h'

end Erasure

/-! ## Locations -/

/-- **A system of locations** (ES2022 Def 4.9's addresses, read as ray patterns): a pattern
for each location, with at most one variable, such that the patterns of two distinct locations
have no common instance. A ray is at a location when its colour-erased term is the pattern
renamed (`Locations.At`). ES2022's addresses `p_c(f₁ ⋯ fₙ · X)`, for the atoms of a
proof-structure, are such patterns, by inspection: one variable, and two atoms' paths part at a
branch or start at different conclusions. -/
structure Locations (σ : Signature) (Loc : Type) where
  /-- The pattern of a location, compared with colour-erased terms. -/
  pattern : Loc → Term σ
  /-- Each pattern has at most one variable. -/
  pattern_hasVar_eq : ∀ ℓ x y, (pattern ℓ).HasVar x → (pattern ℓ).HasVar y → x = y
  /-- The patterns of two distinct locations have no common instance. -/
  pattern_apart : ∀ {ℓ ℓ' : Loc}, ℓ ≠ ℓ' → ∀ θ θ' : Nat → Term σ,
    Term.subst θ (pattern ℓ) ≠ Term.subst θ' (pattern ℓ')

namespace Locations

variable {Loc : Type}

/-- **A ray at a location**: its colour-erased term is the location's pattern, renamed by a
permutation of the variables. -/
def At (Λ : Locations σ Loc) (ℓ : Loc) (r : Term σ) : Prop :=
  ∃ π : VariablePermutation, Term.underlying r = Term.rename π.forward (Λ.pattern ℓ)

variable {Λ : Locations σ Loc}

/-- **(a) Rays at distinct locations are not dual**, for any selection: the colour-erased terms
of dual rays unify once renamed apart, which would give the two patterns a common instance. -/
theorem not_dual_of_ne {S : Bool → Nat → Prop} {ℓ ℓ' : Loc} {r s : Term σ} (hr : Λ.At ℓ r)
    (hs : Λ.At ℓ' s) (h : ℓ ≠ ℓ') : ¬ Dual S r s := by
  intro hd
  obtain ⟨θ, hθ⟩ := hd.underlying_unify
  obtain ⟨π, hπ⟩ := hr
  obtain ⟨π', hπ'⟩ := hs
  rw [hπ, hπ', Term.rename_comp, Term.rename_comp, Term.subst_rename, Term.subst_rename] at hθ
  exact Λ.pattern_apart h _ _ hθ

/-- **(b) Two rays at one location are variants**: their colour-erased terms differ by a
permutation of the variables. In particular, dual rays at one location are. -/
theorem At.variant {ℓ : Loc} {r s : Term σ} (hr : Λ.At ℓ r) (hs : Λ.At ℓ s) :
    ∃ π : VariablePermutation, Term.underlying s = Term.rename π.forward (Term.underlying r) := by
  obtain ⟨π, hπ⟩ := hr
  obtain ⟨π', hπ'⟩ := hs
  refine ⟨π.symm.trans π', ?_⟩
  rw [hπ, hπ', Term.rename_comp]
  exact congrArg (Term.rename · (Λ.pattern ℓ))
    (funext fun x => congrArg π'.forward (π.leftInv x).symm)

/-- **(c) A ray at a location has at most one variable**, as its pattern has. -/
theorem At.hasVar_eq {ℓ : Loc} {r : Term σ} (hr : Λ.At ℓ r) {x y : Nat} (hx : r.HasVar x)
    (hy : r.HasVar y) : x = y := by
  obtain ⟨π, hπ⟩ := hr
  have hx' := hx.underlying
  have hy' := hy.underlying
  rw [hπ] at hx' hy'
  have h := congrArg π.forward (Λ.pattern_hasVar_eq ℓ _ _ hx'.of_rename hy'.of_rename)
  rwa [π.rightInv, π.rightInv] at h

/-- **A ray renamed by a permutation is at the same location.** -/
theorem At.rename {ℓ : Loc} {r : Term σ} (π : VariablePermutation) (hr : Λ.At ℓ r) :
    Λ.At ℓ (Term.rename π.forward r) := by
  obtain ⟨τ, hτ⟩ := hr
  refine ⟨τ.trans π, ?_⟩
  rw [Term.underlying_rename, hτ, Term.rename_comp]
  rfl

/-- **And conversely.** -/
theorem At.of_rename {ℓ : Loc} {r : Term σ} (π : VariablePermutation)
    (hr : Λ.At ℓ (Term.rename π.forward r)) : Λ.At ℓ r := by
  have h := hr.rename π.symm
  rwa [show π.symm.forward = π.backward from rfl, Term.rename_backward_forward] at h

/-! ## Located constellations -/

/-- **A constellation located at `L`**, for a selection `S`: each of its rays with a colour in
`S` is at a location in `L`. The other rays are not linked for `S`, and are not constrained. -/
def LocatedAt (Λ : Locations σ Loc) (L : Loc → Prop) (S : Bool → Nat → Prop)
    (Φ : RawConstellation σ) : Prop :=
  ∀ {i : Nat} (r : IndexedRay Φ i), HasSelectedColour S r.value → ∃ ℓ, L ℓ ∧ Λ.At ℓ r.value

variable {L L' : Loc → Prop} {S : Bool → Nat → Prop}

/-- **Located at `L`, located at any larger set.** -/
theorem LocatedAt.mono {Φ : RawConstellation σ} (hL : ∀ ℓ, L ℓ → L' ℓ)
    (h : Λ.LocatedAt L S Φ) : Λ.LocatedAt L' S Φ := fun r hr =>
  let ⟨ℓ, hℓ, hat⟩ := h r hr
  ⟨ℓ, hL ℓ hℓ, hat⟩

/-- **Being located does not depend on the presentation**: the rays of an equivalent
presentation are rays of the original renamed, with the same colours. -/
theorem LocatedAt.of_presentationEquiv {Φ Φ' : RawConstellation σ} (e : Φ.PresentationEquiv Φ')
    (h : Λ.LocatedAt L S Φ) : Λ.LocatedAt L S Φ' := by
  intro i r hr
  have hv := e.symm.ray_value r
  obtain ⟨ℓ, hℓ, hat⟩ := h (e.symm.ray r)
    (by rw [hv]; exact (hasSelectedColour_rename S _ _).mpr hr)
  rw [hv] at hat
  exact ⟨ℓ, hℓ, hat.of_rename _⟩

/-- **The empty constellation is located anywhere.** -/
theorem locatedAt_empty : Λ.LocatedAt L S (emptyConstellation σ) := fun r _ => by
  have h := r.found
  simp [emptyConstellation] at h

/-- **A union of constellations located at `L` is located at `L`.** -/
theorem LocatedAt.disjointUnion {X Y : RawConstellation σ} (hX : Λ.LocatedAt L S X)
    (hY : Λ.LocatedAt L S Y) : Λ.LocatedAt L S (X.disjointUnion Y) := by
  intro k r hr
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · exact hX (r.relabel (RawConstellation.disjointUnion_of_even X Y hk).symm) hr
  · exact hY (r.relabel (RawConstellation.disjointUnion_of_odd X Y hk).symm) hr

/-! ## Disjoint locations -/

/-- **Constellations located at disjoint sets have no link across**, by (a). -/
theorem LocatedAt.noLinkAcross {L₁ L₂ : Loc → Prop} {X Y : RawConstellation σ}
    (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (hX : Λ.LocatedAt L₁ S X) (hY : Λ.LocatedAt L₂ S Y) :
    X.NoLinkAcross Y S := by
  have key : ∀ {u v : Term σ}, (∃ ℓ, L₁ ℓ ∧ Λ.At ℓ u) → (∃ ℓ, L₂ ℓ ∧ Λ.At ℓ v) →
      ¬ Dual S u v ∧ ¬ Dual S v u := by
    rintro u v ⟨ℓ, h₁, hu⟩ ⟨ℓ', h₂, hv⟩
    have hne : ℓ ≠ ℓ' := fun h => hL ℓ h₁ (by rw [h]; exact h₂)
    exact ⟨not_dual_of_ne hu hv hne, not_dual_of_ne hv hu (Ne.symm hne)⟩
  intro i j r s
  exact ⟨fun hd => (key (hX r hd.1) (hY s hd.2.1)).1 hd,
    fun hd => (key (hX r hd.2.1) (hY s hd.1)).2 hd⟩

/-- **So pre-behaviours located at disjoint sets are disjoint** (`PreBehaviour.Disjoint`, #285's
reading of ES2022 Def 5.14). -/
theorem disjoint_of_locatedAt {L₁ L₂ : Loc → Prop} {A B : PreBehaviour σ}
    (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (hA : ∀ Φ, A Φ → Λ.LocatedAt L₁ S Φ)
    (hB : ∀ Φ, B Φ → Λ.LocatedAt L₂ S Φ) : PreBehaviour.Disjoint S A B :=
  fun Φ Ψ h₁ h₂ => LocatedAt.noLinkAcross hL (hA Φ h₁) (hB Ψ h₂)

/-! ## Renaming links -/

/-- **A located constellation has renaming links**: two rays dual for `S` have colours in `S`, so
they are at locations, at one location by (a), and their colour-erased terms are variants by
(b). -/
theorem LocatedAt.renamingLinked {Φ : RawConstellation σ} (h : Λ.LocatedAt L S Φ) :
    Φ.RenamingLinked S := by
  intro i j s s' hd
  obtain ⟨ℓ, -, hs⟩ := h s hd.1
  obtain ⟨ℓ', -, hs'⟩ := h s' hd.2.1
  rcases Classical.em (ℓ = ℓ') with rfl | hne
  · exact hs.variant hs'
  · exact absurd hd (not_dual_of_ne hs hs' hne)

/-- **And at most one variable in each ray with a colour in `S`**, by (c). -/
theorem LocatedAt.selectedAtMostOneVariable {Φ : RawConstellation σ} (h : Λ.LocatedAt L S Φ) :
    Φ.SelectedAtMostOneVariable S := by
  intro i r hr x y hx hy
  obtain ⟨ℓ, -, hat⟩ := h r hr
  exact hat.hasVar_eq hx hy

/-- **Semantic separation (H1′) for located constellations**, for any two selections `A` and `B`:
if the rays with a colour in `A` and those with a colour in `B` are located, at any locations,
executing for `B` only renames each free ray with a colour in `A`
(`RawConstellation.RenamingLinked.renamesSelected`). -/
theorem LocatedAt.renamesSelected {Φ : RawConstellation σ} {A B : Bool → Nat → Prop}
    (hA : Λ.LocatedAt L A Φ) (hB : Λ.LocatedAt L' B Φ) : Φ.RenamesSelected A B :=
  RawConstellation.RenamingLinked.renamesSelected (LocatedAt.renamingLinked hB)
    (LocatedAt.selectedAtMostOneVariable hA)

end Locations

/-! ## Located universes -/

/-- **A base for located universes**, for a selection `S`: a set of constellations that does
not see presentations, holds the empty constellation, and holds the union of two of its members
with no link across. The normalising constellations are one, on sets of entries and counting
classes (`baseUniverse_normalisingEntries`, `baseUniverse_normalisingClasses`). -/
structure PreBehaviour.BaseUniverse (S : Bool → Nat → Prop) (U : PreBehaviour σ) : Prop where
  /-- It does not see presentations. -/
  congr : ∀ {X Y : RawConstellation σ}, X.PresentationEquiv Y → (U X ↔ U Y)
  /-- It holds the empty constellation. -/
  empty : U (emptyConstellation σ)
  /-- It holds the union of two members with no link across. -/
  disjointUnion : ∀ {X Y : RawConstellation σ}, X.NoLinkAcross Y S → U X → U Y →
    U (X.disjointUnion Y)

/-- **The normalising constellations, on sets of entries, are a base**: ES2022 Lemma 3.14
executes each side of a union with no link across (`normalisingEntries_disjointUnion`). -/
theorem baseUniverse_normalisingEntries
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) (S : Bool → Nat → Prop) :
    PreBehaviour.BaseUniverse S (NormalisingEntries hMGU S) where
  congr e := by
    unfold NormalisingEntries
    rw [rayInjectiveExecutionEntries_presentationEquiv hMGU e]
  empty := normalisingEntries_empty hMGU S
  disjointUnion h hX hY := normalisingEntries_disjointUnion hMGU h hX hY

/-- **And counting classes** (`normalisingClasses_disjointUnion`). -/
theorem baseUniverse_normalisingClasses (S : Bool → Nat → Prop) :
    PreBehaviour.BaseUniverse S (NormalisingClasses (σ := σ) S) where
  congr e := ⟨RawConstellation.FiniteClasses.of_presentationEquiv e,
    RawConstellation.FiniteClasses.of_presentationEquiv e.symm⟩
  empty := normalisingClasses_empty S
  disjointUnion h hX hY := normalisingClasses_disjointUnion h hX hY

namespace Locations

variable {Loc : Type} (Λ : Locations σ Loc) (S : Bool → Nat → Prop)

/-- **The universe `𝒰_L`**: the members of `U` located at `L`. -/
def UniverseAt (U : PreBehaviour σ) (L : Loc → Prop) : PreBehaviour σ :=
  fun Φ => U Φ ∧ Λ.LocatedAt L S Φ

/-- **Its relation `O_L`**: `X ⊎ Y` lies in `𝒰_L`. -/
def OrthogonalAt (U : PreBehaviour σ) (L : Loc → Prop) (X Y : RawConstellation σ) : Prop :=
  Λ.UniverseAt S U L (X.disjointUnion Y)

variable {Λ S} {U : PreBehaviour σ}

/-- **`𝒰_L` grows with `L`.** -/
theorem UniverseAt.mono {L L' : Loc → Prop} (hL : ∀ ℓ, L ℓ → L' ℓ) {Φ : RawConstellation σ}
    (h : Λ.UniverseAt S U L Φ) : Λ.UniverseAt S U L' Φ :=
  ⟨h.1, LocatedAt.mono hL h.2⟩

/-- **`𝒰_L` is the pole of `O_L`** (`PreBehaviour.IsPole`), for a base `U`: it does not see
presentations, holds `∅`, and `O_L X Y` says that `X ⊎ Y` lies in it. So #287's and #288's
results hold relative to it. -/
theorem isPole_universeAt (hU : PreBehaviour.BaseUniverse S U) (L : Loc → Prop) :
    PreBehaviour.IsPole (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) :=
  PreBehaviour.IsPole.of_iff
    (fun e => and_congr (hU.congr e)
      ⟨LocatedAt.of_presentationEquiv e, LocatedAt.of_presentationEquiv e.symm⟩)
    ⟨hU.empty, locatedAt_empty⟩ fun _ _ => Iff.rfl

/-- **`O_L` on constellations located at `L` is `U`'s relation**: `X ⊎ Y` lies in `U`. -/
theorem orthogonalAt_iff {L : Loc → Prop} {X Y : RawConstellation σ} (hX : Λ.LocatedAt L S X)
    (hY : Λ.LocatedAt L S Y) : Λ.OrthogonalAt S U L X Y ↔ U (X.disjointUnion Y) :=
  ⟨And.left, fun h => ⟨h, hX.disjointUnion hY⟩⟩

/-- **So orthogonals relative to `𝒰_L`, of constellations located at `L`, are those of `U`'s
relation.** -/
theorem orthogonalIn_orthogonalAt {L : Loc → Prop} {A : PreBehaviour σ}
    (hA : ∀ Φ, A Φ → Λ.LocatedAt L S Φ) :
    PreBehaviour.orthogonalIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) A =
      PreBehaviour.orthogonalIn (Λ.UniverseAt S U L) (fun X Y => U (X.disjointUnion Y)) A :=
  funext fun _ => propext ⟨fun ⟨hΦ, h⟩ => ⟨hΦ, fun Ψ hΨ => (h Ψ hΨ).1⟩,
    fun ⟨hΦ, h⟩ => ⟨hΦ, fun Ψ hΨ => (orthogonalAt_iff (hA Ψ hΨ) hΦ.2).mpr (h Ψ hΨ)⟩⟩

/-- **And so are the behaviours relative to `𝒰_L`**: their tests lie in `𝒰_L`. -/
theorem isBehaviourIn_orthogonalAt_iff {L : Loc → Prop} {B : PreBehaviour σ} :
    PreBehaviour.IsBehaviourIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) B ↔
      PreBehaviour.IsBehaviourIn (Λ.UniverseAt S U L) (fun X Y => U (X.disjointUnion Y)) B :=
  ⟨fun ⟨T, hT, h⟩ => ⟨T, hT, h.trans (orthogonalIn_orthogonalAt fun Φ hΦ => (hT Φ hΦ).2)⟩,
    fun ⟨T, hT, h⟩ => ⟨T, hT, h.trans (orthogonalIn_orthogonalAt fun Φ hΦ => (hT Φ hΦ).2).symm⟩⟩

/-! ## Disjoint locations -/

/-- **Members of `𝒰_{L₁}` and `𝒰_{L₂}`, for disjoint `L₁` and `L₂`, have their union in
`𝒰_{L₁ ∪ L₂}`**: they have no link across. -/
theorem UniverseAt.disjointUnion (hU : PreBehaviour.BaseUniverse S U) {L₁ L₂ : Loc → Prop}
    (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) {X Y : RawConstellation σ} (hX : Λ.UniverseAt S U L₁ X)
    (hY : Λ.UniverseAt S U L₂ Y) :
    Λ.UniverseAt S U (fun ℓ => L₁ ℓ ∨ L₂ ℓ) (X.disjointUnion Y) :=
  ⟨hU.disjointUnion (LocatedAt.noLinkAcross hL hX.2 hY.2) hX.1 hY.1,
    LocatedAt.disjointUnion (LocatedAt.mono (fun _ => Or.inl) hX.2)
      (LocatedAt.mono (fun _ => Or.inr) hY.2)⟩

/-- **So the pre-tensor of pre-behaviours of `𝒰_{L₁}` and `𝒰_{L₂}`, for disjoint `L₁` and `L₂`,
lies in `𝒰_L`**, for any `L` containing both: the hypothesis that #288's results put on
pre-tensors. -/
theorem pretensor_universeAt (hU : PreBehaviour.BaseUniverse S U) {L₁ L₂ L : Loc → Prop}
    (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ)
    {A B : PreBehaviour σ} (hA : ∀ Φ, A Φ → Λ.UniverseAt S U L₁ Φ)
    (hB : ∀ Φ, B Φ → Λ.UniverseAt S U L₂ Φ) : ∀ Φ, A.pretensor B Φ → Λ.UniverseAt S U L Φ := by
  rintro _ ⟨Φ₁, Φ₂, hΦ₁, hΦ₂, rfl⟩
  exact UniverseAt.mono (fun ℓ h => h.elim (h₁ ℓ) (h₂ ℓ))
    (UniverseAt.disjointUnion hU hL (hA Φ₁ hΦ₁) (hB Φ₂ hΦ₂))

/-! ## Tensors at disjoint locations -/

/-- **The pre-tensor lies in the tensor computed in `𝒰_L`**, for pre-behaviours of `𝒰_{L₁}` and
`𝒰_{L₂}` with `L₁` and `L₂` disjoint and contained in `L`. -/
theorem pretensor_subset_tensorIn_universeAt (hU : PreBehaviour.BaseUniverse S U)
    {L₁ L₂ L : Loc → Prop} (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
    (h₂ : ∀ ℓ, L₂ ℓ → L ℓ) {A B : PreBehaviour σ} (hA : ∀ Φ, A Φ → Λ.UniverseAt S U L₁ Φ)
    (hB : ∀ Φ, B Φ → Λ.UniverseAt S U L₂ Φ) :
    ∀ Φ, A.pretensor B Φ →
      PreBehaviour.tensorIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) A B Φ :=
  PreBehaviour.pretensor_subset_tensorIn (isPole_universeAt hU L).symm
    (pretensor_universeAt hU hL h₁ h₂ hA hB)

/-- **The orthogonal of the tensor is the orthogonal of the pre-tensor**, computed in `𝒰_L`, for
pre-behaviours of `𝒰_{L₁}` and `𝒰_{L₂}` with `L₁` and `L₂` disjoint and contained in `L`: the
tri-orthogonal law (`PreBehaviour.triorthogonalIn`), as the pre-tensor lies in `𝒰_L`. -/
theorem orthogonalIn_tensorIn_universeAt (hU : PreBehaviour.BaseUniverse S U)
    {L₁ L₂ L : Loc → Prop} (hL : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (h₁ : ∀ ℓ, L₁ ℓ → L ℓ)
    (h₂ : ∀ ℓ, L₂ ℓ → L ℓ) {A B : PreBehaviour σ} (hA : ∀ Φ, A Φ → Λ.UniverseAt S U L₁ Φ)
    (hB : ∀ Φ, B Φ → Λ.UniverseAt S U L₂ Φ) :
    PreBehaviour.orthogonalIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L)
        (PreBehaviour.tensorIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) A B) =
      PreBehaviour.orthogonalIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) (A.pretensor B) :=
  PreBehaviour.triorthogonalIn (isPole_universeAt hU L).symm
    (pretensor_universeAt hU hL h₁ h₂ hA hB)

/-- **A behaviour at `L₁` is the part at `L₁` of its bi-orthogonal relative to `𝒰_L`**, for `L`
containing `L₁`: a member of `𝒰_{L₁}` is in that bi-orthogonal exactly when it is in the
behaviour. Each test at `L₁` is a test relative to `𝒰_L`, and on constellations located at `L₁`
the two relations agree. -/
theorem biorthogonalIn_universeAt_iff (hU : PreBehaviour.BaseUniverse S U) {L₁ L : Loc → Prop}
    (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) {A : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviourIn (Λ.UniverseAt S U L₁) (Λ.OrthogonalAt S U L₁) A)
    {Φ : RawConstellation σ} (hΦ : Λ.UniverseAt S U L₁ Φ) :
    PreBehaviour.orthogonalIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L)
        (PreBehaviour.orthogonalIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) A) Φ ↔ A Φ := by
  constructor
  · intro h
    rw [(PreBehaviour.isBehaviourIn_iff (isPole_universeAt hU L₁).symm A).mp hA]
    refine ⟨hΦ, fun χ hχ => ⟨(h.2 χ ⟨UniverseAt.mono h₁ hχ.1,
      fun a ha => UniverseAt.mono h₁ (hχ.2 a ha)⟩).1, LocatedAt.disjointUnion hχ.1.2 hΦ.2⟩⟩
  · exact fun h => PreBehaviour.subset_biorthogonalIn (isPole_universeAt hU L).symm
      (fun _ hΨ => UniverseAt.mono h₁ (PreBehaviour.lemma6_6_in hA hΨ)) Φ h

/-- **ES2022 Prop 5.17(2) for behaviours at disjoint locations: the tensor is associative**,
computed in `𝒰_L`, for behaviours at `L₁`, `L₂` and `L₃` (relative to `𝒰_{L₁}`, `𝒰_{L₂}` and
`𝒰_{L₃}`), contained in `L`, with `L₁`, `L₂` and `L₂`, `L₃` disjoint. #288's
`PreBehaviour.IsPole.tensorIn_assoc` takes behaviours relative to the universe of the tensor;
here its steps are used directly, which ask only that the members lie in `𝒰_L`, which the
inclusions give, and that `∅` be a member, which it is of every behaviour at a location set. The
inner closures move out, and the pre-tensors agree up to presentation. -/
theorem tensorIn_assoc_universeAt (hU : PreBehaviour.BaseUniverse S U)
    {L₁ L₂ L₃ L : Loc → Prop} (h₁₂ : ∀ ℓ, L₁ ℓ → ¬ L₂ ℓ) (h₂₃ : ∀ ℓ, L₂ ℓ → ¬ L₃ ℓ)
    (h₁ : ∀ ℓ, L₁ ℓ → L ℓ) (h₂ : ∀ ℓ, L₂ ℓ → L ℓ) (h₃ : ∀ ℓ, L₃ ℓ → L ℓ) {A B C : PreBehaviour σ}
    (hA : PreBehaviour.IsBehaviourIn (Λ.UniverseAt S U L₁) (Λ.OrthogonalAt S U L₁) A)
    (hB : PreBehaviour.IsBehaviourIn (Λ.UniverseAt S U L₂) (Λ.OrthogonalAt S U L₂) B)
    (hC : PreBehaviour.IsBehaviourIn (Λ.UniverseAt S U L₃) (Λ.OrthogonalAt S U L₃) C) :
    PreBehaviour.tensorIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) A
        (PreBehaviour.tensorIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) B C) =
      PreBehaviour.tensorIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L)
        (PreBehaviour.tensorIn (Λ.UniverseAt S U L) (Λ.OrthogonalAt S U L) A B) C := by
  have hP := isPole_universeAt (Λ := Λ) hU L
  have e₁ := PreBehaviour.empty_mem_of_isBehaviourIn
    (isPole_universeAt (Λ := Λ) hU L₁).hasEmptyTest hA
  have e₂ := PreBehaviour.empty_mem_of_isBehaviourIn
    (isPole_universeAt (Λ := Λ) hU L₂).hasEmptyTest hB
  have e₃ := PreBehaviour.empty_mem_of_isBehaviourIn
    (isPole_universeAt (Λ := Λ) hU L₃).hasEmptyTest hC
  unfold PreBehaviour.tensorIn
  rw [hP.orthogonalIn_pretensor_biorthogonalIn
      (pretensor_universeAt hU h₂₃ h₂ h₃ (fun _ h => PreBehaviour.lemma6_6_in hB h)
        fun _ h => PreBehaviour.lemma6_6_in hC h)
      ⟨_, ⟨_, _, e₂, e₃, rfl⟩, ⟨RawConstellation.disjointUnion_empty_right _⟩⟩,
    hP.orthogonalIn_biorthogonalIn_pretensor
      (pretensor_universeAt hU h₁₂ h₁ h₂ (fun _ h => PreBehaviour.lemma6_6_in hA h)
        fun _ h => PreBehaviour.lemma6_6_in hB h)
      ⟨_, ⟨_, _, e₁, e₂, rfl⟩, ⟨RawConstellation.disjointUnion_empty_right _⟩⟩,
    PreBehaviour.orthogonalIn_pretensor_assoc hP.presentationInvariant]

/-! ## `⊥^fin` relative to the located normalising constellations -/

section Normalising

variable (Λ) (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
  (S : Bool → Nat → Prop)

/-- **The located universe `𝒰_L` on sets of entries**: the normalising constellations
(`NormalisingEntries`, under `hMGU`) located at `L`. -/
abbrev NormalisingEntriesAt (L : Loc → Prop) : PreBehaviour σ :=
  Λ.UniverseAt S (NormalisingEntries hMGU S) L

/-- **Its relation `O_L`**: `X ⊎ Y` normalises, on sets of entries, and is located at `L`. -/
abbrev OrthogonalFinAt (L : Loc → Prop) : RawConstellation σ → RawConstellation σ → Prop :=
  Λ.OrthogonalAt S (NormalisingEntries hMGU S) L

/-- **The located universe `𝒰_L` counting classes**: the constellations with finitely many
correct saturated classes (`NormalisingClasses`) located at `L`. -/
abbrev NormalisingClassesAt (L : Loc → Prop) : PreBehaviour σ :=
  Λ.UniverseAt S (NormalisingClasses S) L

/-- **Its relation**: `X ⊎ Y` has finitely many classes and is located at `L`. -/
abbrev OrthogonalFinClassesAt (L : Loc → Prop) : RawConstellation σ → RawConstellation σ → Prop :=
  Λ.OrthogonalAt S (NormalisingClasses S) L

/-- **`𝒰_L` is the pole of `O_L`, on sets of entries.** -/
theorem isPole_normalisingEntriesAt (L : Loc → Prop) :
    PreBehaviour.IsPole (Λ.NormalisingEntriesAt hMGU S L) (Λ.OrthogonalFinAt hMGU S L) :=
  isPole_universeAt (baseUniverse_normalisingEntries hMGU S) L

/-- **And counting classes.** -/
theorem isPole_normalisingClassesAt (L : Loc → Prop) :
    PreBehaviour.IsPole (Λ.NormalisingClassesAt S L) (Λ.OrthogonalFinClassesAt S L) :=
  isPole_universeAt (baseUniverse_normalisingClasses S) L

variable {Λ hMGU S}

/-- **`O_L` on members of `𝒰_L` is `⊥^fin`, on sets of entries** (ES2022 Def 5.1, with Def 2.27's
execution as a set). -/
theorem orthogonalFinAt_iff {L : Loc → Prop} {X Y : RawConstellation σ}
    (hX : Λ.NormalisingEntriesAt hMGU S L X) (hY : Λ.NormalisingEntriesAt hMGU S L Y) :
    Λ.OrthogonalFinAt hMGU S L X Y ↔ OrthogonalFin hMGU S X Y :=
  orthogonalAt_iff hX.2 hY.2

/-- **And counting classes** (thesis §69.4's reading). -/
theorem orthogonalFinClassesAt_iff {L : Loc → Prop} {X Y : RawConstellation σ}
    (hX : Λ.NormalisingClassesAt S L X) (hY : Λ.NormalisingClassesAt S L Y) :
    Λ.OrthogonalFinClassesAt S L X Y ↔ OrthogonalFinClasses S X Y :=
  orthogonalAt_iff hX.2 hY.2

/-- **So the behaviours relative to `𝒰_L` for `O_L` are those for `⊥^fin`**, on sets of
entries. -/
theorem isBehaviourIn_orthogonalFinAt_iff {L : Loc → Prop} {B : PreBehaviour σ} :
    PreBehaviour.IsBehaviourIn (Λ.NormalisingEntriesAt hMGU S L) (Λ.OrthogonalFinAt hMGU S L) B ↔
      PreBehaviour.IsBehaviourIn (Λ.NormalisingEntriesAt hMGU S L) (OrthogonalFin hMGU S) B :=
  isBehaviourIn_orthogonalAt_iff

end Normalising

end Locations

end TranscendentalSyntax.SourceStellar
