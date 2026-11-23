import TranscendentalSyntax.DependencyCycles
import TranscendentalSyntax.ExecutionRecolouring
import TranscendentalSyntax.LocatedBehaviours
import TranscendentalSyntax.PartialExecutionTrees

/-!
# Linear located universes for behaviours, and execution invariance for located pairs

Step 3b-ii of #58's plan for C3. This is a further restriction (#58's evidence label 6) of #290's
located universes, which are themselves a reading of ES2022 §6, not printed in the sources: each ray
has at most one partner, and there are finitely many classes. By hand, this is the shape of
geometry-of-interaction models of MLL, with `⊥^fin` as acyclicity, within the fragment where a
union is itself located and has at most one partner per ray: the links are a partial involution on
the rays. That comparison is motivation, not a theorem.

- **At most one partner** (`RawConstellation.AtMostOnePartner`): a ray is dual to at most one ray,
  as one occurrence and one position. It is a restriction stronger than ES2022 Def 3.9's
  monovalence, which is phrased by ambivalence in the ray-linking graph, and than thesis §62.9's
  determinism: a reading of them on ray occurrences, not those definitions. #202's unique partners give it
  (`RawConstellation.UniquePartners.atMostOnePartner`). It does not depend on the presentation
  (`RawConstellation.AtMostOnePartner.of_presentationEquiv`), nor on the selection among those giving
  the same links (`RawConstellation.AtMostOnePartner.of_sameLinks`), and unions with no link across
  keep it (`RawConstellation.AtMostOnePartner.disjointUnion`).
- **From at most one partner to unique partners.** Colour-erasing the rays with no partner
  (`RawConstellation.eraseUnlinked`) changes no link, as such a ray could not be linked
  (`RawConstellation.linkCorrespondence_eraseUnlinked`, a link-for-link correspondence of #205), and
  leaves unique partners (`RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked`). So,
  under bounded support and renaming links, #202 and #238 extend to at most one partner: every star
  lies in a correct saturated class (H2, `RawConstellation.AtMostOnePartner.normalising`), and
  finitely many classes amount to an acyclic dependency graph
  (`RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`).
- **The universes.** The linear constellations (`LinearConstellations`) have finite support, at most
  one partner for each ray and finitely many classes (thesis §69.4's reading of `|Ex| < ∞`). They
  are a base for #290's universes (`baseUniverse_linearConstellations`), and two selections giving
  a constellation the same links make it linear together (`linearConstellations_of_sameLinks`).
  So the members located at
  `L`, `𝒰_L` (`Locations.LinearAt`), are the pole of `O_L` (`Locations.OrthogonalLinearAt`,
  `Locations.isPole_linearAt`), and #287's and #288's results hold relative to them. On members,
  `O_L X Y` says that `X ⊎ Y` is located, is linear and has finitely many classes
  (`Locations.orthogonalLinearAt_iff`), or that it is linear and acyclic
  (`Locations.orthogonalLinearAt_iff_dependencyAcyclic`). On sets of entries `⊥^fin` would be
  weaker: a cycle with no free ray has the one entry `[]` (`CyclicCoversExamples.loop_singleEntry`).
- **Trees and H2 for a member**, for any selection `B` within `S`: no closed walk that does not go
  back (`Locations.LinearAt.dependencyAcyclic`), so every component is a tree
  (`Locations.LinearAt.treeComponent`), and every star lies in a correct saturated class
  (`Locations.LinearAt.normalising`).
- **Colours by location.** The library's staged execution selects by colour names. The location of
  an objective ray determines its colour name, because `Term.underlying` keeps that name as a head
  symbol (`Locations.At.colourName_eq`). Colour separation (`Locations.ColourSeparated`) is the
  converse, that a colour name determines the location. It is an assumption on the system of
  locations. ES2022's translation is not colour-separated as printed: the colour `t` is at every
  address of its vehicle. Relating the two through a recolouring (#205, #215), as Lemma 4.18's proof
  colours by cut, is not done here. Colour separation is sufficient, and it is not shown to be
  necessary.
- **The split, for a colour-separated linear pair** (`Locations.LinearPair`, which does not ask for
  finitely many classes; a pair in `𝒰_L` is one, `Locations.LinearPair.of_linearAt`). Let `B`
  (`RawConstellation.innerColours`) select the colours of `P`'s links, and `A`
  (`RawConstellation.outerColours`) the other colours of `S`. Then:
  - `P`'s links are exactly its links for `B` (`RawConstellation.Objective.sameLinks_innerColours`);
  - `R` has no ray for `B` (`Locations.LinearPair.noSelectedRay`): such a ray would be dual to one
    of the two rays of a link inside `P` (`Locations.ColourSeparated.dual_or_dual`), which would
    then have two partners. So a location is linked inside `P` or linked to `R`, never both
    (`Locations.LinearPair.not_inside_and_across`);
  - `P ⊎ R` has unique partners for `B` (`Locations.LinearPair.uniquePartners`), and #290 gives H1′
    (`Locations.LinearPair.renamesSelected`).
- **Execution invariance, with one selection on both sides**, for a colour-separated linear pair:
  - **on sets of entries**, `Ex_S(Ex_S(P) ⊎ R)` and `Ex_S(P ⊎ R)` have the same entries
    (`Locations.LinearPair.entries_eq`, through #195), with no hypothesis on classes;
  - **counting classes**, when `P ⊎ R` has finitely many, so lies in `𝒰_L`, they are equivalent
    presentations, multiplicities included (`Locations.LinearPair.execution_presentationEquivalent`,
    through #220's `rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees`);
  - **for the relation**, `R` sees `P` and `Ex_S(P)` alike (#288's `SeesExecution`) for `⊥^fin`, on
    sets of entries (`Locations.LinearPair.seesExecution_orthogonalFin`) and counting classes
    (`Locations.LinearPair.seesExecution_orthogonalFinClasses`).

**What this does not say.** It is not an instance of ES2022 Lemma 5.2, nor a repair of its premise.
By hand, a located axiom-shaped star's variable is reached from both sides of a pair, so such a pair
does not meet the premise as Def 3.15 prints it (`LinearLocatedExamples.shared_variable`,
`Calibration`, as a reading, since Def 3.15 is not formalised). Linearity is a separate sufficient
condition, and a further restriction. It says nothing of pairs outside it: #58's stuck star
`[−c, +c, +c, +e]` has a ray with two partners
(`LinearLocatedExamples.not_atMostOnePartner_of_starK`), though, by hand, its pair is located and
its links split. Nor does it say that this is ES2022's semantics, that the universe is the only
workable one, or that a non-trivial located basis exists.

Scope: the library's ray-injective execution, on objective constellations, selections closed under
`op`, entries under `hMGU`. `SeesExecution` is proved for `⊥^fin`, not for `O_L`, which would need
execution to stay in the universe. Not treated:
- freezing, that execution stays in the universe, and the bridge from proof-structure addresses to
  `Locations` (step 3c), and so whether MLL's tests and vehicles lie in these universes (they have
  unique partners, `ProofStructure.test_vehicle_uniquePartners`, and, by hand, they are not
  colour-separated as printed);
- the interpretation of formulas (Defs 6.1–6.2) and Thm 6.7 (step 4);
- `⊥^1` and `⊥^R`.

`LinearLocatedExamples` (`Calibration`) checks a non-trivial instance, with an inner and an outer
link.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## At most one partner -/

section Partners

variable {Φ Φ' X Y : RawConstellation σ} {S B : Bool → Nat → Prop}

/-- **At most one partner for `S`**: a ray of `Φ` is dual for `S` to at most one ray of `Φ`, as one
occurrence and one position. Duality is symmetric (`Dual.symm`), so this holds in either order. It
is #202's `RawConstellation.UniquePartners` without asking that a partner exist: thesis §62.9's
determinism, no ray of degree above one (§49.14), and ES2022 Def 3.9's monovalence, read on ray
occurrences: a stronger restriction, not those definitions. -/
def RawConstellation.AtMostOnePartner (Φ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∀ {i j j' : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j) (s' : IndexedRay Φ j'),
    Dual S r.value s.value → Dual S r.value s'.value → j = j' ∧ s.index.val = s'.index.val

/-- **Unique partners are at most one partner.** -/
theorem RawConstellation.UniquePartners.atMostOnePartner (h : Φ.UniquePartners B) :
    Φ.AtMostOnePartner B := by
  intro i j j' r s s' hs hs'
  have e₁ := h.key_eq r hs.1 s hs
  have e₂ := h.key_eq r hs.1 s' hs'
  exact ⟨congrArg Prod.fst (e₁.trans e₂.symm), congrArg Prod.snd (e₁.trans e₂.symm)⟩

/-- **A smaller selection has fewer links, so at most one partner too.** -/
theorem RawConstellation.AtMostOnePartner.mono (hB : ∀ p f, B p f → S p f)
    (h : Φ.AtMostOnePartner S) : Φ.AtMostOnePartner B :=
  fun r s s' hs hs' => h r s s' (Dual.mono hB hs) (Dual.mono hB hs')

/-- **It does not depend on the presentation**: the rays of an equivalent presentation are the
original rays renamed, star by star, at corresponding occurrences and positions. -/
theorem RawConstellation.AtMostOnePartner.of_presentationEquiv (e : Φ.PresentationEquiv Φ')
    (h : Φ.AtMostOnePartner S) : Φ'.AtMostOnePartner S := by
  intro i j j' r s s' hs hs'
  have dual : ∀ {a : Nat} (t : IndexedRay Φ' a), Dual S r.value t.value →
      Dual S (e.symm.ray r).value (e.symm.ray t).value := fun t ht => by
    rw [e.symm.ray_value, e.symm.ray_value]
    exact dual_rename S _ _ _ _ ht
  obtain ⟨h₁, h₂⟩ := h _ _ _ (dual s hs) (dual s' hs')
  have hj : j = j' := (e.symm.rayEnd_index_eq_iff ⟨j, s⟩ ⟨j', s'⟩).mp h₁
  exact ⟨hj, (e.symm.rayEnd_position_eq_iff ⟨j, s⟩ ⟨j', s'⟩ hj).mp h₂⟩

/-- **Nor on the selection, among those giving the same links.** -/
theorem RawConstellation.AtMostOnePartner.of_sameLinks {S' : Bool → Nat → Prop}
    (h : Φ.SameLinks S S') (hs : Φ.AtMostOnePartner S) : Φ.AtMostOnePartner S' :=
  fun r s s' hd hd' => hs r s s' ((h r s).mpr hd) ((h r s').mpr hd')

/-- **The empty constellation has at most one partner**: it has no ray. -/
theorem RawConstellation.atMostOnePartner_empty :
    (emptyConstellation σ).AtMostOnePartner S := fun r _ _ _ _ => by
  have h := r.found
  simp [emptyConstellation] at h

/-- **A union with no link across keeps it**: a ray's partners are on its side. -/
theorem RawConstellation.AtMostOnePartner.disjointUnion (h : X.NoLinkAcross Y S)
    (hX : X.AtMostOnePartner S) (hY : Y.AtMostOnePartner S) :
    (X.disjointUnion Y).AtMostOnePartner S := by
  intro k a b r s s' hs hs'
  have e₁ := RawConstellation.NoLinkAcross.parity h ⟨_, _, r, s, hs⟩
  have e₂ := RawConstellation.NoLinkAcross.parity h ⟨_, _, r, s', hs'⟩
  change k % 2 = a % 2 at e₁
  change k % 2 = b % 2 at e₂
  rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · obtain ⟨h₁, h₂⟩ := hX (r.relabel (RawConstellation.disjointUnion_of_even X Y hk).symm)
      (s.relabel (RawConstellation.disjointUnion_of_even X Y (e₁.symm.trans hk)).symm)
      (s'.relabel (RawConstellation.disjointUnion_of_even X Y (e₂.symm.trans hk)).symm) hs hs'
    exact ⟨by omega, h₂⟩
  · obtain ⟨h₁, h₂⟩ := hY (r.relabel (RawConstellation.disjointUnion_of_odd X Y hk).symm)
      (s.relabel (RawConstellation.disjointUnion_of_odd X Y (e₁.symm.trans hk)).symm)
      (s'.relabel (RawConstellation.disjointUnion_of_odd X Y (e₂.symm.trans hk)).symm) hs hs'
    exact ⟨by omega, h₂⟩

end Partners

/-! ## From at most one partner to unique partners -/

section Erasure

variable {Φ : RawConstellation σ} {B : Bool → Nat → Prop}

open Classical in
/-- A term, colour-erased unless it is dual for `B` to a ray of `Φ`. -/
noncomputable def RawConstellation.eraseIfUnlinked (Φ : RawConstellation σ)
    (B : Bool → Nat → Prop) (t : Term σ) : Term σ :=
  if ∃ (j : Nat) (s : IndexedRay Φ j), Dual B t s.value then t else Term.underlying t

/-- **`Φ` with the rays that have no partner for `B` colour-erased.** The rays with a partner stay
as they are, and the others could not be linked anyway. -/
noncomputable def RawConstellation.eraseUnlinked (Φ : RawConstellation σ) (B : Bool → Nat → Prop) :
    RawConstellation σ :=
  fun i => (Φ i).map fun s => ⟨s.1, fun k => Φ.eraseIfUnlinked B (s.2 k)⟩

/-- A ray with a partner stays. -/
theorem RawConstellation.eraseIfUnlinked_of_dual {t : Term σ} {j : Nat} {s : IndexedRay Φ j}
    (h : Dual B t s.value) : Φ.eraseIfUnlinked B t = t :=
  ite_eq_left ⟨j, s, h⟩

/-- Colour erasure sees no difference. -/
theorem RawConstellation.underlying_eraseIfUnlinked (t : Term σ) :
    Term.underlying (Φ.eraseIfUnlinked B t) = Term.underlying t := by
  unfold RawConstellation.eraseIfUnlinked
  split
  · rfl
  · exact (PlainTerm.underlying_is_plain t).underlying_eq

/-- A ray that keeps a colour of `B` has a partner, and it is the original. -/
theorem RawConstellation.exists_dual_of_eraseIfUnlinked {t : Term σ}
    (h : HasSelectedColour B (Φ.eraseIfUnlinked B t)) :
    Φ.eraseIfUnlinked B t = t ∧ ∃ (j : Nat) (s : IndexedRay Φ j), Dual B t s.value := by
  unfold RawConstellation.eraseIfUnlinked at h ⊢
  split at h
  · rename_i hd
    exact ⟨ite_eq_left hd, hd⟩
  · exact (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain t) h).elim

/-- The ray of `Φ.eraseUnlinked B` at the position of a ray of `Φ` is that ray, erased if it has no
partner. -/
theorem RawConstellation.eraseUnlinked_value {i : Nat} (r : IndexedRay Φ i)
    (r' : IndexedRay (Φ.eraseUnlinked B) i) (h : r.index.val = r'.index.val) :
    r'.value = Φ.eraseIfUnlinked B r.value := by
  obtain ⟨n, star, hr, k⟩ := r
  obtain ⟨n', star', hr', k'⟩ := r'
  have hs : (⟨n', star'⟩ : RawStar σ) = ⟨n, fun k => Φ.eraseIfUnlinked B (star k)⟩ := by
    refine Option.some.inj (hr'.symm.trans ?_)
    show (Φ i).map _ = _
    rw [hr]
    rfl
  cases hs
  have hk : k = k' := Fin.ext h
  subst hk
  rfl

/-- **`Φ` and `Φ.eraseUnlinked B` correspond link for link** (`RawConstellation.LinkCorrespondence`,
#205): a link joins two rays with a partner, which stay, and no erased ray has a colour of `B`. So
their correct saturated classes correspond (`RayInjectiveCorrectSaturatedDiagram.acrossBijection`).
It is not a recolouring: an erased ray, free in a class, changes the class's entry. -/
theorem RawConstellation.linkCorrespondence_eraseUnlinked :
    Φ.LinkCorrespondence (Φ.eraseUnlinked B) B B where
  shape i := by
    unfold RawConstellation.eraseUnlinked
    cases Φ i <;> rfl
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.eraseUnlinked_value r r' hr, RawConstellation.eraseUnlinked_value s s' hs]
    constructor
    · intro hd
      rw [RawConstellation.eraseIfUnlinked_of_dual hd,
        RawConstellation.eraseIfUnlinked_of_dual hd.symm]
      exact hd
    · intro hd
      rw [(RawConstellation.exists_dual_of_eraseIfUnlinked hd.1).1,
        (RawConstellation.exists_dual_of_eraseIfUnlinked hd.2.1).1] at hd
      exact hd
  solutions r s r' s' hr hs _ := SameLinkSolutions.of_underlying
    (by rw [RawConstellation.eraseUnlinked_value r r' hr,
      RawConstellation.underlying_eraseIfUnlinked])
    (by rw [RawConstellation.eraseUnlinked_value s s' hs,
      RawConstellation.underlying_eraseIfUnlinked])

/-- **With at most one partner, the rays left with a colour of `B` have exactly one**: #202's
condition holds for `Φ.eraseUnlinked B`. -/
theorem RawConstellation.AtMostOnePartner.uniquePartners_eraseUnlinked
    (h : Φ.AtMostOnePartner B) : (Φ.eraseUnlinked B).UniquePartners B := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i r' hr'
  let r : IndexedRay Φ i := r'.across hc.symm.shape
  rw [RawConstellation.eraseUnlinked_value r r' rfl] at hr'
  obtain ⟨-, j, s, hd⟩ := RawConstellation.exists_dual_of_eraseIfUnlinked hr'
  refine ⟨j, s.across hc.shape, (hc.dual_iff r s r' _ rfl rfl).mp hd, fun j' s' hd' => ?_⟩
  have hd'' := (hc.dual_iff r (s'.across hc.symm.shape) r' s' rfl rfl).mpr hd'
  exact h r _ _ hd'' hd

/-- **Renaming links pass to `Φ.eraseUnlinked B`**: colour erasure sees no difference. -/
theorem RawConstellation.RenamingLinked.eraseUnlinked (h : Φ.RenamingLinked B) :
    (Φ.eraseUnlinked B).RenamingLinked B := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  intro i j s s' hd
  have hs := RawConstellation.eraseUnlinked_value (s.across hc.symm.shape) s rfl
  have hs' := RawConstellation.eraseUnlinked_value (s'.across hc.symm.shape) s' rfl
  obtain ⟨π, hπ⟩ := h (s.across hc.symm.shape) (s'.across hc.symm.shape)
    ((hc.dual_iff _ _ s s' rfl rfl).mpr hd)
  refine ⟨π, ?_⟩
  rw [hs, hs', RawConstellation.underlying_eraseIfUnlinked,
    RawConstellation.underlying_eraseIfUnlinked]
  exact hπ

/-- **Bounded support passes to `Φ.eraseUnlinked B`.** -/
theorem RawConstellation.SupportBelow.eraseUnlinked {N : Nat} (h : Φ.SupportBelow N) :
    (Φ.eraseUnlinked B).SupportBelow N := fun i hi => h i (by
  unfold RawConstellation.eraseUnlinked at hi
  cases hΦ : Φ i with
  | none => rw [hΦ] at hi; cases hi
  | some _ => rfl)

end Erasure

/-! ## Acyclicity and normalisation with at most one partner -/

section AtMostOne

variable {Φ Φ' : RawConstellation σ} {S B S' : Bool → Nat → Prop} {N : Nat}

/-- **Acyclicity is reflected by a link-for-link correspondence**: a closed walk in `Φ` is one in
`Φ'`, through the same stars by the same positions, as in `SequentTestClasses`, which this module
does not import. -/
private theorem dependencyAcyclic_of_correspondence (h : Φ.LinkCorrespondence Φ' S S')
    (hacyc : DependencyAcyclic Φ' S') : DependencyAcyclic Φ S := by
  let m : DependencyDart Φ S → DependencyDart Φ' S' := fun t => ⟨t.link.across h, t.reverse⟩
  intro t l hw
  refine hacyc (m t) (m l) ?_
  induction hw with
  | single => exact .single _
  | @cons t u _ chain forward _ ih =>
      exact DependencyWalk.cons (t := m t) (u := m u) chain forward ih

/-- **A link-for-link correspondence keeps normalisation**: a class at a star moves across, with a
representative of the same graph and vertex labels. -/
private theorem normalising_of_correspondence (h : Φ.LinkCorrespondence Φ' S S')
    (hnorm : Φ.Normalising S) : Φ'.Normalising S' := by
  intro o
  have ho : (Φ o.val).isSome := RawConstellation.occurs_of_shape h.symm.shape o.property
  obtain ⟨d, δ, hδ, v, hv⟩ := hnorm ⟨o.val, ho⟩
  obtain ⟨i⟩ := Quotient.exact (hδ.trans d.onRaw_class.symm)
  refine ⟨d.across h, presentedDiagramOver (d.onRaw.across h), rfl, i.vertex.forward v, ?_⟩
  have hl : δ.diagram.presentation.map.vertex v =
      d.onRaw.presentation.map.vertex (i.vertex.forward v) := i.starLabel v
  exact hl.symm.trans hv

/-- **`⊥^fin` as acyclicity, with at most one partner**: under bounded support and renaming links,
`Φ` has finitely many correct saturated classes for `B` exactly when `D[Φ; B]` is acyclic. This is
#238's `RawConstellation.finiteClasses_iff_dependencyAcyclic`, ES2022 Cor 4.32's first point
counting classes, for rays that may have no partner: the rays with none cannot be linked, and
colour-erasing them changes no class. -/
theorem RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic
    (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B) (hlink : Φ.RenamingLinked B) :
    Φ.FiniteClasses B ↔ DependencyAcyclic Φ B := by
  have hc := RawConstellation.linkCorrespondence_eraseUnlinked (Φ := Φ) (B := B)
  have key := RawConstellation.finiteClasses_iff_dependencyAcyclic hN.eraseUnlinked
    hone.uniquePartners_eraseUnlinked hlink.eraseUnlinked
  have transfer : ∀ {Ψ Ψ' : RawConstellation σ}, Ψ.LinkCorrespondence Ψ' B B →
      Ψ.FiniteClasses B → Ψ'.FiniteClasses B := fun h ⟨L, hL⟩ =>
    ⟨L.map (RayInjectiveCorrectSaturatedDiagram.acrossBijection h).forward, fun d => by
      rw [← (RayInjectiveCorrectSaturatedDiagram.acrossBijection h).rightInv d]
      exact List.mem_map_of_mem (hL _)⟩
  exact ⟨fun hf => dependencyAcyclic_of_correspondence hc (key.mp (transfer hc hf)),
    fun ha => transfer hc.symm (key.mpr (dependencyAcyclic_of_correspondence hc.symm ha))⟩

/-- **Normalisation (H2) from at most one partner**: under bounded support and renaming links,
every star of `Φ` lies in a correct saturated class for `B`, with no assumption on cycles. This is
#202's `RawConstellation.UniquePartners.normalising` for rays that may have no partner: such a ray
stays free, and saturation asks no more of it. -/
theorem RawConstellation.AtMostOnePartner.normalising (hN : Φ.SupportBelow N)
    (hone : Φ.AtMostOnePartner B) (hlink : Φ.RenamingLinked B) : Φ.Normalising B :=
  normalising_of_correspondence RawConstellation.linkCorrespondence_eraseUnlinked.symm
    (RawConstellation.UniquePartners.normalising hN.eraseUnlinked hone.uniquePartners_eraseUnlinked
      hlink.eraseUnlinked)

/-- **Acyclicity passes to a smaller selection**: a walk along its links is a walk along links of
the larger, through the same stars by the same positions. -/
theorem DependencyAcyclic.mono (hB : ∀ p f, B p f → S p f) (h : DependencyAcyclic Φ S) :
    DependencyAcyclic Φ B := by
  let m : DependencyDart Φ B → DependencyDart Φ S := fun t =>
    ⟨⟨t.link.source, t.link.target, t.link.left, t.link.right, Dual.mono hB t.link.dual⟩, t.reverse⟩
  intro t l hw
  refine h (m t) (m l) ?_
  induction hw with
  | single => exact .single _
  | @cons t u _ chain forward _ ih =>
      exact DependencyWalk.cons (t := m t) (u := m u) chain forward ih

end AtMostOne

/-! ## The linear base universe -/

section Base

variable {Φ Φ' X Y : RawConstellation σ} {S : Bool → Nat → Prop}

/-- A bound for finitely many numbers. -/
private theorem exists_bound (f : Nat → Nat) (N : Nat) : ∃ M, ∀ i, i < N → f i < M := by
  induction N with
  | zero => exact ⟨0, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ n ih =>
      obtain ⟨M, hM⟩ := ih
      refine ⟨max M (f n + 1), fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · have := hM i h
        omega
      · omega

/-- **Finite support does not depend on the presentation**: the occurrences correspond, and those
of `Φ` are finitely many. The bound changes with the numbering of the occurrences. -/
theorem RawConstellation.SupportBelow.exists_of_presentationEquiv {N : Nat}
    (e : Φ.PresentationEquiv Φ') (h : Φ.SupportBelow N) : ∃ N', Φ'.SupportBelow N' := by
  classical
  obtain ⟨M, hM⟩ := exists_bound
    (fun i => if hi : (Φ i).isSome then (e.occurrence.forward ⟨i, hi⟩).val else 0) N
  refine ⟨M, fun i hi => ?_⟩
  let o := e.occurrence.backward ⟨i, hi⟩
  have hb := hM o.val (h o.val o.property)
  rw [dite_eq_left o.property] at hb
  rwa [show e.occurrence.forward ⟨o.val, o.property⟩ = ⟨i, hi⟩ from e.occurrence.rightInv _] at hb

/-- **A union of constellations with bounded support has bounded support**, as in
`ProofStructureTestClasses`, which this module does not import. -/
private theorem RawConstellation.SupportBelow.disjointUnion {N N' : Nat} (hX : X.SupportBelow N)
    (hY : Y.SupportBelow N') : (X.disjointUnion Y).SupportBelow (2 * (N + N')) := by
  intro k hk
  rcases Nat.mod_two_eq_zero_or_one k with h | h
  · rw [RawConstellation.disjointUnion_of_even X Y h] at hk
    have := hX _ hk
    omega
  · rw [RawConstellation.disjointUnion_of_odd X Y h] at hk
    have := hY _ hk
    omega

/-- **The linear constellations**, for `S`: finite support, at most one partner for each ray, and
finitely many correct saturated classes (thesis §69.4's reading of `|Ex| < ∞`). -/
def LinearConstellations (S : Bool → Nat → Prop) : PreBehaviour σ :=
  fun Φ => (∃ N, Φ.SupportBelow N) ∧ Φ.AtMostOnePartner S ∧ Φ.FiniteClasses S

/-- **The linear constellations are a base for located universes**
(`PreBehaviour.BaseUniverse`). -/
theorem baseUniverse_linearConstellations (S : Bool → Nat → Prop) :
    PreBehaviour.BaseUniverse S (LinearConstellations (σ := σ) S) where
  congr e :=
    ⟨fun ⟨⟨_, hN⟩, hone, hf⟩ => ⟨hN.exists_of_presentationEquiv e, hone.of_presentationEquiv e,
        hf.of_presentationEquiv e⟩,
      fun ⟨⟨_, hN⟩, hone, hf⟩ => ⟨hN.exists_of_presentationEquiv e.symm,
        hone.of_presentationEquiv e.symm, hf.of_presentationEquiv e.symm⟩⟩
  empty := ⟨⟨0, fun i hi => by simp [emptyConstellation] at hi⟩,
    RawConstellation.atMostOnePartner_empty, normalisingClasses_empty S⟩
  disjointUnion h hX hY :=
    have ⟨⟨_, hN⟩, hone, hf⟩ := hX
    have ⟨⟨_, hN'⟩, hone', hf'⟩ := hY
    ⟨⟨_, hN.disjointUnion hN'⟩, hone.disjointUnion h hone',
      normalisingClasses_disjointUnion h hf hf'⟩

/-- **Linear for every selection with the same links**: the support does not depend on the
selection, and the partners and the classes correspond. -/
theorem linearConstellations_of_sameLinks {S S' : Bool → Nat → Prop} (h : Φ.SameLinks S S')
    (hs : LinearConstellations S Φ) : LinearConstellations S' Φ :=
  have ⟨hN, hone, hf⟩ := hs
  ⟨hN, hone.of_sameLinks h, hf.of_sameLinks h⟩

end Base

/-! ## The linear located universes -/

namespace Locations

variable {Loc : Type} (Λ : Locations σ Loc) (S : Bool → Nat → Prop)

/-- **The linear located universe `𝒰_L`**: the linear constellations located at `L`. -/
abbrev LinearAt (L : Loc → Prop) : PreBehaviour σ :=
  Λ.UniverseAt S (LinearConstellations S) L

/-- **Its relation `O_L`**: `X ⊎ Y` lies in `𝒰_L`. -/
abbrev OrthogonalLinearAt (L : Loc → Prop) : RawConstellation σ → RawConstellation σ → Prop :=
  Λ.OrthogonalAt S (LinearConstellations S) L

/-- **`𝒰_L` is the pole of `O_L`** (`PreBehaviour.IsPole`), so #287's and #288's results hold
relative to it. -/
theorem isPole_linearAt (L : Loc → Prop) :
    PreBehaviour.IsPole (Λ.LinearAt S L) (Λ.OrthogonalLinearAt S L) :=
  isPole_universeAt (baseUniverse_linearConstellations S) L

variable {Λ S} {L : Loc → Prop} {B : Bool → Nat → Prop} {Φ X Y : RawConstellation σ}

/-- **Located for a selection, located for a smaller one.** -/
theorem LocatedAt.monoSelection (hB : ∀ p f, B p f → S p f) (h : Λ.LocatedAt L S Φ) :
    Λ.LocatedAt L B Φ :=
  fun r hr => h r (HasSelectedColour.mono hB hr)

/-- **`O_L` on members of `𝒰_L`**: `X ⊎ Y` is located, is linear and has finitely many classes, so
`O_L` is `⊥^fin` counting classes, restricted to linear unions. Its support is bounded, as those of
`X` and `Y` are, and it is located, as `X` and `Y` are. -/
theorem orthogonalLinearAt_iff (hX : Λ.LinearAt S L X) (hY : Λ.LinearAt S L Y) :
    Λ.OrthogonalLinearAt S L X Y ↔
      Λ.LocatedAt L S (X.disjointUnion Y) ∧ (X.disjointUnion Y).AtMostOnePartner S ∧
        OrthogonalFinClasses S X Y := by
  obtain ⟨⟨⟨_, hN⟩, -, -⟩, -⟩ := hX
  obtain ⟨⟨⟨_, hN'⟩, -, -⟩, -⟩ := hY
  exact ⟨fun h => ⟨h.2, h.1.2.1, h.1.2.2⟩,
    fun ⟨hl, hone, hf⟩ => ⟨⟨⟨_, hN.disjointUnion hN'⟩, hone, hf⟩, hl⟩⟩

/-- **A member of `𝒰_L` has no cycle**: finitely many classes rule out a closed walk that does not
go back (`RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic`). -/
theorem LinearAt.dependencyAcyclic (h : Λ.LinearAt S L Φ) : DependencyAcyclic Φ S :=
  let ⟨⟨⟨_, hN⟩, hone, hf⟩, hl⟩ := h
  (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic hN hone
    (LocatedAt.renamingLinked hl)).mp hf

/-- **So every component of a member, for any selection `B` within `S`, is a tree.** -/
theorem LinearAt.treeComponent (h : Λ.LinearAt S L Φ) (hB : ∀ p f, B p f → S p f) (N o : Nat) :
    Φ.TreeComponent B N o :=
  (DependencyAcyclic.mono hB h.dependencyAcyclic).treeComponent N o

/-- **H2 by linearity**: a member of `𝒰_L` normalises for any selection `B` within `S`
(`RawConstellation.AtMostOnePartner.normalising`). -/
theorem LinearAt.normalising (h : Λ.LinearAt S L Φ) (hB : ∀ p f, B p f → S p f) :
    Φ.Normalising B :=
  let ⟨⟨⟨_, hN⟩, hone, _⟩, hl⟩ := h
  RawConstellation.AtMostOnePartner.normalising hN (hone.mono hB)
    (LocatedAt.renamingLinked (hl.monoSelection hB))

/-- **`O_L` on members of `𝒰_L` is acyclicity**: `X ⊎ Y` is linear and `D[X ⊎ Y; S]` is acyclic. -/
theorem orthogonalLinearAt_iff_dependencyAcyclic (hX : Λ.LinearAt S L X)
    (hY : Λ.LinearAt S L Y) :
    Λ.OrthogonalLinearAt S L X Y ↔
      (X.disjointUnion Y).AtMostOnePartner S ∧ DependencyAcyclic (X.disjointUnion Y) S := by
  refine ⟨fun h => ⟨h.1.2.1, LinearAt.dependencyAcyclic h⟩, fun ⟨hone, ha⟩ => ?_⟩
  have hl : Λ.LocatedAt L S (X.disjointUnion Y) := LocatedAt.disjointUnion hX.2 hY.2
  obtain ⟨⟨⟨_, hN⟩, -, -⟩, -⟩ := hX
  obtain ⟨⟨⟨_, hN'⟩, -, -⟩, -⟩ := hY
  exact ⟨⟨⟨_, hN.disjointUnion hN'⟩, hone,
    (RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic (hN.disjointUnion hN')
      hone (LocatedAt.renamingLinked hl)).mpr ha⟩, hl⟩

end Locations

/-! ## Colours by location -/

section Colours

variable {S B : Bool → Nat → Prop}

/-- **The colour name at the head of a term**, if it has one. An objective ray with a colour has
it there. -/
def Term.colourName : Term σ → Option Nat
  | .app (.colour _ f _) _ => some f
  | _ => none

/-- **An objective ray with a selected colour has it at its head.** -/
theorem ObjectiveRay.colourName_of_selected {r : Term σ} (hr : ObjectiveRay r)
    (h : HasSelectedColour B r) : ∃ p f, B p f ∧ r.colourName = some f := by
  rcases hr with hr | ⟨p, f, hf, a, rfl, ha⟩
  · exact (PlainTerm.not_hasSelectedColour hr h).elim
  · rcases h with hp | ⟨i, hi⟩
    · exact ⟨p, f, hp, rfl⟩
    · exact (PlainTerm.not_hasSelectedColour (ha i) hi).elim

/-- **A partner of an objective ray with a colour of `B` has one too**, for `B` closed under
`op`: it has the opposite colour. -/
theorem Dual.hasSelectedColour_right {r s : Term σ} (hB : OpClosed B) (hr : ObjectiveRay r)
    (hs : ObjectiveRay s) (h : Dual S r s) (hc : HasSelectedColour B r) :
    HasSelectedColour B s := by
  obtain ⟨p, f, hf, u, v, rfl, rfl, hu, -, -, -⟩ := ObjectiveRay.dual_prefix hr hs h
  rcases hc with hp | ⟨i, hi⟩
  · exact Or.inl (hB p f hp)
  · exact (PlainTerm.not_hasSelectedColour (hu i) hi).elim

variable {Loc : Type} {Λ : Locations σ Loc}

/-- **The location determines the colour name of a ray at it**: two rays at one location are
variants (`Locations.At.variant`), so their colour-erased terms have one head. -/
theorem Locations.At.colourName_eq {ℓ : Loc} {r r' : Term σ} {f f' : Nat} (hr : Λ.At ℓ r)
    (hr' : Λ.At ℓ r') (hf : r.colourName = some f) (hf' : r'.colourName = some f') : f = f' := by
  obtain ⟨π, hπ⟩ := hr.variant hr'
  match r, r', hf, hf', hπ with
  | .app (.colour _ g _) _, .app (.colour _ g' _) _, hf, hf', hπ =>
      obtain rfl : g = f := Option.some.inj hf
      obtain rfl : g' = f' := Option.some.inj hf'
      injection hπ with hπ
      injection hπ with hπ
      exact hπ.symm

/-- **Two objective rays with opposite polarities of one colour, at one location, are dual**: their
colour-erased terms are variants. -/
theorem Locations.At.dual_of_opposite {ℓ : Loc} {p : Bool} {f : Nat} {hf : σ.colourable f}
    {a b : Fin (σ.arity f) → Term σ} (ha : ∀ i, PlainTerm (a i)) (hb : ∀ i, PlainTerm (b i))
    (hp : S p f) (hn : S (!p) f) (hr : Λ.At ℓ (.app (.colour p f hf) a))
    (hs : Λ.At ℓ (.app (.colour (!p) f hf) b)) :
    Dual S (.app (.colour p f hf) a) (.app (.colour (!p) f hf) b) := by
  obtain ⟨π, hπ⟩ := hr.variant hs
  refine dual_prefix_of_erased_instances S p f hf a b ha hb hp hn (fun x => .var x)
    (fun x => .var (π.backward x)) ?_
  rw [hπ, Term.subst_rename]
  simp only [π.leftInv]

/-- **Colour-separated locations**: two rays with one colour name at their heads are at one
location. With `Locations.At.colourName_eq`, the colour name of a located objective ray and its
location determine each other. This is an assumption, not in the sources, made because the library's
staged execution selects by colour names. By hand, ES2022's translation does not meet it as printed:
the colour `t` is at every address of its vehicle. -/
def Locations.ColourSeparated (Λ : Locations σ Loc) : Prop :=
  ∀ {ℓ ℓ' : Loc} {r r' : Term σ} {f : Nat}, Λ.At ℓ r → Λ.At ℓ' r' → r.colourName = some f →
    r'.colourName = some f → ℓ = ℓ'

/-- **The colour name `f` is that of a link of `Φ`** for `S`. -/
def RawConstellation.LinksColour (Φ : RawConstellation σ) (S : Bool → Nat → Prop) (f : Nat) :
    Prop :=
  ∃ (i j : Nat) (u : IndexedRay Φ i) (v : IndexedRay Φ j),
    Dual S u.value v.value ∧ u.value.colourName = some f

/-- **The colours of `S` of the links of `Φ`**: under colour separation, the colours of the
locations where `Φ` has a link. -/
def RawConstellation.innerColours (Φ : RawConstellation σ) (S : Bool → Nat → Prop) :
    Bool → Nat → Prop :=
  fun p f => S p f ∧ Φ.LinksColour S f

/-- **The other colours of `S`.** -/
def RawConstellation.outerColours (Φ : RawConstellation σ) (S : Bool → Nat → Prop) :
    Bool → Nat → Prop :=
  fun p f => S p f ∧ ¬ Φ.LinksColour S f

variable {Φ : RawConstellation σ}

/-- **The two selections are closed under `op`, when `S` is.** -/
theorem RawConstellation.opClosed_innerColours (hS : OpClosed S) : OpClosed (Φ.innerColours S) :=
  fun p f h => ⟨hS p f h.1, h.2⟩

theorem RawConstellation.opClosed_outerColours (hS : OpClosed S) : OpClosed (Φ.outerColours S) :=
  fun p f h => ⟨hS p f h.1, h.2⟩

/-- **They are disjoint.** -/
theorem RawConstellation.outerColours_disjoint (p : Bool) (f : Nat) (h : Φ.outerColours S p f) :
    ¬ Φ.innerColours S p f :=
  fun h' => h.2 h'.2

/-- **Together they are `S`.** -/
theorem RawConstellation.outerColours_or_innerColours :
    (fun p f => Φ.outerColours S p f ∨ Φ.innerColours S p f) = S := by
  funext p f
  exact propext ⟨fun h => h.elim And.left And.left, fun h =>
    (Classical.em (Φ.LinksColour S f)).elim (fun hl => .inr ⟨h, hl⟩) (fun hl => .inl ⟨h, hl⟩)⟩

/-- **`Φ`'s links are exactly its links for `Φ.innerColours S`**, for objective `Φ`: the two rays
of a link have one colour name. -/
theorem RawConstellation.Objective.sameLinks_innerColours (hobj : Φ.Objective) :
    Φ.SameLinks S (Φ.innerColours S) := by
  intro i j r s
  refine ⟨fun h => ?_, Dual.mono fun _ _ => And.left⟩
  have hr := hobj r
  have hs := hobj s
  obtain ⟨p, f, hf, u, v, hru, hsv, -, -, hp, hn⟩ := ObjectiveRay.dual_prefix hr hs h
  have hl : Φ.LinksColour S f := ⟨i, j, r, s, h, by rw [hru]; rfl⟩
  exact ⟨by rw [hru]; exact Or.inl ⟨hp, hl⟩, by rw [hsv]; exact Or.inl ⟨hn, hl⟩, h.2.2⟩

variable {L : Loc → Prop}

/-- **Under colour separation, a ray with the colour name of a link is dual to one of its two
rays**, in a located objective constellation: the three rays are at one location, and one of the
link's two rays has the polarity opposite to the ray's. -/
theorem Locations.ColourSeparated.dual_or_dual (hsep : Λ.ColourSeparated) (hobj : Φ.Objective)
    (hloc : Λ.LocatedAt L S Φ) {i a b : Nat} (r : IndexedRay Φ i) (u : IndexedRay Φ a)
    (v : IndexedRay Φ b) (hr : HasSelectedColour S r.value)
    (hc : r.value.colourName = u.value.colourName) (huv : Dual S u.value v.value) :
    Dual S r.value u.value ∨ Dual S r.value v.value := by
  obtain ⟨ℓ, -, hrℓ⟩ := hloc r hr
  obtain ⟨ℓu, -, huℓ⟩ := hloc u huv.1
  obtain ⟨ℓv, -, hvℓ⟩ := hloc v huv.2.1
  have hro := hobj r
  obtain ⟨q, g, hg, x, y, hux, hvy, hx, hy, hq, hnq⟩ :=
    ObjectiveRay.dual_prefix (hobj u) (hobj v) huv
  rw [hux] at huℓ hc ⊢
  rw [hvy] at hvℓ ⊢
  rcases hro with hro | ⟨p, f, hf, w, hrw, hw⟩
  · exact (PlainTerm.not_hasSelectedColour hro hr).elim
  rw [hrw] at hrℓ hc hr ⊢
  obtain rfl : f = g := Option.some.inj hc
  have hp : S p f := hr.elim id fun ⟨i, hi⟩ => (PlainTerm.not_hasSelectedColour (hw i) hi).elim
  obtain rfl : ℓu = ℓ := hsep huℓ hrℓ rfl rfl
  obtain rfl : ℓv = ℓu := hsep hvℓ huℓ rfl rfl
  rcases (by cases p <;> cases q <;> simp : q = p ∨ q = !p) with rfl | rfl
  · exact .inr (Locations.At.dual_of_opposite hw hy hp hnq hrℓ hvℓ)
  · exact .inl (Locations.At.dual_of_opposite hw hx hp hq hrℓ huℓ)

/-- **Under colour separation, with at most one partner, a selection of colours of links has unique
partners** (#202's condition), for a located objective constellation: every ray with such a colour
has a partner (`Locations.ColourSeparated.dual_or_dual`), and it has at most one. -/
theorem Locations.ColourSeparated.uniquePartners (hsep : Λ.ColourSeparated) (hobj : Φ.Objective)
    (hloc : Λ.LocatedAt L S Φ) (hone : Φ.AtMostOnePartner S) (hBS : ∀ p f, B p f → S p f)
    (hBop : OpClosed B) (hB : ∀ p f, B p f → Φ.LinksColour S f) : Φ.UniquePartners B := by
  intro i r hr
  obtain ⟨p, f, hp, hc⟩ := (hobj r).colourName_of_selected hr
  obtain ⟨a, b, u, v, huv, hu⟩ := hB p f hp
  have key : ∃ (j : Nat) (s : IndexedRay Φ j), Dual S r.value s.value :=
    (hsep.dual_or_dual hobj hloc r u v (HasSelectedColour.mono hBS hr) (hc.trans hu.symm) huv).elim
      (fun h => ⟨a, u, h⟩) (fun h => ⟨b, v, h⟩)
  obtain ⟨j, s, hd⟩ := key
  exact ⟨j, s, ⟨hr, hd.hasSelectedColour_right hBop (hobj r) (hobj s) hr, hd.2.2⟩,
    fun j' s' hd' => hone r s' s (Dual.mono hBS hd') hd⟩

end Colours

/-! ## Located pairs -/

namespace Locations

variable {Loc : Type} {S : Bool → Nat → Prop} {L : Loc → Prop} {P R : RawConstellation σ}

/-- **A colour-separated linear pair** `(P, R)`: objective rays, a selection closed under `op`,
colour-separated locations, and `P ⊎ R` located with finite support and at most one partner for each
ray. It does not ask for finitely many classes. A pair with `P ⊎ R` in `𝒰_L` is one
(`Locations.LinearPair.of_linearAt`). -/
structure LinearPair (Λ : Locations σ Loc) (S : Bool → Nat → Prop) (L : Loc → Prop)
    (P R : RawConstellation σ) : Prop where
  /-- The selection is closed under `op`. -/
  opClosed : OpClosed S
  /-- A colour name determines a location. -/
  separated : Λ.ColourSeparated
  /-- `P` is objective. -/
  objective_left : P.Objective
  /-- `R` is objective. -/
  objective_right : R.Objective
  /-- `P ⊎ R` has finite support. -/
  support : ∃ N, (P.disjointUnion R).SupportBelow N
  /-- `P ⊎ R` has at most one partner for each ray. -/
  linear : (P.disjointUnion R).AtMostOnePartner S
  /-- `P ⊎ R` is located. -/
  located : Λ.LocatedAt L S (P.disjointUnion R)

variable {Λ : Locations σ Loc}

/-- **A pair in `𝒰_L`, in the colour-separated setting, is a colour-separated linear pair.** -/
theorem LinearPair.of_linearAt (hS : OpClosed S) (hsep : Λ.ColourSeparated) (hP : P.Objective)
    (hR : R.Objective) (h : Λ.LinearAt S L (P.disjointUnion R)) : Λ.LinearPair S L P R :=
  ⟨hS, hsep, hP, hR, h.1.1, h.1.2.1, h.2⟩

/-- A ray of `P` is one of `P ⊎ R`, at an even index. -/
private def inlRay {a : Nat} (u : IndexedRay P a) : IndexedRay (P.disjointUnion R) (2 * a) :=
  u.relabel (RawConstellation.disjointUnion_even P R a)

/-- A ray of `R` is one of `P ⊎ R`, at an odd index. -/
private def inrRay {a : Nat} (u : IndexedRay R a) : IndexedRay (P.disjointUnion R) (2 * a + 1) :=
  u.relabel (RawConstellation.disjointUnion_odd P R a)

namespace LinearPair

variable (h : Λ.LinearPair S L P R)
include h

/-- `P ⊎ R` is objective. -/
theorem objective : (P.disjointUnion R).Objective :=
  RawConstellation.Objective.disjointUnion h.objective_left h.objective_right

/-- `P` is located. -/
theorem located_left : Λ.LocatedAt L S P :=
  fun u hu => h.located (inlRay u) hu

/-- `P` has at most one partner for each ray: its links are links of `P ⊎ R`. -/
theorem linear_left : P.AtMostOnePartner S := fun {_ j j'} r s s' hs hs' =>
  have h₁ := h.linear (inlRay r) (inlRay s) (inlRay s') hs hs'
  ⟨by have := h₁.1; omega, h₁.2⟩

/-- `P` has finite support. -/
theorem support_left : ∃ N, P.SupportBelow N :=
  let ⟨N, hN⟩ := h.support
  ⟨N, fun i hi => by
    have hi' : ((P.disjointUnion R) (2 * i)).isSome := by
      rwa [RawConstellation.disjointUnion_even]
    have := hN _ hi'
    omega⟩

/-- **The links split: `R` has no ray with a colour of a link inside `P`.** Such a ray would be dual
to one of the link's two rays (`Locations.ColourSeparated.dual_or_dual`), which would then have two
partners in `P ⊎ R`, on its side and across. -/
theorem noSelectedRay : R.NoSelectedRay (P.innerColours S) := by
  intro j s hs
  obtain ⟨p, f, ⟨-, a, b, u, v, huv, hu⟩, hc⟩ := (h.objective_right s).colourName_of_selected hs
  rcases ColourSeparated.dual_or_dual h.separated h.objective h.located (inrRay s) (inlRay u)
      (inlRay v) (HasSelectedColour.mono (fun _ _ h => h.1) hs) (hc.trans hu.symm) huv with hd | hd
  · have := (h.linear (inlRay u) (inlRay v) (inrRay s) huv hd.symm).1
    omega
  · have := (h.linear (inlRay v) (inlRay u) (inrRay s) huv.symm hd.symm).1
    omega

/-- **A location is linked inside `P` or linked to `R`, never both.** -/
theorem not_inside_and_across {ℓ : Loc} {a b c d : Nat} (u : IndexedRay P a) (v : IndexedRay P b)
    (u' : IndexedRay P c) (s : IndexedRay R d) (hu : Λ.At ℓ u.value) (hu' : Λ.At ℓ u'.value)
    (huv : Dual S u.value v.value) (hus : Dual S u'.value s.value) : False := by
  obtain ⟨p, f, hp, hc⟩ := (h.objective_left u).colourName_of_selected huv.1
  obtain ⟨p', f', hp', hc'⟩ := (h.objective_left u').colourName_of_selected hus.1
  obtain rfl : f = f' := hu.colourName_eq hu' hc hc'
  have hm : HasSelectedColour (P.innerColours S) u'.value := by
    obtain ⟨q, g, hg, x, y, hux, -, -, -, hq, -⟩ :=
      ObjectiveRay.dual_prefix (h.objective_left u') (h.objective_right s) hus
    obtain rfl : g = f := by
      rw [hux] at hc'
      exact Option.some.inj hc'
    rw [hux]
    exact Or.inl ⟨hq, a, b, u, v, huv, hc⟩
  exact h.noSelectedRay s (hus.hasSelectedColour_right
    (RawConstellation.opClosed_innerColours h.opClosed) (h.objective_left u')
    (h.objective_right s) hm)

/-- **`P ⊎ R` has unique partners for the colours of the links inside `P`.** -/
theorem uniquePartners : (P.disjointUnion R).UniquePartners (P.innerColours S) :=
  ColourSeparated.uniquePartners h.separated h.objective h.located h.linear (fun _ _ h => h.1)
    (RawConstellation.opClosed_innerColours h.opClosed)
    fun _ _ ⟨_, _, _, u, v, huv, hu⟩ => ⟨_, _, inlRay u, inlRay v, huv, hu⟩

/-- **H1′ for the two selections**, as `P` is located (`Locations.LocatedAt.renamesSelected`). -/
theorem renamesSelected : P.RenamesSelected (P.outerColours S) (P.innerColours S) :=
  LocatedAt.renamesSelected (LocatedAt.monoSelection (fun _ _ h => h.1) h.located_left)
    (LocatedAt.monoSelection (fun _ _ h => h.1) h.located_left)

/-- **H2 for the links inside `P`**, by linearity. -/
theorem normalising : P.Normalising (P.innerColours S) :=
  let ⟨_, hN⟩ := h.support_left
  RawConstellation.AtMostOnePartner.normalising hN
    (RawConstellation.AtMostOnePartner.mono (fun _ _ h => h.1) h.linear_left)
    (LocatedAt.renamingLinked (LocatedAt.monoSelection (fun _ _ h => h.1) h.located_left))

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- `Ex_S(P)` is `Ex_B(P)` for the colours `B` of the links inside `P`: they select the same
links. -/
private noncomputable def executionInner :
    (rayInjectiveExecutionRaw hMGU P S).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU P (P.innerColours S)) :=
  rayInjectiveExecutionRaw_reselect hMGU
    (RawConstellation.Objective.sameLinks_innerColours h.objective_left)

/-- **Execution invariance for colour-separated linear pairs, on sets of entries**:
`Ex_S(Ex_S(P) ⊎ R)` and `Ex_S(P ⊎ R)` have the same entries. It needs neither finitely many classes
nor trees, only H1′ and H2 for the links inside `P`. -/
theorem entries_eq :
    rayInjectiveExecutionEntries hMGU ((rayInjectiveExecutionRaw hMGU P S).disjointUnion R) S =
      rayInjectiveExecutionEntries hMGU (P.disjointUnion R) S := by
  have key := rayInjectiveExecutionEntries_expansion_disjointUnion hMGU h.objective_left
    h.objective_right (RawConstellation.opClosed_outerColours h.opClosed)
    (RawConstellation.opClosed_innerColours h.opClosed) RawConstellation.outerColours_disjoint
    h.renamesSelected h.normalising h.noSelectedRay
  rw [RawConstellation.outerColours_or_innerColours] at key
  rw [rayInjectiveExecutionEntries_presentationEquiv hMGU ((h.executionInner hMGU).disjointUnion
    (RawConstellation.PresentationEquiv.refl R))]
  exact key

/-- **So `R` sees `P` and `Ex_S(P)` alike for `⊥^fin`, on sets of entries.** -/
theorem seesExecution_orthogonalFin :
    SeesExecution (OrthogonalFin hMGU S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) P R :=
  seesExecution_of_entries hMGU (h.entries_eq hMGU)

/-- **Execution invariance for colour-separated linear pairs, counting classes**: when `P ⊎ R` has
finitely many classes, `Ex_S(Ex_S(P) ⊎ R)` and `Ex_S(P ⊎ R)` are equivalent presentations,
multiplicities included. Every component of `P ⊎ R` is then a tree, and this is
`rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees` for the colours of the links inside `P`,
which select `P`'s links and which `R` does not have. -/
theorem execution_presentationEquivalent (hf : (P.disjointUnion R).FiniteClasses S) :
    (rayInjectiveExecutionRaw hMGU ((rayInjectiveExecutionRaw hMGU P S).disjointUnion R)
        S).PresentationEquivalent (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) S) := by
  obtain ⟨N, hN⟩ := h.support
  have hmem : Λ.LinearAt S L (P.disjointUnion R) := ⟨⟨⟨N, hN⟩, h.linear, hf⟩, h.located⟩
  have key := rayInjectiveExecutionRaw_expansion_disjointUnion_ofTrees hMGU h.objective_left
    h.objective_right (RawConstellation.opClosed_outerColours h.opClosed)
    (RawConstellation.opClosed_innerColours h.opClosed) RawConstellation.outerColours_disjoint
    h.renamesSelected h.noSelectedRay hN h.uniquePartners
    (LocatedAt.renamingLinked (LocatedAt.monoSelection (fun _ _ h => h.1) h.located))
    fun o => LinearAt.treeComponent hmem (fun _ _ h => h.1) N o.val
  rw [RawConstellation.outerColours_or_innerColours] at key
  obtain ⟨e⟩ := key
  obtain ⟨e'⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := S)
    ((h.executionInner hMGU).disjointUnion (RawConstellation.PresentationEquiv.refl R))
  exact ⟨e'.trans e⟩

/-- **So `R` sees `P` and `Ex_S(P)` alike for `⊥^fin`, counting classes.** From `P` to `Ex_S(P)`,
the classes correspond, as above. From `Ex_S(P)` to `P`, every class of `P ⊎ R` is an expansion
(`expansionClass_surjective`, #190), with no tree needed. -/
theorem seesExecution_orthogonalFinClasses :
    SeesExecution (OrthogonalFinClasses S) (fun Φ => rayInjectiveExecutionRaw hMGU Φ S) P R := by
  constructor
  · intro hf
    obtain ⟨e⟩ := h.execution_presentationEquivalent hMGU hf
    obtain ⟨L₀, hL₀⟩ := hf
    let bX := rayInjectiveExecutionRaw_occurrences hMGU
      (Φ := (rayInjectiveExecutionRaw hMGU P S).disjointUnion R) (A := S)
    let bY := rayInjectiveExecutionRaw_occurrences hMGU (Φ := P.disjointUnion R) (A := S)
    refine ⟨L₀.map fun d => bX.forward (e.occurrence.backward (bY.backward d)), fun d => ?_⟩
    have hd : bX.forward (e.occurrence.backward (bY.backward
        (bY.forward (e.occurrence.forward (bX.backward d))))) = d := by
      rw [bY.leftInv, e.occurrence.leftInv, bX.rightInv]
    rw [← hd]
    exact List.mem_map_of_mem (hL₀ _)
  · intro hf
    have hAB := RawConstellation.outerColours_or_innerColours (Φ := P) (S := S)
    have h₁ : ((rayInjectiveExecutionRaw hMGU (P.disjointUnion R)
        (P.innerColours S))).FiniteClasses
        (fun p f => P.outerColours S p f ∨ P.innerColours S p f) := by
      rw [hAB]
      exact RawConstellation.FiniteClasses.of_presentationEquiv
        (((h.executionInner hMGU).disjointUnion (RawConstellation.PresentationEquiv.refl R)).trans
          (rayInjectiveExecutionRaw_disjointUnion_noSelectedRay hMGU h.noSelectedRay).symm) hf
    obtain ⟨L₀, hL₀⟩ := h₁
    have hsurj := expansionClass_surjective hMGU h.objective
      (RawConstellation.opClosed_outerColours h.opClosed)
      (RawConstellation.opClosed_innerColours h.opClosed) RawConstellation.outerColours_disjoint
      (RawConstellation.RenamesSelected.disjointUnion h.renamesSelected h.noSelectedRay)
      (RawConstellation.Normalising.disjointUnion h.normalising h.noSelectedRay)
    have h₂ : (P.disjointUnion R).FiniteClasses
        (fun p f => P.outerColours S p f ∨ P.innerColours S p f) :=
      ⟨L₀.map _, fun d => by
        obtain ⟨c, rfl⟩ := hsurj d
        exact List.mem_map_of_mem (hL₀ c)⟩
    rw [hAB] at h₂
    exact h₂

end LinearPair

end Locations

end TranscendentalSyntax.SourceStellar
