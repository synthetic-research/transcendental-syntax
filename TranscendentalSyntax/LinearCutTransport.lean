import TranscendentalSyntax.LinearFreezing
import TranscendentalSyntax.LocatedBasis
import TranscendentalSyntax.LocatedComposition

/-!
# The contextual-test argument for the located denotational cut, with `Δ` empty

#58's C3 programme, the step #320's review (sections 2 and 3) asks for: the contextual-test
argument behind #312's sufficient condition, with the freezing lemma (#320) applied to the actual
composed input. A reconstruction (#58's evidence label 6), on the library's ray-injective
execution, which ES2022 Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's
linear base (finite support, at most one partner for each ray, finitely many correct saturated
classes; the counting-classes reading). No source item states it; it is not ES2022 Thm 6.12 or
Thm 4.19.

**The theorem** (`cut_mem_of_transport`), for `Δ` empty. Let `A` and `G` be indexed behaviours
over the linear base at apart sites (in use `⟦A⟧` at the cut formula's address and `⟦⊢ Γ⟧`), and
`P ∈ A ⅋ G`. Let `R` (in use `K_A ⊎ Q`) be located at sites `M` apart from `G`'s. Assume
- `P` and `R` objective, every ray of `P ⊎ R` with one variable (`OneVariable`: stable vehicles and
  cut stars have it, an arbitrary member of a located behaviour need not, so it is a hypothesis
  on `P`);
- `P ⊎ R` with finite support and at most one partner for each ray, consuming `A`'s sites and `M`
  (#312's pairwise admissibility, without its finiteness of classes);
- the transported-membership condition: `Ex(R) ∈ A^⊥` (#317).

Then `Ex(P ⊎ R) ∈ G`. Nothing is asked of the tests of `G`. The class: objective premises whose
composite rays have one variable, admissible pairwise, whose transport is a member of `A^⊥`; over
any located basis of the linear base.

**The proof.** For `T ∈ G^⊥`:
1. `Ex(R) ⊎ T` lies in the pre-tensor of `A^⊥` and `G^⊥`, so `P ⊎ Ex(R) ⊎ T ∈ 𝒰`.
2. `T°` (`eraseUnselected`): the rays of `T` with no site colour colour-erased. They have no
   partner, so `T°` is seen as `T` is (`universeAt_disjointUnion_eraseUnselected_iff`), and a
   located `T°` is objective (`objective_eraseUnselected`, as a ray at a stable site is,
   `objectiveRay_of_stableAt`). Tests need not be objective; this is how the argument does without.
3. At most one partner for `(P ⊎ R) ⊎ T°`, site by site
   (`RawConstellation.AtMostOnePartner.disjointUnion_three`): from `P ⊎ R` and `P ⊎ T°`, as no ray
   of `R` is dual to one of `T°` and no ray of `P` has a partner in both, `R` and `T°` being at
   apart sites.
4. #292's execution invariance for the colour-separated linear pair `(R, P ⊎ T°)`
   (`seesExecution_orthogonalFinClasses`, from `Ex(R)` back to `R`) gives finitely many classes for
   `R ⊎ P ⊎ T°`. So `O_L (P ⊎ R) T°`.
5. **Freezing** (`Locations.OrthogonalLinearAt.executionRaw`), applied to the composed input
   `P ⊎ R` against `T°`, with its hypotheses: `selectStable` closed under `op`, the stable
   locations colour-separated, `P ⊎ R` and `T°` objective, `P ⊎ R` with one variable in every ray.
   It gives `O_L (Ex(P ⊎ R)) T°`.
6. Consumption puts `Ex(P ⊎ R)` at `G`'s sites (#312's `locatedAt_executionRaw_of_consumes`), and
   back from `T°` to `T`.

Freezing moves between `P ⊎ R` and `Ex(P ⊎ R)`. Between `R` and `Ex(R)` the move goes the other
way, which freezing does not give (its converse fails, `LinearFreezingExamples.converse_fails`):
#292's invariance does it for the classes, and step 3 for the partners.

**What is not claimed.** `Δ` non-empty: with a test `T_Γ ⊎ T_Δ`, the candidate test of `A ⅋ G` is
`T_Γ ⊎ Ex(R ⊎ T_Δ)`, which must be at `A`'s sites, and `T_Δ = ∅` defeats that whenever `Q` has a
ray at `Δ` (#312's note); not attempted. That the transported-membership condition holds: it is a
hypothesis. `MultiLeafTransport` computes the transport of a one-star premise, and
`TypedCompoundCutExamples` checks the condition on a typed compound cut over the flip-closed
`oneRayBasis`; in general it needs the relocation of a compound interpretation from `A^⊥`'s
address to `A`'s, which #302's adapter gives for atoms only. Nothing about the flip and execution:
`Ex(flip R)` and `flip(Ex R)` are not compared. No change of polarity convention, and no
restriction of behaviours to one-variable members: `OneVariable` is a hypothesis on the
premises here.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## At most one partner for three constellations -/

section Three

variable {P R T : RawConstellation σ} {S : Bool → Nat → Prop}

/-- The ray of `(P ⊎ R) ⊎ T` at a reference is a ray of `P`, `R` or `T`. -/
private theorem rayRef_three {k t : Nat} {v : Term σ}
    (h : ((P.disjointUnion R).disjointUnion T).rayRef k t = some v) :
    (k % 2 = 0 ∧ (k / 2) % 2 = 0 ∧ P.rayRef (k / 2 / 2) t = some v) ∨
      (k % 2 = 0 ∧ (k / 2) % 2 = 1 ∧ R.rayRef (k / 2 / 2) t = some v) ∨
      (k % 2 = 1 ∧ T.rayRef (k / 2) t = some v) := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  by_cases hk : k % 2 = 0
  · simp only [hk, ↓reduceIte] at h
    rw [RawConstellation.rayRef_disjointUnion] at h
    by_cases hk' : (k / 2) % 2 = 0
    · simp only [hk', ↓reduceIte] at h
      exact .inl ⟨hk, hk', h⟩
    · simp only [hk', ↓reduceIte] at h
      exact .inr (.inl ⟨hk, by omega, h⟩)
  · simp only [hk, ↓reduceIte] at h
    exact .inr (.inr ⟨by omega, h⟩)

/-- A ray of `P` or `R` in `(P ⊎ R) ⊎ T` is a ray of `P ⊎ R`. -/
private theorem rayRef_left {k t : Nat} {v : Term σ}
    (h : ((P.disjointUnion R).disjointUnion T).rayRef k t = some v) (hk : k % 2 = 0) :
    (P.disjointUnion R).rayRef (k / 2) t = some v := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  simpa only [hk, ↓reduceIte] using h

/-- A ray of `P` in `(P ⊎ R) ⊎ T` is a ray of `P ⊎ T`, at half its index. -/
private theorem rayRef_PT_left {k t : Nat} {v : Term σ} (hk' : (k / 2) % 2 = 0)
    (h : P.rayRef (k / 2 / 2) t = some v) : (P.disjointUnion T).rayRef (k / 2) t = some v := by
  rw [RawConstellation.rayRef_disjointUnion]
  simpa only [hk', ↓reduceIte] using h

/-- A ray of `T` in `(P ⊎ R) ⊎ T` is a ray of `P ⊎ T`, at its index. -/
private theorem rayRef_PT_right {k t : Nat} {v : Term σ} (hk : k % 2 = 1)
    (h : T.rayRef (k / 2) t = some v) : (P.disjointUnion T).rayRef k t = some v := by
  rw [RawConstellation.rayRef_disjointUnion]
  have : ¬ k % 2 = 0 := by omega
  simpa only [this, ↓reduceIte] using h

/-- **At most one partner for `(P ⊎ R) ⊎ T`, from `P ⊎ R` and `P ⊎ T`**, when no ray of `R` is
dual to a ray of `T` and no ray of `P` has a partner in both `R` and `T`. -/
theorem RawConstellation.AtMostOnePartner.disjointUnion_three
    (hPR : (P.disjointUnion R).AtMostOnePartner S) (hPT : (P.disjointUnion T).AtMostOnePartner S)
    (hRT : ∀ {i t j u : Nat} {w w' : Term σ}, R.rayRef i t = some w →
      T.rayRef j u = some w' → ¬ Dual S w w' ∧ ¬ Dual S w' w)
    (hP : ∀ {i t j u k m : Nat} {v w w' : Term σ}, P.rayRef i t = some v →
      R.rayRef j u = some w → T.rayRef k m = some w' → Dual S v w → Dual S v w' → False) :
    ((P.disjointUnion R).disjointUnion T).AtMostOnePartner S := by
  have iPR := RawConstellation.atMostOnePartner_iff_refs.mp hPR
  have iPT := RawConstellation.atMostOnePartner_iff_refs.mp hPT
  rw [RawConstellation.atMostOnePartner_iff_refs]
  intro a b c v w w' ha hb hc hw hw'
  -- Both partners on the side of `P ⊎ R`.
  have viaPR : a.1 % 2 = 0 → b.1 % 2 = 0 → c.1 % 2 = 0 → b = c := fun h₁ h₂ h₃ => by
    have e := iPR (a.1 / 2, a.2) (b.1 / 2, b.2) (c.1 / 2, c.2) v w w' (rayRef_left ha h₁)
      (rayRef_left hb h₂) (rayRef_left hc h₃) hw hw'
    simp only [Prod.mk.injEq] at e
    exact Prod.ext (by omega) e.2
  -- Both partners on the side of `P ⊎ T`.
  have ptRef : ∀ {k t : Nat} {u : Term σ},
      ((P.disjointUnion R).disjointUnion T).rayRef k t = some u → ¬ (k % 2 = 0 ∧ (k / 2) % 2 = 1) →
        (P.disjointUnion T).rayRef (if k % 2 = 0 then k / 2 else k) t = some u := by
    intro k t u h hn
    rcases rayRef_three h with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, -⟩ | ⟨h₁, h₃⟩
    · simp only [h₁, ↓reduceIte]
      exact rayRef_PT_left h₂ h₃
    · exact absurd ⟨h₁, h₂⟩ hn
    · have : ¬ k % 2 = 0 := by omega
      simp only [this, ↓reduceIte]
      exact rayRef_PT_right h₁ h₃
  have viaPT : ¬ (a.1 % 2 = 0 ∧ (a.1 / 2) % 2 = 1) → ¬ (b.1 % 2 = 0 ∧ (b.1 / 2) % 2 = 1) →
      ¬ (c.1 % 2 = 0 ∧ (c.1 / 2) % 2 = 1) → b = c := fun h₁ h₂ h₃ => by
    have e := iPT (if a.1 % 2 = 0 then a.1 / 2 else a.1, a.2)
      (if b.1 % 2 = 0 then b.1 / 2 else b.1, b.2) (if c.1 % 2 = 0 then c.1 / 2 else c.1, c.2)
      v w w' (ptRef ha h₁) (ptRef hb h₂) (ptRef hc h₃) hw hw'
    simp only [Prod.mk.injEq] at e
    refine Prod.ext ?_ e.2
    have e₁ := e.1
    by_cases hb' : b.1 % 2 = 0 <;> by_cases hc' : c.1 % 2 = 0 <;>
      simp only [hb', hc', ↓reduceIte] at e₁ <;> omega
  rcases rayRef_three ha with ⟨a₁, a₂, ha'⟩ | ⟨a₁, a₂, ha'⟩ | ⟨a₁, ha'⟩ <;>
    rcases rayRef_three hb with ⟨b₁, b₂, hb'⟩ | ⟨b₁, b₂, hb'⟩ | ⟨b₁, hb'⟩ <;>
    rcases rayRef_three hc with ⟨c₁, c₂, hc'⟩ | ⟨c₁, c₂, hc'⟩ | ⟨c₁, hc'⟩
  all_goals first
    | exact viaPR (by omega) (by omega) (by omega)
    | exact viaPT (by omega) (by omega) (by omega)
    | exact absurd hw (hRT ha' hb').1
    | exact absurd hw' (hRT ha' hc').1
    | exact absurd hw (hRT hb' ha').2
    | exact absurd hw' (hRT hc' ha').2
    | exact (hP ha' hb' hc' hw hw').elim
    | exact (hP ha' hc' hb' hw' hw).elim

/-- **The right side of a union with bounded support has bounded support.** -/
theorem RawConstellation.SupportBelow.right {X Y : RawConstellation σ} {N : Nat}
    (h : (X.disjointUnion Y).SupportBelow N) : Y.SupportBelow N := fun i hi => by
  have := h (2 * i + 1) (by rwa [RawConstellation.disjointUnion_odd])
  omega

/-- **The right side of a union with at most one partner has at most one partner.** -/
theorem RawConstellation.AtMostOnePartner.right {X Y : RawConstellation σ}
    (h : (X.disjointUnion Y).AtMostOnePartner S) : Y.AtMostOnePartner S :=
  (RawConstellation.RayEmbedding.inl Y X).atMostOnePartner
    (h.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y))

end Three

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Unselected rays, colour-erased -/

section Erase

open Classical in
/-- **A ray kept if it has a site colour, colour-erased otherwise.** -/
noncomputable def keepSelected (t : Term signature) : Term signature :=
  if HasSelectedColour selectStable t then t else Term.underlying t

/-- **A constellation with its rays of no site colour colour-erased.** Such rays have no partner,
so nothing a test sees changes (`universeAt_disjointUnion_eraseUnselected_iff`), and a located
constellation becomes objective (`objective_eraseUnselected`). -/
noncomputable abbrev eraseUnselected (Φ : RawConstellation signature) : RawConstellation signature :=
  Φ.mapRays keepSelected

variable {t : Term signature} {Φ : RawConstellation signature}

theorem keepSelected_of_selected (h : HasSelectedColour selectStable t) : keepSelected t = t := by
  simp [keepSelected, h]

theorem keepSelected_of_not_selected (h : ¬ HasSelectedColour selectStable t) :
    keepSelected t = Term.underlying t := by
  simp [keepSelected, h]

theorem selected_of_keepSelected (h : HasSelectedColour selectStable (keepSelected t)) :
    HasSelectedColour selectStable t :=
  Classical.byContradiction fun hn => by
    rw [keepSelected_of_not_selected hn] at h
    exact PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain t) h

theorem underlying_keepSelected (t : Term signature) :
    Term.underlying (keepSelected t) = Term.underlying t := by
  by_cases h : HasSelectedColour selectStable t
  · rw [keepSelected_of_selected h]
  · rw [keepSelected_of_not_selected h]
    exact (PlainTerm.underlying_is_plain t).underlying_eq

theorem keepSelected_keepSelected (t : Term signature) :
    keepSelected (keepSelected t) = keepSelected t := by
  by_cases h : HasSelectedColour selectStable t
  · rw [keepSelected_of_selected h, keepSelected_of_selected h]
  · rw [keepSelected_of_not_selected h, keepSelected_of_not_selected
      (PlainTerm.not_hasSelectedColour (PlainTerm.underlying_is_plain t))]
    exact (PlainTerm.underlying_is_plain t).underlying_eq

/-- **`Φ` and its erasure correspond link for link** (#205): a link joins two rays with a site
colour, which stay; an erased ray has no site colour. -/
theorem linkCorrespondence_eraseUnselected (Φ : RawConstellation signature) :
    Φ.LinkCorrespondence (eraseUnselected Φ) selectStable selectStable where
  shape := RawConstellation.mapRays_shape _ _
  dual_iff r s r' s' hr hs := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    constructor
    · intro hd
      rw [keepSelected_of_selected hd.1, keepSelected_of_selected hd.2.1]
      exact hd
    · intro hd
      rwa [keepSelected_of_selected (selected_of_keepSelected hd.1),
        keepSelected_of_selected (selected_of_keepSelected hd.2.1)] at hd
  solutions r s r' s' hr hs _ := by
    rw [RawConstellation.mapRays_value r' r hr.symm, RawConstellation.mapRays_value s' s hs.symm]
    exact SameLinkSolutions.of_underlying (underlying_keepSelected _).symm
      (underlying_keepSelected _).symm

theorem locatedAt_eraseUnselected_iff {L : StableSite → Prop} :
    stableLocations.LocatedAt L selectStable (eraseUnselected Φ) ↔
      stableLocations.LocatedAt L selectStable Φ := by
  constructor
  · intro h i r hr
    let r' : IndexedRay (eraseUnselected Φ) i :=
      r.across fun j => RawConstellation.mapRays_shape _ Φ j
    have hv : r'.value = keepSelected r.value := RawConstellation.mapRays_value r' r rfl
    rw [keepSelected_of_selected hr] at hv
    obtain ⟨ℓ, hℓ, hat⟩ := h r' (by rw [hv]; exact hr)
    exact ⟨ℓ, hℓ, by rw [← hv]; exact hat⟩
  · intro h i r hr
    obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
    rw [hv] at hr ⊢
    have h₀ := selected_of_keepSelected hr
    rw [keepSelected_of_selected h₀]
    exact h r₀ h₀

/-- **The erasure keeps `𝒰_L`.** -/
theorem universeAt_eraseUnselected_iff {L : StableSite → Prop} :
    stableLocations.UniverseAt selectStable linearBase L (eraseUnselected Φ) ↔
      stableLocations.UniverseAt selectStable linearBase L Φ :=
  and_congr
    ⟨fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays_iff.mp hN⟩,
        (linkCorrespondence_eraseUnselected Φ).symm.atMostOnePartner hone,
        (linkCorrespondence_eraseUnselected Φ).symm.finiteClasses hf⟩,
      fun ⟨⟨N, hN⟩, hone, hf⟩ => ⟨⟨N, SiteRelocation.supportBelow_mapRays hN⟩,
        (linkCorrespondence_eraseUnselected Φ).atMostOnePartner hone,
        (linkCorrespondence_eraseUnselected Φ).finiteClasses hf⟩⟩
    locatedAt_eraseUnselected_iff

theorem eraseUnselected_eraseUnselected (Φ : RawConstellation signature) :
    eraseUnselected (eraseUnselected Φ) = eraseUnselected Φ := by
  funext i
  show ((Φ i).map _).map _ = (Φ i).map _
  cases Φ i <;> simp [RawStar.mapRays, keepSelected_keepSelected]

/-- **Against any `Y`, a test and its erasure are seen alike**: `Y ⊎ T` and `Y ⊎ T°` have one
erasure. -/
theorem universeAt_disjointUnion_eraseUnselected_iff {L : StableSite → Prop}
    (Y T : RawConstellation signature) :
    stableLocations.UniverseAt selectStable linearBase L (Y.disjointUnion (eraseUnselected T)) ↔
      stableLocations.UniverseAt selectStable linearBase L (Y.disjointUnion T) := by
  rw [← universeAt_eraseUnselected_iff (Φ := Y.disjointUnion (eraseUnselected T)),
    ← universeAt_eraseUnselected_iff (Φ := Y.disjointUnion T)]
  unfold eraseUnselected
  rw [RawConstellation.mapRays_disjointUnion, RawConstellation.mapRays_disjointUnion]
  have := eraseUnselected_eraseUnselected T
  unfold eraseUnselected at this
  rw [this]

/-- **A ray at a stable site is objective**: its colour-erased term is `ℓ(x)`, so it is `±ℓ(x)` or
`ℓ(x)`. -/
theorem objectiveRay_of_stableAt {ℓ : StableSite} {r : Term signature}
    (h : stableLocations.At ℓ r) : ObjectiveRay r := by
  obtain ⟨π, hπ⟩ := h
  have hvar : ∀ u : Term signature, (∃ x, Term.underlying u = .var x) → PlainTerm u := by
    intro u ⟨x, hx⟩
    cases u with
    | var y => exact .var y
    | app _ _ => simp [Term.underlying] at hx
  cases r with
  | var x => simp [Term.underlying, stableLocations, Term.rename] at hπ
  | app hd args =>
      cases hd with
      | plain f =>
          simp only [Term.underlying, stableLocations, Term.rename, Term.app.injEq,
            Head.plain.injEq] at hπ
          obtain ⟨rfl, hargs⟩ := hπ
          exact .inl (.app _ _ fun i => hvar _ ⟨_, congrFun (eq_of_heq hargs) i⟩)
      | colour p f hf =>
          simp only [Term.underlying, stableLocations, Term.rename, Term.app.injEq,
            Head.plain.injEq] at hπ
          obtain ⟨rfl, hargs⟩ := hπ
          exact .inr ⟨p, _, hf, args, rfl, fun i => hvar _ ⟨_, congrFun (eq_of_heq hargs) i⟩⟩

/-- **The erasure of a located constellation is objective.** -/
theorem objective_eraseUnselected {L : StableSite → Prop}
    (h : stableLocations.LocatedAt L selectStable Φ) : (eraseUnselected Φ).Objective := by
  intro i r
  obtain ⟨r₀, -, hv⟩ := RawConstellation.mapRays_ray r
  rw [hv]
  by_cases hs : HasSelectedColour selectStable r₀.value
  · rw [keepSelected_of_selected hs]
    obtain ⟨ℓ, -, hat⟩ := h r₀ hs
    exact objectiveRay_of_stableAt hat
  · rw [keepSelected_of_not_selected hs]
    exact .inl (PlainTerm.underlying_is_plain _)

end Erase

/-! ## The contextual-test argument, `Δ` empty -/

section Cut

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- Rays at apart sites are not dual. -/
private theorem not_dual_of_apart {L₁ L₂ : StableSite → Prop} (hL : Apart L₁ L₂) {ℓ ℓ' : StableSite}
    {w w' : Term signature} (h₁ : L₁ ℓ) (h₂ : L₂ ℓ') (hw : stableLocations.At ℓ w)
    (hw' : stableLocations.At ℓ' w') : ¬ Dual selectStable w w' :=
  Locations.not_dual_of_ne hw hw' fun e => hL ℓ h₁ (e ▸ h₂)

/-- The site of a selected ray at a reference of a located constellation. -/
private theorem site_of_rayRef {L : StableSite → Prop} {X : RawConstellation signature} {i t : Nat}
    {w : Term signature} (hX : stableLocations.LocatedAt L selectStable X)
    (h : X.rayRef i t = some w) (hs : HasSelectedColour selectStable w) :
    ∃ ℓ, L ℓ ∧ stableLocations.At ℓ w := by
  obtain ⟨r, -, rfl⟩ := RawConstellation.exists_ray_of_rayRef h
  exact hX r hs

/-- **The contextual-test argument for the located denotational cut, with `Δ` empty.** Let `A`
and `G` be indexed behaviours over the linear base at apart sites (in use, `⟦A⟧` at the cut
formula's address and `⟦⊢ Γ⟧`), `P ∈ A ⅋ G`, and `R` (in use, `K_A ⊎ Q`) located at sites `M`
apart from `G`'s. If
- `P` and `R` are objective and every ray of `P ⊎ R` has one variable,
- `P ⊎ R` has finite support and at most one partner for each ray, and consumes `A`'s sites and
  `M` (pairwise admissibility, #312),
- and the transport `Ex(R)` lies in `A^⊥` (the transported-membership condition of #317),

then `Ex(P ⊎ R) ∈ G`. For a test `T ∈ G^⊥`, `Ex(R) ⊎ T` is a test of `A ⅋ G`, so
`P ⊎ Ex(R) ⊎ T` lies in `𝒰`. With `T°` the test with its rays of no site colour colour-erased
(objective, and seen alike: `universeAt_disjointUnion_eraseUnselected_iff`), #292's execution
invariance for the linear pair `(R, P ⊎ T°)` carries finitely many classes from `Ex(R) ⊎ P ⊎ T°`
back to `R ⊎ P ⊎ T°`, at most one partner holding there by
`RawConstellation.AtMostOnePartner.disjointUnion_three` (`R` and `T°` are at apart sites). So
`O_L (P ⊎ R) T°`, and **freezing** (`Locations.OrthogonalLinearAt.executionRaw`, applied to the
composed input `P ⊎ R` against `T°`, with its hypotheses: `selectStable` closed under `op`,
colour-separated stable locations, `P ⊎ R` and `T°` objective, `P ⊎ R` with one variable in every
ray) gives `O_L (Ex(P ⊎ R)) T°`. Consumption puts `Ex(P ⊎ R)` at `G`'s sites
(`locatedAt_executionRaw_of_consumes`). Counting classes, on the ray-injective execution, under
`hMGU`. -/
theorem cut_mem_of_transport {Am Gm : IndexedBehaviour linearBase} (hAG : Apart Am.sites Gm.sites)
    {P R : RawConstellation signature} {M : StableSite → Prop}
    (hP : (Am.par Gm hAG).carrier P) (hPo : P.Objective) (hRo : R.Objective)
    (hU : (P.disjointUnion R).OneVariable) (hRloc : stableLocations.LocatedAt M selectStable R)
    (hGM : Apart Gm.sites M) (hN : ∃ N, (P.disjointUnion R).SupportBelow N)
    (hone : (P.disjointUnion R).AtMostOnePartner selectStable)
    (hcons : Consumes (P.disjointUnion R) (sitesUnion Am.sites M))
    (hφ : Am.neg.carrier (rayInjectiveExecutionRaw hMGU R selectStable)) :
    Gm.carrier (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable) := by
  have hpole := fun L => Locations.isPole_universeAt (Λ := stableLocations)
    (baseUniverse_linearConstellations selectStable) L
  have hPloc : stableLocations.LocatedAt (sitesUnion Am.sites Gm.sites) selectStable P := hP.1.2
  have hPRloc : stableLocations.LocatedAt (sitesUnion Gm.sites (sitesUnion Am.sites M)) selectStable
      (P.disjointUnion R) :=
    Locations.LocatedAt.disjointUnion
      (Locations.LocatedAt.mono (fun ℓ h => h.elim (fun h => .inr (.inl h)) .inl) hPloc)
      (Locations.LocatedAt.mono (fun ℓ h => .inr (.inr h)) hRloc)
  have hEloc : stableLocations.LocatedAt Gm.sites selectStable
      (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable) :=
    locatedAt_executionRaw_of_consumes hMGU hU hPRloc hcons
  have key : ∀ T, Gm.neg.carrier T → stableLocations.UniverseAt selectStable linearBase Gm.sites
      ((rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable).disjointUnion T) := by
    intro T hT
    have hTloc : stableLocations.LocatedAt Gm.sites selectStable T := hT.1.2
    have hTeloc : stableLocations.LocatedAt Gm.sites selectStable (eraseUnselected T) :=
      locatedAt_eraseUnselected_iff.mpr hTloc
    let φ := rayInjectiveExecutionRaw hMGU R selectStable
    -- `φ ⊎ T` is a test of `A ⅋ G`.
    have hW : stableLocations.UniverseAt selectStable linearBase (sitesUnion Am.sites Gm.sites)
        ((φ.disjointUnion T).disjointUnion P) :=
      hP.2 _ (Locations.pretensor_subset_tensorIn_universeAt
        (baseUniverse_linearConstellations selectStable) hAG (fun _ => Or.inl) (fun _ => Or.inr)
        (fun _ h => h.1) (fun _ h => h.1) _ ⟨φ, T, hφ, hT, rfl⟩)
    have e₁ : ((φ.disjointUnion T).disjointUnion P).PresentationEquiv
        ((φ.disjointUnion P).disjointUnion T) :=
      (RawConstellation.disjointUnion_assoc φ T P).trans
        (((RawConstellation.PresentationEquiv.refl φ).disjointUnion
          (RawConstellation.disjointUnion_comm T P)).trans
          (RawConstellation.disjointUnion_assoc φ P T).symm)
    have hW₂ := (universeAt_disjointUnion_eraseUnselected_iff (φ.disjointUnion P) T).mpr
      (((hpole _).congr e₁).mp hW)
    have hW₃ : stableLocations.UniverseAt selectStable linearBase (sitesUnion Am.sites Gm.sites)
        (φ.disjointUnion (P.disjointUnion (eraseUnselected T))) :=
      ((hpole _).congr (RawConstellation.disjointUnion_assoc _ _ _)).mp hW₂
    -- At most one partner for `(P ⊎ R) ⊎ T°`, site by site.
    have hPT : (P.disjointUnion (eraseUnselected T)).AtMostOnePartner selectStable :=
      RawConstellation.AtMostOnePartner.right hW₃.1.2.1
    have hone₃ : ((P.disjointUnion R).disjointUnion (eraseUnselected T)).AtMostOnePartner
        selectStable := by
      refine RawConstellation.AtMostOnePartner.disjointUnion_three hone hPT ?_ ?_
      · intro i t j u w w' hw hw'
        refine ⟨fun hd => ?_, fun hd => ?_⟩
        · obtain ⟨ℓ, hℓ, hat⟩ := site_of_rayRef hRloc hw hd.1
          obtain ⟨ℓ', hℓ', hat'⟩ := site_of_rayRef hTeloc hw' hd.2.1
          exact not_dual_of_apart (fun ℓ h₁ h₂ => hGM ℓ h₂ h₁) hℓ hℓ' hat hat' hd
        · obtain ⟨ℓ, hℓ, hat⟩ := site_of_rayRef hRloc hw hd.2.1
          obtain ⟨ℓ', hℓ', hat'⟩ := site_of_rayRef hTeloc hw' hd.1
          exact not_dual_of_apart hGM hℓ' hℓ hat' hat hd
      · intro i t j u k m v w w' hv hw hw' hd hd'
        obtain ⟨ℓ, -, hat⟩ := site_of_rayRef hPloc hv hd.1
        obtain ⟨ℓ₁, hℓ₁, hat₁⟩ := site_of_rayRef hRloc hw hd.2.1
        obtain ⟨ℓ₂, hℓ₂, hat₂⟩ := site_of_rayRef hTeloc hw' hd'.2.1
        have e₁ : ℓ = ℓ₁ := Classical.byContradiction fun hne =>
          Locations.not_dual_of_ne hat hat₁ hne hd
        have e₂ : ℓ = ℓ₂ := Classical.byContradiction fun hne =>
          Locations.not_dual_of_ne hat hat₂ hne hd'
        exact hGM ℓ₂ hℓ₂ (e₂ ▸ e₁ ▸ hℓ₁)
    have e₂ : ((P.disjointUnion R).disjointUnion (eraseUnselected T)).PresentationEquiv
        (R.disjointUnion (P.disjointUnion (eraseUnselected T))) :=
      ((RawConstellation.disjointUnion_comm P R).disjointUnion
        (RawConstellation.PresentationEquiv.refl _)).trans
        (RawConstellation.disjointUnion_assoc R P _)
    let Ls : StableSite → Prop := sitesUnion (sitesUnion Am.sites Gm.sites) M
    have hloc₃ : stableLocations.LocatedAt Ls selectStable
        (R.disjointUnion (P.disjointUnion (eraseUnselected T))) :=
      Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (fun _ => Or.inr) hRloc)
        (Locations.LocatedAt.disjointUnion (Locations.LocatedAt.mono (fun _ => Or.inl) hPloc)
          (Locations.LocatedAt.mono (fun _ h => .inl (.inr h)) hTeloc))
    obtain ⟨N, hN⟩ := hN
    obtain ⟨⟨⟨N', hN'⟩, -, hf₃⟩, -⟩ := hW₃
    have hsupp : ∃ K, (R.disjointUnion (P.disjointUnion (eraseUnselected T))).SupportBelow K :=
      ⟨_, RawConstellation.SupportBelow.disjointUnion (RawConstellation.SupportBelow.right hN)
        (RawConstellation.SupportBelow.right hN')⟩
    have hpair : stableLocations.LinearPair selectStable Ls R (P.disjointUnion (eraseUnselected T)) :=
      ⟨selectStable_opClosed, stableLocations_colourSeparated, hRo,
        RawConstellation.Objective.disjointUnion hPo (objective_eraseUnselected hTloc), hsupp,
        hone₃.of_presentationEquiv e₂, hloc₃⟩
    -- Back from `Ex(R)` to `R`: #292's execution invariance.
    have hf : (R.disjointUnion (P.disjointUnion (eraseUnselected T))).FiniteClasses selectStable :=
      (hpair.seesExecution_orthogonalFinClasses hMGU).mpr hf₃
    have hO : stableLocations.OrthogonalLinearAt selectStable Ls (P.disjointUnion R)
        (eraseUnselected T) :=
      ((hpole Ls).congr e₂.symm).mp ⟨⟨hsupp, hone₃.of_presentationEquiv e₂, hf⟩, hloc₃⟩
    -- Freezing, applied to the composed input `P ⊎ R` against `T°`.
    have hF := Locations.OrthogonalLinearAt.executionRaw hMGU selectStable_opClosed
      stableLocations_colourSeparated (RawConstellation.Objective.disjointUnion hPo hRo)
      (objective_eraseUnselected hTloc) hU hO
    exact (universeAt_disjointUnion_eraseUnselected_iff _ T).mp
      ⟨hF.1, Locations.LocatedAt.disjointUnion hEloc hTeloc⟩
  have hE : stableLocations.UniverseAt selectStable linearBase Gm.sites
      (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable) :=
    ((hpole _).congr (RawConstellation.disjointUnion_empty_right _)).mp
      (key _ (IndexedBehaviour.empty_mem baseUniverse_linearBase Gm.neg))
  rw [← negAt_negAt baseUniverse_linearBase Gm.isBehaviour]
  exact ⟨hE, fun T hT => ((hpole _).congr (RawConstellation.disjointUnion_comm _ _)).mp (key T hT)⟩

end Cut

end TranscendentalSyntax.MLL
