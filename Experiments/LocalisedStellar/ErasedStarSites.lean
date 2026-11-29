import Experiments.LocalisedStellar.ErasedMatching

/-!
# The localised stellar model: the sites of stars up to `~E`, and relocated copies

Tools for Theorem N2 (`LocalisedStellar.UniformDuplicator`) on stars up to `~E` (`EStar`,
`LocalisedStellar.ErasedMatching`): their site rays, and the copies of a star relocated by a site
relocation. In the localised stellar model ((V0) in #58, C3), in its regime R00. Like the rest of
the model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as
printed; (c) stays the established reconstruction in the main library.

**What it proves**, in the namespace `TranscendentalSyntax.MLL.LocalisedStellar`, each with its
exact hypotheses:
- **The rays of a star at an occurrence** are the rays at its references: `mem_rays_iff o`, for an
  occurrence `o` of any `Φ`, `v ∈ List.ofFn (Φ.starAt o).2 ↔ ∃ p, Φ.rayRef o.val p = some v`; and
  those of a star with its rays mapped by `F` are the images (`mem_rays_mapRays`), those of
  `eraseStar s` the rays of `s` that are not plain (`mem_eraseStar`).
- **Stars `~E` carry the same signed sites** (`EStar.signedSite`): from `h : EStar s s'` and a site
  ray `siteRay b ℓ t` of `s`, some `siteRay b ℓ t'` is a ray of `s'`: the same sign and site, up to
  the payload. (One direction; `EStar.symm` gives the other.)
- **`~E` is a congruence for a map of rays** (`erasedEquivalent_mapRays`), for `F` that keeps
  plainness (`hP : ∀ t, PlainTerm (F t) ↔ PlainTerm t`), fixes the plain rays
  (`hF : ∀ t, PlainTerm t → F t = t`) and commutes with renaming (`hr`), as the model has it for
  relocations (`erasedEquivalent_relocate`). It applies to the main library's
  `SiteRelocation.unterm`, which sends a relocated site ray back (`plainTerm_unterm_iff`,
  `rename_unterm`; `unterm_ray_of_located`: a ray located at `L`, relocated and sent back, is
  itself).
- **Relocated copies.** For stars `s` and `s'` whose rays are located at `L` and at `L'` (`hs`,
  `hs'`):
  - copies relocated by one relocation `ρ` are `~E` only if the stars are:
    `EStar (s.mapRays ρ.ray) (s'.mapRays ρ.ray) → EStar s s'` (`EStar.of_relocate`);
  - copies relocated by two relocations with apart images,
    `hap : ∀ ℓ ℓ', L ℓ → L' ℓ' → ρ.map ℓ ≠ ρ'.map ℓ'`, are never `~E` when `s` has a site ray
    (`hsite`): `EStar (s.mapRays ρ.ray) (s'.mapRays ρ'.ray) → False` (`EStar.relocate_ne`).

**Source contract.** The localised stellar model of `LocalisedStellar.Core`, whose header states its
contract in full, in the regime R00: intrinsic polarity, the one-class pole, H3 and static
saturation, under the hypotheses H1–H4. Equality is `~E` (`ErasedEquivalent`), as N2 has it in agent
N's formulation (issuecomment-7223562759). These statements are about stars and constellations only:
no execution, so no `hMGU`.

**What is not claimed.**
- That `~E` stars carry the same payloads: only the signs and sites of their site rays
  (`EStar.signedSite`); their plain rays are erased.
- Anything about stars whose rays are not located (`EStar.of_relocate`, `EStar.relocate_ne`), or
  about other regimes: R00 is one of the regimes investigated (R00, R10, R01 and R11;
  `docs/phase-report-foundational.md`, §2.4). Nothing here claims that R00 is the correct
  interpretation of stellar resolution, or that these results hold for Eng–Seiller's calculus
  without qualification.
- A result of the sources: these are tools of #58's research for N2.

**The public surface.** All 11 declarations are public, as the promotion's map keeps them:
`mem_rays_iff`, `mem_rays_mapRays`, `mem_eraseStar`, `EStar.signedSite`, `single_mapRays`,
`erasedEquivalent_mapRays`, `plainTerm_unterm_iff`, `rename_unterm`, `unterm_ray_of_located`,
`EStar.of_relocate` and `EStar.relocate_ne`. No declaration of the module is private.

**Its place.** An experimental alternative (role X), in `Experiments`, as the rest of the model,
beside N2, its only use, as the promotion's map places it. The name says what it is about: the
probe's `StarSites`, renamed by the map.

**The records** (#58). Agent N stated and proved Theorem N2 by hand (issuecomment-7223562759); agent
L3 proved it in Lean, with these tools (issuecomment-7228250117). Review 32
(issuecomment-7235747978) decided to promote the R00 results; agent PP's package
(issuecomment-7236523004), review 33 (issuecomment-7236752909) and PP's addendum
(issuecomment-7237456343) set their names and contracts.

**Changes from the research proofs.** All 11 declarations of the probe `Probe/StarSites.lean` of
branch `research/c3-r00-obstructions` at 3af604e (blob d2508fd, unchanged since its one commit,
8d26758), with their statements and proofs unchanged but for the names: the probes' namespace
`MLL.R00Obstructions` is the model's, `MLL.LocalisedStellar`, and `single` is `singleStar`. Two
docstrings name the locatedness that `EStar.of_relocate` and `EStar.relocate_ne` ask for. The module
header is new.

**Imports.** `LocalisedStellar.ErasedMatching`, which owns `EStar`, `eStar_iff`, `StarRel`,
`eraseStar` and `singleStar`. Every other module that owns a declaration the proofs use is in its
import closure: in the model, `Core` (site rays), `Interface` (`rename_siteRay`), `Representation`
(relocated site rays), `PlainRayErasure`, `PlainSiteEquivalence` and `ErasureCongruence`; in the
main library, `StableRelocation` and `RelocationNaturality` (relocations and
`SiteRelocation.unterm`), and the stars and terms below them.

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar

/-! ## Rays of a star at an occurrence -/

theorem mem_rays_iff {Φ : RawConstellation signature} (o : Φ.Occurrence) {v : Term signature} :
    v ∈ List.ofFn (Φ.starAt o).2 ↔ ∃ p, Φ.rayRef o.val p = some v := by
  have hs : Φ o.val = some (Φ.starAt o) := (Option.some_get o.property).symm
  unfold RawConstellation.rayRef
  rw [hs]
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i.val, by simp [i.isLt]⟩
  · rintro ⟨p, hp⟩
    split at hp
    · next h => exact ⟨⟨p, h⟩, Option.some.inj hp⟩
    · cases hp

theorem mem_rays_mapRays {s : RawStar signature} {F : Term signature → Term signature}
    {v : Term signature} : v ∈ List.ofFn (s.mapRays F).2 ↔ ∃ r ∈ List.ofFn s.2, F r = v := by
  simp only [List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨s.2 i, ⟨i, rfl⟩, rfl⟩
  · rintro ⟨r, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩

/-! ## Stars `~E` carry the same signed sites -/

theorem mem_eraseStar {s : RawStar signature} {v : Term signature} :
    v ∈ List.ofFn (eraseStar s).2 ↔ v ∈ List.ofFn s.2 ∧ ¬ PlainTerm v := by
  show v ∈ List.ofFn (listStar _).2 ↔ _
  rw [ofFn_listStar, List.mem_filter]
  simp only [decide_eq_true_eq]

/-- **Stars `~E` carry the same signed sites**, up to their payloads. -/
theorem EStar.signedSite {s s' : RawStar signature} (h : EStar s s') {b : Bool} {ℓ : StableSite}
    {t : Term signature} (hm : siteRay b ℓ t ∈ List.ofFn s.2) :
    ∃ t', siteRay b ℓ t' ∈ List.ofFn s'.2 := by
  obtain ⟨π, ν, hπ⟩ := eStar_iff.mp h
  have hm' : siteRay b ℓ t ∈ List.ofFn (eraseStar s).2 := mem_eraseStar.mpr ⟨hm, siteRay_not_plain⟩
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm'
  have h1 := hπ i
  rw [hi, rename_siteRay] at h1
  rcases h1 with h1 | ⟨ℓ₁, ℓ₂, u, hu, h1, -⟩
  · refine ⟨Term.rename ν.forward t, ?_⟩
    have hm'' : (eraseStar s').2 (π.forward i) ∈ List.ofFn (eraseStar s').2 :=
      List.mem_ofFn.mpr ⟨_, rfl⟩
    rw [← h1] at hm''
    exact (mem_eraseStar.mp hm'').1
  · exact absurd (h1 ▸ plainTerm_unaryApp hu) siteRay_not_plain

/-! ## `~E` and maps of rays -/

theorem single_mapRays (u : RawStar signature) (F : Term signature → Term signature) :
    (singleStar u).mapRays F = singleStar (u.mapRays F) := by
  funext k
  show ([u][k]?).map _ = [u.mapRays F][k]?
  cases k with
  | zero => rfl
  | succ n => simp

/-- **`~E` is a congruence for a map of rays** that keeps plainness, fixes the plain rays and
commutes with renaming. -/
theorem erasedEquivalent_mapRays {F : Term signature → Term signature}
    (hP : ∀ t, PlainTerm (F t) ↔ PlainTerm t) (hF : ∀ t, PlainTerm t → F t = t)
    (hr : ∀ (π : VariablePermutation) t, Term.rename π.forward (F t) = F (Term.rename π.forward t))
    {X Y : RawConstellation signature} (h : ErasedEquivalent X Y) :
    ErasedEquivalent (X.mapRays F) (Y.mapRays F) := by
  show PlainSiteEquivalent _ _
  have e : ∀ Z : RawConstellation signature, erasePlain (Z.mapRays F) = (erasePlain Z).mapRays F :=
    fun Z => keepRays_mapRays_comm (fun t => not_congr (hP t)) Z
  rw [e, e]
  exact PlainSiteEquivalent.mapRays hF hr h

theorem plainTerm_unterm_iff (ρ : SiteRelocation) (t : Term signature) :
    PlainTerm (ρ.unterm t) ↔ PlainTerm t := by
  cases t with
  | var x => exact Iff.rfl
  | app h args =>
      cases h with
      | colour b f hf =>
          constructor
          · intro hp
            simp only [SiteRelocation.unterm] at hp
            cases hp
          · intro hp
            cases hp
      | plain f => exact Iff.rfl

theorem rename_unterm (ρ : SiteRelocation) (π : VariablePermutation) (t : Term signature) :
    Term.rename π.forward (ρ.unterm t) = ρ.unterm (Term.rename π.forward t) := by
  cases t with
  | var x => rfl
  | app h args =>
      cases h with
      | colour b f hf => rfl
      | plain f => rfl

/-- **A located ray, relocated and sent back, is itself.** -/
theorem unterm_ray_of_located {L : StableSite → Prop} (ρ : SiteRelocation) {r : Term signature}
    (hr : LocatedRay L r) : ρ.unterm (ρ.ray r) = r := by
  rcases hr with ⟨b, ℓ, t, -, -, rfl⟩ | hr
  · rw [relocate_siteRay, unterm_siteRay]
  · rw [SiteRelocation.ray_plain ρ hr, unterm_plain ρ hr]

/-! ## Relocated copies -/

/-- **Copies relocated by one relocation are `~E` only if the stars are**, for stars whose rays
are located (`hs`, `hs'`). -/
theorem EStar.of_relocate {s s' : RawStar signature} {ρ : SiteRelocation} {L L' : StableSite → Prop}
    (hs : ∀ v ∈ List.ofFn s.2, LocatedRay L v) (hs' : ∀ v ∈ List.ofFn s'.2, LocatedRay L' v)
    (h : EStar (s.mapRays ρ.ray) (s'.mapRays ρ.ray)) : EStar s s' := by
  have h' := erasedEquivalent_mapRays (F := ρ.unterm) (plainTerm_unterm_iff ρ)
    (fun _ ht => unterm_plain ρ ht) (rename_unterm ρ) h
  rw [single_mapRays, single_mapRays] at h'
  have back : ∀ u : RawStar signature, (∀ v ∈ List.ofFn u.2, LocatedRay L v ∨ LocatedRay L' v) →
      (u.mapRays ρ.ray).mapRays ρ.unterm = u := fun u hu => by
    obtain ⟨n, g⟩ := u
    show (⟨n, fun k => ρ.unterm (ρ.ray (g k))⟩ : RawStar signature) = ⟨n, g⟩
    congr 1
    funext k
    rcases hu (g k) (List.mem_ofFn.mpr ⟨k, rfl⟩) with hk | hk
    · exact unterm_ray_of_located ρ hk
    · exact unterm_ray_of_located ρ hk
  rwa [back s (fun v hv => .inl (hs v hv)), back s' (fun v hv => .inr (hs' v hv))] at h'

/-- **Copies relocated by two relocations with apart images are never `~E`**, for stars whose rays
are located (`hs`, `hs'`), when the first star holds a site. -/
theorem EStar.relocate_ne {s s' : RawStar signature} {ρ ρ' : SiteRelocation}
    {L L' : StableSite → Prop}
    (hs : ∀ v ∈ List.ofFn s.2, LocatedRay L v) (hs' : ∀ v ∈ List.ofFn s'.2, LocatedRay L' v)
    (hsite : ∃ b ℓ t, siteRay b ℓ t ∈ List.ofFn s.2)
    (hap : ∀ ℓ ℓ', L ℓ → L' ℓ' → ρ.map ℓ ≠ ρ'.map ℓ')
    (h : EStar (s.mapRays ρ.ray) (s'.mapRays ρ'.ray)) : False := by
  obtain ⟨b, ℓ, t, hm⟩ := hsite
  have hℓ : L ℓ := by
    rcases hs _ hm with ⟨b', ℓ', t', hℓ', -, e⟩ | hp
    · rw [(siteRay_inj e).2.1]; exact hℓ'
    · exact absurd hp siteRay_not_plain
  have hm₁ : siteRay b (ρ.map ℓ) t ∈ List.ofFn (s.mapRays ρ.ray).2 :=
    mem_rays_mapRays.mpr ⟨_, hm, relocate_siteRay ρ b ℓ t⟩
  obtain ⟨t', ht'⟩ := h.signedSite hm₁
  obtain ⟨r, hr, e⟩ := mem_rays_mapRays.mp ht'
  rcases hs' r hr with ⟨b'', ℓ'', u, hℓ'', -, rfl⟩ | hp
  · rw [relocate_siteRay] at e
    exact hap ℓ ℓ'' hℓ hℓ'' ((siteRay_inj e).2.1).symm
  · rw [SiteRelocation.ray_plain ρ' hp] at e
    exact siteRay_not_plain (e ▸ hp)

end TranscendentalSyntax.MLL.LocalisedStellar
