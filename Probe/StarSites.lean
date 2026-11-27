import Probe.ErasedMatching

/-!
# Research probe (#58, C3): the sites of stars up to `~E`, and relocated copies

**Never merged into main.** Part of the probe of review 29 on the R00 product and duplication
obstructions, branch `research/c3-r00-obstructions`. Tools for the proof of Theorem N2.

- **The rays of a star at an occurrence** are the rays at its references (`mem_rays_iff`).
- **Stars `~E` carry the same signed sites** (`EStar.signedSite`): a site ray `±ℓ(t)` of one star is
  matched by a site ray `±ℓ(t')` of the other, as `~E` keeps site rays up to renaming.
- **`~E` is a congruence for maps of rays** that keep plainness, fix plain rays and commute with
  renaming (`erasedEquivalent_mapRays`), as main has it for relocations.
- **Relocated copies**: copies relocated by two relocations with apart images are never `~E`
  (`EStar.relocate_ne`), and copies relocated by one relocation are `~E` only if the stars are
  (`EStar.of_relocate`), by main's `SiteRelocation.unterm`, which sends a relocated site ray back.
-/

namespace TranscendentalSyntax.MLL.R00Obstructions

open SourceStellar LocalisedStellar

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
    (single u).mapRays F = single (u.mapRays F) := by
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

/-- **Copies relocated by one relocation are `~E` only if the stars are.** -/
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

/-- **Copies relocated by two relocations with apart images are never `~E`**, when the first star
holds a site. -/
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

end TranscendentalSyntax.MLL.R00Obstructions
