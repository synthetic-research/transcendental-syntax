import TranscendentalSyntax.RelocationNaturality

/-!
# A behaviour relocated, with a member that has a free coloured ray

A calibration of `RelocationNaturality` (#58, C3), in the stable sites of `StableRelocation`. The
relocation `ρ` is the shift past one conclusion, which moves the sites `(0, ε)` and `(0, l)` to
`(1, ε)` and `(1, l)` (`moved`). `L` is the set of sites of the first conclusion.

- **The behaviour** (`B`, `B_isBehaviourIn_and_mem`): the test `T = [−(0, ε)(X)]`, and `{T}^⊥`
  relative to the located universe at `L` over the normalising constellations with no variable
  ray, on sets of entries. It contains `M = [+(0, l)(X)]`, whose ray has no partner, so it is a free
  coloured ray of `M ⊎ T`: `T` and `M` have no link across (`T_M_noLinkAcross`), and each
  normalises alone.
- **Membership transports** (`relocated_B`, `relocated_M_mem`): the image of `{T}^⊥` is
  `{ρ(T)}^⊥` relative to the universe at the image of `L`, a behaviour there, and `ρ(M)` lies in it.
  This follows from `SiteRelocation.transport_normalisingEntriesAppAt`; no execution of the
  relocated pair is computed.
- **The member moved** (`relocated_M_not_mem`): `ρ(M) = [+(1, l)(X)]` is not located at `L`, so it is
  not in the universe at `L`, nor in `{T}^⊥`.
- **Entries up to `ρ`** (`relocated_entries`, `free_entry_renamed`): the entries of
  `ρ(M) ⊎ ρ(T)` are those of `M ⊎ T` renamed by `ρ`, with no linking hypothesis, and the
  renaming changes the star of the free ray, `[+(0, l)(X)]` to `[+(1, l)(X)]`, a different star up
  to α and reindexing. So the relocated entries are renamed, not equal.
- **A fixed test that `ρ` moves** (`fixed_test_fails`): `[+(0, ε)(X)]` is not dual to the test's
  ray `−(1, ε)(X)`, its relocation is, and the test is moved by `ρ`, so the hypothesis of
  `SiteRelocation.orthogonalFin_relocate_left_iff` fails. By hand, not proved here: the pair with no
  link has the two entries `[+(0, ε)(X)]` and `[−(1, ε)(X)]`, and the relocated pair one closed
  class with the entry `[]`, so `⊥^1` on sets of entries holds after moving one operand and not
  before.

Scope: the ray-injective reconstruction of ES2022's execution, which ES2022 Def 2.16 does not ask
for, under `hMGU`, on sets of entries. The universes are #290's located universes over a further
restriction (no variable ray), a reading of ES2022 §6's localised formulas, not printed in the
sources; the relocation is a reconstruction (#58's evidence label 6) of Def 5.5's conjugation, not
Def 6.1's relocation by an added star.
-/

namespace TranscendentalSyntax.MLL.RelocationNaturalityExamples

open SourceStellar SiteRelocation

/-! ## Sites, stars and constellations -/

/-- The address site `(0, ε)`. -/
def a : StableSite := .address (0, [])

/-- The address site `(0, l)`. -/
def g : StableSite := .address (0, [.left])

/-- The relocation: the shift past one conclusion. -/
abbrev ρ : SiteRelocation := shift 1

/-- The sites of the first conclusion. -/
def L : StableSite → Prop := fun ℓ => ℓ.index = 0

/-- **The shift moves the sites**: `(0, ε)` to `(1, ε)` and `(0, l)` to `(1, l)`. -/
theorem moved : ρ.map a = .address (1, []) ∧ ρ.map g = .address (1, [.left]) := by
  decide

/-- The star `[±ℓ(X)]`. -/
def starAt (b : Bool) (ℓ : StableSite) : RawStar signature := ⟨1, fun _ => stableRay b ℓ⟩

/-- The constellation of the one star `[±ℓ(X)]`. -/
def single (b : Bool) (ℓ : StableSite) : RawConstellation signature :=
  RawConstellation.ofList [starAt b ℓ]

/-- **The test** `[−(0, ε)(X)]`. -/
def T : RawConstellation signature := single false a

/-- **The member** `[+(0, l)(X)]`: its ray has no partner in `T`, so it stays free. -/
def M : RawConstellation signature := single true g

theorem single_ray {b : Bool} {ℓ : StableSite} {i : Nat} (r : IndexedRay (single b ℓ) i) :
    r.value = stableRay b ℓ := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have hs : single b ℓ 0 = some (starAt b ℓ) := rfl
    have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    exact IndexedRay.value_eq_of_position r ⟨1, (starAt b ℓ).2, hs, ⟨r.index.val, hc ▸ r.index.isLt⟩⟩
      rfl
  · have hf := r.found
    rw [show single b ℓ i = none from List.getElem?_eq_none (by simp; omega)] at hf
    cases hf

/-- **One star alone has no link**: its one ray is not dual to itself. -/
theorem single_unlinked {b : Bool} {ℓ : StableSite}
    (d : DependencyEdge (single b ℓ) selectStable) : False := by
  have hd := d.dual
  rw [single_ray d.left, single_ray d.right] at hd
  have hb := (dual_stableRay_iff.mp hd).2.2.1
  cases b <;> cases hb

theorem single_locatedAt {L' : StableSite → Prop} {b : Bool} {ℓ : StableSite} (h : L' ℓ) :
    stableLocations.LocatedAt L' selectStable (single b ℓ) := fun r _ =>
  ⟨ℓ, h, (single_ray r).symm ▸ stableRay_at b ℓ⟩

theorem single_noVariableRay {b : Bool} {ℓ : StableSite} : NoVariableRay (single b ℓ) :=
  fun r => by
    rw [single_ray r]
    exact ⟨_, _, rfl⟩

theorem T_at : stableLocations.LocatedAt (fun ℓ => ℓ = a) selectStable T :=
  single_locatedAt (L' := fun ℓ => ℓ = a) (b := false) (ℓ := a) rfl

theorem M_at : stableLocations.LocatedAt (fun ℓ => ℓ = g) selectStable M :=
  single_locatedAt (L' := fun ℓ => ℓ = g) (b := true) (ℓ := g) rfl

theorem T_atL : stableLocations.LocatedAt L selectStable T :=
  single_locatedAt (rfl : a.index = 0)

theorem M_atL : stableLocations.LocatedAt L selectStable M :=
  single_locatedAt (rfl : g.index = 0)

theorem T_M_noVariableRay : NoVariableRay (T.disjointUnion M) :=
  NoVariableRay.disjointUnion single_noVariableRay single_noVariableRay

theorem M_T_noVariableRay : NoVariableRay (M.disjointUnion T) :=
  NoVariableRay.disjointUnion single_noVariableRay single_noVariableRay

theorem T_sitePrefixed : SitePrefixed T := SitePrefixed.of_locatedAt T_atL

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

theorem single_normalisingEntries {b : Bool} {ℓ : StableSite} :
    NormalisingEntries hMGU selectStable (single b ℓ) := by
  refine ⟨[Quotient.mk _ (starAt b ℓ)], fun _ ⟨d, hd⟩ => ?_⟩
  rw [← hd, rayInjectiveExecution_unlinked hMGU single_unlinked d]
  exact List.mem_map_of_mem
    (List.mem_of_getElem? (i := ((unlinkedCensus single_unlinked).forward d).val)
      (Option.some_get _).symm)

/-! ## The behaviour `{T}^⊥` at the first conclusion's sites -/

/-- The located universe at `L`, over the normalising constellations with no variable ray. -/
abbrev U : PreBehaviour signature :=
  stableLocations.UniverseAt selectStable (NormalisingEntriesApp hMGU) L

/-- Its relation `O_L`. -/
abbrev O : RawConstellation signature → RawConstellation signature → Prop :=
  stableLocations.OrthogonalAt selectStable (NormalisingEntriesApp hMGU) L

theorem single_mem {b : Bool} {ℓ : StableSite} (h : L ℓ) : U hMGU (single b ℓ) :=
  ⟨⟨single_normalisingEntries hMGU, single_noVariableRay⟩, single_locatedAt h⟩

/-- **`T` and `M` have no link across**: they are at the distinct sites `(0, ε)` and `(0, l)`. -/
theorem T_M_noLinkAcross : T.NoLinkAcross M selectStable :=
  Locations.LocatedAt.noLinkAcross (L₁ := fun ℓ => ℓ = a) (L₂ := fun ℓ => ℓ = g)
    (fun _ h₁ h₂ => absurd (h₁.symm.trans h₂) (by decide)) T_at M_at

theorem T_M_mem : O hMGU T M :=
  ⟨⟨normalisingEntries_disjointUnion hMGU T_M_noLinkAcross (single_normalisingEntries hMGU)
      (single_normalisingEntries hMGU),
    T_M_noVariableRay⟩, T_atL.disjointUnion M_atL⟩

/-- **The behaviour `{T}^⊥`**, relative to `U` at `L`. -/
def B : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (U hMGU) (O hMGU) fun Ψ => Ψ = T

/-- **It is a behaviour, and `M`, with its free coloured ray, is a member.** -/
theorem B_isBehaviourIn_and_mem :
    PreBehaviour.IsBehaviourIn (U hMGU) (O hMGU) (B hMGU) ∧ B hMGU M :=
  ⟨⟨_, fun Ψ (e : Ψ = T) => e ▸ single_mem hMGU (rfl : a.index = 0), rfl⟩,
    single_mem hMGU (rfl : g.index = 0), fun Ψ (e : Ψ = T) => e ▸ T_M_mem hMGU⟩

/-! ## Relocated -/

/-- **A star `[±ℓ(X)]`, relocated, is `[±ρ(ℓ)(X)]`.** -/
theorem relocate_single (b : Bool) (ℓ : StableSite) :
    ρ.relocate (single b ℓ) = single b (ρ.map ℓ) := by
  show (RawConstellation.ofList [starAt b ℓ]).mapRays ρ.ray = _
  rw [RawConstellation.mapRays_ofList]
  show RawConstellation.ofList [⟨1, fun _ => ρ.ray (stableRay b ℓ)⟩] = _
  rw [ρ.ray_stableRay]
  rfl

/-- **The image of `{T}` is `{ρ(T)}`.** -/
theorem image_T : PreBehaviour.image ρ.relocate (fun Ψ => Ψ = T) = fun Ψ => Ψ = ρ.relocate T :=
  funext fun _ => propext ⟨fun ⟨_, e, e'⟩ => e' ▸ e ▸ rfl, fun e => ⟨T, rfl, e.symm⟩⟩

/-- **The relocated behaviour is `{ρ(T)}^⊥` relative to `U` at the image of `L`**, and it is a
behaviour there. -/
theorem relocated_B :
    PreBehaviour.image ρ.relocate (B hMGU) =
        PreBehaviour.orthogonalIn
          (stableLocations.UniverseAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L))
          (stableLocations.OrthogonalAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L))
          (fun Ψ => Ψ = ρ.relocate T) ∧
      PreBehaviour.IsBehaviourIn
        (stableLocations.UniverseAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L))
        (stableLocations.OrthogonalAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L))
        (PreBehaviour.image ρ.relocate (B hMGU)) := by
  have hT := transport_normalisingEntriesAppAt ρ hMGU L
  refine ⟨?_, hT.isBehaviourIn_image (B_isBehaviourIn_and_mem hMGU).1⟩
  rw [← image_T, hT.orthogonalIn_image fun Ψ (e : Ψ = T) => e ▸ T_sitePrefixed]
  rfl

/-- **Membership transports, for the member with a free coloured ray**: `ρ(M)` lies in
`{ρ(T)}^⊥` at the image of `L`, by the transport alone, with no computation of an execution. -/
theorem relocated_M_mem :
    PreBehaviour.orthogonalIn
      (stableLocations.UniverseAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L))
      (stableLocations.OrthogonalAt selectStable (NormalisingEntriesApp hMGU) (ρ.imageSites L))
      (fun Ψ => Ψ = ρ.relocate T) (ρ.relocate M) := by
  have h := (transport_normalisingEntriesAppAt ρ hMGU L).mem_orthogonalIn_image_iff
    (A := fun Ψ => Ψ = T) (fun Ψ (e : Ψ = T) => e ▸ T_sitePrefixed)
    (single_mem hMGU (b := true) (rfl : g.index = 0))
  rw [image_T] at h
  exact h.mpr (B_isBehaviourIn_and_mem hMGU).2

/-- **The free ray moved**: `ρ(M)` is `[+(1, l)(X)]`, which is not located at the first
conclusion's sites, so `ρ(M)` is not in `U` at `L`, nor in `{T}^⊥`. The relocation changes the
member; only its relocated behaviour contains it. -/
theorem relocated_M_not_mem : ¬ U hMGU (ρ.relocate M) := by
  rintro ⟨-, hloc⟩
  rw [show ρ.relocate M = single true (ρ.map g) from relocate_single true g] at hloc
  obtain ⟨ℓ, hL, hat⟩ := hloc (i := 0) ⟨1, (starAt true (ρ.map g)).2, rfl, 0⟩
    (Or.inl ⟨ρ.map g, rfl⟩)
  obtain ⟨e, -⟩ := at_colouredBy_iff.mp hat
  have hℓ : ℓ = ρ.map g := (StableSite.colour_injective e).symm
  subst hℓ
  exact absurd hL (by show ¬ ((ρ.map g).index = 0); decide)

/-- **On entries, `Ex(ρ(M) ⊎ ρ(T))` is `Ex(M ⊎ T)` renamed by `ρ`**, the free ray `+(0, l)(X)`
included, with no linking hypothesis. -/
theorem relocated_entries (s : UnorderedAlphaStar signature) :
    rayInjectiveExecutionEntries hMGU ((ρ.relocate M).disjointUnion (ρ.relocate T)) selectStable s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU (M.disjointUnion T) selectStable t ∧
        UnorderedAlphaStar.mapFullHeads ρ.heads t = s := by
  rw [← relocate_disjointUnion]
  exact ρ.entries_relocate hMGU (SitePrefixed.of_locatedAt (M_atL.disjointUnion T_atL))
    M_T_noVariableRay.unlinkedApplications s

/-- **The renaming changes the entry of the free ray**: `[+(0, l)(X)]` goes to `[+(1, l)(X)]`, a
different star up to α and reindexing. So the entries of a relocated pair with a free coloured ray
are those of the pair renamed, not the same. -/
theorem free_entry_renamed :
    UnorderedAlphaStar.mapFullHeads ρ.heads (Quotient.mk _ (starAt true g)) =
        Quotient.mk _ (starAt true (ρ.map g)) ∧
      (Quotient.mk _ (starAt true g) : UnorderedAlphaStar signature) ≠
        Quotient.mk _ (starAt true (ρ.map g)) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [UnorderedAlphaStar.mapFullHeads_mk]
    refine congrArg (Quotient.mk _) (congrArg (Sigma.mk 1) (funext fun _ => ?_))
    show ρ.heads.term (stableRay true g) = stableRay true (ρ.map g)
    rw [← ray_eq_heads, ray_stableRay]
  · obtain ⟨_, π, hπ⟩ := Quotient.exact h
    have h0 := hπ (⟨0, Nat.one_pos⟩ : Fin 1)
    unfold starAt stableRay colouredBy at h0
    injection h0 with hh
    injection hh with _ hc
    exact absurd (StableSite.colour_injective hc) (by decide)

/-! ## One operand against a fixed test -/

/-- **Moving one operand against a test that `ρ` moves too is not natural.** `[+(0, ε)(X)]` has no
link with the test `[−(1, ε)(X)]`, at the image of its site; relocated by `ρ`, it has one. So the
naive `O(ρ Φ, Ψ) ↔ O(Φ, Ψ)` would compare a pair with no link and a pair with one link. The
statement proved (`SiteRelocation.orthogonalFin_relocate_left_iff` and its siblings) asks that `ρ`
leave the test unmoved, which fails here: the test's site `(1, ε)` is moved to `(2, ε)`. -/
theorem fixed_test_fails :
    ¬ Dual selectStable (stableRay true a) (stableRay false (ρ.map a)) ∧
      Dual selectStable (ρ.ray (stableRay true a)) (stableRay false (ρ.map a)) ∧
      ρ.relocate (single false (ρ.map a)) ≠ single false (ρ.map a) := by
  refine ⟨fun h => absurd (dual_stableRay_iff.mp h).2.2.2 (by decide), ?_, fun h => ?_⟩
  · rw [ray_stableRay]
    exact dual_stableRay_iff.mpr ⟨⟨_, rfl⟩, ⟨_, rfl⟩, rfl, rfl⟩
  · rw [relocate_single] at h
    have h0 := congrFun h 0
    unfold single starAt at h0
    simp only [RawConstellation.ofList, List.getElem?_cons_zero, Option.some.injEq,
      Sigma.mk.injEq, heq_eq_eq, true_and] at h0
    have h1 := congrFun h0 0
    unfold stableRay colouredBy at h1
    injection h1 with hh
    injection hh with _ hc
    exact absurd (StableSite.colour_injective hc) (by decide)

end TranscendentalSyntax.MLL.RelocationNaturalityExamples
