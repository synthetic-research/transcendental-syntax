import Probe.V0SequentSoundness
import Probe.V0SelC

/-!
# Probe (experiment only, #58 C3): (V0) under all colours, and the source's disjointness

A source-fidelity study of (V0) against ES2022 (arXiv 2207.08465v1). Its default selection is all
colours (p. 45, after Def 5.1), and its connectives (Defs 5.15–5.18) are stated for behaviours
disjoint in the sense of Def 5.14, through Def 3.15's shared variables.

**Level 1: the selection inside `𝒰ᵒ`** (`sameLinks_all`, `OUall_eq`, `OOneAll_eq`, `onegAll_eq`,
`ointerpAll_eq`, `osequentAll_eq`). On `𝒰ᵒ` every coloured ray carries its site's colour and
padding carries none, so all colours and `selectStable` give the same links, the same linear base
and the same class count. Hence the same `OU`, `OOneAt`, `oneg`, `Ωᵒ`, interpretation, tests and
sequent behaviours, as equalities of predicates, and the probes' results transfer
(`sequent_osequentAll`, `identity_osequentAll`, `typed_realisedAll`, `mistyped_rejectedAll`).
This is invariance inside one universe; it says nothing about larger ones.

**Def 3.15, bracketed** (`SharedStrict`, `SharedWeak`). The strictest reading asks for nonempty,
vertex-simple edge paths from each side that land on the variable's own ray. The weakest asks for
a variable of a star that each side reaches, its own side by the empty path. Strict sharing is
weak sharing (`SharedStrict.weak`), and both grow with the colours (`SharedStrict.mono`,
`SharedWeak.mono`). With no colour nothing is shared (`not_sharedWeak_none`), so an existential
reading of Def 5.14's `C′` would make it vacuous.

**Level 2: larger universes.** Equal links on the constellations of `𝒰ᵒ` do not give equal
orthogonals in a larger universe, which supplies new tests.
- **`𝒰ᵒ` itself, negations at each operand's sites** (`disjoint_of_apart`,
  `tensor_operands_disjoint`, `par_operands_disjoint`, `conclusions_disjoint`, `basis_disjoint`).
  Constellations at apart sites have no link across, so they share no variable even in the
  weakest reading, for every selection: Def 5.14 holds at every connective of the interpretation.
- **The joint universe of the axiom's two sites, #298's template** (`junk_joint_test`,
  `freeTest_joint`, `joint_axiom_not_disjoint`, `wire_not_gpar`). `𝒰ᵒ_{u,v}` holds tests of `Xᵢ`
  at `u` that sit at `v`. With Def 5.18's negations taken there (#298's global par), Def 5.14
  fails for the axiom's tensor operands, and the wire is not in the par.
- **All constellations** (`junk_test`, `axiom_tests_not_disjoint`, `axiom_members_not_disjoint`,
  `atoms_tests_not_disjoint`, `onegU_of_oneg`). Over all constellations, all colours, counting
  classes, the counterpart `Ωᵘ_i(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥` has the test
  `[−u(X), −v(X)] ⊎ [+v(X)]` at `u`. It shares a variable, in the strictest reading, with a member
  and with a test at `v`. So for `⊢ Xᵢ, Xᵢ^⊥` neither the pair Def 5.18 names nor the pair its
  tensor needs is disjoint, in every reading of the bracket, for every `C′` selecting the site
  colours; likewise for the tests of two positive atoms.
- **Free `±c` rays, `ProbeV0SelC`** (`selc_tests_not_disjoint`, `selc_atoms_disjoint`). The atoms
  are disjoint; the pair that fails in `par_atoms_empty` is their tests, linked through `c`.
- **Address-disciplined colours** (`AddrLocated`, `addr_noLinkAcross`, `addr_disjoint`). Rays
  `±k(ℓ°(t))`, `k ∈ {c, t}`, with the address symbol `ℓ°` of a site of the location, never link
  across apart locations, for every selection, unlike the free `±c(t)` of `ProbeV0SelC`.

**Level 3, one item: Def 6.1's printed adapter** (`printed_adapter_fails`):
`Ωᵒ_i(ℓ) + φ ≠ Ωᵒ_i(ℓ′)` for every star `φ` and `ℓ ≠ ℓ′`.

Scope: (V0) in the reconstructed objective-instance universe `𝒰ᵒ`, its counterpart over all
constellations and in the joint universe; counting classes, the library's ray-injective
execution, stable sites. Def 3.15 is formalised here in two readings, not in the library. Not
ES2022 as printed. (V0) is experimental; (c) is the established reconstruction.
-/

namespace TranscendentalSyntax.MLL.ProbeV0Colour

open SourceStellar AtomSeparationExamples ProbeB2 ProbeV0 ProbeV0Obj ProbeV0C ProbeV0Tree
  ProbeV0Nested ProbeV0Generic ProbeV0Transport ProbeV0Ident ProbeV0Contraction ProbeV0Partitions
  ProbeV0SoundnessScope LocatedOneClassConnectivesExamples LocatedOneClassSoundnessExamples

/-! ## Q0. On `𝒰ᵒ`, all colours give the links of the site colours -/

section Congruence

/-- **All colours**, either polarity: ES2022's default selection (p. 45, after Def 5.1). -/
def allSel : Bool → Nat → Prop := fun _ _ => True

/-- **On a ray of `𝒰ᵒ`, a site colour is selected exactly when some colour is**: a site ray
`±ℓ(t)` carries its site's colour and no other, and padding carries none. -/
theorem hasSel_iff {L : StableSite → Prop} {x : Term signature} (h : ObjAt L x) :
    HasSelectedColour selectStable x ↔ HasSelectedColour allSel x := by
  rcases h with ⟨b, ℓ, t, -, ht, rfl⟩ | hp
  · unfold ray
    rw [ProbeV0SelC.hasSel_colouredBy ht, ProbeV0SelC.hasSel_colouredBy ht]
    exact ⟨fun _ => trivial, fun _ => ⟨ℓ, rfl⟩⟩
  · exact ⟨fun h => absurd h (plain_not_selected hp), fun h => absurd h (plain_not_selected hp)⟩

/-- **The same links.** On a constellation whose rays are objective at `L` or padding, the site
colours and all colours make the same pairs of rays dual. -/
theorem sameLinks_all {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : OLocated L Φ) : Φ.SameLinks selectStable allSel := fun r s => by
  have hr := hasSel_iff (h _ _ _ r.rayRef_eq)
  have hs := hasSel_iff (h _ _ _ s.rayRef_eq)
  exact ⟨fun ⟨h1, h2, h3⟩ => ⟨hr.mp h1, hs.mp h2, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨hr.mpr h1, hs.mpr h2, h3⟩⟩

theorem singleClass_all_iff {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : OLocated L Φ) : Φ.SingleClass selectStable ↔ Φ.SingleClass allSel :=
  ⟨ProbeV0SelC.singleClass_of_sameLinks (sameLinks_all h),
    ProbeV0SelC.singleClass_of_sameLinks (RawConstellation.SameLinks.symm (sameLinks_all h))⟩

/-- **`𝒰ᵒ_L` for all colours**: the all-colour linear base, every ray objective at `L` or padding. -/
def OUall (L : StableSite → Prop) : PreBehaviour signature :=
  fun Φ => LinearConstellations allSel Φ ∧ OLocated L Φ

/-- **`O¹` for all colours.** -/
def OOneAll (L : StableSite → Prop) (X Y : RawConstellation signature) : Prop :=
  OUall L (X.disjointUnion Y) ∧ (X.disjointUnion Y).SingleClass allSel

/-- **The negation for all colours.** -/
def onegAll (L : StableSite → Prop) (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonalIn (OUall L) (OOneAll L) A

theorem OUall_iff {L : StableSite → Prop} {Φ : RawConstellation signature} :
    OUall L Φ ↔ OU L Φ :=
  ⟨fun h => ⟨ProbeV0SelC.linear_of_sameLinks
      (RawConstellation.SameLinks.symm (sameLinks_all h.2)) h.1, h.2⟩,
    fun h => ⟨ProbeV0SelC.linear_of_sameLinks (sameLinks_all h.2) h.1, h.2⟩⟩

/-- **Q0: the universe is the same.** -/
theorem OUall_eq (L : StableSite → Prop) : OUall L = OU L :=
  funext fun _ => propext OUall_iff

theorem OOneAll_iff {L : StableSite → Prop} {X Y : RawConstellation signature} :
    OOneAll L X Y ↔ OOneAt L X Y :=
  ⟨fun h => ⟨OUall_iff.mp h.1, (singleClass_all_iff h.1.2).mpr h.2⟩,
    fun h => ⟨OUall_iff.mpr h.1, (singleClass_all_iff h.1.2).mp h.2⟩⟩

/-- **Q0: orthogonality is the same.** -/
theorem OOneAll_eq (L : StableSite → Prop) : OOneAll L = OOneAt L :=
  funext fun _ => funext fun _ => propext OOneAll_iff

/-- **Q0: the negation is the same.** -/
theorem onegAll_eq (L : StableSite → Prop) : onegAll L = oneg L := by
  funext A
  unfold onegAll oneg
  rw [OUall_eq, OOneAll_eq]

theorem onegAll_app (L : StableSite → Prop) (A : PreBehaviour signature) :
    onegAll L A = oneg L A := by
  rw [onegAll_eq]

/-- **`Ωᵒ_i` for all colours.** -/
def OΩall (i : Nat) (ℓ : StableSite) : PreBehaviour signature :=
  onegAll (· = ℓ) (onegAll (· = ℓ) (gens i ℓ))

theorem OΩall_eq (i : Nat) (ℓ : StableSite) : OΩall i ℓ = OΩ i ℓ := by
  unfold OΩall OΩ
  rw [onegAll_app, onegAll_app]

/-- `(A ⊙ B)^⊥⊥` for all colours. -/
def oitensorAll (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    PreBehaviour signature :=
  onegAll (sitesUnion L₁ L₂) (onegAll (sitesUnion L₁ L₂) (A.pretensor B))

theorem oitensorAll_eq (L₁ L₂ : StableSite → Prop) (A B : PreBehaviour signature) :
    oitensorAll L₁ L₂ A B = oitensor L₁ L₂ A B := by
  unfold oitensorAll oitensor
  rw [onegAll_app, onegAll_app]

/-- **The interpretation for all colours**, clause by clause `ointerp`. -/
def ointerpAll : Formula → SequentVertex → PreBehaviour signature
  | .atom i, w => OΩall i (.address w)
  | .negAtom i, w => onegAll (addressSite w) (OΩall i (.address w))
  | .tensor a b, w => oitensorAll (formulaSites a (child w .left))
      (formulaSites b (child w .right)) (ointerpAll a (child w .left))
      (ointerpAll b (child w .right))
  | .par a b, w => onegAll (sitesUnion (formulaSites a (child w .left))
        (formulaSites b (child w .right)))
      (oitensorAll (formulaSites a (child w .left)) (formulaSites b (child w .right))
        (onegAll (formulaSites a (child w .left)) (ointerpAll a (child w .left)))
        (onegAll (formulaSites b (child w .right)) (ointerpAll b (child w .right))))

/-- **Q0: the interpretation is the same**, for every formula at every address. -/
theorem ointerpAll_eq : ∀ (C : Formula) (w : SequentVertex), ointerpAll C w = ointerp C w
  | .atom i, w => OΩall_eq i _
  | .negAtom i, w => by
      show onegAll _ (OΩall i _) = oneg _ (OΩ i _)
      rw [onegAll_app, OΩall_eq]
  | .tensor a b, w => by
      show oitensorAll _ _ (ointerpAll a _) (ointerpAll b _) =
        oitensor _ _ (ointerp a _) (ointerp b _)
      rw [oitensorAll_eq, ointerpAll_eq a, ointerpAll_eq b]
  | .par a b, w => by
      show onegAll _ (oitensorAll _ _ (onegAll _ (ointerpAll a _)) (onegAll _ (ointerpAll b _))) =
        oneg _ (oitensor _ _ (oneg _ (ointerp a _)) (oneg _ (ointerp b _)))
      rw [oitensorAll_eq, onegAll_app, onegAll_app, onegAll_app, ointerpAll_eq a, ointerpAll_eq b]

def oitestsAll (C : Formula) (w : SequentVertex) : PreBehaviour signature :=
  onegAll (formulaSites C w) (ointerpAll C w)

theorem oitestsAll_eq (C : Formula) (w : SequentVertex) : oitestsAll C w = oitests C w := by
  unfold oitestsAll oitests
  rw [onegAll_app, ointerpAll_eq]

def oplacedTestsAll : Placement → PreBehaviour signature
  | [] => fun Φ => Φ = emptyConstellation signature
  | (C, w) :: Θ => (oitestsAll C w).pretensor (oplacedTestsAll Θ)

theorem oplacedTestsAll_eq : ∀ Θ : Placement, oplacedTestsAll Θ = oplacedTests Θ
  | [] => rfl
  | (C, w) :: Θ => by
      show (oitestsAll C w).pretensor (oplacedTestsAll Θ) = (oitests C w).pretensor (oplacedTests Θ)
      rw [oitestsAll_eq, oplacedTestsAll_eq Θ]

/-- **`⟦⊢ Γ⟧` for all colours.** -/
def osequentAll (Γ : List Formula) : PreBehaviour signature :=
  onegAll (placedSites (rootPlacement Γ 0)) (oplacedTestsAll (rootPlacement Γ 0))

/-- **Q0: the sequent behaviours are the same.** -/
theorem osequentAll_eq (Γ : List Formula) : osequentAll Γ = osequent Γ := by
  unfold osequentAll osequent
  rw [onegAll_app, oplacedTestsAll_eq]

/-- **`⟦Xᵢ⟧_u ⅋ ⟦Xⱼ^⊥⟧_v` for all colours** (`oaxiomPar`). -/
def oaxiomParAll (i j : Nat) (u v : SequentVertex) : PreBehaviour signature :=
  onegAll (placedSites [(.atom i, u), (.negAtom j, v)])
    ((onegAll (addressSite u) (OΩall i (.address u))).pretensor
      ((onegAll (addressSite v) (onegAll (addressSite v) (OΩall j (.address v)))).pretensor
        fun Φ => Φ = emptyConstellation signature))

theorem oaxiomParAll_eq (i j : Nat) (u v : SequentVertex) :
    oaxiomParAll i j u v = oaxiomPar i j u v := by
  unfold oaxiomParAll oaxiomPar otests otestsNeg
  rw [OΩall_eq, OΩall_eq]
  simp only [onegAll_app]

/-- **Cut-free MIX-free MLL soundness transfers to all colours.** -/
theorem sequent_osequentAll {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) :
    osequentAll Γ d.oneVehicle := by
  rw [osequentAll_eq]
  exact ProbeV0SequentSoundness.sequent_osequent d hm

/-- **Identity transfers to all colours**, for every formula. -/
theorem identity_osequentAll (C : Formula) :
    osequentAll [C, C.dual] (idVehicle C r₀ (swapRel 0 1)) := by
  rw [osequentAll_eq]
  exact ProbeV0SequentSoundness.identity_osequent_seq C

/-- **The typed axiom is realised for all colours.** -/
theorem typed_realisedAll {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    oaxiomParAll i i u v (wire u v) := by
  rw [oaxiomParAll_eq]
  exact typed_realised huv i

/-- **The mistyped axiom is rejected for all colours.** -/
theorem mistyped_rejectedAll {u v : SequentVertex} (huv : u ≠ v) {i j : Nat} (hij : i ≠ j) :
    ¬ oaxiomParAll i j u v (wire u v) := by
  rw [oaxiomParAll_eq]
  exact mistyped_rejectedO huv hij

end Congruence


/-! ## Def 3.15, in its strictest and its weakest reading

ES2022 Def 3.15 (p. 28): `acc^A_{Φω}(X^i_j, Φ)` "when there is an edge path `e₁, …, eₙ` in
`𝔇[Φω; A]` from some `φ ∈ Φ` to `Φω[i]` such that `ℓ(eₙ) = r ⋈ r′` with `r′ ∈ Φω[i]` and
`X ∈ vars(r′)`", and `X^i_j ∈ Φ₁ ⋒_A Φ₂` when both sides access it in `Φ₁ ⊎ Φ₂`. The printed
text leaves open whether an edge path may repeat stars, whether `r′` is the ray `j`, and whether a
star accesses its own variables. The two readings below bracket these choices: a variable shared
in the strictest reading is shared in every reading, and one not shared in the weakest is shared in
none. The stars of `Φ₁` are the even ones of `Φ₁ ⊎ Φ₂`. -/

section Shared

variable {σ : Signature}

/-- An edge of `𝔇[Ψ; S]`: the ray `e.1` linked to the ray `e.2`, each a (star, position). -/
abbrev Edge := (Nat × Nat) × (Nat × Nat)

/-- **An edge path of `𝔇[Ψ; S]` from the star `s`**: each edge links its two rays and leaves the
star the previous edge entered. -/
def EdgePath (Ψ : RawConstellation σ) (S : Bool → Nat → Prop) : Nat → List Edge → Prop
  | _, [] => True
  | s, e :: es => e.1.1 = s ∧ Ψ.LinkedRefs S e.1 e.2 ∧ EdgePath Ψ S e.2.1 es

/-- The stars a path visits, its start first. -/
def pathStars (s : Nat) (es : List Edge) : List Nat := s :: es.map fun e => e.2.1

/-- **`acc`, strictest reading**: a nonempty edge path through pairwise distinct stars, from a star
on `side`, whose last edge lands on the ray `e` itself. -/
def AccStrict (Ψ : RawConstellation σ) (S : Bool → Nat → Prop) (side : Nat → Prop)
    (e : Nat × Nat) : Prop :=
  ∃ s es, side s ∧ EdgePath Ψ S s es ∧ (es.getLast?).map Prod.snd = some e ∧
    (pathStars s es).Nodup

/-- **`X^i_j ∈ Φ₁ ⋒_S Φ₂`, strictest reading**: a variable `x` of the ray `e = (i, j)` of
`Φ₁ ⊎ Φ₂` that each side accesses in the strictest reading. -/
def SharedStrict (Φ₁ Φ₂ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∃ (e : Nat × Nat) (x : Nat) (r : Term σ), (Φ₁.disjointUnion Φ₂).rayRef e.1 e.2 = some r ∧
    r.HasVar x ∧ AccStrict (Φ₁.disjointUnion Φ₂) S (fun n => n % 2 = 0) e ∧
    AccStrict (Φ₁.disjointUnion Φ₂) S (fun n => n % 2 = 1) e

/-- **A shared variable, weakest reading**: a variable of a star that a star of each side reaches,
its own side by the empty path. -/
def SharedWeak (Φ₁ Φ₂ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∃ (i x : Nat), (∃ p r, (Φ₁.disjointUnion Φ₂).rayRef i p = some r ∧ r.HasVar x) ∧
    (∃ o, o % 2 = 0 ∧ (Φ₁.disjointUnion Φ₂).LinkReach S o i) ∧
    (∃ o, o % 2 = 1 ∧ (Φ₁.disjointUnion Φ₂).LinkReach S o i)

/-- **Def 5.14, for a reading `share` of Def 3.15 and the colours `S` (its `C′`)**: no member of
`A` shares a variable with a member of `B`. -/
def Disjoint315 (share : RawConstellation σ → RawConstellation σ → (Bool → Nat → Prop) → Prop)
    (S : Bool → Nat → Prop) (A B : PreBehaviour σ) : Prop :=
  ∀ Φ₁ Φ₂, A Φ₁ → B Φ₂ → ¬ share Φ₁ Φ₂ S

/-- A path reaches the star of its last ray. -/
theorem EdgePath.reach {Ψ : RawConstellation σ} {S : Bool → Nat → Prop} :
    ∀ {s : Nat} {es : List Edge} {e : Nat × Nat}, EdgePath Ψ S s es →
      (es.getLast?).map Prod.snd = some e → Ψ.LinkReach S s e.1
  | _, [], _, _, h => by simp at h
  | s, d :: ds, e, ⟨hs, hl, hp⟩, h => by
      have step : Ψ.LinkReach S s d.2.1 := by
        obtain ⟨v, w, hv, hw, hd⟩ := hl
        rw [← hs]
        exact .single (RawConstellation.linked_of_rayRef hv hw hd)
      cases ds with
      | nil =>
          simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at h
          rw [← h]
          exact step
      | cons d' ds' =>
          rw [List.getLast?_cons_cons] at h
          exact step.trans (EdgePath.reach hp h)

/-- **Strict sharing is weak sharing.** -/
theorem SharedStrict.weak {Φ₁ Φ₂ : RawConstellation σ} {S : Bool → Nat → Prop}
    (h : SharedStrict Φ₁ Φ₂ S) : SharedWeak Φ₁ Φ₂ S := by
  obtain ⟨e, x, r, hr, hx, ⟨s, es, hs, hp, hl, -⟩, ⟨s', es', hs', hp', hl', -⟩⟩ := h
  exact ⟨e.1, x, ⟨e.2, r, hr, hx⟩, ⟨s, hs, hp.reach hl⟩, ⟨s', hs', hp'.reach hl'⟩⟩

/-- **So disjointness in the weakest reading gives it in the strictest.** -/
theorem Disjoint315.strict {S : Bool → Nat → Prop} {A B : PreBehaviour σ}
    (h : Disjoint315 SharedWeak S A B) : Disjoint315 SharedStrict S A B :=
  fun _ _ h₁ h₂ hs => h _ _ h₁ h₂ hs.weak

theorem reach_mono {Ψ : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → S' p f) {o i : Nat} (h : Ψ.LinkReach S o i) : Ψ.LinkReach S' o i := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact .tail ih ⟨r, s, Dual.mono hS hd⟩

theorem EdgePath.mono {Ψ : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → S' p f) : ∀ {s : Nat} {es : List Edge}, EdgePath Ψ S s es →
      EdgePath Ψ S' s es
  | _, [], _ => trivial
  | _, _ :: _, ⟨hs, ⟨v, w, hv, hw, hd⟩, hp⟩ => ⟨hs, ⟨v, w, hv, hw, Dual.mono hS hd⟩, hp.mono hS⟩

/-- **Sharing grows with the colours** (strictest reading). So Def 5.14 read for every `C′` is
Def 5.14 for all colours. -/
theorem SharedStrict.mono {Φ₁ Φ₂ : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → S' p f) (h : SharedStrict Φ₁ Φ₂ S) : SharedStrict Φ₁ Φ₂ S' := by
  obtain ⟨e, x, r, hr, hx, ⟨s, es, hs, hp, hl, hn⟩, ⟨s', es', hs', hp', hl', hn'⟩⟩ := h
  exact ⟨e, x, r, hr, hx, ⟨s, es, hs, hp.mono hS, hl, hn⟩, ⟨s', es', hs', hp'.mono hS, hl', hn'⟩⟩

/-- **Sharing grows with the colours** (weakest reading). -/
theorem SharedWeak.mono {Φ₁ Φ₂ : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → S' p f) (h : SharedWeak Φ₁ Φ₂ S) : SharedWeak Φ₁ Φ₂ S' := by
  obtain ⟨i, x, hx, ⟨o, ho, hr⟩, ⟨o', ho', hr'⟩⟩ := h
  exact ⟨i, x, hx, ⟨o, ho, reach_mono hS hr⟩, ⟨o', ho', reach_mono hS hr'⟩⟩

/-- **A link of a union with no link across stays on one side.** -/
theorem linked_parity {Φ₁ Φ₂ : RawConstellation σ} {S : Bool → Nat → Prop}
    (h : Φ₁.NoLinkAcross Φ₂ S) {j k : Nat} (hl : (Φ₁.disjointUnion Φ₂).Linked S j k) :
    j % 2 = k % 2 := by
  obtain ⟨r, s, hd⟩ := hl
  have hr := r.rayRef_eq
  have hs := s.rayRef_eq
  rw [RawConstellation.rayRef_disjointUnion] at hr hs
  rcases Nat.mod_two_eq_zero_or_one j with hj | hj <;>
    rcases Nat.mod_two_eq_zero_or_one k with hk | hk
  · omega
  · simp only [hj, hk, ↓reduceIte, Nat.one_ne_zero] at hr hs
    obtain ⟨r', -, er⟩ := RawConstellation.exists_ray_of_rayRef hr
    obtain ⟨s', -, es⟩ := RawConstellation.exists_ray_of_rayRef hs
    exact absurd (by rw [er, es]; exact hd) (h r' s').1
  · simp only [hj, hk, ↓reduceIte, Nat.one_ne_zero] at hr hs
    obtain ⟨r', -, er⟩ := RawConstellation.exists_ray_of_rayRef hr
    obtain ⟨s', -, es⟩ := RawConstellation.exists_ray_of_rayRef hs
    exact absurd (by rw [er, es]; exact hd) (h s' r').2
  · omega

theorem reach_parity {Φ₁ Φ₂ : RawConstellation σ} {S : Bool → Nat → Prop}
    (h : Φ₁.NoLinkAcross Φ₂ S) {o i : Nat} (hr : (Φ₁.disjointUnion Φ₂).LinkReach S o i) :
    o % 2 = i % 2 := by
  induction hr with
  | refl => rfl
  | tail _ hl ih => exact ih.trans (linked_parity h hl)

/-- **No link across, no shared variable, even in the weakest reading.** -/
theorem not_sharedWeak {Φ₁ Φ₂ : RawConstellation σ} {S : Bool → Nat → Prop}
    (h : Φ₁.NoLinkAcross Φ₂ S) : ¬ SharedWeak Φ₁ Φ₂ S := by
  rintro ⟨i, x, -, ⟨o, ho, hr⟩, ⟨o', ho', hr'⟩⟩
  have h1 := reach_parity h hr
  have h2 := reach_parity h hr'
  omega

/-- **No colour.** -/
def noSel : Bool → Nat → Prop := fun _ _ => False

theorem hasSel_none : ∀ {t : Term σ}, ¬ HasSelectedColour noSel t
  | .var _, h => h
  | .app (.plain _) _, ⟨_, h⟩ => hasSel_none h
  | .app (.colour _ _ _) _, h => h.elim id fun ⟨_, h⟩ => hasSel_none h

/-- **Read with `C′ = ∅`, Def 5.14 holds of every pair**: nothing is shared, even in the weakest
reading. So an existential reading of `C′` would make Def 5.14 vacuous. -/
theorem not_sharedWeak_none (Φ₁ Φ₂ : RawConstellation σ) : ¬ SharedWeak Φ₁ Φ₂ noSel :=
  not_sharedWeak fun _ _ => ⟨fun h => hasSel_none h.1, fun h => hasSel_none h.1⟩

end Shared

/-! ## In `𝒰ᵒ`, Def 5.14 holds at apart sites, in every reading, for every `C′` -/

section Located

/-- **Two site rays linked for any colours are at one site.** -/
theorem site_eq_of_dual {S : Bool → Nat → Prop} {b b' : Bool} {ℓ ℓ' : StableSite}
    {t t' : Term signature} (ht : PlainTerm t) (ht' : PlainTerm t')
    (hd : Dual S (ray b ℓ t) (ray b' ℓ' t')) : ℓ = ℓ' := by
  unfold ray at hd
  exact StableSite.colour_injective ((dual_colouredBy_iff ht ht').mp hd).2.2.2.1

/-- **Constellations located at apart sites have no link across**, for every selection. -/
theorem noLinkAcross_of_apart {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {Φ₁ Φ₂ : RawConstellation signature} (h₁ : OLocated L₁ Φ₁) (h₂ : OLocated L₂ Φ₂)
    (S : Bool → Nat → Prop) : Φ₁.NoLinkAcross Φ₂ S := fun r s => by
  have key : ∀ {x y : Term signature}, ObjAt L₁ x → ObjAt L₂ y → ¬ Dual S x y ∧ ¬ Dual S y x := by
    intro x y hx hy
    rcases hx with ⟨b, ℓ, t, hℓ, ht, rfl⟩ | hx
    · rcases hy with ⟨b', ℓ', t', hℓ', ht', rfl⟩ | hy
      · exact ⟨fun hd => hap ℓ hℓ ((site_eq_of_dual ht ht' hd) ▸ hℓ'),
          fun hd => hap ℓ hℓ ((site_eq_of_dual ht' ht hd).symm ▸ hℓ')⟩
      · exact ⟨not_dual_plain_right hy, not_dual_plain_left hy⟩
    · exact ⟨not_dual_plain_left hx, not_dual_plain_right hx⟩
  exact key (h₁ _ _ _ r.rayRef_eq) (h₂ _ _ _ s.rayRef_eq)

/-- **Def 5.14 at apart sites**: pre-behaviours whose members are located at apart sites are
disjoint in the weakest reading of Def 3.15 (so in every reading), for every `C′`. -/
theorem disjoint_of_apart {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {A B : PreBehaviour signature} (hA : ∀ Φ, A Φ → OLocated L₁ Φ)
    (hB : ∀ Φ, B Φ → OLocated L₂ Φ) (S : Bool → Nat → Prop) : Disjoint315 SharedWeak S A B :=
  fun _ _ h₁ h₂ => not_sharedWeak (noLinkAcross_of_apart hap (hA _ h₁) (hB _ h₂) S)

/-- **Def 5.16's hypothesis at every tensor of the interpretation**: its operands are disjoint. -/
theorem tensor_operands_disjoint (a b : Formula) (w : SequentVertex) (S : Bool → Nat → Prop) :
    Disjoint315 SharedWeak S (ointerp a (child w .left)) (ointerp b (child w .right)) :=
  disjoint_of_apart (formulaSites_apart a b w) (fun Φ h => (ointerp_sub a _ Φ h).2)
    (fun Φ h => (ointerp_sub b _ Φ h).2) S

/-- **Def 5.18's hypothesis at every par of the interpretation**: its operands are disjoint (they
are those of `tensor_operands_disjoint`), and so are the operands of the tensor it builds, the
negations at the premises' sites. -/
theorem par_operands_disjoint (a b : Formula) (w : SequentVertex) (S : Bool → Nat → Prop) :
    Disjoint315 SharedWeak S (oneg (formulaSites a (child w .left)) (ointerp a (child w .left)))
      (oneg (formulaSites b (child w .right)) (ointerp b (child w .right))) :=
  disjoint_of_apart (formulaSites_apart a b w) (fun _ h => h.1.2) (fun _ h => h.1.2) S

/-- Two conclusions of a sequent have apart sites. -/
theorem roots_apart (C C' : Formula) {k k' : Nat} (hk : k ≠ k') :
    Apart (formulaSites C (k, [])) (formulaSites C' (k', [])) := fun _ h₁ h₂ =>
  hk ((index_of_below (formulaSites_below C _ h₁)).symm.trans
    (index_of_below (formulaSites_below C' _ h₂)))

/-- **Def 5.18's hypotheses for the sequent's par** (Def 6.2: `⟦⊢ C₁, …, Cₙ⟧ = ⟦C₁⟧ ⅋ ⋯`): the
interpretations of two conclusions are disjoint, and so are their tests. -/
theorem conclusions_disjoint (C C' : Formula) {k k' : Nat} (hk : k ≠ k')
    (S : Bool → Nat → Prop) :
    Disjoint315 SharedWeak S (ointerp C (k, [])) (ointerp C' (k', [])) ∧
      Disjoint315 SharedWeak S (oitests C (k, [])) (oitests C' (k', [])) :=
  ⟨disjoint_of_apart (roots_apart C C' hk) (fun Φ h => (ointerp_sub C _ Φ h).2)
      (fun Φ h => (ointerp_sub C' _ Φ h).2) S,
    disjoint_of_apart (roots_apart C C' hk) (fun _ h => h.1.2) (fun _ h => h.1.2) S⟩

/-- **Def 6.1's disjointness of the basis**: `Ωᵒ_i(ℓ)` and `Ωᵒ_j(ℓ′)` at distinct sites are
disjoint in every reading, for every `C′`, whatever `i` and `j`. -/
theorem basis_disjoint (i j : Nat) {ℓ ℓ' : StableSite} (hℓ : ℓ ≠ ℓ') (S : Bool → Nat → Prop) :
    Disjoint315 SharedWeak S (OΩ i ℓ) (OΩ j ℓ') :=
  disjoint_of_apart (fun _ h₁ h₂ => hℓ (h₁.symm.trans h₂)) (fun _ h => h.1.2) (fun _ h => h.1.2) S

end Located

/-! ## Over all constellations, Def 5.14 fails at the axiom

The counterpart of (V0)'s basis in ES2022's own universe: orthogonals among all constellations
(Defs 5.1, 5.10–5.11), all colours (p. 45), `⊥^1` counting classes. -/

section Unrestricted

/-- **Orthogonality over all constellations**: the union has exactly one class for all colours.
No universe condition. -/
def OOneU (X Y : RawConstellation signature) : Prop := (X.disjointUnion Y).SingleClass allSel

/-- **The orthogonal over all constellations** (Def 5.1's `A^⊥`). -/
def onegU (A : PreBehaviour signature) : PreBehaviour signature :=
  PreBehaviour.orthogonal OOneU A

/-- **The counterpart `Ωᵘ_i(ℓ) = {[+ℓ(X)], [+ℓ(i·Y)]}^⊥⊥`** over all constellations. -/
def ΩU (i : Nat) (ℓ : StableSite) : PreBehaviour signature := onegU (onegU (gens i ℓ))

theorem OOneU_symm {X Y : RawConstellation signature} (h : OOneU X Y) : OOneU Y X :=
  RawConstellation.SingleClass.of_presentationEquiv (RawConstellation.disjointUnion_comm X Y) h

/-- A test of the generators is a test of `Ωᵘ` (`A^⊥ ⊆ A^⊥⊥⊥`). -/
theorem testU_of_gens {i : Nat} {ℓ : StableSite} {τ : RawConstellation signature}
    (h : onegU (gens i ℓ) τ) : onegU (ΩU i ℓ) τ :=
  fun _ hm => OOneU_symm (hm τ h)

/-- **What is orthogonal in `𝒰ᵒ_L` to a pre-behaviour is orthogonal to it over all
constellations**: (V0)'s orthogonal of `A` lies in the unrestricted orthogonal of `A`. -/
theorem onegU_of_oneg {L : StableSite → Prop} {A : PreBehaviour signature}
    {τ : RawConstellation signature} (h : oneg L A τ) : onegU A τ := fun ψ hψ =>
  (singleClass_all_iff (h.2 ψ hψ).1.2).mp (h.2 ψ hψ).2

theorem memU_of_gens {i : Nat} {ℓ : StableSite} {Φ : RawConstellation signature}
    (h : gens i ℓ Φ) : ΩU i ℓ Φ :=
  PreBehaviour.subset_biorthogonal (fun _ _ => OOneU_symm) _ Φ h

/-- `[−v(X)]` is a test of `Xⱼ` at `v`. -/
theorem negS_testU (j : Nat) (v : SequentVertex) :
    onegU (ΩU j (.address v)) (one false (.address v) X) :=
  testU_of_gens (onegU_of_oneg (negS_gensTestO plainTerm_X (unif_X _)))

/-- `[+v(X)]` lies in `⟦Xᵢ^⊥⟧_v^⊥ = (Ωᵘ_i(v))^⊥⊥`. -/
theorem gen_mem2 (i : Nat) (v : SequentVertex) :
    onegU (onegU (ΩU i (.address v))) (one true (.address v) X) :=
  PreBehaviour.subset_biorthogonal (fun _ _ => OOneU_symm) _ _ (memU_of_gens (.inl rfl))

theorem supportBelow_one (c : Bool) (ℓ : StableSite) (t : Term signature) :
    (one c ℓ t).SupportBelow 1 := fun _ hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simp at this
  omega

/-- A one-ray star is a side. -/
theorem side_one (c : Bool) (ℓ : StableSite) {t : Term signature} (ht : PlainTerm t) :
    Side (one c ℓ t) ℓ c t (0, 0) where
  plain := ht
  loc := fun _ _ _ hx => by
    obtain ⟨-, -, rfl⟩ := unary_rayRef hx
    exact .inl ⟨c, ℓ, t, rfl, ht, rfl⟩
  occ := fun _ hk => by
    have := RawConstellation.ofList_isSome_iff.mp hk
    simp at this
    omega
  special := fun _ => rfl
  uniq := fun _ _ _ h => by
    obtain ⟨rfl, rfl, -⟩ := unary_rayRef h
    rfl
  free := fun _ _ _ h => by
    obtain ⟨-, -, he⟩ := unary_rayRef h
    exact absurd (ray_inj he).1.symm (bool_ne_not c)

/-- **The junk test at `u` reaching `v`**: `[−u(X), −v(X)] ⊎ [+v(X)]`. Its first star answers the
generators at `u`; a closed link at `v` hangs off it. -/
abbrev junk (u v : SequentVertex) : RawConstellation signature :=
  (mid false (.address u) X false (.address v) X).disjointUnion (one true (.address v) X)

/-- **It is a test of the generators**: against `[+u(X)]` or `[+u(i·Y)]` it is the path
`gen — [−u, −v] — [+v]` (`glue_oneClass`), one class for the site colours, so for all colours. -/
theorem junk_gensTest {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    onegU (gens i (.address u)) (junk u v) := by
  have hne : StableSite.address u ≠ .address v := fun e => huv (StableSite.address.inj e)
  rintro ψ (rfl | rfl)
  · have h := glue_oneClass (c₁ := false) (c₂ := false) (side_one true (.address u) plainTerm_X)
      (side_one true (.address v) plainTerm_X) rfl hne plainTerm_X plainTerm_X
      (supportBelow_one _ _ _) (supportBelow_one _ _ _)
      (α := fun x => .var x) (μ := fun _ => X) (β := fun x => .var x) ⟨rfl, rfl⟩
    exact (singleClass_all_iff h.1.2).mp h.2
  · have h := glue_oneClass (c₁ := false) (c₂ := false)
      (side_one true (.address u) (plainTerm_idxX i)) (side_one true (.address v) plainTerm_X)
      rfl hne plainTerm_X plainTerm_X (supportBelow_one _ _ _) (supportBelow_one _ _ _)
      (α := fun x => .var x) (μ := fun _ => dot (idxTerm i) X)
      (β := fun _ => dot (idxTerm i) X) ⟨subst_var_self _, rfl⟩
    exact (singleClass_all_iff h.1.2).mp h.2

/-- **The junk test is a test of `Xᵢ` at `u`** over all constellations. It is not in `𝒰ᵒ_u`: it has
rays at `v`. -/
theorem junk_test {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    onegU (ΩU i (.address u)) (junk u v) :=
  testU_of_gens (junk_gensTest huv i)

theorem dual_site {S : Bool → Nat → Prop} {ℓ : StableSite} (hS : ∀ b, S b ℓ.colour) (b : Bool) :
    Dual S (ray b ℓ X) (ray (!b) ℓ X) := by
  unfold ray
  exact (dual_colouredBy_iff plainTerm_X plainTerm_X).mpr
    ⟨hS _, hS _, (Bool.not_not b).symm, rfl, fun _ => X, rfl⟩

theorem hasVar_rayX (b : Bool) (ℓ : StableSite) : (ray b ℓ X).HasVar 0 := ray_hasVar_iff.mpr rfl

/-- **The junk test shares a variable with the member `[+v(X)]`, in the strictest reading**: in
`[−u(X), −v(X)] ⊎ [+v(X)] ⊎ [+v(X)]`, the ray `−v(X)` is reached from the junk's `[+v(X)]` and
from the member, by one-edge paths. -/
theorem junk_shares_member (u v : SequentVertex) {S : Bool → Nat → Prop}
    (hS : ∀ b, S b (StableSite.address v).colour) :
    SharedStrict (junk u v) (one true (.address v) X) S :=
  ⟨(0, 1), 0, ray false (.address v) X, rfl, hasVar_rayX _ _,
    ⟨2, [((2, 0), (0, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_site hS true⟩, trivial⟩, rfl,
      by decide⟩,
    ⟨1, [((1, 0), (0, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_site hS true⟩, trivial⟩, rfl,
      by decide⟩⟩

/-- **The junk test shares a variable with the test `[−v(X)]`, in the strictest reading**: the ray
`+v(X)` of the junk is reached from the junk's first star and from the test. -/
theorem junk_shares_test (u v : SequentVertex) {S : Bool → Nat → Prop}
    (hS : ∀ b, S b (StableSite.address v).colour) :
    SharedStrict (junk u v) (one false (.address v) X) S :=
  ⟨(2, 0), 0, ray true (.address v) X, rfl, hasVar_rayX _ _,
    ⟨0, [((0, 1), (2, 0))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_site hS false⟩, trivial⟩, rfl,
      by decide⟩,
    ⟨1, [((1, 0), (2, 0))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_site hS false⟩, trivial⟩, rfl,
      by decide⟩⟩

/-- **The member `[+u(X)]` shares a variable with the junk test at `v` reaching `u`.** -/
theorem member_shares_junk (u v : SequentVertex) {S : Bool → Nat → Prop}
    (hS : ∀ b, S b (StableSite.address u).colour) :
    SharedStrict (one true (.address u) X) (junk v u) S :=
  ⟨(1, 1), 0, ray false (.address u) X, rfl, hasVar_rayX _ _,
    ⟨0, [((0, 0), (1, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_site hS true⟩, trivial⟩, rfl,
      by decide⟩,
    ⟨3, [((3, 0), (1, 1))], rfl, ⟨rfl, ⟨_, _, rfl, rfl, dual_site hS true⟩, trivial⟩, rfl,
      by decide⟩⟩

/-- **Q2b, the axiom, through Def 5.16**: in `⟦Xᵢ⟧_u ⅋ ⟦Xᵢ^⊥⟧_v = (⟦Xᵢ⟧_u^⊥ ⊗ ⟦Xᵢ^⊥⟧_v^⊥)^⊥`
(Def 6.2, Remark 6.3, Def 5.18), the tensor's operands are not disjoint over all constellations:
not even in the strictest reading of Def 3.15, so in none, for every `C′` selecting `v`'s colour. -/
theorem axiom_tests_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address v).colour) :
    ¬ Disjoint315 SharedStrict S (onegU (ΩU i (.address u)))
      (onegU (onegU (ΩU i (.address v)))) :=
  fun h => h _ _ (junk_test huv i) (gen_mem2 i v) (junk_shares_member u v hS)

/-- **Q2b, the axiom, Def 5.18's own hypothesis**: `⟦Xᵢ⟧_u` and `⟦Xᵢ^⊥⟧_v = Ωᵘ_i(v)^⊥` are not
disjoint either, for every `C′` selecting `u`'s colour. -/
theorem axiom_members_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address u).colour) :
    ¬ Disjoint315 SharedStrict S (ΩU i (.address u)) (onegU (ΩU i (.address v))) :=
  fun h => h _ _ (memU_of_gens (.inl rfl)) (junk_test (Ne.symm huv) i) (member_shares_junk u v hS)

/-- **Q2b, two positive atoms**: the tests `⟦Xᵢ⟧_u^⊥` and `⟦Xⱼ⟧_v^⊥` that Def 5.18's tensor
needs are not disjoint, for every `C′` selecting `v`'s colour. -/
theorem atoms_tests_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i j : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address v).colour) :
    ¬ Disjoint315 SharedStrict S (onegU (ΩU i (.address u))) (onegU (ΩU j (.address v))) :=
  fun h => h _ _ (junk_test huv i) (negS_testU j v) (junk_shares_test u v hS)

/-- **For all colours** (ES2022's `C′ = C`). -/
theorem axiom_not_disjoint_all {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    ¬ Disjoint315 SharedStrict allSel (onegU (ΩU i (.address u)))
        (onegU (onegU (ΩU i (.address v)))) ∧
      ¬ Disjoint315 SharedStrict allSel (ΩU i (.address u)) (onegU (ΩU i (.address v))) :=
  ⟨axiom_tests_not_disjoint huv i fun _ => trivial,
    axiom_members_not_disjoint huv i fun _ => trivial⟩

/-- **For the site colours alone**: the failure does not come from selecting `c` or `t`. -/
theorem axiom_not_disjoint_sites {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    ¬ Disjoint315 SharedStrict selectStable (onegU (ΩU i (.address u)))
        (onegU (onegU (ΩU i (.address v)))) ∧
      ¬ Disjoint315 SharedStrict selectStable (ΩU i (.address u)) (onegU (ΩU i (.address v))) :=
  ⟨axiom_tests_not_disjoint huv i fun _ => ⟨_, rfl⟩,
    axiom_members_not_disjoint huv i fun _ => ⟨_, rfl⟩⟩

end Unrestricted


/-! ## The joint universe of the axiom's two sites (#298's template)

`𝒰ᵒ_{u,v}` is located and linear, but holds tests of `Xᵢ` at `u` that sit at `v`: #298's
`crossed_test`. Taking the negations of Def 5.18's operands there (#298's global par) instead of
at each operand's own sites ((V0)'s local par) breaks Def 5.14 and the axiom. -/

section Joint

/-- **The two sites of `⊢ Xᵢ, Xᵢ^⊥`.** -/
abbrev two (u v : SequentVertex) : StableSite → Prop := fun ℓ => ℓ = .address u ∨ ℓ = .address v

/-- An empty side. -/
theorem side_nil (ℓ : StableSite) (c : Bool) {t : Term signature} (ht : PlainTerm t) :
    Side (emptyConstellation signature) ℓ c t (0, 0) where
  plain := ht
  loc := fun _ _ _ h => absurd (occ_of_rayRef h) (by simp [emptyConstellation])
  occ := fun _ h => absurd h (by simp [emptyConstellation])
  special := fun h => absurd h (by simp [emptyConstellation])
  uniq := fun _ _ _ h => absurd (occ_of_rayRef h) (by simp [emptyConstellation])
  free := fun _ _ _ h => absurd (occ_of_rayRef h) (by simp [emptyConstellation])

theorem supportBelow_nil : (emptyConstellation signature).SupportBelow 0 := fun _ hn => by
  simp [emptyConstellation] at hn

theorem address_ne {u v : SequentVertex} (huv : u ≠ v) : StableSite.address u ≠ .address v :=
  fun e => huv (StableSite.address.inj e)

/-- **The junk test lies in the joint universe.** -/
theorem junk_OU {u v : SequentVertex} (huv : u ≠ v) : OU (two u v) (junk u v) := by
  have h := glue_oneClass (c₁ := false) (c₂ := false) (side_nil (.address u) true plainTerm_X)
    (side_one true (.address v) plainTerm_X) rfl (address_ne huv) plainTerm_X plainTerm_X
    supportBelow_nil (supportBelow_one _ _ _)
    (α := fun x => .var x) (μ := fun _ => X) (β := fun x => .var x) ⟨rfl, rfl⟩
  exact h.1.of_equiv (fun _ h => h) (RawConstellation.disjointUnion_empty_left _)

/-- **It is orthogonal, in the joint universe, to every member of `Ωᵒ_i(u)`**: each member is a
side at `u` (`member_sideΩ`), and the union is the path `member — [−u, −v] — [+v]`. -/
theorem junk_joint_test {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    oneg (two u v) (OΩ i (.address u)) (junk u v) := by
  refine ⟨junk_OU huv, fun m hm => ?_⟩
  obtain ⟨s, r, hS, -, -⟩ := member_sideΩ hm
  obtain ⟨N, hN⟩ := hm.1.1.1
  exact glue_oneClass (c₁ := false) (c₂ := false) hS (side_one true (.address v) plainTerm_X) rfl
    (address_ne huv) plainTerm_X plainTerm_X hN (supportBelow_one _ _ _)
    (α := fun x => .var x) (μ := fun _ => s) (β := fun _ => s) ⟨subst_var_self _, rfl⟩

/-- **The test `[+v(X), −u(X)]`** of `Xᵢ` at `u`, with a free ray at `v`. -/
abbrev freeTest (u v : SequentVertex) : RawConstellation signature :=
  mid true (.address v) X false (.address u) X

/-- **It is orthogonal, in the joint universe, to every member of `Ωᵒ_i(u)`**: `glue_oneClass`
with no star on the first side. -/
theorem freeTest_joint {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    oneg (two u v) (OΩ i (.address u)) (freeTest u v) := by
  have hpair : ∀ ℓ, (fun ℓ => ℓ = StableSite.address v ∨ ℓ = .address u) ℓ → two u v ℓ :=
    fun _ h => h.elim .inr .inl
  have hfree : OU (two u v) (freeTest u v) := by
    have h := glue_oneClass (c₁ := true) (c₂ := false) (side_nil (.address v) false plainTerm_X)
      (side_one true (.address u) plainTerm_X) rfl (address_ne huv).symm plainTerm_X plainTerm_X
      supportBelow_nil (supportBelow_one _ _ _)
      (α := fun x => .var x) (μ := fun _ => X) (β := fun x => .var x) ⟨rfl, rfl⟩
    have h' := h.1.of_equiv hpair (RawConstellation.disjointUnion_empty_left _)
    -- drop the generator: `freeTest` alone has no link, one star
    have hN : (freeTest u v).SupportBelow 1 := fun n hn => by
      have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega
    refine ⟨(noLinks_facts hN fun a b x y hx hy => ?_).1, fun k p x hx => ?_⟩
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx <;>
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
      all_goals
        exact mid_dual (c₁ := true) (c₂ := false) (address_ne huv).symm plainTerm_X plainTerm_X
          (by first | exact .inl rfl | exact .inr rfl) (by first | exact .inl rfl | exact .inr rfl)
    · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
      · exact .inl ⟨_, _, _, .inr rfl, plainTerm_X, rfl⟩
      · exact .inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩
  refine ⟨hfree, fun m hm => ?_⟩
  obtain ⟨s, r, hS, hne, -⟩ := member_sideΩ hm
  obtain ⟨N, hN⟩ := hm.1.1.1
  have h := glue_oneClass (c₁ := true) (c₂ := false) (side_nil (.address v) false plainTerm_X)
    hS hne (address_ne huv).symm plainTerm_X plainTerm_X supportBelow_nil hN
    (α := fun _ => s) (μ := fun _ => s) (β := fun x => .var x) ⟨rfl, (subst_var_self _).symm⟩
  exact OOneAt.of_equiv (X := emptyConstellation signature)
    ((RawConstellation.disjointUnion_empty_left _).trans
      (RawConstellation.disjointUnion_comm _ _)) hpair h

/-- **`[+v(X)]` is in `(⟦Xᵢ^⊥⟧_v)^⊥` taken in the joint universe**: it is a member of `Ωᵒ_i(v)`,
orthogonal to every test of `Xᵢ^⊥` at `v`. -/
theorem gen_joint {u : SequentVertex} (v : SequentVertex) (i : Nat) :
    oneg (two u v) (oneg (addressSite v) (OΩ i (.address v))) (one true (.address v) X) :=
  ⟨(one_OU plainTerm_X).of_equiv (fun _ h => .inr h) (RawConstellation.PresentationEquiv.refl _),
    fun _ ht => (ht.2 _ (gens_memO (one true (.address v) X) (.inl rfl))).symm.of_equiv
      (RawConstellation.PresentationEquiv.refl _) fun _ h => .inr h⟩

/-- **`[+v(X), −u(X)]` is a test of `Xᵢ` at `u` over all constellations too.** -/
theorem freeTest_testU {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    onegU (ΩU i (.address u)) (freeTest u v) :=
  testU_of_gens fun ψ hψ => by
    have h := (freeTest_joint huv i).2 ψ (gens_memO ψ hψ)
    exact (singleClass_all_iff h.1.2).mp h.2

/-- **`∅` is a test of every atom over all constellations.** -/
theorem empty_testU (i : Nat) (ℓ : StableSite) : onegU (ΩU i ℓ) (emptyConstellation signature) :=
  testU_of_gens (onegU_of_oneg empty_gensTestO)

/-- **The test behind the wire's failure over all constellations**: `[+v(X), −u(X)] ⊎ [+v(X)]`
lies in `⟦Xᵢ⟧_u^⊥ ⊙ ⟦Xᵢ^⊥⟧_v^⊥`. Against it the wire and `[+v(X), −u(X)]` form a 2-cycle; that
the union then has infinitely many classes is argued by hand only. -/
theorem wire_testU {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    ((onegU (ΩU i (.address u))).pretensor (onegU (onegU (ΩU i (.address v)))))
      ((freeTest u v).disjointUnion (one true (.address v) X)) :=
  ⟨_, _, freeTest_testU huv i, gen_mem2 i v, rfl⟩

/-- **Def 5.18 with every negation in the joint universe** (#298's global par):
`A ⅋ B = (A^⊥ ⊗ B^⊥)^⊥ = ((A^⊥ ⊙ B^⊥)^⊥⊥)^⊥`. -/
def gpar (u v : SequentVertex) (A B : PreBehaviour signature) : PreBehaviour signature :=
  oneg (two u v) (oneg (two u v) (oneg (two u v)
    ((oneg (two u v) A).pretensor (oneg (two u v) B))))

/-- **In the joint universe, Def 5.14 fails for the axiom's tensor operands**: the junk test of
`Xᵢ` at `u` shares a variable with `[+v(X)]`, in the strictest reading. -/
theorem joint_axiom_not_disjoint {u v : SequentVertex} (huv : u ≠ v) (i : Nat)
    {S : Bool → Nat → Prop} (hS : ∀ b, S b (StableSite.address v).colour) :
    ¬ Disjoint315 SharedStrict S (oneg (two u v) (OΩ i (.address u)))
      (oneg (two u v) (oneg (addressSite v) (OΩ i (.address v)))) :=
  fun h => h _ _ (junk_joint_test huv i) (gen_joint v i) (junk_shares_member u v hS)

/-- **In the joint universe the axiom is not sound for the global par.** The test
`[+v(X), −u(X)] ⊎ [+v(X)]` lies in `𝒰ᵒ_{u,v}` and in `A^⊥ ⊙ B^⊥`, and the wire's `−v(X)` has two
partners against it. (V0)'s local par realises the wire (`typed_realised`). -/
theorem wire_not_gpar {u v : SequentVertex} (huv : u ≠ v) (i : Nat) :
    ¬ gpar u v (OΩ i (.address u)) (oneg (addressSite v) (OΩ i (.address v))) (wire u v) := by
  intro hW
  let T := (freeTest u v).disjointUnion (one true (.address v) X)
  have hTmem : ((oneg (two u v) (OΩ i (.address u))).pretensor
      (oneg (two u v) (oneg (addressSite v) (OΩ i (.address v))))) T :=
    ⟨_, _, freeTest_joint huv i, gen_joint v i, rfl⟩
  have hTOU : OU (two u v) T := by
    have hN := (show (freeTest u v).SupportBelow 1 from fun n hn => by
        have := RawConstellation.ofList_isSome_iff.mp hn; simp at this; omega).disjointUnion
        (supportBelow_one true (.address v) X)
    refine ⟨(noLinks_facts hN fun a b x y hx hy hd => ?_).1, fun k p x hx => ?_⟩
    · rcases ProbeV0SelC.ref_union hx with ⟨-, hx⟩ | ⟨-, hx⟩ <;>
        rcases ProbeV0SelC.ref_union hy with ⟨-, hy⟩ | ⟨-, hy⟩
      · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx <;>
          obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
        all_goals
          exact mid_dual (c₁ := true) (c₂ := false) (address_ne huv).symm plainTerm_X plainTerm_X
            (by first | exact .inl rfl | exact .inr rfl)
            (by first | exact .inl rfl | exact .inr rfl) hd
      · obtain ⟨-, -, rfl⟩ := unary_rayRef hy
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
        · exact bool_ne_not true ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1
        · exact address_ne huv ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).2.1
      · obtain ⟨-, -, rfl⟩ := unary_rayRef hx
        obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hy
        · exact bool_ne_not true ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1
        · exact (address_ne huv) ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).2.1.symm
      · obtain ⟨-, -, rfl⟩ := unary_rayRef hx
        obtain ⟨-, -, rfl⟩ := unary_rayRef hy
        exact bool_ne_not true ((dual_ray_iff plainTerm_X plainTerm_X).mp hd).1
    · rcases ProbeV0SelC.ref_union hx with ⟨-, hx⟩ | ⟨-, hx⟩
      · obtain ⟨-, (⟨-, rfl⟩ | ⟨-, rfl⟩)⟩ := mid_ref hx
        · exact .inl ⟨_, _, _, .inr rfl, plainTerm_X, rfl⟩
        · exact .inl ⟨_, _, _, .inl rfl, plainTerm_X, rfl⟩
      · obtain ⟨-, -, rfl⟩ := unary_rayRef hx
        exact .inl ⟨_, _, _, .inr rfl, plainTerm_X, rfl⟩
  have hO := hW.2 T (mem_biorthO hTOU hTmem)
  have r1 : (T.disjointUnion (wire u v)).rayRef 1 1 = some (ray false (.address v) X) := rfl
  have r2 : (T.disjointUnion (wire u v)).rayRef 0 0 = some (ray true (.address v) X) := rfl
  have r3 : (T.disjointUnion (wire u v)).rayRef 2 0 = some (ray true (.address v) X) := rfl
  have hd : Dual selectStable (ray false (.address v) X) (ray true (.address v) X) :=
    dual_site (fun _ => ⟨_, rfl⟩) false
  have := RawConstellation.atMostOnePartner_iff_refs.mp hO.1.1.2.1 (1, 1) (0, 0) (2, 0) _ _ _
    r1 r2 r3 hd hd
  simp at this

end Joint

/-! ## The selected-colour calibration: which pair fails in `par_atoms_empty` -/

section SelC

open ProbeV0SelC

/-- **The tests fail Def 5.14**: `ProbeV0SelC.tests_link`'s tests of two positive atoms share `X`
in the weakest reading (a link lands on `+c(X)`). -/
theorem selc_tests_not_disjoint (i j : Nat) (u v : SequentVertex) :
    ¬ Disjoint315 SharedWeak selC (otestsC i u) (otestsC j v) := by
  intro h
  obtain ⟨hA, hB, x, y, hx, hy, hd⟩ := tests_link i j u v
  have hx' : x = ProbeV0Prefix.cray .c true X :=
    Option.some.inj (hx.symm.trans ((ref_even _ _ 0 1).trans rfl))
  subst hx'
  exact h _ _ hA hB ⟨2 * 0, 0, ⟨1, _, hx, ⟨⟨0, Nat.zero_lt_one⟩, rfl⟩⟩, ⟨2 * 0, rfl, .refl⟩,
    ⟨2 * 0 + 1, rfl,
      (RawConstellation.LinkReach.single (RawConstellation.linked_of_rayRef hx hy hd)).symm⟩⟩

/-- **The atoms are Def 5.14-disjoint**: members of `Ωᵒ⁺_i(u)` and `Ωᵒ⁺_j(v)` have no `c`-ray
(`orth_noC`) and sit at their own sites, so nothing links across, for `u ≠ v`. -/
theorem selc_atoms_disjoint {u v : SequentVertex} (huv : u ≠ v) (i j : Nat) :
    Disjoint315 SharedWeak selC (OΩC i (.address u)) (OΩC j (.address v)) := by
  intro b₁ b₂ h₁ h₂
  have hc₁ : NoC b₁ := orth_noC h₁.2
  have hc₂ : NoC b₂ := orth_noC h₂.2
  have key : ∀ {x y : Term signature} {k p k' p' : Nat}, b₁.rayRef k p = some x →
      b₂.rayRef k' p' = some y → ¬ Dual selC x y ∧ ¬ Dual selC y x := by
    intro x y k p k' p' hx hy
    have ox := h₁.1.2 _ _ _ hx
    have oy := h₂.1.2 _ _ _ hy
    constructor
    · intro hd
      rcases dual_selC_cases ox oy hd with ⟨-, -, hd'⟩ | ⟨b, t, t', -, -, e1, -⟩
      · obtain ⟨-, ℓ, -, -, h1, h2, -⟩ := ProbeV0Prefix.dual_obj ox oy hd'
        exact address_ne huv (h1.symm.trans h2)
      · exact hc₁ _ _ _ _ (hx.trans (congrArg some e1))
    · intro hd
      rcases dual_selC_cases oy ox hd with ⟨-, -, hd'⟩ | ⟨b, t, t', -, -, e1, -⟩
      · obtain ⟨-, ℓ, -, -, h1, h2, -⟩ := ProbeV0Prefix.dual_obj oy ox hd'
        exact address_ne huv (h2.symm.trans h1)
      · exact hc₂ _ _ _ _ (hy.trans (congrArg some e1))
  exact not_sharedWeak fun r s => key r.rayRef_eq s.rayRef_eq

end SelC

/-! ## Def 6.1's printed adapter -/

section Adapter

/-- **`A + φ = {Φ + φ | Φ ∈ A}`** (Def 6.1). -/
def addStar (A : PreBehaviour signature) (φ : RawStar signature) : PreBehaviour signature :=
  fun Ψ => ∃ Φ, A Φ ∧ Ψ = Φ.disjointUnion (RawConstellation.ofList [φ])

/-- **The printed adapter condition has no instance in (V0)'s basis**: for every star `φ` and
distinct sites, `Ωᵒ_i(ℓ) + φ ≠ Ωᵒ_i(ℓ′)`. The member `[+ℓ(X)] + φ` keeps a ray at `ℓ`. -/
theorem printed_adapter_fails (i : Nat) {ℓ ℓ' : StableSite} (hℓ : ℓ ≠ ℓ')
    (φ : RawStar signature) : addStar (OΩ i ℓ) φ ≠ OΩ i ℓ' := by
  intro h
  have hmem : OΩ i ℓ' ((one true ℓ X).disjointUnion (RawConstellation.ofList [φ])) := by
    rw [← h]
    exact ⟨_, gens_memO (one true ℓ X) (.inl rfl), rfl⟩
  rcases hmem.1.2 0 0 (ray true ℓ X) rfl with ⟨b, ℓ'', t, hℓ'', -, he⟩ | hp
  · exact hℓ ((ray_inj he).2.1.trans hℓ'')
  · exact ray_not_plain hp

end Adapter

/-! ## Address-disciplined colours

ES2022 §4.3 colours addressed terms, `±t.p_A(t)` and `±c.p_v(g·X)`: the location is in the
argument. Here `ℓ°(t)` is `t` under the plain symbol of `ℓ`'s colour (the pattern of
`stableLocations`), and an address-disciplined ray is `±k(ℓ°(t))` with `k ∈ {c, t}`. -/

section Addressed

/-- **The address term `ℓ°(t)`.** -/
def addrTerm (ℓ : StableSite) (t : Term signature) : Term signature :=
  .app (.plain ℓ.colour) fun _ => t

theorem plainTerm_addr (ℓ : StableSite) {t : Term signature} (ht : PlainTerm t) :
    PlainTerm (addrTerm ℓ t) :=
  .app _ _ fun _ => ht

/-- **An address-disciplined ray at `L`**: a site ray at `L` or padding (`ObjAt`), or `±k(ℓ°(t))`
with `k ∈ {c, t}`, `L ℓ` and `t` plain. -/
def AddrAt (L : StableSite → Prop) (x : Term signature) : Prop :=
  ObjAt L x ∨ ∃ (k : Colour) (b : Bool) (ℓ : StableSite) (t : Term signature),
    L ℓ ∧ PlainTerm t ∧ x = ProbeV0Prefix.cray k b (addrTerm ℓ t)

def AddrLocated (L : StableSite → Prop) (Φ : RawConstellation signature) : Prop :=
  ∀ k p x, Φ.rayRef k p = some x → AddrAt L x

/-- **Every constellation of `𝒰ᵒ` is address-disciplined.** -/
theorem AddrLocated.of_OLocated {L : StableSite → Prop} {Φ : RawConstellation signature}
    (h : OLocated L Φ) : AddrLocated L Φ := fun _ _ _ hx => .inl (h _ _ _ hx)

/-- **Two address-disciplined rays linked for any colours are at one site of each location.** -/
theorem addr_dual_site {L₁ L₂ : StableSite → Prop} {S : Bool → Nat → Prop}
    {x y : Term signature} (hx : AddrAt L₁ x) (hy : AddrAt L₂ y) (hd : Dual S x y) :
    ∃ ℓ, L₁ ℓ ∧ L₂ ℓ := by
  rcases hx with (⟨b, ℓ, t, hℓ, ht, rfl⟩ | hx) | ⟨k, b, ℓ, t, hℓ, ht, rfl⟩
  · rcases hy with (⟨b', ℓ', t', hℓ', ht', rfl⟩ | hy) | ⟨k', b', ℓ', t', hℓ', ht', rfl⟩
    · exact ⟨ℓ, hℓ, (site_eq_of_dual ht ht' hd) ▸ hℓ'⟩
    · exact absurd hd (not_dual_plain_right hy)
    · unfold ray ProbeV0Prefix.cray at hd
      exact absurd ((dual_colouredBy_iff ht (plainTerm_addr ℓ' ht')).mp hd).2.2.2.1
        (ProbeV0Prefix.colour_ne_colour ℓ k')
  · exact absurd hd (not_dual_plain_left hx)
  · rcases hy with (⟨b', ℓ', t', hℓ', ht', rfl⟩ | hy) | ⟨k', b', ℓ', t', hℓ', ht', rfl⟩
    · unfold ray ProbeV0Prefix.cray at hd
      exact absurd ((dual_colouredBy_iff (plainTerm_addr ℓ ht) ht').mp hd).2.2.2.1.symm
        (ProbeV0Prefix.colour_ne_colour ℓ' k)
    · exact absurd hd (not_dual_plain_right hy)
    · unfold ProbeV0Prefix.cray at hd
      obtain ⟨-, -, -, -, θ, hθ⟩ := (dual_colouredBy_iff (plainTerm_addr ℓ ht)
        (plainTerm_addr ℓ' ht')).mp hd
      have hh := congrArg headSymbol hθ
      exact ⟨ℓ, hℓ, (StableSite.colour_injective hh) ▸ hℓ'⟩

/-- **Address-disciplined constellations at apart locations have no link across**, for every
selection. -/
theorem addr_noLinkAcross {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {Φ₁ Φ₂ : RawConstellation signature} (h₁ : AddrLocated L₁ Φ₁) (h₂ : AddrLocated L₂ Φ₂)
    (S : Bool → Nat → Prop) : Φ₁.NoLinkAcross Φ₂ S := fun r s => by
  have hx := h₁ _ _ _ r.rayRef_eq
  have hy := h₂ _ _ _ s.rayRef_eq
  exact ⟨fun hd => let ⟨ℓ, h1, h2⟩ := addr_dual_site hx hy hd; hap ℓ h1 h2,
    fun hd => let ⟨ℓ, h2, h1⟩ := addr_dual_site hy hx hd; hap ℓ h1 h2⟩

/-- **So Def 5.14 holds at apart locations**, in every reading, for every `C′`. -/
theorem addr_disjoint {L₁ L₂ : StableSite → Prop} (hap : Apart L₁ L₂)
    {A B : PreBehaviour signature} (hA : ∀ Φ, A Φ → AddrLocated L₁ Φ)
    (hB : ∀ Φ, B Φ → AddrLocated L₂ Φ) (S : Bool → Nat → Prop) : Disjoint315 SharedWeak S A B :=
  fun _ _ h₁ h₂ => not_sharedWeak (addr_noLinkAcross hap (hA _ h₁) (hB _ h₂) S)

end Addressed

end TranscendentalSyntax.MLL.ProbeV0Colour
