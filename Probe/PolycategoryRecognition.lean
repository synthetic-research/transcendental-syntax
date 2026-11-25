import Probe.PolycategoryNets
import Probe.PolycategoryAdmissibleTests
import Probe.PolycategoryUnsharedVehicle

/-!
# Probe (research only, #58 C3): deciding definability up to erasing the plain rays

Track D. A computable recogniser of the definable arrows over the root placement of `⊢ Γ`, up to
erasing plain rays, and its correctness (`recognise_iff_definableUpToErased`): for every `Γ` and
every constellation `Φ` with support below `N`,

  `recognise Γ N Φ = true ↔ DefinableUpToErased (rootPlacement Γ 0) Φ`.

No count, no balance, no admissibility, no membership and no `Γ ≠ []` is asked. `hMGU` is asked
only by the probe forms of `vehicle_isDefinableArrow` and `exists_correctLinking`
(`Probe/PolycategoryNets.lean`), the only lemmas here that carry it; their main-library forms
(`LocalisedStellar.CorrectLinkings`, #399) have none, so the statements here lose it there.
- Without erasing (`recognise_noPlainRays_iff_definable`): `noPlainRays N Φ && recognise Γ N Φ`
  decides `IsDefinableArrow (rootPlacement Γ 0) Φ`, the form the main library can state today.
- With the count `2(k⊗ + 1) = n` and `Γ ≠ []` (`recognise_iff_placed_signTest`), the recogniser
  decides the members that pass the sign test (`definableUpToErased_iff` of
  `Probe/PolycategoryAdmissibleTests.lean`, which has no `hMGU`). It does not decide membership:
  the unshared star is a member of the zero-defect `⊢ X₀, X₀^⊥` that it rejects, so that fails the
  sign test (`unshared_mem_not_signTest`).

**The procedure** (`recognise`).
1. For every star below `N`, erase the plain rays: keep the rays that have a colour
   (`colouredRays`, the computable form of `erasePlain`, `erasePlain_apply`; a term is plain exactly
   when `Term.hasColour` is false, `plainTerm_iff_hasColour_eq_false`).
2. Each erased star must be a polarised link star `[±s_u(X), ∓s_v(X)]` over two leaves `u`, `v` of
   `⊢ Γ` (`wireOf`): two rays, site rays of opposite signs at two leaves, one variable. The
   variable and the order of the rays do not matter; the positive ray's leaf is the first end
   (`wireOf_sound`, `wireOf_complete`). An erased star that reads otherwise, an empty one included,
   rejects.
3. The links read off, in the order of the stars (`readLinks`), must pass `checkLinking`: their ends
   are the leaves of `⊢ Γ`, each once (`IsLinking`); each pair joins an atom to its dual, the atom
   first (`dualCheck`); and the structure is `CorrectMLL`, the library's Boolean Danos–Regnier
   check. That check tries every switching: exponential in the number of pars, as it stands.

**The proof.** Soundness: the erased constellation presents the vehicle of the links read off
(`erasePlain_presents_readLinks`, from the star-by-star variants, by the enumeration of
`presents_of_pairs`), and the links are a correct linking, oriented, so that vehicle is a definable
arrow (`vehicle_isDefinableArrow`). Completeness: a definable arrow presents the vehicle of a
correct linking (`exists_correctLinking`); erasing the plain rays does not move it, so the erased
constellation presents the same vehicle, whose stars read back as the pairs of the linking in some
order (`wireOf_complete`), a permutation of it, so a correct linking again
(`isCorrectLinking_of_derivation`).

**Not here.** The site relocation that a general apart placement needs (track D's note says what is
missing); a verified bound on the running time.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged; the root placement
of a list of formulas; MLL without units. `hMGU` is an argument where the probe lemmas ask it.
-/

namespace TranscendentalSyntax.MLL.ProbeRecognition

open SourceStellar LocalisedStellar ProofLikeStructure
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent)
open ProbeResidual (erasePlain keepRays listStar_ofFn)
open ProbeMultiplicative (starKeep keepRays_apply IsCorrectLinking isCorrectLinking_of_derivation
  exists_correctLinking vehicle_isDefinableArrow IsDefinableArrow DefinableUpToErased SameErased
  sameErased_erasePlain wireShaped_not_plain definableUpToErased_iff signTest placedTensors)
open ProbeFormulaAssociativity (rootPlacement_ne_nil)

/-! ## Erasing the plain rays, computably -/

section Erase

/-- **A term is plain exactly when it has no colour**: the Boolean `Term.hasColour` decides
`PlainTerm`. -/
theorem plainTerm_iff_hasColour_eq_false : ∀ t : Term signature, PlainTerm t ↔ t.hasColour = false
  | .var x => ⟨fun _ => rfl, fun _ => .var x⟩
  | .app (.plain f) args => by
      constructor
      · exact PlainTerm.hasColour_eq_false
      · intro h
        refine .app f args fun i => (plainTerm_iff_hasColour_eq_false (args i)).mpr ?_
        have := (List.any_eq_false.mp h) i (List.mem_finRange i)
        simpa using this
  | .app (.colour b f hf) args => by
      constructor
      · intro h; cases h
      · intro h; simp [Term.hasColour] at h

theorem decide_not_plain_eq_hasColour (t : Term signature) :
    (@decide (¬ PlainTerm t) (Classical.propDecidable _)) = t.hasColour := by
  by_cases h : PlainTerm t
  · simp [h, (plainTerm_iff_hasColour_eq_false t).mp h]
  · have : t.hasColour = true := by
      cases hc : t.hasColour
      · exact absurd ((plainTerm_iff_hasColour_eq_false t).mpr hc) h
      · rfl
    simp [h, this]

/-- **The rays of a star that have a colour**, in order: those kept by erasing the plain rays. -/
def colouredRays (s : RawStar signature) : List (Term signature) :=
  (List.ofFn s.2).filter fun t => t.hasColour

/-- **`erasePlain` star by star, with the computable filter**. -/
theorem erasePlain_apply (Φ : RawConstellation signature) (k : Nat) :
    erasePlain Φ k = (Φ k).map fun s => listStar (colouredRays s) := by
  unfold erasePlain
  rw [keepRays_apply]
  cases Φ k with
  | none => rfl
  | some s =>
      simp only [Option.map_some, Option.some.injEq]
      unfold starKeep colouredRays
      congr 1
      exact List.filter_congr fun t _ => by rw [decide_not_plain_eq_hasColour]

end Erase

/-! ## Reading a ray at a leaf -/

section Rays

/-- **The parts of a ray with a coloured head**: its sign, its colour and its first argument, if
it is one. -/
def siteRayParts : Term signature → Option (Bool × Nat × Term signature)
  | .app (.colour b f _) args =>
      if h : 0 < signature.arity f then some (b, f, args ⟨0, h⟩) else none
  | _ => none

/-- **A site ray's parts.** -/
theorem siteRayParts_siteRay (b : Bool) (ℓ : StableSite) (u : Term signature) :
    siteRayParts (siteRay b ℓ u) = some (b, ℓ.colour, u) := by
  have h : 0 < signature.arity ℓ.colour := arity_site ℓ
  show (if h : 0 < signature.arity ℓ.colour then some (b, ℓ.colour, u) else none) = _
  rw [dite_eq_left h]

/-- **A ray with a site's colour is the site ray of its parts.** -/
theorem eq_siteRay_of_parts {t u : Term signature} {b : Bool} {f : Nat} {ℓ : StableSite}
    (h : siteRayParts t = some (b, f, u)) (hf : f = ℓ.colour) : t = siteRay b ℓ u := by
  cases t with
  | var x => cases h
  | app head args =>
    cases head with
    | plain f' => cases h
    | colour b' f' hc =>
      simp only [siteRayParts] at h
      split at h
      · rename_i harity
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        subst hf
        have hone : signature.arity ℓ.colour = 1 := arity_of_colourable ℓ.colour_colourable
        have hargs : ∀ i, args i = args ⟨0, harity⟩ := fun i => by
          congr 1
          apply Fin.ext
          have hi : i.val < signature.arity ℓ.colour := i.isLt
          show i.val = 0
          omega
        unfold siteRay colouredBy
        congr 1
        funext i
        rw [hargs i]
      · cases h

/-- **The leaf of the given colour**, among `leaves`. -/
def leafOfColour (leaves : List SequentVertex) (f : Nat) : Option SequentVertex :=
  leaves.find? fun u => (StableSite.address u).colour == f

theorem leafOfColour_spec {leaves : List SequentVertex} {f : Nat} {u : SequentVertex}
    (h : leafOfColour leaves f = some u) : u ∈ leaves ∧ (StableSite.address u).colour = f := by
  unfold leafOfColour at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  simpa using List.find?_some h

theorem leafOfColour_eq {leaves : List SequentVertex} {u : SequentVertex} (hu : u ∈ leaves) :
    leafOfColour leaves (StableSite.address u).colour = some u := by
  cases h : leafOfColour leaves (StableSite.address u).colour with
  | none =>
      exact absurd (List.find?_eq_none.mp h u hu) (by simp)
  | some v =>
      have hv := (leafOfColour_spec h).2
      exact congrArg some (StableSite.address.inj (StableSite.colour_injective hv))

/-- **A ray read as a leaf ray** `±s_u(X)`: its sign, its leaf and its variable. -/
def rayLeaf (leaves : List SequentVertex) (t : Term signature) :
    Option (Bool × SequentVertex × Nat) :=
  match siteRayParts t with
  | some (b, f, .var x) => (leafOfColour leaves f).map fun u => (b, u, x)
  | _ => none

theorem rayLeaf_siteRay {leaves : List SequentVertex} {u : SequentVertex} (hu : u ∈ leaves)
    (b : Bool) (x : Nat) : rayLeaf leaves (siteRay b (.address u) (.var x)) = some (b, u, x) := by
  unfold rayLeaf
  rw [siteRayParts_siteRay]
  simp only [leafOfColour_eq hu, Option.map_some]

theorem rayLeaf_spec {leaves : List SequentVertex} {t : Term signature} {b : Bool}
    {u : SequentVertex} {x : Nat} (h : rayLeaf leaves t = some (b, u, x)) :
    u ∈ leaves ∧ t = siteRay b (.address u) (.var x) := by
  unfold rayLeaf at h
  split at h
  · rename_i b' f x' heq
    rw [Option.map_eq_some_iff] at h
    obtain ⟨v, hv, hb⟩ := h
    simp only [Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl, rfl⟩ := hb
    obtain ⟨hmem, hf⟩ := leafOfColour_spec hv
    exact ⟨hmem, eq_siteRay_of_parts heq hf.symm⟩
  · cases h

end Rays

/-! ## Reading a star as a link -/

section Stars

/-- **A star read as a polarised link star**: its two rays are leaf rays of opposite signs, with
one variable; the link is (its positive leaf, its negative one). -/
def wireOf (leaves : List SequentVertex) (s : RawStar signature) :
    Option (SequentVertex × SequentVertex) :=
  if h : s.1 = 2 then
    match rayLeaf leaves (s.2 ⟨0, by omega⟩), rayLeaf leaves (s.2 ⟨1, by omega⟩) with
    | some (b, u, x), some (b', u', x') =>
        if b ≠ b' ∧ x = x' then some (if b then (u, u') else (u', u)) else none
    | _, _ => none
  else none

/-- **A star that reads as a link is the polarised link star**, up to the order of its rays and
the variable. -/
theorem wireOf_sound {leaves : List SequentVertex} {s : RawStar signature}
    {u v : SequentVertex} (h : wireOf leaves s = some (u, v)) :
    u ∈ leaves ∧ v ∈ leaves ∧ Nonempty (s.VariantMap (oneLinkStar u v)) := by
  unfold wireOf at h
  split at h
  · rename_i h2
    obtain ⟨n, f⟩ := s
    simp only at h2
    subst h2
    split at h
    · rename_i b w x b' w' x' h₀ h₁
      simp only at h₀ h₁
      split at h
      · rename_i hcond
        obtain ⟨hbb, rfl⟩ := hcond
        obtain ⟨hw, e₀⟩ := rayLeaf_spec h₀
        obtain ⟨hw', e₁⟩ := rayLeaf_spec h₁
        have hs : (⟨2, f⟩ : RawStar signature) =
            binaryStar (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
          show (⟨2, _⟩ : RawStar signature) = ⟨2, _⟩
          congr 1
          funext q
          match q with
          | ⟨0, _⟩ => rfl
          | ⟨1, _⟩ => rfl
        have hswap : ∀ (c : Bool) (a a' : SequentVertex),
            Nonempty ((binaryStar (siteRay c (.address a) (.var x))
              (siteRay (!c) (.address a') (.var x))).VariantMap
              (binaryStar (siteRay c (.address a) X) (siteRay (!c) (.address a') X))) := by
          intro c a a'
          obtain ⟨ρ, hρ⟩ := VariablePermutation.exists_extending [(x, 0)] (by simp)
          have hx : ρ.forward x = 0 := hρ (x, 0) List.mem_cons_self
          refine ⟨⟨IndexBijection.identity _, ρ, fun i => ?_⟩⟩
          match i with
          | ⟨0, _⟩ =>
              show siteRay c (.address a) (.var (ρ.forward x)) = siteRay c (.address a) X
              rw [hx]; rfl
          | ⟨1, _⟩ =>
              show siteRay (!c) (.address a') (.var (ρ.forward x)) = siteRay (!c) (.address a') X
              rw [hx]; rfl
        rw [hs, e₀, e₁]
        cases b with
        | true =>
            obtain rfl : b' = false := by simpa using hbb.symm
            simp only [ite_true] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            exact ⟨hw, hw', (hswap true w w')⟩
        | false =>
            obtain rfl : b' = true := by
              cases b' with
              | true => rfl
              | false => exact absurd rfl hbb
            simp only [Bool.false_eq_true, ite_false] at h
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
            obtain ⟨a⟩ := hswap false w w'
            refine ⟨hw', hw, ⟨a.trans (binaryStar_swap _ _)⟩⟩
      · cases h
    · cases h
  · cases h


/-- **A ray renamed to a link star's ray** is that ray with another variable. -/
theorem rename_wire_ray {ρ : VariablePermutation} {f : Term signature} {b : Bool}
    {u : SequentVertex}
    (h : Term.rename ρ.forward f = siteRay b (.address u) X) :
    f = siteRay b (.address u) (.var (ρ.backward 0)) := by
  have h' := congrArg (Term.rename ρ.backward) h
  rw [Term.rename_comp, show ρ.backward ∘ ρ.forward = id from funext ρ.leftInv,
    Term.rename_id] at h'
  rw [h', rename_siteRay]
  rfl

/-- **The polarised link star reads as its link**, up to a variant: any order of its two rays and
any variable. -/
theorem wireOf_complete {leaves : List SequentVertex} {u v : SequentVertex} (hu : u ∈ leaves)
    (hv : v ∈ leaves) {s : RawStar signature} (m : s.VariantMap (oneLinkStar u v)) :
    wireOf leaves s = some (u, v) := by
  obtain ⟨n, f⟩ := s
  obtain rfl : n = 2 := IndexBijection.eq_of_fin m.rays
  have m' : RawStar.VariantMap ⟨2, f⟩ (⟨2, fun p : Fin 2 =>
      if p.val = 0 then siteRay true (.address u) X
      else siteRay false (.address v) X⟩ : RawStar signature) := m
  let y := m'.permutation.backward 0
  have ray : ∀ p : Fin 2, f (m'.rays.backward p) =
      if p.val = 0 then siteRay true (.address u) (.var y)
      else siteRay false (.address v) (.var y) := fun p => by
    have h := m'.maps (m'.rays.backward p)
    rw [m'.rays.rightInv] at h
    simp only at h
    split at h
    · rename_i hp
      rw [ite_eq_left hp]
      exact rename_wire_ray h
    · rename_i hp
      rw [ite_eq_right hp]
      exact rename_wire_ray h
  let q₀ := m'.rays.backward ⟨0, Nat.zero_lt_succ 1⟩
  let q₁ := m'.rays.backward ⟨1, Nat.lt_succ_self 1⟩
  have hne : q₀ ≠ q₁ := fun h => by
    have := congrArg m'.rays.forward h
    rw [m'.rays.rightInv, m'.rays.rightInv] at this
    exact absurd (congrArg Fin.val this) Nat.zero_ne_one
  have r₀ : f q₀ = siteRay true (.address u) (.var y) := ray ⟨0, Nat.zero_lt_succ 1⟩
  have r₁ : f q₁ = siteRay false (.address v) (.var y) := ray ⟨1, Nat.lt_succ_self 1⟩
  have hu' := rayLeaf_siteRay hu true y
  have hv' := rayLeaf_siteRay hv false y
  unfold wireOf
  rw [dite_eq_left (show (⟨2, f⟩ : RawStar signature).1 = 2 from rfl)]
  have hbool : ∀ p : Fin 2, p = ⟨0, Nat.zero_lt_succ 1⟩ ∨ p = ⟨1, Nat.lt_succ_self 1⟩ := fun p => by
    match p with
    | ⟨0, _⟩ => exact .inl rfl
    | ⟨1, _⟩ => exact .inr rfl
  rcases hbool q₀ with e₀ | e₀ <;> rcases hbool q₁ with e₁ | e₁
  · exact absurd (e₀.trans e₁.symm) hne
  · rw [e₀] at r₀
    rw [e₁] at r₁
    simp only [r₀, r₁, hu', hv']
    simp
  · rw [e₀] at r₀
    rw [e₁] at r₁
    simp only [r₀, r₁, hu', hv']
    simp
  · exact absurd (e₀.trans e₁.symm) hne

end Stars

/-! ## The links read off a constellation -/

section Links

/-- **A constellation whose stars are the link stars of a pair function presents their vehicle**,
the pairs listed by the stars' indices: the enumeration of track A's
`exists_vehicle_of_wireShaped`, with the pairs given. -/
theorem presents_of_pairs {Φ : RawConstellation signature} {N : Nat} (hN : Φ.SupportBelow N)
    (pair : Nat → SequentVertex × SequentVertex)
    (hpair : ∀ k s, Φ k = some s → Nonempty (s.VariantMap (oneLinkStar (pair k).1 (pair k).2))) :
    Φ.PresentationEquivalent
      (oneLinkingVehicle (((List.range N).filter fun k => (Φ k).isSome).map pair)) := by
  let enum : List Nat := (List.range N).filter fun k => (Φ k).isSome
  have hmem : ∀ k, k ∈ enum ↔ (Φ k).isSome := fun k => by
    simp only [enum, List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hnd : enum.Nodup := List.nodup_range.filter _
  have happ : ∀ j, oneLinkingVehicle (enum.map pair) j =
      (enum[j]?).map fun k => oneLinkStar (pair k).1 (pair k).2 := fun j => by
    rw [oneLinkingVehicle_apply, List.getElem?_map, Option.map_map]
    rfl
  have hlt : ∀ j, (oneLinkingVehicle (enum.map pair) j).isSome → j < enum.length := fun j h => by
    rw [happ] at h
    rcases Nat.lt_or_ge j enum.length with h' | h'
    · exact h'
    · simp [List.getElem?_eq_none h'] at h
  have hsome : ∀ j, j < enum.length → (oneLinkingVehicle (enum.map pair) j).isSome := fun j h => by
    rw [happ, List.getElem?_eq_getElem h]
    rfl
  have hidx : ∀ k, (Φ k).isSome → enum.idxOf k < enum.length := fun k h =>
    List.idxOf_lt_length_of_mem ((hmem k).mpr h)
  refine ⟨{
    occurrence :=
      { forward := fun o => ⟨enum.idxOf o.val, hsome _ (hidx o.val o.property)⟩
        backward := fun o => ⟨enum[o.val]'(hlt _ o.property),
          (hmem _).mp (List.getElem_mem _)⟩
        leftInv := fun o => Subtype.ext (List.getElem_idxOf (hidx o.val o.property))
        rightInv := fun o => Subtype.ext (hnd.idxOf_getElem _ (hlt _ o.property)) }
    star := fun o => Classical.choice ?_ }⟩
  obtain ⟨k, hk⟩ := o
  have h₁ : Φ k = some (Φ.starAt ⟨k, hk⟩) := (Option.some_get hk).symm
  have h₂ : (oneLinkingVehicle (enum.map pair)).starAt
      ⟨enum.idxOf k, hsome _ (hidx k hk)⟩ = oneLinkStar (pair k).1 (pair k).2 := by
    have := happ (enum.idxOf k)
    rw [List.getElem?_eq_getElem (hidx k hk), List.getElem_idxOf (hidx k hk)] at this
    simp [RawConstellation.starAt, this]
  show Nonempty ((Φ.starAt ⟨k, hk⟩).VariantMap ((oneLinkingVehicle (enum.map pair)).starAt
    ⟨enum.idxOf k, hsome _ (hidx k hk)⟩))
  rw [h₂]
  exact hpair k _ h₁

/-- **The star at `k` with its plain rays erased**, as a link, if it reads as one: its stars' rays
of a colour, read by `wireOf` at the leaves of `⊢ Γ`. -/
def linkAt (Γ : List Formula) (Φ : RawConstellation signature) (k : Nat) :
    Option (SequentVertex × SequentVertex) :=
  ((Φ k).map fun s => listStar (colouredRays s)).bind (wireOf (leafVertices Γ 0))

/-- **The indices of the stars of `Φ`**, below `N`. -/
def occupied (N : Nat) (Φ : RawConstellation signature) : List Nat :=
  (List.range N).filter fun k => (Φ k).isSome

/-- **The links read off `Φ`**, in the order of its stars. -/
def readLinks (Γ : List Formula) (N : Nat) (Φ : RawConstellation signature) : Links :=
  (occupied N Φ).filterMap (linkAt Γ Φ)

/-- **Every star of `Φ` reads as a link** once its plain rays are erased. -/
def allLinks (Γ : List Formula) (N : Nat) (Φ : RawConstellation signature) : Bool :=
  (occupied N Φ).all fun k => (linkAt Γ Φ k).isSome

/-- **Erasing the plain rays keeps the stars.** -/
theorem isSome_erasePlain (Φ : RawConstellation signature) (k : Nat) :
    (erasePlain Φ k).isSome = (Φ k).isSome := by
  rw [erasePlain_apply, Option.isSome_map]

/-- **And the bound of the support.** -/
theorem erasePlain_supportBelow {Φ : RawConstellation signature} {N : Nat}
    (hN : Φ.SupportBelow N) : (erasePlain Φ).SupportBelow N := fun k hk => by
  rw [isSome_erasePlain] at hk
  exact hN k hk

/-- **A filter-map that never filters is a map.** -/
theorem filterMap_eq_map_of {α β : Type} {f : α → Option β} {g : α → β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = some (g x)) → l.filterMap f = l.map g
  | [], _ => rfl
  | a :: l, h => by
      rw [List.filterMap_cons, h a List.mem_cons_self]
      simp only [List.map_cons, filterMap_eq_map_of fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- A default pair, for the indices of no star. -/
def noPair : SequentVertex × SequentVertex := ((0, []), (0, []))

/-- **When every star reads as a link, the erased constellation presents the vehicle of the links
read off.** -/
theorem erasePlain_presents_readLinks {Γ : List Formula} {N : Nat} {Φ : RawConstellation signature}
    (hN : Φ.SupportBelow N) (h : allLinks Γ N Φ = true) :
    (erasePlain Φ).PresentationEquivalent (oneLinkingVehicle (readLinks Γ N Φ)) := by
  have hlink : ∀ k ∈ occupied N Φ, linkAt Γ Φ k = some ((linkAt Γ Φ k).getD noPair) :=
    fun k hk => by
      have := (List.all_eq_true.mp h) k hk
      obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp this
      rw [hp, Option.getD_some]
  have hocc : ∀ k, (Φ k).isSome → k ∈ occupied N Φ := fun k hk =>
    List.mem_filter.mpr ⟨List.mem_range.mpr (hN k hk), hk⟩
  have hfilter : ((List.range N).filter fun k => (erasePlain Φ k).isSome) = occupied N Φ := by
    unfold occupied
    exact List.filter_congr fun k _ => by rw [isSome_erasePlain]
  have hp := presents_of_pairs (Φ := erasePlain Φ) (erasePlain_supportBelow hN)
    (fun k => (linkAt Γ Φ k).getD noPair) (fun k s hk => by
      have hΦ : (Φ k).isSome := by rw [← isSome_erasePlain, hk]; rfl
      obtain ⟨p, hp⟩ : ∃ p, linkAt Γ Φ k = some p := ⟨_, hlink k (hocc k hΦ)⟩
      have hw : wireOf (leafVertices Γ 0) s = some p := by
        have := hp
        unfold linkAt at this
        rw [← erasePlain_apply, hk, Option.bind_some] at this
        exact this
      rw [hp, Option.getD_some]
      exact (wireOf_sound hw).2.2)
  rw [hfilter] at hp
  have : (occupied N Φ).map (fun k => (linkAt Γ Φ k).getD noPair) = readLinks Γ N Φ := by
    unfold readLinks
    exact (filterMap_eq_map_of hlink).symm
  rwa [this] at hp

end Links

/-! ## The linking is correct -/

section Correct

/-- **A pair is typed**: its first leaf is an atom `Xᵢ`, its second the leaf of `Xᵢ^⊥`. -/
def dualCheck (Γ : List Formula) (e : SequentVertex × SequentVertex) : Bool :=
  (leafLabel Γ e.1).IsPositiveAtom && decide (leafLabel Γ e.2 = (leafLabel Γ e.1).dual)

/-- **The checks on the links read off**: the ends are the leaves, each once; each pair joins an
atom to its dual, the atom first; and the structure is `CorrectMLL` (the Danos–Regnier criterion,
through the library's Boolean, whose running time is exponential in the number of pars). -/
def checkLinking (Γ : List Formula) (L : Links) : Bool :=
  ((L.flatMap fun e => [e.1, e.2]).isPerm (leafVertices Γ 0) && L.all (dualCheck Γ)) &&
    (structureOf Γ L).CorrectMLL

/-- **A leaf is a vertex with its label.** -/
theorem exists_leafLabel {Γ : List Formula} {x : SequentVertex} (hx : x ∈ leafVertices Γ 0) :
    IsVertex Γ x (leafLabel Γ x) := by
  obtain ⟨C, hC, -⟩ := mem_leafVertices_iff.mp hx
  rw [leafLabel_of_isVertex hC]
  exact hC

/-- **Links that pass the checks are a correct linking, oriented.** -/
theorem checkLinking_sound {Γ : List Formula} {L : Links} (h : checkLinking Γ L = true) :
    IsCorrectLinking Γ L ∧ orient Γ L = L := by
  obtain ⟨h₁₂, h₃⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h₁₂
  have hlink : IsLinking Γ L := List.isPerm_iff.mp h₁
  have typed : ∀ e ∈ L, ∃ i, IsVertex Γ e.1 (.atom i) ∧ IsVertex Γ e.2 (.negAtom i) :=
      fun e he => by
    have hd := List.all_eq_true.mp h₂ e he
    unfold dualCheck at hd
    obtain ⟨hp, hd⟩ := (Bool.and_eq_true _ _).mp hd
    have hd : leafLabel Γ e.2 = (leafLabel Γ e.1).dual := of_decide_eq_true hd
    have v₁ := exists_leafLabel (mem_leafVertices hlink he).1
    have v₂ := exists_leafLabel (mem_leafVertices hlink he).2
    rw [hd] at v₂
    cases hc : leafLabel Γ e.1 with
    | atom i =>
        rw [hc] at v₁ v₂
        exact ⟨i, v₁, v₂⟩
    | negAtom i => rw [hc] at hp; cases hp
    | tensor a b => rw [hc] at hp; cases hp
    | par a b => rw [hc] at hp; cases hp
  refine ⟨⟨hlink, fun e he => ?_, h₃⟩, orient_eq_self fun e he => ?_⟩
  · obtain ⟨i, h₁, h₂⟩ := typed e he
    exact ⟨.atom i, h₁, rfl, h₂⟩
  · obtain ⟨i, h₁, -⟩ := typed e he
    exact ⟨i, h₁⟩

/-- **A correct linking, oriented, passes the checks.** -/
theorem checkLinking_complete {Γ : List Formula} {L : Links} (hL : IsCorrectLinking Γ L)
    (ht : ∀ e ∈ L, ∃ i, IsVertex Γ e.1 (.atom i) ∧ IsVertex Γ e.2 (.negAtom i)) :
    checkLinking Γ L = true := by
  refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨List.isPerm_iff.mpr hL.linking,
    List.all_eq_true.mpr fun e he => ?_⟩, hL.correct⟩
  obtain ⟨i, h₁, h₂⟩ := ht e he
  have e₁ := leafLabel_of_isVertex h₁
  have e₂ := leafLabel_of_isVertex h₂
  unfold dualCheck
  rw [e₁, e₂]
  simp only [Formula.dual, Formula.IsPositiveAtom, decide_eq_true_eq, Bool.true_and]

end Correct

/-! ## The recogniser -/

section Recogniser

/-- **The recogniser of `⊢ Γ`**, for a constellation with support below `N`: every star, its plain
rays erased, reads as a polarised link, and the links read off are a correct linking of `⊢ Γ`. -/
def recognise (Γ : List Formula) (N : Nat) (Φ : RawConstellation signature) : Bool :=
  allLinks Γ N Φ && checkLinking Γ (readLinks Γ N Φ)

variable {Γ : List Formula} {N : Nat} {Φ : RawConstellation signature}

/-- **Soundness**: what the recogniser accepts is, its plain rays erased, a definable arrow. -/
theorem definable_of_recognise
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hN : Φ.SupportBelow N) (h : recognise Γ N Φ = true) :
    IsDefinableArrow (rootPlacement Γ 0) (erasePlain Φ) := by
  obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
  obtain ⟨hL, ho⟩ := checkLinking_sound h₂
  have hv : vehicle Γ (readLinks Γ N Φ) = oneLinkingVehicle (readLinks Γ N Φ) := by
    unfold vehicle
    rw [ho]
  have e := erasePlain_presents_readLinks hN h₁
  rw [← hv] at e
  exact (IsDefinableArrow.congr (PlainSiteEquivalent.of_equivalent e)).mpr
    (vehicle_isDefinableArrow hMGU hL)

/-- **Erasing no plain ray is nothing.** -/
theorem erasePlain_eq_self_of_not_plain {Ψ : RawConstellation signature}
    (h : ∀ (k p : Nat) (x : Term signature), Ψ.rayRef k p = some x → ¬ PlainTerm x) :
    erasePlain Ψ = Ψ := by
  funext k
  rw [erasePlain_apply]
  cases hk : Ψ k with
  | none => rfl
  | some s =>
      simp only [Option.map_some]
      congr 1
      have hall : colouredRays s = List.ofFn s.2 := by
        unfold colouredRays
        refine List.filter_eq_self.mpr fun t ht => ?_
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
        have hx : Ψ.rayRef k i.val = some (s.2 i) := by
          have hp : i.val < s.1 := i.isLt
          rw [RawConstellation.rayRef, hk]
          simp [hp]
        have hnp := h k i.val _ hx
        rw [plainTerm_iff_hasColour_eq_false] at hnp
        simpa using hnp
      rw [hall, listStar_ofFn]

/-- **Completeness**: the recogniser accepts every definable arrow up to erasing plain rays. -/
theorem recognise_of_definableUpToErased
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hN : Φ.SupportBelow N) (h : DefinableUpToErased (rootPlacement Γ 0) Φ) :
    recognise Γ N Φ = true := by
  obtain ⟨Φ', hd, hsame⟩ := h
  have hnp := wireShaped_not_plain hd.wires
  have hE : IsDefinableArrow (rootPlacement Γ 0) (erasePlain Φ) := by
    have hs : PlainSiteEquivalent (erasePlain Φ) Φ' := by
      have := hsame
      unfold SameErased at this
      rwa [erasePlain_eq_self_of_not_plain hnp] at this
    exact (IsDefinableArrow.congr hs).mpr hd
  obtain ⟨L, hL, hEq⟩ := exists_correctLinking hMGU hE
  let O := orient Γ L
  have hO : IsLinking Γ O := isLinking_orient hL.linking
  have htyped : ∀ e ∈ O, ∃ i, IsVertex Γ e.1 (.atom i) ∧ IsVertex Γ e.2 (.negAtom i) :=
    orient_typed hL.dual
  obtain ⟨d, hm, hd'⟩ := hL.exists_derivation
  have hdO : LinkEquiv d.linking O := hd'.trans (linkEquiv_orient Γ L)
  obtain ⟨e⟩ := hEq
  let e' : (erasePlain Φ).PresentationEquiv (oneLinkingVehicle O) := e
  have hjlt : ∀ o : (oneLinkingVehicle O).Occurrence, o.val < O.length := fun o => by
    have := o.property
    rw [oneLinkingVehicle_apply] at this
    rcases Nat.lt_or_ge o.val O.length with h | h
    · exact h
    · simp [List.getElem?_eq_none h] at this
  have hstar : ∀ o : (oneLinkingVehicle O).Occurrence, (oneLinkingVehicle O).starAt o =
      oneLinkStar (O[o.val]'(hjlt o)).1 (O[o.val]'(hjlt o)).2 := fun o => by
    have := hjlt o
    simp [RawConstellation.starAt, oneLinkingVehicle_apply, this]
  let idx : Nat → Nat := fun k => if hk : (erasePlain Φ k).isSome then
    (e'.occurrence.forward ⟨k, hk⟩).val else 0
  have hidx : ∀ k, (Φ k).isSome → idx k < O.length ∧
      linkAt Γ Φ k = some (O.getD (idx k) noPair) := fun k hk => by
    have hk' : (erasePlain Φ k).isSome := by rw [isSome_erasePlain]; exact hk
    have hlt : idx k < O.length := by
      show (if hk : (erasePlain Φ k).isSome then (e'.occurrence.forward ⟨k, hk⟩).val else 0) < _
      rw [dite_eq_left hk']
      exact hjlt _
    refine ⟨hlt, ?_⟩
    have m := e'.star ⟨k, hk'⟩
    rw [hstar (e'.occurrence.forward ⟨k, hk'⟩)] at m
    have hs : erasePlain Φ k = some ((erasePlain Φ).starAt ⟨k, hk'⟩) := (Option.some_get hk').symm
    have hmem : O[(e'.occurrence.forward ⟨k, hk'⟩).val]'(hjlt _) ∈ O := List.getElem_mem _
    have hw : wireOf (leafVertices Γ 0) ((erasePlain Φ).starAt ⟨k, hk'⟩) =
        some ((O[(e'.occurrence.forward ⟨k, hk'⟩).val]'(hjlt _)).1,
          (O[(e'.occurrence.forward ⟨k, hk'⟩).val]'(hjlt _)).2) :=
      wireOf_complete (mem_leafVertices hO hmem).1 (mem_leafVertices hO hmem).2 m
    have hidxeq : idx k = (e'.occurrence.forward ⟨k, hk'⟩).val := by
      show (if hk : (erasePlain Φ k).isSome then (e'.occurrence.forward ⟨k, hk⟩).val else 0) = _
      rw [dite_eq_left hk']
    unfold linkAt
    rw [← erasePlain_apply, hs, Option.bind_some, hw, hidxeq]
    simp [List.getElem?_eq_getElem (hjlt _)]
  have hocc : ∀ k, k ∈ occupied N Φ ↔ (Φ k).isSome := fun k => by
    unfold occupied
    simp only [List.mem_filter, List.mem_range]
    exact ⟨fun h => h.2, fun h => ⟨hN k h, h⟩⟩
  have hall : allLinks Γ N Φ = true := List.all_eq_true.mpr fun k hk => by
    rw [(hidx k ((hocc k).mp hk)).2]
    rfl
  have hread : readLinks Γ N Φ = ((occupied N Φ).map idx).map fun j => O.getD j noPair := by
    unfold readLinks
    rw [filterMap_eq_map_of (g := fun k => O.getD (idx k) noPair)
      fun k hk => (hidx k ((hocc k).mp hk)).2, List.map_map]
    rfl
  have hinj : ∀ a b, (Φ a).isSome → (Φ b).isSome → idx a = idx b → a = b := fun a b ha hb heq => by
    have ha' : (erasePlain Φ a).isSome := by rw [isSome_erasePlain]; exact ha
    have hb' : (erasePlain Φ b).isSome := by rw [isSome_erasePlain]; exact hb
    have ea : idx a = (e'.occurrence.forward ⟨a, ha'⟩).val := by
      show (if hk : (erasePlain Φ a).isSome then (e'.occurrence.forward ⟨a, hk⟩).val else 0) = _
      rw [dite_eq_left ha']
    have eb : idx b = (e'.occurrence.forward ⟨b, hb'⟩).val := by
      show (if hk : (erasePlain Φ b).isSome then (e'.occurrence.forward ⟨b, hk⟩).val else 0) = _
      rw [dite_eq_left hb']
    have hval : e'.occurrence.forward ⟨a, ha'⟩ = e'.occurrence.forward ⟨b, hb'⟩ :=
      Subtype.ext (ea ▸ eb ▸ heq)
    have := congrArg e'.occurrence.backward hval
    rw [e'.occurrence.leftInv, e'.occurrence.leftInv] at this
    exact congrArg Subtype.val this
  have hperm : ((occupied N Φ).map idx).Perm (List.range O.length) := by
    refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun j => ?_
    · exact List.pairwise_map.mpr ((List.nodup_range.filter _).imp_of_mem fun {a b} ha hb hne heq =>
        hne (hinj a b ((hocc a).mp ha) ((hocc b).mp hb) heq))
    · simp only [List.mem_map, List.mem_range]
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact (hidx k ((hocc k).mp hk)).1
      · intro hj
        let o : (oneLinkingVehicle O).Occurrence := ⟨j, by
          rw [oneLinkingVehicle_apply, List.getElem?_eq_getElem hj]; rfl⟩
        let b := e'.occurrence.backward o
        have hb : e'.occurrence.forward b = o := e'.occurrence.rightInv o
        have hbΦ : (Φ b.val).isSome := by rw [← isSome_erasePlain]; exact b.property
        refine ⟨b.val, (hocc b.val).mpr hbΦ, ?_⟩
        have : idx b.val = (e'.occurrence.forward ⟨b.val, b.property⟩).val := by
          show (if hk : (erasePlain Φ b.val).isSome then (e'.occurrence.forward ⟨b.val, hk⟩).val
            else 0) = _
          rw [dite_eq_left b.property]
        rw [this]
        exact congrArg Subtype.val hb
  have hO' : (List.range O.length).map (fun j => O.getD j noPair) = O :=
    List.ext_getElem (by simp) fun n h₁ h₂ => by
      simp only [List.getElem_map, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h₂, Option.getD_some]
  have hpermL : (readLinks Γ N Φ).Perm O := by
    rw [hread]
    have := hperm.map fun j => O.getD j noPair
    rwa [hO'] at this
  have hlinkL : IsLinking Γ (readLinks Γ N Φ) := (hpermL.flatMap_right _).trans hO
  have hcorrect : IsCorrectLinking Γ (readLinks Γ N Φ) :=
    isCorrectLinking_of_derivation d hm hlinkL (hdO.trans ⟨O, Reorient.refl O, hpermL.symm⟩)
  have hcheck : checkLinking Γ (readLinks Γ N Φ) = true :=
    checkLinking_complete hcorrect fun x hx => htyped x (hpermL.mem_iff.mp hx)
  unfold recognise
  rw [hall, hcheck]
  rfl

/-- **The recogniser decides definability up to erasing the plain rays**, at the root placement of
`⊢ Γ`. -/
theorem recognise_iff_definableUpToErased
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hN : Φ.SupportBelow N) :
    recognise Γ N Φ = true ↔ DefinableUpToErased (rootPlacement Γ 0) Φ :=
  ⟨fun h => ⟨erasePlain Φ, definable_of_recognise hMGU hN h, sameErased_erasePlain Φ⟩,
    recognise_of_definableUpToErased hMGU hN⟩

/-! ## Without erasing: the definable arrows themselves -/

/-- **No star below `N` has a plain ray.** -/
def noPlainRays (N : Nat) (Φ : RawConstellation signature) : Bool :=
  (occupied N Φ).all fun k => match Φ k with
    | some s => (List.ofFn s.2).all Term.hasColour
    | none => true

theorem not_plain_of_noPlainRays (hN : Φ.SupportBelow N) (h : noPlainRays N Φ = true) :
    ∀ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x → ¬ PlainTerm x := by
  intro k p x hx hp
  have hk := RawConstellation.isSome_of_rayRef hx
  have hmem : k ∈ occupied N Φ := List.mem_filter.mpr ⟨List.mem_range.mpr (hN k hk), hk⟩
  have hall := List.all_eq_true.mp h k hmem
  cases hs : Φ k with
  | none => rw [hs] at hk; cases hk
  | some s =>
      rw [hs] at hall
      have hx' : (if h : p < s.1 then some (s.2 ⟨p, h⟩) else none) = some x := by
        rw [← hx, RawConstellation.rayRef, hs]
      by_cases hlt : p < s.1
      · rw [dite_eq_left hlt] at hx'
        have hc := List.all_eq_true.mp hall (s.2 ⟨p, hlt⟩) (List.mem_ofFn.mpr ⟨_, rfl⟩)
        rw [Option.some.inj hx', (plainTerm_iff_hasColour_eq_false _).mp hp] at hc
        exact Bool.false_ne_true hc
      · rw [dite_eq_right hlt] at hx'
        cases hx'

theorem noPlainRays_of_not_plain
    (h : ∀ (k p : Nat) (x : Term signature), Φ.rayRef k p = some x → ¬ PlainTerm x) :
    noPlainRays N Φ = true := by
  refine List.all_eq_true.mpr fun k _ => ?_
  cases hs : Φ k with
  | none => rfl
  | some s =>
      refine List.all_eq_true.mpr fun t ht => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
      have hx : Φ.rayRef k i.val = some (s.2 i) := by
        rw [RawConstellation.rayRef, hs]
        simp [i.isLt]
      cases hc : (s.2 i).hasColour with
      | true => rfl
      | false => exact absurd ((plainTerm_iff_hasColour_eq_false _).mpr hc) (h k i.val _ hx)

/-- **The recogniser decides the definable arrows**, at the root placement of `⊢ Γ`: no plain ray,
and accepted. The form that the main library can state, which has `IsDefinableArrow` but not yet
the erasure of plain rays. -/
theorem recognise_noPlainRays_iff_definable
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hN : Φ.SupportBelow N) :
    (noPlainRays N Φ && recognise Γ N Φ) = true ↔ IsDefinableArrow (rootPlacement Γ 0) Φ := by
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := (Bool.and_eq_true _ _).mp h
    have e := erasePlain_eq_self_of_not_plain (not_plain_of_noPlainRays hN h₁)
    have := definable_of_recognise hMGU hN h₂
    rwa [e] at this
  · intro h
    exact (Bool.and_eq_true _ _).mpr ⟨noPlainRays_of_not_plain (wireShaped_not_plain h.wires),
      recognise_of_definableUpToErased hMGU hN ⟨Φ, h, SameErased.refl Φ⟩⟩

/-! ## With the count: the sign test -/

/-- **At a zero-defect sequent, the recogniser decides the members that pass the sign test**: with
the count `2(k⊗ + 1) = n`, for a nonempty `⊢ Γ`, `definableUpToErased_iff`. So on those sequents
the syntactic check agrees with the observational predicate. It does not decide membership alone. -/
theorem recognise_iff_placed_signTest
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
    (hne : Γ ≠ []) (hn : 2 * (placedTensors (rootPlacement Γ 0) + 1) =
      ProbeMultiplicative.placedLeaves (rootPlacement Γ 0)) (hN : Φ.SupportBelow N) :
    recognise Γ N Φ = true ↔ placed (rootPlacement Γ 0) Φ ∧
      Orthogonal (placedSites (rootPlacement Γ 0)) (signTest (rootPlacement Γ 0)) Φ :=
  (recognise_iff_definableUpToErased hMGU hN).trans
    (definableUpToErased_iff (rootPlacement_apart Γ 0) (rootPlacement_ne_nil hne 0) hn)

end Recogniser

/-! ## Examples, checked by the kernel

At `⊢ Xᵢ, Xᵢ^⊥` (`i = 0`): the axiom's vehicle is accepted, its reversal and the mistyped axiom are
not; the axiom star padded with a plain ray is accepted (it is definable up to erasing it); the
unshared star `[+u(X), −v(Y)]`, a member (`unshared_mem`), is not. At `⊢ X₀ ⊗ X₁, X₀^⊥, X₁^⊥` the
vehicle of its proof is accepted. At `⊢ X₀, X₀^⊥, X₁, X₁^⊥` the fused-wires star, a member
(`fusedStar_mem`), is not. -/

section Examples

example : recognise [.atom 0, .negAtom 0] 1 (oneLinkingVehicle [((0, []), (1, []))]) = true := by
  decide

example : recognise [.atom 0, .negAtom 0] 1 (oneLinkingVehicle [((1, []), (0, []))]) = false := by
  decide

example : recognise [.atom 0, .negAtom 1] 1 (oneLinkingVehicle [((0, []), (1, []))]) = false := by
  decide

example : recognise [.atom 0, .negAtom 0] 1 (RawConstellation.ofList [listStar
    [siteRay true (.address (0, [])) X, siteRay false (.address (1, [])) X,
      .app (.plain 1) fun _ => X]]) = true := by
  decide

example : recognise [.atom 0, .negAtom 0] 1 (RawConstellation.ofList [listStar
    [siteRay true (.address (0, [])) X, siteRay false (.address (1, [])) (.var 1)]]) = false := by
  decide

example : recognise [.tensor (.atom 0) (.atom 1), .negAtom 0, .negAtom 1] 2
    (oneLinkingVehicle [((0, [.left]), (1, [])), ((0, [.right]), (2, []))]) = true := by
  decide

example : recognise [.atom 0, .negAtom 0, .atom 1, .negAtom 1] 1
    (RawConstellation.ofList [listStar
      [siteRay true (.address (0, [])) X, siteRay false (.address (1, [])) X,
        siteRay true (.address (2, [])) (.var 1), siteRay false (.address (3, [])) (.var 1)]]) =
      false := by
  decide

end Examples

/-! ## Membership is wider than recognition, at a zero-defect sequent

`⊢ X₀, X₀^⊥` has the count `2(k⊗ + 1) = 2 = n`. The unshared star `[+u(X), −v(Y)]` is a member of it
(`unshared_mem`), and the recogniser rejects it: so it fails the sign test, and the recogniser,
which decides the members that pass the sign test there, does not decide membership. -/

section Unshared

open ProbeMultiplicative (unshared unshared_mem)

theorem recognise_unshared :
    recognise [.atom 0, .negAtom 0] 1 (unshared (0, []) (1, [])) = false := by
  decide

theorem unshared_supportBelow : (unshared (0, []) (1, [])).SupportBelow 1 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simp at this
  omega

/-- **A member of `⊢ X₀, X₀^⊥` that fails the sign test**: the unshared star. -/
theorem unshared_mem_not_signTest
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n)) :
    placed (rootPlacement [.atom 0, .negAtom 0] 0) (unshared (0, []) (1, [])) ∧
      ¬ Orthogonal (placedSites (rootPlacement [.atom 0, .negAtom 0] 0))
        (signTest (rootPlacement [.atom 0, .negAtom 0] 0)) (unshared (0, []) (1, [])) := by
  have hm : placed (rootPlacement [.atom 0, .negAtom 0] 0) (unshared (0, []) (1, [])) :=
    unshared_mem (by decide) 0 0
  refine ⟨hm, fun ho => ?_⟩
  have h := (recognise_iff_placed_signTest hMGU (by simp) (by decide)
    unshared_supportBelow).mpr ⟨hm, ho⟩
  rw [recognise_unshared] at h
  exact Bool.false_ne_true h

end Unshared

end TranscendentalSyntax.MLL.ProbeRecognition
