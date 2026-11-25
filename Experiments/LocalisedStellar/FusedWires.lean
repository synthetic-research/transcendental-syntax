import Experiments.LocalisedStellar.VariablePairing

/-!
# The localised stellar model: two wires in one star, a member that no proof gives

On `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥` (`fusedSequent`, at its root placement `fusedPlacement`), the
fused-wires star `[+0(x), −1(x), +2(y), −3(y)]` (`fusedStar`): the two axiom wires, each with its
own variable, in one star. In the localised stellar model ((V0) in #58, C3). Like the rest of the
model, this is an experimental alternative in the blueprint's sense (role X), not ES2022 as printed;
(c) stays the established reconstruction in the main library.
- It is a member of the sequent, for every `i` and `j` (`fusedStar_mem`).
- It is an admissible arrow over the root placement: at each root it has the members' ray and no
  ray of the tests' sign (`fusedStar_isAdmissibleArrow`).
- **Negative:** it is not wire-shaped, so it is not a definable arrow (`fusedStar_not_wireShaped`,
  `fusedStar_not_definable`).

**Negative:** the sequent has no derivation without MIX (`fusedSequent_not_mixFree`, at the end
of this module), as a derivation without MIX has `k⊗ + 1` axioms, by the count of
`LocalisedStellar.MemberCount` (`mixFree_linking_length`, `LocalisedStellar.VariablePairing`). The
example is here, beside the star, so that the theory of variable pairing does not depend on it.

**Membership, as soundness for grouped wires** (`fusedStar_orthogonal`), along the proof of
`orthogonal_oneVehicle`.
- The frame `fusedStar ⊎ T` is site-matched (`siteMatched_of_varPayloads`, which is
  `VehicleSide.siteMatched` with any variables for payloads).
- Its partitions are a tree (`fusedStar_tree`): the star's one block of the four roots, and the
  test's blocks, which are single roots (`testFamily_singletons`, for a placement of literals),
  around it; a star graph, acyclic by `forest_of_singletons`.
- The star is free at its inputs (`fused_input`, `fused_free`): `wire_free` generalised to one
  positive input per variable, its outputs at leaves of the same atom; the test's stars are free
  (`testStar_free`).
- One substitution per star solves the links, and the solved tree has one class
  (`singleClass_of_solvedTreeBySubstitutions`).

No `hMGU` is used.

**Its contract here** (stated in full in `LocalisedStellar.Core`): that of
`LocalisedStellar.Soundness`, through the steps of `orthogonal_oneVehicle`, and of
`LocalisedStellar.DefinableArrows`, through wire shape and definability.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/PolycategoryFusedWires.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the same file
at `research/c3-v0-multiplicative` 97f7640), unchanged but for library forms (`isNegativeRoute` for
the probe's `litNeg`).

**Scope.** The localised, restricted reconstruction of `LocalisedStellar.Core`: counting classes, on
the library's ray-injective execution, #292's linear base and stable sites. Not ES2022 as printed,
and no equivalence with ES2022's semantics is claimed. MLL without units.
-/

namespace TranscendentalSyntax.MLL.LocalisedStellar

open SourceStellar
open SitePartition (Part IsPart Tree Forest Connected BlockPath Dom TestFamily incidence blockIndex
  canon canon_spec incidence_dual)

/-! ## The star and its sequent -/

section Star

/-- **The sequent `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`.** -/
abbrev fusedSequent (i j : Nat) : List Formula := [.atom i, .negAtom i, .atom j, .negAtom j]

/-- **Its root placement**, written out. -/
abbrev fusedPlacement (i j : Nat) : Placement :=
  [(.atom i, (0, [])), (.negAtom i, (1, [])), (.atom j, (2, [])), (.negAtom j, (3, []))]

theorem rootPlacement_fusedSequent (i j : Nat) :
    rootPlacement (fusedSequent i j) 0 = fusedPlacement i j := rfl

/-- **The root `p`**, as a site. -/
abbrev rootSite (p : Nat) : StableSite := .address (p, [])

/-- **The rays of the fused-wires star**: `+0(x), −1(x), +2(y), −3(y)`, with `x` the variable `0`
and `y` the variable `1`. -/
def fusedRay : Nat → Term signature
  | 0 => siteRay true (rootSite 0) (.var 0)
  | 1 => siteRay false (rootSite 1) (.var 0)
  | 2 => siteRay true (rootSite 2) (.var 1)
  | _ => siteRay false (rootSite 3) (.var 1)

/-- **The fused-wires star** `[+0(x), −1(x), +2(y), −3(y)]`: the two axiom wires of
`⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`, with their own variables, in one star. -/
def fusedStar : RawConstellation signature :=
  RawConstellation.ofList [⟨4, fun p => fusedRay p.val⟩]

theorem fusedStar_rayRef {k p : Nat} {x : Term signature} :
    fusedStar.rayRef k p = some x ↔ k = 0 ∧ p < 4 ∧ x = fusedRay p := by
  unfold fusedStar RawConstellation.rayRef RawConstellation.ofList
  constructor
  · intro h
    cases k with
    | zero =>
        simp only [List.getElem?_cons_zero] at h
        by_cases hp : p < 4
        · simp only [hp, ↓reduceDIte, Option.some.injEq] at h
          exact ⟨rfl, hp, h.symm⟩
        · simp [hp] at h
    | succ k => simp at h
  · rintro ⟨rfl, hp, rfl⟩
    simp [hp]

theorem fusedStar_rayRef_of {p : Nat} (hp : p < 4) : fusedStar.rayRef 0 p = some (fusedRay p) :=
  fusedStar_rayRef.mpr ⟨rfl, hp, rfl⟩

theorem fusedStar_supportBelow : fusedStar.SupportBelow 1 := fun n hn => by
  have := RawConstellation.ofList_isSome_iff.mp hn
  simpa using this

/-- **Every ray is a site ray with a variable for payload.** -/
theorem fusedRay_cases {p : Nat} (hp : p < 4) :
    (p = 0 ∧ fusedRay p = siteRay true (rootSite 0) (.var 0)) ∨
      (p = 1 ∧ fusedRay p = siteRay false (rootSite 1) (.var 0)) ∨
      (p = 2 ∧ fusedRay p = siteRay true (rootSite 2) (.var 1)) ∨
      (p = 3 ∧ fusedRay p = siteRay false (rootSite 3) (.var 1)) := by
  rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨rfl, rfl⟩)
  · exact .inr (.inr (.inl ⟨rfl, rfl⟩))
  · exact .inr (.inr (.inr ⟨rfl, rfl⟩))

theorem rootSite_inj {p q : Nat} (h : rootSite p = rootSite q) : p = q := by
  have := StableSite.address.inj h
  simp only [Prod.mk.injEq] at this
  exact this.1

variable {i j : Nat}

/-- **The sites of the placement**: its four roots. -/
theorem fusedSites_iff {ℓ : StableSite} : placedSites (fusedPlacement i j) ℓ ↔
    ℓ = rootSite 0 ∨ ℓ = rootSite 1 ∨ ℓ = rootSite 2 ∨ ℓ = rootSite 3 := by
  constructor
  · rintro ⟨c, hc, hℓ⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · exact .inl hℓ
    · exact .inr (.inl hℓ)
    · exact .inr (.inr (.inl hℓ))
    · exact .inr (.inr (.inr hℓ))
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rfl⟩
    · exact ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        List.mem_cons_self)), rfl⟩

theorem fusedPlacement_apart (i j : Nat) : PlacedApart (fusedPlacement i j) :=
  rootPlacement_apart (fusedSequent i j) 0

/-- **The literals at the roots.** -/
theorem fusedLiteral_zero : PlacedLiteral (fusedPlacement i j) (rootSite 0) (.atom i) :=
  ⟨_, List.mem_cons_self, _, rfl, rfl, rfl⟩

theorem fusedLiteral_one : PlacedLiteral (fusedPlacement i j) (rootSite 1) (.negAtom i) :=
  ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, rfl, rfl, rfl⟩

theorem fusedLiteral_two : PlacedLiteral (fusedPlacement i j) (rootSite 2) (.atom j) :=
  ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), _, rfl, rfl, rfl⟩

theorem fusedLiteral_three : PlacedLiteral (fusedPlacement i j) (rootSite 3) (.negAtom j) :=
  ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    List.mem_cons_self)), _, rfl, rfl, rfl⟩

/-- **The members' sign at each root**: `+` at the atoms, `−` at their duals. -/
theorem fusedSign_zero : placedSign (fusedPlacement i j) (rootSite 0) = true :=
  placedSign_eq_literalSign (fusedPlacement_apart i j) fusedLiteral_zero

theorem fusedSign_one : placedSign (fusedPlacement i j) (rootSite 1) = false :=
  placedSign_eq_literalSign (fusedPlacement_apart i j) fusedLiteral_one

theorem fusedSign_two : placedSign (fusedPlacement i j) (rootSite 2) = true :=
  placedSign_eq_literalSign (fusedPlacement_apart i j) fusedLiteral_two

theorem fusedSign_three : placedSign (fusedPlacement i j) (rootSite 3) = false :=
  placedSign_eq_literalSign (fusedPlacement_apart i j) fusedLiteral_three

/-- **Each ray of the star has the members' sign at its site.** -/
theorem fusedRay_sign {p : Nat} (hp : p < 4) : ∃ ℓ v, placedSites (fusedPlacement i j) ℓ ∧
    fusedRay p = siteRay (placedSign (fusedPlacement i j) ℓ) ℓ (.var v) := by
  rcases fusedRay_cases hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩
  · exact ⟨_, 0, fusedSites_iff.mpr (.inl rfl), by rw [e, fusedSign_zero]⟩
  · exact ⟨_, 0, fusedSites_iff.mpr (.inr (.inl rfl)), by rw [e, fusedSign_one]⟩
  · exact ⟨_, 1, fusedSites_iff.mpr (.inr (.inr (.inl rfl))), by rw [e, fusedSign_two]⟩
  · exact ⟨_, 1, fusedSites_iff.mpr (.inr (.inr (.inr rfl))), by rw [e, fusedSign_three]⟩

/-- **The ray at a root**: the site of each ray is the root of its position. -/
theorem fusedRay_site {p : Nat} (hp : p < 4) {b : Bool} {ℓ : StableSite} {t : Term signature}
    (h : fusedRay p = siteRay b ℓ t) : ℓ = rootSite p := by
  rcases fusedRay_cases hp with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ <;>
    rw [e] at h <;> exact (siteRay_inj h).2.1.symm

/-- **The star is a vehicle side**: site rays of the members' signs, one at each site. -/
theorem fusedStar_vehicleSide :
    VehicleSide fusedStar (placedSites (fusedPlacement i j)) (placedSign (fusedPlacement i j)) := by
  refine ⟨fun {k p x} hx => ?_, fun {ℓ k p k' p' w w'} hx hx' => ?_⟩
  · obtain ⟨rfl, hp, rfl⟩ := fusedStar_rayRef.mp hx
    obtain ⟨ℓ, v, hℓ, e⟩ := fusedRay_sign (i := i) (j := j) hp
    exact ⟨ℓ, .var v, hℓ, .var v, e⟩
  · obtain ⟨rfl, hp, e⟩ := fusedStar_rayRef.mp hx
    obtain ⟨rfl, hp', e'⟩ := fusedStar_rayRef.mp hx'
    have h₁ := fusedRay_site hp e.symm
    have h₂ := fusedRay_site hp' e'.symm
    rw [h₁] at h₂
    rw [rootSite_inj h₂]

/-- **Every payload is a variable.** -/
theorem fusedStar_payload {k p : Nat} {x : Term signature} (h : fusedStar.rayRef k p = some x) :
    ∃ b ℓ v, x = siteRay b ℓ (.var v) := by
  obtain ⟨-, hp, rfl⟩ := fusedStar_rayRef.mp h
  rcases fusedRay_cases hp with ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ | ⟨-, e⟩ <;> exact ⟨_, _, _, e⟩

/-- **The star holds each root.** -/
theorem fusedStar_holdsSite {ℓ : StableSite} :
    HoldsSite fusedStar (placedSign (fusedPlacement i j)) 0 ℓ ↔
      placedSites (fusedPlacement i j) ℓ := by
  constructor
  · rintro ⟨p, t, h⟩
    obtain ⟨-, hp, e⟩ := fusedStar_rayRef.mp h
    rw [fusedRay_site hp e.symm]
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 ∨ p = 3 by omega) with rfl | rfl | rfl | rfl
    · exact fusedSites_iff.mpr (.inl rfl)
    · exact fusedSites_iff.mpr (.inr (.inl rfl))
    · exact fusedSites_iff.mpr (.inr (.inr (.inl rfl)))
    · exact fusedSites_iff.mpr (.inr (.inr (.inr rfl)))
  · intro h
    rcases fusedSites_iff.mp h with rfl | rfl | rfl | rfl
    · exact ⟨0, .var 0, by rw [fusedSign_zero]; exact fusedStar_rayRef_of (by decide)⟩
    · exact ⟨1, .var 0, by rw [fusedSign_one]; exact fusedStar_rayRef_of (by decide)⟩
    · exact ⟨2, .var 1, by rw [fusedSign_two]; exact fusedStar_rayRef_of (by decide)⟩
    · exact ⟨3, .var 1, by rw [fusedSign_three]; exact fusedStar_rayRef_of (by decide)⟩

/-- **Its star partition is one block**, the four roots. -/
theorem fusedStar_starPartition {x y : StableSite} :
    starPartition fusedStar (placedSign (fusedPlacement i j)) x y ↔
      placedSites (fusedPlacement i j) x ∧ placedSites (fusedPlacement i j) y := by
  constructor
  · rintro ⟨k, hx, hy⟩
    obtain ⟨p, t, h⟩ := hx
    obtain ⟨rfl, -, -⟩ := fusedStar_rayRef.mp h
    exact ⟨fusedStar_holdsSite.mp ⟨p, t, h⟩, fusedStar_holdsSite.mp hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨0, fusedStar_holdsSite.mpr hx, fusedStar_holdsSite.mpr hy⟩

end Star

/-! ## The partition half: a star graph -/

section Partitions

/-- **A forest when the blocks of `Q` are single sites.** A walk that does not go back cannot leave
a block of `Q` by another link than the one it came in by, so it has at most two traversals, and
cannot return. -/
theorem forest_of_singletons {N : Nat} {P Q : Part} (hQ : ∀ x y, Q x y → x = y) :
    Forest N P Q := by
  have refs : ∀ d : DependencyDart (incidence N P Q) selectStable, ∃ ℓ, P ℓ ℓ ∧ Q ℓ ℓ ∧
      ((d.tailRef = (2 * blockIndex P ℓ, ℓ.key) ∧
          d.headRef = (2 * blockIndex Q ℓ + 1, ℓ.key)) ∨
        (d.tailRef = (2 * blockIndex Q ℓ + 1, ℓ.key) ∧
          d.headRef = (2 * blockIndex P ℓ, ℓ.key))) := fun d => by
    obtain ⟨v, w, hv, hw, hd⟩ := d.linkedRefs
    obtain ⟨ℓ, hp, hq, H⟩ := incidence_dual hv hw hd
    exact ⟨ℓ, hp, hq, H.elim (fun ⟨a, b, _⟩ => .inl ⟨a, b⟩) (fun ⟨a, b, _⟩ => .inr ⟨a, b⟩)⟩
  -- the index of a block of `Q` is its site's key
  have bQ : ∀ ℓ, Q ℓ ℓ → blockIndex Q ℓ = ℓ.key := fun ℓ h => by
    unfold blockIndex
    rw [hQ _ _ (canon_spec h)]
  -- a traversal into a block of `Q` can only be followed by its reverse
  have back : ∀ u v : DependencyDart (incidence N P Q) selectStable, v.tail = u.head →
      u.headRef.1 % 2 = 1 → u.Reverses v := fun u v hc hodd => by
    obtain ⟨ℓ, hp, hq, H⟩ := refs u
    obtain ⟨ℓ', hp', hq', H'⟩ := refs v
    have c : v.tailRef.1 = u.headRef.1 := hc
    rw [DependencyDart.reverses_iff]
    rcases H with ⟨a, b⟩ | ⟨a, b⟩
    · rcases H' with ⟨a', b'⟩ | ⟨a', b'⟩
      · rw [a', b] at c
        simp only at c
        omega
      · rw [a', b] at c
        simp only at c
        have e : ℓ'.key = ℓ.key := by rw [← bQ ℓ' hq', ← bQ ℓ hq]; omega
        obtain rfl := StableSite.key_injective e
        exact ⟨a'.trans b.symm, b'.trans a.symm⟩
    · rw [b] at hodd
      simp only at hodd
      omega
  -- a walk past a block of `Q` stops there
  have stuck : ∀ u l : DependencyDart (incidence N P Q) selectStable, DependencyWalk u l →
      u.headRef.1 % 2 = 1 → l = u := fun u l w hodd => by
    cases w with
    | single => rfl
    | cons chain forward _ => exact (forward (back _ _ chain hodd)).elim
  intro t l w hcl
  cases w with
  | single =>
      obtain ⟨ℓ, -, -, H⟩ := refs t
      have e₁ : t.tail = t.tailRef.1 := rfl
      have e₂ : t.head = t.headRef.1 := rfl
      rcases H with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a] at e₁ <;> rw [b] at e₂ <;> simp only at e₁ e₂ <;>
        omega
  | @cons _ u _ chain forward rest =>
      obtain ⟨ℓ, hp, hq, H⟩ := refs t
      rcases H with ⟨a, b⟩ | ⟨a, b⟩
      · exact forward (back t u chain (by rw [b]; simp only; omega))
      · obtain ⟨ℓ', hp', hq', H'⟩ := refs u
        have c : u.tailRef.1 = t.headRef.1 := chain
        rcases H' with ⟨a', b'⟩ | ⟨a', b'⟩
        · have hl := stuck u l rest (by rw [b']; simp only; omega)
          rw [hl] at hcl
          have c' : u.headRef.1 = t.tailRef.1 := hcl
          rw [b', a] at c'
          simp only at c'
          have e : ℓ'.key = ℓ.key := by rw [← bQ ℓ' hq', ← bQ ℓ hq]; omega
          obtain rfl := StableSite.key_injective e
          exact forward ((DependencyDart.reverses_iff).mpr ⟨a'.trans b.symm, b'.trans a.symm⟩)
        · rw [a', b] at c
          simp only at c
          omega

/-- **The test partitions of a placement of literals have single sites for blocks.** -/
theorem testFamily_singletons {N : Nat} : ∀ {Θ : Placement} {P : Part},
    (∀ c ∈ Θ, ∀ ℓ ℓ', formulaSites c.1 c.2 ℓ → formulaSites c.1 c.2 ℓ' → ℓ = ℓ') →
      TestFamily N Θ P → ∀ x y, P x y → x = y
  | [], _, _, h, x, y, hxy => by
      change _ = SitePartition.empty at h
      subst h
      exact hxy.elim
  | (C, w) :: Θ, _, hl, ⟨P₁, P₂, p₁, d₁, _, h₂, e⟩, x, y, hxy => by
      subst e
      rcases hxy with h | h
      · exact hl _ List.mem_cons_self x y (d₁ x (p₁.left h)) (d₁ y (p₁.right h))
      · exact testFamily_singletons (fun c hc => hl c (List.mem_cons_of_mem _ hc)) h₂ x y h

variable {i j N : Nat} {T : RawConstellation signature}

/-- **The star and a test of the sequent are a tree**: the star's one block, and the test's
blocks, single roots, around it. -/
theorem fusedStar_tree {P : Part} (hP : TestFamily N (fusedPlacement i j) P)
    (hPd : ∀ ℓ, P ℓ ℓ → placedSites (fusedPlacement i j) ℓ) :
    Tree N (starPartition fusedStar (placedSign (fusedPlacement i j))) P := by
  have hl : ∀ c ∈ fusedPlacement i j, ∀ ℓ ℓ', formulaSites c.1 c.2 ℓ →
      formulaSites c.1 c.2 ℓ' → ℓ = ℓ' := fun c hc ℓ ℓ' h h' => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> exact h.trans h'.symm
  have hdom : ∀ x, Dom (starPartition fusedStar (placedSign (fusedPlacement i j))) P x →
      placedSites (fusedPlacement i j) x := fun x h =>
    h.elim (fun h => (fusedStar_starPartition.mp h).1) (hPd x)
  refine ⟨forest_of_singletons (testFamily_singletons hl hP), fun x y hx hy => ?_, ?_⟩
  · exact .left (fusedStar_starPartition.mpr ⟨hdom x hx, hdom y hy⟩)
  · exact ⟨rootSite 0, .inl (fusedStar_starPartition.mpr
      ⟨fusedSites_iff.mpr (.inl rfl), fusedSites_iff.mpr (.inl rfl)⟩)⟩

end Partitions

/-! ## The frame -/

section Frame

variable {V T : RawConstellation signature} {S : StableSite → Prop} {σ : StableSite → Bool}

/-- **A vehicle side with variable payloads and a test side make a site-matched union**:
`VehicleSide.siteMatched`, with any variables for payloads, not only `X`. -/
theorem siteMatched_of_varPayloads {N : Nat} (hV : VehicleSide V S σ)
    (hX : ∀ {k p : Nat} {x : Term signature}, V.rayRef k p = some x →
      ∃ b ℓ v, x = siteRay b ℓ (.var v))
    (hT : TestSide T S σ) (hN : ∀ ℓ, S ℓ → ℓ.key < N) :
    SiteMatched V T σ (fun ℓ => !σ ℓ) N where
  uniqueA := ⟨hV.uniq⟩
  uniqueB := ⟨hT.uniq⟩
  links := fun h => by
    rcases frameLink_of_linkedRefs hV hT h with ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩ |
      ⟨ℓ, k, p, k', p', w, t, h1, h2, -, rfl, rfl⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨ℓ, k, p, k', p', w, t, h1, h2, .inr ⟨rfl, rfl⟩⟩
  dual := fun {ℓ _ _ _ _ w t} hv ht => by
    obtain ⟨b, ℓ', v, e⟩ := hX hv
    obtain ⟨-, -, rfl⟩ := siteRay_inj e
    exact frame_dual hV hT hv ht (unifiable_var v t)
  keyA := fun ⟨_, _, h⟩ => hN _ (hV.rayRef_siteRay h).2.1
  keyB := fun ⟨_, _, h⟩ => hN _ (hT.loc.rayRef_siteRay h).2

end Frame

/-! ## The payload half: two wires in one star -/

section Free

variable {i j : Nat} {T : RawConstellation signature}

theorem fusedFrame_rayRef {q : Nat} {x : Term signature}
    (h : (frame fusedStar T).rayRef 0 q = some x) : q < 4 ∧ x = fusedRay q := by
  rw [RawConstellation.rayRef_disjointUnion] at h
  simp only [show (0 : Nat) % 2 = 0 by rfl, show (0 : Nat) / 2 = 0 by rfl, ↓reduceIte] at h
  obtain ⟨-, hp, rfl⟩ := fusedStar_rayRef.mp h
  exact ⟨hp, rfl⟩

theorem fusedFrame_rayRef_of {q : Nat} (hq : q < 4) :
    (frame fusedStar T).rayRef 0 q = some (fusedRay q) :=
  ProofStructure.rayRef_even (m := 0) (fusedStar_rayRef_of hq)

/-- **The value a wire of the star receives at its input**: a ground plain `i·g`, or any if the
input has no partner. -/
theorem fused_input {p a : Nat} (hp : p = 0 ∨ p = 2)
    (hlit : PlacedAtom (fusedPlacement i j) (rootSite p) a) (f : Nat → Term signature)
    (hf : ∀ q, PositiveRef (frame fusedStar T) (0, q) →
      (frame fusedStar T).HasPartner selectStable (0, q) →
        AdmissibleValue (fusedPlacement i j) (frame fusedStar T) (0, q) (f q)) :
    ∃ g : Term signature, Term.Ground g ∧ PlainTerm g ∧
      ((frame fusedStar T).HasPartner selectStable (0, p) →
        f p = .app (.plain (rootSite p).colour) (fun _ => dot (indexTerm a) g)) := by
  by_cases hpar : (frame fusedStar T).HasPartner selectStable (0, p)
  · have hlt : p < 4 := by omega
    have hpos : fusedRay p = siteRay true (rootSite p) (.var (p / 2)) := by
      rcases hp with rfl | rfl <;> rfl
    obtain ⟨b, ℓ, t, a', g, h, hi, hg, hgp, e⟩ :=
      hf p ⟨_, _, by rw [fusedFrame_rayRef_of hlt, hpos]⟩ hpar
    rw [fusedFrame_rayRef_of hlt] at h
    obtain ⟨-, rfl, -⟩ := siteRay_inj (Option.some.inj (h.symm.trans (congrArg some hpos)))
    obtain rfl : a' = a := placedAtom_unique (fusedPlacement_apart i j) hi hlit
    exact ⟨g, hg, hgp, fun _ => e⟩
  · exact ⟨indexTerm 0, ground_indexTerm 0, plainTerm_indexTerm 0, fun h => (hpar h).elim⟩

/-- **The star is free at its inputs**: one substitution, `x ↦ i·g₁` and `y ↦ j·g₂` for the values
`i·g₁` and `j·g₂` received at `0` and `2`, passes each value to its wire's output. The generalised
`wire_free`: one positive input for each variable, and its outputs at leaves of the same atom. -/
theorem fused_free (f : Nat → Term signature)
    (hf : ∀ q, PositiveRef (frame fusedStar T) (0, q) →
      (frame fusedStar T).HasPartner selectStable (0, q) →
        AdmissibleValue (fusedPlacement i j) (frame fusedStar T) (0, q) (f q)) :
    ∃ θ, (frame fusedStar T).SolvesStar selectStable (PositiveRef (frame fusedStar T))
      (AdmissibleValue (fusedPlacement i j) (frame fusedStar T)) 0 f θ := by
  obtain ⟨g₁, hg₁, hgp₁, hf₁⟩ := fused_input (p := 0) (.inl rfl) (.inl fusedLiteral_zero) f hf
  obtain ⟨g₂, hg₂, hgp₂, hf₂⟩ := fused_input (p := 2) (.inr rfl) (.inl fusedLiteral_two) f hf
  let θ : Nat → Term signature := fun v => if v = 0 then dot (indexTerm i) g₁
    else dot (indexTerm j) g₂
  refine ⟨θ, fun q x hx hq hp => ?_, fun p x hx hq hp => ?_⟩
  · obtain ⟨hlt, rfl⟩ := fusedFrame_rayRef hx
    obtain ⟨ℓ, t, hq'⟩ := hq
    rw [fusedFrame_rayRef_of hlt] at hq'
    rcases fusedRay_cases hlt with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · rw [e, subst_underlying_siteRay _ _ _ (.var 0), hf₁ hp]
      rfl
    · rw [e] at hq'
      exact absurd (siteRay_inj (Option.some.inj hq')).1 (by decide)
    · rw [e, subst_underlying_siteRay _ _ _ (.var 1), hf₂ hp]
      rfl
    · rw [e] at hq'
      exact absurd (siteRay_inj (Option.some.inj hq')).1 (by decide)
  · obtain ⟨hlt, rfl⟩ := fusedFrame_rayRef hx
    rcases fusedRay_cases hlt with ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩ | ⟨rfl, e⟩
    · exact absurd ⟨_, _, by rw [fusedFrame_rayRef_of hlt, e]⟩ hq
    · exact ⟨false, rootSite 1, .var 0, i, g₁, by rw [fusedFrame_rayRef_of hlt, e],
        .inr fusedLiteral_one, hg₁, hgp₁, by rw [e, subst_underlying_siteRay _ _ _ (.var 0)]; rfl⟩
    · exact absurd ⟨_, _, by rw [fusedFrame_rayRef_of hlt, e]⟩ hq
    · exact ⟨false, rootSite 3, .var 1, j, g₂, by rw [fusedFrame_rayRef_of hlt, e],
        .inr fusedLiteral_three, hg₂, hgp₂, by rw [e, subst_underlying_siteRay _ _ _ (.var 1)]; rfl⟩

end Free

/-! ## Membership -/

section Membership

variable {i j : Nat}

/-- **The star and every test of `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥` have exactly one class**: soundness for
grouped wires, along `orthogonal_oneVehicle`. The frame is site-matched
(`siteMatched_of_varPayloads`); its partitions are a tree (`fusedStar_tree`: the star's one block
with single roots around it), so it is acyclic and connected; the star is free at its inputs
(`fused_free`) and so are the test's stars (`testStar_free`); one substitution per star solves the
links, and the solved tree has one class (`singleClass_of_solvedTreeBySubstitutions`). -/
theorem fusedStar_orthogonal {T : RawConstellation signature}
    (hT : placedTests (fusedPlacement i j) T) :
    Orthogonal (placedSites (fusedPlacement i j)) fusedStar T := by
  have hΘ := fusedPlacement_apart i j
  obtain ⟨N, hN⟩ := SitePartition.placed_keys_bounded (fusedPlacement i j)
  have hV := fusedStar_vehicleSide (i := i) (j := j)
  obtain ⟨pT, uT, fT, sT⟩ := placedTests_facts (fusedPlacement i j) hΘ hN hT
  have H := siteMatched_of_varPayloads hV fusedStar_payload pT hN
  have ht := fusedStar_tree fT (fun ℓ h => pT.loc.mem_of_starPartition h)
  have hac := H.dependencyAcyclic ht.forest
  have hreach := H.linkReach ht.connected
    (fun k hk => ⟨rootSite 0, by
      obtain rfl : k = 0 := by
        have := fusedStar_supportBelow k hk
        omega
      exact fusedStar_holdsSite.mpr (fusedSites_iff.mpr (.inl rfl))⟩) sT
  have hone : (frame fusedStar T).AtMostOnePartner selectStable := frame_atMostOnePartner hV pT
  have hl : Located (placedSites (fusedPlacement i j)) (frame fusedStar T) := frame_located hV pT
  obtain ⟨NT, hNT⟩ := uT.1.1
  have hsupp := ProofStructure.supportBelow_disjointUnion fusedStar_supportBelow hNT
  have hfree : ∀ k, ((frame fusedStar T) k).isSome → ∀ f : Nat → Term signature,
      (∀ q, PositiveRef (frame fusedStar T) (k, q) →
        (frame fusedStar T).HasPartner selectStable (k, q) →
          AdmissibleValue (fusedPlacement i j) (frame fusedStar T) (k, q) (f q)) →
      ∃ θ, (frame fusedStar T).SolvesStar selectStable (PositiveRef (frame fusedStar T))
        (AdmissibleValue (fusedPlacement i j) (frame fusedStar T)) k f θ := by
    intro k hk f hf
    by_cases e : k % 2 = 0
    · have hk' : (fusedStar (k / 2)).isSome := by
        rw [show k = 2 * (k / 2) by omega] at hk
        simpa only [RawConstellation.disjointUnion_even] using hk
      obtain rfl : k = 0 := by
        have := fusedStar_supportBelow _ hk'
        omega
      exact fused_free f hf
    · rw [show k = 2 * (k / 2) + 1 by omega] at hf ⊢
      exact testStar_free hΘ hV hT pT (k / 2) f hf
  obtain ⟨κ, hκ⟩ := RawConstellation.exists_linksSolvedBySubstitutions_of_oriented hsupp hone hac
    (PositiveRef (frame fusedStar T))
    (AdmissibleValue (fusedPlacement i j) (frame fusedStar T))
    (fun _ _ h => positiveRef_iff_of_linkedRefs hl h)
    (fun _ _ h _ _ hu => admissibleValue_of_linkedRefs hl h hu) hfree
  have ho' : ((frame fusedStar T) (2 * 0)).isSome := by
    simp only [RawConstellation.disjointUnion_even]
    rfl
  have hsc := singleClass_of_solvedTreeBySubstitutions hsupp hone hac ⟨⟨_, ho'⟩⟩ hreach hκ
  exact ⟨⟨⟨⟨_, hsupp⟩, hone, hsc.finiteClasses⟩, hl⟩, hsc⟩

/-- **The fused-wires star is a member of `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥`**, for every `i` and `j`. -/
theorem fusedStar_mem (i j : Nat) : sequent (fusedSequent i j) fusedStar :=
  ⟨fusedStar_vehicleSide.universe fusedStar_supportBelow,
    fun _ hT => (fusedStar_orthogonal (i := i) (j := j) hT).symm⟩

end Membership

/-! ## An admissible arrow that is not definable -/

section Arrow

variable {i j : Nat}

theorem hasSiteRay_fusedStar {b : Bool} {p : Nat} :
    HasSiteRay fusedStar b (rootSite p) ↔
      p < 4 ∧ b = (p % 2 == 0) := by
  constructor
  · rintro ⟨k, q, t, h⟩
    obtain ⟨-, hq, e⟩ := fusedStar_rayRef.mp h
    have hs := fusedRay_site hq e.symm
    obtain rfl := rootSite_inj hs
    refine ⟨hq, ?_⟩
    rcases fusedRay_cases hq with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ <;>
      rw [e'] at e <;> exact (siteRay_inj e).1
  · rintro ⟨hp, rfl⟩
    rcases fusedRay_cases hp with ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩ | ⟨rfl, e'⟩
    · exact ⟨0, 0, .var 0, by rw [fusedStar_rayRef_of hp, e']; rfl⟩
    · exact ⟨0, 1, .var 0, by rw [fusedStar_rayRef_of hp, e']; rfl⟩
    · exact ⟨0, 2, .var 1, by rw [fusedStar_rayRef_of hp, e']; rfl⟩
    · exact ⟨0, 3, .var 1, by rw [fusedStar_rayRef_of hp, e']; rfl⟩

/-- **Admissibility at a root literal**: its designated ray, and no ray of the tests' sign. -/
theorem fusedStar_admissibleAt {C : Formula} {p : Nat} (hC : C.leafRoutes = [[]]) (hp : p < 4)
    (hs : (!isNegativeRoute C []) = (p % 2 == 0)) : AdmissibleAt C (p, []) fusedStar := by
  refine ⟨fun π hπ => ?_, fun π hπ h => ?_⟩
  · rw [hC, List.mem_singleton] at hπ
    subst hπ
    show [] ∈ C.leafRoutes ∧ HasSiteRay fusedStar (!isNegativeRoute C []) (rootSite p)
    exact ⟨by rw [hC]; exact List.mem_singleton.mpr rfl, hasSiteRay_fusedStar.mpr ⟨hp, hs⟩⟩
  · rw [hC, List.mem_singleton] at hπ
    subst hπ
    have h' : HasSiteRay fusedStar (isNegativeRoute C []) (rootSite p) := h
    have e := (hasSiteRay_fusedStar.mp h').2
    rw [← hs] at e
    exact (Bool.eq_not_self _).mp e

/-- **The fused-wires star is an admissible arrow** over the root placement: at each root it has
the members' ray, and no ray of the tests' sign. -/
theorem fusedStar_isAdmissibleArrow (i j : Nat) :
    IsAdmissibleArrow (rootPlacement (fusedSequent i j) 0) fusedStar := by
  refine ⟨⟨rootPlacement_apart _ 0, (fusedStar_mem i j)⟩, fun c hc => ?_⟩
  rw [rootPlacement_fusedSequent] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl
  · exact fusedStar_admissibleAt rfl (by decide) rfl
  · exact fusedStar_admissibleAt rfl (by decide) rfl
  · exact fusedStar_admissibleAt rfl (by decide) rfl
  · exact fusedStar_admissibleAt rfl (by decide) rfl

/-- **It is not wire-shaped**: its star has four rays. -/
theorem fusedStar_not_wireShaped : ¬ WireShaped fusedStar := fun h => by
  obtain ⟨b, ℓ, ℓ', x, e⟩ := h 0 _ rfl
  have := congrArg Sigma.fst e
  simp [binaryStar] at this

/-- **So it is an admissible arrow that is not definable**, on a sequent with no MLL proof. -/
theorem fusedStar_not_definable (i j : Nat) :
    IsAdmissibleArrow (rootPlacement (fusedSequent i j) 0) fusedStar ∧
      ¬ IsDefinableArrow (rootPlacement (fusedSequent i j) 0) fusedStar :=
  ⟨fusedStar_isAdmissibleArrow i j, fun h => fusedStar_not_wireShaped h.wires⟩

end Arrow

/-! ## The sequent has no derivation without MIX -/

section NoDerivation

/-- **The corollary: `⊢ Xᵢ, Xᵢ^⊥, Xⱼ, Xⱼ^⊥` has no MIX-free derivation.** Such a derivation would
have `k⊗ + 1 = 1` axiom (`mixFree_linking_length`), but its linking pairs the four leaves, with two
axioms. -/
theorem fusedSequent_not_mixFree (i j : Nat) (d : Derivation (fusedSequent i j)) :
    ¬ d.MixFree := fun hm => by
  have h₁ := mixFree_linking_length d hm (List.cons_ne_nil _ _)
  have h₂ := d.isLinking.length_eq
  rw [length_flatMap_pair] at h₂
  have h₃ : (ProofLikeStructure.leafVertices (fusedSequent i j) 0).length = 4 := rfl
  have h₄ : placedTensors (rootPlacement (fusedSequent i j) 0) = 0 := rfl
  omega

end NoDerivation

end TranscendentalSyntax.MLL.LocalisedStellar
