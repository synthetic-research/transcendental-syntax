import Calibration.LocatedDenotationalCutExamples
import TranscendentalSyntax.DerivationCut

/-!
# A derivation-input cut with a two-star right premise over the flip-closed `oneRayBasis`

A calibration of `DerivationTransport` and `DerivationCut` (#58, C3, after #322's review). A
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, under `hMGU`, at #294's stable sites, in #292's linear base (counting
classes), with `Δ` empty. `(k, π)` is the address site of the leaf `π` of the conclusion at index
`k`; `ll`, `lr`, `rl`, `rr` the four leaf routes.

**The cut.** `A = (X₀^⊥ ⊗ X₀) ⅋ (X₁^⊥ ⊗ X₁)` at `0`, so `A^⊥ = (X₀ ⅋ X₀^⊥) ⊗ (X₁ ⅋ X₁^⊥)`:
- `P`, the vehicle of a cut-free derivation `dP` of `⊢ A, A^⊥` (four axioms, `dP_linking`);
- `Q`, the vehicle of the derivation `dQ` of `⊢ A^⊥` placed at `(2, ε)`: **two** binary link stars
  `[+(2,ll), +(2,lr)] + [+(2,rl), +(2,rr)]` (`dQ_links`), so the multi-star case, not #322's
  one-star premise;
- `K_A = cutWiring A 0 2`, four cut stars.

**From the general theorems.** The multi-star transport `Ex(K_A ⊎ Q) ≃ φ =
[−(0,ll), −(0,lr)] + [−(0,rl), −(0,rr)]` (`transport_R`); transported membership
`Ex(K_A ⊎ Q) ∈ ⟦A⟧^⊥` at `(0, ε)` (`transport_mem`); and `Ex(P ⊎ K_A ⊎ Q) ∈ ⟦A^⊥⟧` at `(1, ε)`
by `LocatedBasis.cut_mem_of_derivations` (`composite_mem`), over `oneRayBasis` (flip-closed,
realising every atomic axiom).

**Compared with the normal form.** `Ex(P ⊎ K_A ⊎ Q)` is `dQ`'s vehicle placed at `(1, ε)`,
`[+(1,ll), +(1,lr)] + [+(1,rl), +(1,rr)]` (`composite_execution`): by #292's execution invariance
for the linear pair `(K_A ⊎ Q, P)` (acyclic, `lRP_acyclic`), the transport, and #312's
`stableTriple_execution` on the two components of `φ ⊎ P`. That vehicle is itself a member, by
#321's placement soundness (`normalForm_mem`). The two routes agree.

**What is not claimed.** One instance; the residual is `⟦A^⊥⟧` at `(1, ε)`, not `⟦⊢ A^⊥⟧` at
`(0, ε)`. Not cut elimination and not ES2022 Thm 6.12.
-/

namespace TranscendentalSyntax.MLL.DerivationCutExamples

open SourceStellar LocatedStructuralCompletenessExamples LocatedDenotationalCutExamples

/-! ## The cut formula and the two derivations -/

/-- **`Cᵢ = Xᵢ^⊥ ⊗ Xᵢ`.** -/
abbrev C (i : Nat) : Formula := .tensor (.negAtom i) (.atom i)

/-- **The cut formula `A = (X₀^⊥ ⊗ X₀) ⅋ (X₁^⊥ ⊗ X₁)`**, at the index `0`. -/
abbrev A : Formula := .par (C 0) (C 1)

/-- **`A^⊥ = (X₀ ⅋ X₀^⊥) ⊗ (X₁ ⅋ X₁^⊥)`**: the residual formula at `1`, and `Q`'s at `2`. -/
theorem A_dual : A.dual = .tensor (.par (.atom 0) (.negAtom 0)) (.par (.atom 1) (.negAtom 1)) :=
  rfl

/-- **A derivation of `⊢ Cᵢ^⊥, Cᵢ`**: two axioms, the tensor, two exchanges and the par. -/
def dη (i : Nat) : Derivation [(C i).dual, C i] :=
  .par (Derivation.exch [.atom i] (A := C i) (B := .negAtom i) (Δ := [])
    (Derivation.exch [] (A := C i) (B := .atom i) (Δ := [.negAtom i])
      (Derivation.tensor (Γ := [.atom i]) (Δ := [.negAtom i])
        (Derivation.exch [] (A := .atom i) (B := .negAtom i) (Δ := []) (.ax i)) (.ax i))))

/-- **The left premise: a derivation of `⊢ A, A^⊥`**, from `dη 0` and `dη 1` by the tensor, two
exchanges and the par; four axioms. -/
def dP : Derivation [A, A.dual] :=
  .par (Derivation.exch [C 0] (A := A.dual) (B := C 1) (Δ := [])
    (Derivation.exch [] (A := A.dual) (B := C 0) (Δ := [C 1])
      (Derivation.tensor (Γ := [C 0]) (Δ := [C 1]) (dη 0) (dη 1))))

/-- **The right premise: a derivation of `⊢ A^⊥`**, two axioms under pars, then the tensor. -/
def dQ : Derivation [A.dual] :=
  Derivation.tensor (Γ := []) (Δ := []) (.par (.ax 0)) (.par (.ax 1))

/-! ## The premises, computed -/

abbrev ll : List Branch := [.left, .left]
abbrev lr : List Branch := [.left, .right]
abbrev rl : List Branch := [.right, .left]
abbrev rr : List Branch := [.right, .right]

/-- The address site `(k, π)`. -/
abbrev s (k : Nat) (π : List Branch) : StableSite := .address (k, π)

/-- **`dP`'s linking**: each leaf of `A` at `0` to the same leaf of `A^⊥` at `1`. -/
theorem dP_linking : dP.linking =
    [((1, ll), (0, ll)), ((0, lr), (1, lr)), ((1, rl), (0, rl)), ((0, rr), (1, rr))] := by
  decide

/-- **`dQ` placed at `(k, ε)` has two axiom links**, `(k, ll)–(k, lr)` and `(k, rl)–(k, rr)`. -/
theorem dQ_links (k : Nat) :
    dQ.links [(A.dual, (k, []))] = [((k, ll), (k, lr)), ((k, rl), (k, rr))] := rfl

/-- **`P`, the vehicle of `dP`**: four link stars. -/
def P : RawConstellation signature := dP.vehicle

/-- **`Q`, the vehicle of `dQ` placed at `(2, ε)`**: two link stars, so the multi-star case. -/
def Q : RawConstellation signature := linkingVehicle (dQ.links [(A.dual, (2, []))])

/-- **`K_A`** between `0` and `2`: four cut stars. -/
def K : RawConstellation signature := cutWiring A 0 2

def R : RawConstellation signature := K.disjointUnion Q

def lP : List (SignedSite × SignedSite) :=
  [((true, s 1 ll), (true, s 0 ll)), ((true, s 0 lr), (true, s 1 lr)),
    ((true, s 1 rl), (true, s 0 rl)), ((true, s 0 rr), (true, s 1 rr))]

def lK : List (SignedSite × SignedSite) :=
  [((false, s 0 ll), (false, s 2 ll)), ((false, s 0 lr), (false, s 2 lr)),
    ((false, s 0 rl), (false, s 2 rl)), ((false, s 0 rr), (false, s 2 rr))]

def lQ : List (SignedSite × SignedSite) :=
  [((true, s 2 ll), (true, s 2 lr)), ((true, s 2 rl), (true, s 2 rr))]

theorem P_eq : P = ofPairs lP := by
  show linkingVehicle dP.linking = _
  rw [dP_linking, linkingVehicle_eq_ofPairs]
  rfl

theorem K_eq : K = ofPairs lK := by
  show cutWiring A 0 2 = _
  rw [cutWiring_eq_ofPairs]
  rfl

theorem Q_eq : Q = ofPairs lQ := by
  show linkingVehicle (dQ.links [(A.dual, (2, []))]) = _
  rw [dQ_links, linkingVehicle_eq_ofPairs]
  rfl

/-! ## Transported membership and the cut, from the general theorems -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The transport `φ = [−(0,ll), −(0,lr)] + [−(0,rl), −(0,rr)]`**: `dQ`'s two links, flipped and
moved to `A`'s leaves at `0`. -/
def lφ : List (SignedSite × SignedSite) :=
  [((false, s 0 ll), (false, s 0 lr)), ((false, s 0 rl), (false, s 0 rr))]

theorem flip_eq : flip (linkingVehicle (dQ.links [(A.dual, (0, []))])) = ofPairs lφ := by
  rw [dQ_links, linkingVehicle_eq_ofPairs, flip_ofPairs]
  rfl

/-- **The multi-star transport on a two-star `Q`** (`transport_derivation`):
`Ex(K_A ⊎ Q) ≃ φ`. -/
theorem transport_R :
    (rayInjectiveExecutionRaw hMGU R selectStable).PresentationEquivalent (ofPairs lφ) := by
  rw [← flip_eq]
  exact transport_derivation hMGU A (by decide) dQ

/-- **Transported membership, derived** (`LocatedBasis.transport_mem`): `Ex(K_A ⊎ Q) ∈ ⟦A⟧^⊥` at
`(0, ε)` over the flip-closed `oneRayBasis`. -/
theorem transport_mem : (oneRayBasis.interp A (0, [])).neg.carrier
    (rayInjectiveExecutionRaw hMGU R selectStable) :=
  LocatedBasis.transport_mem hMGU oneRayBasis_flipClosed oneRayBasis_axiom A (by decide) dQ

/-- **Membership by the derivation-input cut theorem** (`LocatedBasis.cut_mem_of_derivations`):
`Ex(P ⊎ K_A ⊎ Q) ∈ ⟦A^⊥⟧` at `(1, ε)` over `oneRayBasis`. -/
theorem composite_mem : (oneRayBasis.interp A.dual (1, [])).carrier
    (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable) := by
  have h := LocatedBasis.cut_mem_of_derivations hMGU oneRayBasis_flipClosed oneRayBasis_axiom dP
    [(A.dual, (1, []))] rfl (k := 0) (m := 2) (by decide) (rootPlacement_apart [A, A.dual] 0)
    (by simp) dQ
  rw [LocatedBasis.placed_singleton] at h
  exact h

/-! ## The normal form, for comparison -/

/-- **`R ⊎ P` as one list of ten binary stars.** -/
def lRP : List (SignedSite × SignedSite) := lK ++ lQ ++ lP

noncomputable def RP_equiv : (ofPairs lRP).PresentationEquiv (R.disjointUnion P) := by
  rw [show R = K.disjointUnion Q from rfl, P_eq, K_eq, Q_eq]
  exact (ofPairsAppend _ _).trans
    ((ofPairsAppend _ _).disjointUnion (RawConstellation.PresentationEquiv.refl _))

theorem ends_lRP_nodup : (ends lRP).Nodup := by decide

/-- **`R ⊎ P` is acyclic**: its links point from `P` to `K_A` at `0` and from `K_A` to `Q` at
`2`. -/
theorem lRP_acyclic : DependencyAcyclic (ofEnds lRP) selectStable :=
  dependencyAcyclic_ofEnds [s 0 ll, s 0 lr, s 0 rl, s 0 rr, s 2 ll, s 2 lr, s 2 rl, s 2 rr]
    [(true, s 0 ll), (true, s 0 lr), (true, s 0 rl), (true, s 0 rr),
      (false, s 2 ll), (false, s 2 lr), (false, s 2 rl), (false, s 2 rr)]
    (fun i => if i < 4 then 1 else if i < 6 then 2 else 0) ends_lRP_nodup
    (by decide) (by decide) (by decide) (by decide) (by decide)

theorem RP_finiteClasses : (R.disjointUnion P).FiniteClasses selectStable := by
  have hloc : stableLocations.LocatedAt (fun _ => True) selectStable (ofEnds lRP) :=
    locatedAt_ofEnds fun _ _ => trivial
  exact RawConstellation.FiniteClasses.of_presentationEquiv RP_equiv
    ((RawConstellation.AtMostOnePartner.finiteClasses_iff_dependencyAcyclic (supportBelow_ofEnds _)
      (atMostOnePartner_ofEnds ends_lRP_nodup) hloc.renamingLinked).mpr lRP_acyclic)

/-- **`(K_A ⊎ Q, P)` is a colour-separated linear pair** (#292). -/
theorem RP_linearPair : stableLocations.LinearPair selectStable (fun _ => True) R P where
  opClosed := selectStable_opClosed
  separated := stableLocations_colourSeparated
  objective_left := by
    rw [show R = K.disjointUnion Q from rfl, K_eq, Q_eq]
    exact RawConstellation.Objective.disjointUnion (objective_ofPairs _) (objective_ofPairs _)
  objective_right := by
    rw [P_eq]
    exact objective_ofPairs _
  support := RawConstellation.SupportBelow.exists_of_presentationEquiv RP_equiv
    (supportBelow_ofPairs _)
  linear := RawConstellation.AtMostOnePartner.of_presentationEquiv RP_equiv
    (atMostOnePartner_ofEnds ends_lRP_nodup)
  located := Locations.LocatedAt.of_presentationEquiv RP_equiv (locatedAt_ofPairs fun _ _ => trivial)

/-- **`φ ⊎ P` as two axiom–cut–axiom triples** (#312's `stableTriple`). -/
def c₁ : List (SignedSite × SignedSite) :=
  [((true, s 1 ll), (true, s 0 ll)), ((false, s 0 ll), (false, s 0 lr)),
    ((true, s 0 lr), (true, s 1 lr))]

def c₂ : List (SignedSite × SignedSite) :=
  [((true, s 1 rl), (true, s 0 rl)), ((false, s 0 rl), (false, s 0 rr)),
    ((true, s 0 rr), (true, s 1 rr))]

theorem perm_triples : (lφ ++ lP).Perm (c₁ ++ c₂) := by decide

theorem c₁_eq : ofPairs c₁ = stableTriple (s 1 ll) (s 0 ll) (s 0 lr) (s 1 lr) := rfl

theorem c₂_eq : ofPairs c₂ = stableTriple (s 1 rl) (s 0 rl) (s 0 rr) (s 1 rr) := rfl

/-- **The normal form**: `Ex(P ⊎ K_A ⊎ Q)` is `dQ`'s vehicle placed at `(1, ε)`, the two axioms
`[+(1,ll), +(1,lr)] + [+(1,rl), +(1,rr)]`, up to equivalence of presentations. By #292's execution
invariance for `(K_A ⊎ Q, P)`, the multi-star transport `Ex(K_A ⊎ Q) ≃ φ`, and #312's
`stableTriple_execution` on each of the two components of `φ ⊎ P`. -/
theorem composite_execution :
    (rayInjectiveExecutionRaw hMGU (P.disjointUnion R) selectStable).PresentationEquivalent
      (linkingVehicle (dQ.links [(A.dual, (1, []))])) := by
  obtain ⟨e₁⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (RawConstellation.disjointUnion_comm P R)
  obtain ⟨e₂⟩ := RP_linearPair.execution_presentationEquivalent hMGU RP_finiteClasses
  obtain ⟨eφ⟩ := transport_R hMGU
  obtain ⟨e₃⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (eφ.disjointUnion (RawConstellation.PresentationEquiv.refl P))
  have hp : ((lφ ++ lP).map pairStar).Perm ((c₁ ++ c₂).map pairStar) := perm_triples.map _
  obtain ⟨ep⟩ := RawConstellation.ofList_perm hp
  rw [P_eq] at e₃
  obtain ⟨e₄⟩ := rayInjectiveExecutionRaw_presentationEquiv hMGU (A := selectStable)
    (((ofPairsAppend lφ lP).symm.trans ep).trans (ofPairsAppend c₁ c₂))
  have hno : (ofPairs c₁).NoLinkAcross (ofPairs c₂) selectStable :=
    noLinkAcross_ofPairs (by decide)
  have e₅ := rayInjectiveExecutionRaw_disjointUnion hMGU hno
  rw [c₁_eq, c₂_eq] at e₅
  obtain ⟨t₁⟩ := stableTriple_execution (a := s 1 ll) (b := s 0 ll) (c := s 0 lr) (d := s 1 lr)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ hMGU
  obtain ⟨t₂⟩ := stableTriple_execution (a := s 1 rl) (b := s 0 rl) (c := s 0 rr) (d := s 1 rr)
    ⟨by decide, by decide, by decide, by decide, by decide⟩ hMGU
  rw [dQ_links]
  exact ⟨e₁.trans (e₂.symm.trans (e₃.trans (e₄.trans (e₅.trans ((t₁.disjointUnion t₂).trans
    (RawConstellation.ofListAppend _ _).symm)))))⟩

/-- **The two routes agree**: the normal form lies in `⟦A^⊥⟧` at `(1, ε)` directly, by #321's
placement soundness for `dQ` placed at `(1, ε)`, as the derivation-input cut theorem puts the
execution there (`composite_mem`). -/
theorem normalForm_mem :
    (oneRayBasis.interp A.dual (1, [])).carrier (linkingVehicle (dQ.links [(A.dual, (1, []))])) := by
  have h := oneRayBasis.links_mem oneRayBasis_adequate dQ [(A.dual, (1, []))] rfl
    (List.pairwise_singleton _ _)
  simpa [LocatedBasis.placed, LocatedBasis.placedBelow, IndexedBehaviour.par_one] using h

end TranscendentalSyntax.MLL.DerivationCutExamples
