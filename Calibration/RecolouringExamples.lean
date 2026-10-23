import TranscendentalSyntax.ExecutionRecolouring

/-!
# Recolouring a selected link

A calibration of `ExecutionRecolouring` (#205, #135). The signature has the plain
unary symbol `d` (`0`); every other symbol is a unary colour, among them `c` (`1`) and
`e` (`2`). For a colour `k`, let `Φ_k = [+k(X), d(X)] + [−k(Y)]`, with the selection
`{±k}`:
- **Any two are related by a recolouring** (`recolouring`). They have the same shape.
  In each, two rays are dual exactly when they are `+k(X)` and `−k(Y)`
  (`dual_iff_linkKind`). The link's equations, `k(X) = k(Y)` and `k'(X) = k'(Y)`, have
  the same solutions (`SameLinkSolutions.rename_head`). The rays that change,
  `+k(X)` and `−k(Y)`, form the link.
- **So `Φ_c` and `Φ_e` have equivalent executions** (`executions_c_e`) and the same
  entries (`entries_c_e`), with no class computed.
- **Their colour-erased terms differ** (`underlying_ne`): `+c(X)` and `+e(X)` erase
  to `c(X)` and `e(X)`, as `Term.underlying` keeps the name of a colour. So equal
  colour-erased terms would not cover this recolouring; the condition on solutions
  does.

**Without the linkability clause, entries change.** For a colour `k`, let
`Ψ_k = [+k(X)]`, with `{±k}`:
- `Ψ_c` and `Ψ_e` correspond link for link (`single_linkCorrespondence`), as neither
  has a link. They are not related by a recolouring (`single_not_recolouring`):
  `+c(X)` changes and is not linkable.
- `[+k(X)]` alone is a correct saturated class of `Ψ_k` (`singleClass`), with entry
  `[+k(X)]` (`single_entry`). The class for `Ψ_c` corresponds to that for `Ψ_e`
  (`single_across`), but their entries, `[+c(X)]` and `[+e(X)]`, differ
  (`single_entry_ne`).

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. Entries
are stars up to α and reindexing (`UnorderedAlphaStar`).
-/

namespace TranscendentalSyntax.SourceStellar.RecolouringExamples

/-- The plain unary symbol `d` (`0`); every other symbol is a unary colour, among them
`c` (`1`) and `e` (`2`). -/
def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f ≠ 0

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## The constellations -/

/-- `±k(t)`, for a colour `k`. -/
def col (k : Nat) (hk : k ≠ 0) (p : Bool) (t : Term σ) : Term σ :=
  .app (.colour p k hk) (fun _ => t)

/-- `d(t)`. -/
def symD (t : Term σ) : Term σ := .app (.plain 0) (fun _ => t)

/-- `[+k(X), d(X)]`. -/
def starKD (k : Nat) (hk : k ≠ 0) : Star σ 2 := fun j =>
  if j.val = 0 then col k hk true (.var 0) else symD (.var 0)

/-- `[−k(Y)]`. -/
def starNeg (k : Nat) (hk : k ≠ 0) : Star σ 1 := fun _ => col k hk false (.var 0)

/-- `Φ_k = [+k(X), d(X)] + [−k(Y)]`. -/
def Φ (k : Nat) (hk : k ≠ 0) : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starKD k hk⟩ else if i = 1 then some ⟨1, starNeg k hk⟩ else none

/-- The colour `k`, with either polarity. -/
def Sel (k : Nat) : Bool → Nat → Prop := fun _ f => f = k

/-! ## Rays and links -/

/-- The rays of `Φ_k`, by star and position: `+k(X)` and `d(X)` at star `0`, and
`−k(Y)` at star `1`. -/
def ray (k : Nat) (hk : k ≠ 0) : Nat → Nat → Term σ
  | 0, 0 => col k hk true (.var 0)
  | 0, _ => symD (.var 0)
  | _, _ => col k hk false (.var 0)

/-- The three rays. -/
def RayKind (i n : Nat) : Prop :=
  (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0)

/-- Every ray of `Φ_k` is one of the three. -/
theorem ray_cases {k : Nat} {hk : k ≠ 0} {i : Nat} (r : IndexedRay (Φ k hk) i) :
    RayKind i r.index.val ∧ r.value = ray k hk i r.index.val := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φ k hk 0 = some ⟨2, starKD k hk⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay (Φ k hk) 0 :=
      { count := 2, star := starKD k hk, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine ⟨.inl ⟨rfl, hz⟩, ?_⟩
      change starKD k hk ⟨r.index.val, hb⟩ = ray k hk 0 r.index.val
      simp only [starKD, hz]
      rfl
    · have h1 : r.index.val = 1 := by omega
      refine ⟨.inr (.inl ⟨rfl, h1⟩), ?_⟩
      change starKD k hk ⟨r.index.val, hb⟩ = ray k hk 0 r.index.val
      simp only [starKD, hz]
      rw [h1]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φ k hk 1 = some ⟨1, starNeg k hk⟩ := rfl
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hp : r.index.val = 0 := by omega
      let s : IndexedRay (Φ k hk) 1 :=
        { count := 1, star := starNeg k hk, found := hs, index := 0 }
      refine ⟨.inr (.inr ⟨rfl, hp⟩), ?_⟩
      rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hp), hp]
      rfl
    · have hn : Φ k hk i = none := by simp [Φ, h0, h1]
      have hf := r.found
      rw [hn] at hf
      cases hf

/-- `+k(X)`, at star `0`. -/
def posRay (k : Nat) (hk : k ≠ 0) : IndexedRay (Φ k hk) 0 :=
  { count := 2, star := starKD k hk, found := rfl, index := 0 }

/-- `−k(Y)`, at star `1`. -/
def negRay (k : Nat) (hk : k ≠ 0) : IndexedRay (Φ k hk) 1 :=
  { count := 1, star := starNeg k hk, found := rfl, index := 0 }

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
private theorem dual_heads {S : Bool → Nat → Prop} {p q : Bool} {k k' : Nat}
    {hk : σ.colourable k} {hk' : σ.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head σ)) → Term σ}
    (h : Dual S (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- `d(X)` has no selected colour. -/
private theorem not_selected_symD {S : Bool → Nat → Prop} (x : Nat) :
    ¬ HasSelectedColour S (symD (.var x)) := by
  rintro ⟨_, h⟩
  exact h

/-- The link of `Φ_k`, `+k(X)` to `−k(Y)`, in either orientation. -/
def LinkKind (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 0 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 0)

/-- **Two rays of `Φ_k` are dual for `{±k}` exactly when they form its link.** -/
theorem dual_iff_linkKind {k : Nat} {hk : k ≠ 0} {i n j m : Nat} (hl : RayKind i n)
    (hr : RayKind j m) : Dual (Sel k) (ray k hk i n) (ray k hk j m) ↔ LinkKind i n j m := by
  unfold RayKind at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨fun _ => by unfold LinkKind; decide,
        fun _ => ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun h => absurd (dual_heads h).1 (by decide),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_symD 0),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_symD 0),
        fun h => absurd h (by unfold LinkKind; decide)⟩

/-! ## The recolouring -/

/-- `Φ_k` and `Φ_k'` have the same shape. -/
private theorem shape_eq (k k' : Nat) (hk : k ≠ 0) (hk' : k' ≠ 0) (i : Nat) :
    (Φ k hk i).map Sigma.fst = (Φ k' hk' i).map Sigma.fst := by
  by_cases h0 : i = 0
  · subst h0
    rfl
  · by_cases h1 : i = 1
    · subst h1
      rfl
    · simp [Φ, h0, h1]

/-- **Any two of them are related by a recolouring**: the rays at the same positions
are dual exactly when they form the link, the link's equations `k(X) = k(Y)` and
`k'(X) = k'(Y)` have the same solutions, and the rays that change form the link. -/
theorem recolouring (k k' : Nat) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (Φ k hk).Recolouring (Φ k' hk') (Sel k) (Sel k') where
  shape := shape_eq k k' hk hk'
  dual_iff r s r' s' hr hs := by
    obtain ⟨hl, hlv⟩ := ray_cases r
    obtain ⟨hm, hsv⟩ := ray_cases s
    rw [hlv, hsv, (ray_cases r').2, (ray_cases s').2, ← hr, ← hs]
    exact (dual_iff_linkKind hl hm).trans (dual_iff_linkKind (k := k') (hk := hk') hl hm).symm
  solutions r s r' s' hr hs hd := by
    obtain ⟨hl, hlv⟩ := ray_cases r
    obtain ⟨hm, hsv⟩ := ray_cases s
    rw [hlv, hsv] at hd
    rw [hlv, hsv, (ray_cases r').2, (ray_cases s').2, ← hr, ← hs]
    rcases (dual_iff_linkKind hl hm).mp hd with ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ <;>
      rw [hn, hm'] <;>
      exact SameLinkSolutions.rename_head (f := k) (g := k') rfl (a := fun _ => .var 0)
        (b := fun _ => .var 0) (a' := fun _ => .var 0) (b' := fun _ => .var 0) rfl rfl rfl rfl
        (fun _ => rfl) (fun _ => rfl)
  linkable_of_ne r r' hr hne := by
    obtain ⟨hl, hlv⟩ := ray_cases r
    have hlv' := (ray_cases r').2
    rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
    · refine ⟨1, negRay k hk, ?_⟩
      rw [hlv, hn]
      exact (dual_iff_linkKind (.inl ⟨rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl⟩))).mpr
        (.inl ⟨rfl, rfl, rfl, rfl⟩)
    · exfalso
      apply hne
      rw [hlv, hlv', ← hr, hn]
      rfl
    · refine ⟨0, posRay k hk, ?_⟩
      rw [hlv, hn]
      exact (dual_iff_linkKind (.inr (.inr ⟨rfl, rfl⟩)) (.inl ⟨rfl, rfl⟩)).mpr
        (.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- `Φ_c = [+c(X), d(X)] + [−c(Y)]`. -/
def Φc : RawConstellation σ := Φ 1 (by decide)

/-- `Φ_e = [+e(X), d(X)] + [−e(Y)]`. -/
def Φe : RawConstellation σ := Φ 2 (by decide)

/-- **`Φ_c` and `Φ_e` have equivalent executions**, for `{±c}` and `{±e}`: their
correct saturated classes correspond, with equal entries, multiplicities included. -/
noncomputable def executions_c_e :
    (rayInjectiveExecutionRaw hMGU Φc (Sel 1)).PresentationEquiv
      (rayInjectiveExecutionRaw hMGU Φe (Sel 2)) :=
  rayInjectiveExecutionRaw_recolour hMGU (recolouring 1 2 (by decide) (by decide))

/-- **And the same entries.** -/
theorem entries_c_e :
    rayInjectiveExecutionEntries hMGU Φc (Sel 1) = rayInjectiveExecutionEntries hMGU Φe (Sel 2) :=
  rayInjectiveExecutionEntries_recolour hMGU (recolouring 1 2 (by decide) (by decide))

/-- **The colour-erased terms differ**: `+c(X)` erases to `c(X)`, and `+e(X)` to
`e(X)`. -/
theorem underlying_ne :
    Term.underlying (col 1 (by decide) true (.var 0)) ≠
      Term.underlying (col 2 (by decide) true (.var 0)) := by
  intro h
  injection h with hh
  injection hh with hf
  exact absurd hf (by decide)

/-! ## Without the linkability clause -/

/-- `[+k(X)]`. -/
def starPos (k : Nat) (hk : k ≠ 0) : Star σ 1 := fun _ => col k hk true (.var 0)

/-- `Ψ_k = [+k(X)]`. -/
def Ψ (k : Nat) (hk : k ≠ 0) : RawConstellation σ := fun i =>
  if i = 0 then some ⟨1, starPos k hk⟩ else none

/-- Every ray of `Ψ_k` is `+k(X)`, at star `0`. -/
private theorem single_ray {k : Nat} {hk : k ≠ 0} {i : Nat} (r : IndexedRay (Ψ k hk) i) :
    i = 0 ∧ r.index.val = 0 ∧ r.value = col k hk true (.var 0) := by
  by_cases h0 : i = 0
  · subst i
    have hs : Ψ k hk 0 = some ⟨1, starPos k hk⟩ := rfl
    have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hp : r.index.val = 0 := by
      have := r.index.isLt
      omega
    let s : IndexedRay (Ψ k hk) 0 :=
      { count := 1, star := starPos k hk, found := hs, index := 0 }
    exact ⟨rfl, hp, IndexedRay.value_eq_of_position r s (by simpa [s] using hp)⟩
  · have hn : Ψ k hk i = none := by simp [Ψ, h0]
    have hf := r.found
    rw [hn] at hf
    cases hf

/-- **No two rays of `Ψ_k` are dual**: it has only `+k(X)`. -/
private theorem single_not_dual {S : Bool → Nat → Prop} {k : Nat} {hk : k ≠ 0} {i j : Nat}
    (r : IndexedRay (Ψ k hk) i) (s : IndexedRay (Ψ k hk) j) : ¬ Dual S r.value s.value := by
  rw [(single_ray r).2.2, (single_ray s).2.2]
  intro h
  exact absurd (dual_heads h).1 (by decide)

/-- **`Ψ_k` and `Ψ_k'` correspond link for link**: neither has a link. -/
theorem single_linkCorrespondence (k k' : Nat) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (Ψ k hk).LinkCorrespondence (Ψ k' hk') (Sel k) (Sel k') where
  shape i := by
    by_cases h0 : i = 0
    · subst h0
      rfl
    · simp [Ψ, h0]
  dual_iff r s r' s' _ _ := iff_of_false (single_not_dual r s) (single_not_dual r' s')
  solutions r s _ _ _ _ hd := absurd hd (single_not_dual r s)

/-- `+k(X)`, at star `0`. -/
def singlePos (k : Nat) (hk : k ≠ 0) : IndexedRay (Ψ k hk) 0 :=
  { count := 1, star := starPos k hk, found := rfl, index := 0 }

/-- **They are not related by a recolouring** when the colours differ: `+k(X)`
changes and is not linkable. -/
theorem single_not_recolouring {k k' : Nat} {hk : k ≠ 0} {hk' : k' ≠ 0} (hne : k ≠ k') :
    ¬ (Ψ k hk).Recolouring (Ψ k' hk') (Sel k) (Sel k') := by
  intro h
  have hchange : (singlePos k hk).value ≠ (singlePos k' hk').value := by
    intro he
    have he' : (col k hk true (.var 0) : Term σ) = col k' hk' true (.var 0) := he
    injection he' with hh
    injection hh with hp hkk
    exact hne hkk
  obtain ⟨_, _, hd⟩ := h.linkable_of_ne (singlePos k hk) (singlePos k' hk') rfl hchange
  exact single_not_dual _ _ hd

/-- One vertex, no edge. -/
def singleGraph : FiniteMultigraph where
  vertexCount := 1
  edgeCount := 0
  source := Fin.elim0
  target := Fin.elim0

private theorem fin_one_eq (v : Fin 1) : v = 0 := Fin.ext (by have := v.isLt; omega)

/-- **`[+k(X)]` alone**, a diagram over `Ψ_k`. -/
def singlePresented (k : Nat) (hk : k ≠ 0) : PresentedDiagram (Ψ k hk) (Sel k) where
  presentation :=
    { graph := singleGraph
      map :=
        { vertex := fun _ => 0
          vertexDefined := fun _ => by rfl
          edge := Fin.elim0
          preservesSource := fun e => e.elim0
          preservesTarget := fun e => e.elim0 } }
  connected := ⟨by show (0 : Nat) < 1; decide, fun u v => by
    obtain rfl := fin_one_eq u
    obtain rfl := fin_one_eq v
    exact .refl _⟩
  rayLinksSimple := ⟨fun e => e.elim0, fun e => e.elim0⟩

private instance (k : Nat) (hk : k ≠ 0) :
    NeZero (presentedDiagramOver (singlePresented k hk)).diagram.presentation.graph.vertexCount :=
  ⟨by show (1 : Nat) ≠ 0; decide⟩

/-- **`[+k(X)]` alone is ray-injective**: it has no edge. -/
theorem single_rayInjective (k : Nat) (hk : k ≠ 0) :
    DiagramRayInjective (presentedDiagramOver (singlePresented k hk)) :=
  fun _ e => e.elim0

/-- Its principal solution keeps every variable (`ofNoEdges`). -/
def singlePrincipal (k : Nat) (hk : k ≠ 0) :
    (presentedDiagramOver (singlePresented k hk)).PrincipalProblemSolution :=
  DiagramOver.PrincipalProblemSolution.ofNoEdges _ rfl

/-- **`[+k(X)]` alone is correct.** -/
theorem single_correct (k : Nat) (hk : k ≠ 0) :
    (presentedDiagramOver (singlePresented k hk)).correct2022 :=
  ⟨(singlePrincipal k hk).substitution, (singlePrincipal k hk).solves⟩

/-- **And saturated**: `+k(X)` has no dual in `Ψ_k` (`rayInjectiveSaturated_of_not_linkable`). -/
theorem single_saturated (k : Nat) (hk : k ≠ 0) :
    RayInjectiveSaturated (⟨sourceDiagramOf (presentedDiagramOver (singlePresented k hk)),
      single_rayInjective k hk⟩ : RayInjectiveDiagram (quotientOfRaw (Ψ k hk)) (Sel k)) := by
  apply rayInjectiveSaturated_of_not_linkable
  rintro _ - ⟨_, d, -, -⟩
  exact single_not_dual d.left d.right d.dual

/-- The class of `[+k(X)]` alone. -/
def singleClass (k : Nat) (hk : k ≠ 0) :
    RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Ψ k hk)) (Sel k) :=
  ⟨⟨sourceDiagramOf (presentedDiagramOver (singlePresented k hk)), single_rayInjective k hk⟩,
    single_saturated k hk, single_correct k hk⟩

/-- **Its one free port is that of `+k(X)`.** -/
theorem single_freePort_iff (k : Nat) (hk : k ≠ 0)
    (p : RayPort (presentedDiagramOver (singlePresented k hk)).diagram.presentation.graph) :
    FreePort (presentedDiagramOver (singlePresented k hk)) p ↔ p = ⟨0, 0⟩ := by
  constructor
  · rintro ⟨⟨s, hs, hlt⟩, -⟩
    obtain ⟨v, n⟩ := p
    obtain rfl := fin_one_eq v
    have hs' : some (alphaClassOfRaw (⟨1, starPos k hk⟩ : RawStar σ)) = some s := hs
    obtain rfl := Option.some.inj hs'
    change n < 1 at hlt
    obtain rfl : n = 0 := by omega
    rfl
  · rintro rfl
    exact ⟨⟨alphaClassOfRaw (⟨1, starPos k hk⟩ : RawStar σ), rfl, by
      change (0 : Nat) < 1
      decide⟩, fun ⟨e, _⟩ => e.elim0⟩

/-- `+k(X)`, free in `[+k(X)]` alone. -/
def singleFree (k : Nat) (hk : k ≠ 0) :
    (presentedDiagramOver (singlePresented k hk)).FreeRayWitness where
  port := ⟨0, 0⟩
  ray := { count := 1, star := starPos k hk, found := rfl, index := 0 }
  position_eq := rfl
  free := (single_freePort_iff k hk _).mpr rfl

/-- `+k(X)` actualises to itself. -/
private theorem single_output (k : Nat) (hk : k ≠ 0)
    (p : {p // FreePort (presentedDiagramOver (singlePresented k hk)) p}) :
    (singlePrincipal k hk).actualisation p = .app (.colour true k hk) (fun _ => .var 0 0) := by
  obtain ⟨q, hq⟩ := p
  obtain rfl := (single_freePort_iff k hk q).mp hq
  exact ((singlePrincipal k hk).actualisation_witness (singleFree k hk)).trans
    (DiagramOver.PrincipalProblemSolution.ofNoEdges_actualise _ rfl (singleFree k hk))

/-- The free port of `[+k(X)]` alone. -/
def singlePortBijection (k : Nat) (hk : k ≠ 0) :
    IndexBijection {p // FreePort (presentedDiagramOver (singlePresented k hk)) p} (Fin 1) where
  forward := fun _ => 0
  backward := fun _ => ⟨⟨0, 0⟩, (single_freePort_iff k hk _).mpr rfl⟩
  leftInv := by
    rintro ⟨q, hq⟩
    obtain rfl := (single_freePort_iff k hk q).mp hq
    rfl
  rightInv := fun j => (fin_one_eq j).symm

/-- `[+k(X)]` in one scope. -/
def singleOutput (k : Nat) (hk : k ≠ 0) : Fin 1 → ScopedTerm σ (Fin 1) :=
  fun _ => .app (.colour true k hk) (fun _ => .var 0 0)

/-- **Its output is `[+k(X)]` itself**, up to mutual instances. -/
theorem single_output_equivalent (k : Nat) (hk : k ≠ 0) :
    OutputEquivalent (singlePrincipal k hk).actualisation (singleOutput k hk) := by
  refine ⟨singlePortBijection k hk, ⟨fun _ x => .var 0 x, fun p => ?_⟩,
    ⟨fun _ x => .var 0 x, fun j => ?_⟩⟩
  · rw [single_output k hk p]
    rfl
  · rw [single_output k hk ((singlePortBijection k hk).backward j)]
    rfl

/-- Reifying `singleOutput` gives `[+k(X)]`. -/
private theorem singleOutput_star (k : Nat) (hk : k ≠ 0) :
    outputRawStar (IndexBijection.identity (Fin 1)) (ScopeCode.forFin 1) (singleOutput k hk) =
      ⟨1, starPos k hk⟩ :=
  congrArg (Sigma.mk 1) (funext fun j => by
    obtain rfl := fin_one_eq j
    rfl)

/-- **The entry of `[+k(X)]` alone is `[+k(X)]`**, up to α and reindexing. -/
theorem single_entry (k : Nat) (hk : k ≠ 0) :
    rayInjectiveExecution hMGU (singleClass k hk) =
      Quotient.mk _ (⟨1, starPos k hk⟩ : RawStar σ) := by
  rw [rayInjectiveExecution_eq hMGU (d := singleClass k hk)
    ⟨presentedDiagramOver (singlePresented k hk), rfl, singlePrincipal k hk⟩]
  apply Quotient.sound
  have h := (single_output_equivalent k hk).variant.outputRawStar_variant
    (presentedDiagramOver (singlePresented k hk)).freePortOrder (IndexBijection.identity (Fin 1))
    (ScopeCode.forFin _) (ScopeCode.forFin 1)
  rw [singleOutput_star] at h
  exact h

/-- `[+k(X)]` alone, moved across to `Ψ_k'`, is `[+k'(X)]` alone, up to isomorphism. -/
def singleAcrossIsomorphism (k k' : Nat) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    DiagramOverIsomorphism
      (presentedDiagramOver ((singlePresented k hk).across (single_linkCorrespondence k k' hk hk')))
      (presentedDiagramOver (singlePresented k' hk')) where
  vertex := IndexBijection.identity _
  edge := IndexBijection.identity _
  starLabel _ := rfl
  rayLink e := e.elim0

/-- **The class of `[+k(X)]` alone corresponds to that of `[+k'(X)]` alone.** -/
theorem single_across (k k' : Nat) (hk : k ≠ 0) (hk' : k' ≠ 0) :
    (singleClass k hk).across (single_linkCorrespondence k k' hk hk') = singleClass k' hk' :=
  Subtype.ext (Subtype.ext
    ((RayInjectiveCorrectSaturatedDiagram.across_class _ (singleClass k hk)
        (singlePresented k hk) rfl).trans
      (sourceDiagram_eq_of_iso (singleAcrossIsomorphism k k' hk hk'))))

/-- **But their entries differ** when the colours do: `[+k'(X)]` and `[+k(X)]`. -/
theorem single_entry_ne {k k' : Nat} (hk : k ≠ 0) (hk' : k' ≠ 0) (hne : k ≠ k') :
    rayInjectiveExecution hMGU
        ((singleClass k hk).across (single_linkCorrespondence k k' hk hk')) ≠
      rayInjectiveExecution hMGU (singleClass k hk) := by
  rw [single_across, single_entry, single_entry]
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ (0 : Fin 1)
  change Term.app (.colour true k' hk') (fun _ => .var (ρ.forward 0)) =
    Term.app (.colour true k hk) (fun _ => .var 0) at h0
  injection h0 with hh
  injection hh with hp hkk
  exact hne hkk.symm

end TranscendentalSyntax.SourceStellar.RecolouringExamples
