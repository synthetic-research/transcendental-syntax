import TranscendentalSyntax.ExecutionHeadRenaming
import TranscendentalSyntax.ExecutionOneVariable
import TranscendentalSyntax.PartialExecutionTreeComponents

/-!
# Renaming the head of an unlinked ray

A calibration of `ExecutionHeadRenaming` (#135, the plan for ES2022 Prop 5.7). The
signature has the unary colour `c` (`0`) and the plain unary symbols `r` (`1`) and `r′`
(`2`). For a plain symbol `f`, let `Φ_f = [+c(X), f(X)] + [−c(Y)]`, with `{±c}`. Its ray
`f(X)` is linked to nothing, like the uncoloured root `p_v(X)` of a conclusion in Def
4.27's tests. Let `μ` swap `r` and `r′` (`swap`).
- **`Φ_{r′}` is `Φ_r` recoloured up to `μ`** (`recolouringUpTo`). In both, two rays are
  dual exactly when they form the link `+c(X)`, `−c(Y)` (`dual_iff_linkKind`), which
  does not change; the one unlinked ray, `r(X)`, becomes `r′(X)`, its head renamed.
- **So the entries correspond by `μ`**: those of the execution of `Φ_{r′}` are those of
  `Φ_r` with the heads of their rays renamed (`entries_swap`), and one execution has
  exactly one entry exactly when the other does (`singleEntry_swap_iff`).
- **`μ` changes entries**: it takes `[r(X)]` to `[r′(X)]` (`mapHeads_rX`), and the two
  are not variants (`rX_ne_r'X`). So #205's recolouring, which keeps every entry, does
  not relate `Φ_r` and `Φ_{r′}`: their unlinked ray changes (`not_recolouring`).
- **The entries, computed** (#215's review). Every ray of `Φ_f` has the one variable `X`
  (`oneVariable`), and its link joins `+c(X)` and `−c(Y)`, both `c(X)` once colours are
  erased (`equalLinked`). Each of the two has one partner (`uniquePartners`), and each star
  at most one ray in `{±c}` (`atMostOneSelected`), so the dependency graph is acyclic
  (`acyclic`, by #207's criterion) and every correct saturated class is the link's
  (`eq_linkClass`, #207's census). The link's one free ray is `f(X)` (`freePort_iff`), so
  its entry is `[f(X)]` (`linkClass_entry`, #209's lemma): the execution of `Φ_f` has exactly
  the entry `[f(X)]` (`entries_eq`). From `Φ_r`'s computed entry alone, the transport gives
  `Φ_{r′}` the entry `[r′(X)]`, which is what the direct computation gives
  (`entries_swap_agrees`). `entries_two_paths` puts the two paths side by side: the
  transported characterisation, the direct one, and the equality of the image under `μ`
  of `Φ_r`'s entries with the directly computed set.

Scope: the ray-injective reconstruction of ES2022's execution, under `hMGU`. Entries
are stars up to α and reindexing (`UnorderedAlphaStar`).
-/

namespace TranscendentalSyntax.SourceStellar.HeadRenamingExamples

/-- The unary colour `c` (`0`), and plain unary symbols: `r` (`1`), `r′` (`2`) and the
others. -/
def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f = 0

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-! ## The constellations -/

/-- `±c(t)`. -/
def col (p : Bool) (t : Term σ) : Term σ :=
  .app (.colour p 0 rfl) (fun _ => t)

/-- `f(t)`, for a plain symbol `f`. -/
def sym (f : Nat) (t : Term σ) : Term σ := .app (.plain f) (fun _ => t)

/-- `[+c(X), f(X)]`. -/
def starPos (f : Nat) : Star σ 2 := fun j =>
  if j.val = 0 then col true (.var 0) else sym f (.var 0)

/-- `[−c(Y)]`. -/
def starNeg : Star σ 1 := fun _ => col false (.var 0)

/-- `Φ_f = [+c(X), f(X)] + [−c(Y)]`. -/
def Φ (f : Nat) : RawConstellation σ := fun i =>
  if i = 0 then some ⟨2, starPos f⟩ else if i = 1 then some ⟨1, starNeg⟩ else none

/-- The colour `c`, with either polarity. -/
def Sel : Bool → Nat → Prop := fun _ f => f = 0

/-! ## Rays and links -/

/-- The rays of `Φ_f`, by star and position: `+c(X)` and `f(X)` at star `0`, and
`−c(Y)` at star `1`. -/
def ray (f : Nat) : Nat → Nat → Term σ
  | 0, 0 => col true (.var 0)
  | 0, _ => sym f (.var 0)
  | _, _ => col false (.var 0)

/-- The three rays. -/
def RayKind (i n : Nat) : Prop :=
  (i = 0 ∧ n = 0) ∨ (i = 0 ∧ n = 1) ∨ (i = 1 ∧ n = 0)

/-- Every ray of `Φ_f` is one of the three. -/
theorem ray_cases {f i : Nat} (r : IndexedRay (Φ f) i) :
    RayKind i r.index.val ∧ r.value = ray f i r.index.val := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φ f 0 = some ⟨2, starPos f⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    let s : IndexedRay (Φ f) 0 :=
      { count := 2, star := starPos f, found := hs, index := ⟨r.index.val, hb⟩ }
    rw [IndexedRay.value_eq_of_position r s rfl]
    by_cases hz : r.index.val = 0
    · refine ⟨.inl ⟨rfl, hz⟩, ?_⟩
      change starPos f ⟨r.index.val, hb⟩ = ray f 0 r.index.val
      simp only [starPos, hz]
      rfl
    · have h1 : r.index.val = 1 := by omega
      refine ⟨.inr (.inl ⟨rfl, h1⟩), ?_⟩
      change starPos f ⟨r.index.val, hb⟩ = ray f 0 r.index.val
      simp only [starPos, hz]
      rw [h1]
      rfl
  · by_cases h1 : i = 1
    · subst i
      have hs : Φ f 1 = some ⟨1, starNeg⟩ := rfl
      have hc : r.count = 1 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
      have hp : r.index.val = 0 := by omega
      let s : IndexedRay (Φ f) 1 :=
        { count := 1, star := starNeg, found := hs, index := 0 }
      refine ⟨.inr (.inr ⟨rfl, hp⟩), ?_⟩
      rw [IndexedRay.value_eq_of_position r s (by simpa [s] using hp), hp]
      rfl
    · have hn : Φ f i = none := by simp [Φ, h0, h1]
      have hf := r.found
      rw [hn] at hf
      cases hf

/-- `+c(X)`, at star `0`. -/
def posRay (f : Nat) : IndexedRay (Φ f) 0 :=
  { count := 2, star := starPos f, found := rfl, index := 0 }

/-- `f(X)`, at star `0`. -/
def rootRay (f : Nat) : IndexedRay (Φ f) 0 :=
  { count := 2, star := starPos f, found := rfl, index := 1 }

/-- `−c(Y)`, at star `1`. -/
def negRay (f : Nat) : IndexedRay (Φ f) 1 :=
  { count := 1, star := starNeg, found := rfl, index := 0 }

/-- The head of a term, if any. -/
private def headOf : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with a colour at their heads have opposite polarities.** -/
private theorem dual_heads {p q : Bool}
    {f : Fin (Head.arity (Head.colour p 0 rfl : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q 0 rfl : Head σ)) → Term σ}
    (h : Dual Sel (.app (.colour p 0 rfl) f) (.app (.colour q 0 rfl) g)) : p = !q := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOf hθ
  change some (Head.colour p 0 rfl) = some (Head.colour (!q) 0 rfl) at hh
  injection hh with hh
  injection hh

/-- A plain ray `f(X)` has no selected colour. -/
private theorem not_selected_sym (f x : Nat) : ¬ HasSelectedColour Sel (sym f (.var x)) := by
  rintro ⟨_, h⟩
  exact h

/-- The link of `Φ_f`, `+c(X)` to `−c(Y)`, in either orientation. -/
def LinkKind (i n j m : Nat) : Prop :=
  (i = 0 ∧ n = 0 ∧ j = 1 ∧ m = 0) ∨ (i = 1 ∧ n = 0 ∧ j = 0 ∧ m = 0)

/-- **Two rays of `Φ_f` are dual for `{±c}` exactly when they form its link.** -/
theorem dual_iff_linkKind (f : Nat) {i n j m : Nat} (hl : RayKind i n) (hr : RayKind j m) :
    Dual Sel (ray f i n) (ray f j m) ↔ LinkKind i n j m := by
  unfold RayKind at hl hr
  rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases hr with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals first
    | exact ⟨fun _ => by unfold LinkKind; decide,
        fun _ => ⟨Or.inl rfl, Or.inl rfl, fun _ => .var 0, rfl⟩⟩
    | exact ⟨fun h => absurd (dual_heads h) (by decide),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.1 (not_selected_sym f 0),
        fun h => absurd h (by unfold LinkKind; decide)⟩
    | exact ⟨fun h => absurd h.2.1 (not_selected_sym f 0),
        fun h => absurd h (by unfold LinkKind; decide)⟩

/-! ## The renaming -/

/-- **Swap `r` and `r′`**, fixing every other symbol. -/
def swap : HeadRenaming σ where
  map g := if g = 1 then 2 else if g = 2 then 1 else g
  arity_map _ := rfl
  injective {g g'} h := by
    by_cases hg1 : g = 1 <;> by_cases hg2 : g = 2 <;> by_cases hg'1 : g' = 1 <;>
      by_cases hg'2 : g' = 2 <;> simp_all

/-- `Φ_r` and `Φ_{r′}` have the same shape. -/
private theorem shape_eq (i : Nat) : (Φ 1 i).map Sigma.fst = (Φ 2 i).map Sigma.fst := by
  by_cases h0 : i = 0
  · subst h0
    rfl
  · by_cases h1 : i = 1
    · subst h1
      rfl
    · simp [Φ, h0, h1]

/-- The rays `+c(X)` and `−c(Y)` are linkable, so an unlinked ray of `Φ_r` is its root
`r(X)`. -/
private theorem root_of_unlinked {i : Nat} (r : IndexedRay (Φ 1) i)
    (hnot : ∀ (j : Nat) (s : IndexedRay (Φ 1) j), ¬ Dual Sel r.value s.value) :
    i = 0 ∧ r.index.val = 1 := by
  obtain ⟨hl, hlv⟩ := ray_cases r
  rcases hl with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · refine absurd ?_ (hnot 1 (negRay 1))
    rw [hlv, hn]
    exact (dual_iff_linkKind 1 (.inl ⟨rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl⟩))).mpr
      (.inl ⟨rfl, rfl, rfl, rfl⟩)
  · exact ⟨rfl, hn⟩
  · refine absurd ?_ (hnot 0 (posRay 1))
    rw [hlv, hn]
    exact (dual_iff_linkKind 1 (.inr (.inr ⟨rfl, rfl⟩)) (.inl ⟨rfl, rfl⟩)).mpr
      (.inr ⟨rfl, rfl, rfl, rfl⟩)

/-- **`Φ_{r′}` is `Φ_r` recoloured up to `μ`**: the rays at the same positions are dual
exactly when they form the link, which does not change, and the one unlinked ray
`r(X)` becomes `r′(X)`. -/
theorem recolouringUpTo : (Φ 1).RecolouringUpTo (Φ 2) Sel Sel swap where
  shape := shape_eq
  dual_iff r s r' s' hr hs := by
    obtain ⟨hl, hlv⟩ := ray_cases r
    obtain ⟨hm, hsv⟩ := ray_cases s
    rw [hlv, hsv, (ray_cases r').2, (ray_cases s').2, ← hr, ← hs]
    exact (dual_iff_linkKind 1 hl hm).trans (dual_iff_linkKind 2 hl hm).symm
  solutions r s r' s' hr hs hd := by
    obtain ⟨hl, hlv⟩ := ray_cases r
    obtain ⟨hm, hsv⟩ := ray_cases s
    rw [hlv, hsv] at hd
    rw [hlv, hsv, (ray_cases r').2, (ray_cases s').2, ← hr, ← hs]
    rcases (dual_iff_linkKind 1 hl hm).mp hd with ⟨rfl, hn, rfl, hm'⟩ | ⟨rfl, hn, rfl, hm'⟩ <;>
      rw [hn, hm'] <;>
      exact SameLinkSolutions.of_underlying rfl rfl
  unlinkable r r' hr hnot := by
    obtain ⟨rfl, hn⟩ := root_of_unlinked r hnot
    rw [(ray_cases r).2, (ray_cases r').2, ← hr, hn]
    rfl
  unlinkable_app r hnot := by
    obtain ⟨rfl, hn⟩ := root_of_unlinked r hnot
    rw [(ray_cases r).2, hn]
    exact ⟨.plain 1, fun _ => .var 0, rfl⟩

/-! ## Entries -/

/-- **The entries correspond by `μ`**: those of the execution of `Φ_{r′}` are those of
`Φ_r`, with the heads of their rays renamed. -/
theorem entries_swap (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (Φ 2) Sel s ↔
      ∃ t, rayInjectiveExecutionEntries hMGU (Φ 1) Sel t ∧
        UnorderedAlphaStar.mapHeads swap t = s :=
  rayInjectiveExecutionEntries_recolourUpTo hMGU recolouringUpTo s

/-- **One execution has exactly one entry exactly when the other does.** -/
theorem singleEntry_swap_iff :
    SingleEntry (rayInjectiveExecutionEntries hMGU (Φ 2) Sel) ↔
      SingleEntry (rayInjectiveExecutionEntries hMGU (Φ 1) Sel) :=
  singleEntry_recolourUpTo_iff hMGU recolouringUpTo

/-- **`μ` takes `[r(X)]` to `[r′(X)]`.** -/
theorem mapHeads_rX :
    UnorderedAlphaStar.mapHeads swap (Quotient.mk _ ⟨1, fun _ => sym 1 (.var 0)⟩) =
      (Quotient.mk _ ⟨1, fun _ => sym 2 (.var 0)⟩ : UnorderedAlphaStar σ) :=
  rfl

/-- **And the two are not variants**: renaming variables keeps heads. -/
theorem rX_ne_r'X :
    (Quotient.mk _ ⟨1, fun _ => sym 1 (.var 0)⟩ : UnorderedAlphaStar σ) ≠
      Quotient.mk _ ⟨1, fun _ => sym 2 (.var 0)⟩ := by
  intro h
  obtain ⟨π, ρ, hρ⟩ := Quotient.exact h
  have h0 := hρ 0
  change Term.app (.plain 1) (fun _ => Term.rename ρ.forward (.var 0)) =
    Term.app (.plain 2) (fun _ => .var 0) at h0
  injection h0 with hh
  injection hh with h12
  exact absurd h12 (by decide)

/-- **So #205's recolouring does not relate `Φ_r` and `Φ_{r′}`**: the ray `r(X)`
changes, and it is linked to nothing. -/
theorem not_recolouring : ¬ (Φ 1).Recolouring (Φ 2) Sel Sel := by
  intro h
  have hne : (rootRay 1).value ≠ (rootRay 2).value := by
    change sym 1 (.var 0) ≠ sym 2 (.var 0)
    intro he
    injection he with hh
    injection hh with h12
    exact absurd h12 (by decide)
  obtain ⟨j, s, hd⟩ := h.linkable_of_ne (rootRay 1) (rootRay 2) rfl hne
  obtain ⟨hm, hsv⟩ := ray_cases s
  have hr : (rootRay 1).value = ray 1 0 1 := rfl
  rw [hr, hsv] at hd
  rcases (dual_iff_linkKind 1 (.inr (.inl ⟨rfl, rfl⟩)) hm).mp hd with
    ⟨-, h1, -, -⟩ | ⟨h0, -, -, -⟩
  · exact absurd h1 (by decide)
  · exact absurd h0 (by decide)

/-! ## The entry, computed -/

section Entry

variable (f : Nat)

/-- **Every ray of `Φ_f` has the one variable `X`.** -/
theorem oneVariable : (Φ f).OneVariable := by
  intro i r
  obtain ⟨hk, hv⟩ := ray_cases r
  rw [hv]
  rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> rw [h] <;>
    exact ⟨⟨⟨0, Nat.zero_lt_one⟩, rfl⟩, fun x ⟨_, hx⟩ => hx.symm⟩

/-- **Its link joins `+c(X)` and `−c(Y)`, whose colour-erased terms are both `c(X)`.** -/
theorem equalLinked : (Φ f).EqualLinked Sel := by
  intro i j s s' hd
  obtain ⟨hl, hlv⟩ := ray_cases s
  obtain ⟨hm, hsv⟩ := ray_cases s'
  rw [hlv, hsv] at hd ⊢
  rcases (dual_iff_linkKind f hl hm).mp hd with ⟨rfl, h₁, rfl, h₂⟩ | ⟨rfl, h₁, rfl, h₂⟩ <;>
    rw [h₁, h₂] <;> rfl

/-- Its stars are at `0` and `1`. -/
theorem supportBelow : (Φ f).SupportBelow 2 := by
  intro i hi
  by_cases h0 : i = 0
  · omega
  · by_cases h1 : i = 1
    · omega
    · simp [Φ, h0, h1] at hi

/-- **Each of `+c(X)` and `−c(Y)` has one partner, the other.** -/
theorem uniquePartners : (Φ f).UniquePartners Sel := by
  intro i r hsel
  obtain ⟨hk, hv⟩ := ray_cases r
  rcases hk with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine ⟨1, negRay f, ?_, fun j' s' hd' => ?_⟩
    · rw [hv, h]
      exact (dual_iff_linkKind f (.inl ⟨rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl⟩))).mpr
        (.inl ⟨rfl, rfl, rfl, rfl⟩)
    · obtain ⟨hm, hsv⟩ := ray_cases s'
      rw [hv, h, hsv] at hd'
      rcases (dual_iff_linkKind f (.inl ⟨rfl, rfl⟩) hm).mp hd' with
        ⟨-, -, rfl, h₂⟩ | ⟨h₁, -, -, -⟩
      · exact ⟨rfl, h₂⟩
      · exact absurd h₁ (by decide)
  · rw [hv, h] at hsel
    exact absurd hsel (fun ⟨_, hs⟩ => hs)
  · refine ⟨0, posRay f, ?_, fun j' s' hd' => ?_⟩
    · rw [hv, h]
      exact (dual_iff_linkKind f (.inr (.inr ⟨rfl, rfl⟩)) (.inl ⟨rfl, rfl⟩)).mpr
        (.inr ⟨rfl, rfl, rfl, rfl⟩)
    · obtain ⟨hm, hsv⟩ := ray_cases s'
      rw [hv, h, hsv] at hd'
      rcases (dual_iff_linkKind f (.inr (.inr ⟨rfl, rfl⟩)) hm).mp hd' with
        ⟨h₁, -, -, -⟩ | ⟨-, -, rfl, h₂⟩
      · exact absurd h₁ (by decide)
      · exact ⟨rfl, h₂⟩

/-- The star `0` is present. -/
theorem zero_isSome : (Φ f 0).isSome := rfl

/-- **The class of the link**: #202's diagram of the component of `[+c(X), f(X)]`, correct
by equal links. -/
noncomputable def linkClass : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ f)) Sel :=
  (Φ f).componentClass (supportBelow f) (uniquePartners f) (RawConstellation.EqualLinked.renamingLinked (equalLinked f))
    ⟨0, zero_isSome f⟩

/-- Its diagram. -/
noncomputable abbrev linkDiagram : DiagramOver (quotientOfRaw (Φ f)) Sel :=
  presentedDiagramOver ((Φ f).componentDiagram 2 0 (supportBelow f) (uniquePartners f)
    (zero_isSome f))

theorem zero_mem : 0 ∈ (Φ f).component Sel 2 0 :=
  (Φ f).self_mem_component (supportBelow f) (zero_isSome f)

theorem one_mem : 1 ∈ (Φ f).component Sel 2 0 := by
  have hd : Dual Sel (posRay f).value (negRay f).value :=
    (dual_iff_linkKind f (.inl ⟨rfl, rfl⟩) (.inr (.inr ⟨rfl, rfl⟩))).mpr
      (.inl ⟨rfl, rfl, rfl, rfl⟩)
  exact (Φ f).mem_component_of_linked (supportBelow f) (zero_mem f) ⟨_, _, hd⟩

/-- The vertex of `[+c(X), f(X)]`. -/
noncomputable abbrev v0 : Fin ((Φ f).component Sel 2 0).length :=
  (Φ f).componentVertex 2 0 (zero_mem f)

theorem label_v0 : (linkDiagram f).diagram.presentation.map.vertex (v0 f) = 0 :=
  (Φ f).componentVertex_label (zero_mem f)

/-- A vertex labelled by the star `0` is `v0`. -/
theorem eq_v0 {v : Fin ((Φ f).component Sel 2 0).length}
    (h : (linkDiagram f).diagram.presentation.map.vertex v = 0) : v = v0 f :=
  (Φ f).component_vertex_inj (h.trans (label_v0 f).symm)

/-- A ray at a star, as a ray at a vertex labelled by that star. -/
private def atLabel {i j : Nat} (h : j = i) (r : IndexedRay (Φ f) i) : IndexedRay (Φ f) j :=
  { count := r.count, star := r.star, found := h ▸ r.found, index := r.index }

/-- The one ray with no colour in `{±c}` is `f(X)`. -/
private theorem unselected_ray {i : Nat} (r : IndexedRay (Φ f) i)
    (h : ¬ HasSelectedColour Sel r.value) : i = 0 ∧ r.index.val = 1 := by
  obtain ⟨hk, hv⟩ := ray_cases r
  rw [hv] at h
  rcases hk with ⟨rfl, h'⟩ | ⟨rfl, h'⟩ | ⟨rfl, h'⟩ <;> rw [h'] at h
  · exact absurd (Or.inl rfl) h
  · exact ⟨rfl, h'⟩
  · exact absurd (Or.inl rfl) h

/-- **A port of the link's diagram is free exactly when it is `f(X)`.** -/
theorem freePort_iff (p : RayPort (linkDiagram f).diagram.presentation.graph) :
    FreePort (linkDiagram f) p ↔ p.vertex = v0 f ∧ p.position = 1 := by
  constructor
  · intro hp
    obtain ⟨r, hr⟩ := (linkDiagram f).rawRayAtAvailablePort p hp.1
    have hsel := ((Φ f).componentDiagram_freePort_iff (supportBelow f) (uniquePartners f)
      (zero_isSome f) p r hr).mp hp
    obtain ⟨hi, hn⟩ := unselected_ray f r hsel
    exact ⟨eq_v0 f hi, hr ▸ hn⟩
  · rintro ⟨hv, hpos⟩
    obtain ⟨w, k⟩ := p
    change w = v0 f at hv
    change k = 1 at hpos
    subst hv hpos
    exact ((Φ f).componentDiagram_freePort_iff (supportBelow f) (uniquePartners f)
      (zero_isSome f) ⟨v0 f, 1⟩ (atLabel f (label_v0 f) (rootRay f)) rfl).mpr
      (fun ⟨_, hs⟩ => hs)

/-- The free port `f(X)`. -/
noncomputable def portF :
    {p : RayPort (linkDiagram f).diagram.presentation.graph // FreePort (linkDiagram f) p} :=
  ⟨⟨v0 f, 1⟩, (freePort_iff f _).mpr ⟨rfl, rfl⟩⟩

/-- The one free port. -/
noncomputable def linkOrder :
    IndexBijection (Fin 1)
      {p : RayPort (linkDiagram f).diagram.presentation.graph // FreePort (linkDiagram f) p} where
  forward _ := portF f
  backward _ := 0
  leftInv j := Fin.ext (by have := j.isLt; omega)
  rightInv p := by
    obtain ⟨hv, hpos⟩ := (freePort_iff f p.val).mp p.property
    obtain ⟨⟨w, k⟩, hp⟩ := p
    change w = v0 f at hv
    change k = 1 at hpos
    subst hv hpos
    rfl

/-- **The entry of the link's class is `[f(X)]`**: its one free ray, by #209's lemma. -/
theorem linkClass_entry (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    rayInjectiveExecution hMGU (linkClass f) = Quotient.mk _ ⟨1, fun _ => sym f (.var 0)⟩ :=
  rayInjectiveExecution_oneVariable_eq hMGU (linkDiagram f) rfl (oneVariable f)
    (equalLinked f) (fun _ => sym f (.var 0)) (linkOrder f) fun _ =>
      (linkDiagram f).freeRayValue_eq (portF f) (atLabel f (label_v0 f) (rootRay f)) rfl

/-- A ray of `Φ_f` with a colour in `{±c}` is at position `0` of its star. -/
private theorem selected_index {i : Nat} (r : IndexedRay (Φ f) i)
    (h : HasSelectedColour Sel r.value) : r.index.val = 0 := by
  obtain ⟨hk, hv⟩ := ray_cases r
  rcases hk with ⟨rfl, hn⟩ | ⟨rfl, hn⟩ | ⟨rfl, hn⟩
  · exact hn
  · rw [hv, hn] at h
    exact absurd h (fun ⟨_, hs⟩ => hs)
  · exact hn

/-- **Every star of `Φ_f` has at most one ray in `{±c}`.** -/
theorem atMostOneSelected (i : Nat) : (Φ f).AtMostOneSelected Sel i := fun r s hr hs =>
  (selected_index f r hr).trans (selected_index f s hs).symm

/-- **So its dependency graph is acyclic**, by #207's leaf-end criterion. -/
theorem acyclic : DependencyAcyclic (Φ f) Sel :=
  RawConstellation.UniquePartners.dependencyAcyclic (uniquePartners f)
    fun d => .inl (atMostOneSelected f d.source)

/-- **Every correct saturated class of `Φ_f` is the link's**: #207's census, both stars
being in the one tree component. -/
theorem eq_linkClass (d : RayInjectiveCorrectSaturatedDiagram (quotientOfRaw (Φ f)) Sel) :
    d = linkClass f := by
  have htree : ∀ o : (Φ f).Occurrence, (Φ f).TreeComponent Sel 2 o.val :=
    fun o => DependencyAcyclic.treeComponent (acyclic f) 2 o.val
  obtain ⟨o, rfl⟩ := (Φ f).exists_eq_componentClass (supportBelow f) (uniquePartners f)
    (RawConstellation.EqualLinked.renamingLinked (equalLinked f)) htree d
  refine ((htree o).eq_componentClass (supportBelow f) (uniquePartners f)
    (RawConstellation.EqualLinked.renamingLinked (equalLinked f)) ?_).symm
  refine ((Φ f).componentClass_hasVertexAt_iff (supportBelow f) (uniquePartners f)
    (RawConstellation.EqualLinked.renamingLinked (equalLinked f)) ⟨0, zero_isSome f⟩).mpr ?_
  have ho : o.val = 0 ∨ o.val = 1 := by
    have := supportBelow f o.val o.property
    omega
  rcases ho with h | h <;> rw [h]
  · exact zero_mem f
  · exact one_mem f

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))

/-- **The execution of `Φ_f` has exactly one entry, `[f(X)]`.** -/
theorem entries_eq :
    rayInjectiveExecutionEntries hMGU (Φ f) Sel = fun s =>
      s = Quotient.mk _ ⟨1, fun _ => sym f (.var 0)⟩ := by
  funext s
  apply propext
  constructor
  · rintro ⟨d, rfl⟩
    rw [eq_linkClass f d]
    exact linkClass_entry f hMGU
  · rintro rfl
    exact ⟨linkClass f, linkClass_entry f hMGU⟩

end Entry

/-- **The transport predicts the computed entries.** From `Φ_r`'s computed entry `[r(X)]`
alone, `entries_swap` gives `Φ_{r′}` the one entry `[r′(X)]`, which is what the direct
computation gives (`entries_eq`). -/
theorem entries_swap_agrees
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n))
    (s : UnorderedAlphaStar σ) :
    rayInjectiveExecutionEntries hMGU (Φ 2) Sel s ↔
      s = Quotient.mk _ ⟨1, fun _ => sym 2 (.var 0)⟩ := by
  rw [entries_swap hMGU s]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [entries_eq 1 hMGU] at ht
    rw [ht]
    exact mapHeads_rX
  · rintro rfl
    exact ⟨_, by rw [entries_eq 1 hMGU], mapHeads_rX⟩

/-- **The two paths to the entries of `Φ_{r′}`, side by side** (#219's review). Through
the transport from `Φ_r`'s computed entries (`entries_swap`, `entries_eq 1`), `Φ_{r′}` has
exactly the entry `[r′(X)]`; computed directly (`entries_eq 2`), it has exactly the entry
`[r′(X)]`; and the image under `μ` of `Φ_r`'s entries, computed from `entries_eq 1` alone,
is the directly computed set. -/
theorem entries_two_paths
    (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists σ (Fin n)) :
    (∀ s, rayInjectiveExecutionEntries hMGU (Φ 2) Sel s ↔
        s = Quotient.mk _ ⟨1, fun _ => sym 2 (.var 0)⟩) ∧
      rayInjectiveExecutionEntries hMGU (Φ 2) Sel =
        (fun s => s = Quotient.mk _ ⟨1, fun _ => sym 2 (.var 0)⟩) ∧
      (fun s => ∃ t, rayInjectiveExecutionEntries hMGU (Φ 1) Sel t ∧
          UnorderedAlphaStar.mapHeads swap t = s) =
        rayInjectiveExecutionEntries hMGU (Φ 2) Sel := by
  refine ⟨entries_swap_agrees hMGU, entries_eq 2 hMGU, ?_⟩
  rw [entries_eq 1 hMGU, entries_eq 2 hMGU]
  funext s
  apply propext
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [ht]
    exact mapHeads_rX
  · rintro rfl
    exact ⟨_, rfl, mapHeads_rX⟩

end TranscendentalSyntax.SourceStellar.HeadRenamingExamples
