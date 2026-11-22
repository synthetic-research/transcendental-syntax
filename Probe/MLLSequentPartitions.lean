import Probe.MLLPartitions
import TranscendentalSyntax.DerivationConnectedness

/-!
# Probe (experiment only, #58 C3): the partition theorem for MIX-free derivations

The partition half of cut-free soundness (gap G1 of `research/c3/notes/c3-v0-soundness-scope.md`,
its Law P): for a MIX-free cut-free derivation at a placement of its conclusions, the axiom
partition (one block `{u, v}` for each axiom link `(u, v)`, `linkPart`) is orthogonal (`Tree`) to
every union `⋃ᵢ Pᵢ` with `Pᵢ ∈ W(Cᵢ)^⊥`, one partition for each formula `Cᵢ` of the placement
(`TestFamily`). The statement is `links_tree`, and at the root placement
`linking_tree`.

**The induction on the derivation** (`links_tree`):
- **ax** (`ax_tree`): lemma 3 (`tree_of_compose`) with the two one-site partitions of the axiom's
  leaves;
- **⅋**: a partition in `W(A ⅋ B)^⊥` splits into partitions in `W(A)^⊥` and `W(B)^⊥`
  (`par_orth_split`, `MLLPartitions`' lemma 2), which the premise's placement takes;
- **⊗** (`tensor_step`):
  - lemma 3 (`tree_compose`) contracts each premise's context: `M₁ = L₁ ∘ R₁` is orthogonal to
    every partition in `W(A)^⊥`, so `M₁ ∈ W(A)^⊥⊥`, and likewise `M₂ = L₂ ∘ R₂ ∈ W(B)^⊥⊥`;
  - the ⊗-closure is steps (b) and (c) of `thm_par`, with `M₁` and `M₂` in place of the induction
    hypothesis: `G(M₁ ∪ M₂, P₀)` is a tree for every `P₀ ∈ W(A ⊗ B)^⊥`;
  - lemma 3 (`tree_of_compose`) restores the two contexts, one at a time, through the contraction
    of a union with a component apart from the rest (`comp_union_apart`, `forest_union_apart`,
    `noEmpty_union_apart`);
- **exchange** permutes the placement (`testFamily_swapAt`); MIX does not occur.

**What it uses.** Only `W(C)` (`Wit`: fusions at ⅋ for the split, unions at ⊗ for the closure) and
its orthogonals: nothing about the organisation types, and no stellar universe. The ingredients are
the library's MLL formulas, its cut-free calculus (`Derivation`, `Derivation.MixFree`,
`Derivation.links`), placements and leaf sites (`placedSites`), and the partition constellations,
trees and lemmas of `MLLPartitions`. Every binder is explicit: the module checks with auto-bound
implicits off.

**Scope.** The tree notion is `MLLPartitions`' (`Tree`: `DependencyAcyclic`, connected through
blocks, a vertex). `N` bounds the keys of the placement's sites (`placed_keys_bounded`). A
derivation-indexed form of the Danos–Regnier combinatorics of test partitions, on partial
partitions; not a source theorem.
-/

namespace TranscendentalSyntax.MLL.ProbeMLLSequentPartitions

open SourceStellar ProbeMLLPartitions

/-! ## A. Unions of partitions -/

section Unions

/-- **The empty partition.** -/
def empty : Part := fun _ _ => False

theorem isPart_empty : IsPart empty := ⟨fun h => h.elim, fun h => h.elim⟩

theorem union_empty (P : Part) : union P empty = P :=
  funext fun _ => funext fun _ => propext ⟨fun h => h.elim id False.elim, Or.inl⟩

theorem empty_union (P : Part) : union empty P = P :=
  funext fun _ => funext fun _ => propext ⟨fun h => h.elim False.elim id, Or.inr⟩

theorem union_assoc (P Q R : Part) : union (union P Q) R = union P (union Q R) :=
  funext fun _ => funext fun _ => propext or_assoc

theorem union_left_comm (P Q R : Part) : union P (union Q R) = union Q (union P R) := by
  rw [← union_assoc, union_comm P Q, union_assoc]

theorem NoEmpty.mono {Q Y : Part} {K K' : StableSite → Prop} (h : NoEmpty Q Y K)
    (hK : ∀ ℓ, K ℓ → K' ℓ) : NoEmpty Q Y K' := fun z hz =>
  let ⟨x, kx, qx, hp⟩ := h z hz
  ⟨x, hK x kx, qx, hp⟩

end Unions

/-! ## B. Contracting a union with a component apart from the rest

The restoring half of the `⊗` step contracts `H(Q₁ ∪ Q₂, Y)`, where `Q₂` shares no site with `Q₁`
or `Y`: its blocks are components of their own, kept whole. -/

section Apart

/-- **`(Q₁ ∪ Q₂) ∘ Y = (Q₁ ∘ Y) ∪ Q₂`** when `Q₂`'s domain lies in `K` and is apart from `Q₁`'s
and `Y`'s: a path through `Q₁ ∪ Q₂` and `Y` from outside `Q₂`'s domain stays outside it, and one
from inside stays in its block of `Q₂`. -/
theorem comp_union_apart {Q₁ Q₂ Y : Part} {K : StableSite → Prop} (h₁ : IsPart Q₁)
    (h₂ : IsPart Q₂) (hY : IsPart Y) (h₁₂ : DomApart Q₁ Q₂) (h₂Y : DomApart Q₂ Y)
    (hK : ∀ ℓ, Q₂ ℓ ℓ → K ℓ) : comp (union Q₁ Q₂) Y K = union (comp Q₁ Y K) Q₂ := by
  have inv : ∀ {x y : StableSite}, BlockPath (union Q₁ Q₂) Y x y →
      (Q₂ x x ↔ Q₂ y y) ∧ (Q₂ x x → Q₂ x y) ∧ (¬ Q₂ x x → BlockPath Q₁ Y x y) := by
    intro x y h
    induction h with
    | @left x y h =>
        rcases h with h | h
        · have nx : ¬ Q₂ x x := fun h' => h₁₂ x (h₁.left h) h'
          have ny : ¬ Q₂ y y := fun h' => h₁₂ y (h₁.right h) h'
          exact ⟨⟨fun h' => (nx h').elim, fun h' => (ny h').elim⟩, fun h' => (nx h').elim,
            fun _ => .left h⟩
        · exact ⟨⟨fun _ => h₂.right h, fun _ => h₂.left h⟩, fun _ => h,
            fun h' => (h' (h₂.left h)).elim⟩
    | @right x y h =>
        have nx : ¬ Q₂ x x := fun h' => h₂Y x h' (hY.left h)
        have ny : ¬ Q₂ y y := fun h' => h₂Y y h' (hY.right h)
        exact ⟨⟨fun h' => (nx h').elim, fun h' => (ny h').elim⟩, fun h' => (nx h').elim,
          fun _ => .right h⟩
    | trans _ _ ih₁ ih₂ =>
        exact ⟨ih₁.1.trans ih₂.1, fun hx => h₂.trans (ih₁.2.1 hx) (ih₂.2.1 (ih₁.1.mp hx)),
          fun hx => (ih₁.2.2 hx).trans (ih₂.2.2 fun hy => hx (ih₁.1.mpr hy))⟩
  funext x y
  apply propext
  constructor
  · rintro ⟨kx, dx, ky, dy, hp⟩
    obtain ⟨e, i₂, i₁⟩ := inv hp
    by_cases hx : Q₂ x x
    · exact .inr (i₂ hx)
    · have hy : ¬ Q₂ y y := fun hy => hx (e.mpr hy)
      exact .inl ⟨kx, dx.resolve_right hx, ky, dy.resolve_right hy, i₁ hx⟩
  · rintro (⟨kx, dx, ky, dy, hp⟩ | h)
    · exact ⟨kx, .inl dx, ky, .inl dy,
        hp.lift (fun _ _ h => .left (.inl h)) (fun _ _ h => .right h)⟩
    · exact ⟨hK x (h₂.left h), .inr (h₂.left h), hK y (h₂.right h), .inr (h₂.right h),
        .left (.inr h)⟩

/-- **A component apart from the rest keeps a forest**: its blocks add isolated vertices to
`H(Q₁, Y)`. -/
theorem forest_union_apart {N : Nat} {Q₁ Q₂ Y : Part} (h₂ : IsPart Q₂) (h₁₂ : DomApart Q₁ Q₂)
    (h₂Y : DomApart Q₂ Y) (hf : Forest N Q₁ Y) : Forest N (union Q₁ Q₂) Y := by
  refine DependencyAcyclic.of_sameRefs (fun a b v w ha hb hd => ?_) hf
  obtain ⟨ℓ, hq, hy, hN, H⟩ := pc_dual_lt ha hb hd
  have hq₁ : Q₁ ℓ ℓ := hq.resolve_right fun h => h₂Y ℓ h hy
  have e : bix (union Q₁ Q₂) ℓ = bix Q₁ ℓ := bix_congr fun _ =>
    ⟨fun h => h.resolve_right fun h' => h₁₂ ℓ hq₁ (h₂.right h'), Or.inl⟩
  rcases H with ⟨rfl, rfl, -, -⟩ | ⟨rfl, rfl, -, -⟩
  · rw [e]; exact ⟨_, _, pc_left hq₁ hN, pc_right hy hN, dual_site' ℓ⟩
  · rw [e]; exact ⟨_, _, pc_right hy hN, pc_left hq₁ hN, (dual_site' ℓ).symm⟩

/-- **A component inside `K` keeps the blocks non-empty.** -/
theorem noEmpty_union_apart {Q₁ Q₂ Y : Part} {K : StableSite → Prop} (hne : NoEmpty Q₁ Y K)
    (hK : ∀ ℓ, Q₂ ℓ ℓ → K ℓ) : NoEmpty (union Q₁ Q₂) Y K := by
  intro z hz
  rcases hz with (hz | hz) | hz
  · obtain ⟨x, kx, qx, hp⟩ := hne z (.inl hz)
    exact ⟨x, kx, .inl qx, hp.lift (fun _ _ h => .left (.inl h)) (fun _ _ h => .right h)⟩
  · exact ⟨z, hK z hz, .inr hz, .left (.inr hz)⟩
  · obtain ⟨x, kx, qx, hp⟩ := hne z (.inr hz)
    exact ⟨x, kx, .inl qx, hp.lift (fun _ _ h => .left (.inl h)) (fun _ _ h => .right h)⟩

/-- **The contraction sees `K` only on `Q`'s domain.** -/
theorem comp_congr {Q Y : Part} {K K' : StableSite → Prop} (h : ∀ ℓ, Q ℓ ℓ → (K ℓ ↔ K' ℓ)) :
    comp Q Y K = comp Q Y K' :=
  funext fun x => funext fun y => propext
    ⟨fun ⟨kx, dx, ky, dy, hp⟩ => ⟨(h x dx).mp kx, dx, (h y dy).mp ky, dy, hp⟩,
      fun ⟨kx, dx, ky, dy, hp⟩ => ⟨(h x dx).mpr kx, dx, (h y dy).mpr ky, dy, hp⟩⟩

/-- **Two partitions whose domains are one site, not both empty, form a tree.** -/
theorem tree_single_site {N : Nat} {P Q : Part} {ℓ₀ : StableSite}
    (hd : ∀ ℓ, Dom P Q ℓ → ℓ = ℓ₀) (hne : Dom P Q ℓ₀) : Tree N P Q := by
  refine ⟨forest_of_subsingleton fun ℓ ℓ' h _ h' _ =>
    (hd ℓ (.inl h)).trans (hd ℓ' (.inl h')).symm, fun x y hx hy => ?_, ⟨ℓ₀, hne⟩⟩
  have ex : x = ℓ₀ := hd x hx
  have ey : y = ℓ₀ := hd y hy
  rw [ex, ey]
  exact BlockPath.refl hne

end Apart

/-! ## C. The axiom partition of a linking -/

section Links

/-- **The axiom partition of a list of links**: one block `{u, v}` for each link `(u, v)`. -/
def linkPart (L : List (SequentVertex × SequentVertex)) : Part :=
  fun x y => ∃ e ∈ L, (x = .address e.1 ∨ x = .address e.2) ∧ (y = .address e.1 ∨ y = .address e.2)

theorem linkPart_append (L L' : List (SequentVertex × SequentVertex)) :
    linkPart (L ++ L') = union (linkPart L) (linkPart L') :=
  funext fun _ => funext fun _ => propext
    ⟨fun ⟨e, he, h⟩ => (List.mem_append.mp he).elim (fun he => .inl ⟨e, he, h⟩)
        (fun he => .inr ⟨e, he, h⟩),
      fun h => h.elim (fun ⟨e, he, h⟩ => ⟨e, List.mem_append_left _ he, h⟩)
        (fun ⟨e, he, h⟩ => ⟨e, List.mem_append_right _ he, h⟩)⟩

theorem linkPart_single {u v : SequentVertex} {x y : StableSite} :
    linkPart [(u, v)] x y ↔
      (x = .address u ∨ x = .address v) ∧ (y = .address u ∨ y = .address v) :=
  ⟨fun ⟨e, he, h⟩ => by rw [List.mem_singleton.mp he] at h; exact h,
    fun h => ⟨(u, v), List.mem_singleton_self _, h⟩⟩

theorem isPart_linkPart_single (u v : SequentVertex) : IsPart (linkPart [(u, v)]) :=
  ⟨fun h => let ⟨h₁, h₂⟩ := linkPart_single.mp h; linkPart_single.mpr ⟨h₂, h₁⟩,
    fun h h' => linkPart_single.mpr ⟨(linkPart_single.mp h).1, (linkPart_single.mp h').2⟩⟩

theorem placedSites_append (Θ Θ' : Placement) (ℓ : StableSite) :
    placedSites (Θ ++ Θ') ℓ ↔ placedSites Θ ℓ ∨ placedSites Θ' ℓ :=
  ⟨fun ⟨c, hc, h⟩ => (List.mem_append.mp hc).elim (fun hc => .inl ⟨c, hc, h⟩)
      (fun hc => .inr ⟨c, hc, h⟩),
    fun h => h.elim (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_left _ hc, h⟩)
      (fun ⟨c, hc, h⟩ => ⟨c, List.mem_append_right _ hc, h⟩)⟩

theorem placedSites_children (A B C : Formula) (w : SequentVertex) (Θ : Placement)
    (hC : C = .par A B ∨ C = .tensor A B) (ℓ : StableSite) :
    placedSites ((A, child w .left) :: (B, child w .right) :: Θ) ℓ ↔
      placedSites ((C, w) :: Θ) ℓ := by
  rw [placedSites_cons, placedSites_cons, placedSites_cons]
  rcases hC with rfl | rfl
  · exact or_assoc.symm
  · exact or_assoc.symm

theorem placedSites_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') (ℓ : StableSite) :
    placedSites Θ ℓ ↔ placedSites Θ' ℓ :=
  ⟨placedSites_mono (fun _ hc => p.mem_iff.mp hc) ℓ,
    placedSites_mono (fun _ hc => p.mem_iff.mpr hc) ℓ⟩

/-- **The sites of the two premises of a `⊗` are apart**, for a placement at apart addresses. -/
theorem tensor_sites_apart {A B C : Formula} {w : SequentVertex} {Θ : Placement}
    (h : PlacedApart ((C, w) :: Θ)) (n : Nat) :
    Apart (placedSites ((A, child w .left) :: Θ.take n))
      (placedSites ((B, child w .right) :: Θ.drop n)) := by
  have hT : PlacedApart (Θ.take n ++ Θ.drop n) := by rw [List.take_append_drop]; exact h.tail
  intro ℓ h₁ h₂
  rw [placedSites_cons] at h₁ h₂
  rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
  · exact formulaSites_apart A B w ℓ h₁ h₂
  · exact formulaSites_apart_placed (fun d hd ℓ' b₁ b₂ =>
      h.head d (List.mem_of_mem_drop hd) ℓ' (below_of_child b₁) b₂) ℓ h₁ h₂
  · exact formulaSites_apart_placed (fun d hd ℓ' b₁ b₂ =>
      h.head d (List.mem_of_mem_take hd) ℓ' (below_of_child b₁) b₂) ℓ h₂ h₁
  · exact placedSites_apart (List.pairwise_append.mp hT).2.2 ℓ h₁ h₂

/-- **The domain of the axiom partition is the placement's sites**: every leaf is the end of a
link. -/
theorem linkPart_dom : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → ∀ ℓ, linkPart (d.links Θ) ℓ ℓ ↔ placedSites Θ ℓ
  | _, .ax i, Θ, hΘ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], hΘ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        intro ℓ
        show linkPart [(u, v)] ℓ ℓ ↔ _
        rw [linkPart_single, placedSites_cons, placedSites_cons]
        constructor
        · rintro ⟨h | h, -⟩
          · exact .inl h
          · exact .inr (.inl h)
        · rintro (h | h | ⟨c, hc, -⟩)
          · exact ⟨.inl h, .inl h⟩
          · exact ⟨.inr h, .inr h⟩
          · cases hc
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro ℓ
        exact (linkPart_dom d ((A, child w .left) :: (B, child w .right) :: Θ)
          (by simp [hΘ]) ℓ).trans (placedSites_children A B _ w Θ (.inl rfl) ℓ)
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro ℓ
        show linkPart (d₁.links _ ++ d₂.links _) ℓ ℓ ↔ _
        rw [linkPart_append]
        have ih₁ := linkPart_dom d₁ ((A, child w .left) :: Θ.take Γ.length)
          (by simp only [List.map_cons, map_fst_take hΘ]) ℓ
        have ih₂ := linkPart_dom d₂ ((B, child w .right) :: Θ.drop Γ.length)
          (by simp only [List.map_cons, map_fst_drop hΘ]) ℓ
        show linkPart _ ℓ ℓ ∨ linkPart _ ℓ ℓ ↔ _
        rw [ih₁, ih₂, ← placedSites_children A B (.tensor A B) w Θ (.inr rfl) ℓ,
          placedSites_cons, placedSites_cons, placedSites_cons, placedSites_cons]
        have e := placedSites_append (Θ.take Γ.length) (Θ.drop Γ.length) ℓ
        rw [List.take_append_drop] at e
        show (_ ∨ _) ∨ (_ ∨ _) ↔ _ ∨ _ ∨ placedSites Θ ℓ
        rw [e]
        constructor
        · rintro ((h | h) | (h | h))
          · exact .inl h
          · exact .inr (.inr (.inl h))
          · exact .inr (.inl h)
          · exact .inr (.inr (.inr h))
        · rintro (h | h | h | h)
          · exact .inl (.inl h)
          · exact .inr (.inl h)
          · exact .inl (.inr h)
          · exact .inr (.inr h)
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ => by
      intro ℓ
      show linkPart (d₁.links _ ++ d₂.links _) ℓ ℓ ↔ _
      rw [linkPart_append]
      show linkPart _ ℓ ℓ ∨ linkPart _ ℓ ℓ ↔ _
      rw [linkPart_dom d₁ _ (map_fst_take hΘ) ℓ, linkPart_dom d₂ _ (map_fst_drop hΘ) ℓ,
        ← placedSites_append, List.take_append_drop]
  | _, .exch Γ d, Θ, hΘ => fun ℓ =>
      (linkPart_dom d _ (by rw [map_swapAt, hΘ, swapAt_append]) ℓ).trans
        (placedSites_perm (swapAt_perm Γ.length Θ) ℓ)

/-- **The axiom partition is a partition**, at a placement at apart addresses: the premises of a
`⊗` or a MIX have apart sites. -/
theorem linkPart_isPart : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → PlacedApart Θ → IsPart (linkPart (d.links Θ))
  | _, .ax i, Θ, hΘ, _ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], _ => exact isPart_linkPart_single u v
  | _, .par (A := A) (B := B) d, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        exact linkPart_isPart d ((A, child w .left) :: (B, child w .right) :: Θ) (by simp [hΘ])
          h.children
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have hΘ₁ : ((A, child w .left) :: Θ.take Γ.length).map Prod.fst = A :: Γ := by
          simp only [List.map_cons, map_fst_take hΘ]
        show IsPart (linkPart (d₁.links _ ++ d₂.links _))
        rw [linkPart_append]
        refine isPart_union
          (linkPart_isPart d₁ _ hΘ₁ (h.child .left A (fun _ => List.mem_of_mem_take) (h.tail.take _)))
          (linkPart_isPart d₂ _ (by simp only [List.map_cons, map_fst_drop hΘ])
            (h.child .right B (fun _ => List.mem_of_mem_drop) (h.tail.drop _))) fun ℓ h₁ h₂ => ?_
        exact tensor_sites_apart h Γ.length ℓ ((linkPart_dom d₁ _ hΘ₁ ℓ).mp h₁)
          ((linkPart_dom d₂ _ (by simp only [List.map_cons, map_fst_drop hΘ]) ℓ).mp h₂)
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ, h => by
      have hT : PlacedApart (Θ.take Γ.length ++ Θ.drop Γ.length) := by
        rw [List.take_append_drop]; exact h
      show IsPart (linkPart (d₁.links _ ++ d₂.links _))
      rw [linkPart_append]
      refine isPart_union (linkPart_isPart d₁ _ (map_fst_take hΘ) (h.take _))
        (linkPart_isPart d₂ _ (map_fst_drop hΘ) (h.drop _)) fun ℓ h₁ h₂ => ?_
      exact placedSites_apart (List.pairwise_append.mp hT).2.2 ℓ
        ((linkPart_dom d₁ _ (map_fst_take hΘ) ℓ).mp h₁)
        ((linkPart_dom d₂ _ (map_fst_drop hΘ) ℓ).mp h₂)
  | _, .exch Γ d, Θ, hΘ, h =>
      linkPart_isPart d _ (by rw [map_swapAt, hΘ, swapAt_append]) (h.perm (swapAt_perm Γ.length Θ))

end Links

/-! ## D. The test partitions of a placement -/

section Families

/-- **The test partitions of a placement**: the unions `⋃ᵢ Pᵢ` of a partition `Pᵢ` of each
formula's sites, orthogonal to the formula's witness partitions (`Pᵢ ∈ W(Cᵢ)^⊥`), ending with the
empty partition. -/
def TestFamily (N : Nat) : Placement → Part → Prop
  | [], P => P = empty
  | (C, w) :: Θ, P => ∃ P₁ P₂, IsPart P₁ ∧ (∀ ℓ, P₁ ℓ ℓ → formulaSites C w ℓ) ∧
      Orth N (Wit C w) P₁ ∧ TestFamily N Θ P₂ ∧ P = union P₁ P₂

/-- **A test partition of a placement is a partition of its sites.** -/
theorem testFamily_basic {N : Nat} : ∀ {Θ : Placement} {P : Part}, TestFamily N Θ P →
    PlacedApart Θ → IsPart P ∧ ∀ ℓ, P ℓ ℓ → placedSites Θ ℓ
  | [], _, h, _ => by subst h; exact ⟨isPart_empty, fun _ h => h.elim⟩
  | (C, w) :: Θ, _, ⟨P₁, P₂, p₁, d₁, _, h₂, e⟩, hΘ => by
      subst e
      obtain ⟨p₂, d₂⟩ := testFamily_basic h₂ hΘ.tail
      refine ⟨isPart_union p₁ p₂ fun ℓ h h' =>
          formulaSites_apart_placed hΘ.head ℓ (d₁ ℓ h) (d₂ ℓ h'), fun ℓ h => ?_⟩
      rw [placedSites_cons]
      exact h.elim (fun h => .inl (d₁ ℓ h)) (fun h => .inr (d₂ ℓ h))

/-- **A test partition of `Θ₁ ++ Θ₂` is a union of ones of `Θ₁` and `Θ₂`.** -/
theorem testFamily_append {N : Nat} : ∀ (Θ₁ Θ₂ : Placement) (P : Part),
    TestFamily N (Θ₁ ++ Θ₂) P → ∃ P₁ P₂, TestFamily N Θ₁ P₁ ∧ TestFamily N Θ₂ P₂ ∧ P = union P₁ P₂
  | [], _, P, h => ⟨empty, P, rfl, h, (empty_union P).symm⟩
  | (C, w) :: Θ₁, Θ₂, _, ⟨Q, R, pQ, dQ, oQ, hR, e⟩ => by
      subst e
      obtain ⟨R₁, R₂, h₁, h₂, rfl⟩ := testFamily_append Θ₁ Θ₂ R hR
      exact ⟨union Q R₁, R₂, ⟨Q, R₁, pQ, dQ, oQ, h₁, rfl⟩, h₂, (union_assoc Q R₁ R₂).symm⟩

/-- **Test partitions are invariant under exchange.** -/
theorem testFamily_swapAt {N : Nat} : ∀ (n : Nat) (Θ : Placement) (P : Part),
    TestFamily N Θ P → TestFamily N (swapAt n Θ) P
  | 0, _ :: _ :: _, _, ⟨P₁, _, p₁, d₁, o₁, ⟨P₂, R, p₂, d₂, o₂, hR, rfl⟩, rfl⟩ =>
      ⟨P₂, union P₁ R, p₂, d₂, o₂, ⟨P₁, R, p₁, d₁, o₁, hR, rfl⟩, union_left_comm P₁ P₂ R⟩
  | 0, [], _, h | 0, [_], _, h | _ + 1, [], _, h => h
  | n + 1, _ :: Θ, _, ⟨P₁, R, p₁, d₁, o₁, hR, e⟩ =>
      ⟨P₁, R, p₁, d₁, o₁, testFamily_swapAt n Θ R hR, e⟩

end Families

/-! ## E. The `⅋` split -/

section Par

/-- **Lemma 2, packaged**: a partition of `A ⅋ B`'s sites in `W(A ⅋ B)^⊥` is a union of one of
`A`'s sites in `W(A)^⊥` and one of `B`'s in `W(B)^⊥` (`par_split`, `glue`; the first part of
`thm_par`). -/
theorem par_orth_split {N : Nat} {A B : Formula} {w : SequentVertex}
    (hN : ∀ ℓ, formulaSites (.par A B) w ℓ → ℓ.key < N) {P : Part} (hP : IsPart P)
    (hPd : ∀ ℓ, P ℓ ℓ → formulaSites (.par A B) w ℓ) (hPo : Orth N (Wit (.par A B) w) P) :
    ∃ PA PB, IsPart PA ∧ (∀ ℓ, PA ℓ ℓ → formulaSites A (child w .left) ℓ) ∧
      Orth N (Wit A (child w .left)) PA ∧ IsPart PB ∧
      (∀ ℓ, PB ℓ ℓ → formulaSites B (child w .right) ℓ) ∧ Orth N (Wit B (child w .right)) PB ∧
      P = union PA PB := by
  have hap : ∀ ℓ, formulaSites A (child w .left) ℓ → formulaSites B (child w .right) ℓ → False :=
    formulaSites_apart A B w
  have split : ∀ {x y : StableSite}, P x y →
      (formulaSites A (child w .left) x ∧ formulaSites A (child w .left) y) ∨
        (formulaSites B (child w .right) x ∧ formulaSites B (child w .right) y) := by
    intro x y h
    rcases hPd x (hP.left h) with hx | hx <;> rcases hPd y (hP.right h) with hy | hy
    · exact .inl ⟨hx, hy⟩
    · exact (par_split hN hP hPo h hx hy).elim
    · exact (par_split hN hP hPo (hP.symm h) hy hx).elim
    · exact .inr ⟨hx, hy⟩
  let PA : Part := fun x y => P x y ∧ formulaSites A (child w .left) x
  let PB : Part := fun x y => P x y ∧ formulaSites B (child w .right) x
  have hPAB : P = union PA PB := funext fun x => funext fun y => propext
    ⟨fun h => (split h).elim (fun hh => .inl ⟨h, hh.1⟩) (fun hh => .inr ⟨h, hh.1⟩),
      fun h => h.elim (·.1) (·.1)⟩
  have pA : IsPart PA :=
    ⟨fun ⟨h, hx⟩ => ⟨hP.symm h, ((split h).resolve_right fun hh => hap _ hx hh.1).2⟩,
      fun ⟨h, hx⟩ ⟨h', _⟩ => ⟨hP.trans h h', hx⟩⟩
  have pB : IsPart PB :=
    ⟨fun ⟨h, hx⟩ => ⟨hP.symm h, ((split h).resolve_left fun hh => hap _ hh.1 hx).2⟩,
      fun ⟨h, hx⟩ ⟨h', _⟩ => ⟨hP.trans h h', hx⟩⟩
  have dA : ∀ ℓ, PA ℓ ℓ → formulaSites A (child w .left) ℓ := fun _ h => h.2
  have dB : ∀ ℓ, PB ℓ ℓ → formulaSites B (child w .right) ℓ := fun _ h => h.2
  have glued : ∀ {WA WB : Part}, Wit A (child w .left) WA → Wit B (child w .right) WB →
      ∃ a b, WA a a ∧ WB b b ∧ Tree N (fuse WA WB a b) (union PA PB) ∧
        ∀ ℓ, fuse WA WB a b ℓ ℓ → formulaSites (.par A B) w ℓ := by
    intro WA WB hWA hWB
    obtain ⟨a, ha⟩ := wit_site hWA
    obtain ⟨b, hb⟩ := wit_site hWB
    have hF : Wit (.par A B) w (fuse WA WB a b) := ⟨WA, WB, a, b, hWA, hWB, ha, hb, rfl⟩
    have ht := hPo _ hF
    rw [hPAB] at ht
    exact ⟨a, b, ha, hb, ht, (wit_basic hF).2.1⟩
  have oA : Orth N (Wit A (child w .left)) PA := by
    intro WA hWA
    obtain ⟨WB, hWB⟩ := wit_nonempty B (child w .right)
    obtain ⟨pWA, dWA, -⟩ := wit_basic hWA
    obtain ⟨pWB, dWB, -⟩ := wit_basic hWB
    obtain ⟨a, b, ha, -, ht, hF⟩ := glued hWA hWB
    exact glue (L₁ := formulaSites A (child w .left)) pWA pWB pA pB dWA
      (fun ℓ h h' => hap ℓ h' (dWB ℓ h)) dA (fun ℓ h h' => hap ℓ h' h.2) ha
      (fun ℓ h => h.elim (fun h => hN ℓ (hF ℓ h)) (fun h => hN ℓ (hPd ℓ h.1))) ht
  have oB : Orth N (Wit B (child w .right)) PB := by
    intro WB hWB
    obtain ⟨WA, hWA⟩ := wit_nonempty A (child w .left)
    obtain ⟨pWA, dWA, -⟩ := wit_basic hWA
    obtain ⟨pWB, dWB, -⟩ := wit_basic hWB
    obtain ⟨a, b, -, hb, ht, hF⟩ := glued hWA hWB
    rw [fuse_comm, union_comm] at ht
    rw [fuse_comm] at hF
    exact glue (L₁ := formulaSites B (child w .right)) pWB pWA pB pA dWB
      (fun ℓ h h' => hap ℓ (dWA ℓ h) h') dB (fun ℓ h h' => hap ℓ h.2 h') hb
      (fun ℓ h => h.elim (fun h => hN ℓ (hF ℓ h)) (fun h => hN ℓ (hPd ℓ h.1))) ht
  exact ⟨PA, PB, pA, dA, oA, pB, dB, oB, hPAB⟩

end Par

/-! ## F. The axiom -/

section Axiom

/-- **The axiom case**: the block `{u, v}` and any partitions of the two leaves form a tree.
Lemma 3 (`tree_of_compose`) contracts the leaf `v`: `H({u, v}, P₂)` has at most one link, and what
is left is the one site `u`. -/
theorem ax_tree {N : Nat} {u v : SequentVertex} (huv : StableSite.address u ≠ .address v)
    (hNu : (StableSite.address u).key < N) (hNv : (StableSite.address v).key < N)
    {P₁ P₂ : Part} (h₁ : IsPart P₁) (h₂ : IsPart P₂)
    (d₁ : ∀ ℓ, P₁ ℓ ℓ → ℓ = .address u) (d₂ : ∀ ℓ, P₂ ℓ ℓ → ℓ = .address v) :
    Tree N (linkPart [(u, v)]) (union P₁ P₂) := by
  have hB := isPart_linkPart_single u v
  have dB : ∀ {ℓ : StableSite}, linkPart [(u, v)] ℓ ℓ → ℓ = .address u ∨ ℓ = .address v :=
    fun h => (linkPart_single.mp h).1
  have S : Setting (· = .address u) (linkPart [(u, v)]) P₁ P₂ :=
    ⟨hB, h₁, h₂, d₁, fun ℓ h e => huv (e.symm.trans (d₂ ℓ h))⟩
  have hN : ∀ ℓ, Dom (linkPart [(u, v)]) P₂ ℓ → ℓ.key < N := fun ℓ h => by
    rcases h with h | h
    · rcases dB h with rfl | rfl
      · exact hNu
      · exact hNv
    · rw [d₂ ℓ h]; exact hNv
  refine tree_of_compose S hN ?_ ?_ ?_
  · refine forest_of_subsingleton fun ℓ ℓ' _ h _ h' => ?_
    rw [d₂ ℓ h, d₂ ℓ' h']
  · intro z hz
    have hz' : z = .address u ∨ z = .address v := hz.elim dB fun h => .inr (d₂ z h)
    exact ⟨.address u, rfl, linkPart_single.mpr ⟨.inl rfl, .inl rfl⟩,
      .left (linkPart_single.mpr ⟨.inl rfl, hz'⟩)⟩
  · refine tree_single_site (ℓ₀ := .address u) (fun ℓ h => h.elim (fun h => h.1) (d₁ ℓ)) ?_
    exact .inl (comp_self rfl (linkPart_single.mpr ⟨.inl rfl, .inl rfl⟩))

end Axiom

/-! ## G. The `⊗` step -/

section Tensor

/-- **The `⊗` step.** Let `L₁` be the axiom partition of a premise `⊢ A, Γ₁` (on `A`'s sites and the
context's sites `S₁`), orthogonal to `Q ∪ R₁` for every `Q ∈ W(A)^⊥`, and `L₂` likewise for
`⊢ B, Γ₂` against `R₂`. Then `L₁ ∪ L₂` is orthogonal to `P₀ ∪ R₁ ∪ R₂` for every `P₀ ∈ W(A ⊗ B)^⊥`.
- **Contraction** (lemma 3, `tree_compose`): `M₁ = L₁ ∘ R₁` is orthogonal to every `Q ∈ W(A)^⊥`, and
  `M₂ = L₂ ∘ R₂` to every `Q ∈ W(B)^⊥`;
- **the ⊗-closure**, `thm_par`'s steps (b) and (c) with `M₁`, `M₂` for the induction hypothesis:
  `P₀ ∘ W₂ ∈ W(A)^⊥` for every `W₂ ∈ W(B)`, so `G(P₀, M₁ ∪ W₂)` is a tree; then `P₀ ∘ M₁ ∈ W(B)^⊥`,
  so `G(P₀, M₁ ∪ M₂)` is a tree;
- **restoring the contexts** (lemma 3, `tree_of_compose`): first `R₂` with `K = ¬ S₂`, where
  `(L₁ ∪ L₂) ∘ R₂ = L₁ ∪ M₂`, then `R₁` with `K = ¬ S₁`, where `(L₁ ∪ M₂) ∘ R₁ = M₁ ∪ M₂`. -/
theorem tensor_step {N : Nat} {A B : Formula} {w : SequentVertex} {S₁ S₂ : StableSite → Prop}
    {L₁ L₂ R₁ R₂ P₀ : Part}
    (hN : ∀ ℓ, formulaSites A (child w .left) ℓ ∨ formulaSites B (child w .right) ℓ ∨ S₁ ℓ ∨
      S₂ ℓ → ℓ.key < N)
    (hA₁ : Apart (formulaSites A (child w .left)) S₁)
    (hA₂ : Apart (formulaSites A (child w .left)) S₂)
    (hB₁ : Apart (formulaSites B (child w .right)) S₁)
    (hB₂ : Apart (formulaSites B (child w .right)) S₂) (h₁₂ : Apart S₁ S₂)
    (pL₁ : IsPart L₁) (dL₁ : ∀ ℓ, L₁ ℓ ℓ ↔ formulaSites A (child w .left) ℓ ∨ S₁ ℓ)
    (pL₂ : IsPart L₂) (dL₂ : ∀ ℓ, L₂ ℓ ℓ ↔ formulaSites B (child w .right) ℓ ∨ S₂ ℓ)
    (pR₁ : IsPart R₁) (dR₁ : ∀ ℓ, R₁ ℓ ℓ → S₁ ℓ) (pR₂ : IsPart R₂) (dR₂ : ∀ ℓ, R₂ ℓ ℓ → S₂ ℓ)
    (ih₁ : ∀ Q : Part, IsPart Q → (∀ ℓ, Q ℓ ℓ → formulaSites A (child w .left) ℓ) →
      Orth N (Wit A (child w .left)) Q → Tree N L₁ (union Q R₁))
    (ih₂ : ∀ Q : Part, IsPart Q → (∀ ℓ, Q ℓ ℓ → formulaSites B (child w .right) ℓ) →
      Orth N (Wit B (child w .right)) Q → Tree N L₂ (union Q R₂))
    (pP₀ : IsPart P₀) (dP₀ : ∀ ℓ, P₀ ℓ ℓ → formulaSites (.tensor A B) w ℓ)
    (oP₀ : Orth N (Wit (.tensor A B) w) P₀) :
    Tree N (union L₁ L₂) (union P₀ (union R₁ R₂)) := by
  have hAB : Apart (formulaSites A (child w .left)) (formulaSites B (child w .right)) :=
    formulaSites_apart A B w
  have kA : ∀ ℓ, formulaSites A (child w .left) ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inl h)
  have kB : ∀ ℓ, formulaSites B (child w .right) ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr (.inl h))
  have k₁ : ∀ ℓ, S₁ ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr (.inr (.inl h)))
  have k₂ : ∀ ℓ, S₂ ℓ → ℓ.key < N := fun ℓ h => hN ℓ (.inr (.inr (.inr h)))
  have kP₀ : ∀ ℓ, P₀ ℓ ℓ → ℓ.key < N := fun ℓ h =>
    (dP₀ ℓ h).elim (kA ℓ) (kB ℓ)
  have kL₁ : ∀ ℓ, L₁ ℓ ℓ → ℓ.key < N := fun ℓ h => ((dL₁ ℓ).mp h).elim (kA ℓ) (k₁ ℓ)
  have kL₂ : ∀ ℓ, L₂ ℓ ℓ → ℓ.key < N := fun ℓ h => ((dL₂ ℓ).mp h).elim (kB ℓ) (k₂ ℓ)
  have pM₁ : IsPart (comp L₁ R₁ (formulaSites A (child w .left))) := isPart_comp pL₁ pR₁
  have pM₂ : IsPart (comp L₂ R₂ (formulaSites B (child w .right))) := isPart_comp pL₂ pR₂
  -- contraction: `M₁ ∈ W(A)^⊥⊥`, with `H(L₁, R₁)` a forest with no empty block
  have st₁ : ∀ Q : Part, IsPart Q → (∀ ℓ, Q ℓ ℓ → formulaSites A (child w .left) ℓ) →
      Orth N (Wit A (child w .left)) Q →
      Forest N L₁ R₁ ∧ NoEmpty L₁ R₁ (formulaSites A (child w .left)) ∧
        Tree N (comp L₁ R₁ (formulaSites A (child w .left))) Q := by
    intro Q pQ dQ oQ
    obtain ⟨ℓ, hℓ⟩ := formulaSites_nonempty A (child w .left)
    exact tree_compose ⟨pL₁, pQ, pR₁, dQ, fun ℓ h h' => hA₁ ℓ h' (dR₁ ℓ h)⟩
      (fun ℓ h => h.elim (kL₁ ℓ) fun h => k₁ ℓ (dR₁ ℓ h)) (ih₁ Q pQ dQ oQ)
      ⟨ℓ, .inr ⟨hℓ, (dL₁ ℓ).mpr (.inl hℓ)⟩⟩
  have st₂ : ∀ Q : Part, IsPart Q → (∀ ℓ, Q ℓ ℓ → formulaSites B (child w .right) ℓ) →
      Orth N (Wit B (child w .right)) Q →
      Forest N L₂ R₂ ∧ NoEmpty L₂ R₂ (formulaSites B (child w .right)) ∧
        Tree N (comp L₂ R₂ (formulaSites B (child w .right))) Q := by
    intro Q pQ dQ oQ
    obtain ⟨ℓ, hℓ⟩ := formulaSites_nonempty B (child w .right)
    exact tree_compose ⟨pL₂, pQ, pR₂, dQ, fun ℓ h h' => hB₂ ℓ h' (dR₂ ℓ h)⟩
      (fun ℓ h => h.elim (kL₂ ℓ) fun h => k₂ ℓ (dR₂ ℓ h)) (ih₂ Q pQ dQ oQ)
      ⟨ℓ, .inr ⟨hℓ, (dL₂ ℓ).mpr (.inl hℓ)⟩⟩
  -- the ⊗-closure, step (b): `P₀ ∘ W₂ ∈ W(A)^⊥` for every `W₂ ∈ W(B)`
  have stepB : ∀ W₂ : Part, Wit B (child w .right) W₂ →
      Forest N P₀ W₂ ∧ NoEmpty P₀ W₂ (formulaSites A (child w .left)) ∧
        Orth N (Wit A (child w .left)) (comp P₀ W₂ (formulaSites A (child w .left))) := by
    intro W₂ hW₂
    obtain ⟨pW₂, dW₂, -⟩ := wit_basic hW₂
    have each : ∀ W₁ : Part, Wit A (child w .left) W₁ →
        Forest N P₀ W₂ ∧ NoEmpty P₀ W₂ (formulaSites A (child w .left)) ∧
          Tree N (comp P₀ W₂ (formulaSites A (child w .left))) W₁ := by
      intro W₁ hW₁
      obtain ⟨pW₁, dW₁, -⟩ := wit_basic hW₁
      obtain ⟨ℓ, hℓ⟩ := wit_site hW₁
      exact tree_compose ⟨pP₀, pW₁, pW₂, dW₁, fun ℓ h h' => hAB ℓ h' (dW₂ ℓ h)⟩
        (fun ℓ h => h.elim (kP₀ ℓ) fun h => kB ℓ (dW₂ ℓ h))
        (oP₀ _ ⟨W₁, W₂, hW₁, hW₂, rfl⟩).symm ⟨ℓ, .inl hℓ⟩
    obtain ⟨W₁₀, hW₁₀⟩ := wit_nonempty A (child w .left)
    obtain ⟨hf, hne, -⟩ := each W₁₀ hW₁₀
    exact ⟨hf, hne, fun W₁ hW₁ => (each W₁ hW₁).2.2.symm⟩
  have hb : ∀ W₂ : Part, Wit B (child w .right) W₂ →
      Tree N P₀ (union (comp L₁ R₁ (formulaSites A (child w .left))) W₂) := by
    intro W₂ hW₂
    obtain ⟨pW₂, dW₂, -⟩ := wit_basic hW₂
    obtain ⟨hf, hne, oQ⟩ := stepB W₂ hW₂
    have ht := (st₁ _ (isPart_comp pP₀ pW₂) (fun ℓ h => h.1) oQ).2.2
    exact tree_of_compose ⟨pP₀, pM₁, pW₂, fun ℓ h => h.1, fun ℓ h h' => hAB ℓ h' (dW₂ ℓ h)⟩
      (fun ℓ h => h.elim (kP₀ ℓ) fun h => kB ℓ (dW₂ ℓ h)) hf hne ht.symm
  -- step (c): `P₀ ∘ M₁ ∈ W(B)^⊥`
  have stepC : Forest N P₀ (comp L₁ R₁ (formulaSites A (child w .left))) ∧
      NoEmpty P₀ (comp L₁ R₁ (formulaSites A (child w .left))) (formulaSites B (child w .right)) ∧
      Orth N (Wit B (child w .right))
        (comp P₀ (comp L₁ R₁ (formulaSites A (child w .left))) (formulaSites B (child w .right))) := by
    have each : ∀ W₂ : Part, Wit B (child w .right) W₂ →
        Forest N P₀ (comp L₁ R₁ (formulaSites A (child w .left))) ∧
          NoEmpty P₀ (comp L₁ R₁ (formulaSites A (child w .left))) (formulaSites B (child w .right)) ∧
          Tree N (comp P₀ (comp L₁ R₁ (formulaSites A (child w .left)))
            (formulaSites B (child w .right))) W₂ := by
      intro W₂ hW₂
      obtain ⟨pW₂, dW₂, -⟩ := wit_basic hW₂
      obtain ⟨ℓ, hℓ⟩ := wit_site hW₂
      have ht := hb W₂ hW₂
      rw [union_comm] at ht
      exact tree_compose ⟨pP₀, pW₂, pM₁, dW₂, fun ℓ h h' => hAB ℓ h.1 h'⟩
        (fun ℓ h => h.elim (kP₀ ℓ) fun h => kA ℓ h.1) ht ⟨ℓ, .inl hℓ⟩
    obtain ⟨W₂₀, hW₂₀⟩ := wit_nonempty B (child w .right)
    obtain ⟨hf, hne, -⟩ := each W₂₀ hW₂₀
    exact ⟨hf, hne, fun W₂ hW₂ => (each W₂ hW₂).2.2.symm⟩
  have hc : Tree N P₀ (union (comp L₁ R₁ (formulaSites A (child w .left)))
      (comp L₂ R₂ (formulaSites B (child w .right)))) := by
    obtain ⟨hf, hne, oQ⟩ := stepC
    have ht := (st₂ _ (isPart_comp pP₀ pM₁) (fun ℓ h => h.1) oQ).2.2
    have := tree_of_compose ⟨pP₀, pM₂, pM₁, fun ℓ h => h.1, fun ℓ h h' => hAB ℓ h.1 h'⟩
      (fun ℓ h => h.elim (kP₀ ℓ) fun h => kA ℓ h.1) hf hne ht.symm
    rwa [union_comm] at this
  -- the contexts' forests, from the contraction at one test partition each
  obtain ⟨W₂₀, hW₂₀⟩ := wit_nonempty B (child w .right)
  obtain ⟨f₁, ne₁, -⟩ := st₁ _ (isPart_comp pP₀ (wit_basic hW₂₀).1) (fun ℓ h => h.1)
    (stepB W₂₀ hW₂₀).2.2
  obtain ⟨f₂, ne₂, -⟩ := st₂ _ (isPart_comp pP₀ pM₁) (fun ℓ h => h.1) stepC.2.2
  -- apartness of the pieces
  have aL : DomApart L₂ L₁ := fun ℓ h h' => by
    rcases (dL₂ ℓ).mp h with h | h <;> rcases (dL₁ ℓ).mp h' with h' | h'
    · exact hAB ℓ h' h
    · exact hB₁ ℓ h h'
    · exact hA₂ ℓ h' h
    · exact h₁₂ ℓ h' h
  have aL₁R₂ : DomApart L₁ R₂ := fun ℓ h h' => by
    rcases (dL₁ ℓ).mp h with h | h
    · exact hA₂ ℓ h (dR₂ ℓ h')
    · exact h₁₂ ℓ h (dR₂ ℓ h')
  have aM₂L₁ : DomApart L₁ (comp L₂ R₂ (formulaSites B (child w .right))) := fun ℓ h h' => by
    rcases (dL₁ ℓ).mp h with h | h
    · exact hAB ℓ h h'.1
    · exact hB₁ ℓ h'.1 h
  have aM₂R₁ : DomApart (comp L₂ R₂ (formulaSites B (child w .right))) R₁ := fun ℓ h h' =>
    hB₁ ℓ h.1 (dR₁ ℓ h')
  -- restoring `R₂`: `K = ¬ S₂`, and `(L₁ ∪ L₂) ∘ R₂ = L₁ ∪ M₂`
  have kK₂ : ∀ ℓ, L₁ ℓ ℓ → ¬ S₂ ℓ := fun ℓ h h' => by
    rcases (dL₁ ℓ).mp h with h | h
    · exact hA₂ ℓ h h'
    · exact h₁₂ ℓ h h'
  have cK₂ : ∀ ℓ, L₂ ℓ ℓ → (¬ S₂ ℓ ↔ formulaSites B (child w .right) ℓ) := fun ℓ h => by
    rcases (dL₂ ℓ).mp h with h | h
    · exact ⟨fun _ => h, fun h' h'' => hB₂ ℓ h' h''⟩
    · exact ⟨fun h' => (h' h).elim, fun h' => (hB₂ ℓ h' h).elim⟩
  have eq₂ : comp (union L₁ L₂) R₂ (fun ℓ => ¬ S₂ ℓ) =
      union L₁ (comp L₂ R₂ (formulaSites B (child w .right))) := by
    rw [union_comm L₁ L₂, comp_union_apart pL₂ pL₁ pR₂ aL aL₁R₂ kK₂, comp_congr cK₂, union_comm]
  rw [← union_assoc]
  have S₁' : Setting (fun ℓ => ¬ S₂ ℓ) (union L₁ L₂) (union P₀ R₁) R₂ :=
    ⟨isPart_union pL₁ pL₂ fun ℓ h h' => aL ℓ h' h,
      isPart_union pP₀ pR₁ fun ℓ h h' => (dP₀ ℓ h).elim (fun h => hA₁ ℓ h (dR₁ ℓ h'))
        (fun h => hB₁ ℓ h (dR₁ ℓ h')),
      pR₂, fun ℓ h => h.elim (fun h => (dP₀ ℓ h).elim (hA₂ ℓ) (hB₂ ℓ))
        (fun h h' => h₁₂ ℓ (dR₁ ℓ h) h'),
      fun ℓ h h' => h' (dR₂ ℓ h)⟩
  refine tree_of_compose S₁'
    (fun ℓ h => h.elim (fun h => h.elim (kL₁ ℓ) (kL₂ ℓ)) fun h => k₂ ℓ (dR₂ ℓ h)) ?_ ?_ ?_
  · rw [union_comm]
    exact forest_union_apart pL₁ aL aL₁R₂ f₂
  · rw [union_comm]
    exact noEmpty_union_apart (NoEmpty.mono ne₂ fun ℓ h h' => hB₂ ℓ h h') kK₂
  rw [eq₂]
  -- restoring `R₁`: `K = ¬ S₁`, and `(L₁ ∪ M₂) ∘ R₁ = M₁ ∪ M₂`
  have kK₁ : ∀ ℓ, comp L₂ R₂ (formulaSites B (child w .right)) ℓ ℓ → ¬ S₁ ℓ :=
    fun ℓ h h' => hB₁ ℓ h.1 h'
  have cK₁ : ∀ ℓ, L₁ ℓ ℓ → (¬ S₁ ℓ ↔ formulaSites A (child w .left) ℓ) := fun ℓ h => by
    rcases (dL₁ ℓ).mp h with h | h
    · exact ⟨fun _ => h, fun h' h'' => hA₁ ℓ h' h''⟩
    · exact ⟨fun h' => (h' h).elim, fun h' => (hA₁ ℓ h' h).elim⟩
  have eq₁ : comp (union L₁ (comp L₂ R₂ (formulaSites B (child w .right)))) R₁ (fun ℓ => ¬ S₁ ℓ) =
      union (comp L₁ R₁ (formulaSites A (child w .left)))
        (comp L₂ R₂ (formulaSites B (child w .right))) := by
    rw [comp_union_apart pL₁ pM₂ pR₁ aM₂L₁ aM₂R₁ kK₁, comp_congr cK₁]
  have S₂' : Setting (fun ℓ => ¬ S₁ ℓ) (union L₁ (comp L₂ R₂ (formulaSites B (child w .right))))
      P₀ R₁ :=
    ⟨isPart_union pL₁ pM₂ aM₂L₁, pP₀, pR₁,
      fun ℓ h => (dP₀ ℓ h).elim (hA₁ ℓ) (hB₁ ℓ), fun ℓ h h' => h' (dR₁ ℓ h)⟩
  refine tree_of_compose S₂'
    (fun ℓ h => h.elim (fun h => h.elim (kL₁ ℓ) fun h => kB ℓ h.1) fun h => k₁ ℓ (dR₁ ℓ h))
    (forest_union_apart pM₂ aM₂L₁ aM₂R₁ f₁)
    (noEmpty_union_apart (NoEmpty.mono ne₁ fun ℓ h h' => hA₁ ℓ h h') kK₁) ?_
  rw [eq₁]
  exact hc.symm

end Tensor

/-! ## H. The partition theorem for MIX-free derivations -/

section Theorem

/-- **The partition theorem for MIX-free derivations** (Law P). For a MIX-free cut-free derivation
of `⊢ Γ`, at every placement `Θ` of its conclusions at apart addresses, with `N` bounding the keys
of `Θ`'s sites, the axiom partition of its links is orthogonal to every test partition of `Θ`: the
union of one partition in `W(Cᵢ)^⊥` for each formula `Cᵢ` of `Θ`. By induction on the
derivation. -/
theorem links_tree {N : Nat} : ∀ {Γ : List Formula} (d : Derivation Γ), d.MixFree →
    ∀ (Θ : Placement), Θ.map Prod.fst = Γ → PlacedApart Θ →
      (∀ ℓ, placedSites Θ ℓ → ℓ.key < N) → ∀ P : Part, TestFamily N Θ P →
        Tree N (linkPart (d.links Θ)) P
  | _, .ax i, _, Θ, hΘ, h, hN, P, hP => by
      match Θ, hΘ, h, hN, hP with
      | [(a, u), (b, v)], hΘ, h, hN, hP =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        obtain ⟨P₁, _, p₁, d₁, -, ⟨P₂, _, p₂, d₂, -, rfl, rfl⟩, rfl⟩ := hP
        show Tree N (linkPart [(u, v)]) _
        rw [union_empty]
        have huv : StableSite.address u ≠ .address v := fun e =>
          (List.pairwise_cons.mp h).1 _ List.mem_cons_self _ (below_self u) (e ▸ below_self v)
        exact ax_tree huv (hN _ ⟨_, List.mem_cons_self, rfl⟩)
          (hN _ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩) p₁ p₂ d₁ d₂
  | _, .par (A := A) (B := B) d, hm, Θ, hΘ, h, hN, P, hP => by
      match Θ, hΘ, h, hN, hP with
      | (C, w) :: Θ, hΘ, h, hN, hP =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        obtain ⟨P₀, R, p₀, d₀, o₀, hR, rfl⟩ := hP
        obtain ⟨PA, PB, pA, dA, oA, pB, dB, oB, rfl⟩ :=
          par_orth_split (fun ℓ hℓ => hN ℓ ⟨_, List.mem_cons_self, hℓ⟩) p₀ d₀ o₀
        rw [union_assoc]
        exact links_tree d hm ((A, child w .left) :: (B, child w .right) :: Θ) (by simp [hΘ])
          h.children (fun ℓ hℓ => hN ℓ ((placedSites_children A B _ w Θ (.inl rfl) ℓ).mp hℓ))
          _ ⟨PA, union PB R, pA, dA, oA, ⟨PB, R, pB, dB, oB, hR, rfl⟩, rfl⟩
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d₁ d₂, hm, Θ, hΘ, h, hN, P, hP => by
      match Θ, hΘ, h, hN, hP with
      | (C, w) :: Θ, hΘ, h, hN, hP =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        obtain ⟨P₀, R, p₀, d₀, o₀, hR, rfl⟩ := hP
        have hR' : TestFamily N (Θ.take Γ.length ++ Θ.drop Γ.length) R := by
          rw [List.take_append_drop]; exact hR
        obtain ⟨R₁, R₂, hR₁, hR₂, rfl⟩ := testFamily_append _ _ _ hR'
        have hΘ₁ : ((A, child w .left) :: Θ.take Γ.length).map Prod.fst = A :: Γ := by
          simp only [List.map_cons, map_fst_take hΘ]
        have hΘ₂' : ((B, child w .right) :: Θ.drop Γ.length).map Prod.fst = B :: Δ := by
          simp only [List.map_cons, map_fst_drop hΘ]
        have h₁ : PlacedApart ((A, child w .left) :: Θ.take Γ.length) :=
          h.child .left A (fun _ => List.mem_of_mem_take) (h.tail.take _)
        have h₂ : PlacedApart ((B, child w .right) :: Θ.drop Γ.length) :=
          h.child .right B (fun _ => List.mem_of_mem_drop) (h.tail.drop _)
        have hT : PlacedApart (Θ.take Γ.length ++ Θ.drop Γ.length) := by
          rw [List.take_append_drop]; exact h.tail
        have hS : ∀ ℓ, placedSites Θ ℓ ↔
            placedSites (Θ.take Γ.length) ℓ ∨ placedSites (Θ.drop Γ.length) ℓ := fun ℓ => by
          have e := placedSites_append (Θ.take Γ.length) (Θ.drop Γ.length) ℓ
          rwa [List.take_append_drop] at e
        have kΘ : ∀ ℓ, placedSites ((A, child w .left) :: (B, child w .right) :: Θ) ℓ →
            ℓ.key < N := fun ℓ hℓ =>
          hN ℓ ((placedSites_children A B _ w Θ (.inr rfl) ℓ).mp hℓ)
        obtain ⟨pR₁, dR₁⟩ := testFamily_basic hR₁ (h.tail.take _)
        obtain ⟨pR₂, dR₂⟩ := testFamily_basic hR₂ (h.tail.drop _)
        show Tree N (linkPart (d₁.links _ ++ d₂.links _)) _
        rw [linkPart_append]
        have dL₁ := linkPart_dom d₁ _ hΘ₁
        have dL₂ := linkPart_dom d₂ _ hΘ₂'
        simp only [placedSites_cons] at dL₁ dL₂
        refine tensor_step (S₁ := placedSites (Θ.take Γ.length))
          (S₂ := placedSites (Θ.drop Γ.length)) ?_ ?_ ?_ ?_ ?_ ?_ (linkPart_isPart d₁ _ hΘ₁ h₁) dL₁
          (linkPart_isPart d₂ _ hΘ₂' h₂) dL₂ pR₁ dR₁ pR₂ dR₂
          (fun Q pQ dQ oQ => links_tree d₁ hm.1 _ hΘ₁ h₁ (fun ℓ hℓ => ?_) _
            ⟨Q, R₁, pQ, dQ, oQ, hR₁, rfl⟩)
          (fun Q pQ dQ oQ => links_tree d₂ hm.2 _ hΘ₂' h₂ (fun ℓ hℓ => ?_) _
            ⟨Q, R₂, pQ, dQ, oQ, hR₂, rfl⟩) p₀ d₀ o₀
        · intro ℓ hℓ
          refine kΘ ℓ ?_
          rw [placedSites_cons, placedSites_cons]
          show _ ∨ _ ∨ placedSites Θ ℓ
          rw [hS]
          rcases hℓ with hℓ | hℓ | hℓ | hℓ
          · exact .inl hℓ
          · exact .inr (.inl hℓ)
          · exact .inr (.inr (.inl hℓ))
          · exact .inr (.inr (.inr hℓ))
        · exact fun ℓ x y => formulaSites_apart_placed h₁.head ℓ x y
        · exact fun ℓ x y => tensor_sites_apart (A := A) (B := B) h Γ.length ℓ
            (by rw [placedSites_cons]; exact .inl x) (by rw [placedSites_cons]; exact .inr y)
        · exact fun ℓ x y => tensor_sites_apart (A := A) (B := B) h Γ.length ℓ
            (by rw [placedSites_cons]; exact .inr y) (by rw [placedSites_cons]; exact .inl x)
        · exact fun ℓ x y => formulaSites_apart_placed h₂.head ℓ x y
        · exact fun ℓ x y => tensor_sites_apart (A := A) (B := B) h Γ.length ℓ
            (by rw [placedSites_cons]; exact .inr x) (by rw [placedSites_cons]; exact .inr y)
        · refine kΘ ℓ ?_
          rw [placedSites_cons] at hℓ
          rw [placedSites_cons, placedSites_cons]
          show _ ∨ _ ∨ placedSites Θ ℓ
          rw [hS]
          rcases hℓ with hℓ | hℓ
          · exact .inl hℓ
          · exact .inr (.inr (.inl hℓ))
        · refine kΘ ℓ ?_
          rw [placedSites_cons] at hℓ
          rw [placedSites_cons, placedSites_cons]
          show _ ∨ _ ∨ placedSites Θ ℓ
          rw [hS]
          rcases hℓ with hℓ | hℓ
          · exact .inr (.inl hℓ)
          · exact .inr (.inr (.inr hℓ))
  | _, .mix _ _, hm, _, _, _, _, _, _ => hm.elim
  | _, .exch Γ d, hm, Θ, hΘ, h, hN, P, hP =>
      links_tree d hm (swapAt Γ.length Θ) (by rw [map_swapAt, hΘ, swapAt_append])
        (h.perm (swapAt_perm Γ.length Θ))
        (fun ℓ hℓ => hN ℓ ((placedSites_perm (swapAt_perm Γ.length Θ) ℓ).mp hℓ)) P
        (testFamily_swapAt _ _ _ hP)

/-- **A bound on the keys of a formula's sites.** -/
theorem keys_bounded : ∀ (C : Formula) (w : SequentVertex),
    ∃ N, ∀ ℓ, formulaSites C w ℓ → ℓ.key < N
  | .atom _, w => ⟨(StableSite.address w).key + 1, fun ℓ h => by subst h; omega⟩
  | .negAtom _, w => ⟨(StableSite.address w).key + 1, fun ℓ h => by subst h; omega⟩
  | .tensor a b, w => by
      obtain ⟨N₁, h₁⟩ := keys_bounded a (child w .left)
      obtain ⟨N₂, h₂⟩ := keys_bounded b (child w .right)
      exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
        (fun h => by have := h₂ ℓ h; omega)⟩
  | .par a b, w => by
      obtain ⟨N₁, h₁⟩ := keys_bounded a (child w .left)
      obtain ⟨N₂, h₂⟩ := keys_bounded b (child w .right)
      exact ⟨N₁ + N₂, fun ℓ h => h.elim (fun h => by have := h₁ ℓ h; omega)
        (fun h => by have := h₂ ℓ h; omega)⟩

/-- **A bound on the keys of a placement's sites.** -/
theorem placed_keys_bounded : ∀ Θ : Placement, ∃ N, ∀ ℓ, placedSites Θ ℓ → ℓ.key < N
  | [] => ⟨0, fun _ ⟨_, hc, _⟩ => by cases hc⟩
  | (C, w) :: Θ => by
      obtain ⟨N₁, h₁⟩ := keys_bounded C w
      obtain ⟨N₂, h₂⟩ := placed_keys_bounded Θ
      refine ⟨N₁ + N₂, fun ℓ h => ?_⟩
      rw [placedSites_cons] at h
      exact h.elim (fun h => by have := h₁ ℓ h; omega) (fun h => by have := h₂ ℓ h; omega)

/-- **The partition theorem at the root.** For a MIX-free derivation of `⊢ Γ`, with `N` bounding
the keys of `Γ`'s sites at the root placement, the axiom partition of its linking is orthogonal to
every test partition of the root placement. -/
theorem linking_tree {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) {N : Nat}
    (hN : ∀ ℓ, placedSites (rootPlacement Γ 0) ℓ → ℓ.key < N) {P : Part}
    (hP : TestFamily N (rootPlacement Γ 0) P) : Tree N (linkPart d.linking) P :=
  links_tree d hm _ (map_fst_rootPlacement Γ 0) (rootPlacement_apart Γ 0) hN P hP

end Theorem

end TranscendentalSyntax.MLL.ProbeMLLSequentPartitions
