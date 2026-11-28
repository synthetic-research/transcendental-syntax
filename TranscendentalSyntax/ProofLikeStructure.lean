import TranscendentalSyntax.EtaStructure
import TranscendentalSyntax.LocatedSwitchingBridge
import TranscendentalSyntax.PermutationCount

/-!
# The proof-structure of a linking of the atoms of `⊢ Γ`

The construction for #58's C3 step from a proof-like constellation to a proof-structure (ES2022
Thm 6.11's proof: "placing the axioms on the right places in `ST(⊢ Γ)`"). A reconstruction (#58's
evidence label 6): the structures are ES2022 Def 4.1's, as the library has them
(`ProofStructure`), and the vehicle is #294's stable reading (`ProofStructure.stableVehicle?`). The
results here are about syntax and do not use the semantics; `LocatedProofLikeCompleteness` uses
them in #292's linear base (the counting-classes reading), on the library's ray-injective
execution. ES2022 states no such construction as a result; nothing here is an instance of a
printed one.

**The linking** (`IsLinking Γ L`). A list `L` of pairs of vertices of `Γ`'s syntax trees whose
ends are a permutation of the leaves of `Γ` (`ProofLikeStructure.leafVertices`, the atoms'
vertices `(i, π)`, which are exactly #314's `IsLeaf`s: `ProofLikeStructure.mem_leafVertices_iff`):
each leaf is in one pair, once. Nothing about the atoms the two ends carry.

**The structure** (`structureOf Γ L`). On `|Γ| + 1` positions: those of the syntax trees of `Γ`,
numbered in post-order formula after formula (`ProofLikeStructure.vertexPos`), and one more which
is not live, so that the type of positions is not empty when `Γ` is. Each compound node gives a
link of its connective (#311's `EtaStructure.links`, one formula after the other:
`ProofLikeStructure.seqLinks`), and each pair `(u, v)` of `L` one axiom from `u`'s position to
`v`'s (`ProofLikeStructure.axiomOf`). No cuts.

**Proved, for every linking.**
- It is well formed (`ProofLikeStructure.wellFormed`, Def 4.1's constraints) and cut-free
  (`ProofLikeStructure.cuts_eq`); its conclusions are the roots of `Γ`'s formulas, in order
  (`ProofLikeStructure.conclusions_eq`).
- The address (Def 4.9) of the atom at the leaf `(i, π)` is `π` under the `i`-th conclusion
  (`ProofLikeStructure.address_eq`, `ProofLikeStructure.idxOf_roots`), so its address site is the
  leaf's (`ProofLikeStructure.addressSiteOf_eq`), and the stable vehicle is the list of `L`'s link
  stars `[+s_u(X), +s_v(X)]`, in the order of `L` and of each pair
  (`ProofLikeStructure.stableVehicle_eq`): an equality, not only a presentation.
- **Typing (b), under a hypothesis** (`ProofLikeStructure.wellTyped`,
  `ProofLikeStructure.conclusions_label`): for any `Δ` with the connective skeleton of `Γ`
  (#314's `Formula.skeleton`) such that `L` joins dual atoms of `Δ`
  (`ProofLikeStructure.JoinsDual`), the structure is well typed by `Δ`'s labels
  (`ProofLikeStructure.seqLabel`), with the conclusions `Δ`. With `Δ = Γ` this is the typed
  structure of a linking that matches the atoms of `Γ`.
- **Typing (a), a device** (`ProofLikeStructure.typedSequent`,
  `ProofLikeStructure.wellTyped_typedSequent`): every linking joins dual atoms of
  `typedSequent Γ L`, which is `Γ` with the leaves of the `j`-th pair relabelled `X_j` and `X_j^⊥`
  and has `Γ`'s skeleton (`ProofLikeStructure.skeleton_typedSequent`). This is what #314's
  skeleton bridge needs to name positions. It is not a typing of `Γ`: the conclusions are labelled
  `typedSequent Γ L`, which differs from `Γ` in its atoms whenever `L` does not match them, so a
  linking that is blind to the atoms does not get matching labels for `Γ` (#304).

**Not claimed here.** Correctness and semantics (in `LocatedProofLikeCompleteness`); that the
structure is Figure 24's translation of a sequent proof; other numberings of the positions.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar EtaStructure

namespace ProofLikeStructure

/-! ## The leaves of a sequent, and their positions -/

/-- **The routes of the atom leaves of `A`**, left to right. -/
def routes : Formula → List (List Branch)
  | .atom _ => [[]]
  | .negAtom _ => [[]]
  | .tensor a b => (routes a).map (.left :: ·) ++ (routes b).map (.right :: ·)
  | .par a b => (routes a).map (.left :: ·) ++ (routes b).map (.right :: ·)

/-- **The post-order number of the vertex at the route `π`** of `A` (the root, `|A| − 1`, past a
leaf). -/
def routePos : Formula → List Branch → Nat
  | .tensor a _, .left :: π => routePos a π
  | .tensor a b, .right :: π => a.size + routePos b π
  | .par a _, .left :: π => routePos a π
  | .par a b, .right :: π => a.size + routePos b π
  | A, _ => A.size - 1

/-- **The number of positions of a sequent**: the sum of the sizes of its formulas. -/
def total : List Formula → Nat
  | [] => 0
  | A :: Γ => A.size + total Γ

/-- **The leaves of `⊢ Γ`**, the formulas indexed from `m`: the vertices `(i, π)` of its syntax
trees at the atoms, in order. -/
def leafVertices : List Formula → Nat → List SequentVertex
  | [], _ => []
  | A :: Γ, m => (routes A).map (m, ·) ++ leafVertices Γ (m + 1)

/-- **The position of the vertex `x` of `⊢ Γ`**, the formulas indexed from `m` and numbered from
`o`, each in post-order. -/
def vertexPos : List Formula → Nat → Nat → SequentVertex → Nat
  | [], _, _, _ => 0
  | A :: Γ, m, o, x => if x.1 = m then o + routePos A x.2 else vertexPos Γ (m + 1) (o + A.size) x

/-- **The tensor and par links of `⊢ Γ`**, numbered from `o`: `EtaStructure.links` for each
formula. -/
def seqLinks : List Formula → Nat → List (Bool × Nat × Nat × Nat)
  | [], _ => []
  | A :: Γ, o => links 0 false A o ++ seqLinks Γ (o + A.size)

/-- **The roots of `⊢ Γ`**, numbered from `o`. -/
def roots : List Formula → Nat → List Nat
  | [], _ => []
  | A :: Γ, o => (o + A.size - 1) :: roots Γ (o + A.size)

/-- **The premises' positions below the roots**: `1` on the non-root positions of each formula. -/
def seqInd : List Formula → Nat → Nat → Nat
  | [], _, _ => 0
  | A :: Γ, o, v => ind o (A.size - 1) v + seqInd Γ (o + A.size) v

/-! ## Routes -/

theorem routePos_lt : ∀ (A : Formula) (π : List Branch), π ∈ routes A → routePos A π < A.size
  | .atom _, π, h | .negAtom _, π, h => by
      simp only [routes, List.mem_singleton] at h
      subst h
      simp [routePos, Formula.size]
  | .tensor a b, π, h | .par a b, π, h => by
      simp only [routes, List.mem_append, List.mem_map] at h
      rcases h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · have := routePos_lt a ρ hρ
        simp only [routePos, Formula.size]
        omega
      · have := routePos_lt b ρ hρ
        simp only [routePos, Formula.size]
        omega

/-- **The leaves' positions**, through their routes. -/
theorem leaves_fst : ∀ (A : Formula) (o : Nat),
    (leaves A o).map (fun x => 0 + x.1) = (routes A).map (fun π => o + routePos A π)
  | .atom _, o | .negAtom _, o => by simp [leaves, routes, routePos, Formula.size]
  | .tensor a b, o | .par a b, o => by
      have ha := leaves_fst a o
      have hb := leaves_fst b (o + a.size)
      simp only [leaves, routes, List.map_append, List.map_map] at ha hb ⊢
      have e : ∀ c : Branch, (fun x : Nat × List Branch × Bool => 0 + x.1) ∘ under c =
          fun x => 0 + x.1 := fun _ => rfl
      rw [e, e, ha, hb]
      simp only [Function.comp_def, routePos, List.append_cancel_left_eq]
      exact List.map_congr_left fun _ _ => by omega

/-- **The subformula at a route is at its post-order number.** -/
theorem subAt_routePos : ∀ (A : Formula) (π : List Branch) {C : Formula}, A.at? π = some C →
    subAt A (routePos A π) = C
  | A, [], C, h => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      cases A <;> simp only [routePos] <;> exact subAt_last _
  | .atom _, _ :: _, _, h | .negAtom _, _ :: _, _, h => by cases h
  | .tensor a b, .left :: π, C, h | .par a b, .left :: π, C, h => by
      have hlt := routePos_lt_of_at? a π h
      simp only [routePos, subAt, hlt, ↓reduceIte]
      exact subAt_routePos a π h
  | .tensor a b, .right :: π, C, h | .par a b, .right :: π, C, h => by
      have hlt := routePos_lt_of_at? b π h
      simp only [routePos, subAt, show ¬ a.size + routePos b π < a.size by omega,
        show a.size + routePos b π < a.size + b.size by omega, ↓reduceIte,
        Nat.add_sub_cancel_left]
      exact subAt_routePos b π h
where
  routePos_lt_of_at? : ∀ (A : Formula) (π : List Branch) {C : Formula}, A.at? π = some C →
      routePos A π < A.size
    | A, [], _, _ => by have := size_pos A; cases A <;> simp only [routePos] <;> omega
    | .atom _, _ :: _, _, h | .negAtom _, _ :: _, _, h => by cases h
    | .tensor a b, .left :: π, _, h | .par a b, .left :: π, _, h => by
        have := routePos_lt_of_at? a π h
        simp only [routePos, Formula.size]
        omega
    | .tensor a b, .right :: π, _, h | .par a b, .right :: π, _, h => by
        have := routePos_lt_of_at? b π h
        simp only [routePos, Formula.size]
        omega

/-- **The routes lead to atoms.** -/
theorem at?_of_mem_routes : ∀ (A : Formula) (π : List Branch), π ∈ routes A →
    ∃ C, A.at? π = some C ∧ C.IsAtomic = true
  | .atom i, π, h => by
      simp only [routes, List.mem_singleton] at h
      subst h
      exact ⟨_, rfl, rfl⟩
  | .negAtom i, π, h => by
      simp only [routes, List.mem_singleton] at h
      subst h
      exact ⟨_, rfl, rfl⟩
  | .tensor a b, π, h | .par a b, π, h => by
      simp only [routes, List.mem_append, List.mem_map] at h
      rcases h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · exact at?_of_mem_routes a ρ hρ
      · exact at?_of_mem_routes b ρ hρ

/-- An alias of the library's canonical form, `PermutationCount.nodup_map_of_injective`. -/
theorem nodup_map_of_inj {α β : Type} {f : α → β} (hf : ∀ a b, f a = f b → a = b) {l : List α}
    (h : l.Nodup) : (l.map f).Nodup :=
  PermutationCount.nodup_map_of_injective hf h

theorem routes_nodup : ∀ A : Formula, (routes A).Nodup
  | .atom _ | .negAtom _ => by simp [routes]
  | .tensor a b | .par a b => by
      simp only [routes]
      refine List.nodup_append.mpr ⟨nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2)
        (routes_nodup a), nodup_map_of_inj (fun _ _ h => (List.cons.inj h).2) (routes_nodup b), ?_⟩
      intro x hx y hy hxy
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hy
      cases hxy

/-! ## Leaves of the sequent -/

theorem fst_of_mem_leafVertices : ∀ (Γ : List Formula) (m : Nat) (x : SequentVertex),
    x ∈ leafVertices Γ m → m ≤ x.1
  | [], _, _, h => by simp [leafVertices] at h
  | A :: Γ, m, x, h => by
      simp only [leafVertices, List.mem_append, List.mem_map] at h
      rcases h with ⟨_, -, rfl⟩ | h
      · exact Nat.le_refl _
      · have := fst_of_mem_leafVertices Γ (m + 1) x h
        omega

theorem leafVertices_nodup : ∀ (Γ : List Formula) (m : Nat), (leafVertices Γ m).Nodup
  | [], _ => List.nodup_nil
  | A :: Γ, m => by
      simp only [leafVertices]
      refine List.nodup_append.mpr ⟨nodup_map_of_inj (fun _ _ h => (Prod.mk.inj h).2)
        (routes_nodup A),
        leafVertices_nodup Γ (m + 1), ?_⟩
      intro x hx y hy hxy
      obtain ⟨_, -, rfl⟩ := List.mem_map.mp hx
      have := fst_of_mem_leafVertices Γ (m + 1) y hy
      rw [← hxy] at this
      exact absurd this (by omega)

/-- **A leaf of `⊢ Γ` is a vertex with an atom.** -/
theorem isLeaf_of_mem_leafVertices : ∀ (Γ : List Formula) (m : Nat) (x : SequentVertex),
    x ∈ leafVertices Γ m → ∃ C, Γ[x.1 - m]? = some C ∧ ∃ D, C.at? x.2 = some D ∧ D.IsAtomic = true
  | [], _, _, h => by simp [leafVertices] at h
  | A :: Γ, m, x, h => by
      simp only [leafVertices, List.mem_append, List.mem_map] at h
      rcases h with ⟨π, hπ, rfl⟩ | h
      · exact ⟨A, by simp, at?_of_mem_routes A π hπ⟩
      · have hm := fst_of_mem_leafVertices Γ (m + 1) x h
        obtain ⟨C, hC, hD⟩ := isLeaf_of_mem_leafVertices Γ (m + 1) x h
        refine ⟨C, ?_, hD⟩
        rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ]
        exact hC

/-- **A leaf's position is below `o + |Γ|`.** -/
theorem vertexPos_lt : ∀ (Γ : List Formula) (m o : Nat) (x : SequentVertex),
    x ∈ leafVertices Γ m → o ≤ vertexPos Γ m o x ∧ vertexPos Γ m o x < o + total Γ
  | [], _, _, _, h => by simp [leafVertices] at h
  | A :: Γ, m, o, x, h => by
      simp only [leafVertices, List.mem_append, List.mem_map] at h
      rcases h with ⟨π, hπ, rfl⟩ | h
      · have := routePos_lt A π hπ
        simp only [vertexPos, ↓reduceIte, total]
        omega
      · have hm := fst_of_mem_leafVertices Γ (m + 1) x h
        have := vertexPos_lt Γ (m + 1) (o + A.size) x h
        simp only [vertexPos, show x.1 ≠ m by omega, ↓reduceIte, total]
        omega

theorem mem_routes_of_at? : ∀ (A : Formula) (π : List Branch) {C : Formula}, A.at? π = some C →
    C.IsAtomic = true → π ∈ routes A
  | A, [], C, h, hC => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      cases A with
      | atom => simp [routes]
      | negAtom => simp [routes]
      | tensor => cases hC
      | par => cases hC
  | .atom _, _ :: _, _, h, _ | .negAtom _, _ :: _, _, h, _ => by cases h
  | .tensor a b, .left :: π, _, h, hC | .par a b, .left :: π, _, h, hC =>
      List.mem_append_left _ (List.mem_map_of_mem (mem_routes_of_at? a π h hC))
  | .tensor a b, .right :: π, _, h, hC | .par a b, .right :: π, _, h, hC =>
      List.mem_append_right _ (List.mem_map_of_mem (mem_routes_of_at? b π h hC))

theorem mem_leafVertices_of : ∀ (Γ : List Formula) (m : Nat) (x : SequentVertex) {B C : Formula},
    m ≤ x.1 → Γ[x.1 - m]? = some B → B.at? x.2 = some C → C.IsAtomic = true →
      x ∈ leafVertices Γ m
  | [], _, _, _, _, _, h, _, _ => by simp at h
  | A :: Γ, m, x, B, C, hm, hB, hx, hC => by
      simp only [leafVertices, List.mem_append, List.mem_map]
      by_cases hk : x.1 = m
      · rw [hk, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        exact .inl ⟨x.2, mem_routes_of_at? _ x.2 hx hC, Prod.ext hk.symm rfl⟩
      · rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ] at hB
        exact .inr (mem_leafVertices_of Γ (m + 1) x (by omega) hB hx hC)

/-- **The leaves listed are exactly #314's leaves** (`IsLeaf`): the vertices of `Γ`'s syntax trees
with an atom. -/
theorem mem_leafVertices_iff {Γ : List Formula} {x : SequentVertex} :
    x ∈ leafVertices Γ 0 ↔ IsLeaf Γ x := by
  constructor
  · intro h
    obtain ⟨B, hB, D, hD, hDa⟩ := isLeaf_of_mem_leafVertices Γ 0 x h
    exact ⟨D, ⟨B, by rwa [Nat.sub_zero] at hB, hD⟩, hDa⟩
  · rintro ⟨C, ⟨B, hB, hx⟩, hC⟩
    exact mem_leafVertices_of Γ 0 x (Nat.zero_le _) (by rwa [Nat.sub_zero]) hx hC

/-! ## Counting -/

/-- **Each position is the target of exactly one link**, leaf of an axiom or conclusion of a
tensor or par link. -/
theorem count_targets_seq (v : Nat) : ∀ (Γ : List Formula) (m o : Nat),
    ((leafVertices Γ m).map (vertexPos Γ m o)).count v + ((seqLinks Γ o).map (·.2.1)).count v =
      ind o (total Γ) v
  | [], _, o => by
      show 0 + 0 = ind o 0 v
      unfold ind
      split <;> omega
  | A :: Γ, m, o => by
      have ih := count_targets_seq v Γ (m + 1) (o + A.size)
      have hA := count_targets 0 false v A o
      have e₁ : ((routes A).map (m, ·)).map (vertexPos (A :: Γ) m o) =
          (leaves A o).map (fun x => 0 + x.1) := by
        rw [leaves_fst, List.map_map]
        simp [Function.comp_def, vertexPos]
      have e₂ : (leafVertices Γ (m + 1)).map (vertexPos (A :: Γ) m o) =
          (leafVertices Γ (m + 1)).map (vertexPos Γ (m + 1) (o + A.size)) := by
        refine List.map_congr_left fun x hx => ?_
        have := fst_of_mem_leafVertices Γ (m + 1) x hx
        simp only [vertexPos, show x.1 ≠ m by omega, ↓reduceIte]
      simp only [leafVertices, seqLinks, List.map_append, List.count_append, e₁, e₂, total]
      rw [Nat.zero_add] at hA
      unfold ind at hA ih ⊢
      split at hA <;> split at ih <;> split <;> omega

/-- **The positions that are premises.** -/
theorem count_premises_seq (v : Nat) : ∀ (Γ : List Formula) (o : Nat),
    ((seqLinks Γ o).flatMap fun l => [l.2.2.1, l.2.2.2]).count v = seqInd Γ o v
  | [], _ => by simp [seqLinks, seqInd]
  | A :: Γ, o => by
      have := count_premises 0 false v A o
      rw [Nat.zero_add] at this
      simp only [seqLinks, seqInd, List.flatMap_append, List.count_append, this,
        count_premises_seq v Γ (o + A.size)]

theorem seqInd_eq_zero : ∀ (Γ : List Formula) (o v : Nat), v < o ∨ o + total Γ ≤ v →
    seqInd Γ o v = 0
  | [], _, _, _ => rfl
  | A :: Γ, o, v, h => by
      have := seqInd_eq_zero Γ (o + A.size) v (by simp only [total] at h; omega)
      simp only [seqInd, this, ind, total] at h ⊢
      split <;> omega

theorem seqInd_le : ∀ (Γ : List Formula) (o v : Nat), seqInd Γ o v ≤ 1
  | [], _, _ => Nat.zero_le _
  | A :: Γ, o, v => by
      simp only [seqInd, ind]
      split
      · rw [seqInd_eq_zero Γ (o + A.size) v (.inl (by omega))]
        omega
      · simpa using seqInd_le Γ (o + A.size) v

theorem roots_bounds : ∀ (Γ : List Formula) (o : Nat), ∀ r ∈ roots Γ o, o ≤ r ∧ r < o + total Γ
  | [], _, _, h => by simp [roots] at h
  | A :: Γ, o, r, h => by
      have := size_pos A
      simp only [roots, List.mem_cons] at h
      rcases h with rfl | h
      · simp only [total]
        omega
      · have := roots_bounds Γ (o + A.size) r h
        simp only [total]
        omega

/-- **The roots are the positions that are the premise of no link**, in order. -/
theorem filter_range' : ∀ (Γ : List Formula) (o : Nat),
    (List.range' o (total Γ)).filter (fun k => seqInd Γ o k == 0) = roots Γ o
  | [], _ => rfl
  | A :: Γ, o => by
      have hA := size_pos A
      have h1 := @List.range'_append o A.size (total Γ) 1
      rw [Nat.one_mul] at h1
      have h2 : List.range' o A.size = List.range' o (A.size - 1) ++ [o + A.size - 1] := by
        have := @List.range'_concat 1 o (A.size - 1)
        rw [show A.size - 1 + 1 = A.size by omega, Nat.one_mul] at this
        rw [this, show o + (A.size - 1) = o + A.size - 1 by omega]
      have e₂ : (List.range' (o + A.size) (total Γ)).filter (fun k => seqInd (A :: Γ) o k == 0) =
          (List.range' (o + A.size) (total Γ)).filter (fun k => seqInd Γ (o + A.size) k == 0) := by
        refine List.filter_congr fun k hk => ?_
        have := List.mem_range'_1.mp hk
        simp only [seqInd, ind, show ¬ (o ≤ k ∧ k < o + (A.size - 1)) by omega, ↓reduceIte,
          Nat.zero_add]
      have e₁ : (List.range' o (A.size - 1)).filter (fun k => seqInd (A :: Γ) o k == 0) = [] :=
        List.filter_eq_nil_iff.mpr fun k hk => by
          have := List.mem_range'_1.mp hk
          simp only [seqInd, ind, show o ≤ k ∧ k < o + (A.size - 1) by omega, and_self,
            ↓reduceIte, beq_iff_eq]
          omega
      have e₃ : seqInd (A :: Γ) o (o + A.size - 1) = 0 := by
        simp only [seqInd, ind, show ¬ (o ≤ o + A.size - 1 ∧ o + A.size - 1 < o + (A.size - 1)) by
          omega, ↓reduceIte, Nat.zero_add]
        exact seqInd_eq_zero Γ _ _ (.inl (by omega))
      simp only [total, roots]
      rw [← h1, h2, List.filter_append, List.filter_append, e₂, filter_range' Γ (o + A.size), e₁,
        List.filter_cons_of_pos (by simp [e₃]), List.filter_nil]
      rfl

theorem seqLinks_bounds : ∀ (Γ : List Formula) (o : Nat), ∀ l ∈ seqLinks Γ o,
    o ≤ l.2.1 ∧ l.2.1 < o + total Γ ∧ o ≤ l.2.2.1 ∧ l.2.2.1 < o + total Γ ∧
      o ≤ l.2.2.2 ∧ l.2.2.2 < o + total Γ
  | [], _, _, h => by simp [seqLinks] at h
  | A :: Γ, o, l, h => by
      simp only [seqLinks, List.mem_append] at h
      rcases h with h | h
      · have := links_bounds 0 false A o l h
        simp only [total]
        omega
      · have := seqLinks_bounds Γ (o + A.size) l h
        simp only [total]
        omega

/-! ## The structure -/

variable (Γ : List Formula)

/-- **The position `k`**, on `|Γ| + 1` positions: the positions of `Γ`'s syntax trees, numbered in
post-order formula after formula, and one more, which is not live, so that the type is never
empty. -/
def pos (k : Nat) : Fin (total Γ + 1) := ⟨k % (total Γ + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- A link as a tensor or par link of the structure. -/
def toLink (l : Bool × Nat × Nat × Nat) : BinaryLink (total Γ + 1) :=
  ⟨pos Γ l.2.1, pos Γ l.2.2.1, pos Γ l.2.2.2⟩

/-- **The axiom of a pair of leaves**: their positions, in the pair's order. -/
def axiomOf (e : SequentVertex × SequentVertex) : Edge (total Γ + 1) :=
  (pos Γ (vertexPos Γ 0 0 e.1), pos Γ (vertexPos Γ 0 0 e.2))

end ProofLikeStructure

open ProofLikeStructure in
/-- **The proof-structure of a linking `L` of the atoms of `⊢ Γ`**: the syntax trees of `Γ`, with
their tensor and par links (`EtaStructure.links` for each formula), and one axiom for each pair of
`L`, joining the two leaves. No cuts. -/
def structureOf (Γ : List Formula) (L : List (SequentVertex × SequentVertex)) :
    ProofStructure (total Γ + 1) where
  live := (List.range' 0 (total Γ)).map (pos Γ)
  axioms := L.map (axiomOf Γ)
  tensors := ((seqLinks Γ 0).filter (·.1)).map (toLink Γ)
  pars := ((seqLinks Γ 0).filter fun l => !l.1).map (toLink Γ)
  cuts := []

/-- **A linking of the atoms of `⊢ Γ`**: pairs of leaves of `Γ`'s syntax trees, each leaf in
exactly one pair, once (the ends of the pairs are a permutation of the leaves). -/
def IsLinking (Γ : List Formula) (L : List (SequentVertex × SequentVertex)) : Prop :=
  (L.flatMap fun e => [e.1, e.2]).Perm (ProofLikeStructure.leafVertices Γ 0)

namespace ProofLikeStructure

variable {Γ} {L : List (SequentVertex × SequentVertex)}

theorem pos_val {k : Nat} (h : k < total Γ + 1) : (pos Γ k).val = k := Nat.mod_eq_of_lt h

theorem pos_eq_iff {k : Nat} {v : Fin (total Γ + 1)} (h : k < total Γ + 1) :
    pos Γ k = v ↔ k = v.val :=
  ⟨fun e => by rw [← e, pos_val h], fun e => Fin.ext (by rw [pos_val h, e])⟩

theorem pos_inj {k k' : Nat} (h : k < total Γ + 1) (h' : k' < total Γ + 1)
    (e : pos Γ k = pos Γ k') : k = k' := by
  rw [pos_eq_iff h, pos_val h'] at e
  exact e

/-- **A count of positions** is the count of their numbers. -/
theorem count_map_pos (v : Fin (total Γ + 1)) : ∀ K : List Nat, (∀ k ∈ K, k < total Γ + 1) →
    (K.map (pos Γ)).count v = K.count v.val
  | [], _ => rfl
  | k :: K, h => by
      have ih := count_map_pos v K fun k hk => h k (List.mem_cons_of_mem _ hk)
      simp only [List.map_cons, List.count_cons, ih, beq_iff_eq,
        pos_eq_iff (h k List.mem_cons_self)]

theorem mem_leafVertices (hL : IsLinking Γ L) {e : SequentVertex × SequentVertex} (he : e ∈ L) :
    e.1 ∈ leafVertices Γ 0 ∧ e.2 ∈ leafVertices Γ 0 :=
  ⟨hL.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp⟩),
    hL.mem_iff.mp (List.mem_flatMap.mpr ⟨e, he, by simp⟩)⟩

theorem vertexPos_lt' {x : SequentVertex} (hx : x ∈ leafVertices Γ 0) :
    vertexPos Γ 0 0 x < total Γ := by
  have := vertexPos_lt Γ 0 0 x hx
  omega

theorem tensors_eq : (structureOf Γ L).tensors = ((seqLinks Γ 0).filter (·.1)).map (toLink Γ) :=
  rfl

theorem pars_eq :
    (structureOf Γ L).pars = ((seqLinks Γ 0).filter fun l => !l.1).map (toLink Γ) := rfl

/-- The links concluding at `v`, tensors and pars together. -/
theorem sum_principalCount (v : Fin (total Γ + 1)) : ∀ K : List (Bool × Nat × Nat × Nat),
    (∀ l ∈ K, l.2.1 < total Γ + 1) →
      (((K.filter (·.1)).map (toLink Γ)).map (ProofStructure.principalCount v)).sum +
          (((K.filter fun l => !l.1).map (toLink Γ)).map (ProofStructure.principalCount v)).sum =
        (K.map (·.2.1)).count v.val
  | [], _ => rfl
  | l :: K, h => by
      have hl := h l List.mem_cons_self
      have ih := sum_principalCount v K fun y hy => h y (List.mem_cons_of_mem l hy)
      have e : ProofStructure.principalCount v (toLink Γ l) = if l.2.1 = v.val then 1 else 0 := by
        simp only [ProofStructure.principalCount, toLink, pos_eq_iff hl]
      cases hb : l.1 <;>
        simp only [List.filter_cons, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, List.map_cons, List.sum_cons, List.count_cons, List.map_map,
          beq_iff_eq, e] at ih ⊢ <;> omega

/-- The links with a premise at `v`, tensors and pars together. -/
theorem sum_premiseCount (v : Fin (total Γ + 1)) : ∀ K : List (Bool × Nat × Nat × Nat),
    (∀ l ∈ K, l.2.2.1 < total Γ + 1 ∧ l.2.2.2 < total Γ + 1) →
      ((((K.filter (·.1)).map (toLink Γ)) ++ ((K.filter fun l => !l.1).map (toLink Γ))).map
          (ProofStructure.premiseCount v)).sum =
        (K.flatMap fun l => [l.2.2.1, l.2.2.2]).count v.val
  | [], _ => rfl
  | l :: K, h => by
      have hl := h l List.mem_cons_self
      have ih := sum_premiseCount v K fun y hy => h y (List.mem_cons_of_mem l hy)
      have e : ProofStructure.premiseCount v (toLink Γ l) =
          (if l.2.2.1 = v.val then 1 else 0) + (if l.2.2.2 = v.val then 1 else 0) := by
        simp only [ProofStructure.premiseCount, toLink, pos_eq_iff hl.1, pos_eq_iff hl.2]
      simp only [List.map_append, List.sum_append] at ih ⊢
      cases hb : l.1 <;>
        simp only [List.filter_cons, hb, Bool.not_false, Bool.not_true, Bool.false_eq_true,
          ite_true, ite_false, List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append,
          List.count_cons, List.count_nil, beq_iff_eq, e] at ih ⊢ <;> omega

/-- **Every position is the target of exactly `ind 0 |Γ|` links.** -/
theorem introCount_eq (hL : IsLinking Γ L) (v : Fin (total Γ + 1)) :
    (structureOf Γ L).introCount v = ind 0 (total Γ) v.val := by
  rw [ProofStructure.introCount_eq_sum, Nat.add_assoc, tensors_eq, pars_eq,
    sum_principalCount v _ fun l hl => by have := seqLinks_bounds Γ 0 l hl; omega,
    ProofStructure.sum_map_endCount]
  have hends : ((L.map (axiomOf Γ)).flatMap fun e => [e.1, e.2]) =
      ((L.flatMap fun e => [e.1, e.2]).map (vertexPos Γ 0 0)).map (pos Γ) := by
    simp [List.flatMap_map, List.map_flatMap, axiomOf]
  show (((L.map (axiomOf Γ)).flatMap fun e => [e.1, e.2])).count v + _ = _
  rw [hends, count_map_pos v _ (fun k hk => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      have := vertexPos_lt' (hL.mem_iff.mp hx)
      omega),
    ((hL.map (vertexPos Γ 0 0)).count_eq v.val), count_targets_seq v.val Γ 0 0]

/-- **Every position is the premise of at most one link, and the roots of none.** -/
theorem useCount_eq (v : Fin (total Γ + 1)) :
    (structureOf Γ L).useCount v = seqInd Γ 0 v.val := by
  rw [ProofStructure.useCount_eq_sum]
  show (((((seqLinks Γ 0).filter (·.1)).map (toLink Γ)) ++
    (((seqLinks Γ 0).filter fun l => !l.1).map (toLink Γ))).map _).sum + ([].map _).sum = _
  rw [sum_premiseCount v _ fun l hl => by have := seqLinks_bounds Γ 0 l hl; omega,
    count_premises_seq]
  rfl

theorem mem_live {k : Nat} (hk : k < total Γ) : pos Γ k ∈ (structureOf Γ L).live :=
  List.mem_map.mpr ⟨k, List.mem_range'_1.mpr ⟨Nat.zero_le _, by omega⟩, rfl⟩

/-- **It is well formed** (ES2022 Def 4.1). -/
theorem wellFormed (hL : IsLinking Γ L) : (structureOf Γ L).WellFormed = true := by
  refine (ProofStructure.wellFormed_iff _).mpr ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr ((List.nodup_range' (step := 1) (by omega)).imp_of_mem
      fun {x y} hx hy hne e => hne ?_)
    exact pos_inj (by have := List.mem_range'_1.mp hx; omega)
      (by have := List.mem_range'_1.mp hy; omega) e
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁, h₂⟩ := mem_leafVertices hL he'
    exact ⟨mem_live (vertexPos_lt' h₁), mem_live (vertexPos_lt' h₂)⟩
  · intro l hl
    rw [tensors_eq, pars_eq, ← List.map_append] at hl
    obtain ⟨l', hl₀, rfl⟩ := List.mem_map.mp hl
    have hl' : l' ∈ seqLinks Γ 0 := by
      rcases List.mem_append.mp hl₀ with h | h <;> exact (List.mem_filter.mp h).1
    have := seqLinks_bounds Γ 0 l' hl'
    exact ⟨mem_live (by omega), mem_live (by omega), mem_live (by omega)⟩
  · intro e h
    cases h
  · intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    have hk' := (List.mem_range'_1.mp hk).2
    refine ⟨?_, ?_⟩
    · rw [introCount_eq hL, pos_val (by omega)]
      unfold ind
      split <;> omega
    · rw [useCount_eq]
      exact seqInd_le Γ 0 _

/-- **It is cut-free.** -/
theorem cuts_eq : (structureOf Γ L).cuts = [] := rfl

/-- **Its conclusions are the roots of the formulas of `Γ`**, in order. -/
theorem conclusions_eq : (structureOf Γ L).conclusions = (roots Γ 0).map (pos Γ) := by
  unfold ProofStructure.conclusions
  show ((List.range' 0 (total Γ)).map (pos Γ)).filter _ = _
  rw [List.filter_map, ← filter_range' Γ 0]
  congr 1
  refine List.filter_congr fun k hk => ?_
  have := (List.mem_range'_1.mp hk).2
  simp only [Function.comp_apply, useCount_eq, pos_val (Γ := Γ) (show k < total Γ + 1 by omega)]

/-! ## The addresses -/

theorem routePos_nil (A : Formula) : routePos A [] = A.size - 1 := by cases A <;> rfl

theorem length_lt_of_mem_routes : ∀ (A : Formula) (π : List Branch), π ∈ routes A →
    π.length < A.size
  | .atom _, π, h | .negAtom _, π, h => by
      simp only [routes, List.mem_singleton] at h
      subst h
      simp [Formula.size]
  | .tensor a b, π, h | .par a b, π, h => by
      simp only [routes, List.mem_append, List.mem_map] at h
      rcases h with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · have := length_lt_of_mem_routes a ρ hρ
        simp only [List.length_cons, Formula.size]
        omega
      · have := length_lt_of_mem_routes b ρ hρ
        simp only [List.length_cons, Formula.size]
        omega

/-- **The root of a leaf's formula lies in its formula's positions.** -/
theorem vertexPos_root_lt : ∀ (Δ : List Formula) (m o : Nat) (x : SequentVertex),
    x ∈ leafVertices Δ m → o ≤ vertexPos Δ m o (x.1, []) ∧ vertexPos Δ m o (x.1, []) < o + total Δ
  | [], _, _, _, h => by simp [leafVertices] at h
  | A :: Δ, m, o, x, h => by
      have := size_pos A
      simp only [leafVertices, List.mem_append, List.mem_map] at h
      rcases h with ⟨π, -, rfl⟩ | h
      · simp only [vertexPos, ↓reduceIte, total, routePos_nil]
        omega
      · have hm := fst_of_mem_leafVertices Δ (m + 1) x h
        have := vertexPos_root_lt Δ (m + 1) (o + A.size) x h
        simp only [vertexPos, show x.1 ≠ m by omega, ↓reduceIte, total]
        omega

section Climb

variable {n : Nat} {p : ProofStructure n}

/-- One step of the climb (`ProofStructure.climb`), through a parent. -/
theorem climb_step {v w : Fin n} {b : Branch} (h : p.parent? v = some (w, b)) (m : Nat)
    (path : List Branch) : p.climb (m + 1) v path = p.climb m w (b :: path) := by
  simp [ProofStructure.climb, h]

/-- The climb stops at a position with no parent. -/
theorem climb_root {v : Fin n} (h : p.parent? v = none) (m : Nat) (path : List Branch) :
    p.climb m v path = some (v, path) := by
  cases m <;> simp [ProofStructure.climb, h]

/-- A position that is the premise of no link has no parent. -/
theorem parent?_root {v : Fin n} (h : p.useCount v = 0) : p.parent? v = none := by
  cases hp : p.parent? v with
  | none => rfl
  | some wb =>
      obtain ⟨w, b⟩ := wb
      obtain ⟨l, hl, -, hb⟩ := ProofStructure.parent?_eq_some hp
      have h1 := ProofStructure.premiseCount_pos (v := v) (l := l)
        (by cases b <;> simp only [BinaryLink.premise] at hb <;> simp [hb])
      have h2 := le_sum_map_of_mem (ProofStructure.premiseCount v) hl
      rw [ProofStructure.useCount_eq_sum] at h
      omega

end Climb

variable (hL : IsLinking Γ L)
include hL

/-- **The climb from a leaf of a formula reaches its root along the leaf's route.** -/
theorem climb_route : ∀ (B : Formula) (o : Nat),
    (∀ l ∈ links 0 false B o, toLink Γ l ∈ (structureOf Γ L).tensors ++ (structureOf Γ L).pars) →
      ∀ π ∈ routes B, ∀ fuel path, π.length ≤ fuel →
        (structureOf Γ L).climb fuel (pos Γ (o + routePos B π)) path =
          (structureOf Γ L).climb (fuel - π.length) (pos Γ (o + B.size - 1)) (π ++ path)
  | .atom _, o, _, π, hπ, fuel, path, _ | .negAtom _, o, _, π, hπ, fuel, path, _ => by
      simp only [routes, List.mem_singleton] at hπ
      subst hπ
      simp [Formula.size, routePos]
  | .tensor a b, o, hK, π, hπ, fuel, path, hf | .par a b, o, hK, π, hπ, fuel, path, hf => by
      have hsa := size_pos a
      have hsb := size_pos b
      have hKa : ∀ l ∈ links 0 false a o, toLink Γ l ∈ (structureOf Γ L).tensors ++
          (structureOf Γ L).pars := fun l hl => hK l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_left _ hl))
      have hKb : ∀ l ∈ links 0 false b (o + a.size), toLink Γ l ∈ (structureOf Γ L).tensors ++
          (structureOf Γ L).pars := fun l hl => hK l (by
            unfold links; exact List.mem_append_left _ (List.mem_append_right _ hl))
      have hn := hK _ (by unfold links; exact List.mem_append_right _ (List.mem_singleton_self _))
      have hpleft := ProofStructure.parent?_premise (wellFormed hL) hn .left
      have hpright := ProofStructure.parent?_premise (wellFormed hL) hn .right
      simp only [node, toLink, BinaryLink.premise, Nat.zero_add] at hpleft hpright
      simp only [routes, List.mem_append, List.mem_map] at hπ
      rcases hπ with ⟨ρ, hρ, rfl⟩ | ⟨ρ, hρ, rfl⟩
      · simp only [List.length_cons, routePos] at hf ⊢
        rw [climb_route a o hKa ρ hρ fuel path (by omega),
          show fuel - ρ.length = (fuel - (ρ.length + 1)) + 1 by omega, climb_step hpleft]
        simp only [Formula.size]
        rw [show o + (a.size + b.size + 1) - 1 = o + a.size + b.size by omega]
        rfl
      · simp only [List.length_cons, routePos] at hf ⊢
        rw [← Nat.add_assoc, climb_route b _ hKb ρ hρ fuel path (by omega),
          show fuel - ρ.length = (fuel - (ρ.length + 1)) + 1 by omega,
          show o + a.size + b.size - 1 = o + a.size + b.size - 1 from rfl, climb_step hpright]
        simp only [Formula.size]
        rw [show o + (a.size + b.size + 1) - 1 = o + a.size + b.size by omega]
        rfl

omit hL in
/-- **The root of each formula is the premise of no link.** -/
theorem useCount_root {r : Nat} (hr : r ∈ roots Γ 0) :
    (structureOf Γ L).useCount (pos Γ r) = 0 := by
  have hb := roots_bounds Γ 0 r hr
  rw [useCount_eq, pos_val (by omega)]
  rw [← filter_range' Γ 0] at hr
  simpa using (List.mem_filter.mp hr).2

/-- **The climb from a leaf of `⊢ Γ` reaches the root of its formula along the leaf's route.** -/
theorem climb_leaf : ∀ (Δ : List Formula) (m o : Nat),
    (∀ l ∈ seqLinks Δ o, toLink Γ l ∈ (structureOf Γ L).tensors ++ (structureOf Γ L).pars) →
      (∀ r ∈ roots Δ o, (structureOf Γ L).useCount (pos Γ r) = 0) → o + total Δ ≤ total Γ →
        ∀ x ∈ leafVertices Δ m,
          (structureOf Γ L).climb (total Γ + 1) (pos Γ (vertexPos Δ m o x)) [] =
            some (pos Γ (vertexPos Δ m o (x.1, [])), x.2)
  | [], _, _, _, _, _, x, h => by simp [leafVertices] at h
  | A :: Δ, m, o, hK, hR, hT, x, hx => by
      simp only [leafVertices, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨π, hπ, rfl⟩ | hx
      · have := length_lt_of_mem_routes A π hπ
        simp only [total] at hT
        simp only [vertexPos, ↓reduceIte, routePos_nil]
        rw [climb_route hL A o (fun l hl => hK l (List.mem_append_left _ hl)) π hπ _ [] (by omega),
          climb_root (parent?_root (hR _ List.mem_cons_self)), List.append_nil,
          show o + (A.size - 1) = o + A.size - 1 by omega]
      · have hm := fst_of_mem_leafVertices Δ (m + 1) x hx
        simp only [vertexPos, show x.1 ≠ m by omega, ↓reduceIte]
        simp only [total] at hT
        exact climb_leaf Δ (m + 1) (o + A.size) (fun l hl => hK l (List.mem_append_right _ hl))
          (fun r hr => hR r (List.mem_cons_of_mem _ hr)) (by omega) x hx

omit hL in
/-- **The links of `Γ` are links of the structure.** -/
theorem toLink_mem {l : Bool × Nat × Nat × Nat} (hl : l ∈ seqLinks Γ 0) :
    toLink Γ l ∈ (structureOf Γ L).tensors ++ (structureOf Γ L).pars := by
  rw [tensors_eq, pars_eq]
  cases ht : l.1
  · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, by simp [ht]⟩))
  · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨hl, ht⟩))

/-- **The address of an atom** (ES2022 Def 4.9) at a leaf `x`: the root of its formula, and its
route. -/
theorem address_eq {x : SequentVertex} (hx : x ∈ leafVertices Γ 0)
    (ha : (structureOf Γ L).IsAtom (pos Γ (vertexPos Γ 0 0 x)) = true) :
    (structureOf Γ L).address? (pos Γ (vertexPos Γ 0 0 x)) =
      some (pos Γ (vertexPos Γ 0 0 (x.1, [])), x.2) := by
  unfold ProofStructure.address?
  rw [ite_eq_left ha]
  exact climb_leaf hL Γ 0 0 (fun l hl => toLink_mem hl) (fun r hr => useCount_root hr)
    (by omega) x hx

omit hL in
/-- **The root of the `i`-th formula is the `i`-th conclusion.** -/
theorem idxOf_roots : ∀ (Δ : List Formula) (m o : Nat), o + total Δ ≤ total Γ →
    ∀ x ∈ leafVertices Δ m,
      ((roots Δ o).map (pos Γ)).idxOf (pos Γ (vertexPos Δ m o (x.1, []))) = x.1 - m
  | [], _, _, _, x, h => by simp [leafVertices] at h
  | A :: Δ, m, o, hT, x, hx => by
      have hA := size_pos A
      simp only [total] at hT
      simp only [roots, List.map_cons, List.idxOf_cons]
      simp only [leafVertices, List.mem_append, List.mem_map] at hx
      rcases hx with ⟨π, -, rfl⟩ | hx
      · simp [vertexPos, routePos_nil, show o + (A.size - 1) = o + A.size - 1 by omega]
      · have hm := fst_of_mem_leafVertices Δ (m + 1) x hx
        have hb := vertexPos_root_lt Δ (m + 1) (o + A.size) x hx
        have hne : (pos Γ (o + A.size - 1) == pos Γ (vertexPos Δ (m + 1) (o + A.size) (x.1, [])))
            = false := by
          rw [beq_eq_false_iff_ne]
          intro e
          have := pos_inj (by omega) (by omega) e
          omega
        simp only [vertexPos, show x.1 ≠ m by omega, ↓reduceIte, hne, Bool.false_eq_true]
        rw [idxOf_roots Δ (m + 1) (o + A.size) (by omega) x hx]
        omega

omit hL in
/-- **The address site of a leaf's atom is the leaf's.** -/
theorem addressSiteOf_eq {x : SequentVertex} (hx : x ∈ leafVertices Γ 0) :
    (structureOf Γ L).addressSiteOf (pos Γ (vertexPos Γ 0 0 (x.1, []))) x.2 = .address x := by
  unfold ProofStructure.addressSiteOf
  rw [conclusions_eq, idxOf_roots Γ 0 0 (by omega) x hx, Nat.sub_zero]

/-- **The stable star of each axiom is its pair's link star** `[+s_u(X), +s_v(X)]`. -/
theorem stableAxiomStar_axiomOf {e : SequentVertex × SequentVertex} (he : e ∈ L) :
    (structureOf Γ L).stableAxiomStar? (axiomOf Γ e) = some (linkStar e.1 e.2) := by
  obtain ⟨h₁, h₂⟩ := mem_leafVertices hL he
  have hat : ∀ v, v = (axiomOf Γ e).1 ∨ v = (axiomOf Γ e).2 → (structureOf Γ L).IsAtom v = true :=
    fun v hv => by
      unfold ProofStructure.IsAtom
      rw [List.any_eq_true]
      exact ⟨axiomOf Γ e, List.mem_map_of_mem he, by rcases hv with rfl | rfl <;> simp⟩
  have a₁ := address_eq hL h₁ (hat _ (.inl rfl))
  have a₂ := address_eq hL h₂ (hat _ (.inr rfl))
  simp only [ProofStructure.stableAxiomStar?, axiomOf] at a₁ a₂ ⊢
  rw [a₁, a₂]
  simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, addressSiteOf_eq h₁,
    addressSiteOf_eq h₂]
  rfl

/-- **The stable vehicle (#294) is the list of the link stars of `L`**, in the order of `L`. -/
theorem stableVehicle_eq : (structureOf Γ L).stableVehicle? =
    some (RawConstellation.ofList (L.map fun e => linkStar e.1 e.2)) := by
  unfold ProofStructure.stableVehicle?
  rw [show (structureOf Γ L).axioms = L.map (axiomOf Γ) from rfl,
    mapM_map_some _ fun e he => stableAxiomStar_axiomOf hL he]
  rfl

omit hL

/-! ## The skeleton fixes the layout -/

theorem size_skeleton : ∀ A : Formula, A.skeleton.size = A.size
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      simp only [Formula.skeleton, Formula.size, size_skeleton a, size_skeleton b]

theorem links_skeleton (s : Nat) (f : Bool) : ∀ (A : Formula) (o : Nat),
    links s f A.skeleton o = links s f A o
  | .atom _, _ | .negAtom _, _ => rfl
  | .tensor a b, o | .par a b, o => by
      simp only [Formula.skeleton, links, node, size_skeleton, links_skeleton s f a,
        links_skeleton s f b]

theorem routes_skeleton : ∀ A : Formula, routes A.skeleton = routes A
  | .atom _ | .negAtom _ => rfl
  | .tensor a b | .par a b => by
      simp only [Formula.skeleton, routes, routes_skeleton a, routes_skeleton b]

theorem routePos_skeleton : ∀ (A : Formula) (π : List Branch), routePos A.skeleton π = routePos A π
  | .atom _, _ | .negAtom _, _ => rfl
  | .tensor a b, [] | .par a b, [] => by simp only [Formula.skeleton, routePos, Formula.size,
      size_skeleton]
  | .tensor a b, .left :: π | .par a b, .left :: π => by
      simp only [Formula.skeleton, routePos, routePos_skeleton a]
  | .tensor a b, .right :: π | .par a b, .right :: π => by
      simp only [Formula.skeleton, routePos, routePos_skeleton b, size_skeleton]

/-- **Two sequents with one skeleton have one layout**: positions, leaves, links and roots. -/
theorem layout_skeleton : ∀ {Γ Δ : List Formula}, Γ.map Formula.skeleton = Δ.map Formula.skeleton →
    total Γ = total Δ ∧ (∀ o, seqLinks Γ o = seqLinks Δ o) ∧
      (∀ m, leafVertices Γ m = leafVertices Δ m) ∧
      (∀ m o, vertexPos Γ m o = vertexPos Δ m o) ∧ ∀ o, roots Γ o = roots Δ o
  | [], [], _ => ⟨rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  | [], _ :: _, h | _ :: _, [], h => by cases h
  | A :: Γ, B :: Δ, h => by
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h₁, h₂⟩ := h
      obtain ⟨t, k, lv, vp, r⟩ := layout_skeleton h₂
      have hs : A.size = B.size := by rw [← size_skeleton A, h₁, size_skeleton]
      refine ⟨by simp only [total, t, hs], fun o => ?_, fun m => ?_, fun m o => ?_, fun o => ?_⟩
      · simp only [seqLinks, k, hs, ← links_skeleton 0 false A, h₁, links_skeleton]
      · simp only [leafVertices, lv, ← routes_skeleton A, h₁, routes_skeleton]
      · funext x
        simp only [vertexPos, vp, hs, ← routePos_skeleton A, h₁, routePos_skeleton]
      · simp only [roots, r, hs]

/-! ## The typing -/

/-- **The subformula at the position `k`** of `⊢ Δ`, numbered from `o`. -/
def subAtSeq : List Formula → Nat → Nat → Formula
  | [], _, _ => .atom 0
  | A :: Δ, o, k => if k < o + A.size then subAt A (k - o) else subAtSeq Δ (o + A.size) k

/-- **The labels of `⊢ Δ`'s layout**: each position by its subformula. -/
def seqLabel (Δ : List Formula) {n : Nat} (v : Fin n) : Formula := subAtSeq Δ 0 v.val

/-- **A linking joins dual atoms of `Δ`**: the first end of each pair is an atom, the second its
negation. -/
def JoinsDual (Δ : List Formula) (L : List (SequentVertex × SequentVertex)) : Prop :=
  ∀ e ∈ L, ∃ C, IsVertex Δ e.1 C ∧ C.IsAtomic = true ∧ IsVertex Δ e.2 C.dual

theorem subAtSeq_vertexPos : ∀ (Δ : List Formula) (m o : Nat) (x : SequentVertex) {B C : Formula},
    m ≤ x.1 → Δ[x.1 - m]? = some B → B.at? x.2 = some C →
      o ≤ vertexPos Δ m o x ∧ subAtSeq Δ o (vertexPos Δ m o x) = C
  | [], _, _, _, _, _, _, h, _ => by simp at h
  | A :: Δ, m, o, x, B, C, hm, hB, hx => by
      by_cases hk : x.1 = m
      · rw [hk, Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hB
        subst hB
        have hlt := subAt_routePos.routePos_lt_of_at? A x.2 hx
        simp only [vertexPos, hk, ↓reduceIte, subAtSeq, show o + routePos A x.2 < o + A.size by
          omega, Nat.add_sub_cancel_left]
        exact ⟨by omega, subAt_routePos A x.2 hx⟩
      · rw [show x.1 - m = (x.1 - (m + 1)) + 1 by omega, List.getElem?_cons_succ] at hB
        have ih := subAtSeq_vertexPos Δ (m + 1) (o + A.size) x (by omega) hB hx
        simp only [vertexPos, hk, ↓reduceIte, subAtSeq, show ¬ vertexPos Δ (m + 1) (o + A.size) x <
          o + A.size by omega]
        exact ⟨by omega, ih.2⟩

theorem subAtSeq_of_le : ∀ (A : Formula) (Δ : List Formula) (o k : Nat), o + A.size ≤ k →
    subAtSeq (A :: Δ) o k = subAtSeq Δ (o + A.size) k := fun A Δ o k h => by
  simp only [subAtSeq, show ¬ k < o + A.size by omega, ↓reduceIte]

/-- **The links of `⊢ Δ` are typed by its labels.** -/
theorem seqLinks_typed : ∀ (Δ : List Formula) (o : Nat), ∀ l ∈ seqLinks Δ o,
    subAtSeq Δ o l.2.1 = connective l.1 (subAtSeq Δ o l.2.2.1) (subAtSeq Δ o l.2.2.2)
  | [], _, _, h => by simp [seqLinks] at h
  | A :: Δ, o, l, h => by
      simp only [seqLinks, List.mem_append] at h
      rcases h with h | h
      · exact links_typed 0 false (subAtSeq (A :: Δ) o) A o (fun k hk => by
          simp only [subAtSeq, Nat.zero_add, show o + k < o + A.size by omega, ↓reduceIte,
            Nat.add_sub_cancel_left, orient]) l h
      · have hb := seqLinks_bounds Δ (o + A.size) l h
        rw [subAtSeq_of_le A Δ o _ hb.1, subAtSeq_of_le A Δ o _ hb.2.2.1,
          subAtSeq_of_le A Δ o _ hb.2.2.2.2.1]
        exact seqLinks_typed Δ (o + A.size) l h

/-- **The roots are labelled by the formulas.** -/
theorem roots_label : ∀ (Δ : List Formula) (o : Nat), (roots Δ o).map (subAtSeq Δ o) = Δ
  | [], _ => rfl
  | A :: Δ, o => by
      have := size_pos A
      simp only [roots, List.map_cons]
      rw [List.map_congr_left fun r hr => subAtSeq_of_le A Δ o r (roots_bounds Δ _ r hr).1,
        roots_label Δ (o + A.size)]
      simp only [subAtSeq, show o + A.size - 1 < o + A.size by omega, ↓reduceIte,
        show o + A.size - 1 - o = A.size - 1 by omega, subAt_last]

variable {Δ : List Formula}

/-- **Its conclusions are labelled `Δ`**, for any `Δ` with the skeleton of `Γ`. -/
theorem conclusions_label (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton) :
    (structureOf Γ L).conclusions.map (seqLabel Δ) = Δ := by
  obtain ⟨t, -, -, -, r⟩ := layout_skeleton hsk
  rw [conclusions_eq, List.map_map]
  have e : (roots Γ 0).map (seqLabel Δ ∘ pos Γ) = (roots Γ 0).map (subAtSeq Δ 0) :=
    List.map_congr_left fun k hk => by
      have := roots_bounds Γ 0 k hk
      simp only [Function.comp_apply, seqLabel, pos_val (Γ := Γ) (show k < total Γ + 1 by omega)]
  rw [e, r, roots_label]

/-- **It is well typed** (`ProofStructure.WellTyped`) by the labels of any `Δ` with the skeleton
of `Γ` whose atoms `L` joins dually: the typing hypothesis. -/
theorem wellTyped (hL : IsLinking Γ L) (hsk : Γ.map Formula.skeleton = Δ.map Formula.skeleton)
    (hd : JoinsDual Δ L) : (structureOf Γ L).WellTyped (seqLabel Δ) = true := by
  obtain ⟨t, k, lv, vp, -⟩ := layout_skeleton hsk
  have hlab : ∀ {x C}, x ∈ leafVertices Γ 0 → IsVertex Δ x C →
      seqLabel Δ (pos Γ (vertexPos Γ 0 0 x)) = C := fun {x C} hx ⟨B, hB, hxB⟩ => by
    have := vertexPos_lt' hx
    simp only [seqLabel, pos_val (Γ := Γ) (show vertexPos Γ 0 0 x < total Γ + 1 by omega)]
    rw [vp]
    exact (subAtSeq_vertexPos Δ 0 0 x (Nat.zero_le _) (by rw [Nat.sub_zero]; exact hB) hxB).2
  have hlink : ∀ l ∈ seqLinks Γ 0, seqLabel Δ (toLink Γ l).principal =
      connective l.1 (seqLabel Δ (toLink Γ l).left) (seqLabel Δ (toLink Γ l).right) := by
    intro l hl
    have hb := seqLinks_bounds Γ 0 l hl
    simp only [toLink, seqLabel, pos_val (Γ := Γ) (show l.2.1 < total Γ + 1 by omega),
      pos_val (Γ := Γ) (show l.2.2.1 < total Γ + 1 by omega),
      pos_val (Γ := Γ) (show l.2.2.2 < total Γ + 1 by omega)]
    rw [k] at hl
    exact seqLinks_typed Δ 0 l hl
  unfold ProofStructure.WellTyped
  simp only [Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, fun e h => by cases h⟩
  · intro e he
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp he
    obtain ⟨h₁, h₂⟩ := mem_leafVertices hL he'
    obtain ⟨C, hC₁, hC, hC₂⟩ := hd e' he'
    simp only [axiomOf, hlab h₁ hC₁, hlab h₂ hC₂, hC, beq_self_eq_true, and_self]
  · intro l hl
    rw [tensors_eq] at hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨hl'', ht⟩ := List.mem_filter.mp hl'
    simp only [hlink l' hl'', ht, connective, beq_self_eq_true]
  · intro l hl
    rw [pars_eq] at hl
    obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
    obtain ⟨hl'', ht⟩ := List.mem_filter.mp hl'
    simp only [Bool.not_eq_eq_eq_not, Bool.not_true] at ht
    simp only [hlink l' hl'', ht, connective, beq_self_eq_true]

/-! ## Typing a linking by relabelling its atoms -/

/-- **`A` at `w` with each leaf `x` relabelled `g x`.** -/
def relabel (g : SequentVertex → Formula) : Formula → SequentVertex → Formula
  | .atom _, w | .negAtom _, w => g w
  | .tensor a b, w => .tensor (relabel g a (child w .left)) (relabel g b (child w .right))
  | .par a b, w => .par (relabel g a (child w .left)) (relabel g b (child w .right))

/-- **`⊢ Γ` with each leaf `x` relabelled `g x`**, the formulas indexed from `m`. -/
def relabelSeq (g : SequentVertex → Formula) : List Formula → Nat → List Formula
  | [], _ => []
  | A :: Γ, m => relabel g A (m, []) :: relabelSeq g Γ (m + 1)

/-- **The atom a linking gives a leaf**: `X_j` at the first end of the `j`-th pair holding it, and
`X_j^⊥` at the second. -/
def linkLabel (L : List (SequentVertex × SequentVertex)) (w : SequentVertex) : Formula :=
  if (L[L.findIdx (fun e => e.1 == w || e.2 == w)]?.map Prod.fst) = some w then
    .atom (L.findIdx fun e => e.1 == w || e.2 == w)
  else .negAtom (L.findIdx fun e => e.1 == w || e.2 == w)

/-- **`⊢ Γ` typed by the linking `L`**: the `j`-th pair of `L` joins `X_j` to `X_j^⊥`. -/
def typedSequent (Γ : List Formula) (L : List (SequentVertex × SequentVertex)) : List Formula :=
  relabelSeq (linkLabel L) Γ 0

theorem skeleton_relabel {g : SequentVertex → Formula} (hg : ∀ w, (g w).IsAtomic = true) :
    ∀ (A : Formula) (w : SequentVertex), (relabel g A w).skeleton = A.skeleton
  | .atom _, w | .negAtom _, w => by
      have := hg w
      simp only [relabel]
      revert this
      cases g w <;> simp [Formula.IsAtomic, Formula.skeleton]
  | .tensor a b, w | .par a b, w => by
      simp only [relabel, Formula.skeleton, skeleton_relabel hg a, skeleton_relabel hg b]

theorem skeleton_relabelSeq {g : SequentVertex → Formula} (hg : ∀ w, (g w).IsAtomic = true) :
    ∀ (Γ : List Formula) (m : Nat),
      (relabelSeq g Γ m).map Formula.skeleton = Γ.map Formula.skeleton
  | [], _ => rfl
  | A :: Γ, m => by
      simp only [relabelSeq, List.map_cons, skeleton_relabel hg, skeleton_relabelSeq hg Γ]

theorem at?_relabel (g : SequentVertex → Formula) : ∀ (A : Formula) (w : SequentVertex)
    (π : List Branch) {C : Formula}, A.at? π = some C → C.IsAtomic = true →
      (relabel g A w).at? π = some (g (w.1, w.2 ++ π))
  | A, w, [], C, h, hC => by
      simp only [Formula.at?_nil, Option.some.injEq] at h
      subst h
      cases A with
      | atom => simp [relabel]
      | negAtom => simp [relabel]
      | tensor => cases hC
      | par => cases hC
  | .atom _, _, _ :: _, _, h, _ | .negAtom _, _, _ :: _, _, h, _ => by cases h
  | .tensor a b, w, .left :: π, C, h, hC | .par a b, w, .left :: π, C, h, hC => by
      simp only [relabel]
      rw [show (Formula.at? _ (.left :: π)) = (relabel g a (child w .left)).at? π from rfl,
        at?_relabel g a _ π h hC]
      simp [child]
  | .tensor a b, w, .right :: π, C, h, hC | .par a b, w, .right :: π, C, h, hC => by
      simp only [relabel]
      rw [show (Formula.at? _ (.right :: π)) = (relabel g b (child w .right)).at? π from rfl,
        at?_relabel g b _ π h hC]
      simp [child]

theorem getElem?_relabelSeq (g : SequentVertex → Formula) : ∀ (Γ : List Formula) (m i : Nat),
    (relabelSeq g Γ m)[i]? = Γ[i]?.map (relabel g · (m + i, []))
  | [], _, _ => rfl
  | A :: Γ, m, 0 => by simp [relabelSeq]
  | A :: Γ, m, i + 1 => by
      simp only [relabelSeq, List.getElem?_cons_succ, getElem?_relabelSeq g Γ (m + 1) i]
      simp [Nat.add_assoc, Nat.add_comm 1 i]

/-- **Each leaf of `⊢ Γ` is labelled `g x` in the relabelled sequent.** -/
theorem isVertex_relabelSeq (g : SequentVertex → Formula) {x : SequentVertex}
    (hx : x ∈ leafVertices Γ 0) : IsVertex (relabelSeq g Γ 0) x (g x) := by
  obtain ⟨B, hB, D, hD, hDa⟩ := isLeaf_of_mem_leafVertices Γ 0 x hx
  rw [Nat.sub_zero] at hB
  refine ⟨relabel g B (x.1, []), by rw [getElem?_relabelSeq, hB, Nat.zero_add]; rfl, ?_⟩
  rw [at?_relabel g B _ x.2 hD hDa, List.nil_append]

theorem mem_ends {L : List (SequentVertex × SequentVertex)} {j : Nat} (hj : j < L.length)
    {w : SequentVertex} (hw : w = L[j].1 ∨ w = L[j].2) : w ∈ L.flatMap fun e => [e.1, e.2] :=
  List.mem_flatMap.mpr ⟨L[j], List.getElem_mem hj, by rcases hw with rfl | rfl <;> simp⟩

/-- **In a list of pairs whose ends are distinct, one end is in one pair only.** -/
theorem ends_unique : ∀ (L : List (SequentVertex × SequentVertex)),
    (L.flatMap fun e => [e.1, e.2]).Nodup → ∀ {w : SequentVertex} (j j' : Nat) (hj : j < L.length)
      (hj' : j' < L.length), (w = L[j].1 ∨ w = L[j].2) → (w = L[j'].1 ∨ w = L[j'].2) → j = j'
  | [], _, _, _, _, hj, _, _, _ => by simp at hj
  | e :: L, hnd, w, j, j', hj, hj', h, h' => by
      simp only [List.flatMap_cons] at hnd
      obtain ⟨-, hnd₂, hdis⟩ := List.nodup_append.mp hnd
      have hhead : ∀ k (hk : k + 1 < (e :: L).length), (w = e.1 ∨ w = e.2) →
          (w = (e :: L)[k + 1].1 ∨ w = (e :: L)[k + 1].2) → False := fun k hk h₀ h₁ => by
        refine hdis w (by rcases h₀ with rfl | rfl <;> simp) w ?_ rfl
        exact mem_ends (L := L) (j := k) (by simp at hk; omega) h₁
      match j, j' with
      | 0, 0 => rfl
      | 0, k + 1 => exact (hhead k hj' h h').elim
      | k + 1, 0 => exact (hhead k hj h' h).elim
      | k + 1, k' + 1 =>
          simp only [List.getElem_cons_succ] at h h'
          exact congrArg (· + 1) (ends_unique L hnd₂ k k' (by simp at hj; omega)
            (by simp at hj'; omega) h h')

theorem findIdx_ends {L : List (SequentVertex × SequentVertex)}
    (hnd : (L.flatMap fun e => [e.1, e.2]).Nodup) {j : Nat} (hj : j < L.length) {w : SequentVertex}
    (hw : w = L[j].1 ∨ w = L[j].2) : L.findIdx (fun e => e.1 == w || e.2 == w) = j := by
  refine (List.findIdx_eq hj).mpr ⟨by rcases hw with rfl | rfl <;> simp, fun j' hj'j => ?_⟩
  cases hq : (L[j'].1 == w || L[j'].2 == w)
  · rfl
  · have : w = L[j'].1 ∨ w = L[j'].2 := by
      simp only [Bool.or_eq_true, beq_iff_eq] at hq
      rcases hq with h | h
      · exact .inl h.symm
      · exact .inr h.symm
    exact absurd (ends_unique L hnd j' j (by omega) hj this hw) (by omega)

theorem ne_of_nodup_ends : ∀ (L : List (SequentVertex × SequentVertex)),
    (L.flatMap fun e => [e.1, e.2]).Nodup → ∀ {e}, e ∈ L → e.1 ≠ e.2
  | [], _, _, h => by cases h
  | e :: L, hnd, e', he' => by
      simp only [List.flatMap_cons] at hnd
      obtain ⟨h₁, h₂, -⟩ := List.nodup_append.mp hnd
      rcases List.mem_cons.mp he' with rfl | h
      · simpa using h₁
      · exact ne_of_nodup_ends L h₂ h

/-- **The typed sequent joins dual atoms**: the `j`-th pair of `L` joins `X_j` to `X_j^⊥`. -/
theorem joinsDual_typedSequent (hL : IsLinking Γ L) : JoinsDual (typedSequent Γ L) L := by
  intro e he
  have hnd : (L.flatMap fun e => [e.1, e.2]).Nodup := hL.nodup_iff.mpr (leafVertices_nodup Γ 0)
  obtain ⟨h₁, h₂⟩ := mem_leafVertices hL he
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hne : L[j].1 ≠ L[j].2 := ne_of_nodup_ends L hnd he
  have l₁ : linkLabel L L[j].1 = .atom j := by
    simp [linkLabel, findIdx_ends hnd hj (.inl rfl), hj]
  have l₂ : linkLabel L L[j].2 = .negAtom j := by
    simp [linkLabel, findIdx_ends hnd hj (.inr rfl), hj, hne]
  refine ⟨.atom j, ?_, rfl, ?_⟩
  · have := isVertex_relabelSeq (linkLabel L) h₁
    rwa [l₁] at this
  · have := isVertex_relabelSeq (linkLabel L) h₂
    rwa [l₂] at this

theorem linkLabel_isAtomic (L : List (SequentVertex × SequentVertex)) (w : SequentVertex) :
    (linkLabel L w).IsAtomic = true := by
  unfold linkLabel
  split <;> rfl

/-- **The typed sequent has the skeleton of `Γ`.** -/
theorem skeleton_typedSequent : (typedSequent Γ L).map Formula.skeleton = Γ.map Formula.skeleton :=
  skeleton_relabelSeq (linkLabel_isAtomic L) Γ 0

/-- **Every linking is well typed by its typed sequent**, with the conclusions `typedSequent Γ L`,
whose skeleton is `Γ`'s. No hypothesis on the atoms of `Γ`. -/
theorem wellTyped_typedSequent (hL : IsLinking Γ L) :
    (structureOf Γ L).WellTyped (seqLabel (typedSequent Γ L)) = true ∧
      (structureOf Γ L).conclusions.map (seqLabel (typedSequent Γ L)) = typedSequent Γ L :=
  ⟨wellTyped hL skeleton_typedSequent.symm (joinsDual_typedSequent hL),
    conclusions_label skeleton_typedSequent.symm⟩

end ProofLikeStructure

end TranscendentalSyntax.MLL
