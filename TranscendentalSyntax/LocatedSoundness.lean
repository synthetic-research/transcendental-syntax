import TranscendentalSyntax.LeafAdequacy
import TranscendentalSyntax.LocatedSwitchingLinearity

/-!
# Soundness for cut-free MLL+MIX derivations, in the located linear semantics

The gate of #58's C3 programme after #319: the vehicle of a cut-free MLL+MIX derivation lies in
the interpretation of its conclusion. A reconstruction (#58's evidence label 6), not ES2022's
semantics: at the stable sites (`stableLocations`, `selectStable`), in #292's linear base
(`linearBase`: finite support, at most one partner for each ray, finitely many correct saturated
classes; the counting-classes reading), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, over #302's located bases (`LocatedBasis`, the adapter read as
relocation).

**The source.** ES2022 Thm 6.7 (rendered page 54): for an MLL+MIX proof-net `⊢ S : Γ` and a basis
`Ω`, `Ex(Φ^ax_S ⊎ Φ^cut_S) ∈ ⟦⊢ Γ⟧_Ω`, proved for cut-free proofs "by induction on the proof-net
structure", with the cases ax, ⊗ (by Lemma 6.4 after a conjugation `μ` that makes the premises'
vehicles distinct), ⅋ ("by definition") and MIX (`A ⊗ B ⊆ A ⅋ B`, whose printed proof uses Lemma
6.6, false as printed, #286). What is proved here is not that theorem: it is unrestricted `⊥^fin`
over Def 6.1's bases, where the printed Def 6.1 has no instance among indexed behaviours (#302),
and its cut case rests on Thm 4.19. Here: cut-free derivations only, typed by `Γ`, over located
bases of the linear base that realise every atomic axiom.

**Derivations** (`Derivation`). The library had no sequent calculus. `Derivation Γ` is a minimal
cut-free MLL+MIX calculus on lists of formulas: the axiom `⊢ Xᵢ, Xᵢ^⊥`; ⅋ on the first two
formulas, `⊢ A, B, Γ` to `⊢ A ⅋ B, Γ`; ⊗ on the first formula of each premise, `⊢ A, Γ` and
`⊢ B, Δ` to `⊢ A ⊗ B, Γ, Δ`; MIX, `⊢ Γ` and `⊢ Δ` to `⊢ Γ, Δ`; and exchange of two adjacent
formulas. Exchange generates every permutation, so the principal positions lose nothing.

**The address scheme: placements, not relocation.** #302's interpretation puts the `k`-th
conclusion at `(k, ε)`, so `⊢ Γ, A, B` has `A` and `B` at two roots while `⊢ Γ, A ⅋ B` has them at
`(k, l)` and `(k, r)`, and ⊗ and MIX shift the indices of a premise's context. Instead of
relocating a premise's vehicle into the conclusion's addresses (the source's conjugation `μ`),
the induction is stated for every *placement*: a list `Θ` of formulas at sequent addresses that
are pairwise apart (`PlacedApart`: no address at or below another), interpreted as the iterated
par of `⟦C⟧` at `w` for `(C, w) ∈ Θ` (`LocatedBasis.placed`). #301's associativity and #299's
commutativity make this independent of bracketing and order (`LocatedBasis.placed_append`,
`LocatedBasis.placed_perm`), and at the roots it is the sequent (`LocatedBasis.sequent_eq_placed`).
The vehicle is computed top-down from a placement of the conclusions (`Derivation.links`):
- the axiom placed at `u`, `v` is the link `(u, v)`, so the star `[+s_u(X), +s_v(X)]`;
- ⅋ and ⊗ place their premises' active formulas `A`, `B` at the principal formula's address `w`
  followed by `l` and by `r` (`child w .left`, `child w .right`), where `⟦A ⅋ B⟧_w` and
  `⟦A ⊗ B⟧_w` read them;
- ⊗ and MIX split the context in order (`take`, `drop`), each premise keeping its formulas'
  addresses; exchange exchanges the placement (`swapAt`).
So each premise is interpreted at the addresses its formulas have in the conclusion, and no
premise vehicle is relocated: the ⅋ case is associativity, an equality of indexed behaviours. The
derivation's linking and vehicle (`Derivation.linking`, `Derivation.vehicle`) are those at the
root placement `(0, ε)`, `(1, ε)`, … (`rootPlacement`), the vehicle being #315's
`linkingVehicle`.

**Soundness** (`LocatedBasis.links_mem`, `LocatedBasis.vehicle_mem`). Over a located basis of the
linear base that realises every atomic axiom (`axiomVehicle ∈ ⟦⊢ Xᵢ, Xᵢ^⊥⟧` for every `i`, #303),
the vehicle of every cut-free MLL+MIX derivation of `⊢ Γ` lies in `⟦⊢ Γ⟧`; at any placement,
its links' vehicle lies in the placement's interpretation. By induction on the derivation:
- **ax**: #306's `linkAdequate_of_root` moves #303's root adequacy to the two placed addresses,
  and #305's `mem_parAt_link_iff` gives the link's membership of `Ω i u ⅋ (Ω i v)^⊥`;
- **⅋**: `⟦A⟧_{w·l} ⅋ (⟦B⟧_{w·r} ⅋ ⟦Θ⟧) = ⟦A ⅋ B⟧_w ⅋ ⟦Θ⟧`, #301's associativity;
- **⊗**: the union of the two vehicles is in the tensor of the premises' interpretations, and
  #305's four-operand law `(P ⅋ P') ⊗ (Q ⅋ Q') ⊆ (P ⊗ Q) ⅋ (P' ⅋ Q')`, Lemma 6.4's shape,
  gives `⟦A ⊗ B⟧_w ⅋ (⟦Θ₁⟧ ⅋ ⟦Θ₂⟧)`; the vehicles are combined up to presentation
  (`linkingVehicle_append`, which behaviours do not see: #311's `EtaStructure.carrier_congr`);
- **MIX**: #299's `tensor_subset_par` for the local par, which needs no Lemma 6.6;
- **exchange**: `placed_perm`.

**Typing and the structure** (`Derivation.isLinking`, `Derivation.joinsDual`,
`Derivation.structure_facts`). The linking is a #315 linking of the leaves of `⊢ Γ` (its ends are
a permutation of `leafVertices Γ 0`, `links_ends`), and it joins dual atoms of `Γ`, the axiom's
`Xᵢ` first (`links_typed`): the typing hypothesis (b) of #315 comes from the derivation. So
`structureOf Γ d.linking` is well formed, cut-free, well typed by `Γ`'s own labels with the
conclusions `Γ`, and its stable vehicle is the derivation's vehicle. That this structure is
ES2022 Figure 24's translation of the derivation is not stated: it is the structure #315 places on
`Γ`'s syntax trees with one axiom per link.

**Corollaries** (`Derivation.correctMIX_iff_orthogonal`, `LocatedBasis.correctMIX_of_derivation`).
Over a basis that also meets #307's atomic test condition (`oneRayBasis` has both, #310), #315's
bridge makes the structure of every derivation `CorrectMIX`, and #319's iff makes its vehicle
orthogonal (`O_L`) to every located switching test: the semantics re-proves the switching
correctness of sequentialisable structures. This is a consistency check of the reconstruction,
not new graph theory: that sequentialisable structures are Danos–Regnier correct is classical,
and #313 proved it independently for the η-expansions only.

**What is not claimed.** Cut (open: #309, #312, #317), soundness for arbitrary correct proof
structures (no sequentialisation is proved), ES2022 Thm 6.7 or Lemma 6.4 as printed, the source's
`⊥^fin`, Def 6.1's bases, the normalising bases, `⊥^1`, `⊥^R`, the units, and MLL without MIX.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar ProofLikeStructure

/-! ## Cut-free MLL+MIX derivations -/

/-- **A cut-free MLL+MIX derivation of `⊢ Γ`.** -/
inductive Derivation : List Formula → Type where
  /-- The axiom `⊢ Xᵢ, Xᵢ^⊥`. -/
  | ax (i : Nat) : Derivation [.atom i, .negAtom i]
  /-- The par rule, on the first two formulas. -/
  | par {A B : Formula} {Γ : List Formula} : Derivation (A :: B :: Γ) → Derivation (.par A B :: Γ)
  /-- The tensor rule, on the first formula of each premise. -/
  | tensor {A B : Formula} {Γ Δ : List Formula} :
      Derivation (A :: Γ) → Derivation (B :: Δ) → Derivation (.tensor A B :: (Γ ++ Δ))
  /-- The MIX rule. -/
  | mix {Γ Δ : List Formula} : Derivation Γ → Derivation Δ → Derivation (Γ ++ Δ)
  /-- Exchange of two adjacent formulas. -/
  | exch (Γ : List Formula) {A B : Formula} {Δ : List Formula} :
      Derivation (Γ ++ A :: B :: Δ) → Derivation (Γ ++ B :: A :: Δ)

/-! ## Exchange of two adjacent entries -/

/-- **The entries at `n` and `n + 1` exchanged** (the list unchanged if it is too short). -/
def swapAt {α : Type} : Nat → List α → List α
  | 0, a :: b :: l => b :: a :: l
  | n + 1, a :: l => a :: swapAt n l
  | _, l => l

theorem swapAt_perm {α : Type} : ∀ (n : Nat) (l : List α), (swapAt n l).Perm l
  | 0, _ :: _ :: _ => .swap _ _ _
  | 0, [] | 0, [_] | _ + 1, [] => .refl _
  | n + 1, _ :: l => (swapAt_perm n l).cons _

theorem map_swapAt {α β : Type} (f : α → β) :
    ∀ (n : Nat) (l : List α), (swapAt n l).map f = swapAt n (l.map f)
  | 0, _ :: _ :: _ | 0, [] | 0, [_] | _ + 1, [] => rfl
  | n + 1, _ :: l => by simp only [swapAt, List.map_cons, map_swapAt f n l]

theorem swapAt_append {α : Type} (a b : α) (Δ : List α) :
    ∀ Γ : List α, swapAt Γ.length (Γ ++ a :: b :: Δ) = Γ ++ b :: a :: Δ
  | [] => rfl
  | _ :: Γ => by simp only [List.length_cons, List.cons_append, swapAt, swapAt_append a b Δ Γ]

/-! ## Placements: formulas at sequent addresses -/

/-- **A placement**: formulas at sequent addresses. -/
abbrev Placement := List (Formula × SequentVertex)

/-- **The addresses of a placement are pairwise apart**: no address is at or below another. -/
def PlacedApart (Θ : Placement) : Prop :=
  Θ.Pairwise fun c d => MLL.Apart (Below c.2) (Below d.2)

theorem PlacedApart.tail {c : Formula × SequentVertex} {Θ : Placement}
    (h : PlacedApart (c :: Θ)) : PlacedApart Θ :=
  (List.pairwise_cons.mp h).2

theorem PlacedApart.head {c : Formula × SequentVertex} {Θ : Placement}
    (h : PlacedApart (c :: Θ)) : ∀ d ∈ Θ, MLL.Apart (Below c.2) (Below d.2) :=
  (List.pairwise_cons.mp h).1

/-- **Each formula of `Γ` at its root `(k, ε)`**, the indices from `k`. -/
def rootPlacement : List Formula → Nat → Placement
  | [], _ => []
  | A :: Γ, k => (A, (k, [])) :: rootPlacement Γ (k + 1)

theorem map_fst_rootPlacement : ∀ (Γ : List Formula) (k : Nat),
    (rootPlacement Γ k).map Prod.fst = Γ
  | [], _ => rfl
  | A :: Γ, k => by simp only [rootPlacement, List.map_cons, map_fst_rootPlacement Γ (k + 1)]

theorem mem_rootPlacement : ∀ (Γ : List Formula) (k : Nat) {c : Formula × SequentVertex},
    c ∈ rootPlacement Γ k → ∃ j, c.2 = (k + j, []) ∧ Γ[j]? = some c.1
  | [], _, _, h => by cases h
  | A :: Γ, k, c, h => by
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨0, rfl, rfl⟩
      · obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ (k + 1) h
        exact ⟨j + 1, by rw [e]; congr 1; omega, hj⟩

theorem rootPlacement_apart : ∀ (Γ : List Formula) (k : Nat), PlacedApart (rootPlacement Γ k)
  | [], _ => List.Pairwise.nil
  | A :: Γ, k => List.pairwise_cons.mpr ⟨fun c hc ℓ h₁ h₂ => by
        obtain ⟨j, e, -⟩ := mem_rootPlacement Γ (k + 1) hc
        rw [e] at h₂
        have := (index_of_below h₁).symm.trans (index_of_below h₂)
        simp at this
        omega,
      rootPlacement_apart Γ (k + 1)⟩

/-! ## The interpretation of a placement -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **The par of formulas at pairwise apart addresses**, with its sites below them. -/
noncomputable def placedBelow : (Θ : Placement) → PlacedApart Θ →
    {X : IndexedBehaviour linearBase // ∀ ℓ, X.sites ℓ → ∃ c ∈ Θ, Below c.2 ℓ}
  | [], _ => ⟨IndexedBehaviour.one baseUniverse_linearBase, fun _ h => h.elim⟩
  | (C, w) :: Θ, h =>
      ⟨(Ω.interp C w).par (placedBelow Θ (List.pairwise_cons.mp h).2).1
          (fun ℓ h₁ h₂ => by
            obtain ⟨c, hc, hb⟩ := (placedBelow Θ (List.pairwise_cons.mp h).2).2 ℓ h₂
            exact (List.pairwise_cons.mp h).1 c hc ℓ (Ω.interp_below C w h₁) hb),
        fun ℓ h' => h'.elim
          (fun h₁ => ⟨(C, w), List.mem_cons_self, Ω.interp_below C w h₁⟩)
          (fun h₂ => by
            obtain ⟨c, hc, hb⟩ := (placedBelow Θ (List.pairwise_cons.mp h).2).2 ℓ h₂
            exact ⟨c, List.mem_cons_of_mem _ hc, hb⟩)⟩

/-- **The interpretation of a placement** `Θ`: the iterated indexed par of `⟦C⟧` at `w`, for
`(C, w)` in `Θ`, right-nested, with #299's empty-site neutral object for `[]`. -/
noncomputable def placed (Θ : Placement) (h : PlacedApart Θ) : IndexedBehaviour linearBase :=
  (Ω.placedBelow Θ h).1

theorem placed_sites {Θ : Placement} (h : PlacedApart Θ) {ℓ : StableSite} (hℓ : (Ω.placed Θ h).sites ℓ) :
    ∃ c ∈ Θ, Below c.2 ℓ :=
  (Ω.placedBelow Θ h).2 ℓ hℓ

theorem placed_congr {Θ Θ' : Placement} (e : Θ = Θ') (h : PlacedApart Θ) (h' : PlacedApart Θ') :
    Ω.placed Θ h = Ω.placed Θ' h' := by
  subst e
  rfl

/-- **Placements at pairwise apart addresses are at apart sites.** -/
theorem placed_apart {Θ Θ' : Placement} (h : PlacedApart Θ) (h' : PlacedApart Θ')
    (hΘ : ∀ c ∈ Θ, ∀ d ∈ Θ', MLL.Apart (Below c.2) (Below d.2)) :
    MLL.Apart (Ω.placed Θ h).sites (Ω.placed Θ' h').sites := fun ℓ h₁ h₂ => by
  obtain ⟨c, hc, b⟩ := Ω.placed_sites h h₁
  obtain ⟨d, hd, b'⟩ := Ω.placed_sites h' h₂
  exact hΘ c hc d hd ℓ b b'

theorem interp_apart_placed {C : Formula} {w : SequentVertex} {Θ : Placement} (h : PlacedApart Θ)
    (hΘ : ∀ d ∈ Θ, MLL.Apart (Below w) (Below d.2)) :
    MLL.Apart (Ω.interp C w).sites (Ω.placed Θ h).sites := fun ℓ h₁ h₂ => by
  obtain ⟨d, hd, b⟩ := Ω.placed_sites h h₂
  exact hΘ d hd ℓ (Ω.interp_below C w h₁) b

theorem placed_cons (C : Formula) (w : SequentVertex) (Θ : Placement) (h : PlacedApart ((C, w) :: Θ)) :
    Ω.placed ((C, w) :: Θ) h =
      (Ω.interp C w).par (Ω.placed Θ (List.pairwise_cons.mp h).2)
        (Ω.interp_apart_placed _ (List.pairwise_cons.mp h).1) :=
  rfl

/-- **The bracketing does not matter**: `Θ ++ Θ'` is the par of `Θ` and `Θ'`, by #301's
associativity. -/
theorem placed_append :
    ∀ (Θ Θ' : Placement) (h : PlacedApart (Θ ++ Θ')) (hΘ : PlacedApart Θ) (hΘ' : PlacedApart Θ'),
      Ω.placed (Θ ++ Θ') h =
        (Ω.placed Θ hΘ).par (Ω.placed Θ' hΘ')
          (Ω.placed_apart hΘ hΘ' (List.pairwise_append.mp h).2.2)
  | [], Θ', _, _, _ => (IndexedBehaviour.one_par baseUniverse_linearBase _).symm
  | (C, w) :: Θ, Θ', h, hΘ, hΘ' => by
      have h' := List.pairwise_cons.mp h
      have hc := List.pairwise_cons.mp hΘ
      show Ω.placed ((C, w) :: (Θ ++ Θ')) h = _
      rw [Ω.placed_cons C w (Θ ++ Θ')]
      exact (IndexedBehaviour.par_congr rfl (placed_append Θ Θ' h'.2 hc.2 hΘ') _ _).trans
        (IndexedBehaviour.par_assoc_linear _ _ _ (Ω.interp_apart_placed hc.2 hc.1)
          (Ω.placed_apart hc.2 hΘ' (List.pairwise_append.mp h'.2).2.2)
          (Ω.interp_apart_placed hΘ' fun d hd => h'.1 d (List.mem_append_right _ hd)))

/-- **Nor does the order**: a permutation of a placement gives the same indexed behaviour. -/
theorem placed_perm {Θ Θ' : Placement} (p : Θ.Perm Θ') :
    ∀ (h : PlacedApart Θ) (h' : PlacedApart Θ'), Ω.placed Θ h = Ω.placed Θ' h' := by
  induction p with
  | nil => intro _ _; rfl
  | cons x _ ih =>
      intro h h'
      obtain ⟨C, w⟩ := x
      rw [placed_cons, placed_cons]
      exact IndexedBehaviour.par_congr rfl (ih _ _) _ _
  | swap x y l =>
      intro h _
      obtain ⟨C, w⟩ := x
      obtain ⟨D, v⟩ := y
      have hD := List.pairwise_cons.mp h
      have hC := List.pairwise_cons.mp hD.2
      exact IndexedBehaviour.par_left_comm_linear (Ω.interp D v) (Ω.interp C w)
        (Ω.placed l hC.2)
        (fun ℓ h₁ h₂ => hD.1 _ List.mem_cons_self ℓ (Ω.interp_below D v h₁)
          (Ω.interp_below C w h₂))
        (Ω.interp_apart_placed hC.2 hC.1)
        (Ω.interp_apart_placed hC.2 fun d hd => hD.1 d (List.mem_cons_of_mem _ hd))
  | trans p₁ _ ih₁ ih₂ =>
      intro h h'
      have hm : _ := (p₁.pairwise_iff (R := fun c d : Formula × SequentVertex =>
        MLL.Apart (Below c.2) (Below d.2)) fun {a b} hab ℓ h₁ h₂ => hab ℓ h₂ h₁).mp h
      exact (ih₁ h hm).trans (ih₂ _ h')

/-- **At the roots it is the sequent**: `Γ` placed at `(k, ε)`, `(k + 1, ε)`, … is #302's
`conclusions` of `Γ` indexed from `k`. -/
theorem placed_rootPlacement : ∀ (Γ : List Formula) (k : Nat) (h : PlacedApart (rootPlacement Γ k)),
    Ω.placed (rootPlacement Γ k) h = Ω.conclusions (indexed Γ k) (nodup_indexed Γ k)
  | [], _, _ => rfl
  | A :: Γ, k, h => by
      exact (Ω.placed_cons A (k, []) _ h).trans
        ((IndexedBehaviour.par_congr rfl (placed_rootPlacement Γ (k + 1) _) _ _).trans
          (Ω.conclusions_cons A k (indexed Γ (k + 1)) (nodup_indexed (A :: Γ) k)).symm)

/-- **`⊢ Γ` is its root placement.** -/
theorem sequent_eq_placed (Γ : List Formula) :
    Ω.sequent Γ = Ω.placed (rootPlacement Γ 0) (rootPlacement_apart Γ 0) :=
  (Ω.placed_rootPlacement Γ 0 _).symm

end LocatedBasis

/-! ## The linking of a derivation -/

namespace Derivation

/-- **The axiom links of a derivation, at a placement of its conclusions**: the axiom
`⊢ Xᵢ, Xᵢ^⊥` placed at `u`, `v` gives the pair `(u, v)`; the par and the tensor place their
premises' active formulas at the principal formula's address followed by `l` and `r`; the tensor
and MIX split the context in order; exchange exchanges the placement.

Meaningful only when `Θ.map Prod.fst = Γ`: on a placement of another shape, the axiom, par and
tensor cases return `[]` rather than reject it, which would silently drop axioms. Every theorem
here carries that hypothesis, and `Derivation.linking` uses the root placement, which has it. -/
def links : {Γ : List Formula} → Derivation Γ → Placement → List (SequentVertex × SequentVertex)
  | _, .ax _, [(_, u), (_, v)] => [(u, v)]
  | _, .ax _, _ => []
  | _, .par (A := A) (B := B) d, (_, w) :: Θ =>
      links d ((A, child w .left) :: (B, child w .right) :: Θ)
  | _, .par _, [] => []
  | _, .tensor (A := A) (B := B) (Γ := Γ) d e, (_, w) :: Θ =>
      links d ((A, child w .left) :: Θ.take Γ.length) ++
        links e ((B, child w .right) :: Θ.drop Γ.length)
  | _, .tensor _ _, [] => []
  | _, .mix (Γ := Γ) d e, Θ => links d (Θ.take Γ.length) ++ links e (Θ.drop Γ.length)
  | _, .exch Γ d, Θ => links d (swapAt Γ.length Θ)

/-- **The linking of a derivation of `⊢ Γ`**: its axiom links at the root placement of `Γ`. -/
def linking {Γ : List Formula} (d : Derivation Γ) : List (SequentVertex × SequentVertex) :=
  d.links (rootPlacement Γ 0)

/-- **The located vehicle of a derivation**: #315's vehicle of its linking, one link star
`[+s_u(X), +s_v(X)]` for each axiom. -/
def vehicle {Γ : List Formula} (d : Derivation Γ) : RawConstellation signature :=
  linkingVehicle d.linking

end Derivation

/-! ## Splitting a placement -/

theorem map_fst_take {Θ : Placement} {Γ Δ : List Formula} (h : Θ.map Prod.fst = Γ ++ Δ) :
    (Θ.take Γ.length).map Prod.fst = Γ := by
  rw [List.map_take, h, List.take_left']
  rfl

theorem map_fst_drop {Θ : Placement} {Γ Δ : List Formula} (h : Θ.map Prod.fst = Γ ++ Δ) :
    (Θ.drop Γ.length).map Prod.fst = Δ := by
  rw [List.map_drop, h, List.drop_left']
  rfl

theorem PlacedApart.take {Θ : Placement} (h : PlacedApart Θ) (n : Nat) : PlacedApart (Θ.take n) :=
  h.sublist (List.take_sublist _ _)

theorem PlacedApart.drop {Θ : Placement} (h : PlacedApart Θ) (n : Nat) : PlacedApart (Θ.drop n) :=
  h.sublist (List.drop_sublist _ _)

theorem PlacedApart.child {C : Formula} {w : SequentVertex} {Θ : Placement}
    (h : PlacedApart ((C, w) :: Θ)) (b : Branch) (D : Formula) {Θ' : Placement}
    (hs : ∀ c ∈ Θ', c ∈ Θ) (h' : PlacedApart Θ') : PlacedApart ((D, MLL.child w b) :: Θ') :=
  List.pairwise_cons.mpr ⟨fun c hc ℓ h₁ h₂ =>
    (List.pairwise_cons.mp h).1 c (hs c hc) ℓ (below_of_child h₁) h₂, h'⟩

theorem PlacedApart.children {C A B : Formula} {w : SequentVertex} {Θ : Placement}
    (h : PlacedApart ((C, w) :: Θ)) :
    PlacedApart ((A, MLL.child w .left) :: (B, MLL.child w .right) :: Θ) :=
  List.pairwise_cons.mpr ⟨fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc
      · exact apart_children w
      · exact fun ℓ h₁ h₂ => (List.pairwise_cons.mp h).1 c hc ℓ (below_of_child h₁) h₂,
    h.child .right B (fun _ h => h) (List.pairwise_cons.mp h).2⟩

theorem PlacedApart.perm {Θ Θ' : Placement} (p : Θ.Perm Θ') (h : PlacedApart Θ') : PlacedApart Θ :=
  (p.pairwise_iff (R := fun c d : Formula × SequentVertex => MLL.Apart (Below c.2) (Below d.2))
    fun {_ _} hab ℓ h₁ h₂ => hab ℓ h₂ h₁).mpr h

/-! ## Soundness -/

namespace IndexedBehaviour

/-- **The union of two members is in the tensor.** -/
theorem disjointUnion_mem_tensor (X Y : IndexedBehaviour linearBase) (h : Apart X.sites Y.sites)
    {Φ Ψ : RawConstellation signature} (hΦ : X.carrier Φ) (hΨ : Y.carrier Ψ) :
    (X.tensor Y h).carrier (Φ.disjointUnion Ψ) :=
  Locations.pretensor_subset_tensorIn_universeAt baseUniverse_linearBase h (fun _ => Or.inl)
    (fun _ => Or.inr) X.isBehaviour.subset Y.isBehaviour.subset _ ⟨_, _, hΦ, hΨ, rfl⟩

/-- **Membership of a par is read through an equality of its right operand.** -/
theorem par_carrier_of_eq {X Y Y' : IndexedBehaviour linearBase} (e : Y' = Y)
    (p : Apart X.sites Y.sites) {V : RawConstellation signature}
    (h : (X.par Y' (e ▸ p)).carrier V) : (X.par Y p).carrier V := by
  subst e
  exact h

end IndexedBehaviour

/-- **The vehicle of `L ++ L'` presents the union of the two vehicles.** -/
noncomputable def linkingVehicle_append (L L' : List (SequentVertex × SequentVertex)) :
    (linkingVehicle (L ++ L')).PresentationEquiv
      ((linkingVehicle L).disjointUnion (linkingVehicle L' : RawConstellation signature)) := by
  unfold linkingVehicle
  rw [List.map_append]
  exact RawConstellation.ofListAppend _ _

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **Soundness at every placement**: if every atom is connector-adequate at the root, the vehicle
of a derivation's links at any placement `Θ` of its conclusions, at pairwise apart addresses, lies
in the interpretation of `Θ`. By induction on the derivation. -/
theorem links_mem
    (hax : ∀ i, ConnectorAdequate (Ω.behaviour i (0, [])).carrier (Ω.behaviour i (1, [])).carrier) :
    ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement), Θ.map Prod.fst = Γ →
      ∀ h : PlacedApart Θ, (Ω.placed Θ h).carrier (linkingVehicle (d.links Θ))
  | _, .ax i, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | [(a, u), (b, v)], hΘ, h =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        have hne : u ≠ v := fun e => by
          subst e
          exact (List.pairwise_cons.mp h).1 _ List.mem_cons_self _ (below_self u) (below_self u)
        have hB := (Ω.behaviour i v).isBehaviour
        rw [Ω.sites_eq] at hB
        have e : Ω.placed [(.atom i, u), (.negAtom i, v)] h =
            (Ω.behaviour i u).par (Ω.behaviour i v).neg (Ω.apart hne i i) :=
          IndexedBehaviour.par_congr rfl
            (IndexedBehaviour.par_one baseUniverse_linearBase _)
            (Ω.interp_apart_placed h.tail h.head) _
        rw [e]
        show parAt linearBase (Ω.behaviour i u).sites (Ω.behaviour i v).sites _
          (negAt linearBase (Ω.behaviour i v).sites _) (linkVehicle u v)
        rw [Ω.sites_eq, Ω.sites_eq]
        exact (mem_parAt_link_iff hne hB).mpr (Ω.linkAdequate_of_root (hax i) hne)
  | _, .par (A := A) (B := B) d, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have h' := h.children (A := A) (B := B)
        have ih := links_mem hax d _ (by simp [hΘ]) h'
        have hc := List.pairwise_cons.mp h
        have e : Ω.placed ((A, child w .left) :: (B, child w .right) :: Θ) h' =
            Ω.placed ((.par A B, w) :: Θ) h :=
          IndexedBehaviour.par_assoc_linear (Ω.interp A _) (Ω.interp B _) (Ω.placed Θ hc.2)
            (Ω.interp_apart A B w)
            (Ω.interp_apart_placed hc.2 fun c hc' ℓ h₁ h₂ => hc.1 c hc' ℓ (below_of_child h₁) h₂)
            (Ω.interp_apart_placed hc.2 fun c hc' ℓ h₁ h₂ => hc.1 c hc' ℓ (below_of_child h₁) h₂)
        rw [e] at ih
        exact ih
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d₁ d₂, Θ, hΘ, h => by
      match Θ, hΘ, h with
      | (C, w) :: Θ, hΘ, h =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have hc := List.pairwise_cons.mp h
        have h₁ : PlacedApart ((A, child w .left) :: Θ.take Γ.length) :=
          h.child .left A (fun _ => List.mem_of_mem_take) (h.tail.take _)
        have h₂ : PlacedApart ((B, child w .right) :: Θ.drop Γ.length) :=
          h.child .right B (fun _ => List.mem_of_mem_drop) (h.tail.drop _)
        have ih₁ := links_mem hax d₁ _ (by simp only [List.map_cons, map_fst_take hΘ]) h₁
        have ih₂ := links_mem hax d₂ _ (by simp only [List.map_cons, map_fst_drop hΘ]) h₂
        have hT : PlacedApart (Θ.take Γ.length ++ Θ.drop Γ.length) := by
          rw [List.take_append_drop]; exact hc.2
        have hsplit := Ω.placed_append _ _ hT (h.tail.take Γ.length) (h.tail.drop Γ.length)
        have hP := Ω.placed_congr (List.take_append_drop Γ.length Θ) hT hc.2
        have hap : ∀ c ∈ Θ, MLL.Apart (Below (child w .left)) (Below c.2) :=
          fun c hc' ℓ h₁ h₂ => hc.1 c hc' ℓ (below_of_child h₁) h₂
        have hap' : ∀ c ∈ Θ, MLL.Apart (Below (child w .right)) (Below c.2) :=
          fun c hc' ℓ h₁ h₂ => hc.1 c hc' ℓ (below_of_child h₁) h₂
        have hmem := IndexedBehaviour.disjointUnion_mem_tensor _ _
          (fun ℓ (x : (sitesUnion _ _) ℓ) (y : (sitesUnion _ _) ℓ) =>
            x.elim (fun x => y.elim (Ω.interp_apart A B w ℓ x)
                (Ω.interp_apart_placed (h.tail.drop _)
                  (fun c hc' => hap c (List.mem_of_mem_drop hc')) ℓ x))
              fun x => y.elim
                (fun y => Ω.interp_apart_placed (h.tail.take _)
                  (fun c hc' => hap' c (List.mem_of_mem_take hc')) ℓ y x)
                (Ω.placed_apart (h.tail.take _) (h.tail.drop _)
                  (List.pairwise_append.mp hT).2.2 ℓ x))
          ih₁ ih₂
        have h4 := IndexedBehaviour.tensor_par_par_subset_linear _ _ _ _
          (Ω.interp_apart_placed (h.tail.take _) fun c hc' => hap c (List.mem_of_mem_take hc'))
          (Ω.interp_apart A B w)
          (Ω.interp_apart_placed (h.tail.drop _) fun c hc' => hap c (List.mem_of_mem_drop hc'))
          (fun ℓ x y => Ω.interp_apart_placed (h.tail.take _)
            (fun c hc' => hap' c (List.mem_of_mem_take hc')) ℓ y x)
          (Ω.placed_apart (h.tail.take _) (h.tail.drop _) (List.pairwise_append.mp hT).2.2)
          (Ω.interp_apart_placed (h.tail.drop _) fun c hc' => hap' c (List.mem_of_mem_drop hc'))
          _ hmem
        refine (EtaStructure.carrier_congr baseUniverse_linearBase _
          (linkingVehicle_append _ _)).mpr ?_
        show ((Ω.interp (.tensor A B) w).par (Ω.placed Θ h.tail)
          (Ω.interp_apart_placed h.tail h.head)).carrier _
        exact IndexedBehaviour.par_carrier_of_eq (hP.symm.trans hsplit).symm _ h4
  | _, .mix (Γ := Γ) (Δ := Δ) d₁ d₂, Θ, hΘ, h => by
      have h₁ := h.take Γ.length
      have h₂ := h.drop Γ.length
      have ih₁ := links_mem hax d₁ _ (map_fst_take hΘ) h₁
      have ih₂ := links_mem hax d₂ _ (map_fst_drop hΘ) h₂
      have hT : PlacedApart (Θ.take Γ.length ++ Θ.drop Γ.length) := by
        rw [List.take_append_drop]; exact h
      have hap := Ω.placed_apart h₁ h₂ (List.pairwise_append.mp hT).2.2
      refine (EtaStructure.carrier_congr baseUniverse_linearBase _
        (linkingVehicle_append _ _)).mpr ?_
      rw [← Ω.placed_congr (List.take_append_drop Γ.length Θ) hT h,
        Ω.placed_append _ _ hT h₁ h₂]
      exact IndexedBehaviour.tensor_subset_par baseUniverse_linearBase _ _ hap _
        (IndexedBehaviour.disjointUnion_mem_tensor _ _ hap ih₁ ih₂)
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, Θ, hΘ, h => by
      have p := swapAt_perm Γ.length Θ
      have h' := h.perm p
      have ih := links_mem hax d (swapAt Γ.length Θ)
        (by rw [map_swapAt, hΘ, swapAt_append]) h'
      rw [Ω.placed_perm p h' h] at ih
      exact ih

/-- **Soundness for cut-free MLL+MIX derivations, located** (a reconstruction of ES2022
Thm 6.7's cut-free case; not the printed theorem): over a located basis of the linear base that
realises every atomic axiom, the located vehicle of every cut-free MLL+MIX derivation of `⊢ Γ`
lies in `⟦⊢ Γ⟧`. -/
theorem vehicle_mem (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle)
    {Γ : List Formula} (d : Derivation Γ) : (Ω.sequent Γ).carrier d.vehicle := by
  rw [Ω.sequent_eq_placed]
  exact Ω.links_mem (fun i => (Ω.axiomVehicle_mem_iff i).mp (hax i)) d _
    (map_fst_rootPlacement Γ 0) _

end LocatedBasis

/-! ## The linking is a typed linking of the leaves -/

/-- **The leaves of a placement**: for each `(A, w)`, the addresses `w·π` of `A`'s atom leaves. -/
def placedLeaves (Θ : Placement) : List SequentVertex :=
  Θ.flatMap fun c => (routes c.1).map fun π => (c.2.1, c.2.2 ++ π)

theorem placedLeaves_rootPlacement : ∀ (Γ : List Formula) (m : Nat),
    placedLeaves (rootPlacement Γ m) = leafVertices Γ m
  | [], _ => rfl
  | A :: Γ, m => by
      simp only [placedLeaves, rootPlacement, List.flatMap_cons, List.nil_append, leafVertices]
      rw [← placedLeaves_rootPlacement Γ (m + 1)]
      rfl

theorem placedLeaves_children (A B : Formula) (w : SequentVertex) (Θ : Placement) (C : Formula)
    (hC : C = .par A B ∨ C = .tensor A B) :
    placedLeaves ((C, w) :: Θ) =
      placedLeaves [(A, child w .left)] ++ placedLeaves [(B, child w .right)] ++ placedLeaves Θ := by
  rcases hC with rfl | rfl <;>
    simp [placedLeaves, routes, child, List.map_map, Function.comp_def, List.append_assoc]

/-- **The ends of a linking**, in order. -/
def linkEnds (L : List (SequentVertex × SequentVertex)) : List SequentVertex :=
  L.flatMap fun e => [e.1, e.2]

theorem linkEnds_append (L L' : List (SequentVertex × SequentVertex)) :
    linkEnds (L ++ L') = linkEnds L ++ linkEnds L' :=
  List.flatMap_append

/-- **The ends of a derivation's links are a permutation of the placement's leaves.** -/
theorem links_ends : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → (linkEnds (d.links Θ)).Perm (placedLeaves Θ)
  | _, .ax i, Θ, hΘ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], hΘ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        simp [Derivation.links, linkEnds, placedLeaves, routes]
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have ih := links_ends d ((A, child w .left) :: (B, child w .right) :: Θ)
          (by simp [hΘ])
        show (linkEnds (d.links ((A, child w .left) :: (B, child w .right) :: Θ))).Perm _
        rw [placedLeaves_children A B w Θ _ (.inl rfl)]
        simpa [placedLeaves, List.append_assoc] using ih
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        have ih₁ := links_ends d₁ ((A, child w .left) :: Θ.take Γ.length)
          (by simp only [List.map_cons, map_fst_take hΘ])
        have ih₂ := links_ends d₂ ((B, child w .right) :: Θ.drop Γ.length)
          (by simp only [List.map_cons, map_fst_drop hΘ])
        show (linkEnds (_ ++ _)).Perm _
        rw [linkEnds_append, placedLeaves_children A B w Θ _ (.inr rfl)]
        have e : placedLeaves Θ = placedLeaves (Θ.take Γ.length) ++ placedLeaves (Θ.drop Γ.length) := by
          rw [placedLeaves, placedLeaves, placedLeaves, ← List.flatMap_append, List.take_append_drop]
        have e₁ : placedLeaves ((A, child w .left) :: Θ.take Γ.length) =
            placedLeaves [(A, child w .left)] ++ placedLeaves (Θ.take Γ.length) := by
          simp [placedLeaves]
        have e₂ : placedLeaves ((B, child w .right) :: Θ.drop Γ.length) =
            placedLeaves [(B, child w .right)] ++ placedLeaves (Θ.drop Γ.length) := by
          simp [placedLeaves]
        rw [e₁] at ih₁
        rw [e₂] at ih₂
        rw [e]
        refine (ih₁.append ih₂).trans ?_
        simp only [List.append_assoc]
        refine List.Perm.append_left _ ?_
        simp only [← List.append_assoc]
        exact List.perm_append_comm.append_right _
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ => by
      have ih₁ := links_ends d₁ _ (map_fst_take hΘ)
      have ih₂ := links_ends d₂ _ (map_fst_drop hΘ)
      show (linkEnds (_ ++ _)).Perm _
      rw [linkEnds_append]
      refine (ih₁.append ih₂).trans ?_
      rw [placedLeaves, placedLeaves, ← List.flatMap_append, List.take_append_drop]
      rfl
  | _, .exch Γ d, Θ, hΘ =>
      (links_ends d _ (by rw [map_swapAt, hΘ, swapAt_append])).trans
        ((swapAt_perm Γ.length Θ).flatMap_right _)

/-- **A formula `C` at the vertex `x` of a placement**: `x` is `w·π` for some `(A, w)` of the
placement with `C` at `A`'s route `π`. -/
def PlacedVertex (Θ : Placement) (x : SequentVertex) (C : Formula) : Prop :=
  ∃ c ∈ Θ, ∃ π, x = (c.2.1, c.2.2 ++ π) ∧ c.1.at? π = some C

theorem PlacedVertex.mono {Θ Θ' : Placement} (hs : ∀ c ∈ Θ, c ∈ Θ') {x : SequentVertex}
    {C : Formula} : PlacedVertex Θ x C → PlacedVertex Θ' x C
  | ⟨c, hc, π, e, h⟩ => ⟨c, hs c hc, π, e, h⟩

theorem PlacedVertex.child {C D : Formula} {w : SequentVertex} {b : Branch} {Θ : Placement}
    (hC : C.at? [b] = some D) {x : SequentVertex} {E : Formula}
    (h : PlacedVertex ((D, MLL.child w b) :: Θ) x E) : PlacedVertex ((C, w) :: Θ) x E := by
  obtain ⟨c, hc, π, e, hπ⟩ := h
  rcases List.mem_cons.mp hc with rfl | hc
  · refine ⟨(C, w), List.mem_cons_self, b :: π, by rw [e]; simp [MLL.child], ?_⟩
    have := Formula.at?_append C [b] π
    simp only [List.singleton_append] at this
    rw [this, hC]
    exact hπ
  · exact ⟨c, List.mem_cons_of_mem _ hc, π, e, hπ⟩

/-- **Each link joins an atom to its dual**, at vertices of the placement. -/
theorem links_typed : ∀ {Γ : List Formula} (d : Derivation Γ) (Θ : Placement),
    Θ.map Prod.fst = Γ → ∀ e ∈ d.links Θ,
      ∃ C, PlacedVertex Θ e.1 C ∧ C.IsAtomic = true ∧ PlacedVertex Θ e.2 C.dual
  | _, .ax i, Θ, hΘ => by
      match Θ, hΘ with
      | [(a, u), (b, v)], hΘ =>
        simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hΘ
        obtain ⟨rfl, rfl⟩ := hΘ
        intro e he
        simp only [Derivation.links, List.mem_singleton] at he
        subst he
        exact ⟨.atom i, ⟨_, List.mem_cons_self, [], by simp, rfl⟩, rfl,
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, [], by simp, rfl⟩⟩
  | _, .par (A := A) (B := B) d, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        obtain ⟨D, h₁, hD, h₂⟩ := links_typed d _ (by simp [hΘ]) e he
        have lift : ∀ {x E}, PlacedVertex ((A, child w .left) :: (B, child w .right) :: Θ) x E →
            PlacedVertex ((.par A B, w) :: Θ) x E := fun {x E} h => by
          obtain ⟨c, hc, π, ex, hπ⟩ := h
          rcases List.mem_cons.mp hc with rfl | hc
          · exact PlacedVertex.child (b := .left) (by simp [Formula.at?])
              ⟨_, List.mem_cons_self, π, ex, hπ⟩
          · exact PlacedVertex.child (D := B) (b := .right) (by simp [Formula.at?])
              (PlacedVertex.mono (Θ := (B, child w .right) :: Θ) (fun c h => h)
                ⟨c, hc, π, ex, hπ⟩)
        exact ⟨D, lift h₁, hD, lift h₂⟩
  | _, .tensor (A := A) (B := B) (Γ := Γ) d₁ d₂, Θ, hΘ => by
      match Θ, hΘ with
      | (C, w) :: Θ, hΘ =>
        simp only [List.map_cons, List.cons.injEq] at hΘ
        obtain ⟨rfl, hΘ⟩ := hΘ
        intro e he
        rcases List.mem_append.mp he with he | he
        · obtain ⟨D, h₁, hD, h₂⟩ := links_typed d₁ _
            (by simp only [List.map_cons, map_fst_take hΘ]) e he
          have lift : ∀ {x E}, PlacedVertex ((A, child w .left) :: Θ.take Γ.length) x E →
              PlacedVertex ((.tensor A B, w) :: Θ) x E := fun h =>
            PlacedVertex.child (D := A) (b := .left) (by simp [Formula.at?])
              (PlacedVertex.mono (fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hc
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_of_mem_take hc)) h)
          exact ⟨D, lift h₁, hD, lift h₂⟩
        · obtain ⟨D, h₁, hD, h₂⟩ := links_typed d₂ _
            (by simp only [List.map_cons, map_fst_drop hΘ]) e he
          have lift : ∀ {x E}, PlacedVertex ((B, child w .right) :: Θ.drop Γ.length) x E →
              PlacedVertex ((.tensor A B, w) :: Θ) x E := fun h =>
            PlacedVertex.child (D := B) (b := .right) (by simp [Formula.at?])
              (PlacedVertex.mono (fun c hc => by
                rcases List.mem_cons.mp hc with rfl | hc
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_of_mem_drop hc)) h)
          exact ⟨D, lift h₁, hD, lift h₂⟩
  | _, .mix (Γ := Γ) d₁ d₂, Θ, hΘ => by
      intro e he
      rcases List.mem_append.mp he with he | he
      · obtain ⟨D, h₁, hD, h₂⟩ := links_typed d₁ _ (map_fst_take hΘ) e he
        exact ⟨D, h₁.mono fun _ => List.mem_of_mem_take, hD, h₂.mono fun _ => List.mem_of_mem_take⟩
      · obtain ⟨D, h₁, hD, h₂⟩ := links_typed d₂ _ (map_fst_drop hΘ) e he
        exact ⟨D, h₁.mono fun _ => List.mem_of_mem_drop, hD, h₂.mono fun _ => List.mem_of_mem_drop⟩
  | _, .exch Γ d, Θ, hΘ => fun e he => by
      obtain ⟨D, h₁, hD, h₂⟩ := links_typed d _ (by rw [map_swapAt, hΘ, swapAt_append]) e he
      have hs : ∀ c ∈ swapAt Γ.length Θ, c ∈ Θ := fun c => (swapAt_perm Γ.length Θ).mem_iff.mp
      exact ⟨D, h₁.mono hs, hD, h₂.mono hs⟩

theorem isVertex_of_placedVertex {Γ : List Formula} {x : SequentVertex} {C : Formula}
    (h : PlacedVertex (rootPlacement Γ 0) x C) : IsVertex Γ x C := by
  obtain ⟨c, hc, π, rfl, hπ⟩ := h
  obtain ⟨j, e, hj⟩ := mem_rootPlacement Γ 0 hc
  rw [e]
  exact ⟨c.1, by simpa using hj, by simpa using hπ⟩

namespace Derivation

variable {Γ : List Formula} (d : Derivation Γ)

/-- **The linking of a derivation is a linking of the leaves of `⊢ Γ`** (#315's `IsLinking`). -/
theorem isLinking : IsLinking Γ d.linking := by
  have := links_ends d (rootPlacement Γ 0) (map_fst_rootPlacement Γ 0)
  rwa [placedLeaves_rootPlacement] at this

/-- **It joins dual atoms of `Γ`** (#315's `JoinsDual`): the typing comes from the derivation. -/
theorem joinsDual : JoinsDual Γ d.linking := fun e he => by
  obtain ⟨C, h₁, hC, h₂⟩ := links_typed d _ (map_fst_rootPlacement Γ 0) e he
  exact ⟨C, isVertex_of_placedVertex h₁, hC, isVertex_of_placedVertex h₂⟩

/-- **Its proof structure** (`structureOf Γ d.linking`, the translation of the derivation as a
structure on `Γ`'s syntax trees with one axiom per link) is well formed, cut-free, well typed by
`Γ`'s labels with the conclusions `Γ`, and its stable vehicle is the derivation's vehicle. -/
theorem structure_facts :
    (structureOf Γ d.linking).WellFormed = true ∧ (structureOf Γ d.linking).cuts = [] ∧
      (structureOf Γ d.linking).WellTyped (seqLabel Γ) = true ∧
      (structureOf Γ d.linking).conclusions.map (seqLabel Γ) = Γ ∧
      (structureOf Γ d.linking).stableVehicle? = some d.vehicle :=
  ⟨wellFormed d.isLinking, cuts_eq, wellTyped d.isLinking rfl d.joinsDual, conclusions_label rfl,
    stableVehicle_structureOf d.isLinking⟩

/-- **Its vehicle is located-proof-like** (#315's `LocatedProofLike`). -/
theorem proofLike : LocatedProofLike Γ d.vehicle := ⟨d.linking, d.isLinking, ⟨.refl _⟩⟩

/-- **The structure is `CorrectMIX` exactly when the vehicle is orthogonal to every located
switching test** (#319's `correctMIX_iff_orthogonalLinearAt_of_linking`, at the derivation's
linking). -/
theorem correctMIX_iff_orthogonal :
    (structureOf Γ d.linking).CorrectMIX = true ↔ ∀ ϕ : Switching,
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) d.vehicle
        (switchingTest Γ ϕ) :=
  correctMIX_iff_orthogonalLinearAt_of_linking d.isLinking ⟨.refl _⟩

end Derivation

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **The semantics re-proves correctness of sequentialisable structures**: over a located basis
of the linear base that realises every atomic axiom and meets #307's atomic test condition, the
structure of every cut-free MLL+MIX derivation is `CorrectMIX` (through soundness and #315's
located completeness bridge), and its vehicle is orthogonal to every located switching test. -/
theorem correctMIX_of_derivation (hΩ : Ω.AtomicTestCondition)
    (hax : ∀ i, (Ω.sequent [.atom i, .negAtom i]).carrier axiomVehicle) {Γ : List Formula}
    (d : Derivation Γ) :
    (structureOf Γ d.linking).CorrectMIX = true ∧ ∀ ϕ : Switching,
      stableLocations.OrthogonalLinearAt selectStable (leafSites Γ) d.vehicle
        (switchingTest Γ ϕ) := by
  have h := Ω.correctMIX_of_proofLike_skeleton hΩ d.isLinking rfl ⟨.refl _⟩ (Ω.vehicle_mem hax d)
  exact ⟨h, d.correctMIX_iff_orthogonal.mp h⟩

end LocatedBasis

end TranscendentalSyntax.MLL
