import Calibration.TreeComponentsExamples
import TranscendentalSyntax.ProofStructureTestTrees

/-!
# Oriented links outside tests: a claw, and a loop

A calibration of the oriented criterion of `ProofStructureTestTrees` (#221) on constellations
that are not tests (#221's review). A link's positive end is the ray with a positive colour
at its head (`HeadPositive`): a link between two rays with colours at their heads has exactly
one such end (`headPositive_iff_of_dual`).

- **A claw.**
  `Φclaw = [+a(X)] + [+b(X)] + [−a(X), −b(X), +c(X)] + [−c(X), +d(X)] + [−d(X)]`, with all
  four colours selected. Its eight rays carry the eight signed colours, each once
  (`claw_ray`, `loc_signedColour`), and two rays are dual exactly when they have opposite
  signs and one colour (`ray_dual_iff`). So every ray has one partner
  (`claw_uniquePartners`).
  - #207's leaf-end criterion does not apply. The middle star has two negative links in and
    one positive link out, and the link `+c(X)` to `−c(X)` (`clawMiddle`) joins stars with
    three and two rays for the selection (`claw_not_leafEnd`), as the link between two
    tensors' stars does in a test (`ProofStructureTestTreesExamples.tensorTensor_not_leafEnd`).
  - The oriented criterion does. Each link has one positive end (`claw_oriented`), each
    star has at most one positive ray (`claw_atMostOnePositive`), and a step up goes to a
    later star (`claw_upStep_lt`), so the steps up never return (`claw_upAcyclic`, by
    `RawConstellation.upAcyclic_of_rank`). So `D[Φclaw; B]` is acyclic
    (`claw_dependencyAcyclic`), and every component is a tree (`claw_treeComponent`). The
    point is `AtMostOnePositive`, not `AtMostOneSelected`.
  - The orientation matters. Read the other way, with each link's negative end as its
    positive one, the links are still oriented (`claw_oriented_negative`), but the middle
    star `[−a(X), −b(X), +c(X)]` has two positive rays (`claw_not_atMostOneNegative`).
- **A loop.** In #202's `[+b(X), −b(X)]` (`UniquePartnersExamples`), with `B = {±b}`, the
  rays have unique partners (#202's `loop_uniquePartners`), the one link is oriented
  (`loop_oriented`), and the star has one positive ray (`loop_atMostOnePositive`). But the
  step up from the star returns to it (`loop_not_upAcyclic`), and the graph is not acyclic
  (#207's `TreeComponentsExamples.loop_not_acyclic`). So the criterion's last hypothesis
  cannot be dropped (`loop_upAcyclic_needed`).

Scope: the dependency graphs of the ray-injective reconstruction; no execution is computed.
The criterion is sufficient, not necessary (#221).
-/

namespace TranscendentalSyntax.SourceStellar.OrientedTreeExamples

/-! ## Positive heads -/

section Heads

variable {σ : Signature}

/-- A ray is **positive** when a positive colour is at its head. -/
def HeadPositive : Term σ → Prop
  | .app (.colour p _ _) _ => p = true
  | _ => False

/-- The head of a term, if any. -/
private def headOfTerm : Term σ → Option (Head σ)
  | .var _ => none
  | .app h _ => some h

/-- **Dual rays with colours at their heads have opposite polarities of one colour.** -/
private theorem dual_colour_heads {S : Bool → Nat → Prop} {p q : Bool} {k k' : Nat}
    {hk : σ.colourable k} {hk' : σ.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head σ)) → Term σ}
    (h : Dual S (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) : p = !q ∧ k = k' := by
  obtain ⟨-, -, θ, hθ⟩ := h
  have hh := congrArg headOfTerm hθ
  change some (Head.colour p k hk) = some (Head.colour (!q) k' hk') at hh
  injection hh with hh
  injection hh with hp hk
  exact ⟨hp, hk⟩

/-- **A link between rays with colours at their heads has exactly one positive end.** -/
theorem headPositive_iff_of_dual {S : Bool → Nat → Prop} {p q : Bool} {k k' : Nat}
    {hk : σ.colourable k} {hk' : σ.colourable k'}
    {f : Fin (Head.arity (Head.colour p k hk : Head σ)) → Term σ}
    {g : Fin (Head.arity (Head.colour q k' hk' : Head σ)) → Term σ}
    (h : Dual S (.app (.colour p k hk) f) (.app (.colour q k' hk') g)) :
    HeadPositive (.app (.colour p k hk) f) ↔ ¬ HeadPositive (.app (.colour q k' hk') g) := by
  obtain ⟨hp, -⟩ := dual_colour_heads h
  change p = true ↔ ¬ q = true
  subst hp
  cases q <;> decide

end Heads

/-! ## A claw -/

section Claw

/-- Four unary colours, `a`, `b`, `c` and `d` (`0` to `3`). -/
def σ : Signature where
  arity := fun _ => 1
  colourable := fun f => f < 4

/-- `±k(X)`, for a colour `k`. -/
def ray (p : Bool) (k : Fin 4) : Term σ := .app (.colour p k.val k.isLt) (fun _ => .var 0)

/-- The signed colour of the ray of star `i` at position `n`. -/
def signedColour : Nat → Nat → Bool × Fin 4
  | 0, _ => (true, 0)
  | 1, _ => (true, 1)
  | 2, 0 => (false, 0)
  | 2, 1 => (false, 1)
  | 2, _ => (true, 2)
  | 3, 0 => (false, 2)
  | 3, _ => (true, 3)
  | _, _ => (false, 3)

/-- The number of rays of star `i`. -/
def size : Nat → Nat
  | 2 => 3
  | 3 => 2
  | _ => 1

/-- The ray of star `i` at position `n`. -/
def clawRay (i n : Nat) : Term σ := ray (signedColour i n).1 (signedColour i n).2

/-- **`Φclaw = [+a(X)] + [+b(X)] + [−a(X), −b(X), +c(X)] + [−c(X), +d(X)] + [−d(X)]`.** -/
def Φclaw : RawConstellation σ := fun i =>
  if i < 5 then some ⟨size i, fun j => clawRay i j.val⟩ else none

/-- Every colour, with either polarity. -/
abbrev Sel : Bool → Nat → Prop := fun _ f => f < 4

/-- The eight rays. -/
def RayKind (i n : Nat) : Prop := i < 5 ∧ n < size i

/-- Where each signed colour is: its star and position. -/
def loc (c : Bool × Fin 4) : Nat × Nat :=
  match c.1, c.2.val with
  | true, 0 => (0, 0)
  | true, 1 => (1, 0)
  | true, 2 => (2, 2)
  | true, _ => (3, 1)
  | false, 0 => (2, 0)
  | false, 1 => (2, 1)
  | false, 2 => (3, 0)
  | false, _ => (4, 0)

/-- **Each signed colour is at one place**: the place `loc` gives. -/
theorem loc_signedColour :
    ∀ i, i < 5 → ∀ n, n < size i → loc (signedColour i n) = (i, n) := by
  decide

/-- **The ray of the opposite sign is a ray of `Φclaw`.** -/
theorem partner_spec : ∀ i, i < 5 → ∀ n, n < size i →
    (loc (!(signedColour i n).1, (signedColour i n).2)).1 < 5 ∧
      (loc (!(signedColour i n).1, (signedColour i n).2)).2 <
        size (loc (!(signedColour i n).1, (signedColour i n).2)).1 ∧
      signedColour (loc (!(signedColour i n).1, (signedColour i n).2)).1
          (loc (!(signedColour i n).1, (signedColour i n).2)).2 =
        (!(signedColour i n).1, (signedColour i n).2) := by
  decide

/-- **Each star has at most one positive ray.** -/
theorem positive_unique : ∀ i, i < 5 → ∀ n, n < size i → ∀ m, m < size i →
    (signedColour i n).1 = true → (signedColour i m).1 = true → n = m := by
  decide

/-- **The positive ray of a colour is at an earlier star than its negative one.** -/
theorem positive_earlier : ∀ j, j < 5 → ∀ m, m < size j → (signedColour j m).1 = false →
    (loc (true, (signedColour j m).2)).1 < j := by
  decide

/-- The ray of `Φclaw` at star `i` and position `n`. -/
def clawRayAt (i : Nat) (hi : i < 5) (n : Fin (size i)) : IndexedRay Φclaw i where
  count := size i
  star := fun j => clawRay i j.val
  found := by simp [Φclaw, hi]
  index := n

/-- **Every ray of `Φclaw` is one of the eight.** -/
theorem claw_ray {i : Nat} (r : IndexedRay Φclaw i) :
    RayKind i r.index.val ∧ r.value = clawRay i r.index.val := by
  by_cases hi : i < 5
  · have hs : Φclaw i = some ⟨size i, fun j => clawRay i j.val⟩ := by simp [Φclaw, hi]
    have hc : r.count = size i := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < size i := hc ▸ r.index.isLt
    exact ⟨⟨hi, hb⟩,
      IndexedRay.value_eq_of_position r (clawRayAt i hi ⟨r.index.val, hb⟩) rfl⟩
  · have hf := r.found
    simp [Φclaw, hi] at hf

/-- **Two rays are dual exactly when they have opposite signs and one colour.** -/
theorem ray_dual_iff (p q : Bool) (k k' : Fin 4) :
    Dual Sel (ray p k) (ray q k') ↔ (q, k') = (!p, k) := by
  constructor
  · intro h
    obtain ⟨hp, hk⟩ := dual_colour_heads h
    rw [hp, Bool.not_not, Fin.ext hk]
  · intro h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    cases p <;> exact ⟨.inl (Fin.isLt _), .inl (Fin.isLt _), fun _ => .var 0, rfl⟩

/-- **Every ray has one partner**, the ray of the opposite sign. -/
theorem claw_uniquePartners : Φclaw.UniquePartners Sel := by
  intro i r _
  obtain ⟨⟨hi, hn⟩, hv⟩ := claw_ray r
  obtain ⟨hj, hm, hc⟩ := partner_spec i hi r.index.val hn
  refine ⟨_, clawRayAt _ hj ⟨_, hm⟩, ?_, fun j' s' hd => ?_⟩
  · rw [hv]
    exact (ray_dual_iff _ _ _ _).mpr hc
  · obtain ⟨⟨hj', hm'⟩, hv'⟩ := claw_ray s'
    rw [hv, hv'] at hd
    have hpair : (j', s'.index.val) =
        loc (!(signedColour i r.index.val).1, (signedColour i r.index.val).2) :=
      (loc_signedColour j' hj' s'.index.val hm').symm.trans
        (congrArg loc ((ray_dual_iff _ _ _ _).mp hd))
    exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩

/-- **Each link has exactly one positive end.** -/
theorem claw_oriented : Φclaw.Oriented Sel HeadPositive := by
  intro i j r s hd
  rw [(claw_ray r).2, (claw_ray s).2] at hd ⊢
  exact headPositive_iff_of_dual hd

/-- **Each star has at most one positive ray.** -/
theorem claw_atMostOnePositive : Φclaw.AtMostOnePositive Sel HeadPositive := by
  intro i r s _ _ hr hs
  obtain ⟨⟨hi, hn⟩, hrv⟩ := claw_ray r
  obtain ⟨⟨-, hm⟩, hsv⟩ := claw_ray s
  rw [hrv] at hr
  rw [hsv] at hs
  exact positive_unique i hi _ hn _ hm hr hs

/-- **A step up goes to a later star**: from a colour's positive ray to its negative one. -/
theorem claw_upStep_lt {x y : Nat} {k : Nat × Nat} (h : Φclaw.UpStep Sel HeadPositive x y k) :
    x < y ∧ y < 5 := by
  obtain ⟨r, s, hr, hd, -⟩ := h
  obtain ⟨⟨hx, hn⟩, hrv⟩ := claw_ray r
  obtain ⟨⟨hy, hm⟩, hsv⟩ := claw_ray s
  rw [hrv] at hr hd
  rw [hsv] at hd
  have hsc := (ray_dual_iff _ _ _ _).mp hd
  have hp : (signedColour x r.index.val).1 = true := hr
  obtain ⟨h1, h2⟩ := Prod.mk.inj hsc
  rw [hp] at h1
  have hearly := positive_earlier y hy s.index.val hm h1
  rw [h2, ← hp, show ((signedColour x r.index.val).1, (signedColour x r.index.val).2) =
    signedColour x r.index.val from rfl, loc_signedColour x hx _ hn] at hearly
  exact ⟨hearly, hy⟩

/-- **So the steps up never return**: the rank `5 − i` falls along each. -/
theorem claw_upAcyclic : Φclaw.UpAcyclic Sel HeadPositive :=
  RawConstellation.upAcyclic_of_rank (fun i => 5 - i) fun h => by
    obtain ⟨hlt, hy⟩ := claw_upStep_lt h
    omega

/-- **`D[Φclaw; B]` is acyclic**, by the oriented criterion. -/
theorem claw_dependencyAcyclic : DependencyAcyclic Φclaw Sel :=
  claw_uniquePartners.dependencyAcyclic_of_oriented claw_oriented claw_atMostOnePositive
    claw_upAcyclic

/-- **So every component is a tree.** -/
theorem claw_treeComponent (N o : Nat) : Φclaw.TreeComponent Sel N o :=
  claw_uniquePartners.treeComponent_of_oriented claw_oriented claw_atMostOnePositive
    claw_upAcyclic N o

/-- The rays of the claw's middle star: `−a(X)`, `−b(X)` and `+c(X)`. -/
def middleRay (n : Fin 3) : IndexedRay Φclaw 2 := clawRayAt 2 (by decide) n

/-- The rays of `[−c(X), +d(X)]`. -/
def fourthRay (n : Fin 2) : IndexedRay Φclaw 3 := clawRayAt 3 (by decide) n

/-- **The link `+c(X)` to `−c(X)`**, from the claw's middle star to `[−c(X), +d(X)]`. -/
def clawMiddle : DependencyEdge Φclaw Sel where
  source := 2
  target := 3
  left := middleRay 2
  right := fourthRay 0
  dual := (ray_dual_iff true false 2 2).mpr rfl

/-- **The claw's middle star has three rays for the selection.** -/
theorem claw_not_atMostOneSelected_two : ¬ Φclaw.AtMostOneSelected Sel 2 := by
  intro h
  exact absurd (h (middleRay 0) (middleRay 1) (.inl (Fin.isLt _)) (.inl (Fin.isLt _)))
    (by decide)

/-- **And `[−c(X), +d(X)]` has two.** -/
theorem claw_not_atMostOneSelected_three : ¬ Φclaw.AtMostOneSelected Sel 3 := by
  intro h
  exact absurd (h (fourthRay 0) (fourthRay 1) (.inl (Fin.isLt _)) (.inl (Fin.isLt _)))
    (by decide)

/-- **The link `+c(X)` to `−c(X)` has no leaf end**, so the hypothesis of
`RawConstellation.UniquePartners.dependencyAcyclic` fails. -/
theorem claw_not_leafEnd :
    ¬ ∀ d : DependencyEdge Φclaw Sel,
      Φclaw.AtMostOneSelected Sel d.source ∨ Φclaw.AtMostOneSelected Sel d.target := by
  intro h
  rcases h clawMiddle with h' | h'
  · exact claw_not_atMostOneSelected_two h'
  · exact claw_not_atMostOneSelected_three h'

/-- **Read the other way, the links are still oriented.** -/
theorem claw_oriented_negative : Φclaw.Oriented Sel fun t => ¬ HeadPositive t := by
  intro i j r s hd
  exact ⟨fun h hn => h ((claw_oriented r s hd).mpr hn),
    fun h hp => h ((claw_oriented r s hd).mp hp)⟩

/-- **But then the claw's middle star has two positive rays**, `−a(X)` and `−b(X)`. -/
theorem claw_not_atMostOneNegative :
    ¬ Φclaw.AtMostOnePositive Sel fun t => ¬ HeadPositive t := by
  intro h
  exact absurd (h (middleRay 0) (middleRay 1) (.inl (Fin.isLt _)) (.inl (Fin.isLt _))
    Bool.false_ne_true Bool.false_ne_true) (by decide)

end Claw

/-! ## A loop -/

section Loop

open UniquePartnersExamples TreeComponentsExamples

/-- The rays of `[+b(X), −b(X)]`, at star `0`. -/
private theorem loop_ray {i : Nat} (r : IndexedRay Φloop i) :
    i = 0 ∧ ((r.index.val = 0 ∧ r.value = PreExecutionCounterexample.colB true (.var 0)) ∨
      (r.index.val = 1 ∧ r.value = PreExecutionCounterexample.colB false (.var 0))) := by
  have hlt := r.index.isLt
  by_cases h0 : i = 0
  · subst i
    have hs : Φloop 0 = some ⟨2, starLoop⟩ := rfl
    have hc : r.count = 2 := congrArg Sigma.fst (Option.some.inj (r.found.symm.trans hs))
    have hb : r.index.val < 2 := by omega
    rw [IndexedRay.value_eq_of_position r
      { count := 2, star := starLoop, found := hs, index := ⟨r.index.val, hb⟩ } rfl]
    refine ⟨rfl, ?_⟩
    by_cases hz : r.index.val = 0
    · refine .inl ⟨hz, ?_⟩
      change starLoop ⟨r.index.val, hb⟩ = _
      simp only [starLoop, hz]
      rfl
    · refine .inr ⟨by omega, ?_⟩
      change starLoop ⟨r.index.val, hb⟩ = _
      simp only [starLoop, hz]
      rfl
  · have hn : Φloop i = none := by simp [Φloop, h0]
    have hf := r.found
    rw [hn] at hf
    cases hf

/-- **The loop's link is oriented**: it joins `+b(X)` to `−b(X)`. -/
theorem loop_oriented : Φloop.Oriented Sb HeadPositive := by
  intro i j r s hd
  rcases (loop_ray r).2 with ⟨-, hr⟩ | ⟨-, hr⟩ <;>
    rcases (loop_ray s).2 with ⟨-, hs⟩ | ⟨-, hs⟩ <;>
    rw [hr, hs] at hd ⊢ <;> exact headPositive_iff_of_dual hd

/-- **The loop's star has one positive ray**, `+b(X)`. -/
theorem loop_atMostOnePositive : Φloop.AtMostOnePositive Sb HeadPositive := by
  intro i r s _ _ hr hs
  rcases (loop_ray r).2 with ⟨hr0, -⟩ | ⟨-, hrv⟩
  · rcases (loop_ray s).2 with ⟨hs0, -⟩ | ⟨-, hsv⟩
    · rw [hr0, hs0]
    · rw [hsv] at hs
      exact absurd hs Bool.false_ne_true
  · rw [hrv] at hr
    exact absurd hr Bool.false_ne_true

/-- **The step up from the loop's star returns to it**: its positive ray `+b(X)` is linked
to `−b(X)`, at the same star. -/
theorem loop_not_upAcyclic : ¬ Φloop.UpAcyclic Sb HeadPositive :=
  fun h => h 0 0 _ (.snoc (.nil (0, 0)) ⟨posB, negB, rfl, loopLink.dual, rfl⟩)

/-- **So the criterion's last hypothesis cannot be dropped**: the loop has unique partners,
an oriented link and one positive ray, and its dependency graph is not acyclic. -/
theorem loop_upAcyclic_needed :
    Φloop.UniquePartners Sb ∧ Φloop.Oriented Sb HeadPositive ∧
      Φloop.AtMostOnePositive Sb HeadPositive ∧ ¬ Φloop.UpAcyclic Sb HeadPositive ∧
      ¬ DependencyAcyclic Φloop Sb :=
  ⟨loop_uniquePartners, loop_oriented, loop_atMostOnePositive, loop_not_upAcyclic,
    loop_not_acyclic⟩

end Loop

end TranscendentalSyntax.SourceStellar.OrientedTreeExamples
