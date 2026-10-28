import TranscendentalSyntax.PartialExecutionTreeComponents
import TranscendentalSyntax.ProofStructureCoverage
import TranscendentalSyntax.ProofStructureTestNormalisation

/-!
# The components of a test are trees

#135's plan for Lemma 5.2 counting classes (comment 6361688848) needs the tests of
well-formed proof-structures to have tree components, so that #207's census keeps their
classes. #207's leaf-end criterion does not show it: a tensor's premise can be another
tensor's conclusion, and then a link joins two stars with three `c`-rays each
(`ProofStructureTestTreesExamples.tensorTensor_not_leafEnd`, `Calibration`). This module
proves it through a general criterion.

- **Orienting the links.** A predicate `pos` on rays orients the links for `B` when it holds
  at exactly one end of each, its positive end (`RawConstellation.Oriented`). Suppose also
  that every star has at most one positive ray for `B` (`RawConstellation.AtMostOnePositive`).
  Then a **step up**, from the star of a link's positive end to the star of its other end
  (`RawConstellation.UpStep`), is determined by where it starts: one positive ray, with one
  partner (`RawConstellation.UpStep.unique`). So is a path of steps up
  (`RawConstellation.UpPath`, `RawConstellation.UpPath.unique`).
- **The criterion** (`RawConstellation.UniquePartners.dependencyAcyclic_of_oriented`). With
  unique partners for `B`, if moreover the steps up never return
  (`RawConstellation.UpAcyclic`; for instance when a rank falls along each,
  `RawConstellation.upAcyclic_of_rank`), the dependency graph `D[Φ; B]` is acyclic, so every
  component is a tree (`RawConstellation.UniquePartners.treeComponent_of_oriented`).
  - A walk that does not go back climbs, then descends: once it arrives by a star's
    positive ray, it leaves by another ray, which is not positive
    (`RawConstellation.UniquePartners.down_of_down`).
  - Were it closed, its climb, and its descent read upwards, would be two paths up from its
    first star to its highest. They have one length (`RawConstellation.UpPath.length_eq`)
    and arrive by one ray, but the walk leaves its highest star by another ray than the one
    it arrived by.
- **For tests**, with `B = {±c}`, the positive rays are `+c.p_v(g·X)` (`testPositive`).
  - A link joins `±c.p_v(g·X)` to `∓c.p_v(g·X)`, or `+c.p_v(g·X)` to a cut star's
    `−c.p_v(X)`, so it has one positive end (`ProofStructure.test?_oriented_withCuts`).
  - Each star of a test has at most one positive `c`-ray. A star with a negative one at `v`
    and a positive one at `v′` is the star of the link with the premise `v` and the
    conclusion `v′`, and a cut star has no positive ray (`ProofStructure.TestStarShape`,
    `ProofStructure.test?_shape_withCuts`, `ProofStructure.test?_atMostOnePositive_withCuts`).
  - So no step up leaves a cut star, the steps up follow the parents of positions
    (`ProofStructure.parentIter`), and coming back would make a cycle of parents
    (`ProofStructure.test?_upAcyclic_withCuts`). Def 4.1
    allows a cycle of tensor and par links, but not once every atom has an address
    (`ProofStructure.parentIter_ne_self`), as a constructed test ensures
    (`ProofStructure.test?_address`). The positions whose parents reach the cycle would be
    live and no atom, so each would conclude a link whose two premises are among them:
    twice as many premises as positions, each a premise once.
  - With the unique partners of `ProofStructureTestNormalisation`, the test of a well-formed
    structure is acyclic for `{±c}` (`ProofStructure.test?_dependencyAcyclic_withCuts`), and
    every component is a tree (`ProofStructure.test?_treeComponent_withCuts`). #221's
    statements without cuts (`ProofStructure.test?_dependencyAcyclic`, and the like) are
    their case `p.cuts = []`.

Scope: the dependency graphs of the ray-injective reconstruction, for well-formed
proof-structures whose test is constructed; no typing or correctness. New implementation
mathematics: ES2022 does not state it. The criterion is sufficient, not necessary. With
#207's census, a test's partial execution for `c` keeps its classes; Lemma 5.2's instances
counting classes are in `ProofStructureTestClasses`.
-/

namespace TranscendentalSyntax.SourceStellar

/-! ## Oriented links: a criterion for acyclicity -/

section Oriented

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop}
  {pos : Term σ → Prop}

/-- The links for `B` are **oriented** by `pos`: every link has exactly one end where
`pos` holds, its positive end. -/
def RawConstellation.Oriented (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (pos : Term σ → Prop) : Prop :=
  ∀ {i j : Nat} (r : IndexedRay Φ i) (s : IndexedRay Φ j), Dual B r.value s.value →
    (pos r.value ↔ ¬ pos s.value)

/-- Every star has **at most one positive ray** for `B`. -/
def RawConstellation.AtMostOnePositive (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (pos : Term σ → Prop) : Prop :=
  ∀ {i : Nat} (r s : IndexedRay Φ i), HasSelectedColour B r.value →
    HasSelectedColour B s.value → pos r.value → pos s.value → r.index.val = s.index.val

/-- A **step up** a link: from the star `x` of its positive end to the star `y` of its
other end, arriving by the ray with key `k`. -/
def RawConstellation.UpStep (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (pos : Term σ → Prop) (x y : Nat) (k : Nat × Nat) : Prop :=
  ∃ (r : IndexedRay Φ x) (s : IndexedRay Φ y), pos r.value ∧ Dual B r.value s.value ∧ s.key = k

/-- A **path of `m` steps up** from `x` to `y`, arriving by the ray with key `k`; any `k`
when `m = 0`. -/
inductive RawConstellation.UpPath (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (pos : Term σ → Prop) (x : Nat) : Nat → Nat → Nat × Nat → Prop
  | nil (k : Nat × Nat) : RawConstellation.UpPath Φ B pos x 0 x k
  | snoc {m y z : Nat} {k₀ k : Nat × Nat} : RawConstellation.UpPath Φ B pos x m y k₀ →
      Φ.UpStep B pos y z k → RawConstellation.UpPath Φ B pos x (m + 1) z k

/-- The steps up **never return**: no path of one or more steps up comes back to the
star it started from. -/
def RawConstellation.UpAcyclic (Φ : RawConstellation σ) (B : Bool → Nat → Prop)
    (pos : Term σ → Prop) : Prop :=
  ∀ (x m : Nat) (k : Nat × Nat), ¬ Φ.UpPath B pos x (m + 1) x k

/-- **A step up is determined by where it starts**: a star has one positive ray, and
that ray has one partner. -/
theorem RawConstellation.UpStep.unique (hup : Φ.UniquePartners B)
    (hone : Φ.AtMostOnePositive B pos) {x y y' : Nat} {k k' : Nat × Nat}
    (h : Φ.UpStep B pos x y k) (h' : Φ.UpStep B pos x y' k') : y = y' ∧ k = k' := by
  obtain ⟨r, s, hr, hd, rfl⟩ := h
  obtain ⟨r', s', hr', hd', rfl⟩ := h'
  obtain rfl : r = r' := IndexedRay.eq_of_index r r' (hone r r' hd.1 hd'.1 hr hr')
  have hk : s.key = s'.key := (hup.key_eq r hd.1 s hd).trans (hup.key_eq r hd.1 s' hd').symm
  exact ⟨congrArg Prod.fst hk, hk⟩

/-- A path of no steps stays where it starts. -/
theorem RawConstellation.UpPath.eq_of_zero {x y : Nat} {k : Nat × Nat}
    (h : Φ.UpPath B pos x 0 y k) : y = x := by
  cases h
  rfl

/-- **A path up is determined by where it starts and its length**, and so is the ray it
arrives by, once it has a step. -/
theorem RawConstellation.UpPath.unique (hup : Φ.UniquePartners B)
    (hone : Φ.AtMostOnePositive B pos) {x : Nat} :
    ∀ {m y y' : Nat} {k k' : Nat × Nat}, Φ.UpPath B pos x m y k →
      Φ.UpPath B pos x m y' k' → y = y' ∧ (0 < m → k = k')
  | 0, _, _, _, _, h, h' => by
      rw [h.eq_of_zero, h'.eq_of_zero]
      exact ⟨rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0)⟩
  | m + 1, _, _, _, _, h, h' => by
      cases h with
      | snoc hp hs =>
          cases h' with
          | snoc hp' hs' =>
              obtain ⟨rfl, -⟩ := RawConstellation.UpPath.unique hup hone hp hp'
              obtain ⟨rfl, rfl⟩ := hs.unique hup hone hs'
              exact ⟨rfl, fun _ => rfl⟩

/-- **A step up, then a path up**, is a path up; it arrives by the step's ray when the
path has no step. -/
theorem RawConstellation.UpPath.cons {x y : Nat} {k₁ : Nat × Nat}
    (hs : Φ.UpStep B pos x y k₁) :
    ∀ {m z : Nat} {k : Nat × Nat}, Φ.UpPath B pos y m z k →
      Φ.UpPath B pos x (m + 1) z (if m = 0 then k₁ else k)
  | 0, _, _, h => by
      rw [h.eq_of_zero]
      exact .snoc (.nil k₁) hs
  | m + 1, _, _, h => by
      cases h with
      | snoc hp hs' =>
          have := RawConstellation.UpPath.cons hs hp
          rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.succ_ne_zero m))]
          exact .snoc this hs'

/-- **A path up splits** after any number of its steps. -/
theorem RawConstellation.UpPath.split {x : Nat} (a : Nat) :
    ∀ (c : Nat) {z : Nat} {k : Nat × Nat}, Φ.UpPath B pos x (a + c) z k →
      ∃ (w : Nat) (k' : Nat × Nat), Φ.UpPath B pos x a w k' ∧ Φ.UpPath B pos w c z k
  | 0, z, k, h => ⟨z, k, h, .nil k⟩
  | c + 1, _, _, h => by
      cases h with
      | snoc hp hs =>
          obtain ⟨w, k', h₁, h₂⟩ := RawConstellation.UpPath.split a c hp
          exact ⟨w, k', h₁, .snoc h₂ hs⟩

/-- **When the steps up never return, two paths up from one star to another have one
length**: the longer would pass the other's end and come back to it. -/
theorem RawConstellation.UpPath.length_eq (hup : Φ.UniquePartners B)
    (hone : Φ.AtMostOnePositive B pos) (hac : Φ.UpAcyclic B pos) {x w a b : Nat}
    {ka kb : Nat × Nat} (ha : Φ.UpPath B pos x a w ka) (hb : Φ.UpPath B pos x b w kb) :
    a = b := by
  have key : ∀ {a b : Nat} {ka kb : Nat × Nat}, Φ.UpPath B pos x a w ka →
      Φ.UpPath B pos x b w kb → a < b → False := by
    intro a b ka kb ha hb hlt
    obtain ⟨c, rfl⟩ : ∃ c, b = a + (c + 1) := ⟨b - a - 1, by omega⟩
    obtain ⟨w', k', h₁, h₂⟩ := RawConstellation.UpPath.split a (c + 1) hb
    obtain ⟨rfl, -⟩ := RawConstellation.UpPath.unique hup hone ha h₁
    exact hac _ c kb h₂
  rcases Nat.lt_trichotomy a b with h | h | h
  · exact (key ha hb h).elim
  · exact h
  · exact (key hb ha h).elim

/-- **A rank that falls along every step up** makes the steps up never return. -/
theorem RawConstellation.upAcyclic_of_rank (rank : Nat → Nat)
    (hrank : ∀ {x y : Nat} {k : Nat × Nat}, Φ.UpStep B pos x y k → rank y < rank x) :
    Φ.UpAcyclic B pos := by
  have hle : ∀ {x m y : Nat} {k : Nat × Nat}, Φ.UpPath B pos x m y k → rank y + m ≤ rank x := by
    intro x m y k h
    induction h with
    | nil => omega
    | snoc _ hs ih =>
        have := hrank hs
        omega
  intro x m k h
  have := hle h
  omega

/-- Two positive rays at one star have one key. -/
theorem RawConstellation.AtMostOnePositive.key_eq (hone : Φ.AtMostOnePositive B pos)
    {i j k : Nat} (r : IndexedRay Φ j) (s : IndexedRay Φ k) (hj : j = i) (hk : k = i)
    (hr : HasSelectedColour B r.value) (hs : HasSelectedColour B s.value) (hpr : pos r.value)
    (hps : pos s.value) : r.key = s.key := by
  subst hj hk
  exact Prod.ext rfl (hone r s hr hs hpr hps)

/-- A traversal **up** its link, leaving by the link's positive end, is a step up. -/
theorem DependencyDart.upStep_of_pos {t : DependencyDart Φ B} (h : pos t.tailRay.2.value) :
    Φ.UpStep B pos t.tail t.head t.headRay.2.key := by
  rw [t.tail_eq, t.head_eq]
  exact ⟨t.tailRay.2, t.headRay.2, h, t.rays_dual, rfl⟩

/-- A traversal **down** its link, arriving by the link's positive end, is a step up
taken backwards. -/
theorem DependencyDart.upStep_of_not_pos (hor : Φ.Oriented B pos) {t : DependencyDart Φ B}
    (h : ¬ pos t.tailRay.2.value) : Φ.UpStep B pos t.head t.tail t.tailRay.2.key := by
  rw [t.tail_eq, t.head_eq]
  have hd := t.rays_dual
  have hpos : pos t.headRay.2.value :=
    Classical.byContradiction fun hn => h ((hor _ _ hd).mpr hn)
  exact ⟨t.headRay.2, t.tailRay.2, hpos, hd.symm, rfl⟩

/-- **Once a walk that does not go back goes down, it keeps going down**: it arrives by
the star's one positive ray, so it leaves by another ray, which is not positive. -/
theorem RawConstellation.UniquePartners.down_of_down (hup : Φ.UniquePartners B)
    (hone : Φ.AtMostOnePositive B pos) (hor : Φ.Oriented B pos)
    {t u : DependencyDart Φ B} (chain : u.tail = t.head) (forward : ¬ t.Reverses u)
    (ht : ¬ pos t.tailRay.2.value) : ¬ pos u.tailRay.2.value := fun hu => by
  have htd := t.rays_dual
  have hph : pos t.headRay.2.value :=
    Classical.byContradiction fun hn => ht ((hor _ _ htd).mpr hn)
  apply forward (hup.reverses chain _)
  rw [u.tailPosition_eq, t.headPosition_eq]
  exact congrArg Prod.snd (hone.key_eq u.tailRay.2 t.headRay.2 (u.tail_eq.symm.trans chain)
    t.head_eq.symm u.rays_dual.1 htd.2.1 hu hph)

/-- **A walk that does not go back climbs, then descends.** It goes up `a` steps from its
first star to a star `w`, and its last star is `b` steps below `w`; when it climbs and
then descends, it leaves `w` by another ray than the one it arrived by. A walk that
starts by going down only descends, and one that starts by going up climbs at least
once. -/
private theorem walk_climbs (hup : Φ.UniquePartners B) (hone : Φ.AtMostOnePositive B pos)
    (hor : Φ.Oriented B pos) {t l : DependencyDart Φ B} (hw : DependencyWalk t l) :
    ∃ (a b w : Nat) (ka kb : Nat × Nat), 0 < a + b ∧
      (¬ pos t.tailRay.2.value → a = 0 ∧ kb = t.tailRay.2.key) ∧
      (pos t.tailRay.2.value → 0 < a) ∧
      Φ.UpPath B pos t.tail a w ka ∧ Φ.UpPath B pos l.head b w kb ∧
      (0 < a → 0 < b → ka ≠ kb) := by
  induction hw with
  | single t =>
      by_cases ht : pos t.tailRay.2.value
      · exact ⟨1, 0, t.head, t.headRay.2.key, t.headRay.2.key, by omega,
          fun h => absurd ht h, fun _ => by omega,
          .snoc (.nil t.headRay.2.key) (DependencyDart.upStep_of_pos ht), .nil _,
          fun _ h => absurd h (Nat.lt_irrefl 0)⟩
      · exact ⟨0, 1, t.tail, t.tailRay.2.key, t.tailRay.2.key, by omega,
          fun _ => ⟨rfl, rfl⟩, fun h => absurd h ht, .nil _,
          .snoc (.nil t.tailRay.2.key) (DependencyDart.upStep_of_not_pos hor ht),
          fun h => absurd h (Nat.lt_irrefl 0)⟩
  | @cons t u l chain forward _ ih =>
      obtain ⟨a', b', w', ka', kb', hab', hdown', hupw', hpa', hpb', hne'⟩ := ih
      by_cases ht : pos t.tailRay.2.value
      · refine ⟨a' + 1, b', w', if a' = 0 then t.headRay.2.key else ka', kb', by omega,
          fun h => absurd ht h, fun _ => by omega, ?_, hpb', ?_⟩
        · have hs := DependencyDart.upStep_of_pos (pos := pos) ht
          rw [← chain] at hs
          exact RawConstellation.UpPath.cons hs hpa'
        · intro _ hb
          by_cases ha0 : a' = 0
          · rw [ite_eq_left_iff.mpr (fun h => absurd ha0 h)]
            have hu : ¬ pos u.tailRay.2.value := fun hu => by
              have := hupw' hu
              omega
            rw [(hdown' hu).2]
            intro hk
            apply forward (hup.reverses chain _)
            rw [u.tailPosition_eq, t.headPosition_eq]
            exact (congrArg Prod.snd hk).symm
          · rw [ite_eq_right_iff.mpr (fun h => absurd h ha0)]
            exact hne' (Nat.pos_of_ne_zero ha0) hb
      · have hu := hup.down_of_down hone hor chain forward ht
        obtain ⟨ha0, hkb⟩ := hdown' hu
        subst ha0
        have hw0 : w' = u.tail := hpa'.eq_of_zero
        subst hw0
        refine ⟨0, b' + 1, t.tail, ka', t.tailRay.2.key, by omega, fun _ => ⟨rfl, rfl⟩,
          fun h => absurd h ht, .nil _, ?_, fun h => absurd h (Nat.lt_irrefl 0)⟩
        have hs := DependencyDart.upStep_of_not_pos hor ht
        rw [← chain] at hs
        exact .snoc hpb' hs

/-- **A criterion for acyclicity, by orienting the links.** Suppose that every ray for `B`
has one partner, that `pos` picks exactly one end of every link, that every star has at
most one positive ray, and that the steps up, from a link's positive end to its other
end, never return. Then the dependency graph `D[Φ; B]` is acyclic.

A walk that does not go back climbs, then descends (`walk_climbs`). If it returned to
its first star, its climb and its descent, read upwards, would be two paths up from
that star to its highest star. These have one length, since the steps up never return,
and they arrive there by one ray, since a path up is determined by where it starts. But
the walk leaves that star by another ray than the one it arrived by. -/
theorem RawConstellation.UniquePartners.dependencyAcyclic_of_oriented
    (hup : Φ.UniquePartners B) (hor : Φ.Oriented B pos) (hone : Φ.AtMostOnePositive B pos)
    (hac : Φ.UpAcyclic B pos) : DependencyAcyclic Φ B := by
  intro t l hw hcycle
  obtain ⟨a, b, w, ka, kb, hab, -, -, hpa, hpb, hne⟩ := walk_climbs hup hone hor hw
  rw [hcycle] at hpb
  obtain rfl := RawConstellation.UpPath.length_eq hup hone hac hpa hpb
  have ha : 0 < a := by omega
  exact hne ha ha ((RawConstellation.UpPath.unique hup hone hpa hpb).2 ha)

/-- **So every component is a tree** (#207). -/
theorem RawConstellation.UniquePartners.treeComponent_of_oriented
    (hup : Φ.UniquePartners B) (hor : Φ.Oriented B pos) (hone : Φ.AtMostOnePositive B pos)
    (hac : Φ.UpAcyclic B pos) (N o : Nat) : Φ.TreeComponent B N o :=
  (hup.dependencyAcyclic_of_oriented hor hone hac).treeComponent N o

end Oriented

end TranscendentalSyntax.SourceStellar

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

/-! ## Iterated parents -/

namespace ProofStructure

/-- The position `k` steps below `v` along `parent?`: the conclusion of the tensor or par
link of which `v` is a premise, then that position's, and so on; `none` past a root. -/
def parentIter (p : ProofStructure n) : Nat → Fin n → Option (Fin n)
  | 0, v => some v
  | k + 1, v =>
      match p.parent? v with
      | none => none
      | some (w, _) => p.parentIter k w

theorem parentIter_succ_of_parent? {p : ProofStructure n} {v w : Fin n} {b : Branch}
    (h : p.parent? v = some (w, b)) (k : Nat) : p.parentIter (k + 1) v = p.parentIter k w := by
  show (match p.parent? v with
    | none => none
    | some (w, _) => p.parentIter k w) = _
  rw [h]

theorem parentIter_succ_of_parent?_none {p : ProofStructure n} {v : Fin n}
    (h : p.parent? v = none) (k : Nat) : p.parentIter (k + 1) v = none := by
  show (match p.parent? v with
    | none => none
    | some (w, _) => p.parentIter k w) = _
  rw [h]

/-- **Steps add up.** -/
theorem parentIter_add (p : ProofStructure n) :
    ∀ (a b : Nat) (x : Fin n), p.parentIter (a + b) x = (p.parentIter a x).bind (p.parentIter b)
  | 0, b, x => by
      rw [Nat.zero_add]
      rfl
  | a + 1, b, x => by
      rw [Nat.add_right_comm]
      cases h : p.parent? x with
      | none =>
          rw [parentIter_succ_of_parent?_none h, parentIter_succ_of_parent?_none h]
          rfl
      | some wb =>
          obtain ⟨w, b'⟩ := wb
          rw [parentIter_succ_of_parent? h, parentIter_succ_of_parent? h, parentIter_add p a b w]

/-- One step more is one parent more. -/
theorem parentIter_succ' (p : ProofStructure n) (k : Nat) (v : Fin n) :
    p.parentIter (k + 1) v = (p.parentIter k v).bind (fun w => (p.parent? w).map Prod.fst) := by
  rw [parentIter_add]
  congr 1
  funext w
  cases h : p.parent? w with
  | none => exact parentIter_succ_of_parent?_none h 0
  | some wb =>
      obtain ⟨w', b⟩ := wb
      exact parentIter_succ_of_parent? h 0

/-- A map that is injective on a list without duplicates gives a list without duplicates. -/
private theorem nodup_map_of_inj {α β : Type} {f : α → β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: l, h, hinj => by
      rw [List.nodup_cons] at h
      rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hmem => ?_, nodup_map_of_inj h.2 fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      obtain ⟨b, hb, hfb⟩ := List.mem_map.mp hmem
      have hba : b = a := hinj b (List.mem_cons_of_mem _ hb) a (List.mem_cons.mpr (Or.inl rfl)) hfb
      exact h.1 (hba ▸ hb)

/-- The premise on a side of the tensor or par link concluding at `x`, if any. -/
private def premOf (p : ProofStructure n) (b : Branch) (x : Fin n) : Fin n :=
  match p.introducer? x with
  | some l => l.premise b
  | none => x

private theorem premOf_of_introducer? {p : ProofStructure n} {x : Fin n} {l : BinaryLink n}
    (h : p.introducer? x = some l) (b : Branch) : premOf p b x = l.premise b := by
  unfold premOf
  rw [h]

variable {p : ProofStructure n}

/-- **Def 4.1 leaves no cycle of parents once every atom has an address.**

Suppose `v`'s parents come back to `v`. Every position whose parents reach `v` then has
parents at every length, so its climb never reaches a root, and it is no atom with an
address. Such positions are live and no atom, so each is the conclusion of a tensor or par
link, whose two premises have parents reaching `v` too. Each position is the premise of at
most one link, so the premises are distinct: twice as many as the positions, among them.
So there is no such position, but `v` is one. -/
theorem parentIter_ne_self (hwf : p.WellFormed = true)
    (haddr : ∀ a : Fin n, p.IsAtom a = true → (p.address? a).isSome) (v : Fin n) (m : Nat) :
    p.parentIter (m + 1) v ≠ some v := by
  classical
  intro hcyc
  have hpre : ∀ (a b : Nat) (x : Fin n), (p.parentIter (a + b) x).isSome →
      (p.parentIter a x).isSome := by
    intro a b x hab
    rw [parentIter_add] at hab
    cases hx : p.parentIter a x with
    | none => simp [hx] at hab
    | some _ => rfl
  have hv : ∀ N t, t ≤ N → (p.parentIter t v).isSome := by
    intro N
    induction N with
    | zero =>
        intro t ht
        rw [Nat.le_zero.mp ht]
        rfl
    | succ N ih =>
        intro t ht
        by_cases htN : t ≤ N
        · exact ih t htN
        · have htN' : t = N + 1 := by omega
          subst htN'
          by_cases hle : N + 1 ≤ m + 1
          · apply hpre (N + 1) (m + 1 - (N + 1)) v
            rw [show N + 1 + (m + 1 - (N + 1)) = m + 1 by omega, hcyc]
            rfl
          · rw [show N + 1 = (m + 1) + (N - m) by omega, parentIter_add, hcyc]
            exact ih (N - m) (by omega)
  have htotal : ∀ x, (∃ j, p.parentIter j x = some v) → ∀ t, (p.parentIter t x).isSome := by
    rintro x ⟨j, hj⟩ t
    by_cases htj : t ≤ j
    · apply hpre t (j - t) x
      rw [show t + (j - t) = j by omega, hj]
      rfl
    · rw [show t = j + (t - j) by omega, parentIter_add, hj]
      exact hv (t - j) (t - j) (Nat.le_refl _)
  have hclimb : ∀ (fuel : Nat) (x : Fin n) (path : List Branch),
      (∀ t, (p.parentIter t x).isSome) → p.climb fuel x path = none := by
    intro fuel
    induction fuel with
    | zero =>
        intro x path hx
        have h1 := hx 1
        cases hpx : p.parent? x with
        | none =>
            rw [parentIter_succ_of_parent?_none hpx] at h1
            simp at h1
        | some wb =>
            show (match p.parent? x with
              | none => some (x, path)
              | some _ => none) = none
            rw [hpx]
    | succ fuel ih =>
        intro x path hx
        have h1 := hx 1
        cases hpx : p.parent? x with
        | none =>
            rw [parentIter_succ_of_parent?_none hpx] at h1
            simp at h1
        | some wb =>
            obtain ⟨w, b⟩ := wb
            show (match p.parent? x with
              | none => some (x, path)
              | some (w, b) => p.climb fuel w (b :: path)) = none
            rw [hpx]
            exact ih w (b :: path) fun t => by
              rw [← parentIter_succ_of_parent? hpx]
              exact hx (t + 1)
  have hnatom : ∀ x, (∃ j, p.parentIter j x = some v) → p.IsAtom x = false := by
    intro x hx
    cases ha : p.IsAtom x with
    | false => rfl
    | true =>
        have := haddr x ha
        unfold address? at this
        simp [ha, hclimb n x [] (htotal x hx)] at this
  have hintro : ∀ x, (∃ j, p.parentIter j x = some v) → ∃ l, p.introducer? x = some l := by
    intro x hx
    have h1 := htotal x hx 1
    cases hpx : p.parent? x with
    | none =>
        rw [parentIter_succ_of_parent?_none hpx] at h1
        simp at h1
    | some wb =>
        obtain ⟨w, b⟩ := wb
        obtain ⟨l, hl, -, hlb⟩ := parent?_eq_some hpx
        have hlive : x ∈ p.live := by
          have := ((wellFormed_iff p).mp hwf).2.2.1 l hl
          cases b
          · rw [← hlb]
            exact this.2.1
          · rw [← hlb]
            exact this.2.2
        cases hi : p.introducer? x with
        | none =>
            have := isAtom_of_introducer?_eq_none hwf hlive hi
            rw [hnatom x hx] at this
            exact absurd this (by decide)
        | some l => exact ⟨l, rfl⟩
  have hprem : ∀ x, (∃ j, p.parentIter j x = some v) → ∀ b,
      p.parent? (premOf p b x) = some (x, b) ∧ ∃ j, p.parentIter j (premOf p b x) = some v := by
    intro x hx b
    obtain ⟨l, hl⟩ := hintro x hx
    obtain ⟨hlmem, hlx⟩ := introducer?_spec hl
    have hpar : p.parent? (premOf p b x) = some (x, b) := by
      rw [premOf_of_introducer? hl, parent?_premise hwf hlmem b, hlx]
    refine ⟨hpar, ?_⟩
    obtain ⟨j, hj⟩ := hx
    exact ⟨j + 1, (parentIter_succ_of_parent? hpar j).trans hj⟩
  obtain ⟨Ul, hUldef⟩ : ∃ Ul : List (Fin n),
      Ul = (List.finRange n).filter (fun x => decide (∃ j, p.parentIter j x = some v)) :=
    ⟨_, rfl⟩
  have hUl : Ul.Nodup := by
    rw [hUldef]
    exact List.filter_sublist.nodup (List.nodup_finRange n)
  have hmem : ∀ x, x ∈ Ul ↔ ∃ j, p.parentIter j x = some v := fun x => by
    rw [hUldef]
    simp [List.mem_filter, List.mem_finRange]
  have hinj : ∀ b, ∀ x ∈ Ul, ∀ y ∈ Ul, premOf p b x = premOf p b y → x = y := by
    intro b x hx y hy hxy
    have h₁ := (hprem x ((hmem x).mp hx) b).1
    have h₂ := (hprem y ((hmem y).mp hy) b).1
    rw [hxy, h₂] at h₁
    exact (congrArg Prod.fst (Option.some.inj h₁)).symm
  have hP : (Ul.map (premOf p .left) ++ Ul.map (premOf p .right)).Nodup := by
    rw [List.nodup_append]
    refine ⟨nodup_map_of_inj hUl (hinj .left), nodup_map_of_inj hUl (hinj .right), ?_⟩
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have h₁ := (hprem x ((hmem x).mp hx) .left).1
    have h₂ := (hprem y ((hmem y).mp hy) .right).1
    rw [hab, h₂] at h₁
    exact Branch.noConfusion (congrArg Prod.snd (Option.some.inj h₁))
  have hsub : Ul.map (premOf p .left) ++ Ul.map (premOf p .right) ⊆ Ul := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha <;>
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
      exact (hmem _).mpr (hprem x ((hmem x).mp hx) _).2
  have hlen := hP.length_le_of_subset hsub
  rw [List.length_append, List.length_map, List.length_map] at hlen
  have hvUl : v ∈ Ul := (hmem v).mpr ⟨0, rfl⟩
  have := List.length_pos_of_mem hvUl
  omega

end ProofStructure

/-! ## The `c`-rays of a test -/

/-- A ray of a test is **positive** when it is `+c.p_v(g·X)` for a position `v`. -/
def testPositive (n : Nat) (r : Term signature) : Prop :=
  ∃ v : Fin n, r = coloured true (located v gX)

theorem testPositive_coloured_iff (b : Bool) (w : Fin n) :
    testPositive n (coloured b (located w gX)) ↔ b = true :=
  ⟨fun ⟨_, hu⟩ => (coloured_located_inj hu).1, fun hb => ⟨w, by rw [hb]⟩⟩

namespace ProofStructure

variable {p : ProofStructure n}

/-- **The shape of a test's star**, for its `c`-rays: at most one is positive, and a
negative one at `v` beside a positive one at `v′` makes `v` a premise of the tensor or par
link concluding at `v′`. -/
def TestStarShape (p : ProofStructure n) (st : RawStar signature) : Prop :=
  (∀ (k k' : Fin st.1) (v v' : Fin n), st.2 k = coloured true (located v gX) →
      st.2 k' = coloured true (located v' gX) → k = k') ∧
    (∀ (k k' : Fin st.1) (v v' : Fin n), st.2 k = coloured false (located v gX) →
      st.2 k' = coloured true (located v' gX) → ∃ b, p.parent? v = some (v', b))

/-- The ray at a position of a two-ray star. -/
private theorem binaryStar_ray {t u r : Term signature} {k : Fin (binaryStar t u).1}
    (h : (binaryStar t u).2 k = r) : (k.val = 0 ∧ t = r) ∨ (k.val = 1 ∧ u = r) := by
  have hk := k.isLt
  change (if k.val = 0 then t else u) = r at h
  by_cases h0 : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h'] at h
    exact Or.inl ⟨h0, h⟩
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0] at h
    exact Or.inr ⟨by change k.val < 2 at hk; omega, h⟩

/-- The ray at a position of a three-ray star. -/
private theorem ternaryStar_ray {t u w r : Term signature} {k : Fin (ternaryStar t u w).1}
    (h : (ternaryStar t u w).2 k = r) :
    (k.val = 0 ∧ t = r) ∨ (k.val = 1 ∧ u = r) ∨ (k.val = 2 ∧ w = r) := by
  have hk := k.isLt
  change (if k.val = 0 then t else if k.val = 1 then u else w) = r at h
  by_cases h0 : k.val = 0
  · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h'] at h
    exact Or.inl ⟨h0, h⟩
  · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0] at h
    by_cases h1 : k.val = 1
    · rw [ite_eq_left_iff.mpr fun h' => absurd h1 h'] at h
      exact Or.inr (Or.inl ⟨h1, h⟩)
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h1] at h
      exact Or.inr (Or.inr ⟨by change k.val < 3 at hk; omega, h⟩)

/-- Two `c`-rays with distinct keys are distinct. -/
private theorem cKey_ne {a : Term signature} {b : Bool} {v : Fin n}
    (h : cKey (n := n) a ≠ some (b, v)) : a ≠ coloured b (located v gX) := fun ha =>
  h (by rw [ha]; exact cKey_coloured b v)

private theorem coloured_ne_of_bool {b b' : Bool} {v v' : Fin n} (h : b ≠ b') :
    coloured b (located v gX) ≠ coloured b' (located v' gX) := fun he =>
  h (coloured_located_inj he).1

theorem atomTestStar?_shape {p : ProofStructure n} {v₀ : Fin n} {st : RawStar signature}
    (h : p.atomTestStar? v₀ = some st) : TestStarShape p st := by
  unfold atomTestStar? at h
  cases ha : p.address? v₀ with
  | none => simp [ha] at h
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      have h' : binaryStar (colouredWith .t false (located c (pathTerm π)))
          (colouredWith .c true (located v₀ gX)) = st := by simpa [ha] using h
      subst h'
      have ht : ∀ (b : Bool) (v : Fin n),
          colouredWith .t false (located c (pathTerm π)) ≠ coloured b (located v gX) :=
        fun b v => cKey_ne (by rw [cKey_t]; simp)
      refine ⟨fun k k' v v' hk hk' => ?_, fun k k' v v' hk _ => ?_⟩
      · rcases binaryStar_ray hk with ⟨-, h⟩ | ⟨hk1, -⟩
        · exact absurd h (ht _ _)
        · rcases binaryStar_ray hk' with ⟨-, h⟩ | ⟨hk1', -⟩
          · exact absurd h (ht _ _)
          · exact Fin.ext (hk1.trans hk1'.symm)
      · rcases binaryStar_ray hk with ⟨-, h⟩ | ⟨-, h⟩
        · exact absurd h (ht _ _)
        · exact absurd h (coloured_ne_of_bool (by decide))

theorem tensorTestStar_shape (hwf : p.WellFormed = true) {l : BinaryLink n}
    (hl : l ∈ p.tensors) : TestStarShape p (tensorTestStar l) := by
  have hlm : l ∈ p.tensors ++ p.pars := List.mem_append_left _ hl
  refine ⟨fun k k' v v' hk hk' => ?_, fun k k' v v' hk hk' => ?_⟩
  · rcases ternaryStar_ray hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hk2, -⟩
    · exact absurd h (coloured_ne_of_bool (by decide))
    · exact absurd h (coloured_ne_of_bool (by decide))
    · rcases ternaryStar_ray hk' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨hk2', -⟩
      · exact absurd h (coloured_ne_of_bool (by decide))
      · exact absurd h (coloured_ne_of_bool (by decide))
      · exact Fin.ext (hk2.trans hk2'.symm)
  · have hv' : v' = l.principal := by
      rcases ternaryStar_ray hk' with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h (coloured_ne_of_bool (by decide))
      · exact absurd h (coloured_ne_of_bool (by decide))
      · exact (coloured_located_inj h).2.symm
    subst hv'
    rcases ternaryStar_ray hk with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · obtain rfl := (coloured_located_inj h).2
      exact ⟨.left, parent?_premise hwf hlm .left⟩
    · obtain rfl := (coloured_located_inj h).2
      exact ⟨.right, parent?_premise hwf hlm .right⟩
    · exact absurd h (coloured_ne_of_bool (by decide))

theorem parTestStars_shape (hwf : p.WellFormed = true) {l : BinaryLink n}
    (hl : l ∈ p.pars) (right : Bool) : ∀ st ∈ parTestStars l right, TestStarShape p st := by
  have hlm : l ∈ p.tensors ++ p.pars := List.mem_append_right _ hl
  have hunary : ∀ a : Term signature, (∀ v, a ≠ coloured true (located v gX)) →
      TestStarShape p (unaryStar a) := fun a ha =>
    ⟨fun k _ v _ hk _ => absurd hk (ha v), fun _ k' _ v' _ hk' => absurd hk' (ha v')⟩
  have hbinary : ∀ b : Branch, TestStarShape p
      (binaryStar (coloured false (located (l.premise b) gX))
        (coloured true (located l.principal gX))) := by
    intro b
    refine ⟨fun k k' v v' hk hk' => ?_, fun k k' v v' hk hk' => ?_⟩
    · rcases binaryStar_ray hk with ⟨-, h⟩ | ⟨hk1, -⟩
      · exact absurd h (coloured_ne_of_bool (by decide))
      · rcases binaryStar_ray hk' with ⟨-, h⟩ | ⟨hk1', -⟩
        · exact absurd h (coloured_ne_of_bool (by decide))
        · exact Fin.ext (hk1.trans hk1'.symm)
    · rcases binaryStar_ray hk' with ⟨-, h⟩ | ⟨-, h⟩
      · exact absurd h (coloured_ne_of_bool (by decide))
      · obtain rfl := (coloured_located_inj h).2
        rcases binaryStar_ray hk with ⟨-, h⟩ | ⟨-, h⟩
        · obtain rfl := (coloured_located_inj h).2
          exact ⟨b, parent?_premise hwf hlm b⟩
        · exact absurd h (coloured_ne_of_bool (by decide))
  intro st hst
  unfold parTestStars at hst
  cases right
  · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact hbinary .left
    · exact hunary _ fun v => coloured_ne_of_bool (by decide)
  · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hst
    rcases hst with rfl | rfl
    · exact hunary _ fun v => coloured_ne_of_bool (by decide)
    · exact hbinary .right

theorem conclusionTestStar_shape (w : Fin n) : TestStarShape p (conclusionTestStar w) := by
  have hplain : ∀ (b : Bool) (v : Fin n), located w X ≠ coloured b (located v gX) :=
    fun b v => cKey_ne (by
      rw [cKey_plain (plainTerm_located w plainTerm_X)]
      simp)
  have hnot : ∀ (k : Fin (conclusionTestStar w).1) (v : Fin n),
      (conclusionTestStar w).2 k ≠ coloured true (located v gX) := by
    intro k v hk
    rcases binaryStar_ray hk with ⟨-, h⟩ | ⟨-, h⟩
    · exact coloured_ne_of_bool (by decide) h
    · exact hplain _ _ h
  exact ⟨fun k _ v _ hk _ => absurd hk (hnot k v), fun _ k' _ v' _ hk' => absurd hk' (hnot k' v')⟩

/-- **A cut star has the shape of a test's star** (#221's `TestStarShape`): it has no `c`-ray
`±c.p_v(g·X)`. -/
theorem cutStar_shape (e : Edge n) : TestStarShape p (cutStar e) := by
  have hne : ∀ (k : Fin (cutStar e).1) (b : Bool) (v : Fin n),
      (cutStar e).2 k ≠ coloured b (located v gX) := by
    intro k b v hk
    change (if k.val = 0 then coloured false (located e.1 X)
      else coloured false (located e.2 X)) = coloured b (located v gX) at hk
    by_cases h0 : k.val = 0
    · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h'] at hk
      exact coloured_gX_ne_X hk.symm
    · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0] at hk
      exact coloured_gX_ne_X hk.symm
  exact ⟨fun k _ v _ hk _ => absurd hk (hne k true v),
    fun k _ v _ hk _ => absurd hk (hne k false v)⟩

/-- **Every star of the test of a well-formed structure has that shape**, cuts allowed. -/
theorem test?_shape_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ st ∈ L, TestStarShape p st := by
  obtain ⟨-, atoms, hatoms, rfl⟩ := test?_stars h
  refine ⟨_, rfl, fun st hst => ?_⟩
  simp only [List.mem_append, List.mem_map, List.mem_flatMap] at hst
  rcases hst with (((hs | ⟨l, hl, rfl⟩) | ⟨lc, hlc, hs⟩) | ⟨w, -, rfl⟩) | ⟨e, -, rfl⟩
  · obtain ⟨v, -, hv⟩ := List.exists_of_mapM_eq_some hatoms st hs
    exact atomTestStar?_shape hv
  · exact tensorTestStar_shape hwf hl
  · exact parTestStars_shape hwf (List.of_mem_zip hlc).1 lc.2 st hs
  · exact conclusionTestStar_shape w
  · exact cutStar_shape e

/-- **Every star of the test of a well-formed cut-free structure has that shape**: the case
`p.cuts = []` of `test?_shape_withCuts`. -/
theorem test?_shape (hwf : p.WellFormed = true) (_hcut : p.cuts = []) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ st ∈ L, TestStarShape p st :=
  test?_shape_withCuts hwf h

/-- **No star of a test has a cut star's ray beside a positive ray**: a cut star has no
positive ray, and the other stars have no cut star's ray. -/
def NoCutBesidePositive (st : RawStar signature) : Prop :=
  ∀ (k k' : Fin st.1) (w v : Fin n), st.2 k = coloured false (located w X) →
    st.2 k' = coloured true (located v gX) → False

theorem test?_noCutBesidePositive {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) :
    ∃ L : List (RawStar signature), Φ = RawConstellation.ofList L ∧
      ∀ st ∈ L, NoCutBesidePositive (n := n) st := by
  have hfree : ∀ st : RawStar signature, CutFreeTestStar (n := n) st →
      NoCutBesidePositive (n := n) st := fun st hst k _ w _ hk _ =>
    (hst k).not_cutRay (hk ▸ cutRay_X w)
  exact test?_forall (fun _ _ hv => hfree _ (atomTestStar?_cutFree hv))
    (fun _ => hfree _ (cutFreeTestStar_ternary (cutFreeTestRay_c false _)
      (cutFreeTestRay_c false _) (cutFreeTestRay_c true _)))
    (fun l b st hs => hfree _ (parTestStars_cutFree l b st hs))
    (fun v => hfree _ (cutFreeTestStar_binary (cutFreeTestRay_c false v)
      (Or.inr (Or.inr (plainTerm_located v plainTerm_X)))))
    (fun e _ _ k' _ v _ hk' => by
      change (if k'.val = 0 then coloured false (located e.1 X)
        else coloured false (located e.2 X)) = coloured true (located v gX) at hk'
      by_cases h0 : k'.val = 0
      · rw [ite_eq_left_iff.mpr fun h' => absurd h0 h'] at hk'
        exact coloured_gX_ne_X hk'.symm
      · rw [ite_eq_right_iff.mpr fun h' => absurd h' h0] at hk'
        exact coloured_gX_ne_X hk'.symm)
    h

/-- Two positive rays at one star of a test are at one position. -/
private theorem pos_pos_index {L : List (RawStar signature)}
    (hL : ∀ st ∈ L, TestStarShape p st) {i : Nat}
    (r s : IndexedRay (RawConstellation.ofList L) i) {v v' : Fin n}
    (hr : r.value = coloured true (located v gX)) (hs : s.value = coloured true (located v' gX)) :
    r.index.val = s.index.val := by
  cases r with
  | mk nr str hr' kr =>
      cases s with
      | mk ns sts hs' ks =>
          have hst : (⟨nr, str⟩ : RawStar signature) = ⟨ns, sts⟩ :=
            Option.some.inj (hr'.symm.trans hs')
          cases hst
          have hmem : (⟨nr, str⟩ : RawStar signature) ∈ L := List.mem_of_getElem? hr'
          exact congrArg Fin.val ((hL _ hmem).1 kr ks v v' hr hs)

/-- A negative ray at `w` and a positive ray at `v′`, at one star of a test, make `w` a
premise of the link concluding at `v′`. -/
private theorem neg_pos_parent {L : List (RawStar signature)}
    (hL : ∀ st ∈ L, TestStarShape p st) {i : Nat}
    (s r : IndexedRay (RawConstellation.ofList L) i) {w v' : Fin n}
    (hs : s.value = coloured false (located w gX)) (hr : r.value = coloured true (located v' gX)) :
    ∃ b, p.parent? w = some (v', b) := by
  cases s with
  | mk ns sts hs' ks =>
      cases r with
      | mk nr str hr' kr =>
          have hst : (⟨ns, sts⟩ : RawStar signature) = ⟨nr, str⟩ :=
            Option.some.inj (hs'.symm.trans hr')
          cases hst
          have hmem : (⟨ns, sts⟩ : RawStar signature) ∈ L := List.mem_of_getElem? hs'
          exact (hL _ hmem).2 ks kr w v' hs hr

/-- A cut star's ray and a positive ray are never at one star of a test. -/
private theorem cut_pos_false {L : List (RawStar signature)}
    (hL : ∀ st ∈ L, NoCutBesidePositive (n := n) st) {i : Nat}
    (s r : IndexedRay (RawConstellation.ofList L) i) {w v : Fin n}
    (hs : s.value = coloured false (located w X)) (hr : r.value = coloured true (located v gX)) :
    False := by
  cases s with
  | mk ns sts hs' ks =>
      cases r with
      | mk nr str hr' kr =>
          have hst : (⟨ns, sts⟩ : RawStar signature) = ⟨nr, str⟩ :=
            Option.some.inj (hs'.symm.trans hr')
          cases hst
          exact hL _ (List.mem_of_getElem? hs') ks kr w v hs hr

/-- `test?` succeeded, so **every atom has an address**. -/
theorem test?_address {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) {a : Fin n} (ha : p.IsAtom a = true) :
    (p.address? a).isSome := by
  obtain ⟨-, atoms, hatoms, -⟩ := test?_stars h
  have hmem : a ∈ p.axioms.flatMap (fun e => [e.1, e.2]) := by
    unfold IsAtom at ha
    obtain ⟨e, he, hea⟩ := List.any_eq_true.mp ha
    refine List.mem_flatMap.mpr ⟨e, he, ?_⟩
    simp only [Bool.or_eq_true, beq_iff_eq] at hea
    rcases hea with h | h <;> simp [h]
  obtain ⟨st, hst⟩ := List.mapM_some_of_mem hatoms hmem
  unfold atomTestStar? at hst
  cases hadd : p.address? a with
  | none => simp [hadd] at hst
  | some _ => rfl

/-- **Links in a test are oriented** by their positive ends, `+c.p_v(g·X)`, cuts allowed: a
link joins `±c.p_v(g·X)` to `∓c.p_v(g·X)`, or `+c.p_v(g·X)` to a cut star's `−c.p_v(X)`. -/
theorem test?_oriented_withCuts {choices : List Bool} {Φ : RawConstellation signature}
    (h : p.test? choices = some Φ) : Φ.Oriented selectC (testPositive n) := by
  obtain ⟨L, rfl, hL⟩ := test?_cutTestRay h
  intro i j r s hd
  have hX : ∀ w : Fin n, ¬ testPositive n (coloured false (located w X)) :=
    fun w ⟨_, hu⟩ => coloured_gX_ne_X hu.symm
  rcases (ofList_cutTestRay hL r).of_selectC hd.1 with ⟨b, v, hrv⟩ | ⟨v, hrv⟩ <;>
    rcases (ofList_cutTestRay hL s).of_selectC hd.2.1 with ⟨b', v', hsv⟩ | ⟨v', hsv⟩
  · rw [hrv, hsv] at hd ⊢
    obtain ⟨rfl, -⟩ := eq_not_of_dual_located hd
    rw [testPositive_coloured_iff, testPositive_coloured_iff]
    cases b <;> simp
  · rw [hrv, hsv] at hd ⊢
    obtain ⟨hb, -⟩ := eq_not_of_dual_located hd
    rw [testPositive_coloured_iff]
    cases b
    · exact absurd hb (by decide)
    · exact ⟨fun _ => hX v', fun _ => rfl⟩
  · rw [hrv, hsv] at hd ⊢
    obtain ⟨hb', -⟩ := eq_not_of_dual_located hd
    rw [testPositive_coloured_iff, hb']
    exact ⟨fun h' => absurd h' (hX v), fun h' => absurd rfl h'⟩
  · rw [hrv, hsv] at hd
    exact absurd hd (not_dual_X_X v v')

/-- **Links in a cut-free test are oriented** by their positive ends: the case `p.cuts = []`
of `test?_oriented_withCuts`. -/
theorem test?_oriented (_hcut : p.cuts = []) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.Oriented selectC (testPositive n) :=
  test?_oriented_withCuts h

/-- **At most one positive ray at each star of a test**, cuts allowed. -/
theorem test?_atMostOnePositive_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.AtMostOnePositive selectC (testPositive n) := by
  obtain ⟨L, rfl, hL⟩ := test?_shape_withCuts hwf h
  intro i r s _ _ hr hs
  obtain ⟨v, hrv⟩ := hr
  obtain ⟨v', hsv⟩ := hs
  exact pos_pos_index hL r s hrv hsv

/-- **At most one positive ray at each star of a cut-free test**: the case `p.cuts = []` of
`test?_atMostOnePositive_withCuts`. -/
theorem test?_atMostOnePositive (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.AtMostOnePositive selectC (testPositive n) :=
  test?_atMostOnePositive_withCuts hwf h

/-- **The steps up in a test never return**, cuts allowed. A step up from a star's positive
ray `+c.p_v(g·X)` arrives at `−c.p_v(g·X)` or at a cut star's `−c.p_v(X)`; a cut star has no
positive ray, so no step up leaves it, and the steps up follow the parents of positions as
in the cut-free case (#221). -/
theorem test?_upAcyclic_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.UpAcyclic selectC (testPositive n) := by
  obtain ⟨L, hΦ, hL⟩ := test?_shape_withCuts hwf h
  obtain ⟨L', hΦ', hL'⟩ := test?_cutTestRay h
  obtain ⟨L'', hΦ'', hL''⟩ := test?_noCutBesidePositive h
  have hLL : L' = L := List.ext_getElem? fun i => congrFun (hΦ'.symm.trans hΦ) i
  have hLL' : L'' = L := List.ext_getElem? fun i => congrFun (hΦ''.symm.trans hΦ) i
  subst hLL
  have hcut : ∀ st ∈ L', NoCutBesidePositive (n := n) st :=
    fun st hst => hL'' st (by rw [hLL']; exact hst)
  have haddr : ∀ a : Fin n, p.IsAtom a = true → (p.address? a).isSome :=
    fun a ha => test?_address h ha
  subst hΦ'
  have hneg : ∀ {j : Nat} (s : IndexedRay (RawConstellation.ofList L') j) {v : Fin n},
      Dual selectC (coloured true (located v gX)) s.value →
        s.value = coloured false (located v gX) ∨ s.value = coloured false (located v X) := by
    intro j s v hd
    rcases (ofList_cutTestRay hL' s).of_selectC hd.2.1 with ⟨b', v', hs⟩ | ⟨v', hs⟩
    · rw [hs] at hd ⊢
      obtain ⟨hb, hv⟩ := eq_not_of_dual_located hd
      rw [hb, hv]
      exact Or.inl rfl
    · rw [hs] at hd ⊢
      obtain ⟨-, hv⟩ := eq_not_of_dual_located hd
      rw [hv]
      exact Or.inr rfl
  have inv : ∀ {x m y : Nat} {k : Nat × Nat},
      (RawConstellation.ofList L').UpPath selectC (testPositive n) x m y k → 0 < m →
        ∃ (v₀ w : Fin n) (r₀ : IndexedRay (RawConstellation.ofList L') x)
          (s : IndexedRay (RawConstellation.ofList L') y),
          r₀.value = coloured true (located v₀ gX) ∧ p.parentIter (m - 1) v₀ = some w ∧
            s.key = k ∧ (s.value = coloured false (located w gX) ∨
              s.value = coloured false (located w X)) := by
    intro x m y k hp
    induction hp with
    | nil => exact fun h0 => absurd h0 (Nat.lt_irrefl 0)
    | @snoc m y z k₀ k hp hs ih =>
        intro _
        obtain ⟨r, s, ⟨v, hrv⟩, hd, hsk⟩ := hs
        have hsv := hneg s (hrv ▸ hd)
        by_cases hm : m = 0
        · subst hm
          obtain rfl := hp.eq_of_zero
          exact ⟨v, v, r, s, hrv, rfl, hsk, hsv⟩
        · obtain ⟨v₀, w, r₀, s₀, hr₀, hiter, -, hs₀⟩ := ih (Nat.pos_of_ne_zero hm)
          rcases hs₀ with hs₀ | hs₀
          · obtain ⟨b, hb⟩ := neg_pos_parent hL s₀ r hs₀ hrv
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            refine ⟨v₀, v, r₀, s, hr₀, ?_, hsk, hsv⟩
            rw [show m' + 1 + 1 - 1 = m' + 1 by omega, parentIter_succ']
            rw [show m' + 1 - 1 = m' by omega] at hiter
            rw [hiter]
            simp [hb]
          · exact (cut_pos_false hcut s₀ r hs₀ hrv).elim
  intro x m k hp
  obtain ⟨v₀, w, r₀, s, hr₀, hiter, -, hs⟩ := inv hp (Nat.succ_pos m)
  rcases hs with hs | hs
  · obtain ⟨b, hb⟩ := neg_pos_parent hL s r₀ hs hr₀
    apply parentIter_ne_self hwf haddr v₀ m
    rw [parentIter_succ']
    rw [show m + 1 - 1 = m by omega] at hiter
    rw [hiter]
    simp [hb]
  · exact cut_pos_false hcut s r₀ hs hr₀

/-- **The steps up in a cut-free test never return**: the case `p.cuts = []` of
`test?_upAcyclic_withCuts`. -/
theorem test?_upAcyclic (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    Φ.UpAcyclic selectC (testPositive n) :=
  test?_upAcyclic_withCuts hwf h

/-- **The dependency graph of a test is acyclic** for `{±c}`, cuts allowed: by #221's
oriented criterion, with the unique partners above. -/
theorem test?_dependencyAcyclic_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    DependencyAcyclic Φ selectC :=
  RawConstellation.UniquePartners.dependencyAcyclic_of_oriented
    (test?_uniquePartners_withCuts hwf h) (test?_oriented_withCuts h)
    (test?_atMostOnePositive_withCuts hwf h) (test?_upAcyclic_withCuts hwf h)

/-- **The dependency graph of a test is acyclic** for `{±c}`, for a well-formed cut-free
structure: the case `p.cuts = []` of `test?_dependencyAcyclic_withCuts`. -/
theorem test?_dependencyAcyclic (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ : RawConstellation signature} (h : p.test? choices = some Φ) :
    DependencyAcyclic Φ selectC :=
  test?_dependencyAcyclic_withCuts hwf h

/-- **So every component of a test is a tree** (#207's `TreeComponent`), cuts allowed. -/
theorem test?_treeComponent_withCuts (hwf : p.WellFormed = true) {choices : List Bool}
    {Φ : RawConstellation signature} (h : p.test? choices = some Φ) (N o : Nat) :
    Φ.TreeComponent selectC N o :=
  (test?_dependencyAcyclic_withCuts hwf h).treeComponent N o

/-- **So every component of a cut-free test is a tree** (#207's `TreeComponent`): the case
`p.cuts = []` of `test?_treeComponent_withCuts`. -/
theorem test?_treeComponent (hwf : p.WellFormed = true) (_hcut : p.cuts = [])
    {choices : List Bool} {Φ : RawConstellation signature} (h : p.test? choices = some Φ)
    (N o : Nat) : Φ.TreeComponent selectC N o :=
  test?_treeComponent_withCuts hwf h N o

end ProofStructure

end TranscendentalSyntax.MLL
