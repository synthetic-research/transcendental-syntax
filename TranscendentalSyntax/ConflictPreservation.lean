import TranscendentalSyntax.LocatedSwitchingConnectivity

/-!
# Conflict preservation, an abstract principle

**The setting.** Cells `c : Nat`, each with occurrences `(c, p)`. An occurrence has a sign and a
payload (`occ c p = some (s, x)`). Links join occurrences (`link`, meant symmetric: it is read in
both orientations). An occurrence is *free* when no link starts at it (`CellFree`). A cell is
*polar* when two of its occurrences have opposite signs and one payload (`PolarCell`). The links
identify the payloads of their two ends (`LinkIdent`, the equivalence that they generate).

**The principle** (`polar_free_pair`). Let the cells of a list meet a counting condition
(`CountForest`: no repeated cell, a list covering the links from the listed cells, and fewer
entries than cells), and let the links join occurrences of opposite signs. If every listed cell is
polar, two free occurrences among the listed cells have opposite signs and identified payloads. The
condition is sufficient, not a definition of a tree: a tree component meets it, but not only one,
as a cycle beside an isolated polar cell also does. The free pair is somewhere among the listed
cells, not one in each component. No formulas, no count of leaves and no unification enter. The
proof counts.
- If each cell had a *bad* occurrence linked to one that is not bad, the links of the bad
  occurrences of different cells would be different, as one link with two bad ends would join a bad
  occurrence to a bad one; so there would be at least as many listed links as cells
  (`goodCell_of_countForest`).
- A sign for each class of payloads that the free occurrences agree with would make one end of each
  link bad and the other not, and an occurrence of each polar cell bad; so there is none
  (`no_agreeing_colouring`).
- So the class of some free occurrence does not take its sign (`exists_free_pair`,
  `exists_free_pair_ident`).

The last two steps use the forest only through the good-cell property (`GoodCell`). Acyclicity gives
it too: for the stars that a star reaches in a constellation with bounded support whose dependency
graph is acyclic, by a walk that never goes back (`exists_good_star`, with the pigeonhole
`not_bounded_of_injective`; `goodCell_of_dependencyAcyclic`).

**Each hypothesis is needed.**
- The forest: two polar cells linked twice (`cycle_counterexample`).
- Opposite signs on the links: one link between two positive occurrences
  (`sameSign_counterexample`).
- Polar cells: one cell with one occurrence (`unpolar_counterexample`).

Not needed: that an occurrence is in at most one link, which no statement here asks and the counting
does not use; nor that the payloads are variables, or that the links only identify them.
`exists_free_pair` holds for any payloads and any valuation that gives the two ends of each link one
value, such as the substitution of a unifier. What variables add is that the common value of the
free pair is a variable. [hand] Without them it need not be: in the cells `[+u(x), −v(x), +w(x·c)]`
and `[+u'(y), −v'(y), −w(d·y)]`, linked at `w`, with `c` and `d` constants, the unifier sends `x` to
`d` and `y` to `c`; the free pairs with one value are `+u, −v` at `d` and `+u', −v'` at `c`, and
neither is at a variable.

**The bridge to the localised stellar model** [hand, not formalised]. The model's
`polar_frozenContraction` (`LocalisedStellar.SignTestedCut`, in `Experiments`, since layer 15c of
#58's promotion) shows that the frozen contraction of a forest of polar conflicts with variable
payloads is one, when every ray at the cut is linked. It is this principle once five facts of the
stellar setting are added: the stars of the frozen contraction are the components; each star's rays
are the free rays of its component under its principal substitution, frozen at the cut; that
substitution solves the links, so it gives the two ends of each link one value; it sends variables
to variables when the payloads are variables, so the common value of the free pair is a variable;
and every ray at the cut is linked, so a free ray is not frozen and keeps its sign. The forest is
`goodCell_of_dependencyAcyclic`. This bridge is stated (#58, issuecomment-7159624681), not proved.
The direct proof of that closure is not refactored through the abstract theorem:
`polar_frozenContraction` keeps its own stellar argument, which uses `exists_good_star` from here
but not `polar_free_pair`.

**Its place.** Public theory (role P) in the main library, as a theorem that other results cite:
combinatorics of cells and links, independent of formulas and of the model, with its instance for
the library's dependency graphs. New mathematics, not in the sources. No `hMGU`.

**Changes from the research proofs.** The statements and proofs of the probe
`Probe/ConflictPreservation.lean`, and `not_bounded_of_injective` and `exists_good_star` of
`Probe/PolycategoryGraded.lean`, of branch `research/c3-v0-profiles` at 2a1c06f (the same files at
`research/c3-v0-multiplicative` 97f7640), unchanged but for the namespace:
`TranscendentalSyntax.ConflictPreservation` for the probe's
`TranscendentalSyntax.MLL.ProbeMultiplicative`, so that their generic names stay out of
`TranscendentalSyntax`.
-/

namespace TranscendentalSyntax.ConflictPreservation

/-! ## The setting -/

section Setting

variable {α : Type} (occ : Nat → Nat → Option (Bool × α)) (link : Nat × Nat → Nat × Nat → Prop)

/-- **A free occurrence**: no link starts at it. -/
def CellFree (a : Nat × Nat) : Prop := ∀ b, ¬ link a b

/-- **A polar cell**: two of its occurrences have opposite signs and one payload. -/
def PolarCell (c : Nat) : Prop :=
  ∃ (p p' : Nat) (s : Bool) (x : α), occ c p = some (s, x) ∧ occ c p' = some (!s, x)

/-- **The good-cell property of a set `C` of cells**: if each bad occurrence of a cell of `C` is
linked to an occurrence that is not bad, some cell of `C` has no bad occurrence. -/
def GoodCell (C : Nat → Prop) : Prop :=
  ∀ Bad : Nat × Nat → Prop, (∀ a, C a.1 → Bad a → ∃ b, link a b ∧ ¬ Bad b) →
    ∃ c, C c ∧ ∀ p, ¬ Bad (c, p)

/-- **A tree, in its counting form**: the cells of a list with no repetition, and a list of links
in which each link from one of them appears in one orientation at least, with fewer links than
cells. For a connected set of cells this is being a tree [hand, the count of a tree]. -/
def CountForest (cs : List Nat) : Prop :=
  cs.Nodup ∧ ∃ ls : List ((Nat × Nat) × (Nat × Nat)),
    (∀ a b, link a b → a.1 ∈ cs → (a, b) ∈ ls ∨ (b, a) ∈ ls) ∧ ls.length < cs.length

/-- **The identification of payloads by the links**: the equivalence on (cell, payload) generated
by the two ends of each link. -/
inductive LinkIdent : Nat × α → Nat × α → Prop
  | link {a b : Nat × Nat} {s s' : Bool} {x x' : α} : link a b → occ a.1 a.2 = some (s, x) →
      occ b.1 b.2 = some (s', x') → LinkIdent (a.1, x) (b.1, x')
  | refl (u : Nat × α) : LinkIdent u u
  | symm {u w : Nat × α} : LinkIdent u w → LinkIdent w u
  | trans {u w z : Nat × α} : LinkIdent u w → LinkIdent w z → LinkIdent u z

end Setting

/-! ## The counting proof of the good-cell property -/

section Counting

variable {α : Type} {link : Nat × Nat → Nat × Nat → Prop}

/-- **A tree has the good-cell property.** If every cell of `cs` had a bad occurrence, each linked
to one that is not bad, the link of a bad occurrence of each cell would be a different link: one
link with bad occurrences of two cells at its ends would join a bad one to a bad one. So there would
be as many links as cells. -/
theorem goodCell_of_countForest {cs : List Nat} (h : CountForest link cs) :
    GoodCell link (· ∈ cs) := by
  classical
  obtain ⟨hnd, ls, hls, hlen⟩ := h
  intro Bad hbad
  refine Classical.byContradiction fun hno => ?_
  have hcell : ∀ c ∈ cs, ∃ e, e ∈ ls ∧ ∃ p b, Bad (c, p) ∧ ¬ Bad b ∧
      (e = ((c, p), b) ∨ e = (b, (c, p))) := by
    intro c hc
    obtain ⟨p, hp⟩ : ∃ p, Bad (c, p) :=
      Classical.byContradiction fun h' => hno ⟨c, hc, fun p hp => h' ⟨p, hp⟩⟩
    obtain ⟨b, hl, hb⟩ := hbad (c, p) hc hp
    rcases hls (c, p) b hl hc with he | he
    · exact ⟨_, he, p, b, hp, hb, .inl rfl⟩
    · exact ⟨_, he, p, b, hp, hb, .inr rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : Nat → (Nat × Nat) × (Nat × Nat), ∀ c ∈ cs, f c ∈ ls ∧ ∃ p b,
      Bad (c, p) ∧ ¬ Bad b ∧ (f c = ((c, p), b) ∨ f c = (b, (c, p))) :=
    ⟨fun c => if hc : c ∈ cs then Classical.choose (hcell c hc) else ((0, 0), (0, 0)),
      fun c hc => by
        simp only [hc, ↓reduceDIte]
        exact Classical.choose_spec (hcell c hc)⟩
  -- one link for each cell, different for different cells
  have hinj : ∀ c ∈ cs, ∀ c' ∈ cs, f c = f c' → c = c' := by
    intro c hc c' hc' e
    obtain ⟨-, p, b, hp, hb, he⟩ := hf c hc
    obtain ⟨-, p', b', hp', hb', he'⟩ := hf c' hc'
    rw [e] at he
    rcases he with he | he <;> rcases he' with he' | he' <;> rw [he] at he' <;>
      simp only [Prod.mk.injEq] at he'
    · exact he'.1.1
    · exact absurd (he'.2 ▸ hp') hb
    · exact absurd (he'.1 ▸ hp') hb
    · exact he'.2.1
  have hnd' : (cs.map f).Nodup :=
    List.pairwise_map.mpr (hnd.imp_of_mem fun ha hb hab e => hab (hinj _ ha _ hb e))
  have hsub : cs.map f ⊆ ls := fun e he => by
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact (hf c hc).1
  have := hnd'.length_le_of_subset hsub
  rw [List.length_map] at this
  omega

end Counting

/-! ## The principle -/

section Principle

variable {α β : Type} {occ : Nat → Nat → Option (Bool × α)} {link : Nat × Nat → Nat × Nat → Prop}
  {C : Nat → Prop}

theorem bool_contra {s s' k k' : Bool} (h₁ : s ≠ s') (h₂ : k = k') (h₃ : k ≠ s) (h₄ : k' ≠ s') :
    False := by
  revert h₁ h₂ h₃ h₄
  cases s <;> cases s' <;> cases k <;> cases k' <;> decide

/-- **No colouring of the payloads agrees with the free occurrences and the links**, on a set of
polar cells with the good-cell property, when links join occurrences of opposite signs. An
occurrence is bad when its sign is not its payload's colour. A bad occurrence is not free, and the
other end of its link, of the opposite sign and the same colour, is not bad. So some cell has no bad
occurrence, but one of the two occurrences of its polar pair is bad. -/
theorem no_agreeing_colouring (hC : GoodCell link C)
    (hopp : ∀ {a b : Nat × Nat} {s s' : Bool} {x x' : α}, link a b →
      occ a.1 a.2 = some (s, x) → occ b.1 b.2 = some (s', x') → s ≠ s')
    (hpolar : ∀ c, C c → PolarCell occ c) (κ : Nat → α → Bool)
    (hκ : ∀ {a b : Nat × Nat} {s s' : Bool} {x x' : α}, link a b →
      occ a.1 a.2 = some (s, x) → occ b.1 b.2 = some (s', x') → κ a.1 x = κ b.1 x')
    (hfree : ∀ {a : Nat × Nat} {s : Bool} {x : α}, C a.1 → CellFree link a →
      occ a.1 a.2 = some (s, x) → κ a.1 x = s) : False := by
  obtain ⟨c, hc, hgood⟩ := hC (fun a => ∃ s x, occ a.1 a.2 = some (s, x) ∧ κ a.1 x ≠ s)
    fun a ha ⟨s, x, hx, hne⟩ => by
      obtain ⟨b, hl⟩ : ∃ b, link a b := Classical.byContradiction fun h =>
        hne (hfree ha (fun b hb => h ⟨b, hb⟩) hx)
      exact ⟨b, hl, fun ⟨s', x', hy, hne'⟩ => bool_contra (hopp hl hx hy) (hκ hl hx hy) hne hne'⟩
  obtain ⟨p, p', s, x, hp, hp'⟩ := hpolar c hc
  by_cases hks : κ c x = s
  · exact hgood p' ⟨!s, x, hp', by rw [hks]; cases s <;> decide⟩
  · exact hgood p ⟨s, x, hp, hks⟩

/-- **Two free occurrences of opposite signs with one value**, for any valuation `v` of the payloads
that gives the two ends of each link one value: otherwise the value of a free occurrence would take
its sign, a colouring that cannot exist (`no_agreeing_colouring`). -/
theorem exists_free_pair (hC : GoodCell link C)
    (hopp : ∀ {a b : Nat × Nat} {s s' : Bool} {x x' : α}, link a b →
      occ a.1 a.2 = some (s, x) → occ b.1 b.2 = some (s', x') → s ≠ s')
    (hpolar : ∀ c, C c → PolarCell occ c) (v : Nat → α → β)
    (hv : ∀ {a b : Nat × Nat} {s s' : Bool} {x x' : α}, link a b →
      occ a.1 a.2 = some (s, x) → occ b.1 b.2 = some (s', x') → v a.1 x = v b.1 x') :
    ∃ (a b : Nat × Nat) (s : Bool) (x y : α), C a.1 ∧ C b.1 ∧ CellFree link a ∧
      CellFree link b ∧ occ a.1 a.2 = some (s, x) ∧ occ b.1 b.2 = some (!s, y) ∧
      v a.1 x = v b.1 y := by
  classical
  refine Classical.byContradiction fun hno => ?_
  let Pre : β → Bool → Prop := fun w s => ∃ a x, C a.1 ∧ CellFree link a ∧
    occ a.1 a.2 = some (s, x) ∧ v a.1 x = w
  obtain ⟨κ, hκ⟩ : ∃ κ : β → Bool, ∀ w, κ w = if h : ∃ s, Pre w s then h.choose else true :=
    ⟨_, fun _ => rfl⟩
  refine no_agreeing_colouring hC hopp hpolar (fun c x => κ (v c x))
    (fun hl hx hy => congrArg κ (hv hl hx hy)) fun {a s x} ha hf hx => ?_
  have h : ∃ s, Pre (v a.1 x) s := ⟨s, a, x, ha, hf, hx, rfl⟩
  show κ (v a.1 x) = s
  rw [hκ, dite_eq_left h]
  obtain ⟨a', x', ha', hf', hx', hv'⟩ := h.choose_spec
  refine Classical.byContradiction fun hs =>
    hno ⟨a, a', s, x, x', ha, ha', hf, hf', hx, ?_, hv'.symm⟩
  have e : h.choose = !s := by
    revert hs
    cases h.choose <;> cases s <;> decide
  rw [← e]
  exact hx'

/-- **Two free occurrences of opposite signs with identified payloads**: `exists_free_pair` for the
classes of the identification. -/
theorem exists_free_pair_ident (hC : GoodCell link C)
    (hopp : ∀ {a b : Nat × Nat} {s s' : Bool} {x x' : α}, link a b →
      occ a.1 a.2 = some (s, x) → occ b.1 b.2 = some (s', x') → s ≠ s')
    (hpolar : ∀ c, C c → PolarCell occ c) :
    ∃ (a b : Nat × Nat) (s : Bool) (x y : α), C a.1 ∧ C b.1 ∧ CellFree link a ∧
      CellFree link b ∧ occ a.1 a.2 = some (s, x) ∧ occ b.1 b.2 = some (!s, y) ∧
      LinkIdent occ link (a.1, x) (b.1, y) := by
  obtain ⟨a, b, s, x, y, ha, hb, hfa, hfb, hx, hy, e⟩ := exists_free_pair hC hopp hpolar
    (fun c x => LinkIdent occ link (c, x))
    (fun hl hx hy => funext fun _ => propext
      ⟨fun h => .trans (.symm (.link hl hx hy)) h, fun h => .trans (.link hl hx hy) h⟩)
  exact ⟨a, b, s, x, y, ha, hb, hfa, hfb, hx, hy, (congrFun e (b.1, y)).mpr (.refl _)⟩

/-- **The principle**: for the cells of a list that meet the count (`CountForest`), with links
joining occurrences of opposite signs, if every listed cell is polar, two free occurrences among the
listed cells have opposite signs and identified payloads. The count is a sufficient condition: a
tree component meets it, but not only one, as a cycle beside an isolated polar cell also does; and
the pair is somewhere among the listed cells, not one in each component. -/
theorem polar_free_pair {cs : List Nat} (hT : CountForest link cs)
    (hopp : ∀ {a b : Nat × Nat} {s s' : Bool} {x x' : α}, link a b →
      occ a.1 a.2 = some (s, x) → occ b.1 b.2 = some (s', x') → s ≠ s')
    (hpolar : ∀ c ∈ cs, PolarCell occ c) :
    ∃ (a b : Nat × Nat) (s : Bool) (x y : α), a.1 ∈ cs ∧ b.1 ∈ cs ∧ CellFree link a ∧
      CellFree link b ∧ occ a.1 a.2 = some (s, x) ∧ occ b.1 b.2 = some (!s, y) ∧
      LinkIdent occ link (a.1, x) (b.1, y) :=
  exists_free_pair_ident (goodCell_of_countForest hT) hopp hpolar

end Principle

/-! ## A star with no bad ray, in a forest -/

section GoodStar

open SourceStellar

variable {σ : Signature} {R : RawConstellation σ} {B : Bool → Nat → Prop}

/-- **Pigeonhole**: a sequence of naturals with no repetition is not bounded. -/
theorem not_bounded_of_injective {N : Nat} (t : Nat → Nat) (hinj : ∀ i j, i < j → t i ≠ t j)
    (hb : ∀ i, t i < N) : False := by
  have hnd : ((List.range (N + 1)).map t).Nodup :=
    List.Pairwise.map t (fun a b (hab : a ≠ b) e => by
      rcases Nat.lt_or_gt_of_ne hab with h | h
      · exact hinj a b h e
      · exact hinj b a h e.symm) List.nodup_range
  have := hnd.length_le_of_subset (l₂ := List.range N) fun x hx => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hx
    exact List.mem_range.mpr (hb i)
  simp at this
  omega

/-- **In a forest, some star reachable from `o` has no bad ray**, when a bad ray of a star reachable
from `o` is linked to a ray that is not bad. Otherwise, from a bad ray to a good one and on by
another bad ray, there would be a walk that never goes back, and a forest has none that long. -/
theorem exists_good_star {N : Nat} (hN : R.SupportBelow N) (hac : DependencyAcyclic R B)
    {o : Nat} (ho : (R o).isSome) (Bad : Nat × Nat → Prop)
    (hbad : ∀ a : Nat × Nat, R.LinkReach B o a.1 → Bad a → ∃ (x : Term σ) (c : Nat × Nat)
      (y : Term σ), R.rayRef a.1 a.2 = some x ∧ R.rayRef c.1 c.2 = some y ∧ Dual B x y ∧
        ¬ Bad c) :
    ∃ s, R.LinkReach B o s ∧ (R s).isSome ∧ ∀ p, ¬ Bad (s, p) := by
  refine Classical.byContradiction fun hno => ?_
  have hno' : ∀ s, R.LinkReach B o s → (R s).isSome → ∃ p, Bad (s, p) := fun s hs hs' =>
    Classical.byContradiction fun h => hno ⟨s, hs, hs', fun p hp => h ⟨p, hp⟩⟩
  -- a traversal that arrives by a good ray at a star reachable from `o`
  let Good : DependencyDart R B → Prop := fun d => R.LinkReach B o d.head ∧ ¬ Bad d.headRef
  have out : ∀ a : Nat × Nat, R.LinkReach B o a.1 → Bad a →
      ∃ d : DependencyDart R B, d.tailRef = a ∧ Good d := fun a ha hb => by
    obtain ⟨x, c, y, hx, hy, hd, hc⟩ := hbad a ha hb
    obtain ⟨d, e₁, e₂⟩ := DependencyDart.exists_of_linked hx hy hd
    refine ⟨d, e₁, ?_, by rw [e₂]; exact hc⟩
    show R.LinkReach B o d.headRef.1
    rw [e₂]
    exact ha.tail (RawConstellation.linked_of_rayRef hx hy hd)
  have isSome_head : ∀ d : DependencyDart R B, (R d.head).isSome := fun d => by
    obtain ⟨v, w', hv, hw, -⟩ := d.linkedRefs
    exact RawConstellation.isSome_of_rayRef hw
  have isSome_tail : ∀ d : DependencyDart R B, (R d.tail).isSome := fun d => by
    obtain ⟨v, w', hv, hw, -⟩ := d.linkedRefs
    exact RawConstellation.isSome_of_rayRef hv
  have step : ∀ d : DependencyDart R B, Good d →
      ∃ d', Good d' ∧ d'.tail = d.head ∧ ¬ d.Reverses d' := fun d hd => by
    obtain ⟨p, hp⟩ := hno' d.head hd.1 (isSome_head d)
    obtain ⟨d', e, hd'⟩ := out (d.head, p) hd.1 hp
    refine ⟨d', hd', congrArg Prod.fst e, fun hr => hd.2 ?_⟩
    have h₁ := (DependencyDart.reverses_iff.mp hr).1
    rw [e] at h₁
    rw [← h₁]
    exact hp
  obtain ⟨p₀, hp₀⟩ := hno' o .refl ho
  obtain ⟨d₀, -, hd₀⟩ := out (o, p₀) .refl hp₀
  -- the walk
  let seq : Nat → {d : DependencyDart R B // Good d} := fun n => Nat.rec ⟨d₀, hd₀⟩
    (fun _ e => ⟨Classical.choose (step e.1 e.2), (Classical.choose_spec (step e.1 e.2)).1⟩) n
  have hseq : ∀ n, (seq (n + 1)).1.tail = (seq n).1.head ∧
      ¬ (seq n).1.Reverses (seq (n + 1)).1 := fun n =>
    (Classical.choose_spec (step (seq n).1 (seq n).2)).2
  have walk : ∀ k i, DependencyWalk (seq i).1 (seq (i + k)).1 := by
    intro k
    induction k with
    | zero => exact fun i => .single _
    | succ k ih =>
        intro i
        rw [show i + (k + 1) = (i + 1) + k by omega]
        exact .cons (hseq i).1 (hseq i).2 (ih (i + 1))
  -- the stars it leaves are all different
  refine not_bounded_of_injective (N := N) (fun n => (seq n).1.tail) (fun i j hij e => ?_)
    fun n => hN _ (isSome_tail _)
  obtain ⟨k, rfl⟩ : ∃ k, j = i + k + 1 := ⟨j - i - 1, by omega⟩
  have h₁ := hac _ _ (walk k i)
  have h₂ : (seq (i + k + 1)).1.tail = (seq (i + k)).1.head := (hseq (i + k)).1
  exact h₁ (h₂ ▸ e).symm

end GoodStar

/-! ## The stellar forest -/

section Stellar

open SourceStellar

/-- **An acyclic dependency graph has the good-cell property** for the stars that a star reaches,
with its links: the walk of `exists_good_star`. -/
theorem goodCell_of_dependencyAcyclic {σ : Signature} {R : RawConstellation σ}
    {B : Bool → Nat → Prop} {N : Nat} (hN : R.SupportBelow N) (hac : DependencyAcyclic R B)
    {o : Nat} (ho : (R o).isSome) : GoodCell (R.LinkedRefs B) (R.LinkReach B o) := by
  intro Bad hbad
  obtain ⟨s, hs, -, hgood⟩ := exists_good_star hN hac ho Bad fun a ha hb => by
    obtain ⟨b, ⟨x, y, hx, hy, hd⟩, hnb⟩ := hbad a ha hb
    exact ⟨x, b, y, hx, hy, hd, hnb⟩
  exact ⟨s, hs, hgood⟩

end Stellar

/-! ## Each hypothesis is needed -/

section Counterexamples

/-- Two polar cells `[+x, −x]` and `[+y, −y]`. -/
def twoCells : Nat → Nat → Option (Bool × Nat)
  | 0, 0 => some (true, 0)
  | 0, 1 => some (false, 0)
  | 1, 0 => some (true, 1)
  | 1, 1 => some (false, 1)
  | _, _ => none

theorem twoCells_polar : ∀ c ∈ [0, 1], PolarCell twoCells c := by
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨0, 1, true, 0, rfl, rfl⟩
  · exact ⟨0, 1, true, 1, rfl, rfl⟩

/-- **A cycle**: the two cells linked twice, `−x` to `+y` and `+x` to `−y`. -/
def cycleLink (a b : Nat × Nat) : Prop :=
  (a = (0, 1) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 1)) ∨ (a = (0, 0) ∧ b = (1, 1)) ∨
    (a = (1, 1) ∧ b = (0, 0))

/-- **The forest is needed**: with the cycle, the cells are polar and the links join opposite
signs, but no occurrence is free; so the two cells and their two links are no tree. -/
theorem cycle_counterexample :
    (∀ c ∈ [0, 1], PolarCell twoCells c) ∧
      (∀ {a b : Nat × Nat} {s s' : Bool} {x x' : Nat}, cycleLink a b →
        twoCells a.1 a.2 = some (s, x) → twoCells b.1 b.2 = some (s', x') → s ≠ s') ∧
      (∀ a : Nat × Nat, a.1 ∈ [0, 1] → (twoCells a.1 a.2).isSome → ¬ CellFree cycleLink a) ∧
      ¬ CountForest cycleLink [0, 1] := by
  have hopp : ∀ {a b : Nat × Nat} {s s' : Bool} {x x' : Nat}, cycleLink a b →
      twoCells a.1 a.2 = some (s, x) → twoCells b.1 b.2 = some (s', x') → s ≠ s' := by
    intro a b s s' x x' hl hx hy
    rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [twoCells, Option.some.injEq, Prod.mk.injEq] at hx hy <;>
      rw [← hx.1, ← hy.1] <;> decide
  have hnf : ∀ a : Nat × Nat, a.1 ∈ [0, 1] → (twoCells a.1 a.2).isSome →
      ¬ CellFree cycleLink a := by
    rintro ⟨c, p⟩ hc hs hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> rcases p with _ | _ | p
    · exact hf (1, 1) (.inr (.inr (.inl ⟨rfl, rfl⟩)))
    · exact hf (1, 0) (.inl ⟨rfl, rfl⟩)
    · simp [twoCells] at hs
    · exact hf (0, 1) (.inr (.inl ⟨rfl, rfl⟩))
    · exact hf (0, 0) (.inr (.inr (.inr ⟨rfl, rfl⟩)))
    · simp [twoCells] at hs
  refine ⟨twoCells_polar, hopp, hnf, fun hT => ?_⟩
  obtain ⟨a, _, _, _, _, ha, -, hfa, -, hxa, -⟩ := polar_free_pair hT hopp twoCells_polar
  exact hnf a ha (by rw [hxa]; rfl) hfa

/-- **Opposite signs are needed**: the two polar cells with one link between `+x` and `+y`, a tree;
the free occurrences `−x` and `−y` have one sign. -/
theorem sameSign_counterexample :
    let link : Nat × Nat → Nat × Nat → Prop := fun a b =>
      (a = (0, 0) ∧ b = (1, 0)) ∨ (a = (1, 0) ∧ b = (0, 0))
    (∀ c ∈ [0, 1], PolarCell twoCells c) ∧ CountForest link [0, 1] ∧
      ¬ ∃ (a b : Nat × Nat) (s : Bool) (x y : Nat), a.1 ∈ [0, 1] ∧ b.1 ∈ [0, 1] ∧
        CellFree link a ∧ CellFree link b ∧ twoCells a.1 a.2 = some (s, x) ∧
        twoCells b.1 b.2 = some (!s, y) := by
  intro link
  refine ⟨twoCells_polar, ⟨by decide, [((0, 0), (1, 0))], fun a b hl _ => ?_, by decide⟩, ?_⟩
  · rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (List.mem_singleton.mpr rfl)
    · exact .inr (List.mem_singleton.mpr rfl)
  · rintro ⟨⟨c, p⟩, ⟨c', p'⟩, s, x, y, hc, hc', hf, hf', hx, hy⟩
    -- a free occurrence of these cells is negative
    have neg : ∀ {c p : Nat} {s : Bool} {x : Nat}, c ∈ [0, 1] → CellFree link (c, p) →
        twoCells c p = some (s, x) → s = false := by
      intro c p s x hc hf hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> rcases p with _ | _ | p
      · exact absurd (.inl ⟨rfl, rfl⟩) (hf (1, 0))
      · simp only [twoCells, Option.some.injEq, Prod.mk.injEq] at hx
        exact hx.1.symm
      · simp [twoCells] at hx
      · exact absurd (.inr ⟨rfl, rfl⟩) (hf (0, 0))
      · simp only [twoCells, Option.some.injEq, Prod.mk.injEq] at hx
        exact hx.1.symm
      · simp [twoCells] at hx
    have e₁ := neg hc hf hx
    have e₂ := neg hc' hf' hy
    rw [e₁] at e₂
    exact absurd e₂ (by decide)

/-- **Polar cells are needed**: one cell `[+x]`, no link, a tree; one free occurrence only. -/
theorem unpolar_counterexample :
    let occ : Nat → Nat → Option (Bool × Nat) := fun c p => if c = 0 ∧ p = 0 then
      some (true, 0) else none
    CountForest (fun _ _ => False) [0] ∧
      ¬ ∃ (a b : Nat × Nat) (s : Bool) (x y : Nat), a.1 ∈ [0] ∧ b.1 ∈ [0] ∧
        occ a.1 a.2 = some (s, x) ∧ occ b.1 b.2 = some (!s, y) := by
  intro occ
  refine ⟨⟨by decide, [], fun _ _ h _ => h.elim, by decide⟩, ?_⟩
  rintro ⟨⟨c, p⟩, ⟨c', p'⟩, s, x, y, -, -, hx, hy⟩
  simp only [occ] at hx hy
  split at hx <;> split at hy
  · simp only [Option.some.injEq, Prod.mk.injEq] at hx hy
    rw [← hx.1] at hy
    exact absurd hy.1 (by decide)
  all_goals simp at hx hy

end Counterexamples

end TranscendentalSyntax.ConflictPreservation
