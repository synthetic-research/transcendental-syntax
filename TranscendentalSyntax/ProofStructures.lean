/-!
# MLL formulas and proof-structures

ES2022 §4.1 and §4.3: multiplicative linear logic formulas (Figure 21a),
proof-structures (Def 4.1), their conclusions and atoms (Notation 4.4), a
typing of their positions (Def 4.5 and Figure 24), cut elimination
(Figure 21d), and the Danos–Regnier criterion (Def 4.23 and the criterion
stated after it).

With the formulas: their size (`Formula.size`, the number of connectives and
atoms), moved here unchanged from `SequentTests` (#58, C3, promotion package 8,
PR 8A), so that a module about formulas needs no import of the tests of sequents.

A proof-structure is a finite directed hypergraph on formula *positions*,
`Fin n`, with axiom, tensor, par and cut links. As in Def 4.1 it is
unlabelled: "only location matters". Formulas label positions in a separate
layer (`ProofStructure.WellTyped`): the typing that the translation of sequent
proofs (Figure 24) produces when their axioms are atomic. Figure 24 translates an
axiom on any formula, so the typing also reads proofs as η-expanded (#250). Def 4.5
itself allows any labelling. Positions
keep their identity: cut elimination removes the consumed positions from `live`
without renumbering the others, and equal formulas at distinct positions stay
distinct.

**Cut elimination** follows Figure 21d. The ax/cut step contracts an axiom
`Ax(v₀, v₁)` against a cut `(v₁, v₂)` only when `v₀ ≠ v₂`, the condition in the
proof of ES2022 Lemma 4.18: a cut between the two conclusions of one axiom, the
vicious circle, does not reduce. The ⊗/⅋ step replaces a cut between a tensor
and a par conclusion by two cuts on their premises.

**Correctness** is the Danos–Regnier criterion: every switching graph is a
tree (MLL) or a forest (MLL+MIX). ES2022 Thms 4.26 and 4.25 identify these with
MLL- and MLL+MIX-certifiability (Def 4.24), citing Danos–Regnier and Fleury–Retoré
for the proofs. The library proves neither, and read for its structures they need at
least two conditions. One is a typing: Def 4.1 lets a cut join any par conclusion to
any tensor conclusion, and a structure can then meet the criterion without
translating any proof (`CertifiabilityExamples.untypedCorrect`, `Calibration`). The
other, for MLL+MIX, is a nonempty structure: Figure 23's MIX rule is binary, so the
empty structure, which is well formed, vacuously well typed and correct for MLL+MIX,
translates no proof (`CertifiabilityExamples.emptyStructure_correct`).

**Counting.** `ProofStructure.introCount_eq_sum` and `ProofStructure.useCount_eq_sum`
restate Def 4.1's two counts, how many times a position is the target of a link and how
many times it is the source of one, as sums over the lists of links with one term for each
link (`ProofStructure.endCount`, `ProofStructure.principalCount`,
`ProofStructure.premiseCount`). The modules that argue from Def 4.1's constraints share
these lemmas and the lemmas on sums beside them.

Adapted from #65 (Track C1), whose structures were labelled only and whose cut
step accepted the vicious circle. What a cut step keeps (well-formedness,
a typing, the conclusions) is in `ProofStructureReduction`, and Def 4.27's tests in
`ProofStructureTests` (#198). Lemma 4.18 and Theorem 4.19, that the execution
simulates cut elimination, are in `ProofStructureAxiomCut`, `ProofStructureTensorPar`
and `ProofStructureCutElimination` (#212–#214), for the ray-injective execution under
`hMGU`: as sets of entries, except Lemma 4.18's ⊗/⅋ case, an equivalence of
presentations, and Theorem 4.19 for a given reduction. Not here: the sequent calculus
and its translation (Figure 24), and §4.3's stellar correctness criterion (Thm 4.31).
-/

namespace TranscendentalSyntax.MLL

/-- **MLL formulas** (ES2022 Figure 21a): atoms `Xᵢ` and their negations, tensor
and par. -/
inductive Formula where
  | atom (i : Nat)
  | negAtom (i : Nat)
  | tensor (a b : Formula)
  | par (a b : Formula)
  deriving DecidableEq, Repr

namespace Formula

/-- Linear negation, by involution and the De Morgan laws. -/
def dual : Formula → Formula
  | .atom i => .negAtom i
  | .negAtom i => .atom i
  | .tensor a b => .par (dual a) (dual b)
  | .par a b => .tensor (dual a) (dual b)

theorem dual_dual (a : Formula) : a.dual.dual = a := by
  induction a with
  | atom => rfl
  | negAtom => rfl
  | tensor a b iha ihb => simp only [dual, iha, ihb]
  | par a b iha ihb => simp only [dual, iha, ihb]

/-- An atom or a negated atom. -/
def IsAtomic : Formula → Bool
  | .atom _ | .negAtom _ => true
  | _ => false

/-- The number of connectives and atoms of a formula. -/
def size : Formula → Nat
  | .atom _ => 1
  | .negAtom _ => 1
  | .tensor a b => a.size + b.size + 1
  | .par a b => a.size + b.size + 1

end Formula

/-- Two positions joined by a link: an axiom's two conclusions, or a cut's two
sources. The link is undirected; the order is only how it is stored. -/
abbrev Edge (n : Nat) := Fin n × Fin n

/-- A tensor or par link: its conclusion and its left and right premises
(ES2022 Convention 4.2). -/
structure BinaryLink (n : Nat) where
  principal : Fin n
  left : Fin n
  right : Fin n
  deriving DecidableEq, Repr

/-- A **proof-structure** (ES2022 Def 4.1) on the positions `Fin n`: the live
positions, and the axiom, tensor, par and cut links. Links are kept in lists, so
equal links stay distinct. -/
structure ProofStructure (n : Nat) where
  live : List (Fin n)
  axioms : List (Edge n)
  tensors : List (BinaryLink n)
  pars : List (BinaryLink n)
  cuts : List (Edge n)

variable {n : Nat}

namespace ProofStructure

private def nodupB : List (Fin n) → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupB xs

/-- How many times `v` is the target of a link: an end of an axiom, or the
conclusion of a tensor or par link. -/
def introCount (p : ProofStructure n) (v : Fin n) : Nat :=
  p.axioms.foldl (fun k e => k + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0 +
    (p.tensors.filter (fun l => l.principal == v)).length +
    (p.pars.filter (fun l => l.principal == v)).length

/-- How many times `v` is the source of a link: a premise of a tensor or par
link, or an end of a cut. -/
def useCount (p : ProofStructure n) (v : Fin n) : Nat :=
  (p.tensors ++ p.pars).foldl
      (fun k l => k + (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0)) 0 +
    p.cuts.foldl (fun k e => k + (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) 0

/-- `v` is an **atom** (ES2022 Notation 4.4): a conclusion of an axiom. -/
def IsAtom (p : ProofStructure n) (v : Fin n) : Bool :=
  p.axioms.any (fun e => e.1 == v || e.2 == v)

/-- `v` is the conclusion of a tensor link. -/
def IsTensorConclusion (p : ProofStructure n) (v : Fin n) : Bool :=
  p.tensors.any (fun l => l.principal == v)

/-- `v` is the conclusion of a par link. -/
def IsParConclusion (p : ProofStructure n) (v : Fin n) : Bool :=
  p.pars.any (fun l => l.principal == v)

/-- The constraints of **ES2022 Def 4.1**: every link joins live positions, each
live position is the target of exactly one link and the source of at most one,
and each cut joins the conclusion of a par link to that of a tensor link, or
two atoms. -/
def WellFormed (p : ProofStructure n) : Bool :=
  nodupB p.live &&
    p.axioms.all (fun e => p.live.contains e.1 && p.live.contains e.2) &&
    (p.tensors ++ p.pars).all (fun l =>
      p.live.contains l.principal && p.live.contains l.left && p.live.contains l.right) &&
    p.cuts.all (fun e => p.live.contains e.1 && p.live.contains e.2 &&
      ((p.IsParConclusion e.1 && p.IsTensorConclusion e.2) ||
        (p.IsTensorConclusion e.1 && p.IsParConclusion e.2) ||
        (p.IsAtom e.1 && p.IsAtom e.2))) &&
    p.live.all (fun v => p.introCount v == 1 && decide (p.useCount v ≤ 1))

private theorem nodupB_iff : ∀ l : List (Fin n), nodupB l = true ↔ l.Nodup
  | [] => by simp [nodupB]
  | x :: xs => by
      rw [List.nodup_cons, ← nodupB_iff xs]
      simp [nodupB]

/-- **Def 4.1's constraints, stated as propositions**: the live positions are
distinct, every link joins live positions, every cut joins a par conclusion to a
tensor conclusion or two atoms, and each live position is the target of exactly
one link and the source of at most one. -/
theorem wellFormed_iff (p : ProofStructure n) : p.WellFormed = true ↔
    p.live.Nodup ∧
      (∀ e ∈ p.axioms, e.1 ∈ p.live ∧ e.2 ∈ p.live) ∧
      (∀ l ∈ p.tensors ++ p.pars, l.principal ∈ p.live ∧ l.left ∈ p.live ∧ l.right ∈ p.live) ∧
      (∀ e ∈ p.cuts, e.1 ∈ p.live ∧ e.2 ∈ p.live ∧
        ((p.IsParConclusion e.1 = true ∧ p.IsTensorConclusion e.2 = true) ∨
          (p.IsTensorConclusion e.1 = true ∧ p.IsParConclusion e.2 = true) ∨
          (p.IsAtom e.1 = true ∧ p.IsAtom e.2 = true))) ∧
      (∀ v ∈ p.live, p.introCount v = 1 ∧ p.useCount v ≤ 1) := by
  simp only [WellFormed, Bool.and_eq_true, Bool.or_eq_true, nodupB_iff, List.all_eq_true,
    List.contains_iff_mem, beq_iff_eq, decide_eq_true_eq, and_assoc, or_assoc]

/-- A labelling of the positions is **well typed**: an axiom joins an atom to
its negation, a tensor or par conclusion carries the connective of its premises,
and a cut joins dual formulas. This is the typing that the translation of sequent
proofs (ES2022 Figure 24) gives when their axioms are atomic. Figure 24 translates
an axiom `⊢ A, A⊥` on any formula, so asking for atoms is a reading, which treats
proofs as η-expanded; Notation 4.4 calls the axioms' conclusions atoms. A proof with
a compound axiom is not well typed here, and its cut elimination can leave Def 4.1
(`CompoundAxiomExamples.compoundAxiom_no_cutFree`, `Calibration`). Def 4.5 itself
allows any labelling. -/
def WellTyped (p : ProofStructure n) (label : Fin n → Formula) : Bool :=
  p.axioms.all (fun e => (label e.1).IsAtomic && label e.2 == (label e.1).dual) &&
    p.tensors.all (fun l => label l.principal == .tensor (label l.left) (label l.right)) &&
    p.pars.all (fun l => label l.principal == .par (label l.left) (label l.right)) &&
    p.cuts.all (fun e => label e.2 == (label e.1).dual)

/-- The **conclusions** (ES2022 Notation 4.4): the live positions that are the
source of no link, in order. -/
def conclusions (p : ProofStructure n) : List (Fin n) :=
  p.live.filter (fun v => p.useCount v == 0)

end ProofStructure

/-! ## Counting the links at a position

`ProofStructure.introCount` and `ProofStructure.useCount` count with left folds and filters.
`ProofStructure.introCount_eq_sum` and `ProofStructure.useCount_eq_sum` restate them as sums
over the lists of links, `(l.map f).sum`, with one term for each link:
`ProofStructure.endCount` for an axiom or a cut, `ProofStructure.principalCount` for the
conclusion of a tensor or par link, and `ProofStructure.premiseCount` for its premises.
The axioms' or the cuts' share is also how often the position occurs among their ends
(`ProofStructure.sum_map_endCount`). Def 4.1's constraints at a live position
(`ProofStructure.counts_of_live`) then bound sums, and the lemmas on sums below bound the
terms of single links. -/

/-- A left fold that adds two terms for each entry, as a sum. -/
theorem foldl_add_add {α : Type} (x y : α → Nat) : ∀ (l : List α) (a : Nat),
    l.foldl (fun k e => k + x e + y e) a = a + (l.map (fun e => x e + y e)).sum
  | [], a => by simp
  | e :: l, a => by
      rw [List.foldl_cons, foldl_add_add x y l]
      simp only [List.map_cons, List.sum_cons]
      omega

/-- The length of a filter, as a sum of ones and zeros. -/
theorem length_filter_eq_sum {α : Type} (q : α → Bool) : ∀ l : List α,
    (l.filter q).length = (l.map (fun a => if q a = true then 1 else 0)).sum
  | [] => rfl
  | a :: l => by
      rw [List.filter_cons]
      by_cases h : q a = true
      · simp only [h, ite_true, List.length_cons, List.map_cons, List.sum_cons,
          length_filter_eq_sum q l]
        omega
      · simp only [h, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons,
          length_filter_eq_sum q l]
        omega

/-- A positive sum has a positive term. -/
theorem exists_of_sum_pos {α : Type} {f : α → Nat} : ∀ {l : List α},
    0 < (l.map f).sum → ∃ x ∈ l, 0 < f x
  | [], h => by simp at h
  | a :: l, h => by
      simp only [List.map_cons, List.sum_cons] at h
      by_cases ha : 0 < f a
      · exact ⟨a, List.mem_cons_self, ha⟩
      · obtain ⟨x, hx, hfx⟩ := exists_of_sum_pos (f := f) (l := l) (by omega)
        exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩

/-- An entry's term is at most the sum. -/
theorem le_sum_map_of_mem {α : Type} (f : α → Nat) {l : List α} {a : α} (h : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
      simp only [List.map_cons, List.sum_cons]
      cases h with
      | head => omega
      | tail _ h => have := ih h; omega

/-- The sum is an entry's term plus the sum over the list with that entry erased. -/
theorem sum_map_erase {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat) {l : List α} {a : α}
    (h : a ∈ l) : (l.map f).sum = f a + ((l.erase a).map f).sum := by
  rw [((List.perm_cons_erase h).map f).sum_nat, List.map_cons, List.sum_cons]

/-- An entry and an entry of the list with it erased count separately, even when they are
equal. -/
theorem add_le_sum_map_of_mem_erase {α : Type} [BEq α] [LawfulBEq α] (f : α → Nat)
    {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l.erase a) : f a + f b ≤ (l.map f).sum := by
  rw [sum_map_erase f ha]
  have := le_sum_map_of_mem f hb
  omega

/-- An entry of a list bounds its term in the sum over the list: `le_sum_map_of_mem`, by
index. -/
theorem le_sum_map_of_getElem? {α : Type} {g : α → Nat} :
    ∀ {L : List α} {i : Nat} {a : α}, L[i]? = some a → g a ≤ (L.map g).sum :=
  fun h => le_sum_map_of_mem g (List.mem_of_getElem? h)

/-- Two entries of a list at different places bound their terms' sum. -/
theorem add_le_sum_map {α : Type} {g : α → Nat} :
    ∀ {L : List α} {i j : Nat} {a b : α}, i ≠ j → L[i]? = some a → L[j]? = some b →
      g a + g b ≤ (L.map g).sum
  | [], _, _, _, _, _, h, _ => by simp at h
  | x :: L, 0, 0, _, _, hij, _, _ => absurd rfl hij
  | x :: L, 0, j + 1, a, b, _, ha, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      simp only [List.getElem?_cons_succ] at hb
      have := le_sum_map_of_getElem? (g := g) hb
      simp only [List.map_cons, List.sum_cons]
      omega
  | x :: L, i + 1, 0, a, b, _, ha, hb => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hb
      subst hb
      simp only [List.getElem?_cons_succ] at ha
      have := le_sum_map_of_getElem? (g := g) ha
      simp only [List.map_cons, List.sum_cons]
      omega
  | x :: L, i + 1, j + 1, a, b, hij, ha, hb => by
      simp only [List.getElem?_cons_succ] at ha hb
      have := add_le_sum_map (g := g) (fun h => hij (by rw [h])) ha hb
      simp only [List.map_cons, List.sum_cons]
      omega

/-- Counting the entries equal to `v` one by one gives their count. -/
theorem sum_map_ite_eq (v : Fin n) : ∀ l : List (Fin n),
    (l.map (fun w => if w = v then 1 else 0)).sum = l.count v
  | [] => rfl
  | w :: l => by
      simp only [List.map_cons, List.sum_cons, List.count_cons, sum_map_ite_eq v l]
      by_cases h : w = v
      · simp only [h, ite_true, BEq.rfl]
        omega
      · simp [h]

namespace ProofStructure

/-- How many ends of the link `e` are `v`: none, one, or two when `e` joins `v` to itself. -/
def endCount (v : Fin n) (e : Edge n) : Nat :=
  (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)

/-- **The ends at `v` of a list of axioms or cuts, counted link by link**, are the
occurrences of `v` among their ends. -/
theorem sum_map_endCount (v : Fin n) : ∀ es : List (Edge n),
    (es.map (endCount v)).sum = (es.flatMap fun e => [e.1, e.2]).count v
  | [] => rfl
  | e :: es => by
      rw [List.map_cons, List.sum_cons, sum_map_endCount v es, List.flatMap_cons,
        List.count_append]
      simp only [endCount, List.count_cons, List.count_nil]
      by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> simp [h1, h2]

/-- How many premises of the tensor or par link `l` are `v`. -/
def premiseCount (v : Fin n) (l : BinaryLink n) : Nat :=
  (if l.left = v then 1 else 0) + (if l.right = v then 1 else 0)

/-- Whether the tensor or par link `l` concludes at `v`: one if it does, none otherwise. -/
def principalCount (v : Fin n) (l : BinaryLink n) : Nat :=
  if l.principal = v then 1 else 0

/-- **How many times `v` is the target of a link**, as sums over the lists of links: the
ends of the axioms at `v`, and the tensor and par links that conclude there. -/
theorem introCount_eq_sum (p : ProofStructure n) (v : Fin n) :
    p.introCount v = (p.axioms.map (endCount v)).sum + (p.tensors.map (principalCount v)).sum +
      (p.pars.map (principalCount v)).sum := by
  have h : ∀ ls : List (BinaryLink n),
      (ls.filter (fun l => l.principal == v)).length = (ls.map (principalCount v)).sum := by
    intro ls
    rw [length_filter_eq_sum]
    congr 1
    exact List.map_congr_left fun l _ => by
      by_cases hl : l.principal = v <;> simp [principalCount, hl]
  unfold introCount
  rw [foldl_add_add, h, h, Nat.zero_add]
  rfl

/-- **How many times `v` is the source of a link**, as sums over the lists of links: the
premises of the tensor and par links at `v`, and the ends of the cuts there. -/
theorem useCount_eq_sum (p : ProofStructure n) (v : Fin n) :
    p.useCount v = ((p.tensors ++ p.pars).map (premiseCount v)).sum +
      (p.cuts.map (endCount v)).sum := by
  unfold useCount
  rw [foldl_add_add, foldl_add_add, Nat.zero_add, Nat.zero_add]
  rfl

/-- **Def 4.1's counts at a live position**: in a well-formed structure, it is the target of
exactly one link and the source of at most one. -/
theorem counts_of_live {p : ProofStructure n} (hwf : p.WellFormed = true) {v : Fin n}
    (hv : v ∈ p.live) : p.introCount v = 1 ∧ p.useCount v ≤ 1 :=
  ((wellFormed_iff p).mp hwf).2.2.2.2 v hv

/-- A link with an end at `v` counts at `v`. -/
theorem endCount_pos {v : Fin n} {e : Edge n} (h : e.1 = v ∨ e.2 = v) : 1 ≤ endCount v e := by
  rcases h with h | h <;> simp [endCount, h]

/-- A link that counts at `v` has an end there. -/
theorem end_of_endCount_pos {v : Fin n} {e : Edge n} (h : 1 ≤ endCount v e) :
    e.1 = v ∨ e.2 = v := by
  by_cases h₁ : e.1 = v
  · exact Or.inl h₁
  · by_cases h₂ : e.2 = v
    · exact Or.inr h₂
    · simp [endCount, h₁, h₂] at h

/-- A link that does not count at `v` has no end there. -/
theorem ne_of_endCount_eq_zero {v : Fin n} {e : Edge n} (h : endCount v e = 0) :
    e.1 ≠ v ∧ e.2 ≠ v := by
  constructor <;> intro h' <;> simp [endCount, h'] at h

/-- A link stored as `(a, b)` or `(b, a)` has an end at `a`. -/
theorem one_le_endCount_left {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a)) :
    1 ≤ endCount a e := by
  rcases h with rfl | rfl <;> simp [endCount]

/-- A link stored as `(a, b)` or `(b, a)` has an end at `b`. -/
theorem one_le_endCount_right {e : Edge n} {a b : Fin n} (h : e = (a, b) ∨ e = (b, a)) :
    1 ≤ endCount b e := by
  rcases h with rfl | rfl <;> simp [endCount]

/-- A tensor or par link with a premise at `v` counts at `v`. -/
theorem premiseCount_pos {v : Fin n} {l : BinaryLink n} (h : l.left = v ∨ l.right = v) :
    1 ≤ premiseCount v l := by
  rcases h with h | h <;> simp [premiseCount, h]

/-- A tensor or par link whose premises do not count at `v` has no premise there. -/
theorem ne_of_premiseCount_eq_zero {v : Fin n} {l : BinaryLink n} (h : premiseCount v l = 0) :
    l.left ≠ v ∧ l.right ≠ v := by
  constructor <;> intro h' <;> simp [premiseCount, h'] at h

/-- A tensor or par link concluding at `v` counts once there. -/
theorem principalCount_of_eq {v : Fin n} {l : BinaryLink n} (h : l.principal = v) :
    principalCount v l = 1 := by
  simp [principalCount, h]

/-- A tensor or par link that counts at `v` as a conclusion concludes there. -/
theorem eq_of_principalCount_pos {v : Fin n} {l : BinaryLink n} (h : 1 ≤ principalCount v l) :
    l.principal = v := by
  by_cases h' : l.principal = v
  · exact h'
  · simp [principalCount, h'] at h

/-! ## Cut elimination -/

/-- The link list has a link between `a` and `b`, in either order. -/
def hasUndirectedEdge (es : List (Edge n)) (a b : Fin n) : Bool :=
  es.contains (a, b) || es.contains (b, a)

/-- Remove one link between `a` and `b`, in either order. -/
def eraseUndirectedEdge (es : List (Edge n)) (a b : Fin n) : List (Edge n) :=
  if es.contains (a, b) then es.erase (a, b) else es.erase (b, a)

/-- The ax/cut reduct: the cut `(x, y)` and the axioms `Ax(x, u)` and `Ax(y, v)`
are removed, with the positions `x` and `y`, and an axiom `Ax(u, v)` is added. -/
def reduceAxiom (p : ProofStructure n) (x u y v : Fin n) : ProofStructure n :=
  { p with
    live := (p.live.erase x).erase y
    axioms := eraseUndirectedEdge (eraseUndirectedEdge p.axioms x u) y v ++ [(u, v)]
    cuts := eraseUndirectedEdge p.cuts x y }

/-- The ⊗/⅋ reduct: the cut between the conclusions of the tensor `t` and the par
`q` is removed, with both links and both conclusions, and their premises are cut
left to left and right to right. -/
def reduceTensorPar (p : ProofStructure n) (t q : BinaryLink n) : ProofStructure n :=
  { p with
    live := (p.live.erase t.principal).erase q.principal
    tensors := p.tensors.erase t
    pars := p.pars.erase q
    cuts := eraseUndirectedEdge p.cuts t.principal q.principal ++
      [(t.left, q.left), (t.right, q.right)] }

end ProofStructure

/-- The link of a list with ends `a` and `b`, in either order, and the list without it. -/
theorem eraseUndirectedEdge_spec {es : List (Edge n)} {a b : Fin n}
    (h : ProofStructure.hasUndirectedEdge es a b = true) :
    ∃ e ∈ es, (e = (a, b) ∨ e = (b, a)) ∧ ProofStructure.eraseUndirectedEdge es a b = es.erase e := by
  unfold ProofStructure.eraseUndirectedEdge
  by_cases hab : (a, b) ∈ es
  · exact ⟨(a, b), hab, Or.inl rfl, by simp [hab]⟩
  · have hba : (b, a) ∈ es := by
      unfold ProofStructure.hasUndirectedEdge at h
      simpa [hab] using h
    exact ⟨(b, a), hba, Or.inr rfl, by simp [hab]⟩

/-- A list with a link stored as `(a, b)` or `(b, a)` has a link between `a` and `b`. -/
theorem hasUndirectedEdge_of_mem {es : List (Edge n)} {e : Edge n} {a b : Fin n}
    (h : e ∈ es) (ho : e = (a, b) ∨ e = (b, a)) :
    ProofStructure.hasUndirectedEdge es a b = true := by
  unfold ProofStructure.hasUndirectedEdge
  rcases ho with rfl | rfl
  · simp [h]
  · simp [h]

/-- **Cut elimination** (ES2022 Figure 21d), on well-formed proof-structures. -/
inductive CutStep : ProofStructure n → ProofStructure n → Prop where
  /-- ax/cut: the cut `(x, y)` contracts with the axioms `Ax(x, u)` and
  `Ax(y, v)`, provided `u ≠ y`, so that the cut does not join the two conclusions
  of one axiom (the condition `v₀ ≠ v₂` in the proof of ES2022 Lemma 4.18). -/
  | axiomCut (p : ProofStructure n) (x u y v : Fin n)
      (hWF : p.WellFormed = true)
      (hLeft : ProofStructure.hasUndirectedEdge p.axioms x u = true)
      (hRight : ProofStructure.hasUndirectedEdge p.axioms y v = true)
      (hCut : ProofStructure.hasUndirectedEdge p.cuts x y = true)
      (hCircle : u ≠ y) :
      CutStep p (p.reduceAxiom x u y v)
  /-- ⊗/⅋: a cut between a tensor and a par conclusion becomes two cuts on their
  premises. -/
  | tensorPar (p : ProofStructure n) (t q : BinaryLink n)
      (hWF : p.WellFormed = true)
      (hTensor : t ∈ p.tensors)
      (hPar : q ∈ p.pars)
      (hCut : ProofStructure.hasUndirectedEdge p.cuts t.principal q.principal = true) :
      CutStep p (p.reduceTensorPar t q)

/-! ## The Danos–Regnier criterion -/

/-- An undirected graph on positions, its edges kept with multiplicity. -/
structure SwitchingGraph (n : Nat) where
  vertices : List (Fin n)
  edges : List (Edge n)

namespace SwitchingGraph

/-- Every subset of a list. -/
def allSubsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs =>
      let rest := allSubsets xs
      rest ++ rest.map (x :: ·)

/-- Every edge joins two of the graph's vertices. -/
def edgesScoped (g : SwitchingGraph n) : Bool :=
  g.edges.all (fun e => g.vertices.contains e.1 && g.vertices.contains e.2)

/-- No partition of the vertices into two nonempty parts has no edge across. -/
def connected (g : SwitchingGraph n) : Bool :=
  (allSubsets g.vertices).all (fun s =>
    s.isEmpty || (g.vertices.filter (fun v => !s.contains v)).isEmpty ||
      g.edges.any (fun e => (s.contains e.1 && !s.contains e.2) ||
        (s.contains e.2 && !s.contains e.1)))

/-- The degree of `v` in the subgraph induced by `s`: a loop counts twice, and
parallel edges separately. -/
def degreeIn (g : SwitchingGraph n) (s : List (Fin n)) (v : Fin n) : Nat :=
  g.edges.foldl (fun k e =>
    k + (if s.contains e.1 && s.contains e.2 then
      (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) else 0)) 0

/-- **Acyclic**: every nonempty induced subgraph has a vertex of degree at most
one. -/
def forest (g : SwitchingGraph n) : Bool :=
  g.edgesScoped && (allSubsets g.vertices).all (fun s =>
    s.isEmpty || s.any (fun v => decide (g.degreeIn s v ≤ 1)))

/-- A nonempty connected graph with one edge fewer than vertices. -/
def tree (g : SwitchingGraph n) : Bool :=
  g.edgesScoped && !g.vertices.isEmpty && g.connected &&
    g.edges.length + 1 == g.vertices.length

end SwitchingGraph

namespace ProofStructure

/-- Every choice of a premise for each par link. -/
def allChoices : Nat → List (List Bool)
  | 0 => [[]]
  | k + 1 => (allChoices k).map (false :: ·) ++ (allChoices k).map (true :: ·)

/-- The **switching graph** of a choice of premises (ES2022 Def 4.23): the axiom,
tensor and cut links, and for each par link the edge to its chosen premise. -/
def switching (p : ProofStructure n) (choices : List Bool) : SwitchingGraph n :=
  { vertices := p.live
    edges := p.axioms ++
      p.tensors.flatMap (fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
      (p.pars.zip choices).map (fun (l, right) =>
        if right then (l.principal, l.right) else (l.principal, l.left)) ++
      p.cuts }

/-- **Correct for MLL** (the Danos–Regnier criterion): well formed, and every
switching graph is a tree. ES2022 Thm 4.26 identifies this with MLL-certifiability
(Def 4.24), citing Danos–Regnier. That is not proved here, and it needs at least a
typing (`CertifiabilityExamples.untypedCorrect`, `Calibration`). -/
def CorrectMLL (p : ProofStructure n) : Bool :=
  p.WellFormed && (allChoices p.pars.length).all (fun c => (p.switching c).tree)

/-- **Correct for MLL+MIX**: well formed, and every switching graph is a forest.
ES2022 Thm 4.25 identifies this with MLL+MIX-certifiability (Def 4.24), citing
Fleury–Retoré. That is not proved here, and it needs at least a typing and a nonempty
structure: Figure 23's MIX rule is binary, so the empty structure is `CorrectMIX` and
vacuously well typed but translates no proof
(`CertifiabilityExamples.emptyStructure_correct`, `Calibration`). -/
def CorrectMIX (p : ProofStructure n) : Bool :=
  p.WellFormed && (allChoices p.pars.length).all (fun c => (p.switching c).forest)

end ProofStructure

end TranscendentalSyntax.MLL
