import TranscendentalSyntax.ProofStructureTestExistence
import TranscendentalSyntax.SwitchingGraphWalks

/-!
# Correction graphs: the keys of a test beside its vehicle

ES2022 Lemma 4.28 (structural realisation): for a proof-structure `S` and a switching `ϕ`,
`D[+t.Φ^ax_S ⊎ Φ_S^{test(ϕ)}] ≃ S^ϕ`. Its proof matches each hyperedge of `S^ϕ` with its star and
each vertex with a pair of matchable rays of opposite colours. This module sets up that matching
for a well-formed structure whose test (#198's `ProofStructure.test?`) and vehicle
(`ProofStructure.testVehicle?`) are constructed, with the colours `{±c} ∪ {±t}` (`selectCT`).
`CorrectionGraphsCuts` proves the lemma from it, with or without cuts.

- **Keys.** Each selected ray of the union has a key (`RayKey`, `ProofStructure.keyRay`): `c b v`
  for `±c.p_v(g·X)`, and `t b a` for the address ray `±t.addr_S(a, X)` of an atom `a`. A key's
  ray determines the key among the keys in use (`ProofStructure.KeyInUse`,
  `ProofStructure.keyRay_inj`), and rays of keys in use are linked exactly when their keys are
  complementary (`ProofStructure.dual_keyRay_comp`, `ProofStructure.eq_comp_of_dual_keyRay`),
  since no address of an atom extends another's (`ProofStructure.eq_nil_of_address_append`).
- **The stars by their keys** (`ProofStructure.starKeys`): an atom's `[−t, +c]`, a tensor link's
  `[−c, −c, +c]`, a switched par link's `[−c, +c]` and `[−c]`, a conclusion's `[−c]` (its root is
  uncoloured), and an axiom's vehicle star `[+t, +t]`. What a star's keys say about the switching
  graph `S^ϕ` (`ProofStructure.switching`, `ProofStructures`): a star with a positive `c`-key is
  its position's, and its other keys are the position's `t`-key or the negative keys of the
  premises the switching keeps (`ProofStructure.PremiseEdge`, `ProofStructure.starKeys_c_true`),
  and the like for the other kinds of keys.
- **Walks and connectivity in a dependency graph.** A non-backtracking walk is a chain of
  traversals, which can be cut to a cycle when it is closed (`DependencyWalk.exists_dartCycle`).
  A constellation is link-connected when each star reaches each other one through links
  (`RawConstellation.LinkConnected`, #202's `LinkReach`); reaching is transitive and symmetric,
  for any signature (`RawConstellation.LinkReach.trans`, `RawConstellation.LinkReach.symm`).
- **Traversals and carried keys.** The traversals of the axioms' edges of `S^ϕ`
  (`ProofStructure.axiomDart`), and the keys that a star of a constellation carries
  (`ProofStructure.Carries`).

Scope: ES2022 Defs 4.23 and 4.27, and the parts of Lemma 4.28's proof that do not depend on cuts,
for well-formed structures, with the library's tests (#198, whose stars Def 4.27 gives by vertex
and which are listed here by link) and switching graphs. Lemma 4.28 and the criterion through the
tests are in `CorrectionGraphsCuts`. Def 4.24's certifiability, a labelling making `S` a
proof-net, is not reached: Thms 4.25 and 4.26, which ES2022 cites, are not proved. Read for the library's structures they
need at least a typing, since they fail for unlabelled structures with cuts
(`CertifiabilityExamples.untypedCorrect`, `Calibration`, #250), and, for MLL+MIX, a nonempty
structure, since binary MIX certifies no empty one (`CertifiabilityExamples.emptyStructure_correct`).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

variable {n : Nat}

namespace ProofStructure

variable {p : ProofStructure n}

/-! ## Atoms and their addresses -/

/-- How often a position is a target: as an end of an axiom, and as the conclusion of a tensor
or par link. -/
theorem introCount_eq (v : Fin n) : p.introCount v =
    (p.axioms.flatMap fun e => [e.1, e.2]).count v +
      (p.tensors.filter (fun l => l.principal == v)).length +
      (p.pars.filter (fun l => l.principal == v)).length := by
  unfold introCount
  rw [foldl_ends, Nat.zero_add]

/-- **Each atom is the end of one axiom, once**: in a well-formed structure, the ends of the
axioms, listed as `test?` lists the atoms, are distinct. -/
theorem nodup_ends (hwf : p.WellFormed = true) :
    (p.axioms.flatMap fun e => [e.1, e.2]).Nodup := by
  rw [List.nodup_iff_count]
  intro v
  by_cases hv : v ∈ p.live
  · have h1 := (((wellFormed_iff p).mp hwf).2.2.2.2 v hv).1
    rw [introCount_eq] at h1
    omega
  · rw [List.count_eq_zero.mpr]
    · omega
    · intro hmem
      obtain ⟨e, he, hev⟩ := exists_axiom_of_mem_ends hmem
      exact hv (mem_live_of_mem_axioms hwf he hev)

/-- An end of an axiom: its first when `x` is false, its second otherwise. -/
def axiomEnd (e : Edge n) (x : Bool) : Fin n := if x then e.2 else e.1

private theorem getElem?_ends : ∀ (L : List (Edge n)) (j : Nat) (x : Bool),
    (L.flatMap fun e => [e.1, e.2])[2 * j + (if x then 1 else 0)]? =
      L[j]?.map (fun e => axiomEnd e x)
  | [], j, x => by simp
  | e :: L, 0, x => by cases x <;> simp [axiomEnd]
  | e :: L, j + 1, x => by
      rw [List.flatMap_cons, show 2 * (j + 1) + (if x then 1 else 0) =
        (2 * j + (if x then 1 else 0)) + 1 + 1 by omega]
      simp only [List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_succ]
      exact getElem?_ends L j x

/-- **When the ends of a list of edges do not repeat, a position is one end of one edge.** -/
theorem axiomEnd_inj_of_nodup {L : List (Edge n)} (hnd : (L.flatMap fun e => [e.1, e.2]).Nodup)
    {j j' : Nat} (hj : j < L.length) (hj' : j' < L.length) {x x' : Bool}
    (h : axiomEnd L[j] x = axiomEnd L[j'] x') : j = j' ∧ x = x' := by
  have h₁ := getElem?_ends L j x
  have h₂ := getElem?_ends L j' x'
  rw [List.getElem?_eq_getElem hj, Option.map_some] at h₁
  rw [List.getElem?_eq_getElem hj', Option.map_some, ← h] at h₂
  have hlen : 2 * j + (if x then 1 else 0) < (L.flatMap fun e => [e.1, e.2]).length :=
    (List.getElem?_eq_some_iff.mp h₁).1
  have := hnd.getElem?_inj hlen |>.mp (h₁.trans h₂.symm)
  revert this
  cases x <;> cases x' <;> simp <;> omega

/-- An end of an edge of a list is in the list of its ends. -/
theorem axiomEnd_mem_flatMap {L : List (Edge n)} {j : Nat} (hj : j < L.length) (x : Bool) :
    axiomEnd L[j] x ∈ L.flatMap fun e => [e.1, e.2] :=
  List.mem_of_getElem? ((getElem?_ends L j x).trans
    (by rw [List.getElem?_eq_getElem hj, Option.map_some]))

/-- **An atom is one end of one axiom.** -/
theorem axiomEnd_inj (hwf : p.WellFormed = true) {j j' : Nat} (hj : j < p.axioms.length)
    (hj' : j' < p.axioms.length) {x x' : Bool}
    (h : axiomEnd p.axioms[j] x = axiomEnd p.axioms[j'] x') : j = j' ∧ x = x' :=
  axiomEnd_inj_of_nodup (nodup_ends hwf) hj hj' h

/-- An end of an axiom is an end of the list of ends. -/
theorem axiomEnd_mem_ends {j : Nat} (hj : j < p.axioms.length) (x : Bool) :
    axiomEnd p.axioms[j] x ∈ p.axioms.flatMap fun e => [e.1, e.2] :=
  axiomEnd_mem_flatMap hj x

/-- **An address determines its atom.** -/
theorem eq_of_address (hwf : p.WellFormed = true) {a a' : Fin n} {cπ : Fin n × List Branch}
    (ha : p.address? a = some cπ) (ha' : p.address? a' = some cπ) : a = a' := by
  obtain ⟨c, π⟩ := cπ
  have hc : ∀ {b : Fin n}, p.address? b = some (c, π) → p.descend c π = some b := by
    intro b hb
    unfold address? at hb
    split at hb
    · obtain ⟨π', hπ, -, hd⟩ := climb_descend hwf n b [] hb
      rw [List.append_nil] at hπ
      rw [hπ]
      exact hd
    · cases hb
  exact Option.some.inj ((hc ha).symm.trans (hc ha'))

/-- **No address of an atom extends another's**: below an atom there is no tensor or par
link to descend into. -/
theorem eq_nil_of_address_append (hwf : p.WellFormed = true) {a a' c : Fin n}
    {π ρ : List Branch} (ha : p.address? a = some (c, π))
    (ha' : p.address? a' = some (c, π ++ ρ)) : ρ = [] := by
  have hd : ∀ {b : Fin n} {σ : List Branch}, p.address? b = some (c, σ) →
      p.descend c σ = some b := by
    intro b σ hb
    unfold address? at hb
    split at hb
    · obtain ⟨σ', hσ, -, hd⟩ := climb_descend hwf n b [] hb
      rw [List.append_nil] at hσ
      rw [hσ]
      exact hd
    · cases hb
  have h := hd ha'
  rw [descend_append, hd ha, Option.bind_some] at h
  match ρ, h with
  | [], _ => rfl
  | b :: ρ', h =>
      exfalso
      unfold descend at h
      cases hi : p.introducer? a with
      | none => rw [hi] at h; cases h
      | some l =>
          obtain ⟨hl, hla⟩ := introducer?_spec hi
          have hatom := isAtom_of_address ha
          unfold IsAtom at hatom
          obtain ⟨e, he, hea⟩ := List.any_eq_true.mp hatom
          have hea' : e.1 = a ∨ e.2 = a := by
            simp only [Bool.or_eq_true, beq_iff_eq] at hea
            exact hea
          have hlive := mem_live_of_mem_axioms hwf he hea'
          have h1 := (((wellFormed_iff p).mp hwf).2.2.2.2 a hlive).1
          rw [introCount_eq] at h1
          have hend : 1 ≤ (p.axioms.flatMap fun e => [e.1, e.2]).count a :=
            List.count_pos_iff.mpr (List.mem_flatMap.mpr ⟨e, he, by
              rcases hea' with h | h <;> simp [h]⟩)
          have hlk : 1 ≤ (p.tensors.filter (fun l => l.principal == a)).length +
              (p.pars.filter (fun l => l.principal == a)).length := by
            rcases List.mem_append.mp hl with hl | hl
            · have : 0 < (p.tensors.filter (fun l => l.principal == a)).length :=
                List.length_pos_iff_exists_mem.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hla]⟩⟩
              omega
            · have : 0 < (p.pars.filter (fun l => l.principal == a)).length :=
                List.length_pos_iff_exists_mem.mpr ⟨l, List.mem_filter.mpr ⟨hl, by simp [hla]⟩⟩
              omega
          omega

end ProofStructure

/-! ## Keys of rays -/

/-- The **key** of a selected ray of a test beside its vehicle (ES2022 §4.3): `c b v` for the
`c`-ray `±c.p_v(g·X)` of a position `v`, with `b` its sign, and `t b a` for the `t`-ray
`±t.addr_S(a, X)` of an atom `a`, negative in the test and positive in the vehicle. -/
inductive RayKey (n : Nat) where
  | c (positive : Bool) (v : Fin n)
  | t (positive : Bool) (a : Fin n)
  deriving DecidableEq

namespace RayKey

/-- The key of the rays that a ray with this key links to: the same position or atom, with
the other sign. -/
def comp : RayKey n → RayKey n
  | .c b v => .c (!b) v
  | .t b a => .t (!b) a

/-- The position of a key: that of a `c`-ray, or the atom of a `t`-ray. -/
def pos : RayKey n → Fin n
  | .c _ v => v
  | .t _ a => a

theorem comp_comp (κ : RayKey n) : κ.comp.comp = κ := by
  cases κ <;> simp [comp]

theorem comp_ne (κ : RayKey n) : κ.comp ≠ κ := by
  cases κ <;> simp [comp]

theorem pos_comp (κ : RayKey n) : κ.comp.pos = κ.pos := by
  cases κ <;> rfl

end RayKey

/-- `t · u` determines `t` and `u`. -/
theorem dot_inj {t u t' u' : Term signature} (h : dot t u = dot t' u') : t = t' ∧ u = u' := by
  have h' := eq_of_heq (Term.app.inj h).2
  exact ⟨by simpa using congrFun h' ⟨0, by decide⟩, by simpa using congrFun h' ⟨1, by decide⟩⟩

/-- The argument of a term whose head takes one. -/
private def argument : Term signature → Term signature
  | .var x => .var x
  | .app h args => if hpos : 0 < h.arity then args ⟨0, hpos⟩ else .var 0

private theorem argument_colouredWith (k : Colour) (b : Bool) (t : Term signature) :
    argument (colouredWith k b t) = t := by
  cases k <;> rfl

/-- `±k.t` determines its sign, its colour and `t`. -/
theorem colouredWith_inj {k k' : Colour} {b b' : Bool} {t t' : Term signature}
    (h : colouredWith k b t = colouredWith k' b' t') : b = b' ∧ k = k' ∧ t = t' := by
  have hh := Head.colour.inj (Term.app.inj h).1
  refine ⟨hh.1, ?_, ?_⟩
  · cases k <;> cases k' <;> first | rfl | exact absurd hh.2 (by decide)
  · rw [← argument_colouredWith k b t, h, argument_colouredWith]

/-- `p_v(t)` determines `v`. -/
theorem located_eq_located {v v' : Fin n} {t t' : Term signature}
    (h : located v t = located v' t') : v = v' := by
  have := Head.plain.inj (Term.app.inj h).1
  exact Fin.ext (by omega)

/-- **A route is determined by its path term.** -/
theorem pathTerm_inj : ∀ {π π' : List Branch}, pathTerm π = pathTerm π' → π = π'
  | [], [], _ => rfl
  | [], _ :: _, h => by cases h
  | _ :: _, [], h => by cases h
  | b :: bs, b' :: bs', h => by
      rw [pathTerm_cons, pathTerm_cons] at h
      rw [branch_eq_of_dot h, pathTerm_inj (dot_inj h).2]

/-- `b₁ · (b₂ · (… · t))`: a path term with `t` in place of `X`. -/
private def pathOn : List Branch → Term signature → Term signature
  | [], t => t
  | b :: bs, t => dot (branchTerm b) (pathOn bs t)

private theorem subst_pathTerm_eq (θ : Nat → Term signature) :
    ∀ π : List Branch, Term.subst θ (pathTerm π) = pathOn π (θ 0)
  | [] => rfl
  | b :: bs => by
      rw [pathTerm_cons, subst_dot, subst_branchTerm, subst_pathTerm_eq θ bs]
      rfl

/-- **Two path terms unify only when one route extends the other.** -/
private theorem prefix_of_pathOn_eq : ∀ {π π' : List Branch} {t t' : Term signature},
    pathOn π t = pathOn π' t' → π <+: π' ∨ π' <+: π
  | [], _, _, _, _ => Or.inl List.nil_prefix
  | _ :: _, [], _, _, _ => Or.inr List.nil_prefix
  | b :: bs, b' :: bs', t, t', h => by
      have hb := branch_eq_of_dot h
      subst hb
      rcases prefix_of_pathOn_eq (dot_inj h).2 with h | h
      · exact Or.inl (List.cons_prefix_cons.mpr ⟨rfl, h⟩)
      · exact Or.inr (List.cons_prefix_cons.mpr ⟨rfl, h⟩)

namespace ProofStructure

variable {p : ProofStructure n}

/-- **The ray of a key**: `±c.p_v(g·X)` for `c b v`, and `±t.addr_S(a, X)` for `t b a`, when
the atom `a` has an address. -/
def keyRay (p : ProofStructure n) : RayKey n → Term signature
  | .c b v => coloured b (located v gX)
  | .t b a => match p.address? a with
      | some (c, π) => colouredWith .t b (located c (pathTerm π))
      | none => colouredWith .t b X

/-- A key **is in use**: a `c`-key at a live position, or a `t`-key at an atom, an end of an
axiom with an address. -/
def KeyInUse (p : ProofStructure n) : RayKey n → Prop
  | .c _ v => v ∈ p.live
  | .t _ a => a ∈ (p.axioms.flatMap fun e => [e.1, e.2]) ∧ (p.address? a).isSome

theorem keyRay_c (b : Bool) (v : Fin n) : p.keyRay (.c b v) = coloured b (located v gX) := rfl

theorem keyRay_t {b : Bool} {a c : Fin n} {π : List Branch} (h : p.address? a = some (c, π)) :
    p.keyRay (.t b a) = colouredWith .t b (located c (pathTerm π)) := by
  simp only [keyRay, h]

/-- **A key's ray determines the key**, among the keys in use. -/
theorem keyRay_inj (hwf : p.WellFormed = true) {κ κ' : RayKey n} (hκ : p.KeyInUse κ)
    (hκ' : p.KeyInUse κ') (h : p.keyRay κ = p.keyRay κ') : κ = κ' := by
  cases κ with
  | c b v =>
      cases κ' with
      | c b' v' =>
          obtain ⟨hb, hv⟩ := coloured_located_inj h
          rw [hb, hv]
      | t b' a' =>
          obtain ⟨cπ', hcπ'⟩ := Option.isSome_iff_exists.mp hκ'.2
          rw [keyRay_c, keyRay_t hcπ'] at h
          exact absurd (colouredWith_inj h).2.1 (by decide)
  | t b a =>
      obtain ⟨cπ, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
      cases κ' with
      | c b' v' =>
          rw [keyRay_c, keyRay_t hcπ] at h
          exact absurd (colouredWith_inj h).2.1 (by decide)
      | t b' a' =>
          obtain ⟨cπ', hcπ'⟩ := Option.isSome_iff_exists.mp hκ'.2
          rw [keyRay_t hcπ, keyRay_t hcπ'] at h
          obtain ⟨hb, -, hargs⟩ := colouredWith_inj h
          have hc : cπ.1 = cπ'.1 := located_eq_located hargs
          obtain ⟨c, π⟩ := cπ
          obtain ⟨c', π'⟩ := cπ'
          simp only at hc
          subst hc
          have hπ := pathTerm_inj (located_inj hargs)
          subst hπ
          rw [hb, eq_of_address hwf hcπ hcπ']

/-! ## Links between the rays of keys -/

/-- `±k.u` is `colouredBy` with `k`'s symbol. -/
theorem colouredWith_eq_colouredBy (k : Colour) (b : Bool) (u : Term signature) :
    colouredWith k b u = colouredBy k.symbol k.colourable b u := rfl

private theorem selectCT_c (b : Bool) : selectCT b Colour.c.symbol := Or.inl rfl

private theorem selectCT_t (b : Bool) : selectCT b Colour.t.symbol := Or.inr rfl

/-- **The rays of a key and of its complement are linked** for `{±c} ∪ {±t}`. -/
theorem dual_keyRay_comp {κ : RayKey n} (hκ : p.KeyInUse κ) :
    Dual selectCT (p.keyRay κ) (p.keyRay κ.comp) := by
  cases κ with
  | c b v => exact (dual_c b v).mono fun _ _ h => Or.inl h
  | t b a =>
      obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
      show Dual selectCT (p.keyRay (.t b a)) (p.keyRay (.t (!b) a))
      rw [keyRay_t hcπ, keyRay_t hcπ, colouredWith_eq_colouredBy, colouredWith_eq_colouredBy,
        dual_colouredBy_iff (plainTerm_located c (plainTerm_pathTerm π))
          (plainTerm_located c (plainTerm_pathTerm π))]
      refine ⟨selectCT_t b, selectCT_t (!b), (Bool.not_not b).symm, rfl, fun _ => X, ?_⟩
      rw [((plainTerm_located c (plainTerm_pathTerm π)).rename _).opposite_eq, Term.subst_rename,
        Term.subst_rename, subst_located]

/-- **Rays of keys in use are linked only when the keys are complementary**: `c`-rays at one
position with opposite signs, or a `t`-ray of the test and one of the vehicle at one atom,
since no address of an atom extends another's. -/
theorem eq_comp_of_dual_keyRay (hwf : p.WellFormed = true) {κ κ' : RayKey n}
    (hκ : p.KeyInUse κ) (hκ' : p.KeyInUse κ') (h : Dual selectCT (p.keyRay κ) (p.keyRay κ')) :
    κ' = κ.comp := by
  cases κ with
  | c b v =>
      cases κ' with
      | c b' v' =>
          rw [keyRay_c, keyRay_c] at h
          change Dual selectCT (colouredBy _ Colour.c.colourable b (located v gX))
            (colouredBy _ Colour.c.colourable b' (located v' gX)) at h
          obtain ⟨-, -, hb, -, θ, hθ⟩ :=
            (dual_colouredBy_iff (plainTerm_located v plainTerm_gX)
              (plainTerm_located v' plainTerm_gX)).mp h
          have hv := eq_of_located_unify hθ
          subst hv
          rw [hb]
          simp [RayKey.comp]
      | t b' a' =>
          obtain ⟨⟨c', π'⟩, hcπ'⟩ := Option.isSome_iff_exists.mp hκ'.2
          rw [keyRay_c, keyRay_t hcπ'] at h
          change Dual selectCT (colouredBy _ Colour.c.colourable b (located v gX))
            (colouredBy _ Colour.t.colourable b' (located c' (pathTerm π'))) at h
          obtain ⟨-, -, -, hf, -⟩ :=
            (dual_colouredBy_iff (plainTerm_located v plainTerm_gX)
              (plainTerm_located c' (plainTerm_pathTerm π'))).mp h
          exact absurd hf (by decide)
  | t b a =>
      obtain ⟨⟨c, π⟩, hcπ⟩ := Option.isSome_iff_exists.mp hκ.2
      cases κ' with
      | c b' v' =>
          rw [keyRay_t hcπ, keyRay_c] at h
          change Dual selectCT (colouredBy _ Colour.t.colourable b (located c (pathTerm π)))
            (colouredBy _ Colour.c.colourable b' (located v' gX)) at h
          obtain ⟨-, -, -, hf, -⟩ :=
            (dual_colouredBy_iff (plainTerm_located c (plainTerm_pathTerm π))
              (plainTerm_located v' plainTerm_gX)).mp h
          exact absurd hf (by decide)
      | t b' a' =>
          obtain ⟨⟨c', π'⟩, hcπ'⟩ := Option.isSome_iff_exists.mp hκ'.2
          rw [keyRay_t hcπ, keyRay_t hcπ'] at h
          change Dual selectCT (colouredBy _ Colour.t.colourable b (located c (pathTerm π)))
            (colouredBy _ Colour.t.colourable b' (located c' (pathTerm π'))) at h
          obtain ⟨-, -, hb, -, θ, hθ⟩ :=
            (dual_colouredBy_iff (plainTerm_located c (plainTerm_pathTerm π))
              (plainTerm_located c' (plainTerm_pathTerm π'))).mp h
          have hc := eq_of_located_unify hθ
          subst hc
          rw [((plainTerm_located c (plainTerm_pathTerm π')).rename _).opposite_eq,
            Term.subst_rename, Term.subst_rename, subst_located, subst_located] at hθ
          have hπ := located_inj hθ
          rw [subst_pathTerm_eq, subst_pathTerm_eq] at hπ
          have hππ : π = π' := by
            rcases prefix_of_pathOn_eq hπ with ⟨ρ, hρ⟩ | ⟨ρ, hρ⟩
            · subst hρ
              rw [eq_nil_of_address_append hwf hcπ hcπ', List.append_nil]
            · subst hρ
              rw [eq_nil_of_address_append hwf hcπ' hcπ, List.append_nil]
          subst hππ
          rw [eq_of_address hwf hcπ' hcπ, hb]
          simp [RayKey.comp]

end ProofStructure

/-! ## The stars of a test beside its vehicle -/

/-- The premise a switched par link keeps: its right one when `b`, its left one otherwise. -/
def BinaryLink.chosen (l : BinaryLink n) (b : Bool) : Fin n := if b then l.right else l.left

/-- The premise a switched par link detaches. -/
def BinaryLink.detached (l : BinaryLink n) (b : Bool) : Fin n := if b then l.left else l.right

namespace ProofStructure

variable {p : ProofStructure n}

/-- An atom's star, by its keys: `[−t.addr_S(v, X), +c.p_v(g·X)]`. -/
theorem atomTestStar?_eq {v : Fin n} {st : RawStar signature} (h : p.atomTestStar? v = some st) :
    (p.address? v).isSome ∧ st = binaryStar (p.keyRay (.t false v)) (p.keyRay (.c true v)) := by
  unfold atomTestStar? at h
  cases ha : p.address? v with
  | none => simp [ha] at h
  | some cπ =>
      obtain ⟨c, π⟩ := cπ
      simp only [ha, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
      refine ⟨rfl, ?_⟩
      rw [← h, keyRay_t ha]
      rfl

/-- An axiom's vehicle star, by its keys: `[+t.addr_S(e⃖, X), +t.addr_S(e⃗, X)]`. -/
theorem axiomStarWith?_t_eq {e : Edge n} {st : RawStar signature}
    (h : p.axiomStarWith? .t e = some st) :
    (p.address? e.1).isSome ∧ (p.address? e.2).isSome ∧
      st = binaryStar (p.keyRay (.t true e.1)) (p.keyRay (.t true e.2)) := by
  unfold axiomStarWith? at h
  cases h₁ : p.address? e.1 with
  | none => simp [h₁] at h
  | some cπ₁ =>
      cases h₂ : p.address? e.2 with
      | none => simp [h₁, h₂] at h
      | some cπ₂ =>
          obtain ⟨c₁, π₁⟩ := cπ₁
          obtain ⟨c₂, π₂⟩ := cπ₂
          simp only [h₁, h₂, Option.bind_eq_bind, Option.bind_some, Option.pure_def,
            Option.some.injEq] at h
          refine ⟨rfl, rfl, ?_⟩
          rw [← h, keyRay_t h₁, keyRay_t h₂]

/-- A ray at a star of a union, as a ray of one part, at the same position. -/
theorem _root_.TranscendentalSyntax.SourceStellar.IndexedRay.disjointUnion_parts
    {Φ Ψ : RawConstellation signature} {k : Nat}
    (r : IndexedRay (Φ.disjointUnion Ψ) k) :
    (k % 2 = 0 ∧ ∃ st, Φ (k / 2) = some st ∧ ∃ i : Fin st.1, r.index.val = i.val ∧
        r.value = st.2 i) ∨
      (k % 2 = 1 ∧ ∃ st, Ψ (k / 2) = some st ∧ ∃ i : Fin st.1, r.index.val = i.val ∧
        r.value = st.2 i) := by
  obtain ⟨m, star, found, i⟩ := r
  unfold RawConstellation.disjointUnion at found
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at found
    exact .inl ⟨hk, ⟨m, star⟩, found, i, rfl, rfl⟩
  · rw [ite_eq_right hk] at found
    exact .inr ⟨by omega, ⟨m, star⟩, found, i, rfl, rfl⟩

/-! ## The keys of the stars, against the switching graph -/

/-- **The keys of the stars of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`**, star by star: an atom's
`[−t, +c]`, a tensor link's `[−c, −c, +c]`, a switched par link's `[−c, +c]` and `[−c]`, a
conclusion's `[−c]` (its root is uncoloured) and an axiom's vehicle star `[+t, +t]`. -/
def starKeys (p : ProofStructure n) (choices : List Bool) : List (List (RayKey n)) :=
  (p.axioms.flatMap fun e => [e.1, e.2]).map (fun v => [.t false v, .c true v]) ++
    p.tensors.map (fun l => [.c false l.left, .c false l.right, .c true l.principal]) ++
    (p.pars.zip choices).flatMap (fun lb =>
      [[.c false (lb.1.chosen lb.2), .c true lb.1.principal], [.c false (lb.1.detached lb.2)]]) ++
    p.conclusions.map (fun v => [.c false v]) ++
    p.axioms.map (fun e => [.t true e.1, .t true e.2])

/-- An edge of a switching graph from a tensor or par link's conclusion `w` to a premise `u`
it keeps: either premise of a tensor link, the chosen premise of a par link. -/
def PremiseEdge (p : ProofStructure n) (choices : List Bool) (w u : Fin n) : Prop :=
  (∃ l ∈ p.tensors, l.principal = w ∧ (l.left = u ∨ l.right = u)) ∨
    ∃ l b, (l, b) ∈ p.pars.zip choices ∧ l.principal = w ∧ l.chosen b = u

theorem switching_edges (choices : List Bool) : (p.switching choices).edges =
    p.axioms ++ (p.tensors.flatMap (fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
      (p.pars.zip choices).map (fun lb => (lb.1.principal, lb.1.chosen lb.2)) ++ p.cuts) := by
  unfold switching BinaryLink.chosen
  simp only [List.append_assoc]
  congr 3
  apply List.map_congr_left
  intro lb _
  obtain ⟨l, b⟩ := lb
  cases b <;> rfl

/-- The first edges of a switching graph are the axioms. -/
theorem switching_edges_getElem_axiom (choices : List Bool) {m : Nat}
    (hm : m < p.axioms.length) :
    (p.switching choices).edges[m]'(by
        rw [switching_edges]; simp only [List.length_append]; omega) = p.axioms[m] := by
  simp only [switching_edges]
  rw [List.getElem_append_left hm]

theorem mem_starKeys {choices : List Bool} {ks : List (RayKey n)} :
    ks ∈ p.starKeys choices ↔
      (∃ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), ks = [.t false v, .c true v]) ∨
        (∃ l ∈ p.tensors, ks = [.c false l.left, .c false l.right, .c true l.principal]) ∨
        (∃ l b, (l, b) ∈ p.pars.zip choices ∧ ks = [.c false (l.chosen b), .c true l.principal]) ∨
        (∃ l b, (l, b) ∈ p.pars.zip choices ∧ ks = [.c false (l.detached b)]) ∨
        (∃ v ∈ p.conclusions, ks = [.c false v]) ∨
        (∃ e ∈ p.axioms, ks = [.t true e.1, .t true e.2]) := by
  unfold starKeys
  constructor
  · intro h
    rcases List.mem_append.mp h with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
            exact .inl ⟨v, hv, rfl⟩
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
            exact .inr (.inl ⟨l, hl, rfl⟩)
        · obtain ⟨⟨l, b⟩, hlb, h⟩ := List.mem_flatMap.mp h
          rcases List.mem_cons.mp h with rfl | h
          · exact .inr (.inr (.inl ⟨l, b, hlb, rfl⟩))
          · rw [List.mem_singleton] at h
            subst h
            exact .inr (.inr (.inr (.inl ⟨l, b, hlb, rfl⟩)))
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
        exact .inr (.inr (.inr (.inr (.inl ⟨v, hv, rfl⟩))))
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
      exact .inr (.inr (.inr (.inr (.inr ⟨e, he, rfl⟩))))
  · rintro (⟨v, hv, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨v, hv, rfl⟩ |
      ⟨e, he, rfl⟩)
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_append_right _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(l, b), hlb, by simp⟩)))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(l, b), hlb, by simp⟩)))
    · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨e, he, rfl⟩)

/-- **A star with a positive `c`-key is its position's**: its other keys are the position's
`t`-key, when it is an atom, and the negative keys of the premises it keeps. -/
theorem starKeys_c_true {choices : List Bool} {ks : List (RayKey n)} {v : Fin n} {κ : RayKey n}
    (hks : ks ∈ p.starKeys choices) (hv : .c true v ∈ ks) (hκ : κ ∈ ks) :
    κ = .c true v ∨ κ = .t false v ∨ ∃ u, p.PremiseEdge choices v u ∧ κ = .c false u := by
  rcases mem_starKeys.mp hks with ⟨w, -, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨l, b, -, rfl⟩ |
      ⟨w, -, rfl⟩ | ⟨e, -, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, RayKey.c.injEq,
      reduceCtorEq, false_and, or_self, Bool.true_eq_false,
      true_and, false_or] at hv hκ
  · subst hv
    rcases hκ with rfl | rfl
    · exact .inr (.inl rfl)
    · exact .inl rfl
  · subst hv
    rcases hκ with rfl | rfl | rfl
    · exact .inr (.inr ⟨l.left, .inl ⟨l, hl, rfl, .inl rfl⟩, rfl⟩)
    · exact .inr (.inr ⟨l.right, .inl ⟨l, hl, rfl, .inr rfl⟩, rfl⟩)
    · exact .inl rfl
  · subst hv
    rcases hκ with rfl | rfl
    · exact .inr (.inr ⟨l.chosen b, .inr ⟨l, b, hlb, rfl, rfl⟩, rfl⟩)
    · exact .inl rfl

/-- **A star with a negative `c`-key and another key is that of the link the position is a kept
premise of.** -/
theorem starKeys_c_false {choices : List Bool} {ks : List (RayKey n)} {v : Fin n} {κ : RayKey n}
    (hks : ks ∈ p.starKeys choices) (hv : .c false v ∈ ks) (hκ : κ ∈ ks)
    (hne : κ ≠ .c false v) : ∃ w, p.PremiseEdge choices w v ∧ .c true w ∈ ks := by
  rcases mem_starKeys.mp hks with ⟨w, -, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨l, b, -, rfl⟩ |
      ⟨w, -, rfl⟩ | ⟨e, -, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, RayKey.c.injEq,
      reduceCtorEq, false_and, or_self, Bool.false_eq_true,
      true_and] at hv hκ
  · refine ⟨l.principal, ?_, by simp⟩
    rcases hv with rfl | rfl
    · exact .inl ⟨l, hl, rfl, .inl rfl⟩
    · exact .inl ⟨l, hl, rfl, .inr rfl⟩
  · subst hv
    exact ⟨l.principal, .inr ⟨l, b, hlb, rfl, rfl⟩, by simp⟩
  · subst hv
    exact absurd hκ hne
  · subst hv
    exact absurd hκ hne

/-- **A star with a positive `t`-key is an axiom's vehicle star.** -/
theorem starKeys_t_true {choices : List Bool} {ks : List (RayKey n)} {v : Fin n}
    (hks : ks ∈ p.starKeys choices) (hv : .t true v ∈ ks) :
    ∃ e ∈ p.axioms, ks = [.t true e.1, .t true e.2] := by
  rcases mem_starKeys.mp hks with ⟨w, -, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨l, b, -, rfl⟩ |
      ⟨w, -, rfl⟩ | ⟨e, he, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, RayKey.t.injEq,
      reduceCtorEq, false_and, or_self, Bool.true_eq_false,
      true_and] at hv
  exact ⟨e, he, rfl⟩

/-- **A star with a negative `t`-key is its atom's.** -/
theorem starKeys_t_false {choices : List Bool} {ks : List (RayKey n)} {v : Fin n}
    (hks : ks ∈ p.starKeys choices) (hv : .t false v ∈ ks) : .c true v ∈ ks := by
  rcases mem_starKeys.mp hks with ⟨w, -, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨l, b, -, rfl⟩ |
      ⟨w, -, rfl⟩ | ⟨e, he, rfl⟩ <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false, RayKey.t.injEq,
      reduceCtorEq, false_and, or_self, Bool.false_eq_true,
      true_and] at hv
  subst hv
  simp

/-- **A star with two keys has a positive `c`-key, or is a vehicle star.** -/
theorem starKeys_two {choices : List Bool} {ks : List (RayKey n)} {κ κ' : RayKey n}
    (hks : ks ∈ p.starKeys choices) (hκ : κ ∈ ks) (hκ' : κ' ∈ ks) (hne : κ ≠ κ') :
    (∃ v, .c true v ∈ ks) ∨ ∃ e ∈ p.axioms, ks = [.t true e.1, .t true e.2] := by
  rcases mem_starKeys.mp hks with ⟨w, -, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨l, b, -, rfl⟩ |
      ⟨w, -, rfl⟩ | ⟨e, he, rfl⟩
  · exact .inl ⟨w, by simp⟩
  · exact .inl ⟨l.principal, by simp⟩
  · exact .inl ⟨l.principal, by simp⟩
  · simp only [List.mem_singleton] at hκ hκ'
    exact absurd (hκ.trans hκ'.symm) hne
  · simp only [List.mem_singleton] at hκ hκ'
    exact absurd (hκ.trans hκ'.symm) hne
  · exact .inr ⟨e, he, rfl⟩

/-- An axiom joins its ends in every switching graph. -/
theorem reach_of_mem_axioms {choices : List Bool} {e : Edge n} (he : e ∈ p.axioms) :
    (p.switching choices).Reach e.1 e.2 := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  have hj' : j < (p.switching choices).edges.length := by
    rw [switching_edges]
    simp only [List.length_append]
    omega
  have := SwitchingGraph.Reach.single (g := p.switching choices) (⟨j, hj'⟩, false)
  rwa [SwitchingGraph.tail_false, SwitchingGraph.head_false,
    switching_edges_getElem_axiom choices hj] at this

/-! ## The keys in use -/

/-- A key's ray is coloured, so not plain. -/
theorem not_plainTerm_keyRay (κ : RayKey n) : ¬ PlainTerm (p.keyRay κ) := by
  intro h
  cases κ with
  | c b v => cases h
  | t b a =>
      cases ha : p.address? a with
      | none =>
          simp only [keyRay, ha] at h
          cases h
      | some cπ =>
          obtain ⟨c, π⟩ := cπ
          rw [keyRay_t ha] at h
          cases h

/-- **Every end of an axiom has an address**, when the test is constructed. -/
theorem address?_isSome_of_test? {choices : List Bool} {R : RawConstellation signature}
    (hR : p.test? choices = some R) {v : Fin n} (hv : v ∈ p.axioms.flatMap fun e => [e.1, e.2]) :
    (p.address? v).isSome := by
  obtain ⟨-, atoms, hatoms, -⟩ := test?_stars hR
  obtain ⟨st, hst⟩ := List.exists_of_mapM_mem hatoms hv
  exact (atomTestStar?_eq hst).1

/-- **The keys of the stars are in use.** -/
theorem keyInUse_of_mem_starKeys (hwf : p.WellFormed = true) {choices : List Bool}
    (hends : ∀ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? v).isSome)
    {ks : List (RayKey n)} {κ : RayKey n} (hks : ks ∈ p.starKeys choices) (hκ : κ ∈ ks) :
    p.KeyInUse κ := by
  obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  have hlive : ∀ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), v ∈ p.live := fun v hv => by
    obtain ⟨e, he, hev⟩ := exists_axiom_of_mem_ends hv
    exact mem_live_of_mem_axioms hwf he hev
  rcases mem_starKeys.mp hks with ⟨v, hv, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ |
      ⟨l, b, hlb, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact ⟨hv, hends v hv⟩
    · exact hlive v hv
  · have h := hlk l (List.mem_append_left _ hl)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl | rfl
    · exact h.2.1
    · exact h.2.2
    · exact h.1
  · have h := hlk l (List.mem_append_right _ (List.of_mem_zip hlb).1)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · show l.chosen b ∈ p.live
      unfold BinaryLink.chosen
      cases b
      · exact h.2.1
      · exact h.2.2
    · exact h.1
  · have h := hlk l (List.mem_append_right _ (List.of_mem_zip hlb).1)
    simp only [List.mem_singleton] at hκ
    subst hκ
    show l.detached b ∈ p.live
    unfold BinaryLink.detached
    cases b
    · exact h.2.2
    · exact h.2.1
  · simp only [List.mem_singleton] at hκ
    subst hκ
    exact (List.mem_filter.mp hv).1
  · have h₁ : e.1 ∈ p.axioms.flatMap (fun e => [e.1, e.2]) :=
      List.mem_flatMap.mpr ⟨e, he, by simp⟩
    have h₂ : e.2 ∈ p.axioms.flatMap (fun e => [e.1, e.2]) :=
      List.mem_flatMap.mpr ⟨e, he, by simp⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact ⟨h₁, hends _ h₁⟩
    · exact ⟨h₂, hends _ h₂⟩

/-- A ray of a star found at an index is the star's ray at its position. -/
theorem _root_.TranscendentalSyntax.SourceStellar.IndexedRay.exists_eq_of_found
    {Φ : RawConstellation signature} {k : Nat} (r : IndexedRay Φ k)
    {st : RawStar signature} (h : Φ k = some st) :
    ∃ i : Fin st.1, r.index.val = i.val ∧ r.value = st.2 i := by
  obtain ⟨m, star, found, i⟩ := r
  have hst : (⟨m, star⟩ : RawStar signature) = st := Option.some.inj (found.symm.trans h)
  subst hst
  exact ⟨i, rfl, rfl⟩

/-- The comp of a key in use is in use. -/
theorem KeyInUse.comp {κ : RayKey n} (h : p.KeyInUse κ) : p.KeyInUse κ.comp := by
  cases κ <;> exact h

/-- The position of a key in use is live. -/
theorem KeyInUse.pos_live (hwf : p.WellFormed = true) {κ : RayKey n} (h : p.KeyInUse κ) :
    κ.pos ∈ p.live := by
  cases κ with
  | c b v => exact h
  | t b a =>
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends h.1
      exact mem_live_of_mem_axioms hwf he hea

end ProofStructure

/-! ## Walks in the dependency graph, as lists -/

/-- **No traversal traverses itself back**: that would link a ray to itself. -/
theorem _root_.TranscendentalSyntax.SourceStellar.DependencyDart.not_reverses_self
    {Φ : RawConstellation signature} {A : Bool → Nat → Prop} (t : DependencyDart Φ A) :
    ¬ t.Reverses t := by
  rintro ⟨h1, h2, -, -⟩
  have hd := t.rays_dual
  rw [IndexedRay.value_eq_of_eq
    (by rw [← DependencyDart.tail_eq, ← DependencyDart.head_eq, h1]) t.tailRay.2 t.headRay.2
    (by rw [← DependencyDart.tailPosition_eq, ← DependencyDart.headPosition_eq, h2])] at hd
  exact not_dual_self A _ hd

/-- Traversing back is symmetric. -/
theorem _root_.TranscendentalSyntax.SourceStellar.DependencyDart.Reverses.symm
    {Φ : RawConstellation signature} {A : Bool → Nat → Prop} {t u : DependencyDart Φ A}
    (h : t.Reverses u) : u.Reverses t :=
  ⟨h.2.2.1.symm, h.2.2.2.symm, h.1.symm, h.2.1.symm⟩

/-- **A non-backtracking walk of a dependency graph, as a chain of traversals.** -/
theorem _root_.TranscendentalSyntax.SourceStellar.DependencyWalk.exists_chain
    {Φ : RawConstellation signature} {A : Bool → Nat → Prop} {t l : DependencyDart Φ A}
    (h : DependencyWalk t l) :
    ∃ ds : List (DependencyDart Φ A),
      DartChain DependencyDart.tail DependencyDart.head DependencyDart.Reverses (t :: ds) ∧
        (t :: ds).getLast (List.cons_ne_nil _ _) = l := by
  induction h with
  | single t => exact ⟨[], .single t, rfl⟩
  | @cons t u l chain forward _ ih =>
      obtain ⟨ds, hc, hl⟩ := ih
      exact ⟨u :: ds, .cons chain forward hc, by
        rw [List.getLast_cons (List.cons_ne_nil _ _)]; exact hl⟩

/-- **A closed non-backtracking walk of a dependency graph can be cut to a cycle of traversals.** -/
theorem _root_.TranscendentalSyntax.SourceStellar.DependencyWalk.exists_dartCycle
    {Φ : RawConstellation signature} {A : Bool → Nat → Prop} {t l : DependencyDart Φ A}
    (h : DependencyWalk t l) (hcl : l.head = t.tail) :
    ∃ cs : List (DependencyDart Φ A),
      DartCycle DependencyDart.tail DependencyDart.head DependencyDart.Reverses cs := by
  obtain ⟨ds, hc, hl⟩ := h.exists_chain
  exact exists_dartCycle_of_closed (fun _ _ h => ⟨h.1, h.2.2.1⟩) (fun _ _ h => h.symm)
    DependencyDart.not_reverses_self hc (by rw [hl]; exact hcl)

/-- **Joining two walks of a dependency graph**, when the second leaves the star where the first
arrives without traversing the first's last link back. -/
theorem _root_.TranscendentalSyntax.SourceStellar.DependencyWalk.append
    {Φ : RawConstellation signature} {A : Bool → Nat → Prop} {t l t' l' : DependencyDart Φ A}
    (h₁ : DependencyWalk t l) (h₂ : DependencyWalk t' l') (hc : t'.tail = l.head)
    (hf : ¬ l.Reverses t') : DependencyWalk t l' := by
  induction h₁ with
  | single t => exact .cons hc hf h₂
  | cons chain forward _ ih => exact .cons chain forward (ih hc hf)

/-! ## Connected constellations -/

/-- A constellation is **link-connected** for `A` when each of its stars reaches each other
one through links: its dependency graph `D[Φ; A]` is connected. -/
def _root_.TranscendentalSyntax.SourceStellar.RawConstellation.LinkConnected
    (Φ : RawConstellation signature) (A : Bool → Nat → Prop) : Prop :=
  ∀ i j, (Φ i).isSome → (Φ j).isSome → Φ.LinkReach A i j

theorem _root_.TranscendentalSyntax.SourceStellar.RawConstellation.Linked.symm {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop} {i j : Nat} (h : Φ.Linked A i j) :
    Φ.Linked A j i := by
  obtain ⟨r, s, hd⟩ := h
  exact ⟨s, r, hd.symm⟩

theorem _root_.TranscendentalSyntax.SourceStellar.RawConstellation.LinkReach.trans {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop} {i j k : Nat}
    (h₁ : Φ.LinkReach A i j) (h₂ : Φ.LinkReach A j k) : Φ.LinkReach A i k := by
  induction h₂ with
  | refl => exact h₁
  | tail _ hl ih => exact .tail ih hl

theorem _root_.TranscendentalSyntax.SourceStellar.RawConstellation.LinkReach.single {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop} {i j : Nat} (h : Φ.Linked A i j) :
    Φ.LinkReach A i j :=
  .tail .refl h

theorem _root_.TranscendentalSyntax.SourceStellar.RawConstellation.LinkReach.symm {σ : Signature}
    {Φ : RawConstellation σ} {A : Bool → Nat → Prop} {i j : Nat}
    (h : Φ.LinkReach A i j) : Φ.LinkReach A j i := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih => exact (RawConstellation.LinkReach.single hl.symm).trans ih

/-- A traversal links the stars it leaves and reaches. -/
theorem _root_.TranscendentalSyntax.SourceStellar.DependencyDart.linked
    {Φ : RawConstellation signature} {A : Bool → Nat → Prop} (t : DependencyDart Φ A) :
    Φ.Linked A t.tail t.head := by
  have hd := t.rays_dual
  rw [t.tail_eq, t.head_eq]
  exact ⟨t.tailRay.2, t.headRay.2, hd⟩

/-- **A walk of a dependency graph reaches through links.** -/
theorem _root_.TranscendentalSyntax.SourceStellar.DependencyWalk.linkReach
    {Φ : RawConstellation signature} {A : Bool → Nat → Prop} {t l : DependencyDart Φ A}
    (h : DependencyWalk t l) : Φ.LinkReach A t.tail l.head := by
  induction h with
  | single t => exact .single t.linked
  | cons chain _ _ ih =>
      refine (RawConstellation.LinkReach.single ?_).trans ih
      rw [chain]
      exact DependencyDart.linked _

/-! ## The traversals of the axioms' edges, and the stars that carry keys -/

namespace ProofStructure

variable {p : ProofStructure n}

/-- The traversal of the `j`-th axiom from its end `x`. -/
def axiomDart (p : ProofStructure n) (choices : List Bool) {j : Nat} (hj : j < p.axioms.length)
    (x : Bool) : (p.switching choices).Dart :=
  (⟨j, by rw [switching_edges]; simp only [List.length_append]; omega⟩, x)

theorem tail_axiomDart {choices : List Bool} {j : Nat} (hj : j < p.axioms.length) (x : Bool) :
    (p.switching choices).tail (p.axiomDart choices hj x) = axiomEnd p.axioms[j] x := by
  unfold axiomDart axiomEnd
  cases x
  · rw [SwitchingGraph.tail_false]
    exact congrArg Prod.fst (switching_edges_getElem_axiom choices hj)
  · rw [SwitchingGraph.tail_true]
    exact congrArg Prod.snd (switching_edges_getElem_axiom choices hj)

theorem head_axiomDart {choices : List Bool} {j : Nat} (hj : j < p.axioms.length) (x : Bool) :
    (p.switching choices).head (p.axiomDart choices hj x) = axiomEnd p.axioms[j] (!x) := by
  unfold axiomDart axiomEnd
  cases x
  · rw [SwitchingGraph.head_false]
    exact congrArg Prod.snd (switching_edges_getElem_axiom choices hj)
  · rw [SwitchingGraph.head_true]
    exact congrArg Prod.fst (switching_edges_getElem_axiom choices hj)

/-- An end of an axiom is the end of one of the axioms, by its index. -/
theorem exists_axiomEnd {v : Fin n} (hv : v ∈ p.axioms.flatMap fun e => [e.1, e.2]) :
    ∃ (j : Nat) (hj : j < p.axioms.length) (x : Bool), axiomEnd p.axioms[j] x = v := by
  obtain ⟨e, he, hev⟩ := exists_axiom_of_mem_ends hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rcases hev with h | h
  · exact ⟨j, hj, false, h⟩
  · exact ⟨j, hj, true, h⟩

/-- The ends of a premise edge are live. -/
theorem PremiseEdge.live (hwf : p.WellFormed = true) {choices : List Bool} {w u : Fin n}
    (h : p.PremiseEdge choices w u) : w ∈ p.live ∧ u ∈ p.live := by
  obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  rcases h with ⟨l, hl, rfl, rfl | rfl⟩ | ⟨l, b, hlb, rfl, rfl⟩
  · have := hlk l (List.mem_append_left _ hl)
    exact ⟨this.1, this.2.1⟩
  · have := hlk l (List.mem_append_left _ hl)
    exact ⟨this.1, this.2.2⟩
  · have := hlk l (List.mem_append_right _ (List.of_mem_zip hlb).1)
    unfold BinaryLink.chosen
    cases b
    · exact ⟨this.1, this.2.1⟩
    · exact ⟨this.1, this.2.2⟩

theorem axiomDart_reverse {choices : List Bool} {j : Nat} (hj : j < p.axioms.length) (x : Bool) :
    (p.switching choices).reverse (p.axiomDart choices hj x) = p.axiomDart choices hj (!x) := rfl

/-- A star of the union **carries** a key when one of its rays is the key's ray. -/
def Carries (p : ProofStructure n) (Φ : RawConstellation signature) (k : Nat) (κ : RayKey n) :
    Prop :=
  ∃ r : IndexedRay Φ k, r.value = p.keyRay κ

/-- A ray with a key's value, at a star given by an equal index, makes that star carry the key. -/
theorem carries_of_eq {Φ : RawConstellation signature} {i j : Nat} (h : i = j)
    {κ : RayKey n} (r : IndexedRay Φ i) (hr : r.value = p.keyRay κ) : p.Carries Φ j κ := by
  subst h
  exact ⟨r, hr⟩

end ProofStructure

end TranscendentalSyntax.MLL
