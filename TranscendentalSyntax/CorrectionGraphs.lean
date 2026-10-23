import TranscendentalSyntax.ProofStructureTestExistence
import TranscendentalSyntax.SwitchingGraphWalks

/-!
# Correction graphs and the structural realisation of tests

ES2022 Lemma 4.28 (structural realisation): for a proof-structure `S` and a switching `ϕ`,
`D[+t.Φ^ax_S ⊎ Φ_S^{test(ϕ)}] ≃ S^ϕ`. Its proof matches each hyperedge of `S^ϕ` with its star and
each vertex with a pair of matchable rays of opposite colours. This module proves what Thm
4.31's proof takes from it, for a well-formed cut-free structure whose test (#198's
`ProofStructure.test?`) and vehicle (`ProofStructure.testVehicle?`) are constructed, with the
colours `{±c} ∪ {±t}` (`selectCT`): the dependency graph of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S` is
acyclic exactly when the switching graph `S^ϕ` (`ProofStructure.switching`, `ProofStructures`)
is, and connected exactly when it is.

- **Keys.** Each selected ray of the union has a key (`RayKey`, `ProofStructure.keyRay`): `c b v`
  for `±c.p_v(g·X)`, and `t b a` for the address ray `±t.addr_S(a, X)` of an atom `a`. Rays are
  linked exactly when their keys are complementary (`ProofStructure.dual_keyRay_comp`,
  `ProofStructure.eq_comp_of_dual_keyRay`), since no address of an atom extends another's
  (`ProofStructure.eq_nil_of_address_append`), and each key in use is carried by exactly one ray
  (`ProofStructure.union_key_unique`, `ProofStructure.union_carries_of_keyInUse`). The stars
  carry the keys of `ProofStructure.starKeys`, star by star (`ProofStructure.union_keys_iff`,
  `ProofStructure.union_exists_star`): an atom's `[−t, +c]`, a tensor link's `[−c, −c, +c]`, a
  switched par link's `[−c, +c]` and `[−c]`, a conclusion's `[−c]`, and an axiom's vehicle star
  `[+t, +t]`.
- **The correspondence.** A traversal of an edge of `S^ϕ` has a key at the vertex it leaves
  (`ProofStructure.incKey`): the negative `t`-key of an axiom's end; `−c.p_u` at a link's
  conclusion, along the edge to a premise `u` that the switching keeps
  (`ProofStructure.PremiseEdge`); and `+c.p_u` at `u`. Different traversals have different keys
  (`ProofStructure.incKey_inj`), and a traversal's key is carried by the star of the vertex it
  leaves, the star of that vertex's positive `c`-key (`ProofStructure.union_carries_incKey`). So
  the dependency graph is `S^ϕ` with each axiom's edge passing through its vehicle star, and
  leaves added: the conclusions' stars and the par links' detached premises.
- **From `S^ϕ` to the dependency graph** (`ProofStructure.exists_dependencyWalk_of_walk`): a
  non-backtracking walk lifts, an edge to a premise as one link and an axiom as two links through
  its vehicle star. So a cycle of `S^ϕ` gives a closed non-backtracking walk of the dependency
  graph (`ProofStructure.exists_dependencyCycle_of_hasCycle`), as the proof of Thm 4.31 uses.
- **From the dependency graph to `S^ϕ`** (`ProofStructure.forest_eq_false_of_dependencyWalk`): a
  closed non-backtracking walk is cut to a cycle (`DependencyWalk.exists_dartCycle`), whose stars
  are each left and entered by rays of two different keys (`ProofStructure.cycle_two_keys`), the
  keys of two traversals of `S^ϕ`. So the positions whose stars lie on the cycle have degree at
  least two among themselves, and the forest check fails.
- **Lemma 4.28** (`ProofStructure.dependencyAcyclic_iff_forest`,
  `ProofStructure.dependencyAcyclic_iff_not_hasCycle`,
  `ProofStructure.linkConnected_iff_connected`): `DependencyAcyclic` exactly when `S^ϕ` is a
  forest, that is, has no cycle; and the dependency graph is connected
  (`RawConstellation.LinkConnected`: every star reaches every other through links, #202's
  `LinkReach`) exactly when `S^ϕ` is.
- **The criterion through the tests**, for a well-formed, well-typed, cut-free structure:
  `CorrectMIX` exactly when every test's dependency graph beside the vehicle is acyclic
  (`ProofStructure.correctMIX_iff_dependencyAcyclic`), and `CorrectMLL` exactly when the structure
  has a live position and every such graph is acyclic and connected
  (`ProofStructure.correctMLL_iff_dependency`, through `SwitchingGraphWalks`'
  `ProofStructure.correctMLL_iff`).

Scope: ES2022 Defs 4.23–4.24 and Lemma 4.28, for well-formed cut-free structures, with the
library's tests (#198, whose stars Def 4.27 gives by vertex and which are listed here by link)
and switching graphs. Lemma 4.28's `≃` is not stated as an isomorphism of graphs: what is proved
is the correspondence above and its two consequences, acyclicity and connectivity, each an exact
equivalence. Structures with cuts, whose cut stars join the test to the computational content,
are a later step. Def 4.24's certifiability, a labelling making `S` a proof-net, is not reached:
Thms 4.25 and 4.26, which ES2022 cites, are not proved. Read for the library's structures they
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

private theorem colouredWith_eq_colouredBy (k : Colour) (b : Bool) (u : Term signature) :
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

private theorem length_of_mapM {α β : Type} {f : α → Option β} :
    ∀ {L : List α} {M : List β}, L.mapM f = some M → M.length = L.length
  | [], M, h => by
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h
      subst h
      rfl
  | a :: L, M, h => by
      rw [List.mapM_cons] at h
      cases hfa : f a with
      | none => simp [hfa] at h
      | some b =>
          cases hrest : L.mapM f with
          | none => simp [hfa, hrest] at h
          | some bs =>
              have h' : b :: bs = M := by simpa [hfa, hrest] using h
              subst h'
              simp [length_of_mapM hrest]

/-- What `mapM` returns at an index comes from the list's entry there. -/
private theorem exists_of_mapM_getElem? {α β : Type} {f : α → Option β} {L : List α}
    {M : List β} (h : L.mapM f = some M) {m : Nat} {b : β} (hb : M[m]? = some b) :
    ∃ (hm : m < L.length), f L[m] = some b := by
  have hm : m < L.length := by
    rw [← length_of_mapM h]
    exact (List.getElem?_eq_some_iff.mp hb).1
  obtain ⟨b', hb', hf⟩ := List.mapM_getElem? h (List.getElem?_eq_getElem hm)
  rw [hb] at hb'
  cases hb'
  exact ⟨hm, hf⟩

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **The stars of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`, by their keys** (Def 4.27 and §4.3), for a
cut-free structure: an atom's star `[−t.addr_S(v, X), +c.p_v(g·X)]`, a tensor link's
`[−c.p_u(g·X), −c.p_w(g·X), +c.p_v(g·X)]`, a switched par link's star `[−c.p_u(g·X), +c.p_v(g·X)]`
on its kept premise `u` and `[−c.p_w(g·X)]` on the other, a conclusion's `[−c.p_v(g·X), p_v(X)]`,
and, at the odd index `2j + 1`, the `j`-th axiom's vehicle star `[+t.addr_S(e⃖, X),
+t.addr_S(e⃗, X)]`. -/
theorem union_star_cases (hcut : p.cuts = []) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} {st : RawStar signature}
    (h : R.disjointUnion V k = some st) :
    k % 2 = 0 ∧ ((∃ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? v).isSome ∧
        st = binaryStar (p.keyRay (.t false v)) (p.keyRay (.c true v))) ∨
      (∃ l ∈ p.tensors, st = ternaryStar (p.keyRay (.c false l.left))
        (p.keyRay (.c false l.right)) (p.keyRay (.c true l.principal))) ∨
      (∃ l b, (l, b) ∈ p.pars.zip choices ∧
        st = binaryStar (p.keyRay (.c false (l.chosen b))) (p.keyRay (.c true l.principal))) ∨
      (∃ l b, (l, b) ∈ p.pars.zip choices ∧ st = unaryStar (p.keyRay (.c false (l.detached b)))) ∨
      (∃ v ∈ p.conclusions, st = binaryStar (p.keyRay (.c false v)) (located v X))) ∨
      (∃ (j : Nat) (hj : j < p.axioms.length), k = 2 * j + 1 ∧
        (p.address? p.axioms[j].1).isSome ∧ (p.address? p.axioms[j].2).isSome ∧
        st = binaryStar (p.keyRay (.t true p.axioms[j].1)) (p.keyRay (.t true p.axioms[j].2))) := by
  unfold RawConstellation.disjointUnion at h
  by_cases hk : k % 2 = 0
  · rw [ite_eq_left hk] at h
    refine .inl ⟨hk, ?_⟩
    obtain ⟨-, atoms, hatoms, rfl⟩ := test?_stars hR
    have hst := List.mem_of_getElem? h
    simp only [hcut, List.map_nil, List.append_nil, List.mem_append] at hst
    rcases hst with ((hst | hst) | hst) | hst
    · obtain ⟨v, hv, hvst⟩ := List.exists_of_mapM_eq_some hatoms st hst
      exact .inl ⟨v, hv, atomTestStar?_eq hvst⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hst
      exact .inr (.inl ⟨l, hl, rfl⟩)
    · obtain ⟨⟨l, b⟩, hlb, hst⟩ := List.mem_flatMap.mp hst
      unfold parTestStars at hst
      cases b
      · simp only [Bool.false_eq_true, ite_false, List.mem_cons, List.not_mem_nil,
          or_false] at hst
        rcases hst with rfl | rfl
        · exact .inr (.inr (.inl ⟨l, false, hlb, rfl⟩))
        · exact .inr (.inr (.inr (.inl ⟨l, false, hlb, rfl⟩)))
      · simp only [ite_true, List.mem_cons, List.not_mem_nil, or_false] at hst
        rcases hst with rfl | rfl
        · exact .inr (.inr (.inr (.inl ⟨l, true, hlb, rfl⟩)))
        · exact .inr (.inr (.inl ⟨l, true, hlb, rfl⟩))
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hst
      exact .inr (.inr (.inr (.inr ⟨v, hv, rfl⟩)))
  · rw [ite_eq_right hk] at h
    obtain ⟨Vs, hVs, rfl⟩ := testVehicle?_stars hV
    obtain ⟨hj, hst⟩ := exists_of_mapM_getElem? hVs h
    obtain ⟨h₁, h₂, rfl⟩ := axiomStarWith?_t_eq hst
    exact .inr ⟨k / 2, hj, by omega, h₁, h₂, rfl⟩

end Union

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

/-- **The edges of a switching graph after the axioms are its premise edges.** -/
theorem premiseEdge_iff (hcut : p.cuts = []) {choices : List Bool} {w u : Fin n} :
    p.PremiseEdge choices w u ↔ ∃ (m : Nat) (hm : m < (p.switching choices).edges.length),
      p.axioms.length ≤ m ∧ (p.switching choices).edges[m] = (w, u) := by
  have hE := switching_edges (p := p) choices
  rw [hcut, List.append_nil] at hE
  generalize hT : p.tensors.flatMap (fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
    (p.pars.zip choices).map (fun lb => (lb.1.principal, lb.1.chosen lb.2)) = T at hE
  have hlenE : (p.switching choices).edges.length = p.axioms.length + T.length := by
    rw [hE, List.length_append]
  have hget : ∀ (m : Nat) (hm : m < (p.switching choices).edges.length)
      (hle : p.axioms.length ≤ m), (p.switching choices).edges[m] =
        T[m - p.axioms.length]'(by omega) := by
    intro m hm hle
    simp only [hE]
    rw [List.getElem_append_right hle]
  constructor
  · intro h
    have hmem : (w, u) ∈ T := by
      rw [← hT]
      rcases h with ⟨l, hl, rfl, rfl | rfl⟩ | ⟨l, b, hlb, rfl, rfl⟩
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)
      · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨l, hl, by simp⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨(l, b), hlb, rfl⟩)
    obtain ⟨i, hi, hiwu⟩ := List.getElem_of_mem hmem
    refine ⟨p.axioms.length + i, by omega, Nat.le_add_right _ _, ?_⟩
    rw [hget _ _ (Nat.le_add_right _ _)]
    simp only [Nat.add_sub_cancel_left]
    exact hiwu
  · rintro ⟨m, hm, hle, hmwu⟩
    rw [hget m hm hle] at hmwu
    have hmem := List.getElem_mem (l := T) (n := m - p.axioms.length) (by omega)
    rw [hmwu, ← hT] at hmem
    rcases List.mem_append.mp hmem with h | h
    · obtain ⟨l, hl, h⟩ := List.mem_flatMap.mp h
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl ⟨l, hl, rfl, .inl rfl⟩
      · exact .inl ⟨l, hl, rfl, .inr rfl⟩
    · obtain ⟨⟨l, b⟩, hlb, h⟩ := List.mem_map.mp h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .inr ⟨l, b, hlb, rfl, rfl⟩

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

/-- A premise edge joins its ends in the switching graph. -/
theorem PremiseEdge.reach (hcut : p.cuts = []) {choices : List Bool} {w u : Fin n}
    (h : p.PremiseEdge choices w u) : (p.switching choices).Reach w u := by
  obtain ⟨m, hm, -, hmwu⟩ := (premiseEdge_iff hcut).mp h
  have := SwitchingGraph.Reach.single (g := p.switching choices) (⟨m, hm⟩, false)
  rwa [SwitchingGraph.tail_false, SwitchingGraph.head_false, hmwu] at this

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

/-- **The keys of one star are at positions joined in the switching graph.** -/
theorem starKeys_reach (hcut : p.cuts = []) {choices : List Bool} {ks : List (RayKey n)}
    {κ κ' : RayKey n} (hks : ks ∈ p.starKeys choices) (hκ : κ ∈ ks) (hκ' : κ' ∈ ks) :
    (p.switching choices).Reach κ.pos κ'.pos := by
  -- every key of a star is at a position joined to one position of the star
  suffices h : ∃ w, ∀ κ ∈ ks, (p.switching choices).Reach w κ.pos by
    obtain ⟨w, hw⟩ := h
    exact (hw κ hκ).symm.trans (hw κ' hκ')
  rcases mem_starKeys.mp hks with ⟨v, -, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨l, b, -, rfl⟩ |
      ⟨v, -, rfl⟩ | ⟨e, he, rfl⟩
  · refine ⟨v, fun κ hκ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl <;> exact .refl v
  · refine ⟨l.principal, fun κ hκ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl | rfl
    · exact PremiseEdge.reach hcut (.inl ⟨l, hl, rfl, .inl rfl⟩)
    · exact PremiseEdge.reach hcut (.inl ⟨l, hl, rfl, .inr rfl⟩)
    · exact .refl _
  · refine ⟨l.principal, fun κ hκ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact PremiseEdge.reach hcut (.inr ⟨l, b, hlb, rfl, rfl⟩)
    · exact .refl _
  · refine ⟨l.detached b, fun κ hκ => ?_⟩
    simp only [List.mem_singleton] at hκ
    subst hκ
    exact .refl _
  · refine ⟨v, fun κ hκ => ?_⟩
    simp only [List.mem_singleton] at hκ
    subst hκ
    exact .refl _
  · refine ⟨e.1, fun κ hκ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact .refl _
    · exact reach_of_mem_axioms he

/-! ## The stars of the union, by their keys -/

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

private theorem binaryStar_cases {t u : Term signature} (i : Fin (binaryStar t u).1) :
    (binaryStar t u).2 i = t ∨ (binaryStar t u).2 i = u := by
  change (if i.val = 0 then t else u) = t ∨ (if i.val = 0 then t else u) = u
  by_cases h : i.val = 0
  · exact .inl (ite_eq_left h)
  · exact .inr (ite_eq_right h)

private theorem ternaryStar_cases {t u w : Term signature} (i : Fin (ternaryStar t u w).1) :
    (ternaryStar t u w).2 i = t ∨ (ternaryStar t u w).2 i = u ∨ (ternaryStar t u w).2 i = w := by
  change (if i.val = 0 then t else if i.val = 1 then u else w) = t ∨
    (if i.val = 0 then t else if i.val = 1 then u else w) = u ∨
    (if i.val = 0 then t else if i.val = 1 then u else w) = w
  by_cases h0 : i.val = 0
  · exact .inl (ite_eq_left h0)
  · rw [ite_eq_right h0]
    by_cases h1 : i.val = 1
    · exact .inr (.inl (ite_eq_left h1))
    · exact .inr (.inr (ite_eq_right h1))

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **Each star of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S` is one of `starKeys`**: each of its rays is the ray
of one of the list's keys, or plain (a conclusion's root), and each of the list's keys has its
ray in the star. -/
theorem union_star_keys (hcut : p.cuts = []) (hR : p.test? choices = some R)
    (hV : p.testVehicle? = some V) {k : Nat} {st : RawStar signature}
    (h : R.disjointUnion V k = some st) :
    ∃ ks ∈ p.starKeys choices,
      (∀ i : Fin st.1, (∃ κ ∈ ks, st.2 i = p.keyRay κ) ∨ PlainTerm (st.2 i)) ∧
        ∀ κ ∈ ks, ∃ i : Fin st.1, st.2 i = p.keyRay κ := by
  have hlen := (test?_stars hR).1
  rcases union_star_cases hcut hR hV h with ⟨-, ⟨v, hv, -, rfl⟩ | ⟨l, hl, rfl⟩ |
      ⟨l, b, hlb, rfl⟩ | ⟨l, b, hlb, rfl⟩ | ⟨v, hv, rfl⟩⟩ | ⟨j, hj, -, -, -, rfl⟩
  · refine ⟨_, mem_starKeys.mpr (.inl ⟨v, hv, rfl⟩), fun i => .inl ?_, fun κ hκ => ?_⟩
    · rcases binaryStar_cases i with h | h
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · exact ⟨⟨0, (by decide : 0 < 2)⟩, rfl⟩
      · exact ⟨⟨1, (by decide : 1 < 2)⟩, rfl⟩
  · refine ⟨_, mem_starKeys.mpr (.inr (.inl ⟨l, hl, rfl⟩)), fun i => .inl ?_, fun κ hκ => ?_⟩
    · rcases ternaryStar_cases i with h | h | h
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl | rfl
      · exact ⟨⟨0, (by decide : 0 < 3)⟩, rfl⟩
      · exact ⟨⟨1, (by decide : 1 < 3)⟩, rfl⟩
      · exact ⟨⟨2, (by decide : 2 < 3)⟩, rfl⟩
  · refine ⟨_, mem_starKeys.mpr (.inr (.inr (.inl ⟨l, b, hlb, rfl⟩))), fun i => .inl ?_,
      fun κ hκ => ?_⟩
    · rcases binaryStar_cases i with h | h
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · exact ⟨⟨0, (by decide : 0 < 2)⟩, rfl⟩
      · exact ⟨⟨1, (by decide : 1 < 2)⟩, rfl⟩
  · refine ⟨_, mem_starKeys.mpr (.inr (.inr (.inr (.inl ⟨l, b, hlb, rfl⟩)))),
      fun i => .inl ⟨_, List.mem_singleton_self _, rfl⟩, fun κ hκ => ?_⟩
    rw [List.mem_singleton] at hκ
    subst hκ
    exact ⟨⟨0, (by decide : 0 < 1)⟩, rfl⟩
  · refine ⟨_, mem_starKeys.mpr (.inr (.inr (.inr (.inr (.inl ⟨v, hv, rfl⟩))))), fun i => ?_,
      fun κ hκ => ?_⟩
    · rcases binaryStar_cases i with h | h
      · exact .inl ⟨_, List.mem_singleton_self _, h⟩
      · rw [h]
        exact .inr (plainTerm_located v plainTerm_X)
    · rw [List.mem_singleton] at hκ
      subst hκ
      exact ⟨⟨0, (by decide : 0 < 2)⟩, rfl⟩
  · refine ⟨_, mem_starKeys.mpr (.inr (.inr (.inr (.inr (.inr ⟨p.axioms[j],
      List.getElem_mem hj, rfl⟩))))), fun i => .inl ?_, fun κ hκ => ?_⟩
    · rcases binaryStar_cases i with h | h
      · exact ⟨_, by simp, h⟩
      · exact ⟨_, by simp, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
      rcases hκ with rfl | rfl
      · exact ⟨⟨0, (by decide : 0 < 2)⟩, rfl⟩
      · exact ⟨⟨1, (by decide : 1 < 2)⟩, rfl⟩

/-- A ray of a star found at an index is the star's ray at its position. -/
theorem _root_.TranscendentalSyntax.SourceStellar.IndexedRay.exists_eq_of_found
    {Φ : RawConstellation signature} {k : Nat} (r : IndexedRay Φ k)
    {st : RawStar signature} (h : Φ k = some st) :
    ∃ i : Fin st.1, r.index.val = i.val ∧ r.value = st.2 i := by
  obtain ⟨m, star, found, i⟩ := r
  have hst : (⟨m, star⟩ : RawStar signature) = st := Option.some.inj (found.symm.trans h)
  subst hst
  exact ⟨i, rfl, rfl⟩

private theorem binaryStar_pos {t u : Term signature} (i : Fin (binaryStar t u).1) :
    (i.val = 0 ∧ (binaryStar t u).2 i = t) ∨ (i.val = 1 ∧ (binaryStar t u).2 i = u) := by
  have hi : i.val < 2 := i.isLt
  change (i.val = 0 ∧ (if i.val = 0 then t else u) = t) ∨
    (i.val = 1 ∧ (if i.val = 0 then t else u) = u)
  by_cases h : i.val = 0
  · exact .inl ⟨h, ite_eq_left h⟩
  · exact .inr ⟨by omega, ite_eq_right h⟩

private theorem ternaryStar_pos {t u w : Term signature} (i : Fin (ternaryStar t u w).1) :
    (i.val = 0 ∧ (ternaryStar t u w).2 i = t) ∨ (i.val = 1 ∧ (ternaryStar t u w).2 i = u) ∨
      (i.val = 2 ∧ (ternaryStar t u w).2 i = w) := by
  have hi : i.val < 3 := i.isLt
  change (i.val = 0 ∧ (if i.val = 0 then t else if i.val = 1 then u else w) = t) ∨
    (i.val = 1 ∧ (if i.val = 0 then t else if i.val = 1 then u else w) = u) ∨
    (i.val = 2 ∧ (if i.val = 0 then t else if i.val = 1 then u else w) = w)
  by_cases h0 : i.val = 0
  · exact .inl ⟨h0, ite_eq_left h0⟩
  · rw [ite_eq_right h0]
    by_cases h1 : i.val = 1
    · exact .inr (.inl ⟨h1, ite_eq_left h1⟩)
    · exact .inr (.inr ⟨by omega, ite_eq_right h1⟩)

/-- **A ray of the union with a `c`-key is a ray of the test**, at the same position. -/
theorem union_ray_c (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k : Nat}
    (r : IndexedRay (R.disjointUnion V) k) {b : Bool} {v : Fin n} (hv : v ∈ p.live)
    (hr : r.value = p.keyRay (.c b v)) :
    k % 2 = 0 ∧ ∃ r₀ : IndexedRay R (k / 2), r₀.index.val = r.index.val ∧ r₀.value = r.value := by
  rcases IndexedRay.disjointUnion_parts r with ⟨hk, st, hst, i, hi, hrv⟩ | ⟨hk, -, -, -, -, -⟩
  · exact ⟨hk, ⟨st.1, st.2, hst, i⟩, hi.symm, hrv.symm⟩
  · exfalso
    have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
      fun w hw => address?_isSome_of_test? hR hw
    rcases union_star_cases hcut hR hV r.found with ⟨hk', -⟩ | ⟨j, hj, -, -, -, hst⟩
    · omega
    · obtain ⟨i, -, hrv⟩ := IndexedRay.exists_eq_of_found r (r.found.trans (congrArg some hst))
      have hκ : ∀ x : Bool, p.KeyInUse (.t true (axiomEnd p.axioms[j] x)) := fun x =>
        ⟨axiomEnd_mem_ends hj x, hends _ (axiomEnd_mem_ends hj x)⟩
      rcases binaryStar_pos i with ⟨-, hi⟩ | ⟨-, hi⟩
      · have := keyRay_inj hwf (hκ false) (κ' := .c b v) hv (hi.symm.trans (hrv.symm.trans hr))
        cases this
      · have := keyRay_inj hwf (hκ true) (κ' := .c b v) hv (hi.symm.trans (hrv.symm.trans hr))
        cases this

/-- The keys of the stars, by kind, are in use. -/
private theorem keyInUse_kinds (hwf : p.WellFormed = true) :
    (∀ l ∈ p.tensors, ∀ b, p.KeyInUse (.c b l.left) ∧ p.KeyInUse (.c b l.right) ∧
        p.KeyInUse (.c b l.principal)) ∧
      (∀ l b, (l, b) ∈ p.pars.zip choices → ∀ b', p.KeyInUse (.c b' (l.chosen b)) ∧
        p.KeyInUse (.c b' (l.detached b)) ∧ p.KeyInUse (.c b' l.principal)) ∧
      (∀ v ∈ p.conclusions, ∀ b, p.KeyInUse (.c b v)) ∧
      (∀ v ∈ p.axioms.flatMap (fun e => [e.1, e.2]), ∀ b, p.KeyInUse (.c b v)) := by
  obtain ⟨-, -, hlk, -, -⟩ := (wellFormed_iff p).mp hwf
  refine ⟨fun l hl _ => ?_, fun l b hlb _ => ?_, fun v hv _ => (List.mem_filter.mp hv).1,
    fun v hv _ => ?_⟩
  · have h := hlk l (List.mem_append_left _ hl)
    exact ⟨h.2.1, h.2.2, h.1⟩
  · have h := hlk l (List.mem_append_right _ (List.of_mem_zip hlb).1)
    unfold BinaryLink.chosen BinaryLink.detached
    cases b
    · exact ⟨h.2.1, h.2.2, h.1⟩
    · exact ⟨h.2.2, h.2.1, h.1⟩
  · obtain ⟨e, he, hev⟩ := exists_axiom_of_mem_ends hv
    exact mem_live_of_mem_axioms hwf he hev

/-- **A negative `t`-ray of the union is at position `0` of its atom's star**, which carries
the atom's positive `c`-key too. -/
theorem union_ray_t_false (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k : Nat}
    (r : IndexedRay (R.disjointUnion V) k) {a : Fin n} (ha : p.KeyInUse (.t false a))
    (hr : r.value = p.keyRay (.t false a)) :
    r.index.val = 0 ∧ ∃ r₁ : IndexedRay (R.disjointUnion V) k, r₁.value = p.keyRay (.c true a) := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨hT, hP, hC, hA⟩ := keyInUse_kinds (choices := choices) hwf
  have hne : ∀ {κ : RayKey n}, p.KeyInUse κ → (∀ x, κ ≠ .t false x) →
      p.keyRay κ ≠ p.keyRay (.t false a) := fun hκ hκt h =>
    hκt a (keyRay_inj hwf hκ ha h)
  rcases union_star_cases hcut hR hV r.found with
    ⟨-, ⟨v, hv, hva, hst⟩ | ⟨l, hl, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨v, hv, hst⟩⟩ |
      ⟨j, hj, -, -, -, hst⟩ <;>
    obtain ⟨i, hi, hrv⟩ := IndexedRay.exists_eq_of_found r (r.found.trans (congrArg some hst))
  · rcases binaryStar_pos i with ⟨h0, hi'⟩ | ⟨-, hi'⟩
    · have hva' := keyRay_inj hwf (κ := .t false v) ⟨hv, hva⟩ ha
        (hi'.symm.trans (hrv.symm.trans hr))
      cases hva'
      exact ⟨hi.trans h0, ⟨2, _, r.found.trans (congrArg some hst), ⟨1, by decide⟩⟩, rfl⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hA v hv true) (by simp))
  · rcases ternaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).2.1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl true).2.2 (by simp))
  · rcases binaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb true).2.2 (by simp))
  · exact absurd (hrv.symm.trans hr) (hne (hP l b hlb false).2.1 (by simp))
  · rcases binaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hC v hv false) (by simp))
    · have hplain : PlainTerm (p.keyRay (.t false a)) := by
        rw [← hr, hrv, hi']
        exact plainTerm_located v plainTerm_X
      exact absurd hplain (not_plainTerm_keyRay _)
  · have hκ : ∀ x : Bool, p.KeyInUse (.t true (axiomEnd p.axioms[j] x)) := fun x =>
      ⟨axiomEnd_mem_ends hj x, hends _ (axiomEnd_mem_ends hj x)⟩
    rcases binaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hκ false) (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hκ true) (by simp))

/-- **A positive `t`-ray of the union is in the vehicle star of its atom's axiom**, at the
atom's end. -/
theorem union_ray_t_true (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k : Nat}
    (r : IndexedRay (R.disjointUnion V) k) {a : Fin n} (ha : p.KeyInUse (.t true a))
    (hr : r.value = p.keyRay (.t true a)) :
    ∃ (j : Nat) (hj : j < p.axioms.length) (x : Bool), k = 2 * j + 1 ∧
      r.index.val = (if x then 1 else 0) ∧ axiomEnd p.axioms[j] x = a := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨hT, hP, hC, hA⟩ := keyInUse_kinds (choices := choices) hwf
  have hne : ∀ {κ : RayKey n}, p.KeyInUse κ → (∀ x, κ ≠ .t true x) →
      p.keyRay κ ≠ p.keyRay (.t true a) := fun hκ hκt h =>
    hκt a (keyRay_inj hwf hκ ha h)
  rcases union_star_cases hcut hR hV r.found with
    ⟨-, ⟨v, hv, hva, hst⟩ | ⟨l, hl, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨l, b, hlb, hst⟩ | ⟨v, hv, hst⟩⟩ |
      ⟨j, hj, hk, -, -, hst⟩ <;>
    obtain ⟨i, hi, hrv⟩ := IndexedRay.exists_eq_of_found r (r.found.trans (congrArg some hst))
  · rcases binaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr))
        (hne (κ := .t false v) ⟨hv, hva⟩ (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hA v hv true) (by simp))
  · rcases ternaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl false).2.1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hT l hl true).2.2 (by simp))
  · rcases binaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb false).1 (by simp))
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hP l b hlb true).2.2 (by simp))
  · exact absurd (hrv.symm.trans hr) (hne (hP l b hlb false).2.1 (by simp))
  · rcases binaryStar_pos i with ⟨-, hi'⟩ | ⟨-, hi'⟩
    · exact absurd (hi'.symm.trans (hrv.symm.trans hr)) (hne (hC v hv false) (by simp))
    · have hplain : PlainTerm (p.keyRay (.t true a)) := by
        rw [← hr, hrv, hi']
        exact plainTerm_located v plainTerm_X
      exact absurd hplain (not_plainTerm_keyRay _)
  · have hκ : ∀ x : Bool, p.KeyInUse (.t true (axiomEnd p.axioms[j] x)) := fun x =>
      ⟨axiomEnd_mem_ends hj x, hends _ (axiomEnd_mem_ends hj x)⟩
    rcases binaryStar_pos i with ⟨h0, hi'⟩ | ⟨h1, hi'⟩
    · have := keyRay_inj hwf (hκ false) ha (hi'.symm.trans (hrv.symm.trans hr))
      cases this
      exact ⟨j, hj, false, hk, hi.trans h0, rfl⟩
    · have := keyRay_inj hwf (hκ true) ha (hi'.symm.trans (hrv.symm.trans hr))
      cases this
      exact ⟨j, hj, true, hk, hi.trans h1, rfl⟩

/-- **Each key in use is carried by at most one ray of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`**: rays with the
ray of one key are at one star and one position. For `c`-keys this is #203's count of keys; a
negative `t`-key is at position `0` of the star of its atom's positive `c`-key; a positive
`t`-key is at its atom's end of its axiom's vehicle star, and an atom is one end of one axiom. -/
theorem union_key_unique (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {κ : RayKey n}
    (hκ : p.KeyInUse κ) {k k' : Nat} (r : IndexedRay (R.disjointUnion V) k)
    (r' : IndexedRay (R.disjointUnion V) k') (hr : r.value = p.keyRay κ)
    (hr' : r'.value = p.keyRay κ) : k = k' ∧ r.index.val = r'.index.val := by
  have hc : ∀ {b : Bool} {v : Fin n} {k k' : Nat} (r : IndexedRay (R.disjointUnion V) k)
      (r' : IndexedRay (R.disjointUnion V) k'), v ∈ p.live → r.value = p.keyRay (.c b v) →
        r'.value = p.keyRay (.c b v) → k = k' ∧ r.index.val = r'.index.val := by
    intro b v k k' r r' hv hr hr'
    obtain ⟨hk, r₀, hr₀i, hr₀v⟩ := union_ray_c hwf hcut hR hV r hv hr
    obtain ⟨hk', r₀', hr₀i', hr₀v'⟩ := union_ray_c hwf hcut hR hV r' hv hr'
    obtain ⟨hlen, atoms, hatoms, hRL⟩ := test?_stars hR
    subst hRL
    have hkey : cKey (n := n) r₀.value = some (b, v) := by
      rw [hr₀v, hr]
      exact cKey_coloured b v
    have hkey' : cKey (n := n) r₀'.value = some (b, v) := by
      rw [hr₀v', hr']
      exact cKey_coloured b v
    obtain ⟨h1, h2⟩ := ofList_key_unique (count_keyList_test_le hwf hcut hlen hatoms (b, v))
      r₀ r₀' hkey hkey'
    exact ⟨by omega, by omega⟩
  cases κ with
  | c b v => exact hc r r' hκ hr hr'
  | t b a =>
      cases b with
      | false =>
          obtain ⟨h0, r₁, hr₁⟩ := union_ray_t_false hwf hcut hR hV r hκ hr
          obtain ⟨h0', r₁', hr₁'⟩ := union_ray_t_false hwf hcut hR hV r' hκ hr'
          have hlive : a ∈ p.live := by
            obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends hκ.1
            exact mem_live_of_mem_axioms hwf he hea
          exact ⟨(hc r₁ r₁' hlive hr₁ hr₁').1, h0.trans h0'.symm⟩
      | true =>
          obtain ⟨j, hj, x, hk, hi, hja⟩ := union_ray_t_true hwf hcut hR hV r hκ hr
          obtain ⟨j', hj', x', hk', hi', hja'⟩ := union_ray_t_true hwf hcut hR hV r' hκ hr'
          obtain ⟨rfl, rfl⟩ := axiomEnd_inj hwf hj hj' (hja.trans hja'.symm)
          exact ⟨hk.trans hk'.symm, hi.trans hi'.symm⟩

/-- **A star of the union carries exactly the keys of one list of `starKeys`.** -/
theorem union_keys_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k : Nat}
    {st : RawStar signature} (h : R.disjointUnion V k = some st) :
    ∃ ks ∈ p.starKeys choices, ∀ κ, p.KeyInUse κ →
      ((∃ r : IndexedRay (R.disjointUnion V) k, r.value = p.keyRay κ) ↔ κ ∈ ks) := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨ks, hks, hrays, hkeys⟩ := union_star_keys hcut hR hV h
  refine ⟨ks, hks, fun κ hκ => ⟨fun ⟨r, hr⟩ => ?_, fun hmem => ?_⟩⟩
  · obtain ⟨i, -, hri⟩ := IndexedRay.exists_eq_of_found r h
    rcases hrays i with ⟨κ', hκ', hi⟩ | hplain
    · rw [keyRay_inj hwf hκ (keyInUse_of_mem_starKeys hwf hends hks hκ')
        (hr.symm.trans (hri.trans hi))]
      exact hκ'
    · rw [← hri, hr] at hplain
      exact absurd hplain (not_plainTerm_keyRay κ)
  · obtain ⟨i, hi⟩ := hkeys κ hmem
    exact ⟨⟨st.1, st.2, h, i⟩, hi⟩

/-- A star of the test is a star of the union. -/
private theorem exists_union_of_mem_test {st : RawStar signature}
    {atoms : List (RawStar signature)}
    (hRL : R = RawConstellation.ofList (testStars p choices atoms))
    (hst : st ∈ testStars p choices atoms) : ∃ k, R.disjointUnion V k = some st := by
  obtain ⟨m, hm⟩ := List.getElem?_of_mem hst
  refine ⟨2 * m, ?_⟩
  rw [RawConstellation.disjointUnion_even, hRL]
  exact hm

/-- **Every list of `starKeys` is the keys of a star of the union.** -/
theorem union_exists_star (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {ks : List (RayKey n)} (hks : ks ∈ p.starKeys choices) :
    ∃ k, ∀ κ ∈ ks, ∃ r : IndexedRay (R.disjointUnion V) k, r.value = p.keyRay κ := by
  obtain ⟨hlen, atoms, hatoms, hRL⟩ := test?_stars hR
  have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
  have hmem : ∀ {st}, st ∈ atoms ∨ st ∈ p.tensors.map tensorTestStar ∨
      st ∈ (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) ∨
      st ∈ p.conclusions.map conclusionTestStar → st ∈ testStars p choices atoms := by
    intro st h
    unfold testStars
    simp only [List.mem_append]
    rcases h with h | h | h | h
    · exact .inl (.inl (.inl (.inl h)))
    · exact .inl (.inl (.inl (.inr h)))
    · exact .inl (.inl (.inr h))
    · exact .inl (.inr h)
  have hbin : ∀ {k : Nat} {κ₁ κ₂ : RayKey n},
      R.disjointUnion V k = some (binaryStar (p.keyRay κ₁) (p.keyRay κ₂)) →
        ∀ κ ∈ [κ₁, κ₂], ∃ r : IndexedRay (R.disjointUnion V) k, r.value = p.keyRay κ := by
    intro k κ₁ κ₂ hk κ hκ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl
    · exact ⟨⟨2, _, hk, ⟨0, by decide⟩⟩, rfl⟩
    · exact ⟨⟨2, _, hk, ⟨1, by decide⟩⟩, rfl⟩
  rcases mem_starKeys.mp hks with ⟨v, hv, rfl⟩ | ⟨l, hl, rfl⟩ | ⟨l, b, hlb, rfl⟩ |
      ⟨l, b, hlb, rfl⟩ | ⟨v, hv, rfl⟩ | ⟨e, he, rfl⟩
  · obtain ⟨st, hst⟩ := List.exists_of_mapM_mem hatoms hv
    obtain ⟨k, hk⟩ := exists_union_of_mem_test (V := V) hRL'
      (hmem (.inl (List.mem_mapM_of_mem hatoms hv hst)))
    rw [(atomTestStar?_eq hst).2] at hk
    exact ⟨k, hbin hk⟩
  · obtain ⟨k, hk⟩ := exists_union_of_mem_test (V := V) hRL'
      (hmem (.inr (.inl (List.mem_map.mpr ⟨l, hl, rfl⟩))))
    refine ⟨k, fun κ hκ => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hκ
    rcases hκ with rfl | rfl | rfl
    · exact ⟨⟨3, _, hk, ⟨0, by decide⟩⟩, rfl⟩
    · exact ⟨⟨3, _, hk, ⟨1, by decide⟩⟩, rfl⟩
    · exact ⟨⟨3, _, hk, ⟨2, by decide⟩⟩, rfl⟩
  · have hst : binaryStar (p.keyRay (.c false (l.chosen b))) (p.keyRay (.c true l.principal)) ∈
        (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) := by
      refine List.mem_flatMap.mpr ⟨(l, b), hlb, ?_⟩
      unfold parTestStars BinaryLink.chosen
      cases b <;> simp [keyRay_c]
    obtain ⟨k, hk⟩ := exists_union_of_mem_test (V := V) hRL' (hmem (.inr (.inr (.inl hst))))
    exact ⟨k, hbin hk⟩
  · have hst : unaryStar (p.keyRay (.c false (l.detached b))) ∈
        (p.pars.zip choices).flatMap (fun lc => parTestStars lc.1 lc.2) := by
      refine List.mem_flatMap.mpr ⟨(l, b), hlb, ?_⟩
      unfold parTestStars BinaryLink.detached
      cases b <;> simp [keyRay_c]
    obtain ⟨k, hk⟩ := exists_union_of_mem_test (V := V) hRL' (hmem (.inr (.inr (.inl hst))))
    refine ⟨k, fun κ hκ => ?_⟩
    rw [List.mem_singleton] at hκ
    subst hκ
    exact ⟨⟨1, _, hk, ⟨0, by decide⟩⟩, rfl⟩
  · obtain ⟨k, hk⟩ := exists_union_of_mem_test (V := V) hRL'
      (hmem (.inr (.inr (.inr (List.mem_map.mpr ⟨v, hv, rfl⟩)))))
    refine ⟨k, fun κ hκ => ?_⟩
    rw [List.mem_singleton] at hκ
    subst hκ
    exact ⟨⟨2, _, hk, ⟨0, by decide⟩⟩, rfl⟩
  · obtain ⟨Vs, hVs, rfl⟩ := testVehicle?_stars hV
    obtain ⟨st, hst⟩ := List.exists_of_mapM_mem hVs he
    obtain ⟨m, hm⟩ := List.getElem?_of_mem (List.mem_mapM_of_mem hVs he hst)
    have hk : R.disjointUnion (RawConstellation.ofList Vs) (2 * m + 1) = some st := by
      rw [RawConstellation.disjointUnion_odd]
      exact hm
    rw [(axiomStarWith?_t_eq hst).2.2] at hk
    exact ⟨_, hbin hk⟩

/-- A selected ray of the union is the ray of a key in use. -/
theorem union_ray_keyed (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k : Nat}
    (r : IndexedRay (R.disjointUnion V) k) (hsel : HasSelectedColour selectCT r.value) :
    ∃ κ, p.KeyInUse κ ∧ r.value = p.keyRay κ := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨ks, hks, hrays, -⟩ := union_star_keys hcut hR hV r.found
  rcases hrays r.index with ⟨κ, hκ, hi⟩ | hplain
  · exact ⟨κ, keyInUse_of_mem_starKeys hwf hends hks hκ, hi⟩
  · exact absurd hsel (PlainTerm.not_hasSelectedColour hplain)

/-- **A traversal of a link of the union leaves by the ray of a key and arrives by the ray of
its complement.** -/
theorem union_dart_keys (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (t : DependencyDart (R.disjointUnion V) selectCT) :
    ∃ κ, p.KeyInUse κ ∧ t.tailRay.2.value = p.keyRay κ ∧ t.headRay.2.value = p.keyRay κ.comp := by
  have hd := t.rays_dual
  obtain ⟨κ, hκ, hκv⟩ := union_ray_keyed hwf hcut hR hV t.tailRay.2 hd.1
  obtain ⟨κ', hκ', hκ'v⟩ := union_ray_keyed hwf hcut hR hV t.headRay.2 hd.2.1
  rw [hκv, hκ'v] at hd
  have := eq_comp_of_dual_keyRay hwf hκ hκ' hd
  subst this
  exact ⟨κ, hκ, hκv, hκ'v⟩

/-- The comp of a key in use is in use. -/
theorem KeyInUse.comp {κ : RayKey n} (h : p.KeyInUse κ) : p.KeyInUse κ.comp := by
  cases κ <;> exact h

/-- **Leaving by the ray one arrived by is traversing back**, in the union: every ray has one
partner. -/
theorem union_reverses (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {t u : DependencyDart (R.disjointUnion V) selectCT} (hc : u.tail = t.head)
    (hp : u.tailPosition = t.headPosition) : t.Reverses u := by
  obtain ⟨κ, hκ, ht, ht'⟩ := union_dart_keys hwf hcut hR hV t
  obtain ⟨κ', hκ', hu, hu'⟩ := union_dart_keys hwf hcut hR hV u
  have hsame : u.tailRay.2.value = t.headRay.2.value :=
    IndexedRay.value_eq_of_eq (by rw [← DependencyDart.tail_eq, ← DependencyDart.head_eq, hc]) _ _
      (by rw [← DependencyDart.tailPosition_eq, ← DependencyDart.headPosition_eq, hp])
  have hκκ : κ' = κ.comp := keyRay_inj hwf hκ' hκ.comp (hu.symm.trans (hsame.trans ht'))
  subst hκκ
  rw [RayKey.comp_comp] at hu'
  obtain ⟨h1, h2⟩ := union_key_unique hwf hcut hR hV hκ u.headRay.2 t.tailRay.2 hu' ht
  refine ⟨hc, hp, ?_, ?_⟩
  · rw [DependencyDart.head_eq, DependencyDart.tail_eq]
    exact h1
  · rw [DependencyDart.headPosition_eq, DependencyDart.tailPosition_eq]
    exact h2

end Union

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

/-! ## The traversals of `S^ϕ`, by their keys -/

namespace ProofStructure

variable {p : ProofStructure n}

/-- **The key of a traversal of an edge of `S^ϕ`**, at the vertex it leaves: the negative
`t`-key of an axiom's end, and, along the edge from a link's conclusion to a premise `u` it
keeps, `−c.p_u` at the conclusion and `+c.p_u` at `u`. These are the rays of ES2022 Lemma
4.28's correspondence, "a correspondence between `v, u₁, …, u_k` and rays of `e☀`". -/
def incKey (p : ProofStructure n) (choices : List Bool) (d : (p.switching choices).Dart) :
    RayKey n :=
  if d.1.val < p.axioms.length then .t false ((p.switching choices).tail d)
  else .c d.2 ((p.switching choices).edges[d.1]).2

theorem incKey_of_lt {choices : List Bool} {d : (p.switching choices).Dart}
    (h : d.1.val < p.axioms.length) :
    p.incKey choices d = .t false ((p.switching choices).tail d) := by
  simp [incKey, h]

theorem incKey_of_le {choices : List Bool} {d : (p.switching choices).Dart}
    (h : p.axioms.length ≤ d.1.val) :
    p.incKey choices d = .c d.2 ((p.switching choices).edges[d.1]).2 := by
  simp [incKey, Nat.not_lt.mpr h]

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

theorem incKey_axiomDart {choices : List Bool} {j : Nat} (hj : j < p.axioms.length) (x : Bool) :
    p.incKey choices (p.axiomDart choices hj x) = .t false (axiomEnd p.axioms[j] x) := by
  rw [incKey_of_lt (by exact hj), tail_axiomDart]

/-- An end of an axiom is the end of one of the axioms, by its index. -/
theorem exists_axiomEnd {v : Fin n} (hv : v ∈ p.axioms.flatMap fun e => [e.1, e.2]) :
    ∃ (j : Nat) (hj : j < p.axioms.length) (x : Bool), axiomEnd p.axioms[j] x = v := by
  obtain ⟨e, he, hev⟩ := exists_axiom_of_mem_ends hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
  rcases hev with h | h
  · exact ⟨j, hj, false, h⟩
  · exact ⟨j, hj, true, h⟩

/-- The traversals along a premise edge, from its conclusion (`false`) or its premise (`true`). -/
theorem exists_premiseDart (hcut : p.cuts = []) {choices : List Bool} {w u : Fin n}
    (h : p.PremiseEdge choices w u) (b : Bool) :
    ∃ d : (p.switching choices).Dart, (p.switching choices).tail d = (if b then u else w) ∧
      (p.switching choices).head d = (if b then w else u) ∧ p.incKey choices d = .c b u := by
  obtain ⟨m, hm, hle, hmwu⟩ := (premiseEdge_iff hcut).mp h
  refine ⟨(⟨m, hm⟩, b), ?_, ?_, ?_⟩
  · cases b
    · rw [SwitchingGraph.tail_false, hmwu]
      rfl
    · rw [SwitchingGraph.tail_true, hmwu]
      rfl
  · cases b
    · rw [SwitchingGraph.head_false, hmwu]
      rfl
    · rw [SwitchingGraph.head_true, hmwu]
      rfl
  · rw [incKey_of_le hle]
    have : (p.switching choices).edges[(⟨m, hm⟩ : Fin _)] = (w, u) := hmwu
    rw [this]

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

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- A star of the union **carries** a key when one of its rays is the key's ray. -/
def Carries (p : ProofStructure n) (Φ : RawConstellation signature) (k : Nat) (κ : RayKey n) :
    Prop :=
  ∃ r : IndexedRay Φ k, r.value = p.keyRay κ

/-- A ray with a key's value, at a star given by an equal index, makes that star carry the key. -/
theorem carries_of_eq {Φ : RawConstellation signature} {i j : Nat} (h : i = j)
    {κ : RayKey n} (r : IndexedRay Φ i) (hr : r.value = p.keyRay κ) : p.Carries Φ j κ := by
  subst h
  exact ⟨r, hr⟩

/-- **The keys a star carries are a list of `starKeys`.** -/
theorem union_keys_of_carries (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k : Nat} {κ : RayKey n}
    (h : p.Carries (R.disjointUnion V) k κ) :
    ∃ ks ∈ p.starKeys choices, ∀ κ', p.KeyInUse κ' →
      (p.Carries (R.disjointUnion V) k κ' ↔ κ' ∈ ks) := by
  obtain ⟨r, -⟩ := h
  exact union_keys_iff hwf hcut hR hV r.found

/-- **Around a cycle of the union's dependency graph, each star is left and entered by rays of
two different keys**, whose complements are carried by stars of the cycle. -/
theorem cycle_two_keys (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {cs : List (DependencyDart (R.disjointUnion V) selectCT)}
    (hcs : DartCycle DependencyDart.tail DependencyDart.head DependencyDart.Reverses cs)
    {x : DependencyDart (R.disjointUnion V) selectCT} (hx : x ∈ cs) :
    ∃ κ₁ κ₂ : RayKey n, κ₁ ≠ κ₂ ∧ p.KeyInUse κ₁ ∧ p.KeyInUse κ₂ ∧
      p.Carries (R.disjointUnion V) x.tail κ₁ ∧ p.Carries (R.disjointUnion V) x.tail κ₂ ∧
      (∃ y ∈ cs, p.Carries (R.disjointUnion V) y.tail κ₁.comp) ∧
      (∃ y ∈ cs, p.Carries (R.disjointUnion V) y.tail κ₂.comp) := by
  obtain ⟨⟨y, hy, hyx, hrev⟩, ⟨z, hz, hzx⟩⟩ := hcs.pred_succ hx
  obtain ⟨κ, hκ, hxt, hxh⟩ := union_dart_keys hwf hcut hR hV x
  obtain ⟨κy, hκy, hyt, hyh⟩ := union_dart_keys hwf hcut hR hV y
  refine ⟨κ, κy.comp, fun h => ?_, hκ, hκy.comp,
    carries_of_eq x.tail_eq.symm _ hxt, carries_of_eq (y.head_eq.symm.trans hyx) _ hyh,
    ⟨z, hz, carries_of_eq (x.head_eq.symm.trans hzx.symm) _ hxh⟩,
    ⟨y, hy, carries_of_eq y.tail_eq.symm _ (by rw [RayKey.comp_comp]; exact hyt)⟩⟩
  subst h
  obtain ⟨h1, h2⟩ := union_key_unique hwf hcut hR hV hκ x.tailRay.2 y.headRay.2 hxt hyh
  exact hrev (union_reverses hwf hcut hR hV hyx.symm
    (by rw [DependencyDart.tailPosition_eq, DependencyDart.headPosition_eq]; exact h2))

/-- **A cycle of the dependency graph of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S` makes `S^ϕ` fail the forest
check** (ES2022 Lemma 4.28, from the dependency graph to `S^ϕ`). The positions whose star lies on
the cycle form a nonempty set in which each has degree at least two: the two rays by which the
cycle passes through a position's star are the keys of two traversals of `S^ϕ` leaving the
position, along edges to positions whose stars are on the cycle too. -/
theorem forest_eq_false_of_dependencyWalk (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {t l : DependencyDart (R.disjointUnion V) selectCT} (hw : DependencyWalk t l)
    (hcl : l.head = t.tail) : (p.switching choices).forest = false := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨cs, hcs⟩ := hw.exists_dartCycle hcl
  classical
  let Φ := R.disjointUnion V
  let s := p.live.filter (fun v => decide (∃ x ∈ cs, p.Carries Φ x.tail (.c true v)))
  have hs_mem : ∀ v, v ∈ s ↔ v ∈ p.live ∧ ∃ x ∈ cs, p.Carries Φ x.tail (.c true v) := by
    intro v
    simp only [s, List.mem_filter, decide_eq_true_eq]
  -- a star of the cycle that carries a negative `t`-key or a positive `c`-key puts its
  -- position in `s`
  have hs_of_c : ∀ y ∈ cs, ∀ {w : Fin n}, w ∈ p.live → p.Carries Φ y.tail (.c true w) → w ∈ s :=
    fun y hy w hw hc => (hs_mem w).mpr ⟨hw, y, hy, hc⟩
  have hs_of_t : ∀ y ∈ cs, ∀ {a : Fin n}, p.KeyInUse (.t false a) →
      p.Carries Φ y.tail (.t false a) → a ∈ s := by
    intro y hy a ha hc
    obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hc
    have hlive : a ∈ p.live := by
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends ha.1
      exact mem_live_of_mem_axioms hwf he hea
    exact hs_of_c y hy hlive ((hiff (.c true a) hlive).mpr
      (starKeys_t_false hks ((hiff _ ha).mp hc)))
  -- the vehicle star of a cycle carries both keys of its axiom, so both complements
  have hveh : ∀ y ∈ cs, ∀ {j : Nat} (hj : j < p.axioms.length) (x : Bool),
      p.Carries Φ y.tail (.t true (axiomEnd p.axioms[j] x)) →
        axiomEnd p.axioms[j] (!x) ∈ s := by
    intro y hy j hj x hc
    have hκ : ∀ x', p.KeyInUse (.t true (axiomEnd p.axioms[j] x')) := fun x' =>
      ⟨axiomEnd_mem_ends hj x', hends _ (axiomEnd_mem_ends hj x')⟩
    obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hc
    obtain ⟨e, he, rfl⟩ := starKeys_t_true hks ((hiff _ (hκ x)).mp hc)
    obtain ⟨κ₁, κ₂, hne, hκ₁, hκ₂, hr₁, hr₂, ⟨y₁, hy₁, hc₁⟩, ⟨y₂, hy₂, hc₂⟩⟩ :=
      cycle_two_keys hwf hcut hR hV hcs hy
    have hm₁ := (hiff _ hκ₁).mp hr₁
    have hm₂ := (hiff _ hκ₂).mp hr₂
    -- the other end is one of `e`'s ends
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem he
    have hx : axiomEnd p.axioms[j] x ∈
        [axiomEnd p.axioms[j'] false, axiomEnd p.axioms[j'] true] := by
      have := (hiff _ (hκ x)).mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false, RayKey.t.injEq, true_and] at this
      simpa [axiomEnd] using this
    obtain ⟨x', hx'⟩ : ∃ x', axiomEnd p.axioms[j] x = axiomEnd p.axioms[j'] x' := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    obtain ⟨rfl, rfl⟩ := axiomEnd_inj hwf hj hj' hx'
    -- the key of the other end is one of the two keys used
    have hother : RayKey.t true (axiomEnd p.axioms[j] (!x)) = κ₁ ∨
        RayKey.t true (axiomEnd p.axioms[j] (!x)) = κ₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁ hm₂
      cases x <;>
      · simp only [axiomEnd, Bool.not_false, Bool.not_true, ite_true, ite_false,
          Bool.false_eq_true] at hm₁ hm₂ ⊢
        rcases hm₁ with rfl | rfl <;> rcases hm₂ with rfl | rfl
        all_goals first | exact absurd rfl hne | simp
    rcases hother with h | h
    · subst h
      exact hs_of_t y₁ hy₁ (hκ (!x)).comp hc₁
    · subst h
      exact hs_of_t y₂ hy₂ (hκ (!x)).comp hc₂
  -- each position of `s` is left by two traversals inside `s`
  have hdeg : ∀ v ∈ s, 2 ≤ (p.switching choices).degreeIn s v := by
    intro v hv
    obtain ⟨hvlive, x, hx, hKv⟩ := (hs_mem v).mp hv
    obtain ⟨κ₁, κ₂, hne, hκ₁, hκ₂, hr₁, hr₂, hc₁, hc₂⟩ := cycle_two_keys hwf hcut hR hV hcs hx
    obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hKv
    have hcv : RayKey.c true v ∈ ks := (hiff (.c true v) hvlive).mp hKv
    have hdart : ∀ κ, p.KeyInUse κ → p.Carries Φ x.tail κ →
        (∃ y ∈ cs, p.Carries Φ y.tail κ.comp) →
          ∃ d : (p.switching choices).Dart, (p.switching choices).tail d = v ∧
            p.incKey choices d = κ ∧ (p.switching choices).head d ∈ s := by
      rintro κ hκ hrκ ⟨y, hy, hcy⟩
      rcases starKeys_c_true hks hcv ((hiff _ hκ).mp hrκ) with rfl | rfl | ⟨u, hvu, rfl⟩
      · obtain ⟨κ₁', κ₂', hne', hκ₁', hκ₂', hr₁', hr₂', -, -⟩ :=
          cycle_two_keys hwf hcut hR hV hcs hy
        obtain ⟨ks', hks', hiff'⟩ := union_keys_of_carries hwf hcut hR hV hcy
        have hcf : RayKey.c false v ∈ ks' := (hiff' (.c false v) hvlive).mp hcy
        obtain ⟨κ', hκ'm, hκ'ne⟩ : ∃ κ' ∈ ks', κ' ≠ .c false v := by
          by_cases h₁ : κ₁' = .c false v
          · exact ⟨κ₂', (hiff' _ hκ₂').mp hr₂', fun h₂ => hne' (h₁.trans h₂.symm)⟩
          · exact ⟨κ₁', (hiff' _ hκ₁').mp hr₁', h₁⟩
        obtain ⟨w, hwv, hcw⟩ := starKeys_c_false hks' hcf hκ'm hκ'ne
        obtain ⟨d, htl, hhd, hkey⟩ := exists_premiseDart hcut hwv true
        simp only [ite_true] at htl hhd
        refine ⟨d, htl, hkey, ?_⟩
        rw [hhd]
        exact hs_of_c y hy (hwv.live hwf).1 ((hiff' (.c true w) (hwv.live hwf).1).mpr hcw)
      · obtain ⟨j, hj, x', hjx⟩ := exists_axiomEnd hκ.1
        refine ⟨p.axiomDart choices hj x', by rw [tail_axiomDart, hjx],
          by rw [incKey_axiomDart, hjx], ?_⟩
        rw [head_axiomDart]
        exact hveh y hy hj x' (by rw [hjx]; exact hcy)
      · obtain ⟨d, htl, hhd, hkey⟩ := exists_premiseDart hcut hvu false
        simp only [Bool.false_eq_true, ite_false] at htl hhd
        refine ⟨d, htl, hkey, ?_⟩
        rw [hhd]
        exact hs_of_c y hy (hvu.live hwf).2 hcy
    obtain ⟨d₁, ht₁, hk₁, hh₁⟩ := hdart κ₁ hκ₁ hr₁ hc₁
    obtain ⟨d₂, ht₂, hk₂, hh₂⟩ := hdart κ₂ hκ₂ hr₂ hc₂
    have hd : d₁ ≠ d₂ := fun h => hne (hk₁.symm.trans (h ▸ hk₂))
    exact SwitchingGraph.two_le_degreeIn hd ht₁ ht₂
      ⟨List.contains_iff_mem.mpr (ht₁ ▸ hv), List.contains_iff_mem.mpr hh₁⟩
      ⟨List.contains_iff_mem.mpr (ht₂ ▸ hv), List.contains_iff_mem.mpr hh₂⟩
  -- the set is nonempty
  have hne : s ≠ [] := by
    obtain ⟨hcs0, -⟩ := id hcs
    obtain ⟨κ₁, κ₂, hne, hκ₁, hκ₂, hr₁, hr₂, hc₁, -⟩ :=
      cycle_two_keys hwf hcut hR hV hcs (List.head_mem hcs0)
    obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hr₁
    rcases starKeys_two hks ((hiff _ hκ₁).mp hr₁) ((hiff _ hκ₂).mp hr₂) hne with
      ⟨v, hcv⟩ | ⟨e, -, hks'⟩
    · have hvlive : v ∈ p.live := keyInUse_of_mem_starKeys hwf hends hks hcv
      exact List.ne_nil_of_mem
        (hs_of_c _ (List.head_mem hcs0) hvlive ((hiff (.c true v) hvlive).mpr hcv))
    · have hm₁ := (hiff _ hκ₁).mp hr₁
      rw [hks'] at hm₁
      obtain ⟨y, hy, hcy⟩ := hc₁
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm₁
      rcases hm₁ with rfl | rfl
      · exact List.ne_nil_of_mem (hs_of_t y hy hκ₁.comp hcy)
      · exact List.ne_nil_of_mem (hs_of_t y hy hκ₁.comp hcy)
  -- so the forest check fails at `s`
  cases hf : (p.switching choices).forest
  · rfl
  · exfalso
    unfold SwitchingGraph.forest at hf
    rw [Bool.and_eq_true, List.all_eq_true] at hf
    have := hf.2 s (SwitchingGraph.mem_allSubsets_of_sublist List.filter_sublist)
    rw [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at this
    rcases this with h | ⟨v, hv, h⟩
    · exact hne h
    · have h₁ := hdeg v hv
      have h₂ := of_decide_eq_true h
      omega

/-- **Every key in use is carried by a star of the union.** -/
theorem union_carries_of_keyInUse (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {κ : RayKey n}
    (hκ : p.KeyInUse κ) : ∃ k, p.Carries (R.disjointUnion V) k κ := by
  cases κ with
  | c b v =>
      obtain ⟨hlen, atoms, hatoms, hRL⟩ := test?_stars hR
      have hmem : (b, v) ∈ keyList (n := n) (testStars p choices atoms) :=
        List.count_pos_iff.mp (by rw [count_keyList_test_live hwf hcut hlen hatoms hκ]; decide)
      obtain ⟨j, r₀, hr₀⟩ := ofList_key_exists hmem
      have hRL' : R = RawConstellation.ofList (testStars p choices atoms) := hRL
      subst hRL'
      exact ⟨2 * j, IndexedRay.inLeft V r₀, hr₀⟩
  | t b a =>
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends hκ.1
      cases b with
      | false =>
          obtain ⟨k, hk⟩ := union_exists_star hR hV (ks := [.t false a, .c true a])
            (mem_starKeys.mpr (.inl ⟨a, hκ.1, rfl⟩))
          exact ⟨k, hk _ (by simp)⟩
      | true =>
          obtain ⟨k, hk⟩ := union_exists_star hR hV (ks := [.t true e.1, .t true e.2])
            (mem_starKeys.mpr (.inr (.inr (.inr (.inr (.inr ⟨e, he, rfl⟩))))))
          refine ⟨k, hk _ ?_⟩
          rcases hea with rfl | rfl <;> simp

/-- **One star carries a key of a traversal of `S^ϕ` and the positive `c`-key of the vertex it
leaves**: an atom's star, or the star of the link whose conclusion it is. -/
theorem union_carries_incKey (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {d : (p.switching choices).Dart} {k : Nat}
    (hk : p.Carries (R.disjointUnion V) k (p.incKey choices d)) :
    p.Carries (R.disjointUnion V) k (.c true ((p.switching choices).tail d)) := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  by_cases hd : d.1.val < p.axioms.length
  · rw [incKey_of_lt hd] at hk
    obtain ⟨j, b⟩ := d
    have hda : ((⟨j, b⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd b := rfl
    rw [hda, tail_axiomDart] at hk ⊢
    have hκ : p.KeyInUse (.t false (axiomEnd p.axioms[j.val] b)) :=
      ⟨axiomEnd_mem_ends hd b, hends _ (axiomEnd_mem_ends hd b)⟩
    have hlive : axiomEnd p.axioms[j.val] b ∈ p.live := by
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends hκ.1
      exact mem_live_of_mem_axioms hwf he hea
    obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hk
    exact (hiff (.c true _) hlive).mpr (starKeys_t_false hks ((hiff _ hκ).mp hk))
  · have hle := Nat.le_of_not_lt hd
    rw [incKey_of_le hle] at hk
    obtain ⟨⟨m, hm⟩, b⟩ := d
    cases b with
    | true =>
        rw [SwitchingGraph.tail_true]
        exact hk
    | false =>
        rw [SwitchingGraph.tail_false]
        have hpe : p.PremiseEdge choices (p.switching choices).edges[m].1
            (p.switching choices).edges[m].2 := (premiseEdge_iff hcut).mpr ⟨m, hm, hle, rfl⟩
        obtain ⟨ks, hks, hu, hw⟩ : ∃ ks ∈ p.starKeys choices,
            RayKey.c false (p.switching choices).edges[m].2 ∈ ks ∧
              RayKey.c true (p.switching choices).edges[m].1 ∈ ks := by
          rcases hpe with ⟨l, hl, hlw, hlu | hlu⟩ | ⟨l, b', hlb, hlw, hlu⟩
          · exact ⟨_, mem_starKeys.mpr (.inr (.inl ⟨l, hl, rfl⟩)), by simp [hlu], by simp [hlw]⟩
          · exact ⟨_, mem_starKeys.mpr (.inr (.inl ⟨l, hl, rfl⟩)), by simp [hlu], by simp [hlw]⟩
          · exact ⟨_, mem_starKeys.mpr (.inr (.inr (.inl ⟨l, b', hlb, rfl⟩))), by simp [hlu],
              by simp [hlw]⟩
        obtain ⟨k', hk'⟩ := union_exists_star hR hV hks
        obtain ⟨r, hr⟩ := hk
        obtain ⟨r', hr'⟩ := hk' _ hu
        have hlive := hpe.live hwf
        obtain ⟨rfl, -⟩ := union_key_unique hwf hcut hR hV (κ := .c false _) hlive.2 r r' hr hr'
        exact hk' _ hw

end Union

/-! ## The keys of traversals of `S^ϕ` -/

/-- The premises a switching keeps, in the order of the switching graph's edges after the
axioms. -/
private theorem count_chosen_le (u : Fin n) : ∀ (ls : List (BinaryLink n)) (cs : List Bool),
    ((ls.zip cs).map (fun lb => lb.1.chosen lb.2)).count u ≤
      (ls.map (fun l => (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0))).sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | l :: ls, b :: cs => by
      have := count_chosen_le u ls cs
      simp only [List.zip_cons_cons, List.map_cons, List.count_cons, List.sum_cons]
      have hhead : (if (l.chosen b == u) = true then 1 else 0) ≤
          (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0) := by
        unfold BinaryLink.chosen
        cases b <;> by_cases h1 : l.left = u <;> by_cases h2 : l.right = u <;> simp [h1, h2]
      omega

private theorem count_flatMap_premises (u : Fin n) : ∀ ls : List (BinaryLink n),
    (ls.flatMap fun l => [l.left, l.right]).count u =
      (ls.map (fun l => (if l.left = u then 1 else 0) + (if l.right = u then 1 else 0))).sum
  | [] => by simp
  | l :: ls => by
      rw [List.flatMap_cons, List.count_append, count_flatMap_premises u ls]
      simp only [List.map_cons, List.sum_cons, List.count_cons, List.count_nil]
      by_cases h1 : l.left = u <;> by_cases h2 : l.right = u <;> simp [h1, h2]

/-- **A switching keeps each position as a premise at most once.** -/
theorem nodup_kept_premises (hwf : p.WellFormed = true) (hcut : p.cuts = []) (choices : List Bool) :
    ((p.tensors.flatMap fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
      (p.pars.zip choices).map (fun lb => (lb.1.principal, lb.1.chosen lb.2))).map Prod.snd
        |>.Nodup := by
  rw [List.nodup_iff_count]
  intro u
  have hmap : ((p.tensors.flatMap fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
      (p.pars.zip choices).map (fun lb => (lb.1.principal, lb.1.chosen lb.2))).map Prod.snd =
      (p.tensors.flatMap fun l => [l.left, l.right]) ++
        (p.pars.zip choices).map (fun lb => lb.1.chosen lb.2) := by
    simp only [List.map_append, List.map_flatMap, List.map_map]
    rfl
  rw [hmap, List.count_append, count_flatMap_premises]
  have hle := count_chosen_le u p.pars choices
  have huse : p.useCount u =
      ((p.tensors ++ p.pars).map (fun l => (if l.left = u then 1 else 0) +
        (if l.right = u then 1 else 0))).sum := by
    unfold useCount
    rw [hcut, List.foldl_nil, foldl_links, Nat.zero_add, Nat.add_zero]
  rw [List.map_append, List.sum_append] at huse
  by_cases hu : u ∈ p.live
  · have := (((wellFormed_iff p).mp hwf).2.2.2.2 u hu).2
    omega
  · have h0 : p.useCount u = 0 :=
      Nat.eq_zero_of_not_pos fun hpos => hu (live_of_useCount_pos hwf hcut hpos)
    omega

/-- **Two edges of a switching graph after the axioms with one premise are one edge.** -/
theorem eq_of_premise_eq (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
    {m m' : Nat} (hm : m < (p.switching choices).edges.length)
    (hm' : m' < (p.switching choices).edges.length) (hle : p.axioms.length ≤ m)
    (hle' : p.axioms.length ≤ m')
    (h : ((p.switching choices).edges[m]).2 = ((p.switching choices).edges[m']).2) : m = m' := by
  have hE := switching_edges (p := p) choices
  rw [hcut, List.append_nil] at hE
  generalize hT : p.tensors.flatMap (fun l => [(l.principal, l.left), (l.principal, l.right)]) ++
    (p.pars.zip choices).map (fun lb => (lb.1.principal, lb.1.chosen lb.2)) = T at hE
  have hnd : (T.map Prod.snd).Nodup := hT ▸ nodup_kept_premises hwf hcut choices
  have hlenE : (p.switching choices).edges.length = p.axioms.length + T.length := by
    rw [hE, List.length_append]
  have hget : ∀ (m : Nat) (hm : m < (p.switching choices).edges.length)
      (hle : p.axioms.length ≤ m), (p.switching choices).edges[m] =
        T[m - p.axioms.length]'(by omega) := by
    intro m hm hle
    simp only [hE]
    rw [List.getElem_append_right hle]
  rw [hget m hm hle, hget m' hm' hle'] at h
  have h' : (T.map Prod.snd)[m - p.axioms.length]'(by simp; omega) =
      (T.map Prod.snd)[m' - p.axioms.length]'(by simp; omega) := by
    simp only [List.getElem_map]
    exact h
  have := (hnd.getElem_inj).mp h'
  omega

/-- The key of a traversal is in use. -/
theorem keyInUse_incKey (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
    {R : RawConstellation signature} (hR : p.test? choices = some R)
    (d : (p.switching choices).Dart) : p.KeyInUse (p.incKey choices d) := by
  by_cases hd : d.1.val < p.axioms.length
  · rw [incKey_of_lt hd]
    obtain ⟨j, b⟩ := d
    have hda : ((⟨j, b⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd b := rfl
    rw [hda, tail_axiomDart]
    exact ⟨axiomEnd_mem_ends hd b, address?_isSome_of_test? hR (axiomEnd_mem_ends hd b)⟩
  · have hle := Nat.le_of_not_lt hd
    rw [incKey_of_le hle]
    exact (PremiseEdge.live hwf ((premiseEdge_iff hcut).mpr ⟨d.1.val, d.1.isLt, hle, rfl⟩)).2

/-- **Different traversals of `S^ϕ` have different keys.** -/
theorem incKey_inj (hwf : p.WellFormed = true) (hcut : p.cuts = []) {choices : List Bool}
    {d d' : (p.switching choices).Dart} (h : p.incKey choices d = p.incKey choices d') :
    d = d' := by
  obtain ⟨⟨j, hj⟩, b⟩ := d
  obtain ⟨⟨j', hj'⟩, b'⟩ := d'
  by_cases hd : j < p.axioms.length <;> by_cases hd' : j' < p.axioms.length
  · rw [incKey_of_lt hd, incKey_of_lt hd'] at h
    have ht := RayKey.t.inj h |>.2
    have hda : ((⟨⟨j, hj⟩, b⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd b := rfl
    have hda' : ((⟨⟨j', hj'⟩, b'⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd' b' := rfl
    rw [hda, hda', tail_axiomDart, tail_axiomDart] at ht
    obtain ⟨rfl, rfl⟩ := axiomEnd_inj hwf hd hd' ht
    rfl
  · rw [incKey_of_lt hd, incKey_of_le (Nat.le_of_not_lt hd')] at h
    cases h
  · rw [incKey_of_le (Nat.le_of_not_lt hd), incKey_of_lt hd'] at h
    cases h
  · rw [incKey_of_le (Nat.le_of_not_lt hd), incKey_of_le (Nat.le_of_not_lt hd')] at h
    obtain ⟨rfl, hu⟩ := RayKey.c.inj h
    obtain rfl := eq_of_premise_eq hwf hcut hj hj' (Nat.le_of_not_lt hd) (Nat.le_of_not_lt hd') hu
    rfl

/-- The key of a traversal of an edge after the axioms, traversed back, is its complement. -/
theorem incKey_reverse_of_le {choices : List Bool} {d : (p.switching choices).Dart}
    (h : p.axioms.length ≤ d.1.val) :
    p.incKey choices ((p.switching choices).reverse d) = (p.incKey choices d).comp := by
  rw [incKey_of_le h, incKey_of_le (d := (p.switching choices).reverse d) h]
  rfl

theorem axiomDart_reverse {choices : List Bool} {j : Nat} (hj : j < p.axioms.length) (x : Bool) :
    (p.switching choices).reverse (p.axiomDart choices hj x) = p.axiomDart choices hj (!x) := rfl

/-! ## From cycles of `S^ϕ` to cycles of the dependency graph -/

section Union

variable {choices : List Bool} {R V : RawConstellation signature}

/-- **A traversal of `S^ϕ` lifts to a walk of the dependency graph**, leaving by the ray of its
key and arriving by the ray of its reverse's key: one link for an edge to a kept premise, and
two links through the vehicle star for an axiom. -/
theorem exists_dependencyWalk_of_dart (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (d : (p.switching choices).Dart) :
    ∃ t l : DependencyDart (R.disjointUnion V) selectCT, DependencyWalk t l ∧
      t.tailRay.2.value = p.keyRay (p.incKey choices d) ∧
        l.headRay.2.value = p.keyRay (p.incKey choices ((p.switching choices).reverse d)) := by
  by_cases hd : d.1.val < p.axioms.length
  · obtain ⟨j, x⟩ := d
    have hda : ((⟨j, x⟩ : (p.switching choices).Dart)) = p.axiomDart choices hd x := rfl
    rw [hda, axiomDart_reverse, incKey_axiomDart, incKey_axiomDart]
    have hκ : ∀ (y b : Bool), p.KeyInUse (.t b (axiomEnd p.axioms[j.val] y)) := fun y _ =>
      ⟨axiomEnd_mem_ends hd y, address?_isSome_of_test? hR (axiomEnd_mem_ends hd y)⟩
    obtain ⟨kV, hkV⟩ := union_exists_star hR hV
      (ks := [.t true p.axioms[j.val].1, .t true p.axioms[j.val].2])
      (mem_starKeys.mpr (.inr (.inr (.inr (.inr (.inr ⟨_, List.getElem_mem hd, rfl⟩))))))
    have hvt : ∀ y : Bool, ∃ r : IndexedRay (R.disjointUnion V) kV,
        r.value = p.keyRay (.t true (axiomEnd p.axioms[j.val] y)) := by
      intro y
      apply hkV
      cases y <;> simp [axiomEnd]
    obtain ⟨r₂, hr₂⟩ := hvt x
    obtain ⟨r₃, hr₃⟩ := hvt (!x)
    obtain ⟨k₁, r₁, hr₁⟩ := union_carries_of_keyInUse hwf hcut hR hV (hκ x false)
    obtain ⟨k₄, r₄, hr₄⟩ := union_carries_of_keyInUse hwf hcut hR hV (hκ (!x) false)
    let e₁ : DependencyEdge (R.disjointUnion V) selectCT :=
      ⟨k₁, kV, r₁, r₂, by rw [hr₁, hr₂]; exact dual_keyRay_comp (hκ x false)⟩
    let e₂ : DependencyEdge (R.disjointUnion V) selectCT :=
      ⟨kV, k₄, r₃, r₄, by rw [hr₃, hr₄]; exact dual_keyRay_comp (hκ (!x) true)⟩
    refine ⟨⟨e₁, false⟩, ⟨e₂, false⟩, .cons rfl ?_ (.single _), hr₁, hr₄⟩
    rintro ⟨-, hp, -, -⟩
    have hv := IndexedRay.value_eq_of_position r₃ r₂ hp
    rw [hr₃, hr₂] at hv
    have hk := keyRay_inj hwf (hκ (!x) true) (hκ x true) hv
    obtain ⟨-, hx⟩ := axiomEnd_inj hwf hd hd (RayKey.t.inj hk).2
    cases x <;> simp at hx
  · have hle := Nat.le_of_not_lt hd
    rw [incKey_reverse_of_le hle]
    have hκ := keyInUse_incKey hwf hcut hR d
    obtain ⟨k₁, r₁, hr₁⟩ := union_carries_of_keyInUse hwf hcut hR hV hκ
    obtain ⟨k₂, r₂, hr₂⟩ := union_carries_of_keyInUse hwf hcut hR hV hκ.comp
    exact ⟨⟨⟨k₁, k₂, r₁, r₂, by rw [hr₁, hr₂]; exact dual_keyRay_comp hκ⟩, false⟩, _, .single _,
      hr₁, hr₂⟩

/-- **A non-backtracking walk of `S^ϕ` lifts to one of the dependency graph**, from the ray of
its first traversal's key to that of its last traversal's reverse's key. Where two traversals
meet at a vertex, their lifts meet at the vertex's star, by two different rays, since
different traversals have different keys. -/
theorem exists_dependencyWalk_of_walk (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    {d l : (p.switching choices).Dart} (h : (p.switching choices).Walk d l) :
    ∃ t l' : DependencyDart (R.disjointUnion V) selectCT, DependencyWalk t l' ∧
      t.tailRay.2.value = p.keyRay (p.incKey choices d) ∧
        l'.headRay.2.value = p.keyRay (p.incKey choices ((p.switching choices).reverse l)) := by
  induction h with
  | single d => exact exists_dependencyWalk_of_dart hwf hcut hR hV d
  | @cons d d' l chain forward _ ih =>
      obtain ⟨t₀, l₀, hw₀, ht₀, hl₀⟩ := exists_dependencyWalk_of_dart hwf hcut hR hV d
      obtain ⟨t', l'', hw', ht', hl''⟩ := ih
      have hκ' := keyInUse_incKey hwf hcut hR d'
      have hκr := keyInUse_incKey hwf hcut hR ((p.switching choices).reverse d)
      -- both stars carry the positive `c`-key of the vertex where the traversals meet
      have hc₁ := union_carries_incKey hwf hcut hR hV (carries_of_eq t'.tail_eq.symm _ ht')
      have hc₂ := union_carries_incKey hwf hcut hR hV (carries_of_eq l₀.head_eq.symm _ hl₀)
      rw [SwitchingGraph.tail_reverse, ← chain] at hc₂
      obtain ⟨r₁, hr₁⟩ := hc₁
      obtain ⟨r₂, hr₂⟩ := hc₂
      have hlive : (p.switching choices).tail d' ∈ p.live :=
        SwitchingGraph.tail_mem_of_edgesScoped (switching_edgesScoped hwf choices) d'
      obtain ⟨hjoin, -⟩ := union_key_unique hwf hcut hR hV (κ := .c true _) hlive r₁ r₂ hr₁ hr₂
      refine ⟨t₀, l'', hw₀.append hw' hjoin ?_, ht₀, hl''⟩
      rintro ⟨-, hp, -, -⟩
      have hv := IndexedRay.value_eq_of_eq
        (by rw [← DependencyDart.tail_eq, ← DependencyDart.head_eq, hjoin]) t'.tailRay.2
        l₀.headRay.2
        (by rw [← DependencyDart.tailPosition_eq, ← DependencyDart.headPosition_eq, hp])
      rw [ht', hl₀] at hv
      exact forward (incKey_inj hwf hcut (keyRay_inj hwf hκ' hκr hv))

/-- **A cycle of `S^ϕ` lifts to a closed non-backtracking walk of the dependency graph of
`Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`** (ES2022 Lemma 4.28, from `S^ϕ` to the dependency graph). -/
theorem exists_dependencyCycle_of_hasCycle (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V)
    (h : (p.switching choices).HasCycle) :
    ∃ t l : DependencyDart (R.disjointUnion V) selectCT, DependencyWalk t l ∧ l.head = t.tail := by
  obtain ⟨d, l, hw, hcl⟩ := h
  obtain ⟨t, l', hw', ht, hl'⟩ := exists_dependencyWalk_of_walk hwf hcut hR hV hw
  have hc₁ := union_carries_incKey hwf hcut hR hV (carries_of_eq t.tail_eq.symm _ ht)
  have hc₂ := union_carries_incKey hwf hcut hR hV (carries_of_eq l'.head_eq.symm _ hl')
  rw [SwitchingGraph.tail_reverse, hcl] at hc₂
  obtain ⟨r₁, hr₁⟩ := hc₁
  obtain ⟨r₂, hr₂⟩ := hc₂
  have hlive : (p.switching choices).tail d ∈ p.live :=
    SwitchingGraph.tail_mem_of_edgesScoped (switching_edgesScoped hwf choices) d
  exact ⟨t, l', hw', (union_key_unique hwf hcut hR hV (κ := .c true _) hlive r₂ r₁ hr₂ hr₁).1⟩

/-- **ES2022 Lemma 4.28, for acyclicity**: for a well-formed cut-free structure and a switching,
the dependency graph of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`, for the colours `{±c} ∪ {±t}`, is acyclic
exactly when the switching graph `S^ϕ` passes the library's forest check
(`SwitchingGraph.forest`, that is, has no cycle: `SwitchingGraph.forest_eq_true_iff`). -/
theorem dependencyAcyclic_iff_forest (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ↔ (p.switching choices).forest = true := by
  constructor
  · intro hac
    refine (p.switching choices).forest_eq_true_iff.mpr ⟨switching_edgesScoped hwf choices,
      fun hcyc => ?_⟩
    obtain ⟨t, l, hw, hcl⟩ := exists_dependencyCycle_of_hasCycle hwf hcut hR hV hcyc
    exact hac t l hw hcl
  · intro hf t l hw hcl
    rw [forest_eq_false_of_dependencyWalk hwf hcut hR hV hw hcl] at hf
    cases hf

/-- **Lemma 4.28 for acyclicity, in terms of cycles**: the dependency graph is acyclic exactly
when `S^ϕ` has no cycle. -/
theorem dependencyAcyclic_iff_not_hasCycle (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    DependencyAcyclic (R.disjointUnion V) selectCT ↔ ¬ (p.switching choices).HasCycle := by
  rw [dependencyAcyclic_iff_forest hwf hcut hR hV, SwitchingGraph.forest_eq_true_iff]
  exact ⟨fun h => h.2, fun h => ⟨switching_edgesScoped hwf choices, h⟩⟩

/-! ## Connectivity -/

/-- The position of a key in use is live. -/
theorem KeyInUse.pos_live (hwf : p.WellFormed = true) {κ : RayKey n} (h : p.KeyInUse κ) :
    κ.pos ∈ p.live := by
  cases κ with
  | c b v => exact h
  | t b a =>
      obtain ⟨e, he, hea⟩ := exists_axiom_of_mem_ends h.1
      exact mem_live_of_mem_axioms hwf he hea

/-- **Every star of the union carries a key.** -/
theorem union_exists_key (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k : Nat}
    (hk : ((R.disjointUnion V) k).isSome) :
    ∃ κ, p.KeyInUse κ ∧ p.Carries (R.disjointUnion V) k κ := by
  have hends : ∀ w ∈ p.axioms.flatMap (fun e => [e.1, e.2]), (p.address? w).isSome :=
    fun w hw => address?_isSome_of_test? hR hw
  obtain ⟨st, hst⟩ := Option.isSome_iff_exists.mp hk
  obtain ⟨ks, hks, -, hkeys⟩ := union_star_keys hcut hR hV hst
  obtain ⟨κ, hκ⟩ : ∃ κ, κ ∈ ks := by
    rcases mem_starKeys.mp hks with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ | ⟨_, _, -, rfl⟩ | ⟨_, _, -, rfl⟩ |
        ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> exact ⟨_, List.mem_cons_self⟩
  obtain ⟨i, hi⟩ := hkeys κ hκ
  exact ⟨κ, keyInUse_of_mem_starKeys hwf hends hks hκ, ⟨st.1, st.2, hst, i⟩, hi⟩

/-- **Stars joined through links carry keys at positions joined in `S^ϕ`.** -/
theorem union_linkReach_reach (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k k' : Nat}
    (h : (R.disjointUnion V).LinkReach selectCT k k') {κ : RayKey n} (hκ : p.KeyInUse κ)
    (hk : p.Carries (R.disjointUnion V) k κ) :
    ∀ κ', p.KeyInUse κ' → p.Carries (R.disjointUnion V) k' κ' →
      (p.switching choices).Reach κ.pos κ'.pos := by
  induction h with
  | refl =>
      intro κ' hκ' hk'
      obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hk
      exact starKeys_reach hcut hks ((hiff _ hκ).mp hk) ((hiff _ hκ').mp hk')
  | @tail j k' _ hl ih =>
      intro κ' hκ' hk'
      obtain ⟨r, r', hd⟩ := hl
      obtain ⟨κ₀, hκ₀, hr⟩ := union_ray_keyed hwf hcut hR hV r hd.1
      obtain ⟨κ₁, hκ₁, hr'⟩ := union_ray_keyed hwf hcut hR hV r' hd.2.1
      rw [hr, hr'] at hd
      obtain rfl := eq_comp_of_dual_keyRay hwf hκ₀ hκ₁ hd
      refine (ih κ₀ hκ₀ ⟨r, hr⟩).trans ?_
      rw [← RayKey.pos_comp κ₀]
      obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hk'
      exact starKeys_reach hcut hks ((hiff _ hκ₁).mp ⟨r', hr'⟩) ((hiff _ hκ').mp hk')

/-- **Each star is next to the star of the positive `c`-key at the position of any key it
carries.** -/
theorem union_linkReach_intro (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {k k₀ : Nat} {κ : RayKey n}
    (hκ : p.KeyInUse κ) (hk : p.Carries (R.disjointUnion V) k κ)
    (hk₀ : p.Carries (R.disjointUnion V) k₀ (.c true κ.pos)) :
    (R.disjointUnion V).LinkReach selectCT k k₀ := by
  have hlive := hκ.pos_live hwf
  -- a star that carries the positive `c`-key is the one
  have hsame : ∀ {k' : Nat}, p.Carries (R.disjointUnion V) k' (.c true κ.pos) →
      (R.disjointUnion V).LinkReach selectCT k' k₀ := by
    intro k' ⟨r', hr'⟩
    obtain ⟨r₀, hr₀⟩ := hk₀
    obtain ⟨rfl, -⟩ := union_key_unique hwf hcut hR hV (κ := .c true κ.pos) hlive r' r₀ hr' hr₀
    exact .refl
  -- a star that carries the complement of a key is linked to the star of the key
  have hcomp : ∀ {κ' : RayKey n} {k' : Nat}, p.KeyInUse κ' →
      p.Carries (R.disjointUnion V) k' κ' →
        ∃ k'', p.Carries (R.disjointUnion V) k'' κ'.comp ∧
          (R.disjointUnion V).LinkReach selectCT k' k'' := by
    intro κ' k' hκ' ⟨r', hr'⟩
    obtain ⟨k'', r'', hr''⟩ := union_carries_of_keyInUse hwf hcut hR hV hκ'.comp
    refine ⟨k'', ⟨r'', hr''⟩, .single ⟨r', r'', ?_⟩⟩
    rw [hr', hr'']
    exact dual_keyRay_comp hκ'
  cases κ with
  | c b v =>
      cases b with
      | true => exact hsame hk
      | false =>
          obtain ⟨k'', hk'', h⟩ := hcomp hκ hk
          exact h.trans (hsame hk'')
  | t b a =>
      cases b with
      | false =>
          obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hk
          exact hsame ((hiff (.c true a) hlive).mpr (starKeys_t_false hks ((hiff _ hκ).mp hk)))
      | true =>
          obtain ⟨k'', hk'', h⟩ := hcomp hκ hk
          obtain ⟨ks, hks, hiff⟩ := union_keys_of_carries hwf hcut hR hV hk''
          exact h.trans (hsame ((hiff (.c true a) hlive).mpr
            (starKeys_t_false hks ((hiff _ hκ.comp).mp hk''))))

/-- **Positions joined in `S^ϕ` have their stars joined through links.** -/
theorem union_reach_linkReach (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) {u w : Fin n}
    (h : (p.switching choices).Reach u w) (hu : u ∈ p.live) {k k' : Nat}
    (hk : p.Carries (R.disjointUnion V) k (.c true u))
    (hk' : p.Carries (R.disjointUnion V) k' (.c true w)) :
    (R.disjointUnion V).LinkReach selectCT k k' := by
  induction h generalizing k with
  | refl v =>
      obtain ⟨r, hr⟩ := hk
      obtain ⟨r', hr'⟩ := hk'
      obtain ⟨rfl, -⟩ := union_key_unique hwf hcut hR hV (κ := .c true v) hu r r' hr hr'
      exact .refl
  | step d _ ih =>
      obtain ⟨t, l, hw, ht, hl⟩ := exists_dependencyWalk_of_dart hwf hcut hR hV d
      have hc₁ := union_carries_incKey hwf hcut hR hV (carries_of_eq t.tail_eq.symm _ ht)
      have hc₂ := union_carries_incKey hwf hcut hR hV (carries_of_eq l.head_eq.symm _ hl)
      rw [SwitchingGraph.tail_reverse] at hc₂
      obtain ⟨r, hr⟩ := hk
      obtain ⟨r₁, hr₁⟩ := hc₁
      obtain ⟨rfl, -⟩ := union_key_unique hwf hcut hR hV (κ := .c true _) hu r r₁ hr hr₁
      exact hw.linkReach.trans (ih (SwitchingGraph.head_mem_of_edgesScoped
        (switching_edgesScoped hwf choices) d) hc₂ hk')

/-- **ES2022 Lemma 4.28, for connectivity**: for a well-formed cut-free structure and a
switching, the dependency graph of `Φ_S^{test(ϕ)} ⊎ +t.Φ^ax_S`, for the colours `{±c} ∪ {±t}`,
is connected exactly when the switching graph `S^ϕ` passes the library's connectivity check
(`SwitchingGraph.connected`, that is, any two live positions are joined:
`SwitchingGraph.connected_eq_true_iff`). -/
theorem linkConnected_iff_connected (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    (hR : p.test? choices = some R) (hV : p.testVehicle? = some V) :
    (R.disjointUnion V).LinkConnected selectCT ↔ (p.switching choices).connected = true := by
  rw [SwitchingGraph.connected_eq_true_iff (switching_edgesScoped hwf choices)]
  constructor
  · intro h u hu w hw
    obtain ⟨k, hk⟩ := union_carries_of_keyInUse hwf hcut hR hV (κ := .c true u) hu
    obtain ⟨k', hk'⟩ := union_carries_of_keyInUse hwf hcut hR hV (κ := .c true w) hw
    have hks : ((R.disjointUnion V) k).isSome := by
      obtain ⟨r, -⟩ := hk
      rw [r.found]
      rfl
    have hks' : ((R.disjointUnion V) k').isSome := by
      obtain ⟨r, -⟩ := hk'
      rw [r.found]
      rfl
    exact union_linkReach_reach hwf hcut hR hV (h k k' hks hks') (κ := .c true u) hu hk
      (.c true w) hw hk'
  · intro h i j hi hj
    obtain ⟨κ, hκ, hiκ⟩ := union_exists_key hwf hcut hR hV hi
    obtain ⟨κ', hκ', hjκ'⟩ := union_exists_key hwf hcut hR hV hj
    obtain ⟨k₀, hk₀⟩ := union_carries_of_keyInUse hwf hcut hR hV
      (κ := .c true κ.pos) (hκ.pos_live hwf)
    obtain ⟨k₀', hk₀'⟩ := union_carries_of_keyInUse hwf hcut hR hV
      (κ := .c true κ'.pos) (hκ'.pos_live hwf)
    exact (union_linkReach_intro hwf hcut hR hV hκ hiκ hk₀).trans
      ((union_reach_linkReach hwf hcut hR hV (h _ (hκ.pos_live hwf) _ (hκ'.pos_live hwf))
        (hκ.pos_live hwf) hk₀ hk₀').trans
        (union_linkReach_intro hwf hcut hR hV hκ' hjκ' hk₀').symm)

end Union

/-! ## The criterion through the tests -/

/-- **Correctness for MLL+MIX through the tests** (the condition of ES2022 Thm 4.25, read
through Lemma 4.28): a well-formed, well-typed, cut-free structure passes the library's MLL+MIX
criterion (`CorrectMIX`, every switching graph a forest) exactly when, for every switching, the
dependency graph of its test beside its vehicle is acyclic. -/
theorem correctMIX_iff_dependencyAcyclic (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMIX = true ↔ ∀ (choices : List Bool) (R V : RawConstellation signature),
      p.test? choices = some R → p.testVehicle? = some V →
        DependencyAcyclic (R.disjointUnion V) selectCT := by
  unfold CorrectMIX
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨-, h⟩ choices R V hR hV
    exact (dependencyAcyclic_iff_forest hwf hcut hR hV).mpr
      (h choices (mem_allChoices.mpr (test?_stars hR).1))
  · intro h
    refine ⟨hwf, fun c hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty (mem_allChoices.mp hc))
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (dependencyAcyclic_iff_forest hwf hcut hR hV).mp (h c R V hR hV)

/-- **Correctness for MLL, in the form of ES2022 Thm 4.26, through the tests**: a well-formed,
well-typed, cut-free structure is correct for MLL+MIX with every switching graph connected
exactly when, for every switching, the dependency graph of its test beside its vehicle is
acyclic and connected. -/
theorem correctMIX_connected_iff (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    (p.CorrectMIX = true ∧ ∀ choices : List Bool, choices.length = p.pars.length →
        (p.switching choices).connected = true) ↔
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V →
          DependencyAcyclic (R.disjointUnion V) selectCT ∧
            (R.disjointUnion V).LinkConnected selectCT := by
  rw [correctMIX_iff_dependencyAcyclic hwf hcut hty]
  constructor
  · rintro ⟨hac, hcon⟩ choices R V hR hV
    exact ⟨hac choices R V hR hV, (linkConnected_iff_connected hwf hcut hR hV).mpr
      (hcon choices (test?_stars hR).1)⟩
  · intro h
    refine ⟨fun choices R V hR hV => (h choices R V hR hV).1, fun choices hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc)
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact (linkConnected_iff_connected hwf hcut hR hV).mp (h choices R V hR hV).2

/-- **Correctness for MLL through the tests** (the condition of ES2022 Thm 4.26, read through
Lemma 4.28): a well-formed, well-typed, cut-free structure passes the library's MLL criterion
(`CorrectMLL`, every switching graph a tree) exactly when it has a live position and, for every
switching, the dependency graph of its test beside its vehicle is acyclic and connected. -/
theorem correctMLL_iff_dependency (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    p.CorrectMLL = true ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V →
          DependencyAcyclic (R.disjointUnion V) selectCT ∧
            (R.disjointUnion V).LinkConnected selectCT := by
  rw [correctMLL_iff]
  constructor
  · rintro ⟨-, hne, h⟩
    refine ⟨hne, fun choices R V hR hV => ?_⟩
    have hc := h choices (test?_stars hR).1
    exact ⟨(dependencyAcyclic_iff_forest hwf hcut hR hV).mpr hc.1,
      (linkConnected_iff_connected hwf hcut hR hV).mpr hc.2⟩
  · rintro ⟨hne, h⟩
    refine ⟨hwf, hne, fun c hc => ?_⟩
    obtain ⟨R, hR⟩ := Option.isSome_iff_exists.mp (test?_isSome hwf hty hc)
    obtain ⟨V, hV⟩ := Option.isSome_iff_exists.mp (testVehicle?_isSome hwf hty)
    exact ⟨(dependencyAcyclic_iff_forest hwf hcut hR hV).mp (h c R V hR hV).1,
      (linkConnected_iff_connected hwf hcut hR hV).mp (h c R V hR hV).2⟩

end ProofStructure

end TranscendentalSyntax.MLL
