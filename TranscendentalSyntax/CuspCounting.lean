import TranscendentalSyntax.LocallyColouredGraphWalks
import TranscendentalSyntax.LocalYeoPrinciple

/-!
# Counting cusps on walks

The arithmetic of cusps that the proof of the parametrised Local Yeo theorem
(`ParametrisedLocalYeo`) runs on, for the walks of `LocallyColouredGraphWalks`.

- **The colours at the ends of a walk** (`startColour`, `endColour`): DLTV's starting and ending
  colours, `none` for the empty walk. They are reversed by reversal (`startColour_reversePath`,
  `endColour_reversePath`) and kept by extension at the other end (`startColour_append`,
  `endColour_append`).
- **Counting cusps** (`cuspNum`, `cusps`, `junc`, `closedCusps`): the cusps between consecutive
  traversals, the cusp where one walk follows another, and the cusps of a closed walk, the closing
  one included.
  - The four functions are total: they are defined on any lists of traversals, whether or not
    consecutive traversals meet, since `Cusp` is a local predicate on a pair.
  - They have their graph-theoretic meaning on walks, where each traversal leaves where the one
    before it arrived; every lemma below that is about cusps of paths or cycles assumes a walk.
  - The count is additive along concatenation (`cusps_append`) and unchanged by reversal
    (`cusps_reversePath`, `junc_reversePath`, `closedCusps_reversePath`).
  - A junction is a cusp exactly when the colours meet on distinct edges (`junc_eq_one_iff`,
    `junc_eq_zero_of_colour`, `colour_ne_of_junc_eq_zero`).
  - A walk with a cusp has a first one (`exists_first_cusp`).
- **The cusp notions of `LocalYeoPrinciple`, read through walks**:
  - cusp-free chains are cusp-free walks (`dartChain_cusp_iff`);
  - the cusp-free cycles are the cycles with a source and no cusp, the closing one included
    (`cuspFreeCycle_iff`);
  - `↱` is a non-empty cusp-free path with the right colours at its ends (`reachesVia_iff`).

**Its place.** A supporting module (role S): the bookkeeping of colours and cusps on lists of
traversals that `ParametrisedLocalYeo` uses (#58, C3; promotion package 5).

**Sources.** Di Guardia, Laurent, Tortora de Falco and Vaux Auclair, *Yeo's Theorem for Locally
Colored Graphs: the Path to Sequentialization in Linear Logic*, arXiv:2603.03262v1 (DLTV), with
the page of the arXiv PDF.
- §2.2, p. 7: "Remark that the reverse of a path contains the same number of cusps as this path."
  DLTV give no proof; `cusps_reversePath` and `junc_reversePath` prove it.
- Starting and ending colours, §2.2, p. 7: "Given a non-empty path p, whose source is v0 and first
  edge is e1 , its starting color is c(e1 , v0 ). Similarly, if its target is vn and its last edge
  is en , then the ending color of p is c(en , vn )."
- Remark 3.2, §3.1, p. 11, on prefixes of `↱`-paths, follows from `startColour_append` and
  `cusps_le_append_left`.

Everything else in the module is our own bookkeeping.

**Changes from the research proofs.** The cusp part of `TranscendentalSyntax/LocalYeoPaths.lean`,
of branch `research/c3-cell-nets` at 59f08f1: its colours, its counting of cusps, and the bridges
to cusp-free paths and cycles. They are unchanged but for the names of #413: `LocalYeo.CGraph` is
`LocallyColouredGraph`, in namespace `TranscendentalSyntax.MLL`. The walk part of that research
module is `LocallyColouredGraphWalks` (#413).
-/

namespace TranscendentalSyntax.MLL

namespace LocallyColouredGraph

variable {V : Type} (G : LocallyColouredGraph V)

/-! ## Definitions -/

/-- **The starting colour** of a walk (DLTV §2.2), `none` for the empty walk. -/
def startColour (p : List G.Dart) : Option Nat := p.head?.map G.tailColour

/-- **The ending colour** of a walk (DLTV §2.2), `none` for the empty walk. -/
def endColour (p : List G.Dart) : Option Nat := p.getLast?.map G.headColour

instance (d d' : G.Dart) : Decidable (G.Cusp d d') :=
  inferInstanceAs (Decidable (d.1 ≠ d'.1 ∧ G.headColour d = G.tailColour d'))

/-- `1` when `d'` after `d` makes a cusp, `0` otherwise. This is defined for any two traversals; it
counts a cusp of a walk when `d'` leaves where `d` arrives. -/
def cuspNum (d d' : G.Dart) : Nat := if G.Cusp d d' then 1 else 0

/-- **The number of cusps between consecutive traversals** of a list. It is defined on every list,
and on a walk it counts DLTV's internal cusps. -/
def cusps : List G.Dart → Nat
  | d :: d' :: p => G.cuspNum d d' + cusps (d' :: p)
  | _ => 0

/-- **The cusp where `q` follows `p`**: `1` when the last traversal of `p` and the first of `q`
make a cusp, `0` otherwise. It is defined on any two lists, and counts the cusp at the junction
when `q` starts where `p` ends. -/
def junc (p q : List G.Dart) : Nat :=
  match p.getLast?, q.head? with
  | some d, some d' => G.cuspNum d d'
  | _, _ => 0

/-- **The number of cusps of a closed walk**, the one between its last and first traversals
included (DLTV §2.2). It is defined on every list, and has this meaning on a closed walk. -/
def closedCusps (p : List G.Dart) : Nat := G.cusps p + G.junc p p

variable {G}

/-! ## Colours at the ends of walks -/

section Colours

variable {p q : List G.Dart}

@[simp] theorem startColour_nil : G.startColour [] = none := rfl

@[simp] theorem endColour_nil : G.endColour [] = none := rfl

@[simp] theorem startColour_cons (d : G.Dart) (p : List G.Dart) :
    G.startColour (d :: p) = some (G.tailColour d) := rfl

theorem startColour_append (hp : p ≠ []) : G.startColour (p ++ q) = G.startColour p := by
  obtain ⟨d, p', rfl⟩ := List.exists_cons_of_ne_nil hp
  rfl

theorem endColour_append (hq : q ≠ []) : G.endColour (p ++ q) = G.endColour q := by
  unfold endColour
  rw [List.getLast?_append]
  obtain ⟨d, hd⟩ : ∃ d, q.getLast? = some d := Option.isSome_iff_exists.mp (by simpa using hq)
  rw [hd]
  rfl

@[simp] theorem startColour_reversePath (p : List G.Dart) :
    G.startColour (G.reversePath p) = G.endColour p := by
  simp [startColour, endColour, Option.map_map, Function.comp_def]

@[simp] theorem endColour_reversePath (p : List G.Dart) :
    G.endColour (G.reversePath p) = G.startColour p := by
  simp [startColour, endColour, Option.map_map, Function.comp_def]

theorem startColour_eq {d : G.Dart} (h : p.head? = some d) :
    G.startColour p = some (G.tailColour d) := by
  simp [startColour, h]

theorem endColour_eq {d : G.Dart} (h : p.getLast? = some d) :
    G.endColour p = some (G.headColour d) := by
  simp [endColour, h]

end Colours

/-! ## Counting cusps -/

section Counting

variable {p q r : List G.Dart} {d d' : G.Dart}

theorem cuspNum_le_one : G.cuspNum d d' ≤ 1 := by
  unfold cuspNum
  split <;> omega

theorem cuspNum_eq_zero_iff : G.cuspNum d d' = 0 ↔ ¬ G.Cusp d d' := by
  unfold cuspNum
  split <;> simp_all

theorem cuspNum_eq_one_iff : G.cuspNum d d' = 1 ↔ G.Cusp d d' := by
  unfold cuspNum
  split <;> simp_all

theorem cuspNum_back : G.cuspNum (G.back d') (G.back d) = G.cuspNum d d' := by
  have : G.Cusp (G.back d') (G.back d) ↔ G.Cusp d d' := by
    simp only [Cusp, back_fst, headColour_back, tailColour_back]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Ne.symm h1, h2.symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Ne.symm h1, h2.symm⟩
  unfold cuspNum
  simp only [this]

@[simp] theorem cusps_nil : G.cusps [] = 0 := rfl

@[simp] theorem cusps_singleton (d : G.Dart) : G.cusps [d] = 0 := rfl

theorem cusps_cons_cons (d d' : G.Dart) (p : List G.Dart) :
    G.cusps (d :: d' :: p) = G.cuspNum d d' + G.cusps (d' :: p) := rfl

theorem junc_eq (hp : p.getLast? = some d) (hq : q.head? = some d') :
    G.junc p q = G.cuspNum d d' := by
  unfold junc
  rw [hp, hq]

@[simp] theorem junc_nil_left (q : List G.Dart) : G.junc [] q = 0 := rfl

@[simp] theorem junc_nil_right (p : List G.Dart) : G.junc p [] = 0 := by
  unfold junc
  split <;> simp_all

theorem junc_le_one : G.junc p q ≤ 1 := by
  unfold junc
  split
  · exact cuspNum_le_one
  · omega

theorem junc_append_left (hq : q ≠ []) : G.junc (p ++ q) r = G.junc q r := by
  unfold junc
  rw [List.getLast?_append]
  obtain ⟨d, hd⟩ : ∃ d, q.getLast? = some d := Option.isSome_iff_exists.mp (by simpa using hq)
  rw [hd]
  rfl

theorem junc_append_right (hq : q ≠ []) : G.junc p (q ++ r) = G.junc p q := by
  obtain ⟨d, q', rfl⟩ := List.exists_cons_of_ne_nil hq
  rfl

theorem junc_cons_left_of_ne_nil (hp : p ≠ []) : G.junc (d :: p) q = G.junc p q := by
  have := junc_append_left (p := [d]) (q := p) (r := q) hp
  simpa using this

theorem junc_reversePath (p q : List G.Dart) :
    G.junc (G.reversePath q) (G.reversePath p) = G.junc p q := by
  unfold junc
  rw [getLast?_reversePath, head?_reversePath]
  cases q.head? <;> cases p.getLast? <;> simp [cuspNum_back]

theorem junc_eq_zero_of_colour (h : G.endColour p ≠ G.startColour q) : G.junc p q = 0 := by
  unfold junc
  split
  · next d d' hp hq =>
      rw [cuspNum_eq_zero_iff]
      rintro ⟨-, hc⟩
      exact h (by rw [endColour_eq hp, startColour_eq hq, hc])
  · rfl

theorem colour_eq_of_junc_eq_one (h : G.junc p q = 1) : G.endColour p = G.startColour q := by
  by_cases hne : G.endColour p = G.startColour q
  · exact hne
  · rw [junc_eq_zero_of_colour hne] at h
    exact absurd h (by decide)

theorem junc_eq_one_iff :
    G.junc p q = 1 ↔ ∃ d d', p.getLast? = some d ∧ q.head? = some d' ∧ G.Cusp d d' := by
  unfold junc
  split
  · next d d' hp hq =>
      rw [cuspNum_eq_one_iff]
      constructor
      · intro h
        exact ⟨d, d', hp, hq, h⟩
      · rintro ⟨e, e', he, he', h⟩
        rw [hp, Option.some.injEq] at he
        rw [hq, Option.some.injEq] at he'
        subst he he'
        exact h
  · next hn =>
      simp only [Nat.zero_ne_one, false_iff, not_exists, not_and]
      intro e e' he he' _
      exact hn e e' he he'

/-- Where two walks join along distinct edges, no cusp means different colours. -/
theorem colour_ne_of_junc_eq_zero (h : G.junc p q = 0) (hp : p ≠ []) (hq : q ≠ [])
    (hne : ∀ d ∈ p.getLast?, ∀ d' ∈ q.head?, d.1 ≠ d'.1) :
    G.endColour p ≠ G.startColour q := by
  obtain ⟨d, hd⟩ : ∃ d, p.getLast? = some d := Option.isSome_iff_exists.mp (by simpa using hp)
  obtain ⟨d', hd'⟩ : ∃ d', q.head? = some d' := Option.isSome_iff_exists.mp (by simpa using hq)
  rw [junc_eq hd hd', cuspNum_eq_zero_iff] at h
  rw [endColour_eq hd, startColour_eq hd']
  intro hc
  exact h ⟨hne d hd d' hd', Option.some.inj hc⟩

theorem cusps_append : ∀ (p q : List G.Dart),
    G.cusps (p ++ q) = G.cusps p + G.junc p q + G.cusps q
  | [], q => by simp
  | [d], [] => by simp
  | [d], d' :: q => by
      rw [List.singleton_append, cusps_cons_cons, junc_eq (d := d) (d' := d') rfl rfl]
      simp
  | d :: d' :: p, q => by
      rw [List.cons_append, List.cons_append, cusps_cons_cons, ← List.cons_append,
        cusps_append (d' :: p) q, cusps_cons_cons, junc_cons_left_of_ne_nil (List.cons_ne_nil _ _)]
      omega

theorem cusps_reversePath : ∀ p : List G.Dart, G.cusps (G.reversePath p) = G.cusps p
  | [] => rfl
  | [d] => by simp
  | d :: d' :: p => by
      rw [reversePath_cons, cusps_append, cusps_reversePath (d' :: p), cusps_cons_cons,
        junc_eq (d := G.back d') (d' := G.back d) (by simp) rfl, cuspNum_back]
      simp
      omega

theorem closedCusps_reversePath (p : List G.Dart) :
    G.closedCusps (G.reversePath p) = G.closedCusps p := by
  unfold closedCusps
  rw [cusps_reversePath, junc_reversePath]

theorem cusps_le_append_left (p q : List G.Dart) : G.cusps p ≤ G.cusps (p ++ q) := by
  rw [cusps_append]
  omega

/-- **The first cusp** of a walk with a cusp: a cusp-free prefix, then the cusp. -/
theorem exists_first_cusp : ∀ {p : List G.Dart}, G.cusps p ≠ 0 →
    ∃ A B, p = A ++ B ∧ A ≠ [] ∧ B ≠ [] ∧ G.cusps A = 0 ∧ G.junc A B = 1
  | [], h => absurd rfl h
  | [_], h => absurd rfl h
  | d :: d' :: p, h => by
      rw [cusps_cons_cons] at h
      by_cases hc : G.cuspNum d d' = 1
      · exact ⟨[d], d' :: p, rfl, List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl,
          by rw [junc_eq rfl rfl]; exact hc⟩
      · have hc0 : G.cuspNum d d' = 0 := by
          have := cuspNum_le_one (G := G) (d := d) (d' := d')
          omega
        obtain ⟨A, B, hAB, hA, hB, hA0, hj⟩ := exists_first_cusp (p := d' :: p) (by omega)
        refine ⟨d :: A, B, by rw [hAB]; rfl, List.cons_ne_nil _ _, hB, ?_, ?_⟩
        · obtain ⟨a, A', rfl⟩ := List.exists_cons_of_ne_nil hA
          have ha : d' = a := by
            rw [List.cons_append] at hAB
            exact (List.cons.inj hAB).1
          subst ha
          rw [cusps_cons_cons, hc0, hA0]
        · rw [junc_cons_left_of_ne_nil hA]
          exact hj

end Counting

/-! ## Cusp-free paths and cycles, read through walks -/

section Bridges

variable {p : List G.Dart}

theorem dartChain_cusp_iff : ∀ {d : G.Dart} {p : List G.Dart},
    DartChain G.tail G.head G.Cusp (d :: p) ↔
      (∃ b, G.IsWalk (G.tail d) (d :: p) b) ∧ G.cusps (d :: p) = 0
  | d, [] => ⟨fun _ => ⟨⟨G.head d, rfl, rfl⟩, rfl⟩, fun _ => .single d⟩
  | d, d' :: p => by
      rw [cusps_cons_cons]
      constructor
      · intro h
        cases h with
        | cons chain forward rest =>
            obtain ⟨⟨b, -, hb⟩, h0⟩ := dartChain_cusp_iff.mp rest
            exact ⟨⟨b, rfl, chain, hb⟩, by rw [cuspNum_eq_zero_iff.mpr forward, h0]⟩
      · rintro ⟨⟨b, -, hd', hb⟩, h0⟩
        have h1 : G.cuspNum d d' = 0 := by omega
        have h2 : G.cusps (d' :: p) = 0 := by omega
        exact .cons hd' (cuspNum_eq_zero_iff.mp h1) (dartChain_cusp_iff.mpr ⟨⟨b, rfl, hb⟩, h2⟩)

theorem cuspFreeCycle_iff : G.CuspFreeCycle p ↔ ∃ v, G.IsCycleAt v p ∧ G.closedCusps p = 0 := by
  rw [CuspFreeCycle, isCycle_iff]
  constructor
  · rintro ⟨⟨v, hv⟩, hne, hc, -, hcl⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    refine ⟨v, hv, ?_⟩
    have hcl' : ¬ G.Cusp ((d :: r).getLast hne) d := hcl
    rw [closedCusps, (dartChain_cusp_iff.mp hc).2,
      junc_eq (List.getLast?_eq_some_getLast hne) rfl, cuspNum_eq_zero_iff.mpr hcl']
  · rintro ⟨v, hv, h0⟩
    have hc0 : G.cusps p = 0 := by unfold closedCusps at h0; omega
    have hj0 : G.junc p p = 0 := by unfold closedCusps at h0; omega
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hv.ne_nil
    have htd : G.tail d = v := hv.walk.1
    subst htd
    refine ⟨⟨_, hv⟩, hv.ne_nil, dartChain_cusp_iff.mpr ⟨⟨_, hv.walk⟩, hc0⟩, ?_, ?_⟩
    · exact hv.walk.head_getLast (List.getLast?_eq_some_getLast _)
    · rw [junc_eq (List.getLast?_eq_some_getLast hv.ne_nil) rfl, cuspNum_eq_zero_iff] at hj0
      exact hj0

/-- A cycle with no cusp, the closing one included, is a cusp-free cycle (`CuspFreeCycle`). -/
theorem IsCycleAt.cuspFreeCycle {v : V} (h : G.IsCycleAt v p) (h0 : G.closedCusps p = 0) :
    G.CuspFreeCycle p :=
  cuspFreeCycle_iff.mpr ⟨v, h, h0⟩

/-- **`↱`** (`ReachesVia`), read through paths: a non-empty cusp-free path from `x.1` to `y.1`,
with starting colour not `x.2` and ending colour `y.2`. -/
theorem reachesVia_iff {x y : V × Nat} :
    G.ReachesVia x y p ↔ p ≠ [] ∧ G.IsPath x.1 p y.1 ∧ G.cusps p = 0 ∧
      G.startColour p ≠ some x.2 ∧ G.endColour p = some y.2 := by
  constructor
  · rintro ⟨hne, ⟨-, -, hnd⟩, hcf, hx, hxc, hy, hyc⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    obtain ⟨⟨b, hb⟩, h0⟩ := dartChain_cusp_iff.mp hcf
    have hlast := List.getLast?_eq_some_getLast hne
    have hby : b = y.1 := (hb.head_getLast hlast).symm.trans hy
    subst hby
    simp only [List.head_cons] at hx hxc
    rw [hx] at hb
    refine ⟨hne, ⟨hb, by rwa [← verts_eq hb hne]⟩, h0, ?_, ?_⟩
    · simpa using hxc
    · rw [endColour_eq hlast, hyc]
  · rintro ⟨hne, hp, h0, hxc, hyc⟩
    obtain ⟨d, r, rfl⟩ := List.exists_cons_of_ne_nil hne
    have htd : G.tail d = x.1 := hp.1.1
    have hlast := List.getLast?_eq_some_getLast hne
    refine ⟨hne, simpleOpen_iff.mpr ⟨_, _, hne, hp⟩, ?_, htd, ?_, ?_, ?_⟩
    · rw [← htd] at hp
      exact dartChain_cusp_iff.mpr ⟨⟨_, hp.1⟩, h0⟩
    · intro h
      apply hxc
      simp only [List.head_cons] at h
      rw [startColour_cons, h]
    · exact hp.1.head_getLast hlast
    · rw [endColour_eq hlast] at hyc
      exact Option.some.inj hyc

end Bridges

end LocallyColouredGraph

end TranscendentalSyntax.MLL
