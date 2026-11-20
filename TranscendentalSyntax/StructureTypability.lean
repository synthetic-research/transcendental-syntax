import TranscendentalSyntax.StructureIsomorphism

/-!
# Typing cut-free correct proof structures

ES2022 Def 4.1's proof structures are unlabelled, and Def 4.24 certifies one by finding a
labelling under which it translates a sequent proof. #250's `CertifiabilityExamples` shows that
with cuts a structure can be correct with no labelling at all, and argues by hand that without
cuts relabelling each axiom with a fresh atom types every structure whose names exist. This
module proves that argument.

- **No climb cycles under `CorrectMIX`** (`ProofStructure.named_of_correctMIX`). A live position
  whose climb (Def 4.9's, `ProofStructure.climb`) does not end within `n` steps reaches, going
  down from premise to conclusion, a position that it reaches again (the pigeonhole principle,
  `no_injection_fin_succ`). Such periodic positions form cycles of links, and the switching that
  keeps, at every par link, a periodic premise if it has one, gives each of them two traversals
  inside the set of periodic positions, one to the link below and one from the link above, so
  that switching graph is not a forest. So a `CorrectMIX` structure is `Named`: every live
  position has #216's name.
- **The typing** (`ProofStructure.typing`). For a well-formed cut-free named structure, the
  `k`-th axiom's ends are labelled `Xₖ` and `Xₖ^⊥`, and each conclusion of a tensor or par link by
  the connective of its premises' labels, computed by recursion with the fuel `n + 1` less the
  length of the position's route (`ProofStructure.typing_wellTyped`). The labels on the axioms are
  atomic, as the library's `WellTyped` asks.
- **Corollary** (`ProofStructure.exists_wellTyped_of_correctMIX`): a cut-free `CorrectMIX`
  structure has an atomic `WellTyped` labelling.

Scope: Def 4.1's unlabelled structures as the library states them (`ProofStructure`), cut-free.
The typing is one choice of labelling (fresh atoms), not every one. With cuts this fails
(`CertifiabilityExamples.untypedCorrect_no_labelling`, `Calibration`).
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-! ## Going down -/

/-- **The position below**: the conclusion of the link of which `v` is a premise. -/
def down (p : ProofStructure n) (v : Fin n) : Option (Fin n) := (p.parent? v).map Prod.fst

/-- **`k` steps down.** -/
def downIter (p : ProofStructure n) : Nat → Fin n → Option (Fin n)
  | 0, v => some v
  | k + 1, v => (p.downIter k v).bind p.down

theorem downIter_add (v : Fin n) (k : Nat) :
    ∀ j, p.downIter (k + j) v = (p.downIter k v).bind (p.downIter j)
  | 0 => by cases p.downIter k v <;> rfl
  | j + 1 => by
      show (p.downIter (k + j) v).bind p.down = _
      rw [downIter_add v k j]
      cases p.downIter k v <;> rfl

theorem downIter_one (v : Fin n) : p.downIter 1 v = p.down v := rfl

/-- **A periodic position**: going down from it returns to it. -/
def Periodic (p : ProofStructure n) (v : Fin n) : Prop := ∃ k, p.downIter (k + 1) v = some v

theorem Periodic.down {v : Fin n} (h : p.Periodic v) : ∃ w, p.down v = some w ∧ p.Periodic w := by
  obtain ⟨k, hk⟩ := h
  rw [Nat.add_comm, downIter_add, downIter_one] at hk
  cases hd : p.down v with
  | none => rw [hd] at hk; cases hk
  | some w =>
      rw [hd] at hk
      refine ⟨w, rfl, k, ?_⟩
      rw [downIter_add, show p.downIter k w = some v from hk]
      exact hd

theorem Periodic.up {v : Fin n} (h : p.Periodic v) : ∃ w, p.down w = some v ∧ p.Periodic w := by
  obtain ⟨k, hk⟩ := h
  cases hw : p.downIter k v with
  | none => simp [downIter, hw] at hk
  | some w =>
      have hd : p.down w = some v := by simpa [downIter, hw] using hk
      refine ⟨w, hd, k, ?_⟩
      rw [Nat.add_comm, downIter_add, downIter_one, hd]
      exact hw

theorem Periodic.mul {v : Fin n} {k : Nat} (hk : p.downIter (k + 1) v = some v) :
    ∀ m, p.downIter ((k + 1) * (m + 1)) v = some v
  | 0 => by simpa using hk
  | m + 1 => by
      rw [Nat.mul_succ, downIter_add, Periodic.mul hk m]
      exact hk

/-- **A periodic position has one periodic position above it.** -/
theorem Periodic.unique {u w w' : Fin n} (h : p.Periodic w) (h' : p.Periodic w')
    (hd : p.down w = some u) (hd' : p.down w' = some u) : w = w' := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨k', hk'⟩ := h'
  have e₁ := Periodic.mul hk k'
  have e₂ := Periodic.mul hk' k
  rw [Nat.mul_comm] at e₂
  have hP : (k + 1) * (k' + 1) = 1 + ((k + 1) * (k' + 1) - 1) := by
    have : 0 < (k + 1) * (k' + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    omega
  rw [hP, downIter_add, downIter_one, hd] at e₁
  rw [hP, downIter_add, downIter_one, hd'] at e₂
  exact Option.some.inj (e₁.symm.trans e₂)

/-- **A periodic position concludes a link.** -/
theorem Periodic.exists_link {v : Fin n} (h : p.Periodic v) :
    ∃ w b, p.parent? w = some (v, b) ∧ p.Periodic w := by
  obtain ⟨w, hd, hw⟩ := h.up
  unfold ProofStructure.down at hd
  cases hp : p.parent? w with
  | none => rw [hp] at hd; cases hd
  | some ub =>
      rw [hp] at hd
      obtain ⟨u, b⟩ := ub
      simp only [Option.map_some, Option.some.injEq] at hd
      subst hd
      exact ⟨w, b, hp, hw⟩

theorem Periodic.live (hwf : p.WellFormed = true) {v : Fin n} (h : p.Periodic v) : v ∈ p.live := by
  obtain ⟨w, b, hp, -⟩ := h.exists_link
  obtain ⟨l, hl, rfl, -⟩ := parent?_eq_some hp
  exact (((wellFormed_iff p).mp hwf).2.2.1 l hl).1

/-! ## A climb that does not end -/

theorem downIter_isSome_of_climb : ∀ (fuel : Nat) (v : Fin n) (path : List Branch),
    p.climb fuel v path = none → ∀ j, j ≤ fuel + 1 → (p.downIter j v).isSome
  | 0, v, path, h, j, hj => by
      cases hp : p.parent? v with
      | none => simp [climb, hp] at h
      | some wb =>
          match j, hj with
          | 0, _ => rfl
          | 1, _ => simp [downIter, down, hp]
  | fuel + 1, v, path, h, j, hj => by
      cases hp : p.parent? v with
      | none => simp [climb, hp] at h
      | some wb =>
          obtain ⟨w, b⟩ := wb
          have h' : p.climb fuel w (b :: path) = none := by simpa [climb, hp] using h
          match j, hj with
          | 0, _ => rfl
          | i + 1, hi =>
              rw [Nat.add_comm, downIter_add, downIter_one]
              simp only [down, hp, Option.map_some, Option.bind_some]
              exact downIter_isSome_of_climb fuel w (b :: path) h' i (by omega)

/-- **An unended climb reaches a periodic position.** -/
theorem exists_periodic_of_climb {v : Fin n} (h : p.climb n v [] = none) : ∃ u, p.Periodic u := by
  have hs := downIter_isSome_of_climb n v [] h
  let f : Fin (n + 1) → Fin n := fun j => (p.downIter j.val v).get (hs j.val (by omega))
  have hni : ¬ ∀ a b, f a = f b → a = b := fun hinj => no_injection_fin_succ n f hinj
  classical
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, f a = f b ∧ a ≠ b := by
    refine Classical.byContradiction fun hc => hni fun a b e => ?_
    exact Classical.byContradiction fun hne => hc ⟨a, b, e, hne⟩
  have key : ∀ a b : Fin (n + 1), f a = f b → a.val < b.val → ∃ u, p.Periodic u := by
    intro a b e hlt
    have ha : p.downIter a.val v = some (f a) := by simp [f]
    have hb : p.downIter b.val v = some (f b) := by simp [f]
    refine ⟨f a, b.val - a.val - 1, ?_⟩
    rw [show b.val = a.val + (b.val - a.val - 1 + 1) by omega, downIter_add, ha,
      Option.bind_some] at hb
    rw [hb, e]
  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hlt
  · exact key a b hab hlt
  · exact key b a hab.symm hlt

/-! ## Periodic positions give a cycle -/

theorem zip_map_self {α β : Type} (f : α → β) : ∀ l : List α, l.zip (l.map f) = l.map fun x => (x, f x)
  | [] => rfl
  | a :: l => by simp [zip_map_self f l]

/-- **No `CorrectMIX` structure has a periodic position.** -/
theorem not_periodic_of_correctMIX (hc : p.CorrectMIX = true) (u : Fin n) : ¬ p.Periodic u := by
  classical
  intro hu
  obtain ⟨hwf, hcyc⟩ := (correctMIX_iff (p := p)).mp hc
  let c : List Bool := p.pars.map fun l => decide (p.Periodic l.right)
  have hcl : c.length = p.pars.length := by simp [c]
  have hforest := (p.switching c).forest_eq_true_iff.mpr ⟨switching_edgesScoped hwf c, hcyc c hcl⟩
  let s := p.live.filter fun v => decide (p.Periodic v)
  have hs : ∀ v, v ∈ s ↔ p.Periodic v := fun v => by
    simp only [s, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨h.live hwf, h⟩⟩
  -- Every link from a periodic premise to its periodic conclusion is an edge of the switching.
  have hedge : ∀ w b u, p.parent? w = some (u, b) → p.Periodic w → (u, w) ∈ (p.switching c).edges := by
    intro w b u hp hw
    obtain ⟨l, hl, rfl, rfl⟩ := parent?_eq_some hp
    unfold switching
    simp only [List.mem_append]
    rcases List.mem_append.mp hl with hl | hl
    · refine .inl (.inl (.inr (List.mem_flatMap.mpr ⟨l, hl, ?_⟩)))
      cases b <;> simp [BinaryLink.premise]
    · refine .inl (.inr (List.mem_map.mpr ⟨(l, decide (p.Periodic l.right)), ?_, ?_⟩))
      · simp only [c, zip_map_self]
        exact List.mem_map_of_mem hl
      · by_cases hr : p.Periodic l.right
        · simp only [hr, decide_true, ite_true]
          cases b
          · have hd : ∀ x, p.parent? x = some (l.principal, .left) ∨ p.parent? x = some (l.principal, .right) →
                p.down x = some l.principal := fun x hx => by
              rcases hx with hx | hx <;> simp [down, hx]
            have := Periodic.unique hw hr (hd _ (.inl hp))
              (hd _ (.inr (parent?_premise hwf (List.mem_append_right _ hl) .right)))
            simp only [BinaryLink.premise] at this
            show (l.principal, l.right) = (l.principal, l.left)
            rw [this]
          · rfl
        · simp only [hr, decide_false]
          cases b
          · rfl
          · exact absurd hw hr
  have hall := hforest
  unfold SwitchingGraph.forest at hall
  rw [Bool.and_eq_true, List.all_eq_true] at hall
  have hS := hall.2 s (SwitchingGraph.mem_allSubsets_of_sublist List.filter_sublist)
  rw [Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true] at hS
  rcases hS with hS | ⟨v, hv, hdeg⟩
  · have := (hs u).mpr hu
    rw [hS] at this
    exact List.not_mem_nil this
  · have hvp := (hs v).mp hv
    -- the traversal down from `v`
    obtain ⟨w, hdw, hw⟩ := hvp.down
    have hpw : ∃ b, p.parent? v = some (w, b) := by
      unfold down at hdw
      cases hp : p.parent? v with
      | none => rw [hp] at hdw; cases hdw
      | some ub =>
          rw [hp] at hdw
          simp only [Option.map_some, Option.some.injEq] at hdw
          exact ⟨ub.2, by rw [← hdw]⟩
    obtain ⟨b, hpb⟩ := hpw
    obtain ⟨i, hi, hei⟩ := List.getElem_of_mem (hedge v b w hpb hvp)
    -- the traversal up from `v`
    obtain ⟨x, b', hpx, hx⟩ := hvp.exists_link
    obtain ⟨j, hj, hej⟩ := List.getElem_of_mem (hedge x b' v hpx hx)
    have h2 := SwitchingGraph.two_le_degreeIn (g := p.switching c) (s := s) (v := v)
      (x := (⟨i, hi⟩, true)) (y := (⟨j, hj⟩, false)) (by simp)
      (by simp [SwitchingGraph.tail, hei]) (by simp [SwitchingGraph.tail, hej])
      (by simp [SwitchingGraph.Inside, SwitchingGraph.tail, SwitchingGraph.head, hei, hv,
        (hs w).mpr hw])
      (by simp [SwitchingGraph.Inside, SwitchingGraph.tail, SwitchingGraph.head, hej, hv,
        (hs x).mpr hx])
    simp only [decide_eq_true_eq] at hdeg
    omega

/-- **A `CorrectMIX` structure is named**: every live position has #216's name. -/
theorem named_of_correctMIX (hc : p.CorrectMIX = true) : p.Named := by
  intro v _
  unfold name?
  cases h : p.climb n v [] with
  | none =>
      obtain ⟨u, hu⟩ := exists_periodic_of_climb h
      exact absurd hu (not_periodic_of_correctMIX hc u)
  | some _ => rfl

/-! ## Climbs and routes -/

theorem climb_append : ∀ (fuel : Nat) (v : Fin n) (path : List Branch),
    p.climb fuel v path = (p.climb fuel v []).map fun r => (r.1, r.2 ++ path)
  | 0, v, path => by
      cases hp : p.parent? v <;> simp [climb, hp]
  | fuel + 1, v, path => by
      cases hp : p.parent? v with
      | none => simp [climb, hp]
      | some wb =>
          obtain ⟨w, b⟩ := wb
          simp only [climb, hp]
          rw [climb_append fuel w (b :: path), climb_append fuel w [b], Option.map_map]
          congr 1
          funext r
          simp

theorem climb_length : ∀ (fuel : Nat) (v : Fin n) (path : List Branch) {c : Fin n} {ρ : List Branch},
    p.climb fuel v path = some (c, ρ) → ρ.length ≤ fuel + path.length
  | 0, v, path, c, ρ, h => by
      cases hp : p.parent? v with
      | none =>
          simp only [climb, hp, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]; omega
      | some _ => simp [climb, hp] at h
  | fuel + 1, v, path, c, ρ, h => by
      cases hp : p.parent? v with
      | none =>
          simp only [climb, hp, Option.some.injEq, Prod.mk.injEq] at h
          rw [← h.2]; omega
      | some wb =>
          obtain ⟨w, b⟩ := wb
          simp only [climb, hp] at h
          have := climb_length fuel w (b :: path) h
          simp only [List.length_cons] at this
          omega

/-- **The depth of a position**: the length of its name's route. -/
noncomputable def depth (p : ProofStructure n) (v : Fin n) : Nat := (p.nameOf v).2.length

theorem depth_le (hnamed : p.Named) {v : Fin n} (hv : v ∈ p.live) : p.depth v ≤ n := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hnamed v hv)
  unfold depth
  rw [nameOf_eq hx]
  unfold name? at hx
  cases hc : p.climb n v [] with
  | none => rw [hc] at hx; cases hx
  | some r =>
      rw [hc] at hx
      simp only [Option.map_some, Option.some.injEq] at hx
      have := climb_length n v [] hc
      rw [← hx]
      simpa using this

/-- **A premise is one deeper than its link's conclusion**, which is less deep than `n`. -/
theorem depth_premise (hwf : p.WellFormed = true) (hnamed : p.Named) {l : BinaryLink n}
    (hl : l ∈ p.tensors ++ p.pars) (b : Branch) :
    p.depth (l.premise b) = p.depth l.principal + 1 ∧ p.depth l.principal + 1 ≤ n := by
  have hlive : l.premise b ∈ p.live := by
    have := ((wellFormed_iff p).mp hwf).2.2.1 l hl
    cases b
    · exact this.2.1
    · exact this.2.2
  have hplive : l.principal ∈ p.live := (((wellFormed_iff p).mp hwf).2.2.1 l hl).1
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (hnamed _ hlive)
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hnamed _ hplive)
  have hx' := hx
  have hy' := hy
  unfold name? at hx' hy'
  cases hc : p.climb n (l.premise b) [] with
  | none => rw [hc] at hx'; cases hx'
  | some r =>
      cases hc₀ : p.climb n l.principal [] with
      | none => rw [hc₀] at hy'; cases hy'
      | some r₀ =>
          rw [hc] at hx'
          rw [hc₀] at hy'
          have e₁ := climb_add p n 1 _ [] hc
          have e₂ : p.climb (n + 1) (l.premise b) [] = p.climb n l.principal [b] := by
            simp [climb, parent?_premise hwf hl b]
          rw [e₂, climb_append, hc₀] at e₁
          simp only [Option.map_some, Option.some.injEq] at e₁ hx' hy'
          have hlen := climb_length n _ [] hc
          unfold depth
          rw [nameOf_eq hx, nameOf_eq hy, ← hx', ← hy', ← e₁]
          rw [← e₁] at hlen
          simp only [List.length_append, List.length_singleton, List.length_nil] at hlen ⊢
          exact ⟨trivial, by simpa using hlen⟩

/-! ## The typing -/

/-- **Fresh atoms for the axioms**: the `i`-th axiom's first end `Xᵢ`, its second `Xᵢ^⊥`. -/
def axiomLabel : List (Edge n) → Nat → Fin n → Option Formula
  | [], _, _ => none
  | e :: es, i, v =>
      if e.1 = v then some (.atom i) else if e.2 = v then some (.negAtom i) else axiomLabel es (i + 1) v

theorem axiomLabel_spec : ∀ (es : List (Edge n)) (i : Nat), (es.flatMap fun e => [e.1, e.2]).Nodup →
    ∀ e ∈ es, ∃ k, axiomLabel es i e.1 = some (.atom k) ∧ axiomLabel es i e.2 = some (.negAtom k)
  | [], _, _, _, he => by cases he
  | e₀ :: es, i, hnd, e, he => by
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons,
        List.mem_cons, not_or] at hnd
      obtain ⟨⟨h₀₁, h₀⟩, h₁, hnd⟩ := hnd
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨i, by simp [axiomLabel], by simp [axiomLabel, h₀₁]⟩
      · obtain ⟨k, hk₁, hk₂⟩ := axiomLabel_spec es (i + 1) hnd e he
        have hm : ∀ x, x = e.1 ∨ x = e.2 → x ∈ es.flatMap fun e => [e.1, e.2] := fun x hx =>
          List.mem_flatMap.mpr ⟨e, he, by rcases hx with rfl | rfl <;> simp⟩
        have a₁ : e₀.1 ≠ e.1 := fun h => h₀ (h ▸ hm _ (.inl rfl))
        have a₂ : e₀.1 ≠ e.2 := fun h => h₀ (h ▸ hm _ (.inr rfl))
        have b₁ : e₀.2 ≠ e.1 := fun h => h₁ (h ▸ hm _ (.inl rfl))
        have b₂ : e₀.2 ≠ e.2 := fun h => h₁ (h ▸ hm _ (.inr rfl))
        exact ⟨k, by simp [axiomLabel, a₁, b₁, hk₁], by simp [axiomLabel, a₂, b₂, hk₂]⟩

/-- **Labels with fuel**: an atom's from `axiomLabel`, a tensor or par conclusion's from its
premises'. -/
def labelWith (p : ProofStructure n) : Nat → Fin n → Formula
  | 0, _ => .atom 0
  | k + 1, v =>
      match p.introducer? v with
      | some l =>
          if l ∈ p.tensors then .tensor (p.labelWith k l.left) (p.labelWith k l.right)
          else .par (p.labelWith k l.left) (p.labelWith k l.right)
      | none => (axiomLabel p.axioms 0 v).getD (.atom 0)

/-- **The typing of a named structure**: each position labelled with the fuel `n + 1` less its
depth. -/
noncomputable def typing (p : ProofStructure n) (v : Fin n) : Formula :=
  p.labelWith (n + 1 - p.depth v) v

theorem inj_of_nodup_map {α β : Type} {f : α → β} {a b : α} :
    ∀ {l : List α}, (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
  | x :: l, h, ha, hb, e => by
      rw [List.map_cons, List.nodup_cons] at h
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact absurd (e ▸ List.mem_map_of_mem hb') h.1
      · exact absurd (e.symm ▸ List.mem_map_of_mem ha') h.1
      · exact inj_of_nodup_map h.2 ha' hb' e

theorem introducer?_eq (hwf : p.WellFormed = true) {l : BinaryLink n} (hl : l ∈ p.tensors ++ p.pars) :
    p.introducer? l.principal = some l := by
  cases hi : p.introducer? l.principal with
  | none => exact absurd hi (introducer?_ne_none hl)
  | some l' =>
      obtain ⟨hl', he⟩ := introducer?_spec hi
      rw [inj_of_nodup_map (principals_nodup hwf) hl' hl he]

theorem not_mem_tensors (hwf : p.WellFormed = true) {l : BinaryLink n} (hl : l ∈ p.pars) :
    l ∉ p.tensors := fun ht => by
  have := principals_nodup hwf
  rw [List.map_append, List.nodup_append] at this
  exact this.2.2 _ (List.mem_map_of_mem ht) _ (List.mem_map_of_mem hl) rfl

/-- **The typing types every well-formed cut-free named structure**, with atomic axioms. -/
theorem typing_wellTyped (hwf : p.WellFormed = true) (hcut : p.cuts = []) (hnamed : p.Named) :
    p.WellTyped p.typing = true := by
  have hlk := ((wellFormed_iff p).mp hwf).2.2.1
  have hax := ((wellFormed_iff p).mp hwf).2.1
  have link : ∀ l ∈ p.tensors ++ p.pars, p.typing l.principal =
      if l ∈ p.tensors then .tensor (p.typing l.left) (p.typing l.right)
      else .par (p.typing l.left) (p.typing l.right) := fun l hl => by
    obtain ⟨hdl, hle⟩ := depth_premise hwf hnamed hl .left
    obtain ⟨hdr, -⟩ := depth_premise hwf hnamed hl .right
    simp only [BinaryLink.premise] at hdl hdr
    unfold typing
    rw [show n + 1 - p.depth l.principal = (n - p.depth l.principal) + 1 by omega, labelWith,
      introducer?_eq hwf hl, hdl, hdr, show n + 1 - (p.depth l.principal + 1) = n - p.depth l.principal by omega]
  have atom : ∀ v, p.IsAtom v = true → v ∈ p.live →
      p.typing v = (axiomLabel p.axioms 0 v).getD (.atom 0) := fun v ha hv => by
    have := depth_le hnamed hv
    unfold typing
    rw [show n + 1 - p.depth v = (n - p.depth v) + 1 by omega, labelWith,
      introducer?_eq_none_of_isAtom hwf ha]
  have hnd : (p.axioms.flatMap fun e => [e.1, e.2]).Nodup := axiomEnds_nodup hwf
  simp only [WellTyped, hcut, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, List.all_nil,
    and_true]
  refine ⟨⟨fun e he => ?_, fun l hl => ?_⟩, fun l hl => ?_⟩
  · obtain ⟨k, h₁, h₂⟩ := axiomLabel_spec p.axioms 0 hnd e he
    have a₁ : p.IsAtom e.1 = true := (isAtom_iff p e.1).mpr ⟨e, he, .inl rfl⟩
    have a₂ : p.IsAtom e.2 = true := (isAtom_iff p e.2).mpr ⟨e, he, .inr rfl⟩
    rw [atom _ a₁ (hax e he).1, atom _ a₂ (hax e he).2, h₁, h₂]
    simp [Formula.IsAtomic, Formula.dual]
  · rw [link l (List.mem_append_left _ hl)]
    simp [hl]
  · rw [link l (List.mem_append_right _ hl)]
    simp [not_mem_tensors hwf hl]

/-- **A cut-free `CorrectMIX` structure has an atomic well-typed labelling** (#250's by-hand
argument: relabel each axiom with a fresh atom). -/
theorem exists_wellTyped_of_correctMIX (hc : p.CorrectMIX = true) (hcut : p.cuts = []) :
    ∃ label, p.WellTyped label = true :=
  ⟨p.typing, typing_wellTyped ((correctMIX_iff (p := p)).mp hc).1 hcut (named_of_correctMIX hc)⟩

end ProofStructure

end TranscendentalSyntax.MLL
