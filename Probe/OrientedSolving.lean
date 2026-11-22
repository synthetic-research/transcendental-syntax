import TranscendentalSyntax.LinearAssociativity

/-!
# Probe (experiment only, #58 C3): oriented solving on acyclic constellations

Gap G4 of `research/c3/notes/c3-v0-soundness-scope.md` (its Law S), for general constellations.
Take a constellation `Φ` with bounded support, at most one partner for each ray and an acyclic
dependency graph, and mark some ray references as **inputs** (`In`) so that every link joins an
input to a non-input (an **output**). Values flow along each link from its output to its input.
Suppose every star is **free** (`Solves`): whatever admissible values (`Adm`) its linked inputs
receive, one substitution of the star matches them and gives admissible values at its linked
outputs; and an admissible value at an output is admissible at the input it is linked to. Then
one substitution per star solves every link (`solve_oriented`): the conclusion is
`ProbeV0Obj.LinksSolvedByS Φ B κ`, written out, so that this module needs no stellar universe.

**The proof.**
- **The orientation has no directed cycle** (`not_feeds_upstream`). A chain of links, each from an
  output of a star to an input of the next (`Feeds`, `Upstream`), is a non-backtracking walk: a
  traversal arriving by an input and the next one leaving by an output use different rays. A
  directed cycle would be a closed walk, which `DependencyAcyclic` excludes.
- **A potential** (`pot_lt`): the number of stars below `N` upstream of a star strictly increases
  along every link, from its output star to its input star.
- **The substitutions** are defined by well-founded recursion on the potential: each star's
  substitution is chosen (`Classical.epsilon`) to solve the star against the values its inputs
  receive from their partners' substitutions, which are defined first. Freedom makes the choice
  succeed, by induction on the potential, and every link is then solved at its input.

No ranking, topological sort or class count is assumed; only the library's
`DependencyAcyclic`, `AtMostOnePartner` and `SupportBelow`. Every binder is explicit: the module
checks with auto-bound implicits off.
-/

namespace TranscendentalSyntax.MLL.ProbeOrientedSolving

open SourceStellar

section Solving

variable {σ : Signature} {Φ : RawConstellation σ} {B : Bool → Nat → Prop}
  {In : Nat × Nat → Prop}

theorem linkedRefs_symm {a b : Nat × Nat} (h : Φ.LinkedRefs B a b) : Φ.LinkedRefs B b a :=
  let ⟨v, w, hv, hw, hd⟩ := h; ⟨w, v, hw, hv, hd.symm⟩

/-- **A reference with a partner.** -/
def HasPartner (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (a : Nat × Nat) : Prop :=
  ∃ b, Φ.LinkedRefs B a b

/-- **`j` feeds `k`**: a link from an output ray of `j` (not in `In`) to a ray of `k`. -/
def Feeds (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (In : Nat × Nat → Prop) (j k : Nat) :
    Prop :=
  ∃ p q, Φ.LinkedRefs B (j, p) (k, q) ∧ ¬ In (j, p)

/-- **`j` is upstream of `k`**: a chain of feeds from `j` to `k`, possibly empty. -/
inductive Upstream (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (In : Nat × Nat → Prop) :
    Nat → Nat → Prop
  | refl (k : Nat) : Upstream Φ B In k k
  | step {j k m : Nat} : Feeds Φ B In j k → Upstream Φ B In k m → Upstream Φ B In j m

theorem Upstream.snoc {j k m : Nat} (h : Upstream Φ B In j k) (hf : Feeds Φ B In k m) :
    Upstream Φ B In j m := by
  induction h with
  | refl => exact .step hf (.refl _)
  | step h₁ _ ih => exact .step h₁ (ih hf)

/-- **A traversal leaving by an output arrives by an input.** -/
theorem in_head (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b))
    (t : DependencyDart Φ B) (ht : ¬ In t.tailRef) : In t.headRef := by
  obtain ⟨v, w, hv, hw, hd⟩ := t.linkedRefs
  exact Classical.byContradiction fun h => ht ((horient _ _ ⟨v, w, hv, hw, hd⟩).mpr h)

/-- **A chain of feeds is a non-backtracking walk**: prefixed by a traversal that leaves by an
output and arrives at the chain's first star, it reaches the chain's last star. -/
theorem upstream_walk (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b)) {k m : Nat}
    (h : Upstream Φ B In k m) :
    ∀ t : DependencyDart Φ B, ¬ In t.tailRef → t.head = k →
      ∃ l : DependencyDart Φ B, DependencyWalk t l ∧ l.head = m := by
  induction h with
  | refl k => exact fun t _ ht => ⟨t, .single t, ht⟩
  | @step j k m hf _ ih =>
      intro t ht hh
      obtain ⟨p, q, ⟨v, w, hv, hw, hd⟩, hp⟩ := hf
      obtain ⟨u, hu₁, hu₂⟩ := DependencyDart.exists_of_linked hv hw hd
      obtain ⟨l, hl, hlm⟩ := ih u (by rw [hu₁]; exact hp) (congrArg Prod.fst hu₂)
      refine ⟨l, .cons ?_ ?_ hl, hlm⟩
      · exact (congrArg Prod.fst hu₁).trans hh.symm
      · intro hrev
        have e := ((DependencyDart.reverses_iff).mp hrev).1
        have hi := in_head horient t ht
        rw [← e, hu₁] at hi
        exact hp hi

/-- **The orientation has no directed cycle**: a star upstream of a star it feeds would close a
non-backtracking walk. -/
theorem not_feeds_upstream (hac : DependencyAcyclic Φ B)
    (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b)) {j k : Nat}
    (hf : Feeds Φ B In j k) (hu : Upstream Φ B In k j) : False := by
  obtain ⟨p, q, ⟨v, w, hv, hw, hd⟩, hp⟩ := hf
  obtain ⟨t, ht₁, ht₂⟩ := DependencyDart.exists_of_linked hv hw hd
  obtain ⟨l, hl, hlj⟩ := upstream_walk horient hu t (by rw [ht₁]; exact hp)
    (congrArg Prod.fst ht₂)
  exact hac t l hl (hlj.trans (congrArg Prod.fst ht₁).symm)

/-- **A strict count**: if `p` implies `q` on `l`, and some member of `l` has `q` but not `p`,
fewer members have `p`. -/
theorem countP_lt {l : List Nat} {p q : Nat → Bool} (hpq : ∀ x ∈ l, p x = true → q x = true)
    {y : Nat} (hy : y ∈ l) (hq : q y = true) (hp : p y = false) : l.countP p < l.countP q := by
  induction l with
  | nil => cases hy
  | cons a l ih =>
      have hle : l.countP p ≤ l.countP q :=
        List.countP_mono_left fun x hx => hpq x (List.mem_cons_of_mem _ hx)
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp hy with rfl | hy
      · rw [hp, hq]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · have hlt := ih (fun x hx => hpq x (List.mem_cons_of_mem _ hx)) hy
        have ha := hpq a List.mem_cons_self
        cases hpa : p a <;> cases hqa : q a
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [Bool.false_eq_true, ↓reduceIte]; omega
        · exact absurd (ha hpa) (by simp [hqa])
        · simp only [↓reduceIte]; omega

open Classical in
/-- **The potential of a star**: the number of stars below `N` upstream of it. -/
noncomputable def pot (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (In : Nat × Nat → Prop)
    (N : Nat) (k : Nat) : Nat :=
  (List.range N).countP fun j => decide (Upstream Φ B In j k)

/-- **The potential increases along every link**, from its output star to its input star. -/
theorem pot_lt {N : Nat} (hN : Φ.SupportBelow N) (hac : DependencyAcyclic Φ B)
    (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b)) {j k : Nat}
    (hf : Feeds Φ B In j k) : pot Φ B In N j < pot Φ B In N k := by
  classical
  have hk : k < N := by
    obtain ⟨-, q, ⟨-, w, -, hw, -⟩, -⟩ := hf
    exact hN k (RawConstellation.isSome_of_rayRef hw)
  unfold pot
  refine countP_lt (fun i _ hi => ?_) (List.mem_range.mpr hk) (decide_eq_true (.refl k)) ?_
  · exact decide_eq_true ((of_decide_eq_true hi).snoc hf)
  · exact decide_eq_false fun h => not_feeds_upstream hac horient hf h

/-- **The partner of a reference**, if it has one. -/
noncomputable def partner (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (a : Nat × Nat) :
    Nat × Nat :=
  Classical.epsilon fun b => Φ.LinkedRefs B a b

/-- **The ray at a reference**, or a variable. -/
def rayAt (Φ : RawConstellation σ) (a : Nat × Nat) : Term σ := (Φ.rayRef a.1 a.2).getD (.var 0)

theorem rayAt_eq {a : Nat × Nat} {x : Term σ} (h : Φ.rayRef a.1 a.2 = some x) : rayAt Φ a = x := by
  unfold rayAt
  rw [h]
  rfl

theorem partner_spec {a : Nat × Nat} (h : HasPartner Φ B a) : Φ.LinkedRefs B a (partner Φ B a) :=
  Classical.epsilon_spec h

/-- **What freedom asks of a star's substitution `θ`** against the values `f` its inputs receive:
`θ` sends each linked input ray to its value, and each linked output ray to an admissible value.
Values are those of the rays' underlying terms, as in `ProbeV0Obj.LinksSolvedByS`. -/
def Solves (Φ : RawConstellation σ) (B : Bool → Nat → Prop) (In : Nat × Nat → Prop)
    (Adm : Nat × Nat → Term σ → Prop) (k : Nat) (f : Nat → Term σ) (θ : Nat → Term σ) : Prop :=
  (∀ q x, Φ.rayRef k q = some x → In (k, q) → HasPartner Φ B (k, q) →
      Term.subst θ (Term.underlying x) = f q) ∧
    (∀ p x, Φ.rayRef k p = some x → ¬ In (k, p) → HasPartner Φ B (k, p) →
      Adm (k, p) (Term.subst θ (Term.underlying x)))

instance (σ : Signature) : Nonempty (Nat → Term σ) := ⟨fun _ => .var 0⟩

/-- **Oriented solving** (Law S). On a constellation with bounded support, at most one partner
for each ray and an acyclic dependency graph, mark inputs so that every link joins an input to an
output. If an admissible value at an output is admissible at the input it is linked to, and every
star is free (any admissible values at its linked inputs are matched by one substitution, which
gives admissible values at its linked outputs), then one substitution per star solves every link:
`ProbeV0Obj.LinksSolvedByS Φ B κ`, written out. -/
theorem solve_oriented {N : Nat} (hN : Φ.SupportBelow N) (hone : Φ.AtMostOnePartner B)
    (hac : DependencyAcyclic Φ B) (In : Nat × Nat → Prop) (Adm : Nat × Nat → Term σ → Prop)
    (horient : ∀ a b, Φ.LinkedRefs B a b → (In a ↔ ¬ In b))
    (htrans : ∀ a b, Φ.LinkedRefs B a b → ¬ In a → ∀ t, Adm a t → Adm b t)
    (hfree : ∀ k, (Φ k).isSome → ∀ f : Nat → Term σ,
      (∀ q, In (k, q) → HasPartner Φ B (k, q) → Adm (k, q) (f q)) →
        ∃ θ, Solves Φ B In Adm k f θ) :
    ∃ κ : Nat → Nat → Term σ, ∀ {i j : Nat} (s : IndexedRay Φ i) (s' : IndexedRay Φ j),
      Dual B s.value s'.value →
        Term.subst (κ i) (Term.underlying s.value) = Term.subst (κ j) (Term.underlying s'.value) := by
  let P : Nat → Nat := pot Φ B In N
  have hwf : WellFounded (InvImage (· < ·) P) := InvImage.wf P Nat.lt_wfRel.wf
  -- the values the inputs of `k` receive, under the substitutions of stars of lower potential
  let recv : ∀ k : Nat, (∀ j : Nat, P j < P k → Nat → Term σ) → Nat → Term σ := fun k rec q =>
    if h : P (partner Φ B (k, q)).1 < P k then
      Term.subst (rec _ h) (Term.underlying (rayAt Φ (partner Φ B (k, q))))
    else .var 0
  let F : ∀ k : Nat, (∀ j : Nat, InvImage (· < ·) P j k → Nat → Term σ) → Nat → Term σ :=
    fun k rec => Classical.epsilon fun θ => Solves Φ B In Adm k (recv k rec) θ
  let κ : Nat → Nat → Term σ := hwf.fix F
  have hκ : ∀ k, κ k = Classical.epsilon fun θ =>
      Solves Φ B In Adm k (recv k fun j _ => κ j) θ := fun k => hwf.fix_eq F k
  -- the received value at an input with a partner of lower potential
  have hrecv : ∀ {k q : Nat}, In (k, q) → HasPartner Φ B (k, q) →
      P (partner Φ B (k, q)).1 < P k ∧
        recv k (fun j _ => κ j) q = Term.subst (κ (partner Φ B (k, q)).1)
          (Term.underlying (rayAt Φ (partner Φ B (k, q)))) := by
    intro k q hi hp
    have hl := partner_spec hp
    have ho : ¬ In (partner Φ B (k, q)) := (horient _ _ hl).mp hi
    have hlt : P (partner Φ B (k, q)).1 < P k :=
      pot_lt hN hac horient ⟨_, q, linkedRefs_symm hl, ho⟩
    exact ⟨hlt, dite_eq_left hlt⟩
  -- every star is solved against the values it receives, by induction on the potential
  have main : ∀ k, (Φ k).isSome → Solves Φ B In Adm k (recv k fun j _ => κ j) (κ k) := by
    intro k
    refine hwf.induction (C := fun k => (Φ k).isSome → Solves Φ B In Adm k
      (recv k fun j _ => κ j) (κ k)) k ?_
    intro k ih hk
    have pre : ∀ q, In (k, q) → HasPartner Φ B (k, q) →
        Adm (k, q) (recv k (fun j _ => κ j) q) := by
      intro q hi hp
      obtain ⟨hlt, e⟩ := hrecv hi hp
      rw [e]
      have hl := partner_spec hp
      obtain ⟨v, w, hv, hw, hd⟩ := hl
      have ho : ¬ In (partner Φ B (k, q)) := (horient _ _ ⟨v, w, hv, hw, hd⟩).mp hi
      have hs := ih _ hlt (RawConstellation.isSome_of_rayRef hw)
      rw [rayAt_eq hw]
      exact htrans _ _ (linkedRefs_symm ⟨v, w, hv, hw, hd⟩) ho _
        (hs.2 _ w hw ho ⟨(k, q), w, v, hw, hv, hd.symm⟩)
    rw [hκ k]
    exact Classical.epsilon_spec (hfree k hk _ pre)
  -- every link is solved at its input
  refine ⟨κ, fun {i j} s s' hd => ?_⟩
  have hl : Φ.LinkedRefs B (i, s.index.val) (j, s'.index.val) :=
    ⟨_, _, s.rayRef_eq, s'.rayRef_eq, hd⟩
  have uniq := RawConstellation.atMostOnePartner_iff_linked.mp hone
  -- the value at an input is its partner's
  have atIn : ∀ {a b : Nat × Nat} {x y : Term σ}, Φ.rayRef a.1 a.2 = some x →
      Φ.rayRef b.1 b.2 = some y → Φ.LinkedRefs B a b → In b →
        Term.subst (κ a.1) (Term.underlying x) = Term.subst (κ b.1) (Term.underlying y) := by
    intro a b x y hx hy hab hb
    have hp : HasPartner Φ B b := ⟨a, linkedRefs_symm hab⟩
    have e : partner Φ B b = a := uniq _ _ _ (partner_spec hp) (linkedRefs_symm hab)
    have hs := (main b.1 (RawConstellation.isSome_of_rayRef hy)).1 b.2 y hy hb hp
    obtain ⟨-, er⟩ := hrecv hb hp
    rw [hs, er, e, rayAt_eq hx]
  by_cases hin : In (j, s'.index.val)
  · exact atIn s.rayRef_eq s'.rayRef_eq hl hin
  · have hia : In (i, s.index.val) := (horient _ _ hl).mpr hin
    exact (atIn s'.rayRef_eq s.rayRef_eq (linkedRefs_symm hl) hia).symm

end Solving

end TranscendentalSyntax.MLL.ProbeOrientedSolving
