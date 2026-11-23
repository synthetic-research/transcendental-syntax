import TranscendentalSyntax.BehaviourConnectives
import TranscendentalSyntax.LocatedSwitchingConnectivity

/-!
# Shared variables (ES2022 Def 3.15) in two readings that bracket the printed text

ES2022 Def 3.15 (p. 28) writes `X^i_j` for a variable, "where `i` is an index of star and `j` an
index of ray within that star", and `acc^A_{Φ_ω}(X^i_j, Φ)`, for a constellation `Φ ⊆ Φ_ω` and a
set of colours `A ⊆ C`, "when there is an edge path `e₁, …, eₙ` in `𝔇[Φ_ω; A]` from some
`ϕ ∈ Φ` to `Φ_ω[i]` such that `ℓ(eₙ) = r ⋈ r′` with `r′ ∈ Φ_ω[i]` and `X ∈ vars(r′)`". The
variables shared by `Φ₁` and `Φ₂` form the set `Φ₁ ⋒_A Φ₂`: `X^i_j` is in it when
`acc^A_{Φ₁⊎Φ₂}(X^i_j, Φ₁)` and `acc^A_{Φ₁⊎Φ₂}(X^i_j, Φ₂)`. Def 5.14 (p. 49) calls behaviours
`A` and `B` disjoint, for a set of colours `C′ ⊆ C`, when `Φ_A ⋒_{C′} Φ_B = ∅` for all
`Φ_A ∈ A` and `Φ_B ∈ B`.

**What the printed text leaves open.**
- *Repeated stars*: whether an edge path may visit a star twice. Def 3.15 does not define edge
  paths; the paths of Appendix B (Def B.5, p. 66) are alternating sequences of vertices and edges,
  with no condition that the vertices differ.
- *The ray*: whether `r′`, the ray on which the last edge lands, is the ray `j` of `X^i_j`, or
  any ray of `Φ_ω[i]` among whose variables `X` is.
- *A star's own variables*: whether `Φ` accesses the variables of its own stars with no edge
  (`n = 0`, when there is no `eₙ`). The remark after Def 5.14 calls a variable of `Φ₂` "still
  accessible from `Φ₂`".

**Two readings, neither claimed to be the published definition.** The library formalises
Def 3.15 in two readings that bracket the printed text.
- *The strictest* (`AccStrict`, `SharedStrict`) takes each choice in the most restrictive way: a
  nonempty edge path (`EdgePath`) through pairwise distinct stars, from a star of the side, whose
  last edge lands on the variable's own ray.
- *The weakest* (`SharedWeak`) takes each in the most permissive way, and drops one condition the
  text does state: a variable of any ray of a star that a star of each side reaches through links
  (`RawConstellation.LinkReach`), its own side by the empty path, whatever ray of that star the
  last link lands on, even one without the variable.

Strict sharing is weak sharing (`SharedStrict.weak`). By hand, and not formalised, every reading
of the three choices lies between the two: a variable shared in the strictest reading is shared in
every reading, and one not shared in the weakest is shared in none. Both readings grow with the
colours (`SharedStrict.mono`, `SharedWeak.mono`, through `EdgePath.mono` and
`RawConstellation.LinkReach.monoSelection`), so Def 5.14 read for every `C′` amounts to Def 5.14
for all colours. The stars of `Φ₁` are the even ones of #174's union `Φ₁ ⊎ Φ₂`
(`RawConstellation.disjointUnion`), and those of `Φ₂` the odd ones.

**Def 5.14 for a reading** (`PreBehaviour.VariableDisjoint share S A B`): no member of `A` shares
a variable with a member of `B` in the reading `share`, for the colours `S` (Def 5.14's `C′`).
Disjointness in the weakest reading gives it in the strictest
(`PreBehaviour.VariableDisjoint.strict`).

**The bridge: the library's disjointness implies both.** `PreBehaviour.Disjoint`
(`BehaviourConnectives`), no link across members of `A` and `B`, gives Def 5.14 in the weakest
reading (`PreBehaviour.Disjoint.variableDisjoint_weak`), hence in the strictest
(`PreBehaviour.Disjoint.variableDisjoint_strict`). With no link across, a link of `Φ₁ ⊎ Φ₂` joins
two stars of one side (`RawConstellation.NoLinkAcross.linked_parity`), so a star reaches only
stars of its own side (`RawConstellation.NoLinkAcross.reach_parity`), and no star is reached from
both (`RawConstellation.NoLinkAcross.not_sharedWeak`). The converse fails: `[+c]` and `[−c]` are
linked across but have no variable, so they share none, even in the weakest reading
(`SharedVariablesExamples.bridge_no_converse`, in `Calibration`). So `PreBehaviour.Disjoint`'s
docstring, which calls it strictly stronger than the printed condition, is proved for both
readings: stronger by the bridge, strictly by the calibration.

**No colour** (`not_sharedWeak_none`). With the empty selection nothing is shared, even in the
weakest reading. So Def 5.14 read with `C′ = ∅` holds of every pair, and a reading of `C′` as
existentially quantified would make it vacuous.

**Role.** Public theory (P): the source's notion as the library reads it, in two readings, each
labelled, for later results to cite. Their calibration, against each other and against
`PreBehaviour.Disjoint`, is a source calibration (C), `SharedVariablesExamples` in `Calibration`.

**Scope.** Def 3.15 for two constellations, on the library's raw constellations, rays referenced
by star and position (`RawConstellation.rayRef`) and duality (`Dual`, ES2022 Def 2.11). Only
whether `Φ₁ ⋒_S Φ₂` is empty is defined, not the set; its `n`-ary form and Prop 3.16 (its
commutativity and associativity) are not treated. Not ES2022 as printed: two readings, each
labelled as such.

**From the research probe.** The statements are those of the research probe
`Probe/V0ColourSelection.lean` (branch `research/c3-v0-completeness`, the section "Def 3.15, in
its strictest and its weakest reading", #58 C3), unchanged up to names; the probe stays unchanged.
Renamed: the probe's `Edge`, which would collide with `MLL.Edge`, is `EdgeRef`; `Disjoint315` is
`PreBehaviour.VariableDisjoint`; `reach_mono`, monotonicity in the selection, is
`RawConstellation.LinkReach.monoSelection`; and `linked_parity`, `reach_parity` and
`not_sharedWeak` are under `RawConstellation.NoLinkAcross`. Changes from the research proofs:
`RawConstellation.NoLinkAcross.linked_parity` is derived from the library's
`RawConstellation.NoLinkAcross.parity`, for the dependency edge that the link gives, instead of
the probe's case analysis on the parities; and the probe's empty selection `noSel` is the
library's `fun _ _ => False`, which it unfolds to, so its `hasSel_none` is the library's
`not_hasSelectedColour_none`. The bridge is new.
-/

namespace TranscendentalSyntax.SourceStellar

variable {σ : Signature}

/-! ## Edge paths -/

section Paths

/-- **An edge of `𝔇[Ψ; S]`, by the references of its rays** (ES2022 Def 2.14): two rays, each a
(star, position), as `RawConstellation.LinkedRefs` takes them, read as an edge from the ray `e.1`
to the ray `e.2` when they are linked. Def 2.14's edge `{i, i′}` with the label `(j, j′)` is
`((i, j), (i′, j′))`. -/
abbrev EdgeRef := (Nat × Nat) × (Nat × Nat)

/-- **An edge path of `𝔇[Ψ; S]` from the star `s`**, Def 3.15's `e₁, …, eₙ`: each edge links its
two rays and leaves the star the previous edge entered. Here a path may be empty and may visit a
star twice; the strictest reading of `acc` (`AccStrict`) asks for a nonempty path through
distinct stars. -/
def EdgePath (Ψ : RawConstellation σ) (S : Bool → Nat → Prop) : Nat → List EdgeRef → Prop
  | _, [] => True
  | s, e :: es => e.1.1 = s ∧ Ψ.LinkedRefs S e.1 e.2 ∧ EdgePath Ψ S e.2.1 es

/-- The stars a path visits, its start first. -/
def pathStars (s : Nat) (es : List EdgeRef) : List Nat := s :: es.map fun e => e.2.1

end Paths

/-! ## The two readings -/

section Readings

/-- **`acc`, strictest reading** (ES2022 Def 3.15's `acc^S_Ψ(X^i_j, Φ)`, the stars of `Φ` being
those on `side`): a nonempty edge path through pairwise distinct stars, from a star on `side`,
whose last edge lands on the ray `e` itself. The printed text leaves open whether a path may
visit a star twice, whether its last edge must land on the ray `j` of `X^i_j`, and whether `Φ`
accesses the variables of its own stars with no edge; this reading asks for distinct stars, the
ray `j` itself and at least one edge. A reading, not the published definition. -/
def AccStrict (Ψ : RawConstellation σ) (S : Bool → Nat → Prop) (side : Nat → Prop)
    (e : Nat × Nat) : Prop :=
  ∃ s es, side s ∧ EdgePath Ψ S s es ∧ (es.getLast?).map Prod.snd = some e ∧
    (pathStars s es).Nodup

/-- **`X^i_j ∈ Φ₁ ⋒_S Φ₂`, strictest reading** (ES2022 Def 3.15): a variable `x` of the ray
`e = (i, j)` of `Φ₁ ⊎ Φ₂` that each side accesses in the strictest reading (`AccStrict`), the
stars of `Φ₁` being the even ones and those of `Φ₂` the odd ones. So `Φ₁ ⋒_S Φ₂` is not empty
in this reading. A variable shared in it is shared in the weakest reading (`SharedStrict.weak`),
and, by hand, in every reading of the three choices the printed text leaves open, which
`AccStrict` lists. A reading, not the published definition. -/
def SharedStrict (Φ₁ Φ₂ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∃ (e : Nat × Nat) (x : Nat) (r : Term σ), (Φ₁.disjointUnion Φ₂).rayRef e.1 e.2 = some r ∧
    r.HasVar x ∧ AccStrict (Φ₁.disjointUnion Φ₂) S (fun n => n % 2 = 0) e ∧
    AccStrict (Φ₁.disjointUnion Φ₂) S (fun n => n % 2 = 1) e

/-- **A shared variable, weakest reading** (ES2022 Def 3.15): a variable of a star that a star of
each side reaches, its own side by the empty path. Of what the printed text leaves open, this
reading lets a path visit a star twice, puts the variable on any ray of the star, and lets a side
access the variables of its own stars with no edge. It also drops a condition the text states:
the last link may land on any ray of the star, not only on one with the variable. So, by hand,
every reading implies it, and a variable not shared in it is shared in no reading. A reading, not
the published definition. -/
def SharedWeak (Φ₁ Φ₂ : RawConstellation σ) (S : Bool → Nat → Prop) : Prop :=
  ∃ (i x : Nat), (∃ p r, (Φ₁.disjointUnion Φ₂).rayRef i p = some r ∧ r.HasVar x) ∧
    (∃ o, o % 2 = 0 ∧ (Φ₁.disjointUnion Φ₂).LinkReach S o i) ∧
    (∃ o, o % 2 = 1 ∧ (Φ₁.disjointUnion Φ₂).LinkReach S o i)

/-- **ES2022 Def 5.14, for a reading `share` of Def 3.15 and the colours `S` (its `C′`)**: no
member of `A` shares a variable with a member of `B`. The printed Def 5.14 inherits the choices
that Def 3.15 leaves open; with the strictest and the weakest readings (`SharedStrict`,
`SharedWeak`) this brackets it, and neither instance is claimed to be it. The library's
`PreBehaviour.Disjoint` asks for no link across instead, and implies both
(`PreBehaviour.Disjoint.variableDisjoint_weak`, `PreBehaviour.Disjoint.variableDisjoint_strict`). -/
def PreBehaviour.VariableDisjoint
    (share : RawConstellation σ → RawConstellation σ → (Bool → Nat → Prop) → Prop)
    (S : Bool → Nat → Prop) (A B : PreBehaviour σ) : Prop :=
  ∀ Φ₁ Φ₂, A Φ₁ → B Φ₂ → ¬ share Φ₁ Φ₂ S

/-- A path reaches the star of its last ray. -/
theorem EdgePath.reach {Ψ : RawConstellation σ} {S : Bool → Nat → Prop} :
    ∀ {s : Nat} {es : List EdgeRef} {e : Nat × Nat}, EdgePath Ψ S s es →
      (es.getLast?).map Prod.snd = some e → Ψ.LinkReach S s e.1
  | _, [], _, _, h => by simp at h
  | s, d :: ds, e, ⟨hs, hl, hp⟩, h => by
      have step : Ψ.LinkReach S s d.2.1 := by
        obtain ⟨v, w, hv, hw, hd⟩ := hl
        rw [← hs]
        exact .single (RawConstellation.linked_of_rayRef hv hw hd)
      cases ds with
      | nil =>
          simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at h
          rw [← h]
          exact step
      | cons d' ds' =>
          rw [List.getLast?_cons_cons] at h
          exact step.trans (EdgePath.reach hp h)

/-- **Strict sharing is weak sharing.** -/
theorem SharedStrict.weak {Φ₁ Φ₂ : RawConstellation σ} {S : Bool → Nat → Prop}
    (h : SharedStrict Φ₁ Φ₂ S) : SharedWeak Φ₁ Φ₂ S := by
  obtain ⟨e, x, r, hr, hx, ⟨s, es, hs, hp, hl, -⟩, ⟨s', es', hs', hp', hl', -⟩⟩ := h
  exact ⟨e.1, x, ⟨e.2, r, hr, hx⟩, ⟨s, hs, hp.reach hl⟩, ⟨s', hs', hp'.reach hl'⟩⟩

/-- **So disjointness in the weakest reading gives it in the strictest.** -/
theorem PreBehaviour.VariableDisjoint.strict {S : Bool → Nat → Prop} {A B : PreBehaviour σ}
    (h : PreBehaviour.VariableDisjoint SharedWeak S A B) :
    PreBehaviour.VariableDisjoint SharedStrict S A B :=
  fun _ _ h₁ h₂ hs => h _ _ h₁ h₂ hs.weak

end Readings

/-! ## More colours, more sharing -/

section Colours

/-- **Reachability for a selection is reachability for any larger one**: every link stays a
link. -/
theorem RawConstellation.LinkReach.monoSelection {Ψ : RawConstellation σ}
    {S S' : Bool → Nat → Prop} (hS : ∀ p f, S p f → S' p f) {o i : Nat}
    (h : Ψ.LinkReach S o i) : Ψ.LinkReach S' o i := by
  induction h with
  | refl => exact .refl
  | tail _ hl ih =>
      obtain ⟨r, s, hd⟩ := hl
      exact .tail ih ⟨r, s, Dual.mono hS hd⟩

/-- **An edge path for a selection is one for any larger selection.** -/
theorem EdgePath.mono {Ψ : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → S' p f) : ∀ {s : Nat} {es : List EdgeRef}, EdgePath Ψ S s es →
      EdgePath Ψ S' s es
  | _, [], _ => trivial
  | _, _ :: _, ⟨hs, ⟨v, w, hv, hw, hd⟩, hp⟩ => ⟨hs, ⟨v, w, hv, hw, Dual.mono hS hd⟩, hp.mono hS⟩

/-- **Sharing grows with the colours** (strictest reading). So Def 5.14 read for every `C′`
amounts to Def 5.14 for all colours. -/
theorem SharedStrict.mono {Φ₁ Φ₂ : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → S' p f) (h : SharedStrict Φ₁ Φ₂ S) : SharedStrict Φ₁ Φ₂ S' := by
  obtain ⟨e, x, r, hr, hx, ⟨s, es, hs, hp, hl, hn⟩, ⟨s', es', hs', hp', hl', hn'⟩⟩ := h
  exact ⟨e, x, r, hr, hx, ⟨s, es, hs, hp.mono hS, hl, hn⟩, ⟨s', es', hs', hp'.mono hS, hl', hn'⟩⟩

/-- **Sharing grows with the colours** (weakest reading). -/
theorem SharedWeak.mono {Φ₁ Φ₂ : RawConstellation σ} {S S' : Bool → Nat → Prop}
    (hS : ∀ p f, S p f → S' p f) (h : SharedWeak Φ₁ Φ₂ S) : SharedWeak Φ₁ Φ₂ S' := by
  obtain ⟨i, x, hx, ⟨o, ho, hr⟩, ⟨o', ho', hr'⟩⟩ := h
  exact ⟨i, x, hx, ⟨o, ho, RawConstellation.LinkReach.monoSelection hS hr⟩,
    ⟨o', ho', RawConstellation.LinkReach.monoSelection hS hr'⟩⟩

end Colours

/-! ## No link across, no shared variable: the bridge -/

section Bridge

/-- **A link of a union with no link across stays on one side**: it is a dependency edge of the
union, whose ends have one parity (`RawConstellation.NoLinkAcross.parity`). -/
theorem RawConstellation.NoLinkAcross.linked_parity {Φ₁ Φ₂ : RawConstellation σ}
    {S : Bool → Nat → Prop} (h : Φ₁.NoLinkAcross Φ₂ S) {j k : Nat}
    (hl : (Φ₁.disjointUnion Φ₂).Linked S j k) : j % 2 = k % 2 := by
  obtain ⟨r, s, hd⟩ := hl
  exact h.parity ⟨j, k, r, s, hd⟩

/-- **So does reachability.** -/
theorem RawConstellation.NoLinkAcross.reach_parity {Φ₁ Φ₂ : RawConstellation σ}
    {S : Bool → Nat → Prop} (h : Φ₁.NoLinkAcross Φ₂ S) {o i : Nat}
    (hr : (Φ₁.disjointUnion Φ₂).LinkReach S o i) : o % 2 = i % 2 := by
  induction hr with
  | refl => rfl
  | tail _ hl ih => exact ih.trans (RawConstellation.NoLinkAcross.linked_parity h hl)

/-- **No link across, no shared variable, even in the weakest reading.** -/
theorem RawConstellation.NoLinkAcross.not_sharedWeak {Φ₁ Φ₂ : RawConstellation σ}
    {S : Bool → Nat → Prop} (h : Φ₁.NoLinkAcross Φ₂ S) : ¬ SharedWeak Φ₁ Φ₂ S := by
  rintro ⟨i, x, -, ⟨o, ho, hr⟩, ⟨o', ho', hr'⟩⟩
  have h1 := RawConstellation.NoLinkAcross.reach_parity h hr
  have h2 := RawConstellation.NoLinkAcross.reach_parity h hr'
  omega

/-- **The bridge to the library's disjointness**: disjoint pre-behaviours in the library's sense
(`PreBehaviour.Disjoint`, no link across their members) are disjoint in the sense of ES2022
Def 5.14 with Def 3.15's weakest reading, so, by hand, with every reading. The converse fails
(`SharedVariablesExamples.bridge_no_converse`, in `Calibration`). -/
theorem PreBehaviour.Disjoint.variableDisjoint_weak {S : Bool → Nat → Prop}
    {A B : PreBehaviour σ} (h : PreBehaviour.Disjoint S A B) :
    PreBehaviour.VariableDisjoint SharedWeak S A B :=
  fun Φ₁ Φ₂ h₁ h₂ => RawConstellation.NoLinkAcross.not_sharedWeak (h Φ₁ Φ₂ h₁ h₂)

/-- **The bridge, in the strictest reading.** -/
theorem PreBehaviour.Disjoint.variableDisjoint_strict {S : Bool → Nat → Prop}
    {A B : PreBehaviour σ} (h : PreBehaviour.Disjoint S A B) :
    PreBehaviour.VariableDisjoint SharedStrict S A B :=
  h.variableDisjoint_weak.strict

/-- **Read with `C′ = ∅`, Def 5.14 holds of every pair**: with the empty selection nothing is
shared, even in the weakest reading. So a reading of `C′` as existentially quantified would make
Def 5.14 vacuous. -/
theorem not_sharedWeak_none (Φ₁ Φ₂ : RawConstellation σ) :
    ¬ SharedWeak Φ₁ Φ₂ fun _ _ => False :=
  RawConstellation.NoLinkAcross.not_sharedWeak fun _ _ =>
    ⟨fun h => not_hasSelectedColour_none h.1, fun h => not_hasSelectedColour_none h.1⟩

end Bridge

end TranscendentalSyntax.SourceStellar
