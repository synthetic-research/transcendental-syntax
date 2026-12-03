import Experiments.CaseTyped.PairingContexts
import Experiments.CaseTyped.ArrowCategory

/-!
# R_c⁺: contexts with pairing, proofs

(Header to be completed with the module's last proof.)
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

namespace PairingContexts

/-! ## Joint patterns as windows -/

section JointWindows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {A B : CaseSort genSignature.Base} {F F' : RawConstellation signature}
  {Γ : SortCtx genSignature} {W : Term signature}

/-- **The window of a joint pattern** (support; ledger S0.sequent): the pairs `(x, z)` of closed
terms such that `pair(x, z)` is a closed instance of `W` under `Γ`. With it the invariant's three
definitions are #526's for a window that is any predicate on pairs (`StarHits`, `HitOnce`,
`HitTwice`), by definition. -/
def jointWindow (Γ : SortCtx genSignature) (W : Term signature) :
    Term signature → Term signature → Prop :=
  fun x z => InstanceSet genSignature Γ W (pairTerm x z)

/-- **A star hits a joint pattern iff it has a pair inside its window** (support; ledger
S0.sequent), by definition. -/
theorem starHits_jointWindow_iff {k : Nat} :
    StarHits κ a b F (jointWindow Γ W) k ↔ StarHitsJointWindow κ a b F Γ W k :=
  Iff.rfl

/-- **Some star hits a joint pattern iff some star has a pair inside its window** (support; ledger
S0.sequent), by definition. -/
theorem hitOnce_jointWindow_iff :
    HitOnce κ a b F (jointWindow Γ W) ↔ JointWindowHit κ a b F Γ W :=
  Iff.rfl

/-- **Two distinct stars hit a joint pattern iff two have a pair inside its window** (support;
ledger S0.sequent), by definition. -/
theorem hitTwice_jointWindow_iff :
    HitTwice κ a b F (jointWindow Γ W) ↔ JointWindowHitTwice κ a b F Γ W :=
  Iff.rfl

/-- **The invariant, as hitting alike the window of every joint pattern** (support; ledger
S0.sequent): `SameJointHitting` unfolded through `jointWindow`, by definition. So #526's counting
step, which is for any window, applies to it. -/
theorem sameJointHitting_iff_sameHitsAt :
    SameJointHitting κ a b F F' ↔
      ∀ (A B : CaseSort genSignature.Base), κ a = some A → κ b = some B →
        ∀ (Γ : SortCtx genSignature) (W : Term signature), InT genSignature Γ (.prod A B) W →
          SameHitsAt κ a b F F' (jointWindow Γ W) :=
  Iff.rfl

/-- **The instances of a pair of patterns that are pairs** (support; ledger S0.pres): `pair(x, z)`
is a closed instance of `pair(P, Q)` under `Γ` exactly when one closed sorted substitution sends
`P` to `x` and `Q` to `z`. The two components share the substitution: that is what a joint
pattern adds to a rectangle. -/
theorem instanceSet_pair_iff {P Q x z : Term signature} :
    InstanceSet genSignature Γ (pairTerm P Q) (pairTerm x z) ↔
      ∃ σ, ClosedSorted genSignature Γ σ ∧ Term.subst σ P = x ∧ Term.subst σ Q = z := by
  constructor
  · rintro ⟨σ, hσ, h⟩
    rw [subst_pairTerm] at h
    obtain ⟨h₁, h₂⟩ := pairTerm_inj h
    exact ⟨σ, hσ, h₁, h₂⟩
  · rintro ⟨σ, hσ, rfl, rfl⟩
    exact ⟨σ, hσ, subst_pairTerm σ P Q⟩

/-- **The pair of two values is a value of the product** (support; ledger S0.pres), and
conversely: `isValue_pair_inv`, as an equivalence. -/
theorem isValue_pairTerm_iff {x z : Term signature} :
    IsValue genSignature (.prod A B) (pairTerm x z) ↔
      IsValue genSignature A x ∧ IsValue genSignature B z :=
  ⟨isValue_pair_inv, fun h => .pair h.1 h.2⟩

/-- **A pair inside a joint pattern is a pair of values** (support; ledger S0.pres): an instance
of a term of `T_{A × B}` is a value of `A × B` (`isValue_of_instanceSet`). -/
theorem isValue_of_jointWindow (hW : InT genSignature Γ (.prod A B) W) {x z : Term signature}
    (h : jointWindow Γ W x z) : IsValue genSignature A x ∧ IsValue genSignature B z :=
  isValue_pair_inv (isValue_of_instanceSet hW h)

/-- **A rectangle of two typed patterns is a joint pattern** (support; ledger S0.pres; the brief
of this step: "A rectangle is a W = pair(P, Q) whose two components share no variable"): for `P`
of `T_A` under `ΓP` and `Q` of `T_B` under `ΓQ`, there is a typed pattern of `T_{A × B}` whose
window is the product of the two instance sets. The variables of `P` are renamed to the even
numbers and those of `Q` to the odd ones, under the context that sorts `2n` as `ΓP` sorts `n` and
`2n + 1` as `ΓQ` sorts `n`; a closed sorted substitution for it is a pair of one for `ΓP` and one
for `ΓQ`. No choice. -/
theorem exists_jointPattern_of_rectangle {ΓP ΓQ : SortCtx genSignature} {P Q : Term signature}
    (hP : InT genSignature ΓP A P) (hQ : InT genSignature ΓQ B Q) :
    ∃ (Γ : SortCtx genSignature) (W : Term signature), InT genSignature Γ (.prod A B) W ∧
      ∀ x z, jointWindow Γ W x z ↔
        InstanceSet genSignature ΓP P x ∧ InstanceSet genSignature ΓQ Q z := by
  have hev : ∀ n : Nat, (2 * n) % 2 = 0 ∧ (2 * n) / 2 = n := fun n => ⟨by omega, by omega⟩
  have hod : ∀ n : Nat, (2 * n + 1) % 2 ≠ 0 ∧ (2 * n + 1) / 2 = n := fun n =>
    ⟨by omega, by omega⟩
  have hΓ0 : ∀ n, (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2) : SortCtx genSignature)
      (2 * n) = ΓP n := fun n => by
    show (if (2 * n) % 2 = 0 then ΓP ((2 * n) / 2) else ΓQ ((2 * n) / 2)) = ΓP n
    rw [ite_eq_left (hev n).1, (hev n).2]
  have hΓ1 : ∀ n, (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2) : SortCtx genSignature)
      (2 * n + 1) = ΓQ n := fun n => by
    show (if (2 * n + 1) % 2 = 0 then ΓP ((2 * n + 1) / 2) else ΓQ ((2 * n + 1) / 2)) = ΓQ n
    rw [ite_eq_right (hod n).1, (hod n).2]
  have hP' : InT genSignature (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2)) A
      (Term.subst (fun n => .var (2 * n)) P) :=
    InTWith.subst hP fun n s hn => .var ⟨(hΓ0 n).trans hn.1, hn.2⟩
  have hQ' : InT genSignature (fun m => if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2)) B
      (Term.subst (fun n => .var (2 * n + 1)) Q) :=
    InTWith.subst hQ fun n s hn => .var ⟨(hΓ1 n).trans hn.1, hn.2⟩
  refine ⟨_, _, .pair hP' hQ', fun x z => ?_⟩
  show InstanceSet genSignature _ (pairTerm _ _) (pairTerm x z) ↔ _
  rw [instanceSet_pair_iff]
  constructor
  · rintro ⟨σ, hσ, rfl, rfl⟩
    refine ⟨⟨fun n => σ (2 * n), fun n s hn => hσ (2 * n) s ((hΓ0 n).trans hn), ?_⟩,
      ⟨fun n => σ (2 * n + 1), fun n s hn => hσ (2 * n + 1) s ((hΓ1 n).trans hn), ?_⟩⟩
    · rw [SourceDualDescent.subst_subst]
      rfl
    · rw [SourceDualDescent.subst_subst]
      rfl
  · rintro ⟨⟨θ, hθ, rfl⟩, ⟨θ', hθ', rfl⟩⟩
    refine ⟨fun m => if m % 2 = 0 then θ (m / 2) else θ' (m / 2), fun m s hm => ?_, ?_, ?_⟩
    · have hm' : (if m % 2 = 0 then ΓP (m / 2) else ΓQ (m / 2)) = some s := hm
      show IsValue genSignature s (if m % 2 = 0 then θ (m / 2) else θ' (m / 2))
      by_cases h0 : m % 2 = 0
      · rw [ite_eq_left h0] at hm' ⊢
        exact hθ _ s hm'
      · rw [ite_eq_right h0] at hm' ⊢
        exact hθ' _ s hm'
    · rw [SourceDualDescent.subst_subst]
      refine Term.subst_congr_hasVar _ _ fun n _ => ?_
      show (if (2 * n) % 2 = 0 then θ ((2 * n) / 2) else θ' ((2 * n) / 2)) = θ n
      rw [ite_eq_left (hev n).1, (hev n).2]
    · rw [SourceDualDescent.subst_subst]
      refine Term.subst_congr_hasVar _ _ fun n _ => ?_
      show (if (2 * n + 1) % 2 = 0 then θ ((2 * n + 1) / 2) else θ' ((2 * n + 1) / 2)) = θ' n
      rw [ite_eq_right (hod n).1, (hod n).2]

/-- **The context of the generic pair** (support; ledger S0.sorts): the variable `0` at `A` and
the variable `1` at `B`. -/
def genericPairCtx (A B : CaseSort genSignature.Base) : SortCtx genSignature :=
  fun n => if n = 0 then some A else if n = 1 then some B else none

/-- **The generic pair's two variables are typed** (support; ledger S0.sorts). -/
theorem inT_genericPair (A B : CaseSort genSignature.Base) :
    InT genSignature (genericPairCtx A B) A (.var 0) ∧
      InT genSignature (genericPairCtx A B) B (.var 1) :=
  ⟨.var ⟨rfl, sortInhabited_gen A⟩, .var ⟨rfl, sortInhabited_gen B⟩⟩

/-- **The window of the generic pair holds every pair of values** (support; ledger S0.pres). -/
theorem jointWindow_genericPair_iff (x z : Term signature) :
    jointWindow (genericPairCtx A B) (pairTerm (.var 0) (.var 1)) x z ↔
      IsValue genSignature A x ∧ IsValue genSignature B z := by
  refine ⟨isValue_of_jointWindow (.pair (inT_genericPair A B).1 (inT_genericPair A B).2),
    fun ⟨hx, hz⟩ => instanceSet_pair_iff.mpr
      ⟨fun n => if n = 0 then x else if n = 1 then z else .var n, fun n s hn => ?_, rfl, rfl⟩⟩
  have hn' : (if n = 0 then some A else if n = 1 then some B else none) = some s := hn
  show IsValue genSignature s (if n = 0 then x else if n = 1 then z else .var n)
  by_cases h0 : n = 0
  · rw [ite_eq_left h0] at hn' ⊢
    cases hn'
    exact hx
  · rw [ite_eq_right h0] at hn' ⊢
    by_cases h1 : n = 1
    · rw [ite_eq_left h1] at hn' ⊢
      cases hn'
      exact hz
    · rw [ite_eq_right h1] at hn'
      cases hn'

/-- **Every joint pattern has the window of a pair of two patterns under one context** (support;
ledger S0.pres): a term of `T_{A × B}` is a pair `pair(P, Q)` of a term of `T_A` and one of `T_B`
under its own context, or a variable of sort `A × B`, whose window, every pair of values, is the
generic pair's. So a statement about the patterns `pair(P, Q)` is one about every joint pattern,
up to their windows. No choice. -/
theorem exists_pair_of_jointPattern (hW : InT genSignature Γ (.prod A B) W) :
    ∃ (Γ' : SortCtx genSignature) (P Q : Term signature), InT genSignature Γ' A P ∧
      InT genSignature Γ' B Q ∧ ∀ x z, jointWindow Γ W x z ↔ jointWindow Γ' (pairTerm P Q) x z := by
  have hW' := hW
  unfold InT at hW'
  cases hW' with
  | @var v _ hv =>
      refine ⟨genericPairCtx A B, .var 0, .var 1, (inT_genericPair A B).1, (inT_genericPair A B).2,
        fun x z => ?_⟩
      rw [jointWindow_genericPair_iff]
      refine ⟨isValue_of_jointWindow hW, fun ⟨hx, hz⟩ => ?_⟩
      refine ⟨fun n => if n = v then pairTerm x z else
        match Γ n with
        | some τ => genValue τ
        | none => .var n, fun n s hn => ?_, ite_eq_left rfl⟩
      show IsValue genSignature s (if n = v then pairTerm x z else
        match Γ n with
        | some τ => genValue τ
        | none => .var n)
      by_cases hnv : n = v
      · rw [ite_eq_left hnv]
        rw [hnv, hv.1] at hn
        cases hn
        exact .pair hx hz
      · rw [ite_eq_right hnv, hn]
        exact isValue_genValue s
  | @pair _ _ P Q hP hQ => exact ⟨Γ, P, Q, hP, hQ, fun _ _ => Iff.rfl⟩

end JointWindows

/-! ## (J7) and (J1): covering, and rectangles -/

section CoverAndRectangles

variable {κ : Nat → Option (CaseSort genSignature.Base)} {a b : Nat}
  {F F' : RawConstellation signature}

/-- **Two arrows that cover each other hit every window alike** (support; ledger S0.sequent; the
review of #533, item 2: "mutual PointCover preserves one/two hits for ANY window of pairs, not
just rectangles"): a star with a pair inside the window has it at a pair that a star of the other
relates, and two distinct stars at two pairs that two distinct stars of the other relate. For any
predicate on pairs; #526's `sameHitting_of_pointCover` is its case of a rectangle. No choice. -/
theorem sameHitsAt_of_pointCover (h : PointCover κ a b F F') (h' : PointCover κ a b F' F)
    (W : Term signature → Term signature → Prop) : SameHitsAt κ a b F F' W := by
  have one : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      HitOnce κ a b G W → HitOnce κ a b G' W :=
    fun hc ⟨k, x, z, hw, hr⟩ =>
      let ⟨k', hr'⟩ := hc.1 k x z hr
      ⟨k', x, z, hw, hr'⟩
  have two : ∀ {G G' : RawConstellation signature}, PointCover κ a b G G' →
      HitTwice κ a b G W → HitTwice κ a b G' W :=
    fun hc ⟨k₁, k₂, hkk, ⟨x₁, z₁, hw₁, hr₁⟩, ⟨x₂, z₂, hw₂, hr₂⟩⟩ =>
      let ⟨j₁, j₂, hjj, g₁, g₂⟩ := hc.2 k₁ k₂ x₁ z₁ x₂ z₂ hkk hr₁ hr₂
      ⟨j₁, j₂, hjj, ⟨x₁, z₁, hw₁, g₁⟩, ⟨x₂, z₂, hw₂, g₂⟩⟩
  exact ⟨⟨one h, one h'⟩, ⟨two h, two h'⟩⟩

end CoverAndRectangles

end PairingContexts

open PairingContexts

/-- **(J7), proved: mutual point cover is sufficient** (generated; ledger G1.comp, given S0.*; the
statement `jointHittingOfPointCover`): two constellations that cover each other hit every window
alike (`PairingContexts.sameHitsAt_of_pointCover`), the windows of joint patterns among them. No
choice, and no `HMGU`. -/
theorem jointHittingOfPointCover_holds : jointHittingOfPointCover :=
  fun _ _ _ _ _ h h' _ _ _ _ Γ W _ => sameHitsAt_of_pointCover h h' (jointWindow Γ W)

/-- **(J1), proved: the invariant refines the rectangle invariant** (generated; ledger G1.comp,
given S0.*; the statement `jointHittingRefinesRectangles`): a rectangle of two typed patterns is
the window of a joint pattern (`PairingContexts.exists_jointPattern_of_rectangle`), at which the
two constellations hit alike. That the refinement is strict is
`Fixtures.fixtureJointHittingStrict_holds`, in `CaseTyped.PairingContextCalibration`. No choice,
and no `HMGU`. -/
theorem jointHittingRefinesRectangles_holds : jointHittingRefinesRectangles := by
  intro κ a b F F' hSJ A B ha hb ΓP P ΓQ Q hP hQ
  obtain ⟨Γ, W, hW, hiff⟩ := exists_jointPattern_of_rectangle hP hQ
  have conv : ∀ (G : RawConstellation signature) (k : Nat),
      StarHitsWindow κ a b G ΓP P ΓQ Q k ↔ StarHitsJointWindow κ a b G Γ W k := fun G k =>
    ⟨fun ⟨x, z, hx, hz, hr⟩ => ⟨x, z, (hiff x z).mpr ⟨hx, hz⟩, hr⟩,
      fun ⟨x, z, hw, hr⟩ => ⟨x, z, ((hiff x z).mp hw).1, ((hiff x z).mp hw).2, hr⟩⟩
  have once : ∀ G : RawConstellation signature,
      WindowHit κ a b G ΓP P ΓQ Q ↔ JointWindowHit κ a b G Γ W := fun G =>
    ⟨fun ⟨k, hk⟩ => ⟨k, (conv G k).mp hk⟩, fun ⟨k, hk⟩ => ⟨k, (conv G k).mpr hk⟩⟩
  have twice : ∀ G : RawConstellation signature,
      WindowHitTwice κ a b G ΓP P ΓQ Q ↔ JointWindowHitTwice κ a b G Γ W := fun G =>
    ⟨fun ⟨k, k', hkk, g, g'⟩ => ⟨k, k', hkk, (conv G k).mp g, (conv G k').mp g'⟩,
      fun ⟨k, k', hkk, g, g'⟩ => ⟨k, k', hkk, (conv G k).mpr g, (conv G k').mpr g'⟩⟩
  obtain ⟨h₁, h₂⟩ := hSJ A B ha hb Γ W hW
  exact ⟨(once F).trans (h₁.trans (once F').symm), (twice F).trans (h₂.trans (twice F').symm)⟩

namespace PairingContexts

/-! ## Windows that are unions of joint patterns, two pairs at a time

The crux of (J3) and (J4). The counting step carries hitting alike through a context window by
window (`sameHitsAt_keyedJoin_left`, `sameHitsAt_keyedJoin_right`, for any window), so it is enough
that the two arrows hit alike the pull-back of a joint pattern's window along a star of the
context. That pull-back is the set of common instances of two typed patterns, projected. It is
one typed pattern's window when the two have a most general unifier whose instances are the common
instances; no such unifier is used here. What is used is weaker and is enough: *any two pairs of
the pull-back lie in a typed joint pattern inside it* (`IsJointUnionWindow`), namely the
anti-unifier of the two pairs with their witnesses (T1, `antiUnify`), whose instances are inside
each of the two patterns by minimality. And the capped hitting function on joint patterns decides
hitting alike at every such window, since "some star" is witnessed by one pair and "two distinct
stars" by two (`sameHitsAt_of_sameJointHitting`). So the invariant is not weakened, and no `HMGU`
enters. -/

section UnionWindows

variable {κ : Nat → Option (CaseSort genSignature.Base)} {x a b c : Nat}
  {U A B C : CaseSort genSignature.Base} {p F F' h : RawConstellation signature}
  {W : Term signature → Term signature → Prop}

/-- **A window that holds, with any two of its pairs of values, a typed joint pattern through
both** (support; ledger S0.pres): for any two pairs of values of `A` and `B` inside `W`, equal or
not, some typed pattern of `T_{A × B}` has both in its window, and its window lies inside `W`. So
`W` is, on values, a union of joint patterns' windows in which any two pairs are found together.
The window of a joint pattern is one (`isJointUnionWindow_jointWindow`), and so are the pull-backs
of such a window along a star of a per-star arrow (`isJointUnionWindow_transportLeft`,
`isJointUnionWindow_transportRight`, `isJointUnionWindow_pairTransportSnd`,
`isJointUnionWindow_pairTransportFst`), which are not shown to be one joint pattern's window. -/
def IsJointUnionWindow (A B : CaseSort genSignature.Base)
    (W : Term signature → Term signature → Prop) : Prop :=
  ∀ x₁ z₁ x₂ z₂, IsValue genSignature A x₁ → IsValue genSignature B z₁ →
    IsValue genSignature A x₂ → IsValue genSignature B z₂ → W x₁ z₁ → W x₂ z₂ →
    ∃ (Γ : SortCtx genSignature) (T : Term signature), InT genSignature Γ (.prod A B) T ∧
      jointWindow Γ T x₁ z₁ ∧ jointWindow Γ T x₂ z₂ ∧ ∀ x₀ z, jointWindow Γ T x₀ z → W x₀ z

/-- **The window of a typed joint pattern is such a window** (support; ledger S0.pres): the
pattern itself goes through any two of its pairs. -/
theorem isJointUnionWindow_jointWindow {Γ : SortCtx genSignature} {T : Term signature}
    (hT : InT genSignature Γ (.prod A B) T) : IsJointUnionWindow A B (jointWindow Γ T) :=
  fun _ _ _ _ _ _ _ _ h₁ h₂ => ⟨Γ, T, hT, h₁, h₂, fun _ _ h => h⟩

/-- **The capped hitting function on joint patterns decides hitting alike at every union of joint
patterns** (support; ledger S0.sequent): two per-star arrows `A → B` between generated types with
`SameJointHitting` hit alike every window of `IsJointUnionWindow`. A star inside the window has a
pair there, through which a joint pattern inside the window goes: the other arrow has a star
inside that pattern, so inside the window. Two distinct stars inside the window have two pairs
there, through both of which one joint pattern inside the window goes: the other arrow has two
distinct stars inside it. Stars relate values only (`StarRelates.isValue`). No choice. -/
theorem sameHitsAt_of_sameJointHitting (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F')
    (hSJ : SameJointHitting κ a b F F') (hW : IsJointUnionWindow A B W) :
    SameHitsAt κ a b F F' W := by
  have key : ∀ {G G' : RawConstellation signature}, PerStarArrow κ a b G →
      (∀ (Γ : SortCtx genSignature) (T : Term signature), InT genSignature Γ (.prod A B) T →
        (JointWindowHit κ a b G Γ T → JointWindowHit κ a b G' Γ T) ∧
          (JointWindowHitTwice κ a b G Γ T → JointWindowHitTwice κ a b G' Γ T)) →
      (HitOnce κ a b G W → HitOnce κ a b G' W) ∧ (HitTwice κ a b G W → HitTwice κ a b G' W) := by
    intro G G' hG hGG
    constructor
    · rintro ⟨k, x₀, z, hw, hr⟩
      obtain ⟨hx₀, hz⟩ := hr.isValue ha hb hG.shape
      obtain ⟨Γ, T, hT, h₁, -, hsub⟩ := hW x₀ z x₀ z hx₀ hz hx₀ hz hw hw
      obtain ⟨k', x', z', hi', hr'⟩ := (hGG Γ T hT).1 ⟨k, x₀, z, h₁, hr⟩
      exact ⟨k', x', z', hsub x' z' hi', hr'⟩
    · rintro ⟨k₁, k₂, hkk, ⟨x₁, z₁, hw₁, hr₁⟩, ⟨x₂, z₂, hw₂, hr₂⟩⟩
      obtain ⟨hx₁, hz₁⟩ := hr₁.isValue ha hb hG.shape
      obtain ⟨hx₂, hz₂⟩ := hr₂.isValue ha hb hG.shape
      obtain ⟨Γ, T, hT, h₁, h₂, hsub⟩ := hW x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂ hw₁ hw₂
      obtain ⟨j₁, j₂, hjj, ⟨y₁, w₁, i₁, r₁⟩, ⟨y₂, w₂, i₂, r₂⟩⟩ :=
        (hGG Γ T hT).2 ⟨k₁, k₂, hkk, ⟨x₁, z₁, h₁, hr₁⟩, ⟨x₂, z₂, h₂, hr₂⟩⟩
      exact ⟨j₁, j₂, hjj, ⟨y₁, w₁, hsub _ _ i₁, r₁⟩, ⟨y₂, w₂, hsub _ _ i₂, r₂⟩⟩
  have h₁ := key hF fun Γ T hT => ⟨(hSJ A B ha hb Γ T hT).1.mp, (hSJ A B ha hb Γ T hT).2.mp⟩
  have h₂ := key hF' fun Γ T hT => ⟨(hSJ A B ha hb Γ T hT).1.mpr, (hSJ A B ha hb Γ T hT).2.mpr⟩
  exact ⟨⟨h₁.1, h₂.1⟩, ⟨h₁.2, h₂.2⟩⟩

/-- **The invariant on joint patterns and on their unions compare: they are one** (support;
ledger S0.sequent; the brief of this step: "If the invariant must instead be stated on a class of
windows that is closed under these pull-backs without unification, say so, state both, and prove
how they compare"): for per-star arrows `A → B` between generated types, having the same capped
hitting function on joint patterns is hitting alike every window of `IsJointUnionWindow`. The
class is closed under the pull-backs along stars, with no unification; the invariant stays
`SameJointHitting`, as stated. -/
theorem sameJointHitting_iff_jointUnionWindows (ha : κ a = some A) (hb : κ b = some B)
    (hF : PerStarArrow κ a b F) (hF' : PerStarArrow κ a b F') :
    SameJointHitting κ a b F F' ↔
      ∀ W, IsJointUnionWindow A B W → SameHitsAt κ a b F F' W := by
  refine ⟨fun hSJ W hW => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ hW,
    fun hall A' B' ha' hb' Γ T hT => ?_⟩
  obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
  obtain rfl : B = B' := Option.some.inj (hb.symm.trans hb')
  exact hall _ (isJointUnionWindow_jointWindow hT)

/-- **Minimality of the anti-unifier, under any context that types it** (support; ledger S0.pres):
if `antiUnify τ u v` is a term of `T_τ` under `Γ`, each of its closed instances under `Γ` is an
instance of every typed pattern of `T_τ` that has `u` and `v` as instances. #526's
`isAntiUnifier_antiUnify` proves it under the one context that `antiUnify_spec` builds; here the
anti-unifiers of several components are read under one context that types them all, which need
not be that one. Its proof is that theorem's, through `antiUnify_subst_eq`. No choice. -/
theorem instanceSet_of_antiUnify {τ : CaseSort genSignature.Base} {u v : Term signature}
    {Γ Δ : SortCtx genSignature} {t : Term signature}
    (hT : InT genSignature Γ τ (antiUnify τ u v)) (ht : InT genSignature Δ τ t)
    (hu : InstanceSet genSignature Δ t u) (hv : InstanceSet genSignature Δ t v)
    {w : Term signature} (hw : InstanceSet genSignature Γ (antiUnify τ u v) w) :
    InstanceSet genSignature Δ t w := by
  obtain ⟨α, hα, hαu⟩ := hu
  obtain ⟨β, hβ, hβv⟩ := hv
  obtain ⟨γ, hγ, rfl⟩ := hw
  obtain ⟨ζ, e⟩ : ∃ ζ : Nat → Term signature,
      Term.subst ζ t = Term.subst γ (antiUnify τ (Term.subst α t) (Term.subst β t)) :=
    ⟨_, antiUnify_subst_eq α β γ ht⟩
  rw [hαu, hβv] at e
  have hval : ∀ {y : Nat} {s : CaseSort genSignature.Base}, t.HasVar y → Δ y = some s →
      IsValue genSignature s (ζ y) := fun {y s} hy hs =>
    InTWith.subst_inv (V := Z2Var genSignature Δ) (V' := fun _ _ => False)
      (fun _ _ _ k₁ k₂ => Option.some.inj (k₁.1.symm.trans k₂.1)) ht (ζ := ζ)
      (by rw [e]; exact isValue_subst_of_closedSorted hγ hT) hy ⟨hs, sortInhabited_gen s⟩
  refine ⟨fun y => if y ∈ t.varList then ζ y else α y, fun y s hy => ?_, ?_⟩
  · show IsValue genSignature s (if y ∈ t.varList then ζ y else α y)
    by_cases hm : y ∈ t.varList
    · rw [ite_eq_left hm]
      exact hval (Term.hasVar_of_mem_varList hm) hy
    · rw [ite_eq_right hm]
      exact hα y s hy
  · rw [← e]
    exact Term.subst_congr_hasVar _ _ fun y hy => ite_eq_left (Term.mem_varList hy)

/-- **Minimality, for a pair of anti-unifiers under one context** (support; ledger S0.pres): if
the anti-unifiers of `u₁`, `v₁` at `s₁` and of `u₂`, `v₂` at `s₂` are typed under one context `Γ`,
then for every closed sorted `σ` for `Γ` the pair of their two instances is an instance of every
typed pattern of `T_{s₁ × s₂}` that has `pair(u₁, u₂)` and `pair(v₁, v₂)` as instances. The pair of
the two anti-unifiers is the anti-unifier of the two pairs (`antiUnify_pair`), the variables being
named by their sort and their disagreement. -/
theorem instanceSet_of_antiUnify_pair {s₁ s₂ : CaseSort genSignature.Base}
    {u₁ u₂ v₁ v₂ : Term signature} {Γ Δ : SortCtx genSignature} {t : Term signature}
    {σ : Nat → Term signature} (h₁ : InT genSignature Γ s₁ (antiUnify s₁ u₁ v₁))
    (h₂ : InT genSignature Γ s₂ (antiUnify s₂ u₂ v₂)) (ht : InT genSignature Δ (.prod s₁ s₂) t)
    (hu : InstanceSet genSignature Δ t (pairTerm u₁ u₂))
    (hv : InstanceSet genSignature Δ t (pairTerm v₁ v₂)) (hσ : ClosedSorted genSignature Γ σ) :
    InstanceSet genSignature Δ t
      (pairTerm (Term.subst σ (antiUnify s₁ u₁ v₁)) (Term.subst σ (antiUnify s₂ u₂ v₂))) := by
  refine instanceSet_of_antiUnify (τ := .prod s₁ s₂) (u := pairTerm u₁ u₂) (v := pairTerm v₁ v₂)
    (Γ := Γ) ?_ ht hu hv ?_
  · rw [antiUnify_pair]
    exact .pair h₁ h₂
  · rw [antiUnify_pair]
    exact ⟨σ, hσ, subst_pairTerm σ _ _⟩

/-- **The anti-unifiers of three pairs of values, under one context** (support; ledger S0.pres):
for values `x₁, x₂` of `s₀`, `y₁, y₂` of `s₁` and `z₁, z₂` of `s₂`, one sort context types the
three anti-unifiers, and two closed sorted substitutions for it send them to `x₁, y₁, z₁` and to
`x₂, y₂, z₂`. They are the components of the anti-unifier of the two triples at
`s₀ × (s₁ × s₂)` (`isAntiUnifier_antiUnify`, `antiUnify_pair`): a variable shared by two
components stands for one disagreement at one sort. This is what correlates the components of a
pulled-back pair with its witness. No choice. -/
theorem exists_antiUnifier_triple {s₀ s₁ s₂ : CaseSort genSignature.Base}
    {x₁ x₂ y₁ y₂ z₁ z₂ : Term signature} (hx₁ : IsValue genSignature s₀ x₁)
    (hx₂ : IsValue genSignature s₀ x₂) (hy₁ : IsValue genSignature s₁ y₁)
    (hy₂ : IsValue genSignature s₁ y₂) (hz₁ : IsValue genSignature s₂ z₁)
    (hz₂ : IsValue genSignature s₂ z₂) :
    ∃ (Γ : SortCtx genSignature) (θ θ' : Nat → Term signature),
      InT genSignature Γ s₀ (antiUnify s₀ x₁ x₂) ∧ InT genSignature Γ s₁ (antiUnify s₁ y₁ y₂) ∧
      InT genSignature Γ s₂ (antiUnify s₂ z₁ z₂) ∧ ClosedSorted genSignature Γ θ ∧
      ClosedSorted genSignature Γ θ' ∧ Term.subst θ (antiUnify s₀ x₁ x₂) = x₁ ∧
      Term.subst θ (antiUnify s₁ y₁ y₂) = y₁ ∧ Term.subst θ (antiUnify s₂ z₁ z₂) = z₁ ∧
      Term.subst θ' (antiUnify s₀ x₁ x₂) = x₂ ∧ Term.subst θ' (antiUnify s₁ y₁ y₂) = y₂ ∧
      Term.subst θ' (antiUnify s₂ z₁ z₂) = z₂ := by
  obtain ⟨Γ, ⟨hM, -, -, -⟩, θ, θ', hθ, hθ', e, e', -, -⟩ :=
    isAntiUnifier_antiUnify (τ := .prod s₀ (.prod s₁ s₂)) (u := pairTerm x₁ (pairTerm y₁ z₁))
      (v := pairTerm x₂ (pairTerm y₂ z₂)) (.pair hx₁ (.pair hy₁ hz₁)) (.pair hx₂ (.pair hy₂ hz₂))
  rw [antiUnify_pair, antiUnify_pair] at hM e e'
  obtain ⟨h₀, h₁₂⟩ := InTWith.prod_pairTerm_inv hM
  obtain ⟨h₁, h₂⟩ := InTWith.prod_pairTerm_inv h₁₂
  rw [subst_pairTerm, subst_pairTerm] at e e'
  obtain ⟨a₀, a₁₂⟩ := pairTerm_inj e
  obtain ⟨a₁, a₂⟩ := pairTerm_inj a₁₂
  obtain ⟨b₀, b₁₂⟩ := pairTerm_inj e'
  obtain ⟨b₁, b₂⟩ := pairTerm_inj b₁₂
  exact ⟨Γ, θ, θ', h₀, h₁, h₂, hθ, hθ', a₀, a₁, a₂, b₀, b₁, b₂⟩

/-- **A star's relation is the window of the joint pattern of its two payloads** (support; ledger
S0.sequent; the product-context note, #58 record 7357204609, l. 37: "A star A → B is one pattern
of sort A × B"): for a star of a per-star arrow `A → B` between generated types, a typed pattern
of `T_{A × B}`, the pair of its guard and its output under a context that types the star, whose
window is the star's relation (`exists_typed_payloads`). -/
theorem exists_graph_pattern (ha : κ a = some A) (hb : κ b = some B) (hF : PerStarArrow κ a b F)
    {k : Nat} (hk : Occurs F k) :
    ∃ (Γ : SortCtx genSignature) (T : Term signature), InT genSignature Γ (.prod A B) T ∧
      ∀ x₀ z, StarRelates κ a b F k x₀ z ↔ jointWindow Γ T x₀ z := by
  obtain ⟨Γ, π, t, hπ, ht, hiff⟩ := exists_typed_payloads ha hb hF hk
  exact ⟨Γ, pairTerm π t, .pair hπ ht, fun x₀ z => (hiff x₀ z).trans instanceSet_pair_iff.symm⟩

/-- **The pull-back of a union of joint patterns along a star of a left context is one** (support;
ledger S0.pres; the brief of this step: "a pulled-back window must again be a typed pattern's
instances"; what is proved is weaker, and enough): for a per-star `p : U → A` between generated
types and a window `W` at `U × B` of `IsJointUnionWindow`, the window `transportLeft` of `W` along
the star `i` of `p`, the pairs `(y, z)` such that the star relates some `x₀` to `y` with
`(x₀, z)` inside `W`, is of `IsJointUnionWindow` at `A × B`. Two of its pairs, with their
witnesses `x₁` and `x₂`: the pattern `pair(ℓ_A, ℓ_B)` of the anti-unifiers of the two `y` and of
the two `z`, under the context that also types the anti-unifier `ℓ_U` of the two witnesses
(`exists_antiUnifier_triple`). An instance of it comes with an instance of `ℓ_U`, which the star
relates to its first component and which lies with its second inside `W`, by minimality against
the star's own pattern and against a joint pattern through `(x₁, z₁)` and `(x₂, z₂)` inside `W`
(`instanceSet_of_antiUnify_pair`). No unification, no `HMGU` and no choice. -/
theorem isJointUnionWindow_transportLeft (hx : κ x = some U) (ha : κ a = some A)
    (hp : PerStarArrow κ x a p) (i : Nat) (hW : IsJointUnionWindow U B W) :
    IsJointUnionWindow A B (transportLeft κ x a p i W) := by
  rintro y₁ z₁ y₂ z₂ hy₁ hz₁ hy₂ hz₂ ⟨x₁, hr₁, hw₁⟩ ⟨x₂, hr₂, hw₂⟩
  have hx₁ := (hr₁.isValue hx ha hp.shape).1
  have hx₂ := (hr₂.isValue hx ha hp.shape).1
  obtain ⟨Γ₀, T₀, hT₀, h₀₁, h₀₂, hsub⟩ := hW x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂ hw₁ hw₂
  obtain ⟨Γᵢ, Tᵢ, hTᵢ, hgraph⟩ := exists_graph_pattern hx ha hp hr₁.occurs
  obtain ⟨ΓM, θ, θ', hM₀, hM₁, hM₂, hθ, hθ', -, a₁, a₂, -, b₁, b₂⟩ :=
    exists_antiUnifier_triple hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
  refine ⟨ΓM, pairTerm (antiUnify A y₁ y₂) (antiUnify B z₁ z₂), .pair hM₁ hM₂,
    instanceSet_pair_iff.mpr ⟨θ, hθ, a₁, a₂⟩, instanceSet_pair_iff.mpr ⟨θ', hθ', b₁, b₂⟩,
    fun y z hyz => ?_⟩
  obtain ⟨σ, hσ, rfl, rfl⟩ := instanceSet_pair_iff.mp hyz
  exact ⟨Term.subst σ (antiUnify U x₁ x₂),
    (hgraph _ _).mpr (instanceSet_of_antiUnify_pair hM₀ hM₁ hTᵢ ((hgraph _ _).mp hr₁)
      ((hgraph _ _).mp hr₂) hσ),
    hsub _ _ (instanceSet_of_antiUnify_pair hM₀ hM₂ hT₀ h₀₁ h₀₂ hσ)⟩

/-- **The pull-back of a union of joint patterns along a star of a right context is one**
(support; ledger S0.pres): for a per-star `h : B → C` between generated types and a window `W` at
`A × C` of `IsJointUnionWindow`, the window `transportRight` of `W` along the star `j` of `h`, the
pairs `(x₀, y)` such that the star relates `y` to some `z` with `(x₀, z)` inside `W`, is of
`IsJointUnionWindow` at `A × B`. As on the left: for two of its pairs with their witnesses `z₁`
and `z₂`, the pattern `pair(ℓ_A, ℓ_B)` under the context that also types the anti-unifier of the
two witnesses. No unification, no `HMGU` and no choice. -/
theorem isJointUnionWindow_transportRight (hb : κ b = some B) (hc : κ c = some C)
    (hh : PerStarArrow κ b c h) (j : Nat) (hW : IsJointUnionWindow A C W) :
    IsJointUnionWindow A B (transportRight κ b c h j W) := by
  rintro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ ⟨z₁, hr₁, hw₁⟩ ⟨z₂, hr₂, hw₂⟩
  have hz₁ := (hr₁.isValue hb hc hh.shape).2
  have hz₂ := (hr₂.isValue hb hc hh.shape).2
  obtain ⟨Γ₀, T₀, hT₀, h₀₁, h₀₂, hsub⟩ := hW x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂ hw₁ hw₂
  obtain ⟨Γⱼ, Tⱼ, hTⱼ, hgraph⟩ := exists_graph_pattern hb hc hh hr₁.occurs
  obtain ⟨ΓM, θ, θ', hM₀, hM₁, hM₂, hθ, hθ', a₀, a₁, -, b₀, b₁, -⟩ :=
    exists_antiUnifier_triple hx₁ hx₂ hy₁ hy₂ hz₁ hz₂
  refine ⟨ΓM, pairTerm (antiUnify A x₁ x₂) (antiUnify B y₁ y₂), .pair hM₀ hM₁,
    instanceSet_pair_iff.mpr ⟨θ, hθ, a₀, a₁⟩, instanceSet_pair_iff.mpr ⟨θ', hθ', b₀, b₁⟩,
    fun x₀ y hxy => ?_⟩
  obtain ⟨σ, hσ, rfl, rfl⟩ := instanceSet_pair_iff.mp hxy
  exact ⟨Term.subst σ (antiUnify C z₁ z₂),
    (hgraph _ _).mpr (instanceSet_of_antiUnify_pair hM₁ hM₂ hTⱼ ((hgraph _ _).mp hr₁)
      ((hgraph _ _).mp hr₂) hσ),
    hsub _ _ (instanceSet_of_antiUnify_pair hM₀ hM₂ hT₀ h₀₁ h₀₂ hσ)⟩

/-- **The window of one pair is the window of a joint pattern** (support; ledger S0.pres): the
closed pattern `pair(x₀, z₀)`, where the pair is of values. So it is of `IsJointUnionWindow`. -/
theorem isJointUnionWindow_pointWindow (A B : CaseSort genSignature.Base)
    (x₀ z₀ : Term signature) : IsJointUnionWindow A B (pointWindow x₀ z₀) := by
  intro x₁ z₁ x₂ z₂ hx₁ hz₁ _ _ h₁ h₂
  obtain ⟨e₁, f₁⟩ := id h₁
  obtain ⟨e₂, f₂⟩ := id h₂
  have hv : IsValue genSignature (.prod A B) (pairTerm x₁ z₁) := .pair hx₁ hz₁
  refine ⟨fun _ => none, pairTerm x₁ z₁, isValue_iff_inT_none.mp hv,
    (instanceSet_value_iff hv).mpr rfl, (instanceSet_value_iff hv).mpr ?_, fun x' z' h' => ?_⟩
  · rw [e₂, f₂, e₁, f₁]
  · obtain ⟨hx', hz'⟩ := pairTerm_inj ((instanceSet_value_iff hv).mp h')
    exact ⟨hx'.trans e₁, hz'.trans f₁⟩

/-- **The window of one input is the window of a joint pattern** (support; ledger S0.pres): the
pattern `pair(x₀, y)`, `y` a variable of sort `B`, where the input is a value. So it is of
`IsJointUnionWindow`. -/
theorem isJointUnionWindow_inputWindow (A B : CaseSort genSignature.Base) (x₀ : Term signature) :
    IsJointUnionWindow A B (inputWindow x₀) := by
  intro x₁ z₁ x₂ z₂ hx₁ hz₁ _ hz₂ h₁ h₂
  have e₁ : x₁ = x₀ := h₁
  have e₂ : x₂ = x₀ := h₂
  have hgen : ∀ z, IsValue genSignature B z →
      jointWindow (genericCtx B) (pairTerm x₁ (.var 0)) x₁ z := fun z hz => by
    obtain ⟨σ, hσ, hσ0⟩ := (instanceSet_genericPoint_iff (sortInhabited_gen B) z).mpr hz
    exact instanceSet_pair_iff.mpr
      ⟨σ, hσ, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hx₁) σ, hσ0⟩
  refine ⟨genericCtx B, pairTerm x₁ (.var 0),
    .pair (InTWith.mono (fun _ _ k => k.elim) hx₁) (inT_genericPoint (sortInhabited_gen B)),
    hgen z₁ hz₁, ?_, fun x' z' h' => ?_⟩
  · rw [e₂, ← e₁]
    exact hgen z₂ hz₂
  · obtain ⟨σ, -, h1, -⟩ := instanceSet_pair_iff.mp h'
    show x' = x₀
    rw [← h1, LocalisedStellar.subst_eq_self_of_ground (ground_of_isValue hx₁) σ, e₁]

end UnionWindows

end PairingContexts

/-- **(J2), proved: the invariant decides the pole** (generated; ledger G1.eqc, given S0.*; the
statement `jointHittingEquivC`): the pole's verdict on two per-star arrows is decided by their
hits at the windows of pairs and of inputs (`equivC_of_sameHitsAt_points`), which are windows of
joint patterns (`PairingContexts.isJointUnionWindow_pointWindow`,
`PairingContexts.isJointUnionWindow_inputWindow`), where `SameJointHitting` applies
(`PairingContexts.sameHitsAt_of_sameJointHitting`). It also follows from (J1) and T6. No
`HMGU`. -/
theorem jointHittingEquivC_holds : jointHittingEquivC :=
  fun _ _ _ A B ha hb _ _ hF hF' hSJ =>
    equivC_of_sameHitsAt_points ha hb hF hF'
      (fun x₀ z₀ => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ
        (isJointUnionWindow_pointWindow A B x₀ z₀))
      (fun x₀ => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ
        (isJointUnionWindow_inputWindow A B x₀))

/-- **(J3), proved: selected composition keeps the invariant, on each side** (generated; ledger
G1.comp, given S0.* and S1.wire; the statement `jointHittingSelected`). A selected composite is a
keyed join (`keyedJoin_of_selected`), and the counting step carries hitting alike through it,
window by window (`sameHitsAt_keyedJoin_left`, `sameHitsAt_keyedJoin_right`). The window of a
joint pattern, pulled back along a star of the context, is a union of joint patterns, two pairs at
a time (`PairingContexts.isJointUnionWindow_transportLeft`,
`PairingContexts.isJointUnionWindow_transportRight`), where `SameJointHitting` applies
(`PairingContexts.sameHitsAt_of_sameJointHitting`). **No `HMGU`:** the pull-back is not shown to
be one typed pattern's window, which would take a most general unifier of two typed patterns; any
two of its pairs lie in a typed pattern inside it, their anti-unifier's (T1), and that is enough
for a count capped at two. For every selected execution of each side. -/
theorem jointHittingSelected_holds : jointHittingSelected := by
  intro κ a b A B ha hb F F' hF hF' hSJ
  have hall : ∀ W, IsJointUnionWindow A B W → SameHitsAt κ a b F F' W :=
    fun W hW => sameHitsAt_of_sameJointHitting ha hb hF hF' hSJ hW
  refine ⟨fun x U p E E' hx hp hE hE' U' B' hx' hb' Γ W hW => ?_,
    fun c C h E E' hc hh hE hE' A' C' ha' hc' Γ W hW => ?_⟩
  · obtain rfl : U = U' := Option.some.inj (hx.symm.trans hx')
    obtain rfl : B = B' := Option.some.inj (hb.symm.trans hb')
    obtain ⟨-, key, hk⟩ := keyedJoin_of_selected hx ha hb hp hF hE
    obtain ⟨-, key', hk'⟩ := keyedJoin_of_selected hx ha hb hp hF' hE'
    exact sameHitsAt_keyedJoin_left hk hk' (jointWindow Γ W) fun i =>
      hall _ (isJointUnionWindow_transportLeft hx ha hp i (isJointUnionWindow_jointWindow hW))
  · obtain rfl : A = A' := Option.some.inj (ha.symm.trans ha')
    obtain rfl : C = C' := Option.some.inj (hc.symm.trans hc')
    obtain ⟨-, key, hk⟩ := keyedJoin_of_selected ha hb hc hF hh hE
    obtain ⟨-, key', hk'⟩ := keyedJoin_of_selected ha hb hc hF' hh hE'
    exact sameHitsAt_keyedJoin_right hk hk' (jointWindow Γ W) fun j =>
      hall _ (isJointUnionWindow_transportRight hb hc hh j (isJointUnionWindow_jointWindow hW))

end TranscendentalSyntax.MLL.CaseTyped
