import TranscendentalSyntax.LinearAssociativity

/-!
# A located basis of interpretation, and MLL formulas and sequents as indexed behaviours

The next step of #58's C3 programme after #299–#301: ES2022 Defs 6.1–6.2 and Remark 6.3
(thesis v2 §§70.9–70.11), reconstructed on #299's location-indexed behaviours. This module is a
reconstruction (#58's evidence label 6), on the library's ray-injective execution, which ES2022
Def 2.16 does not ask for, at the stable sites (`stableLocations`, `selectStable`). The formula
interpretation is for any base; its well-definedness on sequents is for #292's linear base
(`linearBase`, finite support, at most one partner for each ray, finitely many correct saturated
classes: the counting-classes reading), where #301 proves the indexed par associative. None of it
is the sources' semantics, and soundness (Lemma 6.4, Thm 6.7) is not treated.

**The printed Def 6.1** (rendered from page 53 of the ES2022 PDF, since the text extraction drops
`⊥` and superscripts): "A basis of interpretation is a function `Ω` producing a behaviour
`Ω(A, i, t)` when given a formula `A ∈ F_MLL`, a natural number `i` (index of occurrence) and a
term `t ∈ Addr_X(S)` … has to satisfy the condition that `Ω(A, i, t) + [+t.p_A(t), +t.p_B(u)] =
Ω(B, j, u)` when `i = j` and otherwise `Ω(A, i, t)` and `Ω(B, j, u)` are disjoint, such that
`A + φ = {Φ + φ | Φ ∈ A}`". The render has no `⊥` and no negated atom in the condition: the
negation is in Def 6.2's clause `⟦C, Xᵢ^⊥, t⟧ = Ω(C, i, t)^⊥`. Thesis §70.9 prints the condition
with an execution, `Ex(Ω(A, i, t) + [+A(t), +B(u)]) = Ω(B, j, u)`.

**The readings, each named.**
- **Occurrences** (`LocatedBasis.behaviour`): `Ω(C, i, t)` is read as `Ω i w`, with `i` the
  atom's index (Def 6.2 calls `Ω(C, i, t)` for the occurrence `Xᵢ`, so the printed "index of
  occurrence" is the atom's index) and `w = (k, π)` a sequent address (`SequentVertex`): the index
  `k` of the conclusion and the route `π` to the atom. The source's first argument, the
  conclusion formula `C`, is replaced by the conclusion's index `k`; two equal conclusions, which
  the printed indexing does not tell apart, get distinct sites. This is a deliberately restricted
  family of located bases, not a representation of arbitrary source bases, whose values may depend
  on the conclusion formula itself; nor is the address abstraction (`l·t`, the heads `p_C(…)`) shown
  to agree with the ray and term encoding of an assembled proof structure.
- **Location** (`LocatedBasis.sites_eq`): `Ω i w` is an indexed behaviour (#299) of the base,
  located at the one address site of `w` (`addressSite`), the atom's site set.
- **The adapter condition** (`LocatedBasis.adapter`): for one atom index `i`, the behaviour at
  `w'` is the relocation (#294's `SiteRelocation`, #296's transport) of the one at `w`, by a
  relocation sending `w`'s address site to `w'`'s. This reads Def 6.1's "`+ [+t.p_A(t),
  +t.p_B(u)]`" as the conjugation of §6's introduction ("the same behaviour modulo conjugation")
  and of `StableRelocation`, not as the addition of the star: renaming the site colours keeps
  polarities, whereas fusing a negative ray at `A`'s site with the star's positive ray would give
  a positive ray at `B`'s site, and the converse condition, from `B` to `A`, would then find no
  link. The condition carries no negation.
- **Disjointness** (`LocatedBasis.apart`): distinct sequent addresses have apart sites (#299's
  `Apart`), for any atom indices. The printed condition asks it of distinct atom indices only, and
  relates occurrences of one atom by the adapter; here every pair of distinct occurrences is apart
  by location, a sufficient separation. Def 5.14's disjointness (Def 3.15's shared variables) is
  not formalised.

**The printed condition, read literally, has no instance among this reconstruction's indexed
behaviours** (`not_printedAdapter`). Every behaviour relative to a located universe over a base
holds `∅` (`IndexedBehaviour.empty_mem`), and no
constellation `Φ + φ` (`addStar`, `Φ ⊎ [φ]`) is `∅`. So for any indexed behaviours `A` and `B` and any
star `φ`, `B ≠ A + φ`: no family of behaviours satisfies the condition for even one pair with
`i = j`. This is a statement about the reconstruction's behaviours, as sets of constellations,
equality being of sets. It is not shown for ES2022's unrestricted behaviours under `⊥^fin`: whether
each of those holds `∅` is not decided here, and Lemma 6.6, which would suggest it, is false as
printed on the reconstruction (#286). By hand, not in Lean: the thesis's version with `Ex` fails in the located
reading too, since `Ex(∅ + φ)` is `φ`'s one saturated diagram, which keeps a ray at `A`'s site and
so is not located at `B`'s. The relocation reading above is therefore a different located basis,
not the printed condition nor an equivalent repair of it. In particular it is not the interaction
condition the paper uses: Thm 6.7's axiom case uses Def 6.1 as a realiser condition (adding the
axiom's connector star to a test on one side gives a member of the other atomic behaviour), whereas
relocation only says the two atomic behaviours are isomorphic under a renaming of sites. Nothing
here shows that an axiom vehicle lies in `sequent_axiom`'s behaviour, nor maps the paper's
`p_A(t)` rays and vehicles to the selected site-colour rays. By hand, a warning: for the
calibration's basis, `𝒰` at every address, the positive star `[+s₀(X), +s₁(X)]` is not in the
axiom's par, since `∅` at `s₀` and `[−s₁(X)] + [−s₁(X)]` at `s₁` make a test against which
`+s₁(X)` has two partners. So relocation alone does not give axiom soundness, and this structure
is not a hypothesis for a reconstructed Thm 6.7 until the axiom case is settled.

**A basis exists** (`LocatedBasis.ofReference`). From behaviours `B i` at the address site of one
reference address `w₀`, relocating `B i` to each `w` by the transposition of the two sites
(`SiteRelocation.swap`) gives a basis, for a base that does not see relocations of site-prefixed
constellations (the linear base: #296's `linearConstellations_relocate_iff`). The adapter holds
because the transpositions compose on `w₀`'s site (#299's `image_relocate_comp`).
`LocatedBasisExamples` (`Calibration`) takes `B i = 𝒰` at that site.

**The interpretation (Def 6.2)** (`LocatedBasis.interp`). By recursion on the formula, at a
sequent address `w`: `Xᵢ` gives `Ω i w`, `Xᵢ^⊥` its negation (`IndexedBehaviour.neg`), and
`A ⊗ B`, `A ⅋ B` the bundled indexed tensor and par (#299) of `A` at `w·l` and `B` at `w·r`
(`child`). Def 6.2's `l · t` is read as the route `π ++ [l]`, as `SequentTests` does. The sites
of the interpretation at `w` are address sites below `w` (`Below`, `LocatedBasis.interp_below`),
so the operands' sites are apart (`apart_children`). A relocation that moves the subtree below
`w` onto the one below `w'`, route by route, is `SiteRelocation.MovesBelow`. The interpretation
is De Morgan
(`LocatedBasis.interp_dual`): `⟦A^⊥⟧ = ⟦A⟧^⊥` at every address, for any base, by #299's
involution, De Morgan and duality; in this reading `Xᵢ` and `Xᵢ^⊥` at one address read one basis
behaviour, whereas the printed `Ω(C, i, t)` would read `C` and `C^⊥` as different arguments.

**Sequents** (`LocatedBasis.conclusions`, `LocatedBasis.sequent`). A sequent `⊢ C₀, …, Cₙ₋₁` is
the iterated indexed par of `⟦Cₖ⟧` at `(k, [])`, right-nested, with #299's empty-site neutral
object for the empty sequent (`IndexedBehaviour.one`; it is not ES2022's `⊥`, Def 5.28, a gap
#299–#300 record). More generally a list of conclusions with pairwise distinct indices is
interpreted; its operands are apart by their indices. In the linear base:
- **the bracketing does not matter** (`LocatedBasis.conclusions_append`): the interpretation of
  `Γ ++ Δ` is the par of those of `Γ` and `Δ`, by #301's `IndexedBehaviour.par_assoc_linear`;
- **nor does the order** (`LocatedBasis.conclusions_perm`): a permutation of the conclusions,
  each keeping its index, gives the same indexed behaviour, by #299's `par_comm` and #301's
  associativity. Permuting the formulas of a sequent changes their indices and so their sites:
  that is the relocated copy, not this equality. So this is not MLL exchange or proof-structure
  invariance: equivariance under re-indexing conclusions, and compatibility with the address
  translation of proof structures, are open;
- **one conclusion** (`LocatedBasis.sequent_singleton`) is its formula's interpretation.

**Remark 6.3** (rendered from page 53: "`⟦⊢ X₁, X₁^⊥⟧_Ω = ⟦X₁⟧_Ω ⅋ ⟦X₁^⊥⟧ = Ω(X₁, 1, X) ⅋
Ω(X₁^⊥, 1, X)^⊥`") (`LocatedBasis.sequent_axiom`, `LocatedBasis.sequent_axiom_relocated`): the
axiom `⊢ Xᵢ, Xᵢ^⊥` is the par of `Ω i (0, [])` and the negation of `Ω i (1, [])`, the two
conclusions' address sites standing for the source's two occurrences at the address `X`; by the
adapter, the second is a relocation of the first.

**What is not claimed.** Soundness (Lemma 6.4, Thm 6.7), cut, typed sequents for vehicles, the
normalising bases (where #301's associativity is undecided), and source correspondence: the
indexed connectives are #299's reconstruction, the units collapse at no site (#299–#300), and MIX
holds only for the local par (#298, #299). Nothing here is an instance of ES2022 Prop 5.17(2),
Thm 6.7 or another printed result.
-/

namespace TranscendentalSyntax.MLL

open SourceStellar

/-! ## Transpositions of sites -/

namespace SiteRelocation

/-- **The transposition of two sites**: `a` and `b` exchanged, every other site kept. -/
def swap (a b : StableSite) : SiteRelocation where
  map ℓ := if ℓ = a then b else if ℓ = b then a else ℓ
  injective {ℓ ℓ'} h := by
    by_cases h₁ : ℓ = a <;> by_cases h₂ : ℓ = b <;> by_cases h₃ : ℓ' = a <;>
      by_cases h₄ : ℓ' = b <;> simp_all

theorem swap_map_left (a b : StableSite) : (swap a b).map a = b := by
  simp [swap]

end SiteRelocation

/-! ## The address site of an occurrence -/

/-- **The address site of a sequent address** `w`, as a set of one site. -/
def addressSite (w : SequentVertex) : StableSite → Prop := fun ℓ => ℓ = .address w

/-- **The image of an address site** under a relocation sending it to another. -/
theorem imageSites_addressSite {ρ : SiteRelocation} {w w' : SequentVertex}
    (h : ρ.map (.address w) = .address w') : ρ.imageSites (addressSite w) = addressSite w' :=
  funext fun _ => propext ⟨fun ⟨_, e, e'⟩ => by rw [← e', e, h]; rfl,
    fun e => ⟨_, rfl, by rw [h]; exact e.symm⟩⟩

/-! ## The basis -/

section Basis

variable {U : PreBehaviour signature}

/-- **A located basis of interpretation** over a base `U`, a reconstruction of ES2022 Def 6.1:
for each atom index `i` and sequent address `w`, an indexed behaviour at `w`'s address site; for
one atom index, the behaviour at `w'` is a relocation of the one at `w`. -/
structure LocatedBasis (U : PreBehaviour signature) where
  /-- `Ω i w`: the behaviour of the atom `Xᵢ` at the sequent address `w`. -/
  behaviour : Nat → SequentVertex → IndexedBehaviour U
  /-- It is located at `w`'s address site. -/
  sites_eq : ∀ i w, (behaviour i w).sites = addressSite w
  /-- **The adapter condition, read as relocation**: one atom at two addresses is one behaviour
  relocated. -/
  adapter : ∀ i w w', ∃ ρ : SiteRelocation, ρ.map (.address w) = .address w' ∧
    (behaviour i w').carrier = PreBehaviour.image ρ.relocate (behaviour i w).carrier

namespace LocatedBasis

variable (Ω : LocatedBasis U)

/-- **Disjointness, read as apart sites**: the behaviours at distinct sequent addresses are at
apart sites, whatever their atom indices. -/
theorem apart {w w' : SequentVertex} (h : w ≠ w') (i j : Nat) :
    Apart (Ω.behaviour i w).sites (Ω.behaviour j w').sites := by
  rw [Ω.sites_eq, Ω.sites_eq]
  intro ℓ h₁ h₂
  exact h (StableSite.address.inj (h₁.symm.trans h₂))

end LocatedBasis

/-! ## The printed condition, read literally -/

/-- **`Φ + φ`**: the constellation `Φ` with the star `φ` added, `Φ ⊎ [φ]`. -/
def addStar (Φ : RawConstellation signature) (φ : RawStar signature) :
    RawConstellation signature :=
  Φ.disjointUnion (RawConstellation.ofList [φ])

/-- **No constellation with a star added is empty.** -/
theorem addStar_ne_empty (Φ : RawConstellation signature) (φ : RawStar signature) :
    addStar Φ φ ≠ emptyConstellation signature := fun h => by
  have h1 := congrFun h 1
  simp [addStar, RawConstellation.disjointUnion, RawConstellation.ofList,
    emptyConstellation] at h1

/-- **Every indexed behaviour over a base holds `∅`**: its tests lie in its located universe,
which `∅` meets. -/
theorem IndexedBehaviour.empty_mem (hU : PreBehaviour.BaseUniverse selectStable U)
    (A : IndexedBehaviour U) : A.carrier (emptyConstellation signature) :=
  PreBehaviour.empty_mem_of_isBehaviourIn (Locations.isPole_universeAt hU A.sites).hasEmptyTest
    A.isBehaviour

/-- **ES2022 Def 6.1's condition, read literally, has no instance among indexed behaviours**: for
indexed behaviours `A`
and `B` over a base and any star `φ`, `B` is not `A + φ = {Φ + φ | Φ ∈ A}`, since `B` holds `∅`
and no `Φ + φ` is `∅`. Equality of sets of constellations; this refutes the printed condition
without execution, not the relocation reading of `LocatedBasis.adapter`. -/
theorem not_printedAdapter (hU : PreBehaviour.BaseUniverse selectStable U)
    (A B : IndexedBehaviour U) (φ : RawStar signature) :
    B.carrier ≠ PreBehaviour.image (fun Φ => addStar Φ φ) A.carrier := fun h => by
  have h0 := B.empty_mem hU
  rw [h] at h0
  obtain ⟨Φ, -, e⟩ := h0
  exact addStar_ne_empty Φ φ e

/-! ## A basis from one reference address -/

namespace LocatedBasis

/-- **A basis from behaviours at one reference address** `w₀`: `B i` relocated to each `w` by
the transposition of the two address sites, for a base that does not see relocations of
site-prefixed constellations. -/
noncomputable def ofReference
    (hR : ∀ (ρ : SiteRelocation) (Z : RawConstellation signature), SitePrefixed Z →
      (U (ρ.relocate Z) ↔ U Z))
    (w₀ : SequentVertex) (B : Nat → IndexedBehaviour U) (hB : ∀ i, (B i).sites = addressSite w₀) :
    LocatedBasis U where
  behaviour i w :=
    ⟨addressSite w,
      PreBehaviour.image (SiteRelocation.swap (.address w₀) (.address w)).relocate (B i).carrier,
      by
        have h := (SiteRelocation.transport (hR (SiteRelocation.swap (.address w₀) (.address w)))
          (addressSite w₀)).isBehaviourIn_image (B := (B i).carrier)
          (by have := (B i).isBehaviour; rw [hB] at this; exact this)
        rw [imageSites_addressSite (SiteRelocation.swap_map_left _ _)] at h
        exact h⟩
  sites_eq _ _ := rfl
  adapter i w w' := by
    refine ⟨SiteRelocation.swap (.address w) (.address w'), SiteRelocation.swap_map_left _ _, ?_⟩
    have hloc : ∀ Φ, (B i).carrier Φ →
        stableLocations.LocatedAt (addressSite w₀) selectStable Φ := fun Φ h =>
      hB i ▸ ((B i).isBehaviour.subset Φ h).2
    exact (SiteRelocation.image_relocate_comp
      (σ := SiteRelocation.swap (.address w) (.address w'))
      (ρ := SiteRelocation.swap (.address w₀) (.address w))
      (ρ' := SiteRelocation.swap (.address w₀) (.address w')) hloc fun _ e => by
        subst e
        simp only [SiteRelocation.swap_map_left]).symm

end LocatedBasis

end Basis

/-! ## Addresses below an address -/

/-- **The address `w·b`**: the premise `b` of the formula at `w`, the route extended by `b`. -/
def child (w : SequentVertex) (b : Branch) : SequentVertex := (w.1, w.2 ++ [b])

/-- **The address sites at or below `w`.** -/
def Below (w : SequentVertex) (ℓ : StableSite) : Prop :=
  ∃ ρ : List Branch, ℓ = .address (w.1, w.2 ++ ρ)

theorem below_self (w : SequentVertex) : Below w (.address w) := ⟨[], by simp⟩

theorem below_of_child {w : SequentVertex} {b : Branch} {ℓ : StableSite} (h : Below (child w b) ℓ) :
    Below w ℓ := by
  obtain ⟨ρ, rfl⟩ := h
  exact ⟨b :: ρ, by simp [child]⟩

/-- **The two premises' sites are apart.** -/
theorem apart_children (w : SequentVertex) : Apart (Below (child w .left)) (Below (child w .right)) := by
  rintro ℓ ⟨ρ, rfl⟩ ⟨ρ', e⟩
  have h := StableSite.address.inj e
  simp [child] at h

/-- **A site below `(k, π)` has the index `k`.** -/
theorem index_of_below {w : SequentVertex} {ℓ : StableSite} (h : Below w ℓ) : ℓ.index = w.1 := by
  obtain ⟨ρ, rfl⟩ := h
  rfl

/-! ## Relocations that move an address subtree -/

namespace SiteRelocation

/-- **`σ` moves the subtree below `w` onto the one below `w'`**: each address `w·π` goes to
`w'·π`. -/
def MovesBelow (σ : SiteRelocation) (w w' : SequentVertex) : Prop :=
  ∀ π : List Branch, σ.map (.address (w.1, w.2 ++ π)) = .address (w'.1, w'.2 ++ π)

variable {σ : SiteRelocation} {w w' : SequentVertex}

theorem MovesBelow.root (h : σ.MovesBelow w w') : σ.map (.address w) = .address w' := by
  simpa using h []

theorem MovesBelow.child (h : σ.MovesBelow w w') (b : Branch) :
    σ.MovesBelow (MLL.child w b) (MLL.child w' b) := fun π => by
  show σ.map (.address (w.1, (w.2 ++ [b]) ++ π)) = .address (w'.1, (w'.2 ++ [b]) ++ π)
  rw [List.append_assoc, List.append_assoc]
  exact h (b :: π)

end SiteRelocation

/-! ## Congruence of the bundled connectives -/

namespace IndexedBehaviour

variable {U : PreBehaviour signature}

theorem par_congr {A A' B B' : IndexedBehaviour U} (eA : A = A') (eB : B = B')
    (h : Apart A.sites B.sites) (h' : Apart A'.sites B'.sites) : A.par B h = A'.par B' h' := by
  subst eA eB
  rfl

theorem tensor_congr {A A' B B' : IndexedBehaviour U} (eA : A = A') (eB : B = B')
    (h : Apart A.sites B.sites) (h' : Apart A'.sites B'.sites) :
    A.tensor B h = A'.tensor B' h' := by
  subst eA eB
  rfl

/-- **The empty-site neutral object on the left.** -/
theorem one_par (hU : PreBehaviour.BaseUniverse selectStable U) (A : IndexedBehaviour U) :
    (one hU).par A (fun _ h _ => h) = A :=
  (par_comm hU _ _ _).trans (par_one hU A)

/-- **The par of the linear universe exchanges its first two operands**, at pairwise apart
sites. -/
theorem par_left_comm_linear (A B C : IndexedBehaviour linearBase) (hAB : Apart A.sites B.sites)
    (hBC : Apart B.sites C.sites) (hAC : Apart A.sites C.sites) :
    A.par (B.par C hBC) (fun ℓ h₁ h => h.elim (hAB ℓ h₁) (hAC ℓ h₁)) =
      B.par (A.par C hAC) (fun ℓ h₂ h => h.elim (fun h₁ => hAB ℓ h₁ h₂) (hBC ℓ h₂)) := by
  rw [par_assoc_linear A B C hAB hBC hAC,
    par_congr (par_comm baseUniverse_linearBase A B hAB) rfl _
      (fun ℓ h h₃ => h.elim (fun h₂ => hBC ℓ h₂ h₃) fun h₁ => hAC ℓ h₁ h₃),
    ← par_assoc_linear B A C (fun ℓ h₂ h₁ => hAB ℓ h₁ h₂) hAC hBC]

end IndexedBehaviour

/-! ## The interpretation of formulas -/

namespace LocatedBasis

variable {U : PreBehaviour signature} (Ω : LocatedBasis U)

/-- **The interpretation, with its sites below its address.** -/
def interpBelow : (A : Formula) → (w : SequentVertex) →
    {X : IndexedBehaviour U // ∀ ℓ, X.sites ℓ → Below w ℓ}
  | .atom i, w => ⟨Ω.behaviour i w, fun ℓ h => by
      rw [Ω.sites_eq] at h
      exact h ▸ below_self w⟩
  | .negAtom i, w => ⟨(Ω.behaviour i w).neg, fun ℓ h => by
      change (Ω.behaviour i w).sites ℓ at h
      rw [Ω.sites_eq] at h
      exact h ▸ below_self w⟩
  | .tensor a b, w =>
      ⟨(interpBelow a (child w .left)).1.tensor (interpBelow b (child w .right)).1
          (fun ℓ h₁ h₂ => apart_children w ℓ ((interpBelow a _).2 ℓ h₁)
            ((interpBelow b _).2 ℓ h₂)),
        fun ℓ h => h.elim (fun h => below_of_child ((interpBelow a _).2 ℓ h))
          (fun h => below_of_child ((interpBelow b _).2 ℓ h))⟩
  | .par a b, w =>
      ⟨(interpBelow a (child w .left)).1.par (interpBelow b (child w .right)).1
          (fun ℓ h₁ h₂ => apart_children w ℓ ((interpBelow a _).2 ℓ h₁)
            ((interpBelow b _).2 ℓ h₂)),
        fun ℓ h => h.elim (fun h => below_of_child ((interpBelow a _).2 ℓ h))
          (fun h => below_of_child ((interpBelow b _).2 ℓ h))⟩

/-- **The interpretation `⟦A⟧` at the sequent address `w`** (ES2022 Def 6.2, reconstructed): an
indexed behaviour at address sites below `w`. -/
def interp (A : Formula) (w : SequentVertex) : IndexedBehaviour U := (Ω.interpBelow A w).1

/-- **Its sites are below its address.** -/
theorem interp_below (A : Formula) (w : SequentVertex) {ℓ : StableSite}
    (h : (Ω.interp A w).sites ℓ) : Below w ℓ :=
  (Ω.interpBelow A w).2 ℓ h

/-- **The premises of a connective are at apart sites.** -/
theorem interp_apart (a b : Formula) (w : SequentVertex) :
    Apart (Ω.interp a (child w .left)).sites (Ω.interp b (child w .right)).sites :=
  fun ℓ h₁ h₂ => apart_children w ℓ (Ω.interp_below a _ h₁) (Ω.interp_below b _ h₂)

theorem interp_atom (i : Nat) (w : SequentVertex) : Ω.interp (.atom i) w = Ω.behaviour i w := rfl

theorem interp_negAtom (i : Nat) (w : SequentVertex) :
    Ω.interp (.negAtom i) w = (Ω.behaviour i w).neg := rfl

theorem interp_tensor (a b : Formula) (w : SequentVertex) :
    Ω.interp (.tensor a b) w =
      (Ω.interp a (child w .left)).tensor (Ω.interp b (child w .right)) (Ω.interp_apart a b w) :=
  rfl

theorem interp_par (a b : Formula) (w : SequentVertex) :
    Ω.interp (.par a b) w =
      (Ω.interp a (child w .left)).par (Ω.interp b (child w .right)) (Ω.interp_apart a b w) :=
  rfl

/-- **De Morgan through the recursion**: `⟦A^⊥⟧ = ⟦A⟧^⊥` at every address, for a base, by
#299's involution, De Morgan and duality. -/
theorem interp_dual (hU : PreBehaviour.BaseUniverse selectStable U) :
    ∀ (A : Formula) (w : SequentVertex), Ω.interp A.dual w = (Ω.interp A w).neg
  | .atom _, _ => rfl
  | .negAtom i, w => (IndexedBehaviour.neg_neg hU (Ω.behaviour i w)).symm
  | .tensor a b, w => by
      show Ω.interp (.par a.dual b.dual) w = _
      rw [interp_par, interp_tensor, IndexedBehaviour.neg_tensor hU]
      exact IndexedBehaviour.par_congr (interp_dual hU a _) (interp_dual hU b _) _ _
  | .par a b, w => by
      show Ω.interp (.tensor a.dual b.dual) w = _
      rw [interp_tensor, interp_par, IndexedBehaviour.neg_par hU]
      exact IndexedBehaviour.tensor_congr (interp_dual hU a _) (interp_dual hU b _) _ _

end LocatedBasis

/-! ## Sequents, in the linear base -/

namespace LocatedBasis

variable (Ω : LocatedBasis linearBase)

/-- **The par of conclusions with pairwise distinct indices**, with its sites at their
indices. Each conclusion `(C, k)` is `⟦C⟧` at `(k, [])`; the empty list is #299's empty-site
neutral object. -/
noncomputable def conclusionsAt : (Γ : List (Formula × Nat)) → (Γ.map Prod.snd).Nodup →
    {X : IndexedBehaviour linearBase // ∀ ℓ, X.sites ℓ → ∃ c ∈ Γ, ℓ.index = c.2}
  | [], _ => ⟨IndexedBehaviour.one baseUniverse_linearBase, fun _ h => h.elim⟩
  | (C, k) :: Γ, h =>
      ⟨(Ω.interp C (k, [])).par (conclusionsAt Γ (List.nodup_cons.mp h).2).1
          (fun ℓ h₁ h₂ => by
            obtain ⟨c, hc, e⟩ := (conclusionsAt Γ (List.nodup_cons.mp h).2).2 ℓ h₂
            have hk : ℓ.index = k := index_of_below (Ω.interp_below C _ h₁)
            exact (List.nodup_cons.mp h).1 (List.mem_map.mpr ⟨c, hc, e.symm.trans hk⟩)),
        fun ℓ h' => h'.elim
          (fun h₁ => ⟨(C, k), List.mem_cons_self, index_of_below (Ω.interp_below C _ h₁)⟩)
          (fun h₂ => by
            obtain ⟨c, hc, e⟩ := (conclusionsAt Γ (List.nodup_cons.mp h).2).2 ℓ h₂
            exact ⟨c, List.mem_cons_of_mem _ hc, e⟩)⟩

/-- **The interpretation of conclusions with pairwise distinct indices**: the iterated indexed
par of their formulas at their indices, right-nested. -/
noncomputable def conclusions (Γ : List (Formula × Nat)) (h : (Γ.map Prod.snd).Nodup) :
    IndexedBehaviour linearBase :=
  (Ω.conclusionsAt Γ h).1

theorem conclusions_sites (Γ : List (Formula × Nat)) (h : (Γ.map Prod.snd).Nodup)
    {ℓ : StableSite} (hℓ : (Ω.conclusions Γ h).sites ℓ) : ∃ c ∈ Γ, ℓ.index = c.2 :=
  (Ω.conclusionsAt Γ h).2 ℓ hℓ

/-- **Conclusions at disjoint sets of indices are at apart sites.** -/
theorem conclusions_apart {Γ Δ : List (Formula × Nat)} (hΓ : (Γ.map Prod.snd).Nodup)
    (hΔ : (Δ.map Prod.snd).Nodup) (h : ∀ c ∈ Γ, ∀ d ∈ Δ, c.2 ≠ d.2) :
    Apart (Ω.conclusions Γ hΓ).sites (Ω.conclusions Δ hΔ).sites := fun ℓ h₁ h₂ => by
  obtain ⟨c, hc, e⟩ := Ω.conclusions_sites Γ hΓ h₁
  obtain ⟨d, hd, e'⟩ := Ω.conclusions_sites Δ hΔ h₂
  exact h c hc d hd (e.symm.trans e')

/-- **Two conclusions at distinct indices are at apart sites.** -/
theorem apart_conclusion {C D : Formula} {k m : Nat} (h : k ≠ m) :
    Apart (Ω.interp C (k, [])).sites (Ω.interp D (m, [])).sites := fun _ h₁ h₂ =>
  h ((index_of_below (Ω.interp_below C _ h₁)).symm.trans (index_of_below (Ω.interp_below D _ h₂)))

/-- **A conclusion at an index the others do not have is apart from them.** -/
theorem apart_conclusions {C : Formula} {k : Nat} {Γ : List (Formula × Nat)}
    (hΓ : (Γ.map Prod.snd).Nodup) (hk : k ∉ Γ.map Prod.snd) :
    Apart (Ω.interp C (k, [])).sites (Ω.conclusions Γ hΓ).sites := fun ℓ h₁ h₂ => by
  obtain ⟨c, hc, e⟩ := Ω.conclusions_sites Γ hΓ h₂
  exact hk (List.mem_map.mpr ⟨c, hc, e.symm.trans (index_of_below (Ω.interp_below C _ h₁))⟩)

theorem conclusions_nil (h : (([] : List (Formula × Nat)).map Prod.snd).Nodup) :
    Ω.conclusions [] h = IndexedBehaviour.one baseUniverse_linearBase := rfl

theorem conclusions_cons (C : Formula) (k : Nat) (Γ : List (Formula × Nat))
    (h : (((C, k) :: Γ).map Prod.snd).Nodup) :
    Ω.conclusions ((C, k) :: Γ) h =
      (Ω.interp C (k, [])).par (Ω.conclusions Γ (List.nodup_cons.mp h).2)
        (Ω.apart_conclusions _ (List.nodup_cons.mp h).1) :=
  rfl

/-- **The bracketing does not matter**: conclusions `Γ ++ Δ`, at disjoint sets of indices, are
the par of `Γ`'s and `Δ`'s, by #301's associativity of the bundled par in the linear universe. -/
theorem conclusions_append :
    ∀ (Γ Δ : List (Formula × Nat)) (h : ((Γ ++ Δ).map Prod.snd).Nodup)
      (hΓ : (Γ.map Prod.snd).Nodup) (hΔ : (Δ.map Prod.snd).Nodup)
      (hΓΔ : ∀ c ∈ Γ, ∀ d ∈ Δ, c.2 ≠ d.2),
      Ω.conclusions (Γ ++ Δ) h =
        (Ω.conclusions Γ hΓ).par (Ω.conclusions Δ hΔ) (Ω.conclusions_apart hΓ hΔ hΓΔ)
  | [], Δ, _, _, _, _ => (IndexedBehaviour.one_par baseUniverse_linearBase _).symm
  | (C, k) :: Γ, Δ, h, hΓ, hΔ, hΓΔ => by
      have h' := List.nodup_cons.mp h
      have hΓ' := List.nodup_cons.mp hΓ
      have hΓΔ' : ∀ c ∈ Γ, ∀ d ∈ Δ, c.2 ≠ d.2 := fun c hc => hΓΔ c (List.mem_cons_of_mem _ hc)
      show Ω.conclusions ((C, k) :: (Γ ++ Δ)) h = _
      rw [Ω.conclusions_cons C k (Γ ++ Δ)]
      exact (IndexedBehaviour.par_congr rfl (conclusions_append Γ Δ h'.2 hΓ'.2 hΔ hΓΔ') _ _).trans
        (IndexedBehaviour.par_assoc_linear _ _ _ (Ω.apart_conclusions hΓ'.2 hΓ'.1)
          (Ω.conclusions_apart hΓ'.2 hΔ hΓΔ')
          (Ω.apart_conclusions hΔ fun hk => by
            obtain ⟨d, hd, e⟩ := List.mem_map.mp hk
            exact hΓΔ (C, k) List.mem_cons_self d hd e.symm))

/-- **Nor does the order**: a permutation of the conclusions, each keeping its index, gives the
same indexed behaviour, by #299's commutativity and #301's associativity. -/
theorem conclusions_perm {Γ Γ' : List (Formula × Nat)} (p : Γ.Perm Γ') :
    ∀ (h : (Γ.map Prod.snd).Nodup) (h' : (Γ'.map Prod.snd).Nodup),
      Ω.conclusions Γ h = Ω.conclusions Γ' h' := by
  induction p with
  | nil => intro _ _; rfl
  | cons x _ ih =>
      intro h h'
      obtain ⟨C, k⟩ := x
      rw [conclusions_cons, conclusions_cons]
      exact IndexedBehaviour.par_congr rfl (ih _ _) _ _
  | swap x y l =>
      intro h _
      obtain ⟨C, k⟩ := x
      obtain ⟨D, m⟩ := y
      have hD := List.nodup_cons.mp h
      have hC := List.nodup_cons.mp hD.2
      have hmk : m ≠ k := fun e => hD.1 (by simp [e])
      have hml : m ∉ l.map Prod.snd := fun hm => hD.1 (List.mem_cons_of_mem _ hm)
      exact IndexedBehaviour.par_left_comm_linear (Ω.interp D (m, [])) (Ω.interp C (k, []))
        (Ω.conclusions l hC.2) (Ω.apart_conclusion hmk) (Ω.apart_conclusions hC.2 hC.1)
        (Ω.apart_conclusions hC.2 hml)
  | trans p₁ _ ih₁ ih₂ =>
      intro h h'
      exact (ih₁ h ((p₁.map Prod.snd).nodup_iff.mp h)).trans (ih₂ _ h')

/-- **A sequent's formulas with their indices** from `k`. -/
def indexed : List Formula → Nat → List (Formula × Nat)
  | [], _ => []
  | C :: Γ, k => (C, k) :: indexed Γ (k + 1)

theorem map_snd_indexed : ∀ (Γ : List Formula) (k : Nat),
    (indexed Γ k).map Prod.snd = List.range' k Γ.length
  | [], _ => rfl
  | _ :: Γ, k => by
      simp only [indexed, List.map_cons, List.length_cons, List.range'_succ]
      rw [map_snd_indexed Γ (k + 1)]

theorem nodup_indexed (Γ : List Formula) (k : Nat) : ((indexed Γ k).map Prod.snd).Nodup := by
  rw [map_snd_indexed]
  exact List.nodup_range' ..

/-- **The interpretation of a sequent** `⊢ C₀, …, Cₙ₋₁` (ES2022 Def 6.2, reconstructed): the
iterated indexed par of `⟦Cₖ⟧` at `(k, [])`. -/
noncomputable def sequent (Γ : List Formula) : IndexedBehaviour linearBase :=
  Ω.conclusions (indexed Γ 0) (nodup_indexed Γ 0)

/-- **One conclusion is its formula.** -/
theorem sequent_singleton (C : Formula) : Ω.sequent [C] = Ω.interp C (0, []) :=
  (Ω.conclusions_cons C 0 [] (nodup_indexed [C] 0)).trans
    (IndexedBehaviour.par_one baseUniverse_linearBase _)

/-- **Remark 6.3, reconstructed**: the axiom `⊢ Xᵢ, Xᵢ^⊥` is the par of `Ω i (0, [])` and the
negation of `Ω i (1, [])`. -/
theorem sequent_axiom (i : Nat) :
    Ω.sequent [.atom i, .negAtom i] =
      (Ω.behaviour i (0, [])).par (Ω.behaviour i (1, [])).neg (Ω.apart (by decide) i i) :=
  (Ω.conclusions_cons (.atom i) 0 [(.negAtom i, 1)] (nodup_indexed [.atom i, .negAtom i] 0)).trans
    (IndexedBehaviour.par_congr rfl ((Ω.conclusions_cons (.negAtom i) 1 [] _).trans
      (IndexedBehaviour.par_one baseUniverse_linearBase _)) _ _)

/-- **With the adapter**: the axiom's constellations are the local par, at the two conclusions'
address sites, of `Ω i (0, [])` and the negation of a relocation of it. -/
theorem sequent_axiom_relocated (i : Nat) :
    ∃ ρ : SiteRelocation, ρ.map (.address (0, [])) = .address (1, []) ∧
      (Ω.sequent [.atom i, .negAtom i]).carrier =
        parAt linearBase (addressSite (0, [])) (addressSite (1, []))
          (Ω.behaviour i (0, [])).carrier
          (negAt linearBase (addressSite (1, []))
            (PreBehaviour.image ρ.relocate (Ω.behaviour i (0, [])).carrier)) := by
  obtain ⟨ρ, hρ, e⟩ := Ω.adapter i (0, []) (1, [])
  refine ⟨ρ, hρ, ?_⟩
  rw [sequent_axiom]
  show parAt linearBase (Ω.behaviour i (0, [])).sites (Ω.behaviour i (1, [])).sites _
      (negAt linearBase (Ω.behaviour i (1, [])).sites (Ω.behaviour i (1, [])).carrier) = _
  rw [Ω.sites_eq, Ω.sites_eq, e]

end LocatedBasis

end TranscendentalSyntax.MLL
