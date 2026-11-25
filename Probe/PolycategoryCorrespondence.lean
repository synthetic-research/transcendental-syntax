import Probe.PolycategoryProofIdentity

/-!
# Probe (research only, #58 C3): the compositional correspondence for the calculus G

The milestone after A2's kernel (`lit/proof-identity-design.md` §6). Every result is [Lean].

**Three `∗`-polycategories with units, on the formulas**:
- `DerivE Γ`, the cut-free G-derivations of `Γ` up to `GDeriv.Equiv` (`derivSetoid`);
- `NetE Γ`, the G-nets on the root placement of `Γ` up to `~E` (`Probe/PolycategoryGNetStar.lean`);
- `HomE Γ`, the sign-tested arrows up to `~E` (`Probe/PolycategoryErasedStar.lean`).

**The bijection** `derivToNet`, `[d] ↦ [d.gnet]`.
- It is well defined and injective by A2's kernel, `GDeriv.gnet_sameErased_iff`
  (`derivToNet_injective`).
- It is onto by sequentialisation, `GNet.exists_gderiv_net`, over every list
  (`derivToNet_surjective`): there is no G-net on the empty placement (`GNet.nil_elim`). The
  inverse `netToDeriv` chooses a reconstruction, whose class is unique.
- In `HomE`, the G-net of a class is its interpretation up to `~E` (`netToHom_derivToNet`, from
  `GDeriv.interp_eq_net`). So two cut-free derivations are `GDeriv.Equiv` exactly when their
  interpretations are `~E` (`DerivE.mk_eq_iff_interp`).

**The static correspondence, and where it stops** (`GDeriv.net_staticCorrespondence`, no `hMGU`).
- (i) `[d] ↦ [d.net]` is well defined and injective up to presentation
  (`GDeriv.net_presentationEquivalent_iff`).
- (ii) Every correct G-net is presented by the net of a cut-free derivation
  (`GNet.exists_gderiv_net`).

So the G-nets up to presentation inject into `DerivE Γ`; this is not a bijection. The missing leg
(iii) says that the net of every cut-free derivation presents a G-net. In Lean it holds only
through `GDeriv.gnet`, whose sign test comes from the interpretation, which executes;
`GDeriv.net_correspondence` states (i)–(iii) with `hMGU`. A static (iii) would need condition (e) of
`VarSide` from layer 2's desequentialisation: the converses of `GNet.tree_of_switching` and of
`Tree.isTree_kernelGraph` (`IsTree` → `Tree`), which review 9 recorded as not formalised.

**Composition, syntactically: cut, then cut-free reconstruction.**
- **The cut-form** (`cutForm A d₂ d₁`). The cut of `d₁` and `d₂`, after the exchange words
  `[0, …, |Δ₁| − 1]` and `[0, …, |Ψ₁| − 1]` bring `A` and `A^⊥` to the front (`swapWord_front`),
  read over `Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂`.
- **Its interpretation is Shulman's composite of the interpretations**, for all derivations, with
  or without cuts (`GDeriv.interp_cutForm`). The proof uses `interp`'s `cut` and `exch` clauses and
  equivariance (2.7), whose induced permutation is here the identity (`cutSum_frontIso`). The
  permutation of the front word is computed on positions (`frontIso_pos`, `snd_wordIso`).
- **`compD`** is the class of a chosen cut-free reconstruction of the cut-form
  (`GDeriv.reconstruct`). One exists by sequentialisation, read through `gnetIso`
  (`GDeriv.exists_reconstruction`). The class does not depend on the choice, by A2's kernel. No cut
  is rewritten, so no confluence of cut reduction is used.
- **The characterisation** (`compD_eq_cut_iff`, `compD_eq_cut`). The composite of `[d₂]` and `[d₁]`
  is the class of a cut-free `d` exactly when the interpretation of `d` is that of the cut-form up
  to `~E`. In particular it is the class of any `d` with the same interpretation, `GDeriv.interp`'s
  equality `~ps` (`compD_eq_cut_of_interp`).
- **Such a `d` exists**, up to `~E` by sequentialisation (`exists_compD_eq_cut`), and also up to
  `~ps` (`exists_compD_eq_cut_interp`). The second holds because the composite of two derivation
  nets has no plain ray: it presents the frozen contraction of the fused blocks
  (`wiredCut_contraction`, `ProbeGNetFusion.gnetComp_fusedBlocks`).
- `derivToNet` sends `compD` to `compN` (`derivToNet_compD`).

**The action, syntactically: exchange words.**
- `GDeriv.exchAt` and `GDeriv.exchWord` are exchanges at any position and words of them, as
  `CDeriv.exchAt` and `CDeriv.exchWord`. `wordIso V L`, the permutation of a word, is §6's `perm V`.
- Every permutation of lists is the permutation of a word (`exists_wordIso`). The proof is bubble
  sort (`Coxeter.exists_word`) on the new positions, reversed (`snd_wordIso`).
- `actD σ` applies the exchange word of a chosen word realising `σ`. It is well defined by A2's
  kernel in its static form, as an exchange relocates the net (`GDeriv.net_exch`); no `hMGU`.
- §6's compatibility, `(exchWord V d).gnet ~E actN (perm V) d.gnet`, is `derivToNet_exchWord`, on
  representatives `GDeriv.gnet_exchWord_sameErased`. It follows from `interp`'s `exch` clause and
  `GDeriv.interp_eq_net`. Any word realising `σ` gives the action (`actD_mk_eq`), and
  `derivToNet_actD` follows.

**The identities, syntactically.**
- `identD A` is the class of the η-expanded derivation of `⊢ A, A^⊥` (`identDeriv`), with `A` at
  the root `0` and `A^⊥` at the root `1`, as `identN` places them.
- Its net is the canonical identity `etaWires A (0, []) (1, [])`, on the nose and statically
  (`net_identDeriv`). This uses `GDeriv.net_ofDerivation`: the net of a MIX-free derivation is its
  polarised vehicle. Hence `derivToNet_identD`.

**The isomorphisms** (`StarIsoUnits`).
- `derivIso : DerivE ≅ NetE`, with `actD`, `compD`, `identD` on one side and `actN`, `compN`,
  `identN` on the other.
- `derivHomIso : DerivE ≅ HomE` is `derivIso` followed by `gnetIso` (`StarIsoUnits.trans`). On a
  class it is the interpretation up to `~E` (`derivHomIso_mk`).
- `derivArrows_rightStarUnits`: Shulman's Definition 7.2 for `X = {0} × N`, with units, holds on
  `DerivE`, transferred from `gnetArrows_rightStarUnits` (`RightStarPolycategory.of_surjective`).

**What is new, and what is transport.**
- New: the cut-form and its interpretation, composition by reconstruction with its
  characterisation, exchange words and their permutations, every permutation as a word, the static
  action, the identity derivation's net, and the reconstruction up to `~ps`.
- Transported: the laws of Definition 7.2 on `DerivE`, and the continuation to `HomE`.
- The operations on `DerivE` are syntactic. That `derivToNet` preserves them is proved, not
  transported.

**`hMGU`** is the first explicit argument wherever it appears.
- It appears wherever the interpretation (`GDeriv.interp`) or the G-net of a derivation
  (`GDeriv.gnet`) does, since both execute: `derivToNet`, `netToDeriv` and the statements about
  them, the interpretation lemmas (`GDeriv.interp_exchWord`, `GDeriv.interp_cutForm`),
  `GDeriv.reconstruct` and `compD` (the reconstruction is chosen through the interpretation),
  `actD_mk_eq`, `GDeriv.net_correspondence`, the isomorphisms and the laws.
- Static, without `hMGU`: `DerivE`, `GDeriv.net_staticCorrespondence`, `cutForm`, `actD` and its
  well-definedness, `identD`, `net_identDeriv`, `GDeriv.net_ofDerivation`, `GDeriv.net_exch`, and
  the words and their permutations (`exists_wordIso`).

**Not claimed.**
- Cut elimination as a rewriting system: the reconstruction is chosen, not computed, and nothing
  here rewrites a cut.
- Confluence.
- A static composition: `GNet.fuse` is not built (`Probe/PolycategoryGNetFusion.lean`), so `compD`
  goes through `GNet.comp`, which executes.
- Anything about MLL or Kotzig.

**Deviations from §6.**
- The static bijection holds only as (i) and (ii), above; agreed with the coordinator.
- "Same interpretation" is read up to `~E` in the main characterisation, since `DerivE` and `NetE`
  are taken up to `~E` and `GDeriv.interp` up to `~ps`. The literal `~ps` reading holds as well
  (`compD_eq_cut_of_interp`, `exists_compD_eq_cut_interp`).
- `compD` is defined syntactically, by a chosen reconstruction, rather than by transport, one of
  the two options of the brief. `actD` is syntactic for every permutation, through
  `exists_wordIso`.

Scope: the cut-free G-derivations of the localised stellar model, unchanged, on root placements.
-/

namespace TranscendentalSyntax.MLL.ProbeMultiplicative

open SourceStellar LocalisedStellar
open LocalisedStellar.FrozenCutRelocation (PlainSiteEquivalent mapRays_equiv rename_ray)
open ProbeGNetStar
open ProbeErasedStar (HomE clsE homActE homCompE homIdentE)

/-! ## The cut-free derivations up to `GDeriv.Equiv`, and the bijection onto `NetE` -/

section Quotient

/-- **`GDeriv.Equiv` on the cut-free G-derivations of `Γ`**, an equivalence: `GEquiv` contains
the identity (`GEquiv.refl`) and is generated with symmetry and transitivity. -/
def derivSetoid (Γ : List Formula) : Setoid {d : GDeriv Γ // d.CutFree} where
  r d d' := GDeriv.Equiv d.1 d'.1 d.2 d'.2
  iseqv := ⟨fun _ => GEquiv.refl _, fun h => GEquiv.symm h, fun h h' => GEquiv.trans h h'⟩

/-- **The cut-free G-derivations of `Γ` up to `GDeriv.Equiv`.** -/
def DerivE (Γ : List Formula) : Type := Quotient (derivSetoid Γ)

/-- **The class of a cut-free derivation.** -/
def DerivE.mk {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) : DerivE Γ :=
  Quotient.mk (derivSetoid Γ) ⟨d, hd⟩

theorem DerivE.mk_eq_iff {Γ : List Formula} {d d' : GDeriv Γ} {hd : d.CutFree}
    {hd' : d'.CutFree} : DerivE.mk d hd = DerivE.mk d' hd' ↔ GDeriv.Equiv d d' hd hd' :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

@[elab_as_elim]
theorem DerivE.ind {Γ : List Formula} {P : DerivE Γ → Prop}
    (h : ∀ (d : GDeriv Γ) (hd : d.CutFree), P (DerivE.mk d hd)) (x : DerivE Γ) : P x :=
  Quotient.ind (fun d => h d.1 d.2) x

/-- **No G-net on the empty placement**: condition (e) gives a site (`VarSide.exists_site`). -/
theorem GNet.nil_elim (N : GNet (rootPlacement [] 0)) : False := by
  obtain ⟨ℓ, c, hc, -⟩ := N.side.exists_site (rootPlacement_apart [] 0)
  exact absurd hc (List.not_mem_nil)

/-- **Every G-net is presented by the net of a cut-free derivation**, over every list: for the
empty list there is no G-net. Static. -/
theorem GNet.exists_gderiv_net' {Γ : List Formula} (N : GNet (rootPlacement Γ 0)) :
    ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars := by
  cases Γ with
  | nil => exact (GNet.nil_elim N).elim
  | cons A Γ => exact GNet.exists_gderiv_net (List.cons_ne_nil A Γ) N

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The G-net of a class** (`[d] ↦ [d.gnet]`), well defined by A2's kernel
(`GDeriv.gnet_sameErased_iff`, ⟸). -/
noncomputable def derivToNet {Γ : List Formula} : DerivE Γ → NetE Γ :=
  Quotient.lift (fun d => Quotient.mk (gnetSetoid Γ) (d.1.gnet hMGU d.2))
    fun d d' e => Quotient.sound ((GDeriv.gnet_sameErased_iff hMGU d.1 d'.1 d.2 d'.2).2 e)

theorem derivToNet_mk {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    derivToNet hMGU (DerivE.mk d hd) = Quotient.mk (gnetSetoid Γ) (d.gnet hMGU hd) := rfl

/-- **Injective: A2's kernel** (`GDeriv.gnet_sameErased_iff`, ⟹). -/
theorem derivToNet_injective {Γ : List Formula} :
    Function.Injective (derivToNet hMGU (Γ := Γ)) := fun a b =>
  Quotient.inductionOn₂ a b fun d d' h =>
    Quotient.sound ((GDeriv.gnet_sameErased_iff hMGU d.1 d'.1 d.2 d'.2).1 (Quotient.exact h))

/-- **Surjective: sequentialisation** (`GNet.exists_gderiv_net`), over every list. -/
theorem derivToNet_surjective {Γ : List Formula} :
    Function.Surjective (derivToNet hMGU (Γ := Γ)) := fun n =>
  Quotient.inductionOn n fun N => by
    obtain ⟨d, hd, e⟩ := GNet.exists_gderiv_net' N
    refine ⟨DerivE.mk d hd, Quotient.sound ?_⟩
    show SameErased (d.gnet hMGU hd).stars N.stars
    rw [GDeriv.gnet_stars]
    exact SameErased.of_equivalent e

/-- **The inverse**: a choice of a cut-free reconstruction, whose class is unique. -/
noncomputable def netToDeriv {Γ : List Formula} (n : NetE Γ) : DerivE Γ :=
  Classical.choose (derivToNet_surjective hMGU n)

theorem derivToNet_netToDeriv {Γ : List Formula} (n : NetE Γ) :
    derivToNet hMGU (netToDeriv hMGU n) = n :=
  Classical.choose_spec (derivToNet_surjective hMGU n)

theorem netToDeriv_derivToNet {Γ : List Formula} (x : DerivE Γ) :
    netToDeriv hMGU (derivToNet hMGU x) = x :=
  derivToNet_injective hMGU (derivToNet_netToDeriv hMGU _)

end Quotient

/-! ## The correspondence with the G-nets up to presentation -/

section Static

/-- **The static correspondence, without `hMGU`: injective, and onto the correct G-nets' classes
from the G-net side.** (i) `[d] ↦ [d.net]` is well defined and injective up to presentation (A2's
kernel, `GDeriv.net_presentationEquivalent_iff`). (ii) Every correct G-net is presented by the net
of a cut-free derivation (`GNet.exists_gderiv_net`). It is not a bijection: that the net of every
cut-free derivation presents a G-net is (iii) of `GDeriv.net_correspondence`, which takes
`hMGU`. -/
theorem GDeriv.net_staticCorrespondence (Γ : List Formula) :
    (∀ (d d' : GDeriv Γ) (hd : d.CutFree) (hd' : d'.CutFree),
        d.net.PresentationEquivalent d'.net ↔ GDeriv.Equiv d d' hd hd') ∧
      ∀ N : GNet (rootPlacement Γ 0),
        ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars :=
  ⟨GDeriv.net_presentationEquivalent_iff, GNet.exists_gderiv_net'⟩

/-- **The one-to-one correspondence**: (i) and (ii) of `GDeriv.net_staticCorrespondence`, and
(iii) the net of every cut-free derivation is the stars of a G-net, `GDeriv.gnet`
(`GDeriv.gnet_stars`), which takes `hMGU`. So `[d] ↦ [d.net]` is a bijection from the cut-free
derivations up to `GDeriv.Equiv` onto the correct G-nets up to presentation. -/
theorem GDeriv.net_correspondence (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists
    signature (Fin n)) (Γ : List Formula) :
    (∀ (d d' : GDeriv Γ) (hd : d.CutFree) (hd' : d'.CutFree),
        d.net.PresentationEquivalent d'.net ↔ GDeriv.Equiv d d' hd hd') ∧
      (∀ N : GNet (rootPlacement Γ 0),
        ∃ d : GDeriv Γ, d.CutFree ∧ d.net.PresentationEquivalent N.stars) ∧
      ∀ d : GDeriv Γ, d.CutFree → ∃ N : GNet (rootPlacement Γ 0), N.stars = d.net :=
  ⟨GDeriv.net_presentationEquivalent_iff, GNet.exists_gderiv_net',
    fun d hd => ⟨d.gnet hMGU hd, d.gnet_stars hMGU hd⟩⟩

end Static

/-! ## The bridge to `HomE`: the interpretation, up to `~E` -/

section Interp

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The G-net of a class, read in `HomE`, is its interpretation up to `~E`**:
`GDeriv.interp_eq_net` and `GDeriv.gnet_stars`. -/
theorem netToHom_derivToNet {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    netToHom hMGU (derivToNet hMGU (DerivE.mk d hd)) = clsE hMGU (d.interp hMGU) := by
  obtain ⟨h, e⟩ := d.interp_eq_net hMGU hd
  rw [← e]
  exact congrArg (clsE hMGU) ((signTestedOver_closed hMGU).laws.cls_eq _ _
    (by rw [GDeriv.gnet_stars]; exact PlainSiteEquivalent.refl _))

/-- **A class is determined by its interpretation up to `~E`.** -/
theorem derivToNet_eq_iff {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) (n : NetE Γ) :
    derivToNet hMGU (DerivE.mk d hd) = n ↔ clsE hMGU (d.interp hMGU) = netToHom hMGU n := by
  rw [← netToHom_derivToNet hMGU d hd]
  exact ⟨congrArg _, fun h => (gnetIso hMGU).toFun_injective h⟩

/-- **Two cut-free derivations are `GDeriv.Equiv` exactly when their interpretations are `~E`**:
A2's kernel, read through the interpretation. -/
theorem DerivE.mk_eq_iff_interp {Γ : List Formula} {d d' : GDeriv Γ} (hd : d.CutFree)
    (hd' : d'.CutFree) :
    DerivE.mk d hd = DerivE.mk d' hd' ↔
      clsE hMGU (d.interp hMGU) = clsE hMGU (d'.interp hMGU) := by
  rw [← netToHom_derivToNet hMGU d hd, ← netToHom_derivToNet hMGU d' hd']
  exact ⟨fun h => by rw [h], fun h =>
    derivToNet_injective hMGU ((gnetIso hMGU).toFun_injective h)⟩

end Interp

/-! ## Exchanges at any position, words of exchanges, and their permutations -/

section Words

/-- **A derivation, read over an equal list.** -/
def GDeriv.cast {L L' : List Formula} (h : L = L') (d : GDeriv L) : GDeriv L' := h ▸ d

theorem GDeriv.cutFree_cast {L L' : List Formula} (h : L = L') {d : GDeriv L} (hd : d.CutFree) :
    (d.cast h).CutFree := by
  subst h
  exact hd

theorem GDeriv.net_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).net = d.net := by
  subst h
  rfl

/-- **The exchange at positions `i` and `i + 1`**, total, as `CDeriv.exchAt`: the rule
`exch (L.take i)` when `i + 1 < L.length`, read over equal lists; `d` otherwise. -/
def GDeriv.exchAt (i : Nat) {L : List Formula} (d : GDeriv L) : GDeriv (Coxeter.swapAt i L) :=
  if h : i + 1 < L.length then
    (GDeriv.exch (L.take i) (d.cast (Coxeter.take_append_getElem h).symm)).cast
      (Coxeter.swapAt_eq_take_append h).symm
  else d.cast (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm

theorem GDeriv.cutFree_exchAt (i : Nat) {L : List Formula} {d : GDeriv L} (hd : d.CutFree) :
    (d.exchAt i).CutFree := by
  unfold GDeriv.exchAt
  split
  · exact GDeriv.cutFree_cast _ (show (GDeriv.exch _ _).CutFree from GDeriv.cutFree_cast _ hd)
  · exact GDeriv.cutFree_cast _ hd

/-- **A word of exchanges**, in functional order: `exchWord (i :: V) d = exchAt i (exchWord V d)`,
as `CDeriv.exchWord`. -/
def GDeriv.exchWord : (V : Coxeter.Word) → {L : List Formula} → GDeriv L →
    GDeriv (Coxeter.swapWord V L)
  | [], _, d => d
  | i :: V, _, d => (d.exchWord V).exchAt i

theorem GDeriv.cutFree_exchWord : ∀ (V : Coxeter.Word) {L : List Formula} {d : GDeriv L},
    d.CutFree → (d.exchWord V).CutFree
  | [], _, _, hd => hd
  | i :: V, _, _, hd => GDeriv.cutFree_exchAt i (GDeriv.cutFree_exchWord V hd)

/-- **The permutation of the exchange at `i` and `i + 1`**: `exchIso` when `i + 1 < L.length`,
read over equal lists; the identity otherwise. -/
def swapIso (i : Nat) (L : List Formula) : ListIso L (Coxeter.swapAt i L) :=
  if h : i + 1 < L.length then
    ((ListIso.ofEq (Coxeter.take_append_getElem h).symm).trans
      (exchIso (L.take i) L[i] L[i + 1] (L.drop (i + 2)))).trans
      (ListIso.ofEq (Coxeter.swapAt_eq_take_append h).symm)
  else ListIso.ofEq (Coxeter.swapAt_of_length_le (Nat.le_of_not_lt h)).symm

/-- **The permutation of a word** (§6's `perm V`): the permutations of its letters, the last
letter first. -/
def wordIso : (V : Coxeter.Word) → (L : List Formula) → ListIso L (Coxeter.swapWord V L)
  | [], L => ListIso.refl L
  | i :: V, L => (wordIso V L).trans (swapIso i (Coxeter.swapWord V L))

/-! ### The interpretation of exchanges: `interp`'s `exch` clause -/

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

theorem GDeriv.interp_exch {Γ₀ : List Formula} {A B : Formula} {Δ : List Formula}
    (d : GDeriv (Γ₀ ++ A :: B :: Δ)) :
    (GDeriv.exch Γ₀ d).interp hMGU = homAct _ (exchIso Γ₀ A B Δ) (d.interp hMGU) := rfl

theorem GDeriv.interp_cut {A : Formula} {Γ Δ : List Formula} (d : GDeriv (A :: Γ))
    (d' : GDeriv (A.dual :: Δ)) :
    (GDeriv.cut d d').interp hMGU = cutHom hMGU (d.interp hMGU) (d'.interp hMGU) := rfl

/-- **A derivation read over an equal list is interpreted by the identity permutation.** -/
theorem GDeriv.interp_cast {L L' : List Formula} (h : L = L') (d : GDeriv L) :
    (d.cast h).interp hMGU = homAct _ (ListIso.ofEq h) (d.interp hMGU) := by
  subst h
  exact (homAct_refl _).symm

theorem GDeriv.interp_exchAt (i : Nat) {L : List Formula} (d : GDeriv L) :
    (d.exchAt i).interp hMGU = homAct _ (swapIso i L) (d.interp hMGU) := by
  by_cases h : i + 1 < L.length
  · simp only [GDeriv.exchAt, swapIso, dite_eq_left h]
    rw [GDeriv.interp_cast, GDeriv.interp_exch, GDeriv.interp_cast, homAct_trans, homAct_trans]
  · simp only [GDeriv.exchAt, swapIso, dite_eq_right h]
    exact GDeriv.interp_cast hMGU _ d

/-- **A word of exchanges is interpreted by the action of its permutation.** -/
theorem GDeriv.interp_exchWord : ∀ (V : Coxeter.Word) {L : List Formula} (d : GDeriv L),
    (d.exchWord V).interp hMGU = homAct _ (wordIso V L) (d.interp hMGU)
  | [], _, _ => (homAct_refl _).symm
  | i :: V, _, d => by
      show ((d.exchWord V).exchAt i).interp hMGU =
        homAct _ ((wordIso V _).trans (swapIso i _)) (d.interp hMGU)
      rw [GDeriv.interp_exchAt, GDeriv.interp_exchWord V d, homAct_trans]

end Words

/-! ## Permutations of positions -/

section Positions

/-- **A permutation is its entries with their new positions.** -/
theorem ListIso.pos_eq_zip {Γ Γ' : List Formula} (σ : ListIso Γ Γ') :
    σ.pos = Γ.zip (σ.pos.map Prod.snd) := by
  conv => lhs; rw [← List.zip_unzip σ.pos]
  rw [List.unzip_fst, List.unzip_snd, σ.fst]

/-- **Two permutations of `Γ` with the same new positions have the same entries.** -/
theorem ListIso.pos_eq_of_snd {Γ Γ₁ Γ₂ : List Formula} (σ : ListIso Γ Γ₁) (τ : ListIso Γ Γ₂)
    (h : σ.pos.map Prod.snd = τ.pos.map Prod.snd) : σ.pos = τ.pos := by
  rw [σ.pos_eq_zip, τ.pos_eq_zip, h]

/-- **The new positions are positions of the target.** -/
theorem ListIso.lt_of_mem {Γ Γ' : List Formula} (σ : ListIso Γ Γ') {c : Formula × Nat}
    (hc : c ∈ σ.pos) : c.2 < Γ'.length := by
  have := List.mem_zipIdx (σ.perm.subset hc)
  omega

theorem ListIso.length_pos {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : σ.pos.length = Γ.length := by
  simpa using congrArg List.length σ.fst

theorem ListIso.length_eq {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : Γ.length = Γ'.length := by
  rw [← σ.length_pos, σ.perm.length_eq, List.length_zipIdx]

theorem snd_zipIdx (Γ : List Formula) : Γ.zipIdx.map Prod.snd = List.range Γ.length := by
  rw [map_snd_zipIdx, List.range_eq_range']

/-- **Composing renames the new positions through the second permutation.** -/
theorem ListIso.snd_trans {Γ Γ' Γ'' : List Formula} (σ : ListIso Γ Γ') (τ : ListIso Γ' Γ'') :
    (σ.trans τ).pos.map Prod.snd =
      (σ.pos.map Prod.snd).map fun k => ((τ.pos.map Prod.snd)[k]?).getD 0 := by
  show (σ.pos.map (ListIso.renameBy τ.pos)).map Prod.snd = _
  rw [List.map_map, List.map_map]
  refine List.map_congr_left fun c _ => ?_
  simp [ListIso.renameBy, List.getElem?_map]

/-- **Renaming through the positions themselves changes nothing.** -/
theorem map_getD_range {l : List Nat} {n : Nat} (h : ∀ k ∈ l, k < n) :
    l.map (fun k => ((List.range n)[k]?).getD 0) = l := by
  conv => rhs; rw [← List.map_id l]
  refine List.map_congr_left fun k hk => ?_
  rw [List.getElem?_range (h k hk)]
  rfl

/-- **Renaming the positions through a list of their length is that list.** -/
theorem range_map_getD (P : List Nat) :
    (List.range P.length).map (fun k => (P[k]?).getD 0) = P := by
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp [List.getElem?_eq_getElem h₂]

/-- **A permutation followed by an identity of lists keeps its entries.** -/
theorem ListIso.pos_trans_ofEq {Γ Γ' Γ'' : List Formula} (σ : ListIso Γ Γ') (h : Γ' = Γ'') :
    (σ.trans (ListIso.ofEq h)).pos = σ.pos := by
  apply ListIso.pos_eq_of_snd
  rw [ListIso.snd_trans]
  show (σ.pos.map Prod.snd).map (fun k => ((Γ''.zipIdx.map Prod.snd)[k]?).getD 0) = _
  rw [snd_zipIdx]
  refine map_getD_range fun k hk => ?_
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hk
  rw [← h]
  exact σ.lt_of_mem hc

/-- **The new positions of an adjacent exchange.** -/
theorem snd_exchIso (Γ₀ : List Formula) (A B : Formula) (Δ : List Formula) :
    (exchIso Γ₀ A B Δ).pos.map Prod.snd =
      List.range' 0 Γ₀.length ++ (Γ₀.length + 1) :: Γ₀.length :: List.range' (Γ₀.length + 2) Δ.length := by
  show (Γ₀.zipIdx ++ [A].zipIdx (Γ₀.length + [B].length) ++ [B].zipIdx Γ₀.length ++
    Δ.zipIdx (Γ₀.length + [B].length + [A].length)).map Prod.snd = _
  simp [List.zipIdx_cons]

/-- **The positions, exchanged at `i`.** -/
theorem swapAt_range (i m : Nat) :
    Coxeter.swapAt i (List.range (i + 2 + m)) =
      List.range' 0 i ++ (i + 1) :: i :: List.range' (i + 2) m := by
  have e : List.range (i + 2 + m) = List.range' 0 i ++ i :: (i + 1) :: List.range' (i + 2) m := by
    rw [List.range_eq_range', Nat.add_assoc, ← List.range'_append_1, Nat.zero_add,
      show 2 + m = m + 1 + 1 by omega, List.range'_succ, List.range'_succ]
  have h := Coxeter.swapAt_append_shift (List.range' 0 i) 0 (i :: (i + 1) :: List.range' (i + 2) m)
  rw [List.length_range', Nat.zero_add] at h
  rw [e, h]
  rfl

/-- **The new positions of the exchange at `i`, `i + 1`**: the positions, exchanged at `i`. -/
theorem snd_swapIso (i : Nat) (L : List Formula) :
    (swapIso i L).pos.map Prod.snd = Coxeter.swapAt i (List.range L.length) := by
  by_cases h : i + 1 < L.length
  · simp only [swapIso, dite_eq_left h]
    rw [ListIso.pos_trans_ofEq, ListIso.snd_trans]
    show List.map _ (List.map Prod.snd (List.zipIdx _)) = _
    have hP : ((exchIso (L.take i) L[i] L[i + 1] (L.drop (i + 2))).pos.map Prod.snd).length =
        (L.take i ++ L[i] :: L[i + 1] :: L.drop (i + 2)).length := by
      rw [List.length_map, ListIso.length_pos]
    rw [snd_zipIdx, ← hP, range_map_getD, snd_exchIso]
    have hi : (L.take i).length = i := List.length_take_of_le (by omega)
    have hn : L.length = i + 2 + (L.drop (i + 2)).length := by
      rw [List.length_drop]; omega
    rw [hi, hn, swapAt_range]
  · simp only [swapIso, dite_eq_right h]
    show List.map Prod.snd (List.zipIdx _) = _
    rw [snd_zipIdx, Coxeter.length_swapAt, Coxeter.swapAt_of_length_le]
    simp only [List.length_range]
    omega

/-- **The new positions of a word**: the positions, acted on by the reversed word. -/
theorem snd_wordIso : ∀ (V : Coxeter.Word) (L : List Formula),
    (wordIso V L).pos.map Prod.snd = Coxeter.swapWord V.reverse (List.range L.length)
  | [], L => snd_zipIdx L
  | i :: V, L => by
      show ((wordIso V L).trans (swapIso i (Coxeter.swapWord V L))).pos.map Prod.snd = _
      rw [ListIso.snd_trans, snd_swapIso, snd_wordIso V L, Coxeter.length_swapWord,
        ← Coxeter.swapWord_map, List.reverse_cons, Coxeter.swapWord_append]
      congr 1
      have := range_map_getD (Coxeter.swapAt i (List.range L.length))
      rwa [Coxeter.length_swapAt, List.length_range] at this

/-- **Lists with permuted indexed forms are equal.** -/
theorem eq_of_zipIdx_perm {α : Type} {l l' : List α} (h : l.zipIdx.Perm l'.zipIdx) : l = l' := by
  have hl : l.length = l'.length := by simpa using h.length_eq
  refine List.ext_getElem hl fun p hp hp' => ?_
  have hm : (l[p], p) ∈ l'.zipIdx :=
    h.subset (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hp))
  have := List.mem_zipIdx_iff_getElem?.1 hm
  rw [List.getElem?_eq_getElem hp'] at this
  exact (Option.some.inj this).symm

/-- **Every permutation is the permutation of a word**: bubble sort (`Coxeter.exists_word`) on
the new positions, reversed. -/
theorem exists_wordIso {Γ Γ' : List Formula} (σ : ListIso Γ Γ') :
    ∃ V : Coxeter.Word, Coxeter.swapWord V Γ = Γ' ∧ (wordIso V Γ).pos = σ.pos := by
  have hp : (List.range Γ.length).Perm (σ.pos.map Prod.snd) := by
    have := σ.perm.map Prod.snd
    rw [snd_zipIdx, ← σ.length_eq] at this
    exact this.symm
  obtain ⟨W, -, hW⟩ := Coxeter.exists_word hp
  have hpos : (wordIso W.reverse Γ).pos = σ.pos :=
    ListIso.pos_eq_of_snd _ _ (by rw [snd_wordIso, List.reverse_reverse, hW])
  refine ⟨W.reverse, eq_of_zipIdx_perm ?_, hpos⟩
  exact (wordIso W.reverse Γ).perm.symm.trans (hpos ▸ σ.perm)

end Positions

/-! ## The cut-form, and its interpretation -/

section CutForm

/-- **The word `[0, 1, …, |Δ₁| − 1]` brings the entry at `|Δ₁|` to the front.** -/
theorem swapWord_front {α : Type} (Δ₁ : List α) (a : α) (Δ₂ : List α) :
    Coxeter.swapWord (List.range' 0 Δ₁.length) (Δ₁ ++ a :: Δ₂) = a :: (Δ₁ ++ Δ₂) := by
  have h := Coxeter.swapWord_append_of_letters (l := Δ₁ ++ [a]) Δ₂
    (V := List.range' 0 Δ₁.length) (fun x hx => by
      rw [List.mem_range'_1] at hx
      simp only [List.length_append, List.length_singleton]
      omega)
  rw [List.append_assoc, List.singleton_append] at h
  rw [h, Coxeter.swapWord_range'_zero]
  rfl

/-- **Its reverse, on the positions, takes the front position to `k`.** -/
theorem swapWord_reverse_front (k m : Nat) :
    Coxeter.swapWord (List.range' 0 k).reverse (List.range (k + 1 + m)) =
      List.range' 1 k ++ 0 :: List.range' (k + 1) m := by
  have h := swapWord_front (List.range' 1 k) 0 (List.range' (k + 1) m)
  rw [List.length_range'] at h
  have e₁ : List.range' 1 k ++ List.range' (k + 1) m = List.range' 1 (k + m) := by
    have := @List.range'_append_1 1 k m
    rwa [Nat.add_comm 1 k] at this
  have e : 0 :: (List.range' 1 k ++ List.range' (k + 1) m) = List.range (k + 1 + m) := by
    rw [e₁, List.range_eq_range', show k + 1 + m = k + m + 1 by omega, List.range'_succ]
  rw [← e, ← h, ← Coxeter.swapWord_append]
  have := Coxeter.swapWord_append_reverse (List.range' 0 k).reverse
    (List.range' 1 k ++ 0 :: List.range' (k + 1) m)
  rwa [List.reverse_reverse] at this

/-- **The permutation bringing `A`, at `|Δ₁|`, to the front, the other entries in order**: the
permutation of the word `[0, 1, …, |Δ₁| − 1]`. -/
def frontIso (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    ListIso (Δ₁ ++ A :: Δ₂) ([] ++ A :: (Δ₁ ++ Δ₂)) :=
  (wordIso (List.range' 0 Δ₁.length) (Δ₁ ++ A :: Δ₂)).trans
    (ListIso.ofEq (swapWord_front Δ₁ A Δ₂))

theorem frontIso_pos (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    (frontIso Δ₁ A Δ₂).pos = Δ₁.zipIdx 1 ++ (A, 0) :: Δ₂.zipIdx (Δ₁.length + 1) := by
  rw [frontIso, ListIso.pos_trans_ofEq, ListIso.pos_eq_zip (wordIso _ _), snd_wordIso]
  have hn : (Δ₁ ++ A :: Δ₂).length = Δ₁.length + 1 + Δ₂.length := by
    simp only [List.length_append, List.length_cons]
    omega
  rw [hn, swapWord_reverse_front, List.zip_append (by simp), List.zip_cons_cons,
    List.zipIdx_eq_zip_range', List.zipIdx_eq_zip_range']

/-- **It keeps the cut entry**, as equivariance asks. -/
theorem frontIso_cut (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    (frontIso Δ₁ A Δ₂).pos[Δ₁.length]? = some (A, ([] : List Formula).length) := by
  rw [frontIso_pos, List.getElem?_append_right (by simp)]
  simp

theorem eraseIdx_front (Δ₁ : List Formula) (A : Formula) (Δ₂ : List Formula) :
    (Δ₁.zipIdx 1 ++ (A, 0) :: Δ₂.zipIdx (Δ₁.length + 1)).eraseIdx Δ₁.length =
      Δ₁.zipIdx 1 ++ Δ₂.zipIdx (Δ₁.length + 1) := by
  rw [List.eraseIdx_append_of_length_le (by simp)]
  simp

theorem map_skip_front (Δ₁ Δ₂ : List Formula) (s : Nat) :
    (Δ₁.zipIdx 1 ++ Δ₂.zipIdx (Δ₁.length + 1)).map (fun c => (c.1, s + ListIso.skipIdx 0 c.2)) =
      (Δ₁ ++ Δ₂).zipIdx s := by
  rw [List.map_append, List.zipIdx_append,
    zipIdx_map_index Δ₁ 1 s (fun i => s + ListIso.skipIdx 0 i)
      (fun j _ => by simp only [ListIso.skipIdx]; split <;> omega),
    zipIdx_map_index Δ₂ (Δ₁.length + 1) (s + Δ₁.length) (fun i => s + ListIso.skipIdx 0 i)
      (fun j _ => by simp only [ListIso.skipIdx]; split <;> omega)]

/-- **The permutation that equivariance induces from the two front permutations is the
identity.** -/
theorem cutSum_frontIso (A : Formula) (Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula) :
    (ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂) (frontIso_cut Δ₁ A Δ₂)
      (frontIso_cut Ψ₁ A.dual Ψ₂)).pos = (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂).zipIdx := by
  show ((frontIso Δ₁ A Δ₂).pos.eraseIdx Δ₁.length).map
      (fun c => (c.1, 0 + ListIso.skipIdx 0 c.2)) ++
    ((frontIso Ψ₁ A.dual Ψ₂).pos.eraseIdx Ψ₁.length).map
      (fun c => (c.1, (0 + (Δ₁ ++ Δ₂).length) + ListIso.skipIdx 0 c.2)) = _
  rw [frontIso_pos, frontIso_pos, eraseIdx_front, eraseIdx_front, map_skip_front, map_skip_front,
    ← List.zipIdx_append]
  simp only [List.append_assoc]

/-- **The cut-form of `d₂` and `d₁`**: their cut, with the cut formulas brought to the front by
the exchange words `[0, …, |Δ₁| − 1]` and `[0, …, |Ψ₁| − 1]`, read over `Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂`. -/
def cutForm (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂))
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  (GDeriv.cut ((d₁.exchWord (List.range' 0 Δ₁.length)).cast (swapWord_front Δ₁ A Δ₂))
    ((d₂.exchWord (List.range' 0 Ψ₁.length)).cast (swapWord_front Ψ₁ A.dual Ψ₂))).cast
    (List.append_assoc _ _ _).symm

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Bringing a formula to the front is interpreted by the front permutation**: `interp`'s
`exch` clause, word by word. -/
theorem GDeriv.interp_front {Δ₁ Δ₂ : List Formula} {A : Formula} (d : GDeriv (Δ₁ ++ A :: Δ₂)) :
    ((d.exchWord (List.range' 0 Δ₁.length)).cast (swapWord_front Δ₁ A Δ₂)).interp hMGU =
      homAct _ (frontIso Δ₁ A Δ₂) (d.interp hMGU) := by
  rw [GDeriv.interp_cast, GDeriv.interp_exchWord, ← homAct_trans]
  rfl

/-- **The interpretation of the cut-form is Shulman's composite of the interpretations**, for all
derivations: `interp`'s `cut` and `exch` clauses, and equivariance (2.7), whose induced
permutation is the identity (`cutSum_frontIso`). -/
theorem GDeriv.interp_cutForm (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}
    (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) :
    (cutForm A d₂ d₁).interp hMGU =
      homComp (signTestedOver_closed hMGU) A (d₂.interp hMGU) (d₁.interp hMGU) := by
  have e := (signTestedArrows_rightStar hMGU).equivariance A (frontIso Δ₁ A Δ₂)
    (frontIso Ψ₁ A.dual Ψ₂) (frontIso_cut Δ₁ A Δ₂) (frontIso_cut Ψ₁ A.dual Ψ₂)
    (d₁.interp hMGU) (d₂.interp hMGU)
  have hid : ((ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂) (frontIso_cut Δ₁ A Δ₂)
      (frontIso_cut Ψ₁ A.dual Ψ₂)).trans
        (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))).trans
      (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm) = ListIso.refl _ :=
    ListIso.ext (by rw [ListIso.pos_trans_ofEq, ListIso.pos_trans_ofEq, cutSum_frontIso]; rfl)
  calc (cutForm A d₂ d₁).interp hMGU
      = homAct _ (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm)
          (homAct _ (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))
            (homComp _ A (homAct _ (frontIso Ψ₁ A.dual Ψ₂) (d₂.interp hMGU))
              (homAct _ (frontIso Δ₁ A Δ₂) (d₁.interp hMGU)))) := by
        rw [cutForm, GDeriv.interp_cast, GDeriv.interp_cut, GDeriv.interp_front,
          GDeriv.interp_front]
        rfl
    _ = homAct _ (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm)
          (homAct _ (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))
            (homAct _ (ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂)
              (frontIso_cut Δ₁ A Δ₂) (frontIso_cut Ψ₁ A.dual Ψ₂))
              (homComp _ A (d₂.interp hMGU) (d₁.interp hMGU)))) :=
        congrArg (fun x => homAct _ _ (homAct _ _ x)) e
    _ = homAct _ (((ListIso.cutSum (frontIso Δ₁ A Δ₂) (frontIso Ψ₁ A.dual Ψ₂)
          (frontIso_cut Δ₁ A Δ₂) (frontIso_cut Ψ₁ A.dual Ψ₂)).trans
            (ListIso.ofEq (Γ' := (Δ₁ ++ Δ₂) ++ (Ψ₁ ++ Ψ₂)) (by simp))).trans
          (ListIso.ofEq (List.append_assoc (Δ₁ ++ Δ₂) Ψ₁ Ψ₂).symm))
          (homComp _ A (d₂.interp hMGU) (d₁.interp hMGU)) := by
        rw [homAct_trans, homAct_trans]
    _ = homComp _ A (d₂.interp hMGU) (d₁.interp hMGU) := by
        rw [hid, homAct_refl]

end CutForm

/-! ## Composition: cut, then cut-free reconstruction -/

section Composition

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **Every derivation has a cut-free reconstruction**: a cut-free derivation with the same
interpretation up to `~E`. By sequentialisation (`derivToNet_surjective`), read through
`gnetIso`; no cut is rewritten. -/
theorem GDeriv.exists_reconstruction {Γ : List Formula} (D : GDeriv Γ) :
    ∃ d : GDeriv Γ, d.CutFree ∧ clsE hMGU (d.interp hMGU) = clsE hMGU (D.interp hMGU) := by
  obtain ⟨x, hx⟩ :=
    derivToNet_surjective hMGU ((gnetIso hMGU).invFun (clsE hMGU (D.interp hMGU)))
  obtain ⟨⟨d, hd⟩, rfl⟩ := Quotient.exists_rep x
  refine ⟨d, hd, ?_⟩
  rw [← netToHom_derivToNet hMGU d hd]
  have := congrArg (gnetIso hMGU).toFun hx
  rwa [(gnetIso hMGU).right_inv] at this

/-- **A cut-free reconstruction of a derivation**, chosen. Its class does not depend on the
choice (`GDeriv.reconstruct_eq_iff`, by A2's kernel). -/
noncomputable def GDeriv.reconstruct {Γ : List Formula} (D : GDeriv Γ) : DerivE Γ :=
  DerivE.mk (Classical.choose (D.exists_reconstruction hMGU))
    (Classical.choose_spec (D.exists_reconstruction hMGU)).1

theorem GDeriv.netToHom_reconstruct {Γ : List Formula} (D : GDeriv Γ) :
    netToHom hMGU (derivToNet hMGU (D.reconstruct hMGU)) = clsE hMGU (D.interp hMGU) := by
  rw [GDeriv.reconstruct, netToHom_derivToNet]
  exact (Classical.choose_spec (D.exists_reconstruction hMGU)).2

/-- **The reconstruction is the class of every cut-free derivation with the same interpretation
up to `~E`**: A2's kernel (`derivToNet_injective`). -/
theorem GDeriv.reconstruct_eq_iff {Γ : List Formula} (D : GDeriv Γ) {d : GDeriv Γ}
    (hd : d.CutFree) :
    D.reconstruct hMGU = DerivE.mk d hd ↔
      clsE hMGU (d.interp hMGU) = clsE hMGU (D.interp hMGU) := by
  rw [← GDeriv.netToHom_reconstruct hMGU D, ← netToHom_derivToNet hMGU d hd]
  exact ⟨fun h => by rw [h], fun h =>
    derivToNet_injective hMGU ((gnetIso hMGU).toFun_injective h.symm)⟩

/-- **Composition, syntactically: the cut-form, then a cut-free reconstruction.** Well defined by
A2's kernel: equivalent operands have cut-forms with one interpretation up to `~E`
(`GDeriv.interp_cutForm`), so their reconstructions have one class. No cut is rewritten, so no
confluence of cut reduction is used. -/
noncomputable def compD (A : Formula) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula} :
    DerivE (Ψ₁ ++ A.dual :: Ψ₂) → DerivE (Δ₁ ++ A :: Δ₂) → DerivE (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂) :=
  Quotient.lift₂ (fun d₂ d₁ => (cutForm A d₂.1 d₁.1).reconstruct hMGU)
    fun d₂ d₁ d₂' d₁' e₂ e₁ => by
      apply derivToNet_injective hMGU
      apply (gnetIso hMGU).toFun_injective
      show netToHom hMGU (derivToNet hMGU ((cutForm A d₂.1 d₁.1).reconstruct hMGU)) =
        netToHom hMGU (derivToNet hMGU ((cutForm A d₂'.1 d₁'.1).reconstruct hMGU))
      rw [GDeriv.netToHom_reconstruct, GDeriv.netToHom_reconstruct, GDeriv.interp_cutForm,
        GDeriv.interp_cutForm]
      have h₂ := (DerivE.mk_eq_iff_interp hMGU d₂.2 d₂'.2).1 (Quotient.sound e₂)
      have h₁ := (DerivE.mk_eq_iff_interp hMGU d₁.2 d₁'.2).1 (Quotient.sound e₁)
      show homCompE hMGU A (clsE hMGU (d₂.1.interp hMGU)) (clsE hMGU (d₁.1.interp hMGU)) =
        homCompE hMGU A (clsE hMGU (d₂'.1.interp hMGU)) (clsE hMGU (d₁'.1.interp hMGU))
      rw [h₂, h₁]

variable {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

theorem compD_mk (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    compD hMGU A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = (cutForm A d₂ d₁).reconstruct hMGU := rfl

/-- **Composition is cut, then cut-free reconstruction** (§6), as an equivalence: the composite of
`[d₂]` and `[d₁]` is the class of a cut-free `d` exactly when the interpretation of `d` is that
of the cut-form, up to `~E`. -/
theorem compD_eq_cut_iff (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) :
    compD hMGU A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = DerivE.mk d hd ↔
      clsE hMGU (d.interp hMGU) = clsE hMGU ((cutForm A d₂ d₁).interp hMGU) :=
  GDeriv.reconstruct_eq_iff hMGU _ hd

/-- **`compD_eq_cut`**: the composite of `[d₂]` and `[d₁]` is the class of any cut-free `d`
whose interpretation equals that of the cut-form of `d₂` and `d₁`, up to `~E`. -/
theorem compD_eq_cut (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree)
    (h : clsE hMGU (d.interp hMGU) = clsE hMGU ((cutForm A d₂ d₁).interp hMGU)) :
    compD hMGU A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = DerivE.mk d hd :=
  (compD_eq_cut_iff hMGU d₂ h₂ d₁ h₁ hd).2 h

/-- **The same, for interpretations equal up to `~ps`**, the equality of `GDeriv.interp`'s
values. -/
theorem compD_eq_cut_of_interp (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) {d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
    (hd : d.CutFree) (h : d.interp hMGU = (cutForm A d₂ d₁).interp hMGU) :
    compD hMGU A (DerivE.mk d₂ h₂) (DerivE.mk d₁ h₁) = DerivE.mk d hd :=
  compD_eq_cut hMGU d₂ h₂ d₁ h₁ hd (congrArg (clsE hMGU) h)

/-- **Such a `d` exists**: sequentialisation (`GDeriv.exists_reconstruction`). -/
theorem exists_compD_eq_cut (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) :
    ∃ d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂), d.CutFree ∧
      clsE hMGU (d.interp hMGU) = clsE hMGU ((cutForm A d₂ d₁).interp hMGU) :=
  (cutForm A d₂ d₁).exists_reconstruction hMGU

/-- **The G-net of a composite is the composite of the G-nets**: `GDeriv.interp_cutForm`, read
in `HomE` through `gnetIso`. -/
theorem derivToNet_compD (x₂ : DerivE (Ψ₁ ++ A.dual :: Ψ₂)) (x₁ : DerivE (Δ₁ ++ A :: Δ₂)) :
    derivToNet hMGU (compD hMGU A x₂ x₁) =
      compN hMGU A (derivToNet hMGU x₂) (derivToNet hMGU x₁) := by
  induction x₂ using DerivE.ind with | h d₂ h₂ => ?_
  induction x₁ using DerivE.ind with | h d₁ h₁ => ?_
  apply (gnetIso hMGU).toFun_injective
  rw [(gnetIso hMGU).map_comp]
  show netToHom hMGU (derivToNet hMGU ((cutForm A d₂ d₁).reconstruct hMGU)) =
    homCompE hMGU A (netToHom hMGU (derivToNet hMGU (DerivE.mk d₂ h₂)))
      (netToHom hMGU (derivToNet hMGU (DerivE.mk d₁ h₁)))
  rw [GDeriv.netToHom_reconstruct, GDeriv.interp_cutForm, netToHom_derivToNet,
    netToHom_derivToNet]
  rfl

end Composition

/-! ## The cut-form's interpretation is reached up to `~ps` -/

section Exact

/-- **Every ray of a derivation's net is a site ray.** -/
theorem GDeriv.net_siteRay {Γ : List Formula} (d : GDeriv Γ) {k p : Nat} {x : Term signature}
    (hx : d.net.rayRef k p = some x) : ∃ b ℓ t, x = siteRay b ℓ t := by
  have hk := RawConstellation.isSome_of_rayRef hx
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hk
  rw [ProbeResidual.rayRef_of_some hs] at hx
  split at hx
  · obtain ⟨b, -, rfl⟩ : ∃ b ∈ d.blocks, netBlockStar b = s :=
      List.mem_map.mp (List.mem_of_getElem? (show (d.blocks.map netBlockStar)[k]? = some s from hs))
    obtain rfl := Option.some.inj hx
    simp only [netBlockStar, listStar, Fin.getElem_fin, List.getElem_map]
    exact ⟨_, _, _, rfl⟩
  · cases hx

/-- **A named net has no plain ray**: a naming relocates site rays to site rays. -/
theorem GDeriv.named_net_noPlain {Γ : List Formula} (d : GDeriv Γ) (Q : List (Formula × Nat))
    {k p : Nat} {x : Term signature} (hx : (named Q d.net).rayRef k p = some x) :
    ¬ PlainTerm x := by
  have e : (named Q d.net).rayRef k p =
      (d.net.rayRef k p).map (moveRel (rootsAt (Q.map Prod.fst).zipIdx) (rootsAt Q)).ray :=
    RawConstellation.rayRef_mapRays _ _ k p
  rw [e] at hx
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hx
  obtain ⟨b, ℓ, t, rfl⟩ := d.net_siteRay hy
  rw [ray_siteRay]
  exact siteRay_not_plain

/-- **A G-net read over an equal placement keeps its stars.** -/
theorem GNet.stars_cast {Θ Θ' : Placement} (h : Θ = Θ') (N : GNet Θ) : (h ▸ N).stars = N.stars := by
  subst h
  rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {A : Formula} {Ψ₁ Ψ₂ Δ₁ Δ₂ : List Formula}

/-- **Some cut-free derivation has exactly the interpretation of the cut-form**, up to `~ps`, the
equality of `GDeriv.interp`'s values, and not only up to `~E`: so `compD_eq_cut_of_interp`'s
hypothesis can always be met. The composite of two derivation nets has no plain ray. It presents
the frozen contraction of the fused blocks (`wiredCut_contraction`), which is `~ps` the stars of
`GNet.comp` (`ProbeGNetFusion.gnetComp_fusedBlocks`); and a G-net is the net of a cut-free
derivation up to presentation (`GNet.exists_gderiv_net`). -/
theorem exists_compD_eq_cut_interp (d₂ : GDeriv (Ψ₁ ++ A.dual :: Ψ₂)) (h₂ : d₂.CutFree)
    (d₁ : GDeriv (Δ₁ ++ A :: Δ₂)) (h₁ : d₁.CutFree) :
    ∃ d : GDeriv (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂), d.CutFree ∧
      d.interp hMGU = (cutForm A d₂ d₁).interp hMGU := by
  obtain ⟨hg, eg⟩ := d₂.interp_eq_net hMGU h₂
  obtain ⟨hf, ef⟩ := d₁.interp_eq_net hMGU h₁
  have hX := (signTestedOver_closed hMGU).perm (rootsAt_leftNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    ((signTestedOver_closed hMGU).named_over hf (map_fst_leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (leftNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hY := (signTestedOver_closed hMGU).perm (rootsAt_rightNames_perm A Ψ₁ Ψ₂ Δ₁ Δ₂)
    ((signTestedOver_closed hMGU).named_over hg (map_fst_rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂)
      (rightNames_nodup A Ψ₁ Ψ₂ Δ₁ Δ₂))
  have hap := compRep_apart A Ψ₁ Ψ₂ Δ₁ Δ₂
  have e₁ : (GNet.ofSignTested hX.1 hX.2).stars = named (leftNames A Ψ₁ Ψ₂ Δ₁ Δ₂) d₁.net :=
    ProbeGNetFusion.erasePlain_eq_of_noPlain fun hx => d₁.named_net_noPlain _ hx
  have e₂ : (GNet.ofSignTested hY.1 hY.2).stars = named (rightNames A Ψ₁ Ψ₂ Δ₁ Δ₂) d₂.net :=
    ProbeGNetFusion.erasePlain_eq_of_noPlain fun hx => d₂.named_net_noPlain _ hx
  obtain ⟨-, -, hps, -⟩ := ProbeGNetFusion.gnetComp_fusedBlocks hMGU hap
    (GNet.ofSignTested hX.1 hX.2) (GNet.ofSignTested hY.1 hY.2)
  rw [e₁, e₂] at hps
  have hC : PlainSiteEquivalent (compRep hMGU A Ψ₁ Ψ₂ Δ₁ Δ₂ d₂.net d₁.net)
      (GNet.comp hMGU hap (GNet.ofSignTested hX.1 hX.2) (GNet.ofSignTested hY.1 hY.2)).stars :=
    (PlainSiteEquivalent.of_equivalent (wiredCut_contraction hMGU hap hX.2.1 hY.2.1).2).trans
      hps.symm
  obtain ⟨d, hd, hdN⟩ := GNet.exists_gderiv_net' (compRep_placement Δ₁ Δ₂ Ψ₁ Ψ₂ ▸
    GNet.comp hMGU hap (GNet.ofSignTested hX.1 hX.2) (GNet.ofSignTested hY.1 hY.2))
  rw [GNet.stars_cast] at hdN
  refine ⟨d, hd, ?_⟩
  obtain ⟨h, e⟩ := d.interp_eq_net hMGU hd
  rw [GDeriv.interp_cutForm, ← e, ← eg, ← ef]
  exact (signTestedOver_closed hMGU).laws.cls_eq _ _
    ((PlainSiteEquivalent.of_equivalent hdN).trans hC.symm)

end Exact

/-! ## The action: exchange words -/

section Action

/-- **The net of an exchange is the premise's net, named by the exchange** (the exchange case of
Proposition I, `GDeriv.axStars_equiv_net`). -/
theorem GDeriv.net_exch {Γ₀ : List Formula} {A B : Formula} {Δ : List Formula}
    (d : GDeriv (Γ₀ ++ A :: B :: Δ)) (hd : d.CutFree) :
    (GDeriv.exch Γ₀ d).net = named (exchIso Γ₀ A B Δ).pos d.net := by
  have hm := exch_moves Γ₀ A B Δ
  have hQ : ((exchIso Γ₀ A B Δ).pos).length = (Γ₀ ++ A :: B :: Δ).length := by
    rw [← List.length_map (f := Prod.fst), (exchIso Γ₀ A B Δ).fst]
  have h₁ : (named (exchIso Γ₀ A B Δ).pos) d.net = (GDeriv.exch Γ₀ d).net :=
    relocate_blocks fun b hb c hc => by
      have hlt := GDeriv.blocks_lt d hd b hb c hc
      obtain ⟨s, ⟨k, π⟩, z⟩ := c
      have hk : k < ((exchIso Γ₀ A B Δ).pos).length := hQ ▸ hlt
      rw [moves_root hm hlt (c' := (((exchIso Γ₀ A B Δ).pos)[k].1,
        ((((exchIso Γ₀ A B Δ).pos)[k].2, []) : SequentVertex)))
        (by simp [rootsAt, List.getElem?_map, List.getElem?_eq_getElem hk]) π]
      simp [permAddr, List.getElem?_eq_getElem hk]
  exact h₁.symm

/-- **An exchange keeps the nets equal up to presentation**: a naming is a relocation. -/
theorem GDeriv.net_exch_congr {Γ₀ : List Formula} {A B : Formula} {Δ : List Formula}
    {d d' : GDeriv (Γ₀ ++ A :: B :: Δ)} (hd : d.CutFree) (hd' : d'.CutFree)
    (h : d.net.PresentationEquivalent d'.net) :
    (GDeriv.exch Γ₀ d).net.PresentationEquivalent (GDeriv.exch Γ₀ d').net := by
  obtain ⟨e⟩ := h
  rw [GDeriv.net_exch d hd, GDeriv.net_exch d' hd']
  exact ⟨mapRays_equiv (g := (moveRel _ _).ray) (fun π t => rename_ray π.forward t) e⟩

theorem GDeriv.net_exchAt_congr (i : Nat) {L : List Formula} {d d' : GDeriv L}
    (hd : d.CutFree) (hd' : d'.CutFree) (h : d.net.PresentationEquivalent d'.net) :
    (d.exchAt i).net.PresentationEquivalent (d'.exchAt i).net := by
  by_cases hi : i + 1 < L.length
  · simp only [GDeriv.exchAt, dite_eq_left hi]
    rw [GDeriv.net_cast, GDeriv.net_cast]
    exact GDeriv.net_exch_congr (GDeriv.cutFree_cast _ hd) (GDeriv.cutFree_cast _ hd')
      (by rw [GDeriv.net_cast, GDeriv.net_cast]; exact h)
  · simp only [GDeriv.exchAt, dite_eq_right hi]
    rw [GDeriv.net_cast, GDeriv.net_cast]
    exact h

theorem GDeriv.net_exchWord_congr : ∀ (V : Coxeter.Word) {L : List Formula} {d d' : GDeriv L},
    d.CutFree → d'.CutFree → d.net.PresentationEquivalent d'.net →
      (d.exchWord V).net.PresentationEquivalent (d'.exchWord V).net
  | [], _, _, _, _, _, h => h
  | i :: V, _, _, _, hd, hd', h =>
      GDeriv.net_exchAt_congr i (GDeriv.cutFree_exchWord V hd) (GDeriv.cutFree_exchWord V hd')
        (GDeriv.net_exchWord_congr V hd hd' h)

/-- **A word realising a permutation**, chosen (`exists_wordIso`). -/
noncomputable def wordOf {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : Coxeter.Word :=
  Classical.choose (exists_wordIso σ)

theorem wordOf_spec {Γ Γ' : List Formula} (σ : ListIso Γ Γ') :
    Coxeter.swapWord (wordOf σ) Γ = Γ' ∧ (wordIso (wordOf σ) Γ).pos = σ.pos :=
  Classical.choose_spec (exists_wordIso σ)

/-- **The action, syntactically**: the exchange word of a word realising the permutation. Well
defined by A2's kernel in its static form (`GDeriv.net_presentationEquivalent_iff`), as an
exchange relocates the net (`GDeriv.net_exch`). No `hMGU`. -/
noncomputable def actD {Γ Γ' : List Formula} (σ : ListIso Γ Γ') : DerivE Γ → DerivE Γ' :=
  Quotient.lift (fun d => DerivE.mk ((d.1.exchWord (wordOf σ)).cast (wordOf_spec σ).1)
      (GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ d.2)))
    fun d d' e => DerivE.mk_eq_iff.2 ((GDeriv.net_presentationEquivalent_iff _ _ _ _).1 (by
      rw [GDeriv.net_cast, GDeriv.net_cast]
      exact GDeriv.net_exchWord_congr _ d.2 d'.2
        ((GDeriv.net_presentationEquivalent_iff _ _ d.2 d'.2).2 e)))

theorem actD_mk {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (d : GDeriv Γ) (hd : d.CutFree) :
    actD σ (DerivE.mk d hd) = DerivE.mk ((d.exchWord (wordOf σ)).cast (wordOf_spec σ).1)
      (GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd)) := rfl

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **A word of exchanges realising `σ`, read over the target, is interpreted by `σ`.** -/
theorem GDeriv.interp_exchWord_cast {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (V : Coxeter.Word)
    (hV : Coxeter.swapWord V Γ = Γ') (hp : (wordIso V Γ).pos = σ.pos) (d : GDeriv Γ) :
    ((d.exchWord V).cast hV).interp hMGU = homAct _ σ (d.interp hMGU) := by
  rw [GDeriv.interp_cast, GDeriv.interp_exchWord, ← homAct_trans]
  congr 1
  exact ListIso.ext (by rw [ListIso.pos_trans_ofEq, hp])

/-- **A word of exchanges acts on G-nets as its permutation** (§6:
`(exchWord V d).gnet ~E actN (perm V) d.gnet`), from `interp`'s `exch` clause and
`GDeriv.interp_eq_net`. -/
theorem derivToNet_exchWord (V : Coxeter.Word) {L : List Formula} (d : GDeriv L)
    (hd : d.CutFree) :
    derivToNet hMGU (DerivE.mk (d.exchWord V) (GDeriv.cutFree_exchWord V hd)) =
      actN hMGU (wordIso V L) (derivToNet hMGU (DerivE.mk d hd)) := by
  apply (gnetIso hMGU).toFun_injective
  rw [(gnetIso hMGU).map_act]
  show netToHom hMGU (derivToNet hMGU (DerivE.mk (d.exchWord V) _)) =
    homActE hMGU (wordIso V L) (netToHom hMGU (derivToNet hMGU (DerivE.mk d hd)))
  rw [netToHom_derivToNet, netToHom_derivToNet, GDeriv.interp_exchWord]
  rfl

/-- **The same, on representatives**: the G-net of the exchange word is `~E` the G-net of the
named stars. -/
theorem GDeriv.gnet_exchWord_sameErased (V : Coxeter.Word) {L : List Formula} (d : GDeriv L)
    (hd : d.CutFree) :
    SameErased ((d.exchWord V).gnet hMGU (GDeriv.cutFree_exchWord V hd)).stars
      (GNet.ofSignTested (rootPlacement_apart _ 0) ((signTestedOver_closed hMGU).act_mem
        (wordIso V L) (GNet.over (d.gnet hMGU hd))).2).stars :=
  Quotient.exact (derivToNet_exchWord hMGU V d hd)

include hMGU in
/-- **The action on representatives is any exchange word realising the permutation.** -/
theorem actD_mk_eq {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (V : Coxeter.Word)
    (hV : Coxeter.swapWord V Γ = Γ') (hp : (wordIso V Γ).pos = σ.pos) (d : GDeriv Γ)
    (hd : d.CutFree) :
    actD σ (DerivE.mk d hd) =
      DerivE.mk ((d.exchWord V).cast hV) (GDeriv.cutFree_cast _ (GDeriv.cutFree_exchWord _ hd)) :=
  (DerivE.mk_eq_iff_interp hMGU _ _).2 (by
    rw [GDeriv.interp_exchWord_cast hMGU σ _ _ (wordOf_spec σ).2,
      GDeriv.interp_exchWord_cast hMGU σ V hV hp])

/-- **The G-net of `actD σ x` is `actN σ` of the G-net of `x`.** -/
theorem derivToNet_actD {Γ Γ' : List Formula} (σ : ListIso Γ Γ') (x : DerivE Γ) :
    derivToNet hMGU (actD σ x) = actN hMGU σ (derivToNet hMGU x) := by
  induction x using DerivE.ind with | h d hd => ?_
  apply (gnetIso hMGU).toFun_injective
  rw [(gnetIso hMGU).map_act]
  show netToHom hMGU (derivToNet hMGU (DerivE.mk ((d.exchWord (wordOf σ)).cast
      (wordOf_spec σ).1) _)) = homActE hMGU σ (netToHom hMGU (derivToNet hMGU (DerivE.mk d hd)))
  rw [netToHom_derivToNet, netToHom_derivToNet,
    GDeriv.interp_exchWord_cast hMGU σ _ _ (wordOf_spec σ).2]
  rfl

end Action

/-! ## The identities: the η-expanded derivations -/

section Identity

/-- **The block of an axiom link**: its positive end, then its negative end, both with the
variable `0`. -/
def linkBlock (e : SequentVertex × SequentVertex) : Block := [(true, e.1, 0), (false, e.2, 0)]

theorem length_rootPlacement (Γ : List Formula) (k : Nat) :
    (rootPlacement Γ k).length = Γ.length := by
  simpa using congrArg List.length (map_fst_rootPlacement Γ k)

/-- **The ends of a derivation's links are below the roots of its conclusion.** -/
theorem links_lt {Γ : List Formula} (d : Derivation Γ) {e : SequentVertex × SequentVertex}
    (he : e ∈ d.links (rootPlacement Γ 0)) : e.1.1 < Γ.length ∧ e.2.1 < Γ.length := by
  have hp := links_ends d (rootPlacement Γ 0) (map_fst_rootPlacement Γ 0)
  have key : ∀ v ∈ linkEnds (d.links (rootPlacement Γ 0)), v.1 < Γ.length := fun v hv => by
    obtain ⟨c, hc, hv'⟩ := List.mem_flatMap.1 (hp.subset hv)
    obtain ⟨π, -, rfl⟩ := List.mem_map.1 hv'
    obtain ⟨j, hj, hjΓ⟩ := mem_rootPlacement Γ 0 hc
    have := (List.getElem?_eq_some_iff.1 hjΓ).1
    simp only [hj]
    omega
  exact ⟨key _ (List.mem_flatMap.2 ⟨e, he, by simp⟩), key _ (List.mem_flatMap.2 ⟨e, he, by simp⟩)⟩

/-- **The links at a moved placement**: when a relocation moves the roots of `L` to `Θ'` as `f`
moves the addresses below them, the links at `Θ'` are the linking moved by `f`. -/
theorem links_of_moves {L : List Formula} (d : Derivation L) {Θ' : Placement}
    {ρ : SiteRelocation} (hρ : LocalisedStellar.FrozenCutRelocation.Moves ρ (rootPlacement L 0) Θ')
    (f : SequentVertex → SequentVertex)
    (hf : ∀ (k : Nat) (π : List Branch), k < L.length →
      ρ.map (.address (k, π)) = .address (f (k, π))) :
    d.links Θ' = (d.links (rootPlacement L 0)).map fun e => (f e.1, f e.2) := by
  have h := ProbeDerivations.links_moves d (map_fst_rootPlacement L 0) hρ
  have h' : (d.links (rootPlacement L 0)).map
      (fun e => (ρ.map (.address e.1), ρ.map (.address e.2))) =
      ((d.links (rootPlacement L 0)).map fun e => (f e.1, f e.2)).map
        fun e => (StableSite.address e.1, StableSite.address e.2) := by
    rw [List.map_map]
    refine List.map_congr_left fun ⟨⟨k₁, π₁⟩, ⟨k₂, π₂⟩⟩ he => ?_
    obtain ⟨h₁, h₂⟩ := links_lt d he
    simp only [Function.comp_apply]
    rw [hf k₁ π₁ h₁, hf k₂ π₂ h₂]
  rw [h'] at h
  exact ((List.map_inj_right fun a b hab => by
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (StableSite.address.inj hab.1) (StableSite.address.inj hab.2)).1 h).symm

/-- **The blocks of the G-derivation of a MIX-free derivation are its axiom links**, each with the
variable `0`. -/
theorem GDeriv.blocks_ofDerivation : ∀ {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree),
    (GDeriv.ofDerivation d hm).blocks = (d.links (rootPlacement Γ 0)).map linkBlock
  | _, .ax _, _ => rfl
  | _, .par (A := A) (B := B) (Γ := Γ) d, hm => by
      have hf : ∀ (k : Nat) (π : List Branch), k < (A :: B :: Γ).length →
          (moveRel (rootPlacement (A :: B :: Γ) 0) (parPlacement A B Γ)).map (.address (k, π)) =
            .address (parAddr (k, π)) := fun k π hk => by
        match k, hk with
        | 0, h => exact moves_root (par_moves A B Γ) h rfl π
        | 1, h => exact moves_root (par_moves A B Γ) h rfl π
        | k + 2, h =>
            rw [moves_root (par_moves A B Γ) h (c' := (Γ[k]'(by simp at h; omega),
              ((1 + k, []) : SequentVertex)))
              (by simp only [parPlacement, List.getElem?_cons_succ]
                  exact rootPlacement_getElem? Γ 1 k (by simp at h; omega)) π]
            simp only [parAddr, List.nil_append]
            congr 2
            omega
      show (GDeriv.ofDerivation d hm).blocks.map (Block.move parAddr) =
        (d.links (parPlacement A B Γ)).map linkBlock
      rw [GDeriv.blocks_ofDerivation d hm, links_of_moves d (par_moves A B Γ) parAddr hf,
        List.map_map, List.map_map]
      rfl
  | _, .tensor (A := A) (B := B) (Γ := Γ) (Δ := Δ) d e, hm => by
      have hL : (rootPlacement (Γ ++ Δ) 1).take Γ.length = rootPlacement Γ 1 := by
        rw [rootPlacement_append, List.take_left' (length_rootPlacement Γ 1)]
      have hR : (rootPlacement (Γ ++ Δ) 1).drop Γ.length = rootPlacement Δ (Γ.length + 1) := by
        rw [rootPlacement_append, List.drop_left' (length_rootPlacement Γ 1), Nat.add_comm]
      have hfL : ∀ (k : Nat) (π : List Branch), k < (A :: Γ).length →
          (tensorRelLeft A Γ).map (.address (k, π)) = .address (tensorAddrL (k, π)) :=
        fun k π hk => by
          match k, hk with
          | 0, h => exact moves_root (tensorRelLeft_moves A Γ) h rfl π
          | k + 1, h =>
              rw [moves_root (tensorRelLeft_moves A Γ) h (c' := (Γ[k]'(by simp at h; omega),
                ((1 + k, []) : SequentVertex)))
                (by simp only [List.getElem?_cons_succ]
                    exact rootPlacement_getElem? Γ 1 k (by simp at h; omega)) π]
              simp only [tensorAddrL, List.nil_append]
              congr 2
              omega
      have hfR : ∀ (k : Nat) (π : List Branch), k < (B :: Δ).length →
          (tensorRelRight B Γ Δ).map (.address (k, π)) =
            .address (tensorAddrR Γ.length (k, π)) := fun k π hk => by
        match k, hk with
        | 0, h => exact moves_root (tensorRelRight_moves B Γ Δ) h rfl π
        | k + 1, h =>
            rw [moves_root (tensorRelRight_moves B Γ Δ) h (c' := (Δ[k]'(by simp at h; omega),
              ((Γ.length + 1 + k, []) : SequentVertex)))
              (by simp only [List.getElem?_cons_succ]
                  exact rootPlacement_getElem? Δ (Γ.length + 1) k (by simp at h; omega)) π]
            simp only [tensorAddrR, List.nil_append]
      show (GDeriv.ofDerivation d hm.1).blocks.map (Block.move tensorAddrL) ++
          (GDeriv.ofDerivation e hm.2).blocks.map (Block.move (tensorAddrR Γ.length)) =
        (d.links ((A, child (0, []) .left) :: (rootPlacement (Γ ++ Δ) 1).take Γ.length) ++
          e.links ((B, child (0, []) .right) :: (rootPlacement (Γ ++ Δ) 1).drop Γ.length)).map
            linkBlock
      rw [hL, hR, GDeriv.blocks_ofDerivation d hm.1, GDeriv.blocks_ofDerivation e hm.2,
        links_of_moves d (tensorRelLeft_moves A Γ) tensorAddrL hfL,
        links_of_moves e (tensorRelRight_moves B Γ Δ) (tensorAddrR Γ.length) hfR,
        List.map_append, List.map_map, List.map_map, List.map_map, List.map_map]
      rfl
  | _, .mix _ _, hm => hm.elim
  | _, .exch Γ (A := A) (B := B) (Δ := Δ) d, hm => by
      have hΘ : swapAt Γ.length (rootPlacement (Γ ++ B :: A :: Δ) 0) =
          rootsAt (exchIso Γ A B Δ).pos := by
        have h := swapAt_append (B, ((0 + Γ.length, []) : SequentVertex))
          (A, ((0 + Γ.length + 1, []) : SequentVertex)) (rootPlacement Δ (0 + Γ.length + 1 + 1))
          (rootPlacement Γ 0)
        rw [length_rootPlacement] at h
        rw [rootPlacement_append, show rootPlacement (B :: A :: Δ) (0 + Γ.length) =
          (B, ((0 + Γ.length, []) : SequentVertex)) ::
            (A, ((0 + Γ.length + 1, []) : SequentVertex)) ::
              rootPlacement Δ (0 + Γ.length + 1 + 1) from rfl, h]
        show _ = rootsAt (Γ.zipIdx ++ [A].zipIdx (Γ.length + [B].length) ++
          [B].zipIdx Γ.length ++ Δ.zipIdx (Γ.length + [B].length + [A].length))
        simp only [rootPlacement_eq_rootsAt, Nat.zero_add, List.zipIdx_cons, List.zipIdx_nil,
          List.length_singleton, rootsAt, List.append_assoc, List.cons_append, List.nil_append,
          List.map_append, List.map_cons]
      have hQ : ((exchIso Γ A B Δ).pos).length = (Γ ++ A :: B :: Δ).length := by
        rw [← List.length_map (f := Prod.fst), (exchIso Γ A B Δ).fst]
      have hf : ∀ (k : Nat) (π : List Branch), k < (Γ ++ A :: B :: Δ).length →
          (moveRel (rootsAt ((exchIso Γ A B Δ).pos.map Prod.fst).zipIdx)
            (rootsAt (exchIso Γ A B Δ).pos)).map (.address (k, π)) =
            .address (permAddr (exchIso Γ A B Δ).pos (k, π)) := fun k π hk => by
        have hk' : k < ((exchIso Γ A B Δ).pos).length := hQ ▸ hk
        rw [moves_root (exch_moves Γ A B Δ) hk (c' := (((exchIso Γ A B Δ).pos)[k].1,
          ((((exchIso Γ A B Δ).pos)[k].2, []) : SequentVertex)))
          (by simp [rootsAt, List.getElem?_map, List.getElem?_eq_getElem hk']) π]
        simp [permAddr, List.getElem?_eq_getElem hk']
      show (GDeriv.ofDerivation d hm).blocks.map (Block.move (permAddr (exchIso Γ A B Δ).pos)) =
        (d.links (swapAt Γ.length (rootPlacement (Γ ++ B :: A :: Δ) 0))).map linkBlock
      rw [hΘ, GDeriv.blocks_ofDerivation d hm,
        links_of_moves d (exch_moves Γ A B Δ) (permAddr (exchIso Γ A B Δ).pos) hf,
        List.map_map, List.map_map]
      rfl

/-- **The star of a link block is the link's polarised star.** -/
theorem netBlockStar_linkBlock (e : SequentVertex × SequentVertex) :
    netBlockStar (linkBlock e) = oneLinkStar e.1 e.2 := by
  show (⟨2, _⟩ : RawStar signature) = ⟨2, _⟩
  congr 1
  funext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

/-- **The net of the G-derivation of a MIX-free derivation is its polarised vehicle**, static. -/
theorem GDeriv.net_ofDerivation {Γ : List Formula} (d : Derivation Γ) (hm : d.MixFree) :
    (GDeriv.ofDerivation d hm).net = d.oneVehicle := by
  show RawConstellation.ofList ((GDeriv.ofDerivation d hm).blocks.map netBlockStar) =
    RawConstellation.ofList ((d.links (rootPlacement Γ 0)).map fun e => oneLinkStar e.1 e.2)
  rw [GDeriv.blocks_ofDerivation, List.map_map]
  congr 1
  exact List.map_congr_left fun e _ => netBlockStar_linkBlock e

/-- **The identity derivation of `A`**: the η-expansion of `⊢ A, A^⊥`
(`Derivation.etaExpansion`), with `A` at the root `0` and `A^⊥` at the root `1`. -/
def identDeriv (A : Formula) : GDeriv [A, A.dual] :=
  GDeriv.ofDerivation (Derivation.etaExpansion A) (Derivation.etaExpansion_mixFree A)

theorem identDeriv_cutFree (A : Formula) : (identDeriv A).CutFree :=
  (GDeriv.degree_ofDerivation _ _).2

/-- **Its net is the canonical identity**, on the nose (static): the wires of the η-expansion. -/
theorem net_identDeriv (A : Formula) :
    (identDeriv A).net = LocalisedStellar.CutWiring.etaWires A (0, []) (1, []) := by
  rw [identDeriv, GDeriv.net_ofDerivation, LocalisedStellar.CutWiring.oneVehicle_etaExpansion]

/-- **The identities, syntactically**: the class of the identity derivation. -/
def identD (A : Formula) : DerivE [A, A.dual] := DerivE.mk (identDeriv A) (identDeriv_cutFree A)

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The G-net of the identity derivation is `identN`.** -/
theorem derivToNet_identD (A : Formula) : derivToNet hMGU (identD A) = identN A :=
  Quotient.sound (show SameErased ((identDeriv A).gnet hMGU (identDeriv_cutFree A)).stars
    (GNet.ident A).stars by
      rw [GDeriv.gnet_stars, net_identDeriv]
      exact (GNet.ident_sameErased A).symm)

end Identity

/-! ## The isomorphisms of `∗`-polycategories with units -/

section Iso

variable {α : Type} {dual : α → α} {Hom Hom' Hom'' : List α → Type}
  {act : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom Γ → Hom Γ'}
  {act' : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom' Γ → Hom' Γ'}
  {act'' : ∀ {Γ Γ' : List α}, ListIso Γ Γ' → Hom'' Γ → Hom'' Γ'}
  {comp : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom (Ψ₁ ++ dual A :: Ψ₂) → Hom (Δ₁ ++ A :: Δ₂) → Hom (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {comp' : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom' (Ψ₁ ++ dual A :: Ψ₂) → Hom' (Δ₁ ++ A :: Δ₂) → Hom' (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {comp'' : ∀ (A : α) {Ψ₁ Ψ₂ Δ₁ Δ₂ : List α},
    Hom'' (Ψ₁ ++ dual A :: Ψ₂) → Hom'' (Δ₁ ++ A :: Δ₂) → Hom'' (Δ₁ ++ Δ₂ ++ Ψ₁ ++ Ψ₂)}
  {ident : ∀ A, Hom [A, dual A]} {ident' : ∀ A, Hom' [A, dual A]}
  {ident'' : ∀ A, Hom'' [A, dual A]}

/-- **Isomorphisms of `∗`-polycategories with units compose.** -/
def StarIsoUnits.trans (F : StarIsoUnits dual Hom Hom' act act' comp comp' ident ident')
    (G : StarIsoUnits dual Hom' Hom'' act' act'' comp' comp'' ident' ident'') :
    StarIsoUnits dual Hom Hom'' act act'' comp comp'' ident ident'' where
  toFun a := G.toFun (F.toFun a)
  invFun c := F.invFun (G.invFun c)
  left_inv := fun a => by rw [G.left_inv, F.left_inv]
  right_inv := fun c => by rw [F.right_inv, G.right_inv]
  map_act := fun σ a => by rw [F.map_act, G.map_act]
  map_comp := fun A _ _ _ _ g f => by rw [F.map_comp, G.map_comp]
  map_ident := fun A => by rw [F.map_ident, G.map_ident]

end Iso

section Correspondence

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **The compositional correspondence**: the cut-free G-derivations up to `GDeriv.Equiv`, with
composition by cut and reconstruction (`compD`), the action by exchange words (`actD`) and the
identity derivations (`identD`), and the G-nets up to `~E` are isomorphic `∗`-polycategories with
units, on the same objects, by `[d] ↦ [d.gnet]`. -/
noncomputable def derivIso :
    StarIsoUnits Formula.dual DerivE NetE actD (actN hMGU) (compD hMGU) (compN hMGU) identD
      identN where
  toFun := derivToNet hMGU
  invFun := netToDeriv hMGU
  left_inv := netToDeriv_derivToNet hMGU
  right_inv := derivToNet_netToDeriv hMGU
  map_act := fun σ a => derivToNet_actD hMGU σ a
  map_comp := fun _ _ _ _ _ g f => derivToNet_compD hMGU g f
  map_ident := derivToNet_identD hMGU

/-- **Its continuation to the sign-tested arrows up to `~E`** through `gnetIso`: the
interpretation, up to `~E`, is an isomorphism of `∗`-polycategories with units
(`derivHomIso_mk`). -/
noncomputable def derivHomIso :
    StarIsoUnits Formula.dual DerivE (HomE hMGU) actD (homActE hMGU) (compD hMGU) (homCompE hMGU)
      identD (homIdentE hMGU) :=
  (derivIso hMGU).trans (gnetIso hMGU)

theorem derivHomIso_mk {Γ : List Formula} (d : GDeriv Γ) (hd : d.CutFree) :
    (derivHomIso hMGU).toFun (DerivE.mk d hd) = clsE hMGU (d.interp hMGU) :=
  netToHom_derivToNet hMGU d hd

/-- **The cut-free G-derivations up to `GDeriv.Equiv` satisfy Shulman's Definition 7.2 for
`X = {0} × N` with the identities**, transferred from `gnetArrows_rightStarUnits` along the
inverse of `derivIso` (`RightStarPolycategory.of_surjective`). -/
theorem derivArrows_rightStarUnits :
    RightStarPolycategoryUnits Formula.dual DerivE actD (compD hMGU) identD where
  toRightStarPolycategory :=
    (gnetArrows_rightStarUnits hMGU).toRightStarPolycategory.of_surjective
      (derivIso hMGU).invFun (fun b => ⟨_, (derivIso hMGU).left_inv b⟩)
      (fun σ a => ((derivIso hMGU).inv_act σ a).symm)
      (fun A _ _ _ _ g f => ((derivIso hMGU).inv_comp A g f).symm)
  unit_left := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (derivIso hMGU).invFun a = b := ⟨_, (derivIso hMGU).left_inv b⟩
    have e := congrArg (derivIso hMGU).invFun ((gnetArrows_rightStarUnits hMGU).unit_left A a)
    rwa [(derivIso hMGU).inv_comp, (derivIso hMGU).inv_act, (derivIso hMGU).inv_ident] at e
  unit_right := fun A _ _ b => by
    obtain ⟨a, rfl⟩ : ∃ a, (derivIso hMGU).invFun a = b := ⟨_, (derivIso hMGU).left_inv b⟩
    have e := congrArg (derivIso hMGU).invFun ((gnetArrows_rightStarUnits hMGU).unit_right A a)
    rwa [(derivIso hMGU).inv_comp, (derivIso hMGU).inv_act, (derivIso hMGU).inv_ident] at e

end Correspondence

end TranscendentalSyntax.MLL.ProbeMultiplicative
