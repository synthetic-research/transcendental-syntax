import Probe.TreeExecutionFreeze

/-!
# Probe (research only, #58 C3): the core of the associativity assembly

The generic step of the final assembly of the formula-associativity probes (branch
`research/c3-v0-formula-associativity`), stated once for both bracketings. Let `L₁` (the sites to
contract) and `L₂₃` (the others) be apart, `R` a constellation located at `L₁ ∪ L₂₃`, `P` a
pre-behaviour (the inner par) and `Tens` a family of constellations located at `L₂₃` (the
pre-tensor of the inner par's tests), with every constellation of `𝒰ᵒ_{L₂₃}` orthogonal to all of
`Tens` a member of `P`. Write `Ψ = contracted hMGU R (siteColours L₁)` (track C's explicit
`Ex_{L₁}(R)`) and `freeze L₁ Ψ` its freezing at `L₁` (track C's C4).

- One-class trees (`OneClassTree`): at most one partner per ray, acyclic, every star reaching
  every star, exactly one class, all for the site colours. They move along presentations
  (`OneClassTree.of_presentationEquiv`), have bounded support (`OneClassTree.supportBelow`, track
  C's `supportBelow_of_singleClass`), and `R ⊎ u` one gives `R` as a solvable forest for `L₁`
  (`solvableForest_of_oneClassTree`, track C's `solvableForest_of_tree`).
- Preservation (`frozen_oneClassTree`, `frozen_orthogonal`, `frozen_universe`, `frozen_mem`). If
  every `R ⊎ u`, `u` in `Tens`, is a one-class tree, then so is every `(freeze L₁ Ψ) ⊎ u` (track C's
  `preservation_contracted` and `freeze_contracted`); so `freeze L₁ Ψ` is orthogonal to `Tens` in
  `𝒰ᵒ_{L₂₃}`, and, `Tens` being inhabited, it lies in `𝒰ᵒ_{L₂₃}` itself: from the linear base of
  `(freeze L₁ Ψ) ⊎ u` for some `u` in `Tens` (not from a direct proof that `Ψ` alone has no link).
  So `freeze L₁ Ψ` is a member of `P`.
- Reflection (`orthogonal_of_frozen`). If `freeze L₁ Ψ` is a member of `P`, every member–test union
  of `P` is a tree (acyclic and connected), and `R ⊎ u` is acyclic, then for every test `u` of
  `P` in `𝒰ᵒ_{L₂₃}`, `R` and `u` are orthogonal at `L₁ ∪ L₂₃`. `u` is orthogonal to the frozen
  member; the member–test tree and track C's `freeze_contracted` carry its one class, at most one
  partner and connectivity to `Ψ ⊎ u`; track C's `reflection_contracted` brings them back to
  `R ⊎ u`, with a solvable forest from the preservation side.

`hMGU` is an explicit hypothesis, the library's standing assumption, which track C's execution
uses.

Scope: the localised stellar model of `Experiments/LocalisedStellar`, unchanged, with track C's
probes.
-/

namespace TranscendentalSyntax.MLL.ProbeFormulaAssociativity

open SourceStellar LocalisedStellar
open LocalisedStellar.TreeExecution (SolvableForest siteColours contracted freeze
  supportBelow_of_singleClass solvableForest_of_tree preservation_contracted freeze_contracted
  reflection_contracted noSelectedRay_of_apart supportBelow_left supportBelow_union
  connected_of_presentationEquiv)

/-! ## One-class trees -/

section Trees

/-- **A one-class tree**: at most one partner per ray, acyclic, every star reaching every star,
and exactly one class, all for the site colours. -/
structure OneClassTree (X : RawConstellation signature) : Prop where
  partner : X.AtMostOnePartner selectStable
  acyclic : DependencyAcyclic X selectStable
  connected : ∀ o o' : X.Occurrence, X.LinkReach selectStable o.val o'.val
  single : X.SingleClass selectStable

/-- **One-class trees do not see the presentation.** -/
theorem OneClassTree.of_presentationEquiv {X X' : RawConstellation signature}
    (e : X.PresentationEquiv X') (h : OneClassTree X) : OneClassTree X' := by
  have hp : X.AtMostOnePartner selectStable := h.partner
  exact ⟨RawConstellation.AtMostOnePartner.of_presentationEquiv e hp,
    (DependencyAcyclic.presentationEquiv_iff e).mp h.acyclic,
    connected_of_presentationEquiv e h.connected, h.single.of_presentationEquiv e⟩

/-- **A one-class tree has bounded support.** -/
theorem OneClassTree.supportBelow {X : RawConstellation signature} (h : OneClassTree X) :
    ∃ N, X.SupportBelow N :=
  supportBelow_of_singleClass h.partner h.single h.connected

/-- **A one-class tree has a solution of its links, one substitution per star.** -/
theorem OneClassTree.solvable {X : RawConstellation signature} (h : OneClassTree X) :
    ∃ κ : Nat → Nat → Term signature, X.LinksSolvedBySubstitutions selectStable κ := by
  obtain ⟨N, hN⟩ := h.supportBelow
  have hp : X.AtMostOnePartner selectStable := h.partner
  exact RawConstellation.AtMostOnePartner.exists_linksSolvedBySubstitutions_of_singleClass hN hp
    h.acyclic h.single h.connected

/-- **A one-class tree `R ⊎ u` makes `R` a solvable forest** for the colours of any `L₁`. -/
theorem solvableForest_of_oneClassTree {L₁ : StableSite → Prop} {R u : RawConstellation signature}
    (h : OneClassTree (R.disjointUnion u)) : ∃ N, SolvableForest R (siteColours L₁) N := by
  obtain ⟨N, hN⟩ := h.supportBelow
  obtain ⟨κ, hκ⟩ := h.solvable
  exact ⟨N, solvableForest_of_tree hN h.partner h.acyclic hκ⟩

/-- **A union of constellations located at one set of sites is located there.** -/
theorem located_disjointUnion {L : StableSite → Prop} {X Y : RawConstellation signature}
    (hX : Located L X) (hY : Located L Y) : Located L (X.disjointUnion Y) := fun k p x hx => by
  rw [RawConstellation.rayRef_disjointUnion] at hx
  split at hx
  · exact hX _ _ _ hx
  · exact hY _ _ _ hx

end Trees

/-! ## Preservation: the frozen contraction is a member -/

section Preservation

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L₂₃ : StableSite → Prop} {R : RawConstellation signature}

/-- **Preservation, frozen**: if `R ⊎ u` is a one-class tree, so is `(freeze L₁ Ψ) ⊎ u`, which has
finitely many classes too, and `freeze L₁ Ψ` is located at `L₂₃`. -/
theorem frozen_oneClassTree (hap : Apart L₁ L₂₃) (hR : Located (sitesUnion L₁ L₂₃) R)
    {u : RawConstellation signature} (hu : Located L₂₃ u) (h : OneClassTree (R.disjointUnion u)) :
    OneClassTree ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u) ∧
      ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).FiniteClasses
        selectStable ∧
      Located L₂₃ (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := preservation_contracted hMGU hR hu (noSelectedRay_of_apart hap hu)
    h.partner h.acyclic h.connected h.single
  obtain ⟨⟨i₁, i₂, i₃, i₄, i₅⟩, hloc⟩ := freeze_contracted hMGU hap hR hu
  exact ⟨⟨i₁.mpr g₁, i₄.mpr g₂, i₅.mpr g₃, i₃.mpr g₅⟩, i₂.mpr g₄, hloc⟩

/-- **Preservation, as orthogonality**: if `R ⊎ u` is a one-class tree, `u` and `freeze L₁ Ψ` are
orthogonal at `L₂₃`. -/
theorem frozen_orthogonal (hap : Apart L₁ L₂₃) (hR : Located (sitesUnion L₁ L₂₃) R)
    {u : RawConstellation signature} (hu : Located L₂₃ u) (h : OneClassTree (R.disjointUnion u)) :
    Orthogonal L₂₃ u (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨ht, hfin, hloc⟩ := frozen_oneClassTree hMGU hap hR hu h
  exact Orthogonal.symm
    ⟨⟨⟨ht.supportBelow, ht.partner, hfin⟩, located_disjointUnion hloc hu⟩, ht.single⟩

/-- **The frozen contraction lies in `𝒰ᵒ_{L₂₃}`**, from one one-class tree `R ⊎ u`: its support,
at most one partner and finitely many classes come from `(freeze L₁ Ψ) ⊎ u`, restricted to the
left. -/
theorem frozen_universe (hap : Apart L₁ L₂₃) (hR : Located (sitesUnion L₁ L₂₃) R)
    {u : RawConstellation signature} (hu : Located L₂₃ u) (h : OneClassTree (R.disjointUnion u)) :
    Universe L₂₃ (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨ht, -, hloc⟩ := frozen_oneClassTree hMGU hap hR hu h
  obtain ⟨N, hN⟩ := ht.supportBelow
  obtain ⟨κ, hκ⟩ := ht.solvable
  have hp : ((freeze L₁ (contracted hMGU R (siteColours L₁))).disjointUnion u).AtMostOnePartner
      selectStable := ht.partner
  have hone : (freeze L₁ (contracted hMGU R (siteColours L₁))).AtMostOnePartner selectStable :=
    (RawConstellation.RayEmbedding.inl _ u).atMostOnePartner hp
  have hac := DependencyAcyclic.left_of_disjointUnion ht.acyclic
  have hκ' : (freeze L₁ (contracted hMGU R (siteColours L₁))).LinksSolvedBySubstitutions
      selectStable (fun i => κ (2 * i)) := fun s s' hd =>
    hκ (s.relabel (RawConstellation.disjointUnion_even _ u _))
      (s'.relabel (RawConstellation.disjointUnion_even _ u _)) hd
  have hN' := supportBelow_left hN
  exact ⟨⟨⟨N, hN'⟩, hone, hone.finiteClasses_of_linksSolvedBySubstitutions hN' hκ' hac⟩, hloc⟩

/-- **Preservation: the frozen contraction is a member of the inner par.** If every `R ⊎ u`, `u` in
`Tens`, is a one-class tree, and `Tens` is inhabited, `freeze L₁ Ψ` is a member of `P`. -/
theorem frozen_mem (hap : Apart L₁ L₂₃) (hR : Located (sitesUnion L₁ L₂₃) R)
    {P Tens : PreBehaviour signature} (hTens : ∀ u, Tens u → Located L₂₃ u)
    (hP : ∀ Ψ', Universe L₂₃ Ψ' → (∀ u, Tens u → Orthogonal L₂₃ u Ψ') → P Ψ')
    (hpres : ∀ u, Tens u → OneClassTree (R.disjointUnion u)) (hne : ∃ u, Tens u) :
    P (freeze L₁ (contracted hMGU R (siteColours L₁))) := by
  obtain ⟨u₀, hu₀⟩ := hne
  exact hP _ (frozen_universe hMGU hap hR (hTens u₀ hu₀) (hpres u₀ hu₀))
    (fun u hu => frozen_orthogonal hMGU hap hR (hTens u hu) (hpres u hu))

end Preservation

/-! ## Reflection: orthogonality comes back from the frozen member -/

section Reflection

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))
  {L₁ L₂₃ : StableSite → Prop} {R : RawConstellation signature}

/-- **Reflection.** If `R` is a solvable forest for `L₁`, the frozen contraction `freeze L₁ Ψ` is a
member of `P`, every member–test union of `P` is acyclic and connected, and `R ⊎ u` is acyclic,
then `R` and every test `u` of `P` at `L₂₃` are orthogonal at `L₁ ∪ L₂₃`. -/
theorem orthogonal_of_frozen (hap : Apart L₁ L₂₃) (hR : Located (sitesUnion L₁ L₂₃) R) {N : Nat}
    (H : SolvableForest R (siteColours L₁) N) {P : PreBehaviour signature}
    (hfrozen : P (freeze L₁ (contracted hMGU R (siteColours L₁))))
    (htree : ∀ Ψ', P Ψ' → ∀ u, neg L₂₃ P u →
      DependencyAcyclic (Ψ'.disjointUnion u) selectStable ∧
        ∀ o o' : (Ψ'.disjointUnion u).Occurrence,
          (Ψ'.disjointUnion u).LinkReach selectStable o.val o'.val)
    {u : RawConstellation signature} (hu : neg L₂₃ P u)
    (hacyc : DependencyAcyclic (R.disjointUnion u) selectStable) :
    Orthogonal (sitesUnion L₁ L₂₃) R u := by
  have hO := hu.2 _ hfrozen
  obtain ⟨-, hconn⟩ := htree _ hfrozen u hu
  obtain ⟨⟨i₁, -, i₃, -, i₅⟩, -⟩ := freeze_contracted hMGU hap hR hu.1.2
  obtain ⟨hone, hfin, hsc, -⟩ := reflection_contracted hMGU hR hu.1.2
    (noSelectedRay_of_apart hap hu.1.2) H hacyc (i₁.mp hO.1.1.2.1) (i₅.mp hconn) (i₃.mp hO.2)
  obtain ⟨Nu, hNu⟩ := hu.1.1.1
  exact ⟨⟨⟨⟨_, supportBelow_union H.support hNu⟩, hone, hfin⟩,
    located_disjointUnion hR (hu.1.2.mono fun _ h => .inr h)⟩, hsc⟩

end Reflection

end TranscendentalSyntax.MLL.ProbeFormulaAssociativity
