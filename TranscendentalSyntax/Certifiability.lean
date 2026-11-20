import TranscendentalSyntax.ProofTranslation
import TranscendentalSyntax.StructureTypability
import TranscendentalSyntax.StellarCorrectness

/-!
# Certifiability of cut-free proof structures

ES2022 Def 4.24 calls a proof structure MLL- (MLL+MIX-) certifiable when some vertex labelling
makes it an MLL (MLL+MIX) proof-net, and Def 4.6 calls a labelled structure a proof-net when it
is `⟦π⟧` (Figure 24) for a sequent proof `π`. ES2022 Thms 4.25 and 4.26, which it cites rather
than proves, characterise certifiability by the switchings. This module states Def 4.24 for the
library's structures and #321's calculus, and proves cut-free typed forms of Thms 4.25 and 4.26
and, as a corollary, of Thm 4.31 with its printed left-hand side.

**The readings.**
- *`S = ⟦π⟧` as a labelled isomorphism* (`LabelledIso`). Figure 24 names no vertices, so the
  equality of Def 4.6 is read as #333's `ProofStructure.IsoVia` from the structure to the
  translation (`Derivation.translate`), carrying the labelling to the translation's. `IsoVia` is
  an isomorphism of the live positions witnessed by a map on all positions: it is not symmetric
  on the raw positions, and well-formedness is preserved from its source, not reflected to it.
  So the direction is fixed, from the structure to the translation, and the theorems assume the
  structure well formed.
- *Atomic axioms and lists* (`ProofTranslation`): #321's calculus has atomic axioms, list
  sequents and an exchange rule; the source has axioms on any formula and set sequents. The
  sequent `Γ` of `MIXCertifiableWith p Γ` is a list, and the structure's conclusions are labelled
  by a permutation of it.
- *Cut-free and nonempty.* The theorems are for structures without cuts. #250's
  `CertifiabilityExamples` (`Calibration`) refutes the printed Thms 4.25 and 4.26 with cuts
  (`untypedCorrect`: correct, no labelling) and Thm 4.25 for the empty structure (correct, but
  MIX is binary, so it translates no derivation); hence the hypotheses `p.cuts = []` and, for
  MLL+MIX, `p.live ≠ []`.

**What is proved.**
- `thm4_25`: a well-formed cut-free structure is MLL+MIX-certifiable exactly when it is
  `CorrectMIX` (every switching graph a forest) and has a live position.
- `thm4_26`: a well-formed cut-free structure is MLL-certifiable exactly when it is
  `CorrectMLL` (every switching graph a tree).
- `thm4_31_certifiable`: Thm 4.31 with "MLL-certifiable" on the left, for a well-formed,
  cut-free structure with some atomic well-typed labelling, from the library's
  `correctMLL_iff_passesTest` (whose left-hand side is `CorrectMLL`) and `thm4_26`. The typing
  hypothesis is the library's; without it the tests' existence fails silently on structures
  whose climbs do not end.

The (⇒) halves transfer correctness along the isomorphism (#333's `IsoVia.correctMIX_eq`,
`IsoVia.correctMLL_eq`) from the translation, which is isomorphic to `structureOf Γ d.linking`
(`Derivation.translate_iso`), correct by #327's and #329's soundness. The (⇐) halves type the
structure with fresh atoms (`ProofStructure.exists_wellTyped_of_correctMIX`), sequentialise it
(#327's and #329's `correctMIX_iff_derivable_of_names`, `correctMLL_iff_mixFree_derivable`), and
compare it with the derivation's translation through #216's names
(`ProofStructure.exists_isoVia_of_names`).

**Not claimed.** The printed statements (with cuts, for sets of formulas, with compound axioms);
Def 4.6's equality `S = ⟦π⟧` on the nose; that a certifying labelling must be the fresh-atom one.
-/

namespace TranscendentalSyntax.MLL

open ProofLikeStructure

namespace ProofStructure

variable {n m : Nat}

/-- **Two eligible structures with linkings equal up to orientation and order are isomorphic**,
labels matching, along a map chosen through #216's names: each live position of `p` to the live
position of `q` with its name. -/
theorem exists_isoVia_of_names {p : ProofStructure n} {label : Fin n → Formula} {Γ : List Formula}
    (hwf : p.WellFormed = true) (hty : p.WellTyped label = true) (hcut : p.cuts = [])
    (hΓ : p.conclusions.map label = Γ) {q : ProofStructure m} {label' : Fin m → Formula}
    (hwf' : q.WellFormed = true) (hty' : q.WellTyped label' = true) (hcut' : q.cuts = [])
    (hΓ' : q.conclusions.map label' = Γ) (hL : LinkEquiv p.axiomLinking q.axiomLinking)
    (hne : p.live ≠ []) :
    ∃ f, IsoVia f p q ∧ ∀ v ∈ p.live, label' (f v) = label v := by
  classical
  have hex : ∀ v ∈ p.live, ∃ w, w ∈ q.live ∧ q.nameOf w = p.nameOf v := fun v hv => by
    obtain ⟨w, hw, hn, -⟩ := exists_name?_of_isVertex hwf' hty' hΓ' (nameOf_isVertex hwf hcut hty hΓ hv)
    exact ⟨w, hw, nameOf_eq hn⟩
  obtain ⟨v₀, hv₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨w₀, -⟩ := hex v₀ hv₀
  let f : Fin n → Fin m := fun v =>
    if h : ∃ w, w ∈ q.live ∧ q.nameOf w = p.nameOf v then Classical.choose h else w₀
  have hF : ∀ v ∈ p.live, f v ∈ q.live ∧ q.nameOf (f v) = p.nameOf v := fun v hv => by
    have h := hex v hv
    simp only [f]
    split
    · exact Classical.choose_spec ‹_›
    · contradiction
  exact ⟨f, isoVia_of_names hwf hty hcut hΓ hwf' hty' hcut' hΓ' hF hL,
    fun v hv => label_eq_of_names hwf hty hcut hΓ hwf' hty' hcut' hΓ' hF hv⟩

/-- **A well-typed cut-free structure with a live position has a conclusion.** -/
theorem conclusions_ne_nil {p : ProofStructure n} (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) (hne : p.live ≠ []) :
    p.conclusions ≠ [] := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
  have hs := name?_isSome hwf hty hv
  unfold name? at hs
  cases hc : p.climb n v [] with
  | none => rw [hc] at hs; cases hs
  | some r =>
      have := mem_conclusions_of_climb hwf hcut hv hc
      exact List.ne_nil_of_mem this

end ProofStructure

/-! ## Def 4.24 -/

/-- **A labelled isomorphism** from `(p, label)` onto a labelled structure `T` (the reading of
ES2022 Def 4.6's `S = ⟦π⟧`): #333's `IsoVia` from `p` to `T.p`, carrying `label` on the live
positions to `T`'s labelling. The direction is fixed, from `p`: `IsoVia` is not symmetric on the
raw positions, and does not reflect well-formedness. -/
def LabelledIso {n : Nat} (p : ProofStructure n) (label : Fin n → Formula) (T : LabelledStructure) :
    Prop :=
  ∃ f, ProofStructure.IsoVia f p T.p ∧ ∀ v ∈ p.live, T.label (f v) = label v

/-- **MLL+MIX-certifiable with `⊢ Γ`** (ES2022 Def 4.24, read for #321's cut-free calculus with
atomic axioms and list sequents): some labelling makes `p` isomorphic, labels matching, to the
translation (Figure 24, `Derivation.translate`) of a derivation of `⊢ Γ`. -/
def MIXCertifiableWith {n : Nat} (p : ProofStructure n) (Γ : List Formula) : Prop :=
  ∃ (label : Fin n → Formula) (d : Derivation Γ), LabelledIso p label d.translate

/-- **MLL-certifiable with `⊢ Γ`** (ES2022 Def 4.24, same reading): as
`MIXCertifiableWith`, with a derivation without MIX. -/
def MLLCertifiableWith {n : Nat} (p : ProofStructure n) (Γ : List Formula) : Prop :=
  ∃ (label : Fin n → Formula) (d : Derivation Γ), d.MixFree ∧ LabelledIso p label d.translate

/-- **MLL+MIX-certifiable** (ES2022 Def 4.24): with some sequent. -/
def MIXCertifiable {n : Nat} (p : ProofStructure n) : Prop := ∃ Γ, MIXCertifiableWith p Γ

/-- **MLL-certifiable** (ES2022 Def 4.24): with some sequent. -/
def MLLCertifiable {n : Nat} (p : ProofStructure n) : Prop := ∃ Γ, MLLCertifiableWith p Γ

namespace ProofStructure

variable {n : Nat} {p : ProofStructure n}

/-- **Certification fixes the conclusions' labels**, up to order. -/
theorem MIXCertifiableWith.conclusions_perm (hwf : p.WellFormed = true) {Γ : List Formula}
    (h : MIXCertifiableWith p Γ) : ∃ label, (p.conclusions.map label).Perm Γ := by
  obtain ⟨label, d, f, hiso, hl⟩ := h
  refine ⟨label, ?_⟩
  have := hiso.conclusions_label_perm hwf hl
  rwa [d.translate_conclusions] at this

/-- The live positions of an isomorphic image are empty only if the source's are. -/
theorem live_ne_nil_of_iso {m : Nat} {f : Fin n → Fin m} {q : ProofStructure m}
    (h : IsoVia f p q) (hq : q.live ≠ []) : p.live ≠ [] := fun hp => by
  have := h.live
  rw [hp] at this
  exact hq (List.Perm.nil_eq this).symm

/-! ## Thms 4.25 and 4.26, cut-free -/

/-- **ES2022 Thm 4.25, cut-free and typed by certification**: a well-formed cut-free structure is
MLL+MIX-certifiable (Def 4.24, read as a labelled isomorphism onto the translation of a
derivation of #321's calculus: atomic axioms, list sequents) exactly when it is `CorrectMIX`
(every switching graph a forest) and has a live position. Not the printed statement: with cuts
it fails, and the empty structure is `CorrectMIX` without being certifiable
(`CertifiabilityExamples`, #250). -/
theorem thm4_25 (hwf : p.WellFormed = true) (hcut : p.cuts = []) :
    MIXCertifiable p ↔ p.CorrectMIX = true ∧ p.live ≠ [] := by
  constructor
  · rintro ⟨Γ, label, d, f, hiso, -⟩
    obtain ⟨g, hiso', -⟩ := d.translate_iso
    have hs : (structureOf Γ d.linking).CorrectMIX = true :=
      (MLL.correctMIX_iff_derivable d.ne_nil d.isLinking d.joinsDual).mpr ⟨d, LinkEquiv.refl _⟩
    rw [hiso'.correctMIX_eq d.translate_wellFormed, hiso.correctMIX_eq hwf] at hs
    exact ⟨hs, live_ne_nil_of_iso hiso d.translate_live_ne_nil⟩
  · rintro ⟨hc, hne⟩
    obtain ⟨label, hty⟩ := exists_wellTyped_of_correctMIX hc hcut
    have hΓ : p.conclusions ≠ [] := conclusions_ne_nil hwf hcut hty hne
    obtain ⟨d, hdL⟩ := (correctMIX_iff_derivable_of_names hwf hty hcut rfl
      (by simpa using hΓ)).mp hc
    obtain ⟨f, hiso, hl⟩ := exists_isoVia_of_names hwf hty hcut rfl d.translate_wellFormed
      d.translate_wellTyped d.translate_cuts d.translate_conclusions
      (by rw [d.axiomLinking_translate]
          exact (LinkEquiv.of_reorient (reorient_linkingOf label)).trans hdL.symm) hne
    exact ⟨_, label, d, f, hiso, hl⟩

/-- **ES2022 Thm 4.26, cut-free and typed by certification**: a well-formed cut-free structure is
MLL-certifiable (Def 4.24, read as a labelled isomorphism onto the translation of a MIX-free
derivation of #321's calculus: atomic axioms, list sequents) exactly when it is `CorrectMLL`
(every switching graph a tree; the source's "MLL+MIX-certifiable and connected"). Not the printed
statement, which fails with cuts (`CertifiabilityExamples`, #250). -/
theorem thm4_26 (hwf : p.WellFormed = true) (hcut : p.cuts = []) :
    MLLCertifiable p ↔ p.CorrectMLL = true := by
  constructor
  · rintro ⟨Γ, label, d, hmf, f, hiso, -⟩
    obtain ⟨g, hiso', -⟩ := d.translate_iso
    have hs : (structureOf Γ d.linking).CorrectMLL = true :=
      (MLL.correctMLL_iff_mixFree_derivable d.ne_nil d.isLinking d.joinsDual).mpr
        ⟨d, hmf, LinkEquiv.refl _⟩
    rwa [hiso'.correctMLL_eq d.translate_wellFormed, hiso.correctMLL_eq hwf] at hs
  · intro hc
    have hne := ((correctMLL_iff (p := p)).mp hc).2.1
    obtain ⟨label, hty⟩ := exists_wellTyped_of_correctMIX (correctMIX_of_correctMLL hc) hcut
    have hΓ : p.conclusions ≠ [] := conclusions_ne_nil hwf hcut hty hne
    obtain ⟨d, hmf, hdL⟩ := (ProofStructure.correctMLL_iff_mixFree_derivable hwf hty hcut rfl
      (by simpa using hΓ)).mp hc
    obtain ⟨f, hiso, hl⟩ := exists_isoVia_of_names hwf hty hcut rfl d.translate_wellFormed
      d.translate_wellTyped d.translate_cuts d.translate_conclusions
      (by rw [d.axiomLinking_translate]
          exact (LinkEquiv.of_reorient (reorient_linkingOf label)).trans hdL.symm) hne
    exact ⟨_, label, d, hmf, f, hiso, hl⟩

/-! ## Thm 4.31 with its printed left-hand side -/

section StellarCriterion

open SourceStellar

variable (hMGU : ∀ n : Nat, ScopedEquation.SingleEquationMGUExists signature (Fin n))

/-- **ES2022 Thm 4.31 with "MLL-certifiable" on the left**, cut-free and typed: a well-formed,
cut-free structure with an atomic well-typed labelling is MLL-certifiable (Def 4.24, read as in
`thm4_26`) exactly when it has a live position and, for every switching, its test beside its
vehicle passes (exactly one correct saturated class, whose entry is `[p_{v₁}(X), …, p_{vₙ}(X)]`,
counting classes, under `hMGU`). From the library's `correctMLL_iff_passesTest` and `thm4_26`. -/
theorem thm4_31_certifiable (hwf : p.WellFormed = true) (hcut : p.cuts = [])
    {label : Fin n → Formula} (hty : p.WellTyped label = true) :
    MLLCertifiable p ↔ p.live ≠ [] ∧
      ∀ (choices : List Bool) (R V : RawConstellation signature),
        p.test? choices = some R → p.testVehicle? = some V → PassesTest hMGU p R V :=
  (thm4_26 hwf hcut).trans (correctMLL_iff_passesTest hMGU hwf hcut hty)

end StellarCriterion

end ProofStructure

end TranscendentalSyntax.MLL
