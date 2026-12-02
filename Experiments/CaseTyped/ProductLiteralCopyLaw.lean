import Experiments.CaseTyped.ProductExecutions
import Experiments.CaseTyped.LiteralCopyLaw

/-!
# R_c⁺: the copy law on the nose and up to erasure, in `×` form (VDT's R1, its `×` pair)

DOCSTRING TO COME
-/

namespace TranscendentalSyntax.MLL.CaseTyped

open SourceStellar

variable {S : SortSignature}

/-! ## Renamings, variants and arrow stars -/

/-- **A ray of a star, read back from a variant** (support; ledger S0.pres): the variant's ray,
renamed back by the inverse permutation. -/
theorem variant_ray_eq {s s' : RawStar signature} {π : IndexBijection (Fin s.1) (Fin s'.1)}
    {ν : VariablePermutation} (hν : ∀ i, Term.rename ν.forward (s.2 i) = s'.2 (π.forward i))
    (i : Fin s.1) : s.2 i = Term.rename ν.backward (s'.2 (π.forward i)) := by
  rw [← hν, Term.rename_comp, show ν.backward ∘ ν.forward = id from funext ν.leftInv,
    Term.rename_id]

/-- **Renaming by a permutation is injective** (support; ledger S0.pres). -/
theorem rename_perm_inj (ν : VariablePermutation) {t t' : Term signature}
    (h : Term.rename ν.forward t = Term.rename ν.forward t') : t = t' := by
  have h' := congrArg (Term.rename ν.backward) h
  rwa [Term.rename_comp, Term.rename_comp, show ν.backward ∘ ν.forward = id from funext ν.leftInv,
    Term.rename_id, Term.rename_id] at h'

/-- **Renaming a pair renames its components** (support; ledger L.encoding). -/
theorem rename_pairTerm (ρ : Nat → Nat) (u v : Term signature) :
    Term.rename ρ (pairTerm u v) = pairTerm (Term.rename ρ u) (Term.rename ρ v) := by
  rw [Term.rename_eq_subst, subst_pairTerm, ← Term.rename_eq_subst, ← Term.rename_eq_subst]

/-- **A renamed substitution keeps a left inverse** (support; ledger S0.pres): if `μ` sends each
`θ z` to `ζ z`, then `μ`, read through the inverse permutation, sends each renamed `θ z` to `ζ z`. -/
theorem subst_inv_rename (ν : VariablePermutation) {θ μ ζ : Nat → Term signature}
    (h : ∀ z, Term.subst μ (θ z) = ζ z) (z : Nat) :
    Term.subst (fun w => μ (ν.backward w)) (Term.rename ν.forward (θ z)) = ζ z := by
  rw [Term.subst_rename]
  simp only [ν.leftInv]
  exact h z

/-- **A variant of an arrow star is an arrow star, its payloads renamed** (support; ledger
S1.syntax): the rays are carried back by the inverse permutation. -/
theorem IsArrowStar.of_variant {i o : StableSite} {s s' : RawStar signature}
    {π t : Term signature} (h : IsArrowStar i o s' π t) (hv : s.Variant s') :
    ∃ ν : VariablePermutation,
      IsArrowStar i o s (Term.rename ν.forward π) (Term.rename ν.forward t) := by
  obtain ⟨e, ρ, hρ⟩ := hv
  obtain ⟨p, q, hp, hq, hpl⟩ := h
  have back := variant_ray_eq hρ
  refine ⟨ρ.symm, e.backward p, e.backward q, ?_, ?_, fun j hjp hjq => ?_⟩
  · rw [back, e.rightInv, hp, LocalisedStellar.rename_siteRay]
    rfl
  · rw [back, e.rightInv, hq, LocalisedStellar.rename_siteRay]
    rfl
  · rw [back, LocalisedStellar.plainTerm_rename_iff]
    exact hpl _ (fun h => hjp (by rw [← h, e.leftInv])) (fun h => hjq (by rw [← h, e.leftInv]))

/-- **A ray one up to the site of a plain ray with a plain ray is plain** (support; ledger
S0.interface). -/
theorem plainTerm_of_sameRayUpToSite {x y : Term signature}
    (h : LocalisedStellar.SameRayUpToSite x y) (hx : PlainTerm x) : PlainTerm y := by
  rcases h with rfl | ⟨ℓ, ℓ', u, hu, -, rfl⟩
  · exact hx
  · exact LocalisedStellar.plainTerm_unaryApp hu

/-! ## The output star of a hub chain's line, ray by ray -/

namespace HubChain.Line

variable {U : RawConstellation signature} {H : HubChain U} {δ : LinkDiagram U DualD}
  (l : H.Line δ)

/-- **The rays of an output star of a sorted line, unfrozen** (support; ledger S0.exec): each is
the image of a free ray of the first star, under the principal solution at the first vertex, a
pad's image plain, or the image of a free ray of the hub, under the solution at the hub. -/
theorem outputStar_rays {L : Location S} {Lcut : StableSite → Prop} (SC : H.C.Sorted L Lcut)
    (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ) (hsat : δ.Saturated)
    (u : ScopedEquation.PrincipalFamilySolution δ.equation) (j : Fin (δ.outputStar u Lcut).1) :
    (∃ p x, H.Free₀ (δ.map.vertex l.v₀) p x ∧
      (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x ∧
      (PlainTerm x → PlainTerm (Term.subst (δ.solutionAt u l.v₀) x))) ∨
    (∃ p x, H.FreeHub p x ∧ (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x) := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨hty, h | h⟩ := l.outputStar_ray SC hsat u hΓv hσs hσn j
  · obtain ⟨p, x, hx, -, -, he, hs⟩ := h
    refine .inl ⟨p, x, hx, he, fun hpl => ?_⟩
    rw [he] at hty
    rcases hty with ⟨c, ℓ, w, hw, -⟩ | hpad
    · obtain ⟨t, rfl, -⟩ := hs c ℓ w hw
      exact absurd hpl LocalisedStellar.siteRay_not_plain
    · exact hpad.1
  · obtain ⟨p, x, hx, -, -, he, -⟩ := h
    exact .inr ⟨p, x, hx, he⟩

/-- **A free ray of the first star has its image in the output star** (support; ledger S0.exec). -/
theorem exists_outputStar_free₀ {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation) {p : Nat}
    {x : Term signature} (h : H.Free₀ (δ.map.vertex l.v₀) p x) :
    ∃ j, (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₀) x := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨j, hj, -⟩ := l.exists_output_of_free₀ SC hsat u hΓv hσs hσn h
  exact ⟨j, hj⟩

/-- **A free ray of the hub has its image in the output star** (support; ledger S0.exec). -/
theorem exists_outputStar_freeHub {L : Location S} {Lcut : StableSite → Prop}
    (SC : H.C.Sorted L Lcut) (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hsat : δ.Saturated) (u : ScopedEquation.PrincipalFamilySolution δ.equation) {p : Nat}
    {x : Term signature} (h : H.FreeHub p x) :
    ∃ j, (δ.outputStar u Lcut).2 j = Term.subst (δ.solutionAt u l.v₂) x := by
  obtain ⟨Γv, hΓv⟩ := exists_fin_family fun v => SC.ctx (δ.map.vertex v) (δ.map.vertexDefined v)
  obtain ⟨Γ', hσs, hσn⟩ := H.C.exists_principalCtx SC O K hinh u Γv hΓv
  obtain ⟨j, hj, -⟩ := l.exists_output_of_freeHub SC hsat u hΓv hσs hσn h
  exact ⟨j, hj⟩

end HubChain.Line

/-! ## `Diag_B ∘ f`: the per-key normal form of every execution -/

/-- **The per-key normal form of a star of `Diag_B ∘ f`** (support; ledger S0.exec; DT report
l. 58: "Diag_B∘f … with outputs pair(t_k, t_k)"; the review of #493, §3, "per-key syntactic normal
forms ... including exactly the surviving pad positions and no frozen boundary rays"): through the
star `k` of `f`, with input payload `π` and output payload `t`, under a renaming `γ` of its
variables (a left inverse `μ`), the star has the shape with the input `(0, [])` and the output
`(3, [])`, its rays are `+(0)(πγ)`, `−(3)(pair(tγ, tγ))` and the images of the star's pads, plain,
and each of these occurs. -/
def DiagOutNF (f : RawConstellation signature) (k : Nat) (e : RawStar signature) : Prop :=
  ∃ (π t : Term signature) (γ μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    (∀ y, Term.subst μ (γ y) = .var y) ∧ StarShape (rootSite 0) [rootSite 3] e ∧
    (∀ j, e.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst γ π) ∨
      e.2 j = LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (Term.subst γ t) (Term.subst γ t)) ∨
      (PlainTerm (e.2 j) ∧ ∃ p r, f.rayRef k p = some r ∧ PlainTerm r)) ∧
    (∃ j, e.2 j = LocalisedStellar.siteRay true (rootSite 0) (Term.subst γ π)) ∧
    (∃ j, e.2 j = LocalisedStellar.siteRay false (rootSite 3)
      (pairTerm (Term.subst γ t) (Term.subst γ t))) ∧
    ∀ p r, f.rayRef k p = some r → PlainTerm r → ∃ j, e.2 j = Term.subst γ r

/-- **The normal form passes to variants** (support; ledger S0.exec): the renaming and its left
inverse are carried through the variant's permutation. -/
theorem DiagOutNF.of_variant {f : RawConstellation signature} {k : Nat}
    {e e' : RawStar signature} (h : DiagOutNF f k e') (hv : e.Variant e') : DiagOutNF f k e := by
  obtain ⟨π, t, γ, μ, hp, hq, hμ, hsh, hcases, hin, hout, hpads⟩ := h
  obtain ⟨e₀, ν, hν⟩ := hv
  have back := variant_ray_eq hν
  refine ⟨π, t, fun y => Term.rename ν.backward (γ y), fun w => μ (ν.forward w), hp, hq,
    fun y => ?_, hsh.variant (RawStar.Variant.symm ⟨e₀, ν, hν⟩), fun j => ?_, ?_, ?_,
    fun p r hr hpl => ?_⟩
  · exact subst_inv_rename ν.symm hμ y
  · rw [back]
    rcases hcases (e₀.forward j) with h | h | ⟨hpl, hr⟩
    · rw [h, LocalisedStellar.rename_siteRay, SourceDualDescent.rename_subst]
      exact .inl rfl
    · rw [h, LocalisedStellar.rename_siteRay, rename_pairTerm, SourceDualDescent.rename_subst]
      exact .inr (.inl rfl)
    · exact .inr (.inr ⟨(LocalisedStellar.plainTerm_rename_iff _ _).mpr hpl, hr⟩)
  · obtain ⟨j, hj⟩ := hin
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, LocalisedStellar.rename_siteRay, SourceDualDescent.rename_subst]
  · obtain ⟨j, hj⟩ := hout
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, LocalisedStellar.rename_siteRay, rename_pairTerm,
      SourceDualDescent.rename_subst]
  · obtain ⟨j, hj⟩ := hpads p r hr hpl
    refine ⟨e₀.backward j, ?_⟩
    rw [back, e₀.rightInv, hj, SourceDualDescent.rename_subst]

section DiagOut

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The normal form names its star** (support; ledger S0.H3c): two normal forms of one star go
through one star of `f`, since its input ray instantiates both guards, and the guards of distinct
stars do not unify (`arrow_guards_apart`). -/
theorem DiagOutNF.key_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k k' : Nat} {e : RawStar signature} (h : DiagOutNF f k e) (h' : DiagOutNF f k' e) :
    k = k' := by
  obtain ⟨π, t, γ, μ, ⟨p, hp⟩, -, -, -, -, ⟨j, hj⟩, -, -⟩ := h
  obtain ⟨π', t', γ', μ', ⟨p', hp'⟩, -, -, -, hcases', -, -, -⟩ := h'
  refine Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp hp' ⟨γ, γ', ?_⟩
  rcases hcases' j with h | h | ⟨hpl, -⟩
  · rw [hj] at h
    exact (LocalisedStellar.siteRay_inj h).2.2
  · rw [hj] at h
    exact absurd (LocalisedStellar.siteRay_inj h).1 (by decide)
  · exact absurd hpl (by rw [hj]; exact LocalisedStellar.siteRay_not_plain)

/-- **A class of `Diag_B ∘ f` has the normal form of its star of `f`** (support; ledger S0.exec;
the review of #493, §3), under every principal solution: the identity on the star of `f`, with the
wire and the diagonal taking its output payload, solves the line, so the principal solution renames
the star's variables (a left inverse); the free rays are the star's input and pads, renamed, and
the diagonal's `−(3)(pair(x, x))`, whose `x` the line sends to the output payload. Nothing is
frozen. -/
theorem diagOut_outputStar_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (diagOutCut b f) DualD} (hsat : δ.Saturated)
    (l : (diagOutChain hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 4 * k) :
    DiagOutNF f k (δ.outputStar u (cutSites (.negAtom b) (1, []) (2, []))) := by
  obtain ⟨k', hk', hfk⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  obtain rfl : k' = k := by omega
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hfk
  have hout : ∀ {p : Nat} {t : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay false (rootSite 1) t) → t = t₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hq₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hq₀))).2.2
  have hin : ∀ {p : Nat} {π : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
  -- the line's solution carries the output payload to the diagonal
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hhub : δ.solutionAt u l.v₂ 0 = Term.subst (δ.solutionAt u l.v₀) t₀ :=
    ((hsol.1 q₀ t₀ (by rw [hk]; exact downChain_rPort_arrow.mpr hq₀)).trans
      (hsol.2 0 X (downChain_lPort_hub.mpr ⟨rfl, rfl⟩))).symm
  -- the principal solution renames the star of `f`
  have h02 := l.v₀_ne_v₂
  have h01 := l.v₀_ne_v₁
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = l.v₀ then Term.var else fun _ => t₀
  have hξ₀ : ξ l.v₀ = Term.var := ite_eq_left rfl
  have hξ₁ : ξ l.v₁ = fun _ => t₀ := ite_eq_right fun h => h01 h.symm
  have hξ₂ : ξ l.v₂ = fun _ => t₀ := ite_eq_right fun h => h02 h.symm
  have hsolξ : δ.Solves ξ := by
    refine (l.solves_iff hsat).mpr ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · rw [hk] at hR
      rw [hout (downChain_rPort_arrow.mp hR), hξ₀, hξ₁, Term.subst_var]
      rfl
    · obtain ⟨-, rfl⟩ := downChain_lPort_hub.mp hL
      rw [hξ₁, hξ₂]
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hsolξ
  have hμ₀ : ∀ y, Term.subst μ (δ.solutionAt u l.v₀ y) = .var y := fun y => by
    rw [← hμ, hξ₀]
  refine ⟨π₀, t₀, δ.solutionAt u l.v₀, μ, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, hμ₀,
    diagOut_starShape O K hinh hA hB hf hne hsat l u, fun j => ?_, ?_, ?_, fun p r hr hpl => ?_⟩
  · rcases l.outputStar_rays (diagOutSorted hinh hA hB hf hne) O K hinh hsat u j with
      ⟨p, x, hx, he, hpl⟩ | ⟨p, x, hx, he⟩
    · rw [hk] at hx
      obtain ⟨hx, hnot⟩ := downChain_free₀.mp hx
      rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
      · rw [he, LocalisedStellar.subst_siteRay, hin hx]
        exact .inl rfl
      · exact absurd rfl (hnot t)
      · exact .inr (.inr ⟨he ▸ hpl hp, p, x, hx, hp⟩)
    · obtain ⟨-, rfl⟩ := downChain_freeHub.mp hx
      rw [he, LocalisedStellar.subst_siteRay, subst_pairTerm]
      refine .inr (.inl ?_)
      show LocalisedStellar.siteRay false (rootSite 3)
          (pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 0)) = _
      rw [hhub]
  · obtain ⟨j, hj⟩ := l.exists_outputStar_free₀ (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
      (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (p := p₀)
      (x := LocalisedStellar.siteRay true (rootSite 0) π₀)
      (by rw [hk]; exact downChain_free₀.mpr ⟨hp₀, fun t he =>
        absurd (LocalisedStellar.siteRay_inj he).1 (by decide)⟩)
    exact ⟨j, by rw [hj, LocalisedStellar.subst_siteRay]⟩
  · obtain ⟨j, hj⟩ := l.exists_outputStar_freeHub (diagOutSorted hinh hA hB hf hne) O K hinh hsat
      u (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (downChain_freeHub.mpr ⟨rfl, rfl⟩)
    refine ⟨j, ?_⟩
    rw [hj, LocalisedStellar.subst_siteRay, subst_pairTerm]
    show LocalisedStellar.siteRay false (rootSite 3)
        (pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 0)) = _
    rw [hhub]
  · obtain ⟨j, hj⟩ := l.exists_outputStar_free₀ (diagOutSorted hinh hA hB hf hne) O K hinh hsat u
      (Lcut := cutSites (.negAtom b) (1, []) (2, [])) (p := p) (x := r)
      (by rw [hk]; exact downChain_free₀.mpr ⟨hr, fun t he =>
        LocalisedStellar.siteRay_not_plain (he ▸ hpl)⟩)
    exact ⟨j, hj⟩

/-- **Every execution of `Diag_B ∘ f` has the per-key normal form** (support; ledger S0.exec; the
review of #493, §3): for every representative and every principal solution that `IsExecution`
admits, each star has the normal form of one star of `f`; two stars with the normal form of one
star of `f` are one; and every star of `f` has a star of the execution in its normal form. -/
theorem diagOut_execution_nf (O : SortOracle S) (K : SortCode S)
    (hinh : ∀ τ, SortInhabited S τ) (hA : κ a = some A) (hB : κ b = some B)
    (hf : RcShaped κ (arrowPlacement a b) f) (hne : ∃ k, Occurs f k)
    {E : RawConstellation signature}
    (hE : WiredCutExecution (.negAtom b) (1, []) (2, []) f (diagStar (rootSite 2) (rootSite 3)) E) :
    (∀ o, ∃ k, DiagOutNF f k (E.starAt o)) ∧
      (∀ o o' k, DiagOutNF f k (E.starAt o) → DiagOutNF f k (E.starAt o') → o = o') ∧
      ∀ k, Occurs f k → ∃ o, DiagOutNF f k (E.starAt o) := by
  let P : Nat → RawStar signature → Prop := fun k s => ∃ k', k = 4 * k' ∧ DiagOutNF f k' s
  obtain ⟨key, hinj, hP, hon⟩ := (diagOutChain hA hf hne).execution_keys hE P
    (fun δ l u hδ => by
      obtain ⟨k', hk, -⟩ := downCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      exact ⟨k', hk, diagOut_outputStar_nf O K hinh hA hB hf hne hδ.2 l u hk⟩)
    (fun k s s' hv ⟨k', hk, h⟩ => ⟨k', hk, h.of_variant hv⟩)
  refine ⟨fun o => ?_, fun o o' k h h' => ?_, fun k hk => ?_⟩
  · obtain ⟨-, -, k', -, h⟩ := hP o
    exact ⟨k', h⟩
  · obtain ⟨-, -, k₁, h₁, hn₁⟩ := hP o
    obtain ⟨-, -, k₂, h₂, hn₂⟩ := hP o'
    obtain rfl := hn₁.key_unique hA hf h
    obtain rfl := hn₂.key_unique hA hf h'
    exact hinj o o' (h₁.trans h₂.symm)
  · obtain ⟨o, ho⟩ := hon (4 * k) (downCut_isSome_arrow hk) (downSlot_arrow (by omega))
      (diagOut_chainSolves hA hf hne hk)
    obtain ⟨-, -, k', hk', h⟩ := hP o
    rw [ho] at hk'
    obtain rfl : k = k' := by omega
    exact ⟨o, h⟩

end DiagOut

/-! ## `f ∘ π_j`: the per-key normal form of every execution (the projection class) -/

/-- **Renaming the pair a projection reads renames its components** (support; ledger S1.syntax). -/
theorem rename_projPair (ρ : Nat → Nat) (j : Bool) (c d : Term signature) :
    Term.rename ρ (projPair j c d) = projPair j (Term.rename ρ c) (Term.rename ρ d) := by
  cases j <;> exact rename_pairTerm ρ _ _

/-- **The per-key normal form of a star of `f ∘ π_j`** (support; ledger S0.exec; the review of
#493, §3: "the projection class (the hub's variable kept apart)"): through the star `k` of `f`, with
input payload `π` and output payload `t`, under a renaming `θ` of its variables, the star is an arrow
star from `(5, [])` to `(1, [])` with the guard `projPair j (πθ) y` and the output `tθ`, the
projected-away factor a variable `y` kept apart from the renamed ones: one substitution `μ` sends
each `θ z` to `z + 1` and `y` to `0`. -/
def ProjStarNF (f : RawConstellation signature) (j : Bool) (k : Nat) (s : RawStar signature) :
    Prop :=
  ∃ (π t : Term signature) (θ : Nat → Term signature) (y : Nat) (μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    IsArrowStar (rootSite 5) (rootSite 1) s (projPair j (Term.subst θ π) (.var y))
      (Term.subst θ t) ∧
    (∀ z, Term.subst μ (θ z) = .var (z + 1)) ∧ μ y = .var 0

/-- **The projection's normal form passes to variants** (support; ledger S0.exec). -/
theorem ProjStarNF.of_variant {f : RawConstellation signature} {j : Bool} {k : Nat}
    {s s' : RawStar signature} (h : ProjStarNF f j k s') (hv : s.Variant s') :
    ProjStarNF f j k s := by
  obtain ⟨π, t, θ, y, μ, hp, hq, ha, hμ, hy⟩ := h
  obtain ⟨ν, ha'⟩ := ha.of_variant hv
  refine ⟨π, t, fun z => Term.rename ν.forward (θ z), ν.forward y, fun w => μ (ν.backward w), hp,
    hq, ?_, fun z => subst_inv_rename ν hμ z, ?_⟩
  · rw [rename_projPair, SourceDualDescent.rename_subst, SourceDualDescent.rename_subst] at ha'
    exact ha'
  · show μ (ν.backward (ν.forward y)) = _
    rw [ν.leftInv, hy]

section Projections

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **A class of `f ∘ π_j` has the projection's normal form of its star of `f`** (support; ledger
S0.exec; the review of #493, §3), under every principal solution: the star renamed by
`z ↦ z + 1`, the wire and the hub's consumed factor taking its guard, and the hub's other factor
`0`, solve the line, so the principal solution renames the star's variables and sends the hub's
free factor to a variable apart from them (a left inverse). The free rays are the hub's
`+(5)(pair(x, y))` and the star's output and pads, renamed. -/
theorem proj_outputStar_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {δ : LinkDiagram (projCut a j f) DualD} (hsat : δ.Saturated)
    (l : (projChain j hA hf hne).Line δ) (u : ScopedEquation.PrincipalFamilySolution δ.equation)
    {k : Nat} (hk : δ.map.vertex l.v₀ = 2 * k + 1) :
    ProjStarNF f j k (δ.outputStar u (cutSites (.negAtom a) (6, []) (0, []))) := by
  obtain ⟨k', hk', hfk⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
  obtain rfl : k' = k := by omega
  obtain ⟨p₀, π₀, hp₀⟩ := arrow_input_exists hA hf hfk
  obtain ⟨q₀, t₀, hq₀⟩ := arrow_output_exists hA hf hfk
  have hin : ∀ {p : Nat} {π : Term signature},
      f.rayRef k' p = some (LocalisedStellar.siteRay true (rootSite 0) π) → π = π₀ := fun hp => by
    obtain rfl := arrow_ray_unique hA hf hp hp₀
    exact (LocalisedStellar.siteRay_inj (Option.some.inj (hp.symm.trans hp₀))).2.2
  have hsh := proj_starShape O K hinh j hA hB hf hne hsat l u
  -- the line carries the guard to the hub's consumed factor
  have hsol := (l.solves_iff hsat).mp (δ.solves_solutionAt u)
  have hhub : δ.solutionAt u l.v₂ j.toNat = Term.subst (δ.solutionAt u l.v₀) π₀ :=
    ((hsol.1 p₀ π₀ (by rw [hk]; exact upChain_rPort_arrow.mpr hp₀)).trans
      (hsol.2 1 (.var j.toNat) (upChain_lPort_hub.mpr ⟨rfl, rfl⟩))).symm
  -- principality: the star renamed by `z ↦ z + 1`, the free factor at `0`
  let sh : Nat → Term signature := fun z => .var (z + 1)
  let ξ : Fin δ.graph.vertexCount → Nat → Term signature := fun w =>
    if w = l.v₀ then sh else if w = l.v₂ then
      (fun z => if z = j.toNat then Term.subst sh π₀ else .var 0) else fun _ => Term.subst sh π₀
  have hξ₀ : ξ l.v₀ = sh := ite_eq_left rfl
  have hξ₂ : ξ l.v₂ = fun z => if z = j.toNat then Term.subst sh π₀ else .var 0 := by
    show (if l.v₂ = l.v₀ then _ else if l.v₂ = l.v₂ then _ else _) = _
    rw [ite_eq_right l.v₀_ne_v₂.symm, ite_eq_left rfl]
  have hξ₁ : ξ l.v₁ = fun _ => Term.subst sh π₀ := by
    show (if l.v₁ = l.v₀ then _ else if l.v₁ = l.v₂ then _ else _) = _
    rw [ite_eq_right l.v₀_ne_v₁.symm, ite_eq_right l.v₁_ne_v₂]
  have hsolξ : δ.Solves ξ := by
    refine (l.solves_iff hsat).mpr ⟨fun p t hR => ?_, fun q t hL => ?_⟩
    · rw [hk] at hR
      rw [hin (upChain_rPort_arrow.mp hR), hξ₀, hξ₁]
      rfl
    · obtain ⟨-, rfl⟩ := upChain_lPort_hub.mp hL
      rw [hξ₁, hξ₂]
      show Term.subst sh π₀ = if j.toNat = j.toNat then Term.subst sh π₀ else .var 0
      rw [ite_eq_left rfl]
  obtain ⟨μ, hμ⟩ := δ.exists_eq_subst_solutionAt u hsolξ
  have hμ₀ : ∀ z, Term.subst μ (δ.solutionAt u l.v₀ z) = .var (z + 1) := fun z => by
    rw [← hμ, hξ₀]
  have hμ₂ : Term.subst μ (δ.solutionAt u l.v₂ (!j).toNat) = .var 0 := by
    rw [← hμ, hξ₂]
    show (if (!j).toNat = j.toNat then Term.subst sh π₀ else .var 0) = .var 0
    rw [ite_eq_right (by cases j <;> decide)]
  obtain ⟨y, hy, hμy⟩ := exists_var_of_subst_eq_var hμ₂
  have hpair : pairTerm (δ.solutionAt u l.v₂ 0) (δ.solutionAt u l.v₂ 1) =
      projPair j (Term.subst (δ.solutionAt u l.v₀) π₀) (.var y) := by
    cases j
    · show pairTerm (δ.solutionAt u l.v₂ (false.toNat)) (δ.solutionAt u l.v₂ ((!false).toNat)) =
        pairTerm _ _
      rw [hhub, hy]
    · show pairTerm (δ.solutionAt u l.v₂ ((!true).toNat)) (δ.solutionAt u l.v₂ (true.toNat)) =
        pairTerm _ _
      rw [hhub, hy]
  -- the arrow star: the hub's guard, the star's output, and plain rays besides
  let Lc := cutSites (.negAtom a) (6, []) (0, [])
  obtain ⟨jp, hjp⟩ := l.exists_outputStar_freeHub (projSorted hinh j hA hB hf hne) O K hinh hsat u
    (Lcut := Lc) (upChain_freeHub.mpr ⟨rfl, rfl⟩)
  rw [LocalisedStellar.subst_siteRay, subst_pairTerm] at hjp
  obtain ⟨jq, hjq⟩ := l.exists_outputStar_free₀ (projSorted hinh j hA hB hf hne) O K hinh hsat u
    (Lcut := Lc) (p := q₀) (x := LocalisedStellar.siteRay false (rootSite 1) t₀)
    (by rw [hk]; exact upChain_free₀.mpr ⟨hq₀, fun π he =>
      absurd (LocalisedStellar.siteRay_inj he).1 (by decide)⟩)
  rw [LocalisedStellar.subst_siteRay] at hjq
  refine ⟨π₀, t₀, δ.solutionAt u l.v₀, y, μ, ⟨p₀, hp₀⟩, ⟨q₀, hq₀⟩, ⟨jp, jq, ?_, hjq, ?_⟩, hμ₀, hμy⟩
  · rw [hjp]
    exact congrArg _ hpair
  · intro i hip hiq
    rcases l.outputStar_rays (projSorted hinh j hA hB hf hne) O K hinh hsat u i with
      ⟨p, x, hx, he, hpl⟩ | ⟨p, x, hx, he⟩
    · rw [hk] at hx
      obtain ⟨hx, hnot⟩ := upChain_free₀.mp hx
      rcases arrow_rays hA hf hx with ⟨π, rfl, -⟩ | ⟨t, rfl, -⟩ | hp
      · exact absurd rfl (hnot π)
      · rw [LocalisedStellar.subst_siteRay] at he
        exact absurd (hsh.uniq he hjq) hiq
      · rw [he]
        exact hpl hp
    · obtain ⟨-, rfl⟩ := upChain_freeHub.mp hx
      rw [LocalisedStellar.subst_siteRay, subst_pairTerm] at he
      exact absurd (hsh.uniq he hjp) hip

/-- **Every execution of `f ∘ π_j` has the projection's per-key normal form** (support; ledger
S0.exec; the review of #493, §3), for every representative and principal solution that
`IsExecution` admits: each star has the normal form of a star of `f`, and every star of `f` has a
star of the execution in its normal form. -/
theorem projCut_execution_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (j : Bool) (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {G : RawConstellation signature}
    (hG : WiredCutExecution (.negAtom a) (6, []) (0, []) (projHub j) f G) :
    (∀ o, ∃ k, ProjStarNF f j k (G.starAt o)) ∧ ∀ k, Occurs f k → ∃ o, ProjStarNF f j k (G.starAt o) := by
  let P : Nat → RawStar signature → Prop := fun k s => ∃ k', k = 2 * k' + 1 ∧ ProjStarNF f j k' s
  obtain ⟨key, -, hP, hon⟩ := (projChain j hA hf hne).execution_keys hG P
    (fun δ l u hδ => by
      obtain ⟨k', hk, -⟩ := upCut_slot_zero (δ.map.vertexDefined l.v₀) l.slot₀
      exact ⟨k', hk, proj_outputStar_nf O K hinh j hA hB hf hne hδ.2 l u hk⟩)
    (fun k s s' hv ⟨k', hk, h⟩ => ⟨k', hk, h.of_variant hv⟩)
  refine ⟨fun o => ?_, fun k hk => ?_⟩
  · obtain ⟨-, -, k', -, h⟩ := hP o
    exact ⟨k', h⟩
  · obtain ⟨o, ho⟩ := hon (2 * k + 1) (upCut_isSome_arrow hk) (upSlot_arrow (by omega))
      (proj_chainSolves j hA hf hne hk)
    obtain ⟨-, -, k', hk', h⟩ := hP o
    rw [ho] at hk'
    obtain rfl : k = k' := by omega
    exact ⟨o, h⟩

end Projections

/-! ## `f × f`: the per-key normal form of every joint refinement (the joint unifier) -/

/-- **The guards of the two projections' stars meet, their scopes kept apart** (support; ledger
S1.syntax): from the projections' normal forms, `z ↦ 2z` on the first star's renamed variables and
`z ↦ 2z + 1` on the second's make `pair(πθ₁, y₁)` and `pair(y₂, π'θ₂)` one term, the free factors
taking the other guard. -/
theorem projGuards_meet {π π' : Term signature} {θ₁ θ₂ μ₁ μ₂ : Nat → Term signature}
    {y₁ y₂ : Nat} (hμ₁ : ∀ z, Term.subst μ₁ (θ₁ z) = .var (z + 1)) (hy₁ : μ₁ y₁ = .var 0)
    (hμ₂ : ∀ z, Term.subst μ₂ (θ₂ z) = .var (z + 1)) (hy₂ : μ₂ y₂ = .var 0) :
    ∃ α₁ α₂ : Nat → Term signature,
      Term.subst α₁ (projPair false (Term.subst θ₁ π) (.var y₁)) =
        Term.subst α₂ (projPair true (Term.subst θ₂ π') (.var y₂)) ∧
      (∀ z, Term.subst α₁ (θ₁ z) = .var (2 * z)) ∧ ∀ z, Term.subst α₂ (θ₂ z) = .var (2 * z + 1) := by
  let ev : Nat → Term signature := fun z => .var (2 * z)
  let od : Nat → Term signature := fun z => .var (2 * z + 1)
  let κ₀ : Nat → Term signature := fun n => if n = 0 then Term.subst od π' else .var (2 * (n - 1))
  let κ₁ : Nat → Term signature := fun n => if n = 0 then Term.subst ev π else .var (2 * (n - 1) + 1)
  have h₁ : ∀ z, Term.subst (fun v => Term.subst κ₀ (μ₁ v)) (θ₁ z) = .var (2 * z) := fun z => by
    rw [← SourceDualDescent.subst_subst, hμ₁]
    show (if z + 1 = 0 then Term.subst od π' else .var (2 * (z + 1 - 1))) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  have h₂ : ∀ z, Term.subst (fun v => Term.subst κ₁ (μ₂ v)) (θ₂ z) = .var (2 * z + 1) := fun z => by
    rw [← SourceDualDescent.subst_subst, hμ₂]
    show (if z + 1 = 0 then Term.subst ev π else .var (2 * (z + 1 - 1) + 1)) = _
    rw [ite_eq_right (by omega), Nat.add_sub_cancel]
  refine ⟨fun v => Term.subst κ₀ (μ₁ v), fun v => Term.subst κ₁ (μ₂ v), ?_, h₁, h₂⟩
  show Term.subst _ (pairTerm (Term.subst θ₁ π) (.var y₁)) =
    Term.subst _ (pairTerm (.var y₂) (Term.subst θ₂ π'))
  rw [subst_pairTerm, subst_pairTerm, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst,
    show (fun z => Term.subst (fun v => Term.subst κ₀ (μ₁ v)) (θ₁ z)) = ev from funext h₁,
    show (fun z => Term.subst (fun v => Term.subst κ₁ (μ₂ v)) (θ₂ z)) = od from funext h₂]
  show pairTerm (Term.subst ev π) (Term.subst κ₀ (μ₁ y₁)) =
    pairTerm (Term.subst κ₁ (μ₂ y₂)) (Term.subst od π')
  rw [hy₁, hy₂]
  rfl

/-- **The per-key normal form of a star of `f × f`** (support; ledger S0.exec; the review of #493,
§3: "the joint unifier (scopes renamed apart)"; TFb's R7): through the stars `k` and `l` of `f`, with
input payloads `π`, `π'` and output payloads `t`, `t'`, under renamings `θ₀` and `θ₁` of their
variables kept apart (one `μ` sends `θ₀ z` to `2z` and `θ₁ z` to `2z + 1`), the star has two rays,
the guard `+(5)(pair(πθ₀, π'θ₁))` and the output `−(3)(pair(tθ₀, t'θ₁))`: the pads are dropped. -/
def JointStarNF (f : RawConstellation signature) (k l : Nat) (s : RawStar signature) : Prop :=
  ∃ (π t π' t' : Term signature) (θ₀ θ₁ μ : Nat → Term signature),
    (∃ p, f.rayRef k p = some (LocalisedStellar.siteRay true (rootSite 0) π)) ∧
    (∃ q, f.rayRef k q = some (LocalisedStellar.siteRay false (rootSite 1) t)) ∧
    (∃ p, f.rayRef l p = some (LocalisedStellar.siteRay true (rootSite 0) π')) ∧
    (∃ q, f.rayRef l q = some (LocalisedStellar.siteRay false (rootSite 1) t')) ∧
    s.1 = 2 ∧
    IsArrowStar (rootSite 5) (rootSite 3) s (pairTerm (Term.subst θ₀ π) (Term.subst θ₁ π'))
      (pairTerm (Term.subst θ₀ t) (Term.subst θ₁ t')) ∧
    (∀ z, Term.subst μ (θ₀ z) = .var (2 * z)) ∧ ∀ z, Term.subst μ (θ₁ z) = .var (2 * z + 1)

/-- **A joint star of two projection stars has the joint normal form** (support; ledger S0.exec;
the review of #493, §3), for every principal unifier of their guards and every variant: the guards
`pair(πθ₁, y₁)` and `pair(y₂, π'θ₂)` meet (`projGuards_meet`), so the principal unifier, followed by
some `μ`, is that meeting point, which renames the two stars apart (`jointAt_principal`); the joint
guard is `pair(πθ₁, π'θ₂)` under the unifier, each component from its own scope. -/
theorem jointStar_nf {f : RawConstellation signature} {k l : Nat} {s s₁ s₂ : RawStar signature}
    {π₁ t₁ π₂ t₂ : Term signature} (ha₁ : IsArrowStar (rootSite 5) (rootSite 1) s₁ π₁ t₁)
    (ha₂ : IsArrowStar (rootSite 5) (rootSite 1) s₂ π₂ t₂) (h₁ : ProjStarNF f false k s₁)
    (h₂ : ProjStarNF f true l s₂) (u : ScopedEquation.PrincipalUnifier (guardEquation π₁ π₂))
    (hv : s.Variant (jointStar (rootSite 5) (rootSite 3) u t₁ t₂)) : JointStarNF f k l s := by
  obtain ⟨π, t, θ₁, y₁, μ₁, hp, hq, ha₁', hμ₁, hy₁⟩ := h₁
  obtain ⟨π', t', θ₂, y₂, μ₂, hp', hq', ha₂', hμ₂, hy₂⟩ := h₂
  obtain ⟨rfl, rfl⟩ := ha₁.unique ha₁'
  obtain ⟨rfl, rfl⟩ := ha₂.unique ha₂'
  obtain ⟨α₁, α₂, hα, hα₁, hα₂⟩ := projGuards_meet (π := π) (π' := π') hμ₁ hy₁ hμ₂ hy₂
  obtain ⟨μ, hm₁, hm₂⟩ := jointAt_principal u hα
  have hsolves : Term.subst (jointAt u 0) (pairTerm (Term.subst θ₁ π) (.var y₁)) =
      Term.subst (jointAt u 1) (pairTerm (.var y₂) (Term.subst θ₂ π')) := jointAt_solves u
  rw [subst_pairTerm, subst_pairTerm] at hsolves
  obtain ⟨-, e₂⟩ := pairTerm_inj hsolves
  let Θ₀ : Nat → Term signature := fun z => Term.subst (jointAt u 0) (θ₁ z)
  let Θ₁ : Nat → Term signature := fun z => Term.subst (jointAt u 1) (θ₂ z)
  have hguard : Term.subst (jointAt u 0) (projPair false (Term.subst θ₁ π) (.var y₁)) =
      pairTerm (Term.subst Θ₀ π) (Term.subst Θ₁ π') := by
    show Term.subst (jointAt u 0) (pairTerm (Term.subst θ₁ π) (.var y₁)) = _
    rw [subst_pairTerm, e₂, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst]
  have hjs : IsArrowStar (rootSite 5) (rootSite 3) (jointStar (rootSite 5) (rootSite 3) u
      (Term.subst θ₁ t) (Term.subst θ₂ t')) (pairTerm (Term.subst Θ₀ π) (Term.subst Θ₁ π'))
      (pairTerm (Term.subst Θ₀ t) (Term.subst Θ₁ t')) := by
    refine ⟨⟨0, show 0 < 2 by decide⟩, ⟨1, show 1 < 2 by decide⟩, ?_, ?_, fun i h0 h1 => ?_⟩
    · rw [jointStar_ray_zero, hguard]
    · rw [jointStar_ray_one, SourceDualDescent.subst_subst, SourceDualDescent.subst_subst]
    · rcases jointStar_ray_cases u (Term.subst θ₁ t) (Term.subst θ₂ t') i with ⟨h, -⟩ | ⟨h, -⟩
      · exact absurd (Fin.ext h) h0
      · exact absurd (Fin.ext h) h1
  obtain ⟨ν, hs⟩ := hjs.of_variant hv
  have hsize : s.1 = 2 := let ⟨e, _, _⟩ := hv; e.eq_of_fin
  have hm₀ : ∀ z, Term.subst μ (Θ₀ z) = .var (2 * z) := fun z => by
    rw [SourceDualDescent.subst_subst, ← hα₁ z]
    exact Term.subst_congr_hasVar _ _ fun w _ => (hm₁ w).symm
  have hm₁' : ∀ z, Term.subst μ (Θ₁ z) = .var (2 * z + 1) := fun z => by
    rw [SourceDualDescent.subst_subst, ← hα₂ z]
    exact Term.subst_congr_hasVar _ _ fun w _ => (hm₂ w).symm
  refine ⟨π, t, π', t', fun z => Term.rename ν.forward (Θ₀ z),
    fun z => Term.rename ν.forward (Θ₁ z), fun w => μ (ν.backward w), hp, hq, hp', hq', hsize, ?_,
    fun z => subst_inv_rename ν hm₀ z, fun z => subst_inv_rename ν hm₁' z⟩
  rw [rename_pairTerm, rename_pairTerm, SourceDualDescent.rename_subst,
    SourceDualDescent.rename_subst, SourceDualDescent.rename_subst,
    SourceDualDescent.rename_subst] at hs
  exact hs

section ProdTwiceNF

variable {κ : Nat → Option (CaseSort S.Base)} {a b : Nat} {A B : CaseSort S.Base}
  {f : RawConstellation signature}

/-- **The joint normal form names its two stars** (support; ledger S0.H3c): the guard instantiates
both stars' guards, componentwise, and the guards of distinct stars of `f` do not unify. -/
theorem JointStarNF.key_unique (hA : κ a = some A) (hf : RcShaped κ (arrowPlacement a b) f)
    {k l k' l' : Nat} {s : RawStar signature} (h : JointStarNF f k l s)
    (h' : JointStarNF f k' l' s) : k = k' ∧ l = l' := by
  obtain ⟨π, t, π', t', θ₀, θ₁, -, ⟨p, hp⟩, -, ⟨p', hp'⟩, -, -, ha, -⟩ := h
  obtain ⟨ρ, τ, ρ', τ', η₀, η₁, -, ⟨r, hr⟩, -, ⟨r', hr'⟩, -, -, ha', -⟩ := h'
  obtain ⟨e, -⟩ := ha.unique ha'
  obtain ⟨e₁, e₂⟩ := pairTerm_inj e
  exact ⟨Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp hr ⟨θ₀, η₀, e₁⟩,
    Decidable.byContradiction fun hne => arrow_guards_apart hA hf hne hp' hr' ⟨θ₁, η₁, e₂⟩⟩

/-- **Every `f × f` has the joint per-key normal form** (support; ledger S0.exec; the review of
#493, §2 and §3: "matching pairs are all ordered pairs of source keys"): for every execution of
`f ∘ π₁` and of `f ∘ π₂` and every joint refinement of the two, whatever its principal unifiers and
variants, each star has the joint normal form of two stars of `f`, and every ordered pair of stars
of `f` has a star of `f × f` in its normal form. -/
theorem prodTwice_nf (O : SortOracle S) (K : SortCode S) (hinh : ∀ τ, SortInhabited S τ)
    (hA : κ a = some A) (hB : κ b = some B) (hf : RcShaped κ (arrowPlacement a b) f)
    (hne : ∃ k, Occurs f k) {F : RawConstellation signature}
    (hF : ProdTwice (.negAtom a) (rootSite 5) (6, []) (0, []) (rootSite 1) (rootSite 3) f F) :
    (∀ c, ∃ k l, JointStarNF f k l (F.starAt c)) ∧
      ∀ k l, Occurs f k → Occurs f l → ∃ c, JointStarNF f k l (F.starAt c) := by
  obtain ⟨G₁, G₂, hG₁, hG₂, h₁, h₂, key, -, hcov, hstar⟩ := hF
  have n₁ := projCut_execution_nf O K hinh false hA hB hf hne hG₁
  have n₂ := projCut_execution_nf O K hinh true hA hB hf hne hG₂
  refine ⟨fun c => ?_, fun k l hk hl => ?_⟩
  · obtain ⟨π₁, t₁, π₂, t₂, ha₁, ha₂, u, hv⟩ := hstar c
    obtain ⟨k, hk⟩ := n₁.1 (key c).1
    obtain ⟨l, hl⟩ := n₂.1 (key c).2
    exact ⟨k, l, jointStar_nf ha₁ ha₂ hk hl u hv⟩
  · obtain ⟨o₁, ho₁⟩ := n₁.2 k hk
    obtain ⟨o₂, ho₂⟩ := n₂.2 l hl
    obtain ⟨π₁, t₁, ha₁⟩ := h₁ o₁
    obtain ⟨π₂, t₂, ha₂⟩ := h₂ o₂
    have hunif : LocalisedStellar.Unifiable π₁ π₂ := by
      obtain ⟨π, t, θ₁, y₁, μ₁, -, -, ha₁', hμ₁, hy₁⟩ := ho₁
      obtain ⟨π', t', θ₂, y₂, μ₂, -, -, ha₂', hμ₂, hy₂⟩ := ho₂
      obtain ⟨rfl, -⟩ := ha₁.unique ha₁'
      obtain ⟨rfl, -⟩ := ha₂.unique ha₂'
      obtain ⟨α₁, α₂, hα, -, -⟩ := projGuards_meet (π := π) (π' := π') hμ₁ hy₁ hμ₂ hy₂
      exact ⟨α₁, α₂, hα⟩
    obtain ⟨c, hc⟩ := hcov o₁ o₂ π₁ t₁ π₂ t₂ ha₁ ha₂ hunif
    obtain ⟨π₁', t₁', π₂', t₂', ha₁', ha₂', u, hv⟩ := hstar c
    rw [hc] at ha₁' ha₂'
    exact ⟨c, jointStar_nf ha₁' ha₂' ho₁ ho₂ u hv⟩

end ProdTwiceNF

end TranscendentalSyntax.MLL.CaseTyped
