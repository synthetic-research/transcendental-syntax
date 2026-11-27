## 0. Answers in brief

All of this is on local commits of branch `research/c3-r00-products` (worktree `/root/research-worktrees/transcendental-syntax/c3-r00-products`). Nothing is pushed, so nothing is on GitHub. Everything is under `Probe/`, which is never merged into main.

1. **Lemma S is proved, in K's form and in F's general form.** [Lean research: `lemmaS`, `placed_literal_star_holds_other`, `placed_input_exists`, `placed_negPar_input_unique`]
   - Two parts are stronger than stated by hand:
     - "every star holds an input leaf" needs only the outputs to be negative ⅋-products: the input formula may be any formula, and the arrow any member;
     - F's general form holds for every member, admissible or not.
2. **Fox's theorem in C is proved in full: P0–P4, both halves, ⅋ on arrows, its functoriality, and the pairing as (f⅋g)∘δ_Γ.**
   - It is proved once for any right-sided ∗-polycategory with units (main's `RightStarPolycategoryUnits`) that has a cotensor.
   - It is then instantiated for R00 (`fox_R00`). For that I proved the cotensor at the level of classes, which main did not have: composing with main's `cotensorClass` is a bijection, derived from `tensorArrow_isCotensor`.
   - The halves are separate theorems:
     - `fox_eps` (C_ε) uses only (M2);
     - `fox_delta` (C_δ) uses only (M1).
3. **Theorem T is proved in R00.** No full subcategory of C closed under ⅋ has a terminal object (`noTerminal_R00`). The key fact is π₁ ≠ π₂ on T⅋T for every object T (`proj_ne_R00`).
4. **K3 is done at the term level only; the model level is not formalised.**
   - Proved: M(i,i′) in the form of Lemma M, composition by substitution, the easy inclusion of Lemma M, and Fam_×(M) with its category laws and concatenation as a product.
   - Not proved: the model-level bijection C_neg ≃ Fam_×(M). It also needs N9 (the comonoid on each literal), which is not in Lean. The remainder (§3) lists the exact statements.
5. **No hand statement turned out to be false.** The strengthenings in item 1 are the only differences of content.
6. Every headline theorem's `#print axioms` lies within {propext, Classical.choice, Quot.sound}. No `sorry`, `admit`, `axiom` or `native_decide` occurs.
7. **Caveat:** Fox and Theorem T in R00 quantify over all objects of R00's C. Without N9 in Lean, it is not shown in Lean that C has an object.

## 1. Results

Notation:
- `cut⟦A; Δ₁; Δ₂; Ψ⟧ g f` is the file-local notation for `S.comp A (Ψ₁ := []) (Ψ₂ := Ψ) (Δ₁ := Δ₁) (Δ₂ := Δ₂) g f`.
- Every axiom set below is exactly as printed by `Probe/R00Axioms.lean`.

**Lemma S** (`Probe/R00LemmaS.lean`, namespace `TranscendentalSyntax.MLL.LocalisedStellar.ProbeR00`). `IsNegPar` means a ⅋ of negative literals, any bracketing.
```lean
theorem lemmaS (hN : IsNegPar N) (hΘN : ∀ c ∈ Θ, IsNegPar c.1)
    (h : IsAdmissibleArrow ((N.dual, a) :: Θ) Φ) :
    (∀ k, (Φ k).isSome → ∃ x, formulaSites N.dual a x ∧
        HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k x ∧
        ∀ y, formulaSites N.dual a y → HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k y → y = x) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ →
        ∃ k, HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k ℓ ∧
          ∀ k', HoldsSite Φ (placedSign ((N.dual, a) :: Θ)) k' ℓ → k' = k) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ → ∀ {k p k' p' : Nat} {t t' : Term signature},
        Φ.rayRef k p = some (siteRay (placedSign ((N.dual, a) :: Θ) ℓ) ℓ t) →
        Φ.rayRef k' p' = some (siteRay (placedSign ((N.dual, a) :: Θ) ℓ) ℓ t') → (k, p) = (k', p')) ∧
      (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ → ¬ HasSiteRay Φ (!placedSign ((N.dual, a) :: Θ) ℓ) ℓ) ∧
      (∀ {M B : Nat}, Φ.SupportBelow M →
        (∀ ℓ, placedSites ((N.dual, a) :: Θ) ℓ → ℓ.key < B) → starCount M Φ = leafCount N)
```
- The parts are: one input leaf per star; each leaf held by exactly one star; one member-sign ray per leaf and none of the other sign; and as many stars as N has leaves. φ(q) is the input leaf of the star holding q.
- Ingredients:
  - main's `placed_starPartition_orth`;
  - two new partition facts: `Tree.not_double`, built from main's `forest_mono` and `not_forest_of_leafless`, and `Connected.closed`;
  - main's `admissible_starCount`.
- `placed_literal_star_holds_other (hC : C.IsAtomic = true) (hΘ : PlacedApart ((C, w) :: Θ)) (hne : Θ ≠ []) (h : placed ((C, w) :: Θ) Φ) (hk : HoldsSite Φ (placedSign ((C, w) :: Θ)) k (.address w)) : ∃ ℓ, placedSites Θ ℓ ∧ HoldsSite Φ (placedSign ((C, w) :: Θ)) k ℓ`. This is F's general form, for members.
- `placed_input_exists {C} (hΘN : ∀ c ∈ Θ, IsNegPar c.1) (hΘ : PlacedApart ((C, a) :: Θ)) (h : placed ((C, a) :: Θ) Φ) (hk : (Φ k).isSome) : ∃ x, formulaSites C a x ∧ HoldsSite Φ (placedSign ((C, a) :: Θ)) k x`.
- `placed_negPar_input_unique`: two input leaves held by one star are equal.
- Axioms: all four depend on [propext, Classical.choice, Quot.sound].

**The category C** (`Probe/R00Fox.lean`). It is defined over any `S : StarPoly α`, which bundles main's records with their data.
- `IsComonoid S A δ ε` has four fields:
  - `counit_left : cut⟦A; [A•]; [A]; []⟧ ε δ = idt A`;
  - `counit_right : cut⟦A; [A•, A]; []; []⟧ ε δ = idt A`;
  - `coassoc : act (ListIso.swap [A•] [A] [A, A] []) (cut⟦A; [A•]; [A]; [A, A]⟧ δ δ) = cut⟦A; [A•, A]; []; [A, A]⟧ δ δ`;
  - `cocomm : act (ListIso.swap [A•] [A] [A] []) δ = δ`.
- `CObj S` bundles a carrier, δ, ε and these laws.
- `PresDelta X Y f` is (M1), `δ_Y ∘ f = f ∘₂ (f ∘₁ δ_X)`; `PresEps X Y f` is (M2), `ε_Y ∘ f = ε_X`; `IsCMor` is both.
- Closure: `PresDelta.ucomp`, `PresEps.ucomp`, `presDelta_idt`, `presEps_idt`, `StarPoly.ucomp_assoc`. Axioms: [propext, Quot.sound].
- `medial (lγ : IsComonoid S γ dγ eγ) : S.act (ListIso.swap [𝐆, γ] [γ] [γ] [γ]) 𝚫₄ = 𝚫₄`, with 𝚫₄ = (δ⅋δ)∘δ. Axioms: [propext, Quot.sound].

**Fox's theorem** (`Probe/R00Fox.lean`). It holds for any `T : Cotensor S`: a `par`, an arrow `cot A B : Hom [(A⅋B)•, A, B]`, and composition with it injective and surjective on `Hom (Λ ++ [A⅋B]) → Hom (Λ ++ [] ++ [] ++ [A, B])` for every Λ.
```lean
theorem fox (X Y : CObj S) :
    IsCMor (T.parObj X Y) X (T.proj₁ X Y) ∧ IsCMor (T.parObj X Y) Y (T.proj₂ X Y) ∧
      ∀ (Γ : CObj S) (f : S.Hom [S.dual Γ.carrier, X.carrier])
        (g : S.Hom [S.dual Γ.carrier, Y.carrier]), IsCMor Γ X f → IsCMor Γ Y g →
          IsCMor Γ (T.parObj X Y) (T.pair Γ f g) ∧ S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f ∧
            S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g ∧
            ∀ h, IsCMor Γ (T.parObj X Y) h → S.ucomp (T.proj₁ X Y) h = f →
              S.ucomp (T.proj₂ X Y) h = g → h = T.pair Γ f g
```
- **C_ε half:** `fox_eps (Γ) (f) (g) (hf : PresEps Γ X f) (hg : PresEps Γ Y g) : PresEps Γ (T.parObj X Y) (T.pair Γ f g) ∧ S.ucomp (T.proj₁ X Y) (T.pair Γ f g) = f ∧ S.ucomp (T.proj₂ X Y) (T.pair Γ f g) = g`.
  - The first projection law, `proj₁_pair`, uses only `hg`; the second, `proj₂_pair`, uses only `hf`.
- **C_δ half:** `fox_delta (Γ) {h h'} (hh : PresDelta Γ (T.parObj X Y) h) (hh' : PresDelta Γ (T.parObj X Y) h') (e₁ : S.ucomp (T.proj₁ X Y) h = S.ucomp (T.proj₁ X Y) h') (e₂ : …proj₂…) : h = h'`.
  - The core, `pair_proj`, takes (M1) as a raw equation.
- **The data:**
  - π₁ = ε_B ∘_B ∂ and π₂ = ε_A ∘_A ∂;
  - ε_P = ε_B ∘ π₂;
  - δ_P is the arrow whose two unpackings by ∂ are δ_A ⅋ δ_B shuffled (`unpack_parDelta`);
  - `parObj` (P0) assembles `parDelta_counit_left`, `parDelta_counit_right`, `parDelta_coassoc` and `parDelta_cocomm`.
- **⅋ on arrows:**
  - `parArrow f g` is defined by `∂_{C,D} ∘ (f⅋g) = g ∘_B (f ∘_A ∂_{A,B})` (`unpack_parArrow`);
  - `parArrow_idt : T.parArrow (S.idt A) (S.idt B) = S.idt (T.par A B)`;
  - `parArrow_ucomp : S.ucomp (T.parArrow f' g') (T.parArrow f g) = T.parArrow (S.ucomp f' f) (S.ucomp g' g)`.
- **The pairing:** `pair_eq_parArrow : T.pair Γ f g = S.ucomp (T.parArrow f g) (T.pack [S.dual Γ.carrier] Γ.δ)`.
- Axioms: all of the above depend on [propext, Classical.choice, Quot.sound].

**Fox in R00** (`Probe/R00FoxModel.lean`).
- `admStar hMGU : StarPoly Formula` packages main's `Hom`, `homAct`, `homComp`, `homIdent` and `admissibleArrows_rightStarUnits hMGU`.
- `admCotensor hMGU : Cotensor (admStar hMGU)` has `par := Formula.par` and `cot := cotensorClass hMGU`.
- Its two laws are `cotensor_inj` and `cotensor_surj`. Their proofs:
  - the named root cotensor is `tensorArrow` at the composite's addresses (`named_rootCotensor`);
  - `repComp_cotensor` uses `comp_comm`;
  - `tensorArrow_isCotensor` gives the bijection there;
  - naming is undone by `exists_unname` and `unname`.
- `fox_R00 (X Y : CObj (admStar hMGU))` is `fox` for `admCotensor hMGU`, spelled out.
- Axioms: `admCotensor` and `fox_R00` depend on [propext, Classical.choice, Quot.sound].

**Theorem T.**
- Abstractly (`Probe/R00Fox.lean`):
```lean
theorem no_terminal (O : CObj S → Prop) (hO : ∀ X Y, O X → O Y → O (T.parObj X Y))
    (hne : ∀ X : CObj S, O X → T.proj₁ X X ≠ T.proj₂ X X) : ¬ ∃ T₀, IsTerminalIn O T₀
```
  Here `IsTerminalIn O T₀ := O T₀ ∧ ∀ Z, O Z → ∃ f, IsCMor Z T₀ f ∧ ∀ f', IsCMor Z T₀ f' → f' = f`.
- In R00 (`Probe/R00NoTerminal.lean`):
  - `proj_ne_R00 (Tc : CObj (admStar hMGU)) : (admCotensor hMGU).proj₁ Tc Tc ≠ (admCotensor hMGU).proj₂ Tc Tc`;
  - `noTerminal_R00 (O) (hO : ∀ X Y, O X → O Y → O ((admCotensor hMGU).parObj X Y)) : ¬ ∃ T₀, Cotensor.IsTerminalIn O T₀`.
- How `proj_ne_R00` is proved:
  - In π₁ the first copy's η-wires are a bystander (`wiredCut_bystander`), so a star joins a leaf of the first copy of T^⊥ to the output leaf.
  - In π₂ the second copy's wires hold the output leaves. Admissibility plus at most one ray per site rules out such a star.
  - Star partitions survive `PlainSiteEquivalent` (`starPartition_plainSite`, new).
- Axioms: all three depend on [propext, Classical.choice, Quot.sound].

**K3, term level** (`Probe/R00TypedTerms.lean`).
- Definitions:
  - `IsUnary t := PlainTerm t ∧ ∀ v, t.HasVar v → v = 0`;
  - `InM i i' t := (i = i' ∧ t = X) ∨ ∃ b, IsUnary b ∧ t = dot (indexTerm i') b`;
  - `substX t' t := Term.subst (fun _ => t) t'`.
- Composition and identities:
  - `inM_substX (h : InM i i' t) (h' : InM i' i'' t') : InM i i'' (substX t' t)`;
  - `inM_X`, `substX_X`, `X_substX`, `substX_assoc`.
- `unifiable_of_inM (h : InM i i' t) (hu : Unifiable u (dot (indexTerm i) X)) : Unifiable (substX t u) (dot (indexTerm i') X)` is the ⊇ inclusion of Lemma M.
- `structure FamHom (δs γs : List Nat)` has fields `φ : Fin γs.length → Fin δs.length`, `t`, and `typed : ∀ k, InM δs[φ k] γs[k] (t k)`.
  - `comp g f` sends output l to input `f.φ (g.φ l)` with term `substX (g.t l) (f.t (g.φ l))`; `id` is k ↦ (k, X).
  - Laws: `FamHom.id_comp`, `comp_id`, `comp_assoc`.
  - Product: `fst`, `snd`, `pair`, `fst_pair`, `snd_pair`, `pair_fst_snd`.
- Axioms: `unifiable_of_inM` depends on [Quot.sound]; the rest depend on [propext, Classical.choice, Quot.sound].

## 2. Divergences
- **Lemma S existence half** (`placed_input_exists`): any input formula and any member, not only admissible arrows between negative ⅋-products. This is stronger; K's statement follows.
- **F's general form:** stated for every member of `(C, w), Θ` with C a literal and Θ nonempty, so for every member of ⊢ X, A, not only admissible ones.
- **"Every other ray is plain"** (Lemma S): not restated as a conjunct. It is membership's `Located` condition.
- **Coassociativity** is stated as `act rot (δ∘₁δ) = δ∘₂δ`. Shulman's composition appends outputs, so δ∘₁δ lists them as (a₂, a₁₁, a₁₂); this is K's law read on the three outputs in order.
- **Fox is proved abstractly and then instantiated.** K argues in 𝐀 directly. The abstract theorem's only model inputs are main's ∗-polycategory laws and the class-level cotensor, which I added.
- **K's "in 𝐀, f⅋g is f ⊎ g relocated"** is not formalised; ⅋ on arrows is the abstract `parArrow`.
- **K3 is term level only.** Fam_×(M)'s objects are all lists, including the empty one; K3 restricts to nonempty families on the C side.
- **No hand statement was found false or with a gap.**

## 3. Remainder (not formalised)
1. **N9 in Lean.** For each i, a `CObj (admStar hMGU)` with carrier `.negAtom i`, δ = [+in(x), −a(x), −b(x)] and ε = [+e(u)].
   - Needs: both are admissible members, and the four laws hold as computed wired cuts.
   - δ and ε have variable payloads, so main's `wiredCut_fusedBlocks` should apply.
2. **Unary K3.** `C(Y_i, Y_i′)` corresponds to `{t | InM i i' t}`, with h_t = class of [+p(x), −q(t)].
   - (⇐): membership (gluing, as in main's `typed_realised`); (M2) from ε∘h_t = ε; (M1) from δ∘h_t = h_t∘₂(h_t∘₁δ).
   - (⇒): by Lemma S h is one star. (M2) forces a variable input and no pads; (M1) forces vars(t) ⊆ {x}; membership forces InM.
3. **Lemma M, ⊆.** `IsUnary t → (∀ u, PlainTerm u → Unifiable u (dot (indexTerm i) X) → Unifiable (substX t u) (dot (indexTerm i') X)) → InM i i' t`. The proof uses ground instances i·g and `indexTerm_injective`.
4. **K3 proper.** Let N(δs) be `parObj` iterated over literal objects Y_{δ_j}. Then there is `F : FamHom δs γs → (admStar hMGU).Hom [Formula.dual N(δs).carrier, N(γs).carrier]` with:
   - every `F h` a comonoid morphism;
   - F a bijection onto `{g | IsCMor (N δs) (N γs) g}`;
   - `F (FamHom.id δs) = idt`;
   - `F (FamHom.comp g f) = ucomp (F g) (F f)`;
   - `F (φ, t)` the class of ⊎_j [+p_j(x), −q_k(t_k) : φ(k) = j].

   Route: Fox, matched with `FamHom.pair_fst_snd`, plus the decomposition C(N(δs), Y_γ) ≅ Σ_j C(Y_{δ_j}, Y_γ) via projections, which is concrete (Lemma S and ε∘h).
5. **Faithfulness:** distinct (φ, t) give distinct classes, and ~ps = ~E on C.
6. **K §6:** closure of comonoid morphisms under `parArrow`, and the concrete form f ⊎ g of `parArrow` in R00.

## 4. Supporting definitions added
- `IsNegPar` (negative ⅋-product).
- `Tree.not_double` and `Connected.closed` (partition facts).
- `StarPoly` (bundled records) with `idt` and `ucomp`; the `law` tactic macros and `cut⟦…⟧` notation; `act_eq_self`, `act_ofEq`, `comp_act`, `act_comp`.
- `IsComonoid`, `CObj`, `PresDelta`, `PresEps`, `IsCMor`.
- `Cotensor` with `pack`, `comp_mid₁…₄` and `mid*_inj`; `proj₁`, `proj₂`, `parEps`, `parDeltaRaw`, `parDelta`, `pairRaw`, `pair`, `parObj`, `parArrow`, `IsTerminalIn`; `four` and `medial`.
- `admStar`, `admCotensor`, `named_rootCotensor`, `named_swapCotensor`.
- `starPartition_forgetSite`, `starPartition_plainSite`, `pairEnds_getElem?`, `etaWires_star`.
- `IsUnary`, `substX`, `InM`, `FamHom`.

## 5. Branch state
- **Commits** on `research/c3-r00-products` from main c00059e, local only:
  - 7d0e1e0 Lemma S, and the Probe library added to lakefile.toml (+5 lines, topic "R00 comonoid morphisms and products (review 29)");
  - 8f336de C and P3;
  - eec591a P4;
  - b0b83c7 P1;
  - c20d1f6 P0 counits and cocommutativity, P2-ε;
  - 53965a8 coassociativity;
  - 0b1f7b7 parObj, the two halves, abstract T;
  - fe6d27e P2-δ, full Fox, ⅋ on arrows;
  - 14b68f4 cotensor bridge, fox_R00;
  - 06e3643 Theorem T in R00;
  - fbd0dd4 K3 term level, axioms probe.
- **Final build:** `lake build TranscendentalSyntax Calibration Experiments Probe` succeeded, 588 jobs. Remaining warnings: deprecated `if_pos`, `if_neg`, `dif_neg`, and one unused variable.
- **File sizes** (lines / bytes):
  - `Probe/R00LemmaS.lean` 403 / 21315;
  - `Probe/R00Fox.lean` 2160 / 136591;
  - `Probe/R00FoxModel.lean` 252 / 15395;
  - `Probe/R00NoTerminal.lean` 303 / 16385;
  - `Probe/R00TypedTerms.lean` 259 / 11603;
  - `Probe/R00Axioms.lean` 57 / 1573.
- **Tooling note:** `lake env lean` does not apply the package option `autoImplicit = false`. One undeclared variable slipped past it and was caught by `lake build` before the commit.

## 6. Slips
1. One command contained a stray `python3 -I - </dev/null`, run from my worktree. It read an empty stdin, so no code ran, but it was a stdin run, not a script file (rule 10).
2. One shell heredoc wrote a placeholder file outside my worktree (rule 2). It is still there: /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/l2_patch1.txt (one line, "placeholder").
3. One draft of `Probe/R00FoxModel.lean` contained a placeholder `sorry`. I replaced it before the file was first compiled; it was never compiled and never committed.
4. Read-only commands outside my worktree, all starting with `cd <dir> || exit 1`:
   - `ls` and `wc` in the evidence worktree c3-judgment-evidence;
   - `tail`, `ls` and `head` in c3-linear-sector, to copy the M2.9 lakefile and header convention.

   I did not read L4's worktree.
5. A temporary `Probe/R00Scratch.lean` was created and deleted inside my worktree; it was never committed.
6. Read-only `gh api` calls fetched the #58 comments 7224838632, 7226312781, 7223562759 and 7225925637.
7. Nothing ran in /root/synthetic/transcendental-syntax. There were no pushes, no GitHub writes, no edits outside my worktree other than item 2, and no contact with other agents. `lake build` ran one at a time.