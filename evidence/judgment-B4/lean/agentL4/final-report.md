# Agent L4 report: Lemma U, Fam_×(M), F3.4 and F3.6–F3.8 (review 29, priorities 4 and 5)

## 0. Answers in brief
- **Where results live.** On the local branch `research/c3-free-term-lifts` (worktree /root/research-worktrees/transcendental-syntax/c3-free-term-lifts), at commit 34de672. It is not pushed, as the brief says. There are four files under `Probe/`, each headed "Never merged into main".
- **Proofs and build.** No `sorry`, no `admit`, no new `axiom`, no `native_decide`. Every headline theorem's `#print axioms` lies within {propext, Classical.choice, Quot.sound}. The final build of the whole branch succeeded: 586 jobs.
- **Lemma U** [Lean research]: proved for `SourceStellar.Term σ`, for every signature σ, in `Probe/FreeTermLifts.lean`. That file imports only `TranscendentalSyntax.Syntax`.
  - (a) is proved through positions, as in the record's proof, together with its converse.
  - (b) is proved in both halves, and as the bijection {lifts} ≅ (solvable ? 1 : 0) × (assignments of the unused variables).
  - (c) naturality under precomposition is proved.
  - In an abstract form, (U1)–(U4) are explicit hypotheses: they are the fields of the structure `TuplePresentation`.
- **Fam_×(M)** [Lean research]: a plain, self-contained definition.
  - M and (M-a), (M-b), (M-c) are proved. (M-c) is Lemma U(a).
  - The category laws, the product `⅋`, and pullbacks as universal cones are defined and proved.
- **F3.4** [Lean research]: proved in Fam_×(M), in C⁺ and in every slice. Agent E's concrete form, Theorem S, is proved too: carrable ⟺ φ injective and every tᵢ = x.
- **F3.6** [Lean research]: proved, and generalised. (indexTerm i)·x : Y_e → Y_i is carrable in Fam_×(M)⁰ for all sorts i and e; r·x is the case i = 0. It is not carrable in Fam_×(M), and its family is not constant.
- **F3.7** [Lean research]: proved in Fam_×(M), C⁺ and Fam_×(M)⁰, in a stronger form: along F's σ, no cone is even a weak pullback.
- **F3.8** [Lean research]: proved via the sections of a carrable p. The sections of σ are none, or in bijection with Hom(Δ, B), naturally in Δ, where B is the family of p's unused components.
- **Every hand statement checked is true.** Three precise findings (details in §2):
  - **(i) Fam_×(M) is not literally an instance of Lemma U's hypotheses.** For the natural encoding of arrows by term tuples, (U2) holds but (U3) fails, because a ground component remembers its component [Lean research: `encode_comp`, `encode_not_injective`].
    - The failure also affects the sections u, which F3.7 does not exclude.
    - So the record's reduction "on carrable maps the lemma gives Theorem R and F3.8" has a gap. The conclusion still holds, with Hom(Δ, B) in place of "terms over Δ"; it is proved directly.
  - **(ii) F3.6's last case cites (M-b), which is not enough.** It needs agent E's Lemma 1(a), that sorts are disjoint, and Lemma 1(d), that no subterm of an index term lies in M. The result holds.
  - **(iii) F3.8's C(Δ, B) for an empty B** must be read as the one-point hom-set into the empty family. C⁰ has no such object.
- **Optional Theorem P** (agent E): not formalised. It needs a unification theory; see §3.

## 1. Results
Files are under /root/research-worktrees/transcendental-syntax/c3-free-term-lifts/Probe/. "Axioms" is the `#print axioms` output; "all three" means [propext, Classical.choice, Quot.sound].

### 1.1 Lemma U (`Probe/FreeTermLifts.lean`, namespace `TranscendentalSyntax.SourceStellar.FreeTermLifts`, any `σ : Signature`)
**How (U1)–(U4) appear** (the file header gives the reading of each).
- (U1) The typing is `A : Nat → Term σ → Prop`, and the allowed substitutions are the box `Typed A u := ∀ y, A y (u y)`.
- (U2) Composition is substitution: `comp p u := fun k => (p k).subst u`.
- (U3) The terms are the free inductive `Term σ`, compared with `=`.
- (U4) An arrow is one tuple `p : K → Term σ`, and a lift is one substitution `u : Nat → Term σ`.
- The lifts are `Lifts A p s := {u : Nat → Term σ // Typed A u ∧ comp p u = s}`.

**Lemma U(a)** [Lean research: `eq_of_subst_eq`]. Axioms: none.
```lean
theorem eq_of_subst_eq {x : Nat} {t : Term σ} {θ θ' : Nat → Term σ} (hx : HasVar x t)
    (h : t.subst θ = t.subst θ') : θ x = θ' x
```
- Proof route: the position lemma `subtermAt_subst`. If `subtermAt t π = some s`, then `subtermAt (t.subst θ) π = some (s.subst θ)`.
- Variant `subterm_subst_of_hasVar`, axioms none:
  ```lean
  theorem subterm_subst_of_hasVar (θ : Nat → Term σ) {x : Nat} {t : Term σ} (h : HasVar x t) :
      Subterm (θ x) (t.subst θ)
  ```
- Iff form `subst_eq_subst_iff`, axioms [Quot.sound]:
  ```lean
  theorem subst_eq_subst_iff {t : Term σ} {θ θ' : Nat → Term σ} :
      t.subst θ = t.subst θ' ↔ ∀ x, HasVar x t → θ x = θ' x
  ```

**Lemma U(b)** [Lean research].
- `agree_of_lifts`, axioms none:
  ```lean
  theorem agree_of_lifts {p s : K → Term σ} {u u' : Nat → Term σ} (hu : comp p u = s)
      (hu' : comp p u' = s) {y : Nat} (hy : Used p y) : u y = u' y
  ```
- `comp_eq_of_agree`, axioms [Quot.sound]; `comp_eq_iff_agree` combines the two halves, axioms [Quot.sound]:
  ```lean
  theorem comp_eq_of_agree {p s : K → Term σ} {u u' : Nat → Term σ} (hu : comp p u = s)
      (h : ∀ y, Used p y → u y = u' y) : comp p u' = s
  ```
- The bijection: `liftsBijection` is a noncomputable def; `lemmaU` states it. Both have axioms "all three".
  ```lean
  noncomputable def liftsBijection (A : Nat → Term σ → Prop) (p s : K → Term σ) :
      Bijection (Lifts A p s) (PLift (Solvable A p s) × UnusedAssignment A p)
  theorem lemmaU (A : Nat → Term σ → Prop) (p s : K → Term σ) :
      Nonempty (Bijection (Lifts A p s) (PLift (Solvable A p s) × UnusedAssignment A p)) ∧
        ((liftsBijection A p s).toFun = fun u => (⟨⟨u.1, u.2⟩⟩, restrict u))
  ```
  - `UnusedAssignment A p := (y : {y : Nat // ¬ Used p y}) → {v : Term σ // A y.1 v}`.
  - `PLift (Solvable A p s)` has one element when s has a lift, and none otherwise.

**Lemma U(c)** [Lean research: `restrict_precomp`, `Solvable.precomp`]. Axioms [Quot.sound] for both.
```lean
theorem restrict_precomp (hτ : ∀ y v, A y v → A' y (v.subst τ)) {p s : K → Term σ}
    (u : Lifts A p s) : restrict (u.precomp hτ) = (restrict u).precomp hτ
theorem Solvable.precomp (hτ : ∀ y v, A y v → A' y (v.subst τ)) {p s : K → Term σ}
    (h : Solvable A p s) : Solvable A' p (comp s τ)
```

**Abstract form** [Lean research: `TuplePresentation.lemmaU`]. Axioms: all three.
- `TuplePresentation σ K HomΔE HomEΓ HomΔΓ` has:
  - `comp`;
  - the tuple maps `tupleEΓ`, `tupleΔE`, `tupleΔΓ`, which are (U4);
  - `sort`;
  - the fields `U1 : ∀ θ, (∀ y, sort y (θ y)) ↔ ∃ u, tupleΔE u = θ`;
  - `U2 : ∀ p u, tupleΔΓ (comp p u) = FreeTermLifts.comp (tupleEΓ p) (tupleΔE u)`;
  - `U3_source` and `U3_target`, which say that the tuple maps are injective.
```lean
theorem lemmaU (p : HomEΓ) (s : HomΔΓ) :
    Nonempty (Bijection {u : HomΔE // P.comp p u = s}
      (PLift (∃ u, P.comp p u = s) × UnusedAssignment P.sort (P.tupleEΓ p)))
```
- `termTuples A K` shows that free term tuples satisfy (U1)–(U4). Axioms: none.

### 1.2 Fam_×(M) (`Probe/FamM.lean`, namespace `TranscendentalSyntax.MLL.ProbeFamM`)
**Names checked on main.**
- `signature`, `dot` (symbol 1) and `X = .var 0` are in `TranscendentalSyntax.ProofStructureVehicle`.
- l = `branchTerm .left` (symbol 2) and r = `branchTerm .right` (symbol 3); `indexTerm 0 = r`.
- g = `gTerm` (symbol 5, in `ProofStructureTests`). g is not used.
- `indexTerm` and `indexTerm_injective` are in `Experiments/LocalisedStellar/Core.lean`.

**Definitions.**
- `M i i' t := (i = i' ∧ t = X) ∨ ∃ b, OneVar b ∧ t = dot (indexTerm i') b`, with `OneVar b := PlainTerm b ∧ ∀ y, HasVar y b → y = 0`.
- Composition is `inst w t := t.subst fun _ => w`.

**The three facts.**
- (M-a) `M_two_constants`, axioms [propext, Quot.sound]:
  ```lean
  theorem M_two_constants (i i' : Nat) :
      M i i' (dot (indexTerm i') (branchTerm .left)) ∧
        M i i' (dot (indexTerm i') (dot (branchTerm .left) (branchTerm .left))) ∧
        dot (indexTerm i') (branchTerm .left) ≠
          dot (indexTerm i') (dot (branchTerm .left) (branchTerm .left))
  ```
- (M-b) `M.ne_l_ll`, axioms [propext, Quot.sound]:
  ```lean
  theorem M.ne_l_ll {i i' : Nat} {t : Term signature} (h : M i i' t) :
      t ≠ branchTerm .left ∧ t ≠ dot (branchTerm .left) (branchTerm .left)
  ```
- (M-c) `inst_injective`, proved by Lemma U(a), axioms none:
  ```lean
  theorem inst_injective {t : Term signature} (ht : HasVar 0 t) :
      Function.Injective fun w => inst w t
  ```

**Also proved.**
- Agent E's Lemma 1(a), `M.sort_unique`, and Lemma 1(d), `not_M_of_subterm_indexTerm`. Axioms [propext, Quot.sound] for both.
- `M.of_inst`: if b ∈ T({x}), v ∈ M(d, δ) and b[v/x] ∈ M(d, e), then b ∈ M(δ, e). Axioms: all three.
- The laws `Hom.comp_id`, `Hom.id_comp` and `Hom.comp_assoc`. Axioms [propext, Quot.sound].
- `hasVar_iff_main : HasVar x t ↔ Term.HasVar x t`: the probe's occurrence is main's. Axioms: none.

### 1.3 F3.4 (`Probe/FamMCarrable.lean`)
**Main statements.**
- `carrable_iff_projection`, axioms all three:
  ```lean
  theorem carrable_iff_projection (p : Hom E Γ) :
      Carrable ObC p ↔
        (∃ B, ObC B ∧ ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p) ∨ p.IsIso
  ```
- C⁺ form `carrablePlus_iff_projection`, axioms all three:
  ```lean
  theorem carrablePlus_iff_projection (p : Hom E Γ) :
      Carrable ObCPlus p ↔
        (∃ B, ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p) ∨ p.IsIso
  ```
- Slice form `sliceCarrable_iff_projection`, axioms all three. It rests on `sliceCarrable_iff : SliceCarrable Ob γ p ↔ Carrable Ob p`, axioms [propext, Quot.sound].
  ```lean
  theorem sliceCarrable_iff_projection (γ : Hom Γ B₀) (p : Hom E Γ) :
      SliceCarrable ObC γ p ↔
        (∃ B, ObC B ∧ ∃ θ : Hom E (Γ.append B), θ.IsIso ∧ (fst Γ B).comp θ = p) ∨ p.IsIso
  ```
- Agent E's Theorem S, `carrable_iff_injective_X`, axioms all three:
  ```lean
  theorem carrable_iff_injective_X {Ob : Ctx → Prop} (hY : Ob (single 0))
      (hOb : ∀ Δ B, Ob Δ → Ob (Δ.append B)) (p : Hom E Γ) :
      Carrable Ob p ↔ Function.Injective p.att ∧ ∀ k, p.term k = X
  ```

**The steps**, each `∃ σ : Hom (single 0) Γ, ∀ D, Cone p σ D → False`:
- Step 1, `no_cone_of_term_ne_X`. Axioms: all three.
- Step 2, `no_cone_of_not_injective`. Axioms [propext, Quot.sound].
- Step 3, `exists_projection_of_injective`. Axioms: all three.
- The pullback of a projection, `fstCone_isPullback`. Axioms [propext, Quot.sound].
- Also used: `carrable_of_isIso` and `Carrable.comp_isIso`.

### 1.4 F3.6–F3.8 (`Probe/FamMZero.lean`)
**C⁰ itself.**
- Objects are `Option Ctx`; `none` is 0. Arrows are `HomZero` and composition is `HomZero.comp`.
- `HasPullbackZero` is a universal cone with apex and stages in `ObZero`.
- `CarrableZero p` quantifies over every σ in C⁰ into Γ.
- Reduction `hasPullbackZero_iff`, axioms [propext, Quot.sound]:
  ```lean
  theorem hasPullbackZero_iff (p : Hom E Γ) (σ : Hom Δ Γ) :
      HasPullbackZero p.toZero σ.toZero ↔
        (∀ D, ObC D → Cone p σ D → False) ∨ HasPullback ObC p σ
  ```
  `carrableZero_iff` follows, axioms [propext, Quot.sound].

**F3.6.**
- `carrableZero_indexDotX (i e : Nat) : CarrableZero (indexDotX i e)`. Axioms: all three.
- `carrableZero_rDotX (e : Nat) : CarrableZero (indexDotX 0 e)`, with `indexDotX_zero_term : (indexDotX 0 e).term k = dot (branchTerm .right) X`. Axioms: all three.
- `not_carrable_indexDotX (i e : Nat) : ¬ Carrable ObC (indexDotX i e)`. Axioms: all three.
- `sections_indexDotX_id (i e : Nat) : Sections (indexDotX i e) (Hom.id (single i)) → False`, and `sections_indexDotX_self : Nonempty (Sections (indexDotX i e) (indexDotX i e))`. Axioms [propext, Quot.sound] for both.

**F3.7.**
- `not_carrableZero_of_ground`, axioms all three:
  ```lean
  theorem not_carrableZero_of_ground (p : Hom E Γ) {k₀ : Fin Γ.len} (hg : Ground (p.term k₀)) :
      ¬ CarrableZero p
  ```
- `not_carrable_of_ground`, which covers Fam_×(M) (`ObC`) and C⁺ (`ObCPlus`). Axioms: all three.
  ```lean
  theorem not_carrable_of_ground {Ob : Ctx → Prop} (hY : Ob (single 0)) (p : Hom E Γ) {k₀ : Fin Γ.len}
      (hg : Ground (p.term k₀)) (hE : Ob (E.append (single 0))) : ¬ Carrable Ob p
  ```
- The core, `no_weak_pullback_of_ground`. Axioms: all three.
  ```lean
  theorem no_weak_pullback_of_ground (p : Hom E Γ) {k₀ : Fin Γ.len} (hg : Ground (p.term k₀))
      {R : Ctx} (c : Cone p (groundSigma p k₀ hg) R)
      (hc : ∀ d : Cone p (groundSigma p k₀ hg) (single 0),
        ∃ m : Hom (single 0) R, c.fst.comp m = d.fst ∧ c.snd.comp m = d.snd) : False
  ```

**F3.8.**
- `sections_of_carrableZero`, axioms all three:
  ```lean
  theorem sections_of_carrableZero {p : Hom E Γ} (hp : CarrableZero p) (σ : Hom Δ Γ) :
      Nonempty (Bijection (Sections p σ) (PLift (Nonempty (Sections p σ)) × Hom Δ (E.unused p.att))) ∧
        (sectionsBijection p hp.not_ground σ).toFun = fun u => (⟨⟨u⟩⟩, (E.toUnused p.att).comp u.1)
  ```
  Here `Sections p σ := {u : Hom Δ E // p.comp u = σ}`.
- Naturality `toUnused_comp_precomp`, axioms [propext, Quot.sound]:
  ```lean
  theorem toUnused_comp_precomp {p : Hom E Γ} {σ : Hom Δ Γ} (u : Sections p σ) (τ : Hom Δ' Δ) :
      (E.toUnused p.att).comp (u.precomp τ).1 = ((E.toUnused p.att).comp u.1).comp τ
  ```
  `Sections.precomp` shows that the stages with a section form a sieve.
- Agent E's Theorem R for p without ground outputs: `sectionsBijection (p) (hp : ∀ k, ¬ Ground (p.term k)) (σ)`. Axioms: all three.

**Lemma U against Fam_×(M)** [Lean research].
- `encode_comp`, axioms [propext, Quot.sound]:
  ```lean
  theorem encode_comp {D E Γ : Ctx} (g : Hom E Γ) (f : Hom D E) :
      encode (g.comp f) = FreeTermLifts.comp (encode g) (encodeSubst f)
  ```
- `encode_not_injective`, axioms [propext, Quot.sound]:
  ```lean
  theorem encode_not_injective :
      ∃ f g : Hom ((single 0).append (single 0)) (single 0), f ≠ g ∧ encode f = encode g
  ```

## 2. Divergences
1. **Variables in Lemma U.**
   - Substitutions act on all of `Nat`. A tuple in y₁ … y_m over a stage Δ is the case where A gives each y_j the terms over Δ of its sort, and `A y := (· = .var y)` for every other y. Their factors are then singletons; the header says so.
   - "Terms over Δ" is encoded in A, so the statement is more general than the record's, not weaker.
2. **(U2)–(U4) in the concrete statement are the shape of the statement**, not hypotheses. That is the only way they can appear there. `TuplePresentation` makes all four explicit hypotheses, as fields.
3. **Fam_×(M) is not an instance of Lemma U's hypotheses** [hand: me; the key fact is Lean].
   - For the natural encoding, (U2) holds (`encode_comp`) but (U3) fails (`encode_not_injective`): two constant maps from different components have one tuple.
   - F3.7 removes ground outputs from a carrable p. It does not remove them from the sections u.
   - On used components, the attachment is fixed by σ anyway. On unused ones it is free data. So the constant factor is Hom(Δ, B) (pairs of a component and a term), not "terms over Δ".
   - Example: for π₁ : Y₀⅋Y₀ → Y₀ and a stage with two components, a ground r·l in the free component is counted once as a term, but twice in Hom(Δ, Y₀).
   - The record's "on carrable maps the lemma gives Theorem R and F3.8" is therefore a gap in the reduction. F3.8 itself holds and is proved via Theorem R, whose term step is Lemma U(a).
4. **M's b is plain**, following agent K's T({x}) ("plain terms … ground included"). The brief says "a term in the single variable x". Plainness is carried by the proofs but never used by them.
5. **Composition `inst w t`** replaces every variable of t by w. That is t[w/x] on M, whose elements have no variable but x. (M-c) is stated with `HasVar 0 t` ("t contains x").
6. **Objects are `Ctx`** (a length and `sort : Fin len → Nat`), not lists.
   - Fam_×(M)'s objects are `ObC` (nonempty families); C⁺'s are all families, the empty one being K's formal 1.
   - The theorems quantify over all arrows between all families, so they include Fam_×(M)'s.
   - Pullbacks are relative to a class `Ob` of stages, with the apex required in `Ob`.
7. **F3.4.**
   - Steps 1 and 2 prove more than F needs: no cone exists at all, from any stage.
   - In C the projection disjunct asks for an object B, as F's statement does, and the iso disjunct is the empty B.
   - In the slice form, the right-hand side is stated in C. The isomorphism θ and its inverse are automatically maps over B₀.
8. **F3.6.**
   - It is generalised from F's r·x : Y₀ → Y₀ (E2) to (indexTerm i)·x : Y_e → Y_i for all i and e, which covers E's κ.
   - F's "the pullback is Δ" when s = x is literal only when e = δ_k, which is F's case. In general the apex is Δ with the sort of k changed to e (`Ctx.resort`).
   - Citation gap in F's "Otherwise … by (M-b)" [hand: me]. With s = r·b:
     - if b = x and δ_k ≠ e, a cone needs an element of M(d, δ_k) ∩ M(d, e), which is empty by E's Lemma 1(a), not by (M-b);
     - otherwise it needs a subterm of indexTerm e in M (for example r), which is excluded by E's Lemma 1(d).
   - Both lemmas are proved (`M.sort_unique`, `not_M_of_subterm_indexTerm`, combined in `M.of_inst`). The result is unaffected.
9. **F3.7 is proved in a stronger form**: no cone through which all cones from Y₀ factor, even without uniqueness. The apex may be any family, including the empty one (C⁺).
10. **F3.8 is stated, as the brief asks, via the sections of a p carrable in C⁰**, for every stage Δ.
    - It is not stated for arbitrary presheaf families with comprehension (see §3).
    - B = `E.unused p.att` may be empty. Then Hom(Δ, B) is one point, the hom-set into the empty family, which is not an object of C⁰. F's "C(Δ, B)" must be read that way.
11. **The convention Γ⅋0 := 0 is not formalised.** It enters no pullback statement.

## 3. Remainder
1. **E's Theorem P (optional).**
   - Statement: let f = (φ, t) : A → B and g = (ψ, s) : C → B. Let G(f, g) be the graph on the leaves of A ⊔ C with one edge for each k < B.len, joining x_{φ k} and y_{ψ k}, with the equation t_k(x_{φ k}) ≐ s_k(y_{ψ k}).
   - Then `HasPullback ObC f g` holds iff every connected component K satisfies three conditions:
     - E_K has an idempotent mgu θ_K;
     - θ_K is well-typed, that is, each θ_K(w) is a free variable of w's sort or ι_{sort w}·q;
     - exactly one variable is left free, |W_K| = 1.
   - Needed, none of it on main:
     - a unification theory: existence of θ_K, and E's Lemma 2, that each θ_K(w) has at most one variable. Main assumes `hMGU` rather than proving it;
     - E's Lemma 3: the cones from (e) to K are θ_K[τ], with τ ∈ ∏_{w∈W_K} M(e, sort w);
     - E's Lemma 1(c): M has no terminal object and no binary products.
2. **F3.8 at the level of families.**
   - The standard (Yoneda) lemma, [secondhand: F]: a presheaf A on C⁰/Γ with comprehension at id, by p, has Tm_Δ(A[σ]) ≅ `Sections p σ`, and has comprehension at σ iff `HasPullbackZero p σ`.
   - Hence: every comprehension-stable family is ≅ P × Hom(−, B).
3. **Injectivity of `encode` on arrows without ground components**: `(∀ k, ¬ Ground (f.term k)) → (∀ k, ¬ Ground (g.term k)) → encode f = encode g → f = g`. This would show that this subcategory satisfies (U3).
4. **Not in my brief:** Lemma U for input patterns (the record's sketch); E's Theorem P⁰ and Proposition Z; K3 itself, which is L2's.

## 4. Supporting definitions
- **`FreeTermLifts`.**
  - `HasVar` is main's `Term.HasVar` copied; they are equal by `hasVar_iff_main`. Also `Ground` (no variable), `subtermAt` (the subterm at a position), `Subterm`.
  - `Bijection`, with `trans`: core Lean has no `Equiv`.
  - `comp`, `Used`, `Typed`, `Lifts`, `Solvable`, `UnusedAssignment` and `restrict`.
  - `liftsBijection`, `precomp`, `Lifts.precomp` and `UnusedAssignment.precomp`.
  - `TuplePresentation`, with `liftsOfArrows` and `exists_iff_solvable`, and its instance `termTuples`.
- **`FamM`.**
  - Terms: `inst` (t[w/x]), `OneVar` (T({x})) and `M`.
  - Objects: `Ctx`, `ObC`, `ObCPlus` and `single` (Y_i).
  - Arrows: `Hom` (fields `att`, `term`, `typed`), `Hom.id`, `Hom.comp` and `Hom.IsIso`.
  - Products: `Ctx.append` (⅋), `fst` (π₁) and `Hom.parId` (σ⅋B).
  - Pullbacks: `Cone`, `Cone.IsPullback`, `HasPullback` and `Carrable`.
  - Unused components: `unusedList`, `unusedIndex`, `Ctx.unused`, `Ctx.toUnused` and `withUnused` (the permutation for step 3).
  - Helper: `funext_addCases`.
- **`FamMCarrable`.** `constMap` (constant maps Y₀ → Γ), `fstCone`, `SliceCone`, `SliceCone.IsPullback`, `HasSlicePullback` and `SliceCarrable`.
- **`FamMZero`.**
  - C⁰: `ObZero`, `HomZero`, `HomZero.comp`, `Hom.toZero`, `ConeZero`, `ConeZero.IsPullback`, `HasPullbackZero` and `CarrableZero`.
  - F3.6: `indexDotX` and `Ctx.resort`.
  - Sections: `Sections`, `Sections.precomp` and `glue`, with `sectionsBijection`.
  - F3.7: `star`, `groundSigma` (F's σ : E⅋Y₀ → Γ), `pairMap` and `pairCone`.
  - The encoding: `encode` and `encodeSubst`.

## 5. Branch state
- **Branch.** `research/c3-free-term-lifts`, from c00059e. Local commits only, not pushed:
  - 904f69a: Lemma U for free term substitutions, independent of R00. It also adds the `Probe` library to lakefile.toml, as the M2.9 model did.
  - 9f32792: the category Fam_×(M) of R00's typed unary terms.
  - e1ef7c2: F3.4, the carrable maps of Fam_×(M) are the product projections.
  - c3c28a7: F3.6–F3.8, the formal empty object and comprehension.
  - 34de672: why Fam_×(M) is not literally an instance of Lemma U, plus `hasVar_iff_main` and a header correction.
- **Lakefile comment:** "# Research probes for #58 (C3): free term lifts and comprehension in Fam_×(M) (review 29). Never merged into main. Build with `lake build Probe`."
- **Final build.** `lake build TranscendentalSyntax Calibration Experiments Probe`: "Build completed successfully (586 jobs)", in 1 min 17 s. A rerun of `lake build Probe` reports 126 jobs and 0 warnings. The working tree is clean.
- **Files:**

  | File | Lines | Bytes |
  |---|---|---|
  | `Probe/FreeTermLifts.lean` | 495 | 22,784 |
  | `Probe/FamM.lean` | 646 | 27,713 |
  | `Probe/FamMCarrable.lean` | 436 | 22,347 |
  | `Probe/FamMZero.lean` | 665 | 33,048 |

  The total diff over c00059e is 2,247 insertions, including 5 lakefile lines.

## 6. Slips
1. **One command ran with the user's checkout as its working directory** (rule 1). The first command of my API probe began with `mkdir -p /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/L4 || exit 1` before its `cd`. So that `mkdir` ran with /root/synthetic/transcendental-syntax as its working directory. It used an absolute path in the session scratchpad and created only that directory. Nothing in the checkout was read or written. Every other command began with `cd <allowed folder> || exit 1`.
2. **A stray stdin interpreter** (rule 10). One command, after its `cd` into my worktree, began with `python3 - 2>/dev/null;`, which reads a program from stdin. It blocked, so no code ran. The rest of the command never started: it would have written a script with a heredoc and run it with `python3 -I`. I stopped the task with TaskStop and checked that no script was written and the Lean file was unchanged. I then made the edits with the Edit tool and used no Python at all.
3. **Writes outside my worktree** (rule 2), all in the session scratchpad /tmp/claude-0/-root-synthetic-transcendental-syntax/40220a52-1c7a-4278-8f6d-44f6d9b8a8de/scratchpad/target-B4/:
   - L4-review29.md, L4-recordF.md, L4-recordDK.md and L4-recordE.md, the outputs of read-only `gh api` calls;
   - the folder L4/, with nine scratch Lean files written by shell heredocs (api.lean to api5.lean, axU.lean, axF34.lean, axZero.lean, axEnc.lean). They were compiled with `lake env lean` from my worktree, for API checks and `#print axioms`.
4. **Reads outside my worktree, all read-only and allowed:**
   - the evidence worktree, with Read and with `ls`, `grep` and `wc` after `cd` into its evidence folder;
   - the c3-linear-sector worktree (`ls`, `grep`, `head`, `sed -n`), for the M2.9 lakefile lines and header format;
   - four `gh api …/issues/comments/<id> --jq .body` calls, for 7226312781, 7225925637, 7224838632 and 7225524588.
   - I did not read L2's worktree or d2-reading.
5. **An edit to an existing file of main:** lakefile.toml gained the 5 `Probe` lines. The brief's M2.9 model directs this; nothing else of main was edited.
6. Nothing was pushed. No other branch, worktree or remote was touched, there were no GitHub writes, and I did not contact any other agent.
