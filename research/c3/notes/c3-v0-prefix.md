# C3 calibration: does (V0) survive extra objective prefix colours?

*2026-11-22. Worktree `$S/f-prefix` (detached at main `11db7e4`). Follows `c3-v0-objective.md`, `c3-v0-tree.md`, `c3-v0-nested.md`. Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-prefix/Probe/V0Prefix.lean` (1354 lines), namespace `ProbeV0Prefix`. It is a copy of `V0Objective.lean` up to `end Axiom`, with the universe extended. Check it with `$S/f-prefix/.probe/chkp.sh Probe/V0Prefix.lean` (the copied `chk.sh` points at `f-nested`; `chkp.sh` points here).
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `#print axioms`: `propext, Classical.choice, Quot.sound` for `typed_realised`, `mistyped_rejectedO`, `glue_oneClass`, `test_side`, `member_side`, `OU.ofObj`, `cray_OU`, `cray_not_OU`; `propext, Quot.sound` for `inert_not_selected`, `ray_not_inert`.
- *Probe-prev (name)*: `V0Objective.lean` or `V0Tree.lean`. *By hand*: argued here only.

**Scope.** Counting classes, the library's ray-injective execution, #292's linear base, stable sites; gate 1 (the atomic axiom) only. A reconstruction, not ES2022 Def 6.1 or Thm 6.14 as printed.

## The extension `𝒰ᵒ⁺`

- **Definition** *(Probe: `cray`, `Inert`, `ObjAt`, `OU`)*. `OU L` keeps the selected site rays `±ℓ(t)` (`L ℓ`, `t` plain) and padding, and adds the prefix rays `±k(t)` with `t` plain, for **both** `k = c` and `k = t` (`Colour`; the signature's two non-cut colours, `colourable_iff`). Doing both cost nothing over doing `c` alone.
- **The selection: `c` and `t` are not selected.** The execution's selection is `selectStable` (site colours), and neither colour is a site colour (`StableSite.colour_ne_c/t`). This is the choice that keeps the execution unchanged: the probes and the library fix `selectStable` in `O¹`, so selecting `c` changes the execution, not only the universe. That variant is treated by hand below.
- **Strictly larger** *(Probe: `OU.ofObj`, `cray_OU`, `cray_not_OU`)*: `𝒰ᵒ ⊆ 𝒰ᵒ⁺`, and `[±k(t)]` is in `𝒰ᵒ⁺` but not in `𝒰ᵒ`. Members stay objective (`OU.objective`, thesis §48.7), and the ghost stays excluded (`ghost_not_OU`).
- Still excluded: site rays outside `L`, and cut colours that are not a site's colour (not checked whether any exist).

## 1. Does the ghost-style problem return? Verdict: no

- **Unselected `c`, `t` (Lean).** An extra-colour ray is never dual to anything (`inert_not_selected`, `not_dual_inert_left/right`): such rays cannot link among themselves, to a wire end or across sides. Every `𝒰ᵒ⁺` test of `Ω'_i` satisfies `test_side`, whose **statement is textually unchanged**. Only `Side.loc` widens: a test's one star may carry `±c`/`±t` rays as extra inert rays. No test lies outside the shape.
- **Selected `c` (by hand; no Lean).** Under `selectStable ∪ {c}`, `c`-rays link, and tests **do** leave `test_side`'s shape. For example `[−u(X), +c(Y)] ⊎ [−c(Y)]` passes both generators (a tree), so it is a two-star test. But I found no test that breaks realisation:
  - **A wire end gets no second partner.** The wire's ends are site rays, so `c`-rays cannot reach them. Orthogonality to `[+u(X)]` still allows at most one `−u` ray in a test.
  - **Members at `v` are `c`-free.** `[−v(X), ∓c(Z)]` is a test of `Ω_i(v)` (one link to each generator). A member with a `±c` ray would close a cycle through it, or give that ray a second partner. A joint solution exists, so `acyclic_of_singleClassS` (Probe-prev) rules out the cycle. So `c`-rays of `a` link only inside `a`.
  - **What remains** is a test `a` = the special star plus a `c`-tree hanging off it. That is a tree in the sense of Probe-prev `acyclic_of_tree`, not a ghost.

## 2. Realisation. Verdict: holds (Lean, unselected); holds by hand (selected)

- **Unselected** *(Probe: `typed_realised`)*. For all `i` and `u ≠ v`: `oaxiomPar i i u v (wire u v)` over `𝒰ᵒ⁺`, against every test `a ⊎ (b ⊎ ∅)`. The proof is `V0Objective`'s gluing argument, unchanged (`glue_oneClass`, `test_side`, `member_side`).
- **What changed in the shape lemmas.** No statement changed. The proofs changed only where they split `ObjAt` (120 diff lines from the namespace to `end Axiom`, mostly the new definitions):
  - the padding branch now carries `Inert` instead of `PlainTerm`, and is closed by `not_dual_inert_*` or `ray_not_inert` instead of `not_dual_plain_*`/`ray_not_plain`;
  - this touches `side_of_orth` (three places), `side_plain`, `side_mid`, `side_site`, `dual_obj`, `ObjAt.rename`, `OU.iu`, `OU.objective` and `ghost_not_OU`.
  - Nothing in `glue_oneClass`, `test_side`, `member_side` or `typed_realised` was edited: they use the universe only through `dual_obj` and `Side`.
- **Selected `c` (by hand).** Realisation holds by relocation.
  - Let `a'` be `a` with its site `u` renamed to `v`. It is a test of `Ω_i(v)`, because renaming one site colour preserves duals and unifiers, and `c` is global.
  - So `b ⊎ a'` is one class, which gives a joint solution of `a`'s `c`-tree together with `t ≐ s`.
  - Insert the wire with that common value. `a ⊎ W ⊎ b` is then a tree with at most one partner per ray, so Probe-prev `tree_singleClass` applies.
  - **The current proofs do not cover this case.** It would need:
    - `Side` widened to "special star plus a `c`-tree";
    - `glue_oneClass`'s path grading (`acyclic_of_grading`) replaced by `acyclic_of_tree`;
    - a site-relocation lemma for `OOneAt`;
    - the dual and class lemmas redone for the new selection, since every probe lemma is stated for `selectStable`.

## 3. Rejection. Verdict: holds (Lean, unselected); holds by hand (selected)

- **Unselected** *(Probe: `mistyped_rejectedO`)*. For `i ≠ j` and `u ≠ v`, `¬ oaxiomPar i j u v (wire u v)` over `𝒰ᵒ⁺`. The failing test `[−u(i·U)] ⊎ ([+v(j·V)] ⊎ ∅)` is `c`-free. Joint inconsistency is Probe-prev `mistyped_no_class`, which is universe-free.
- **Selected `c` (by hand).** The same test and member contain no `c`-ray. On `c`-free constellations the two selections give the same duals, so the class count and the test's admissibility carry over. A congruence lemma for selections that agree on the rays present is not checked.

## Conclusion

- **Essential to the mechanism? No, on present evidence.**
  - Adding the unselected prefix colours `c` and `t` leaves typed atomic realisation and mistyped rejection intact, **in Lean**. The edits are mechanical, and no lemma statement changes.
  - With a **selected** extra colour, I found no test that breaks realisation (by hand). The mechanism survives through relocation plus tree gluing.
- **Essential to the current proofs? Only for a selected extra colour.**
  - For a selected extra colour, `test_side`'s one-star shape is false, and `glue_oneClass` only grades paths.
  - For unselected colours, `OU`'s restriction is a convenience of the definition only.
- **Not settled.**
  - The selected-colour case in Lean.
  - Gate 3 and the compound and nested sequents over `𝒰ᵒ⁺`. Unselected `c`/`t` should carry over by the same `ObjAt` split (by hand). Selected `c` may matter more there: the two tests of a sequent could link across sides through `c`, unless members on one side are forced `c`-free, as at the axiom.
- **Suggested next step, if wanted:** the selected-`c` axiom case in Lean, using `acyclic_of_tree`. It is the only place where the shape lemmas genuinely change.
