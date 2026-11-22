# C3 calibration: a *selected* extra objective prefix colour in (V0)

*2026-11-22. Worktree `$S/f-selc` (detached at main `08def59`). Follows `c3-v0-prefix.md` and `c3-v0-generic.md`. Experiment only: no PR, nothing pushed, no comments, no library module changed.*

**Evidence labels.**
- *Probe (name)*: `$S/f-selc/Probe/V0SelC.lean` (920 lines), namespace `ProbeV0SelC`. It imports `Probe/V0Prefix.lean`, unchanged; that file's `.olean` was rebuilt into `.probe/Probe/`. To check: `cd $S/f-selc && .probe/chk.sh Probe/V0SelC.lean`.
  - No `sorry`, no `native_decide`, no new axiom, no warnings.
  - `#print axioms` gives `propext, Classical.choice, Quot.sound` for every headline fact below, except `K_unreached`, which gives `propext, Quot.sound`.
- *Probe-prev (name)*: `V0Prefix.lean` or `V0Generic.lean`. *Lean (name)*: the library on main. *By hand*: argued here only.

**Scope.** Counting classes, the library's ray-injective execution, #292's linear base, stable sites. This is a reconstruction, not ES2022 Def 6.1 or Thm 6.14 as printed.

## Setup (Probe)
- **The selection.** `selC = selectStable ∪ {c}`, both polarities; this is `selectStable⁺`.
- **The universe.** `OUC L` is `LinearConstellations selC` together with Probe-prev `OLocated L`: site rays at `L`, plain padding, and `±c(t)`, `±t(t)` with `t` plain. So `𝒰ᵒ⁺` also keeps `±t`; `t` is unselected, so its rays stay inert.
- **Everything else is taken for `selC`**: `OOneC`, `onegC`, `OΩC i ℓ = ¬¬{[+ℓ(X)], [+ℓ(i·Y)]}`, `otestsC`, `otestsNegC`, `oaxiomParC`.
- **Links** (`dual_selC_cases`, `dual_cray_iff`). In `𝒰ᵒ⁺`, a `selC`-link is either a `selectStable`-link between site rays, or a link between two `c`-rays of opposite signs with unifiable payloads.

## Step 1. Congruence. Verdict: holds (Probe)
- **`singleClass_congr`**, for any signature: on a constellation with no ray coloured `c` anywhere (`NoSelectedRay`), `SingleClass selectStable ↔ SingleClass selC`.
  - **`linear_congr`** gives the same for the linear base.
  - The proof: the two selections give the same links (*Lean* `NoSelectedRay.sameLinks_or`), and *Lean* `reselectBijection` matches the classes one to one.
- **Also in `𝒰ᵒ⁺`:** if every `c`-ray has one sign, the links already agree (`sameLinks_oneSign`). `OUC_iff` and `OOneC_iff` transfer membership.

## Step 2. Atomic level. Verdict: realisation and rejection survive; no counterexample
- **Members have no `c`-ray** *(Probe `orth_noC`)*. Anything that is `selC`-orthogonal to every test of the generators is `c`-free.
  - The detecting test is `Tst = [−ℓ(X), kc(X), kc(X)]`. It is a test for either sign `k` (`Tst_test`), and it gives a `c`-ray of the other sign two partners.
  - So members of `¬¬Ωᵒ⁺` and of `Ωᵒ⁺` are `c`-free, and `member_sideC` recovers Probe-prev's member shape exactly.
  - This proves the by-hand claim of `c3-v0-prefix.md`, more simply: it uses two partners, not a cycle.
- **Rejection** *(Probe `mistyped_rejectedC`)*. For `i ≠ j` and `u ≠ v`, `¬ oaxiomParC i j u v W`. The failing test is `c`-free, so step 1 takes the class back to `selectStable`, and Probe-prev `mistyped_no_class` applies.
- **Realisation against `c`-free tests** *(Probe `typed_realised_cfree`)*. For every test `a` of `Xᵢ` at `u` with no `c`-ray, and every member `b` at `v`, `W ⊥ a ⊎ (b ⊎ ∅)`.
  - The proof combines `test_sideC`, `member_sideC`, Probe-prev `glue_oneClass` and step 1.
- **Tests are not "special star plus a `c`-tree"** *(Probe)*.
  - Let `K = [−c(X·0), −c(X·1)] ⊎ [+c(0·0)] ⊎ [+c(1·1)]`. Each of its two links unifies on its own, but jointly they force `X = 0` and `X = 1`. So `K` has no class (`K_classless`).
  - Yet `K` is a test of `Ωᵒ⁺_i` at every site (`K_otest`).
  - In `[+u(X)] ⊎ K` the generator does not reach `K` (`K_unreached`).
  - Classless components are invisible to class counting. In `𝒰ᵒ`, tests cannot carry them, because every link there involves the one `−u` ray (by hand).
  - So the widened `Side` proposed in the brief (special star plus a `c`-tree) is false as a classification of tests.
- **Realisation against `K`** *(Probe `realised_junk`)*. For every member `b`, `W ⊥ K ⊎ (b ⊎ ∅)`.
  - `W ⊎ b` has one class: the `c`-free case, with the test `∅`.
  - `K` adds no class: `singleClass_union_classless`, via *Lean* `unionBijection`.
- **Not in Lean: tests whose `c`-rays link to the special star.** For example `[−u(Y), −c(Y)] ⊎ [+c(i·g)]`, or such a test together with junk.
  - **By hand**, the relocation argument of `c3-v0-prefix.md` still applies. Since `b` is `c`-free (now in Lean), the `c`-rays of `a` link only inside `a`. The live part of `a` is a tree, and the payloads it allows at `−u` are the instances of one plain term. Gluing then proceeds as before.
  - **What Lean would need:**
    - acyclicity from one class and connectivity, without a solving family given in advance (the library derives acyclicity only from one, *Lean* `…dependencyAcyclic_of_singleClass_of_linksSolvedBySubstitutions`);
    - a way to split off classless components.

    Both are general gaps in the class theory, not specific to `c`.

## Step 3. Interface level
- **(a) `PreTest`: fails.** Tests carry `c`-rays that link (`K`, `Tst`), so they are not site rays plus inert padding. The site clause (at most one opposite ray per site) still holds, by hand: a `c`-ray never links a site ray (`dual_selC_cases`).
- **(b) The generic-member tree property: fails as stated.** By `K_unreached`, in `G ⊎ K` not every star reaches every star. By hand, junk may also be cyclic. On the component of `G` the property still holds (by hand).
- **(c) `bridge`, `forcing`, `Iface.par`: fail, and the failure is semantic, not only in the proofs.**
  - **Tests of different premises link** *(Probe `tests_link`)*. Tests of two positive atoms, at any sites, link to each other through `c`.
  - **The ⅋ of two positive atoms is empty** *(Probe `par_atoms_empty`)*: `onegC L ((otestsC i u).pretensor (otestsC j v)) = ∅`, for any `L`, `i`, `j`, `u`, `v`. Against `Tst(u,+) ⊎ Tst(v,−)` each `c`-ray has two partners, whatever the candidate. The placed form with `⊎ ∅` is the same by hand; it was not checked in Lean.
  - **The biorthogonal form `ppar`** (Probe-prev's par clause) is also empty, by hand. Take one `c`-ray per test: `[−u(X), +c(X)] ⊎ [−v(X), −c(X)]` is linear, so it lies in the tensor.
    - A member orthogonal to `[−u(X)] ⊎ [−v(X)]` must join its `+u` and `+v` rays by links.
    - Against the `c`-linked pair, that closes a cycle.
    - If the member has `c`-rays, one of the tests' `c`-rays gets two partners instead.
  - **Consequences:**
    - the fused generic member `[+u(X), +v(X)]` is not in `X₀ ⅋ X₁`, so `Iface.par` has no witnesses;
    - `gl_links` (no link between the sides of a glued test) fails, and `fuse_glue_gen`, `fuse_glue` and `bridge` rest on it.
- **The axiom is unaffected.** In `⟦Xᵢ⟧ ⅋ ⟦Xᵢ^⊥⟧`, the tests on the second side are members of `¬¬Ωᵒ⁺`, which are `c`-free (`orth_noC`). So nothing links across, which is why gate 1 survives while the ⅋ of two positive atoms does not.
- **Not checked:**
  - a re-run of `iface_all`;
  - compound sequents. Behaviours can degenerate to `∅` or to all of `𝒰ᵒ⁺` (for example `¬∅`). Whether provable sequents stay realised is not settled.

## Conclusion
- **Essential to the mechanism, at the interface: yes.** Suppose `c` is selected in orthogonality and `𝒰ᵒ⁺` admits free `c`-rays. Then tests of different premises interact through `c`, and the ⅋ of two positive atoms is empty: in Lean for the pretensor form, by hand for the biorthogonal form.
  - (V0) needs tests at disjoint sites not to link.
  - In `𝒰ᵒ⁺` that holds when only site colours are selected (`c3-v0-prefix.md`), or when rays of other selected colours are excluded from the universe (as in `𝒰ᵒ`).
- **At the atomic level: only the current proofs depend on it.**
  - Gate 1 survives: in Lean for `c`-free tests and for the junk test, by hand for `c`-trees.
  - But the one-star `test_side` is false, and so is the widened "special star plus a `c`-tree" shape, because of junk. A Lean proof therefore needs the general class theory listed in step 2.
- **So what matters about the restriction to `𝒰ᵒ`** is that "no non-site colour is selected", not that "there are no other prefix rays". Unselected extra colours cost nothing (`c3-v0-prefix.md`); a selected one breaks ⅋.
- **Open, for the transport to ES2022.** Which colours does ES2022's orthogonality select on the objective fragment? If `c` is selected there, (V0) as reconstructed does not carry over to that fragment. This is not decided here.
