# Agent R final report (C-a4 regimes and impossibility causes), relayed from the transcript; model output, not user text

**Agent R, #58 D2, final report: C-a4's two changes taken one at a time (R00, R10, R01, R11, with R01° and R11° as controls), and what causes C1 and C2**

All work is by hand and by reading, with small checking scripts. Nothing was formalised and nothing was written to GitHub. The definitions are the ones you approved, choices 1–6 included. R01° and R11° are R01 and R11 without Def 3's singular-guardian rule. [reading] pages are the printed footers of Girard's revision dated 24 novembre 2026. Lean references are to next-main 1ac0ee3.

## Summary
1. **Self-duality needs both changes; I found it only in R11.**
   - R10 alone gives self-orthogonal constellations, exactly one star with one site ray, but no self-dual behaviour.
   - R01 alone gives none, apart from a degenerate pair.
   - R11 gives self-orthogonal guardians, exactly the wires [ℓ(t), ⚓]. It also gives literal self-dual guardian behaviours: exactly the families of wires at one site whose payloads form a maximal pairwise-unifiable set. These are Girard's ヲ (p. 14).
2. **Your R10 sketch is confirmed, with two refinements.** Agent D's prediction is half right: R10 removes case 1, and case 2 too for objects with a site ray. R01 removes neither case; what R01 removes is the empty test.
3. **The trade-off you asked about exists, but Def 3 causes it, not the anchored pole.**
   - Under R01 and R11 with Def 3, no test accepts L and rejects N, so Lin is not cut out by tests and the sign test is not a guardian.
   - O1 and the count survive; the count now forces d = 0.
   - R11° keeps R11's self-duality unchanged and gets the failure-based separation back.
4. **C1 and C2 do not depend on C-a4's changes.**
   - C1 rests exactly on H3 and unchanged members.
   - C2 rests essentially on one-site bases, and its proof also uses H3 and unchanged members.
   - Neither uses the pole or intrinsic signs, so both hold in all four regimes. C-a4 cannot reopen P_inst or P_basis.

## A. Two lemmas used throughout [hand]
- **Lemma K (components).** Under H3, each connected component of the dependency graph contributes:
  - if acyclic, exactly 1 class when its equations are jointly solvable, and 0 otherwise;
  - if cyclic, either 0 classes or infinitely many. A saturated diagram is then a covering of the component, and every multiple of a correct covering is correct.

  Twin links (a ray against its own copy) are renamings, so any cycle through them gives infinitely many classes. Under every pole considered here, the single class lies in an acyclic component and every other component fails.
- **Lemma T′ (R10 is R00 with the global flip as the role exchange).** For any sign function s on L, X ⊥₁₀ Y holds iff σ_s X ⊥₀₀ σ̄_s Y. Here σ_s gives every site ray at ℓ the sign s(ℓ), and σ̄_s gives the opposite sign.
  - Proof: inside σ_s X, all rays at one site share a sign, so there are no internal links. Across the union, every same-site pair has opposite signs. So R00's links are exactly R10's cross links, which gives the same graph, equations, classes and universe membership.
  - Consequence: with s = placedSign Θ, the two orthogonalities agree on pure members against pure tests. "Pure" means every ray at a leaf has the members' sign there (or the tests' sign, for tests).

## B. Point 1: the interpretation once signs are gone (R10, R11)
- **The role convention.** In every pairing, the member takes role 1 and the test role 2.
  - placedSign is already a property of the placement alone (built from leafSign, LocatedOneClassOrientation:773). It survives as the l/r leaf colouring of the colour and sign tests.
  - HoldsSite loses its sign argument: a star holds a leaf if it has a ray there.
- **R10.** Formulas are interpreted by the model's own recursion with ⊥₁₀.
  - The basis Ωᵢ(ℓ) [hand; computed]: its members are single stars with exactly one site ray ℓ(s), where i·Y is an instance of s. Its tests are ∅, or single stars with exactly one site ray ℓ(t), where t unifies with i·Y. Padding is allowed in both. H2's relocations are unaffected.
  - interp_dual holds: its proof (Interpretation:479) uses only the triorthogonal law, which any symmetric orthogonality on one universe gives. ⊥₁₀ is symmetric because the role exchange is the global flip.
  - **⟦X⟧ and ⟦X^⊥⟧ at one address never coincide, but ⟦X⟧ ⊊ ⟦X^⊥⟧:** every proof of X at w is a proof of X^⊥ at w.
    - So duality stays coherent, but R00's separation A ∩ A^⊥ = ∅ fails at every atom.
    - X and X^⊥ are told apart only by the placement and by the basis's typing: members' payloads generalise i·Y, tests' payloads only unify with it. For example, the identity star passes ⊢ X, X^⊥ and fails ⊢ X, X against the tests [p(i·a)] ⊎ [q(i·b)].
- **R11 has two levels.**
  - **Design level.** Members are designs and tests are guardians; designs of a guardian set are defined as in Def 11 (p. 13).
    - The basis has the same members as in R10, and its tests are the wires [ℓ(t), ⚓] with t unifying with i·Y. ∅ is no longer a test.
    - A sequent's tests must carry exactly one anchor. They are Girard's par guardians G + J⁻ and G⁻ + J (§4.2.1, p. 27), not unions of formula tests.
    - interp_dual becomes two-sorted: the designs of C^⊥ are the designs orthogonal to the guardians of C.
  - **Guardian level.**
    - The atom: ⟦X⟧ = {[ℓ(X), ⚓], [ℓ(i·Y), ⚓]}^⊥⊥ is the set of wires whose payload generalises i·Y. Its orthogonal ⟦X^⊥⟧ is the set of wires whose payload unifies with i·Y [hand; computed].
    - Connectives: ⊗ is built by fused petioles (§4.2.2, pp. 27–28). Defining ⅋ as the guardian-orthogonal of ⊗ keeps interp_dual formal, because Def 8's relation is symmetric.
    - Girard's own proof that ⊗ is the dual of ⅋ uses cerberi (p. 28), which choice 4 excludes. So his Prop 5 (designs of C ⊗ D decompose) is not available here.
  - **When the two coincide.** ⟦X⟧ = ⟦X^⊥⟧ exactly when the basis payloads form a maximal pairwise-unifiable set, for example a ground typing [hand; computed].
    - Such an atom is a self-dual constant like ヲ, and ⊢ X, X then holds, like ヲ's axiom (7) (p. 9).
    - With the model's typing (the generic X plus i·Y), the inclusion is strict.
    - So duality degenerates only for atoms whose basis is chosen self-dual.
  - **Girard's Prop 1 (p. 12) holds [hand].** G ⊥ J iff G ⊎ J, with the two anchors kept distinct, has one class whose residual is exactly the two anchors.

## C. Point 2: self-duality
**R10** [hand; computed] — Refuted relative to R10.
- **Self-orthogonal objects.** X ⊥₁₀ X iff X is one star with exactly one site ray (padding allowed). Your sketch was right; refined:
  - two site rays of one star give two parallel twin links, a cycle, hence infinitely many classes. This holds for rays at different sites, and for rays at one site that do not unify. If they sit at one site and unify, H3 fails first;
  - two stars give two classes, since any cross link would give a ray two partners;
  - Φ ⊥₁₀ ∅ iff Φ is one star.
- **Self-dual behaviours.** If A = A^⊥, every member is self-orthogonal, so ∅ ∈ A^⊥ = A. But ∅ ⊎ ∅ has no class, so no behaviour is self-dual.
- **First refinement.** The empty-test remnant is exactly case 2's lemma (singleClass_iff_of_noLink: with no link, classes are stars), applied to Φ ⊎ ∅ and to ∅ ⊎ ∅.
- **Second refinement: it is not the only remnant.** Let A_T be the wires at one site whose payloads form a maximal unifiable set T.
  - At one site, A_T^⊥ = A_T ∪ {∅}.
  - At two or more sites, A_T^⊥ also contains one-star objects with extra free rays at the other sites, because the one-class pole tolerates free rays [computed].
  - So a universe without ∅ gives self-duality only at single-site locations. The anchored pole removes both remnants: there is no empty test, and no site ray may stay free.

**R01** — Refuted relative to R01, apart from degenerate cases.
- Design level: designs and guardians are different sorts. Any role exchange that only adds or removes the anchor leaves the links of D ⊎ D unchanged, since the anchor never links. So Theorem A's two cases apply. The only self-orthogonal pair is the degenerate (∅, {[⚓]}).
- Guardian level: G ⊥ G iff G⁻ ⊥ G, and G⁻ ⊎ G has the links of G ⊎ G. An internal dual pair breaks H3; otherwise there are 2|G| ≥ 2 classes.
  - No regular guardian is self-orthogonal [hand; computed].
  - Only {[⚓]} is, if it is allowed to prune to ∅.
- The cause is the fixed signs: the copy's rays carry the original's signs, so nothing links the two copies.

**R11** — Established relative to R11 [hand; computed].
- **Self-orthogonal guardians.** G ⊥ G iff G is a single star holding exactly one site ray and ⚓ (a wire, padding allowed).
  - H3 forbids two unifiable site rays at one site.
  - A star with k site rays gives k parallel links, so k ≤ 1.
  - One class, containing ⚓ and with no free site ray, leaves a single star.
- **The orthogonal of a wire.** J ⊥ [ℓ(t), ⚓] iff J is a wire [ℓ(s), ⚓] with s unifiable with t. Any other site ray of J would be free in the anchor's class or form an extra class.
- **Self-dual behaviours.** So 𝔾 = 𝔾^⊥ exactly when 𝔾 consists of the wires at one site ℓ whose payloads form a maximal pairwise-unifiable set, T = T^u. This holds for any L containing ℓ.
  - Example: T = Gen(g) = {t : g is an instance of t}, for a ground g.
  - Def 9's base and anti-base exist, so this is a genuine behaviour in Girard's sense.
- **Corollaries [hand].**
  - No compound formula has a self-dual interpretation: self-duality is confined to one site.
  - In R11°, a guardian with an isolated anchor is never orthogonal to a regular guardian, so R11°'s self-dual behaviours are R11's, plus the degenerate {[⚓]}.

**Agent D's prediction, checked.**
- R10 removes case 1, but H3 comes back as "two unifiable rays at one site". R10 also removes case 2 for objects with a site ray.
- R01 removes neither case. Its contribution is removing the empty test: ∅ carries no anchor, and {[⚓]} accepts only ∅.
- Only R11 allows self-duality.

## D. Point 3: distinctions
- **L = [+x,−x,+y,−y] against N = [+x,−x,+y,−z].**
  - **R10:** separated as in R00, by the colour test (blank star plus one-ray stars coloured l, l, l, r), by Lemma T′. Established.
  - **R01 and R11 with Def 3: no guardian accepts L and rejects N.** Refuted relative to R01 and R11 [hand].
    - R11 proof: the petiole's site ray can link only to L's star. So L's star lies in the anchor's component, which must be an acyclic correct class (Lemma K). N gives the same graph, its equations relax L's (z is fresh), and the other components are unchanged, so N passes.
    - R01 proof: if L's star lay outside the petiole's component, the petiole's ray would have to link inside G at some leaf. One of those two G-rays is also dual to L's variable-payload ray there, so H3 fails.
    - [computed] support: 0 such guardians in two limited R11 spaces (65,280 and 76,245 guardians) and two limited R01 spaces (266,064 and 558,000).
  - **The other direction survives, by success.** For example, [+3(l), ⚓] + [−0(U)] + [+1(U)] + [−2(r)] accepts N and rejects L; 56 such guardians were found. This is not the direction Lin needs.
  - **Consequence.** N ∈ {L}^⊥⊥, so Lin is not cut out by tests and M2.4 is lost [hand]. Every single-star design is accepted only by success.
  - **R01° and R11°: separation returns.** {[⚓]} ⊎ colour stars accepts L and rejects N [hand; computed]. This is R00's blank-star mechanism, with the anchor in place of the blank.
- **O1 (no MIX by disconnection): kept in all four [hand].**
  - In R10, by Lemma T′.
  - In R01 and R11, with the par guardians G + J⁻: Φ₂ ⊎ J⁻ is a closed, correct second class whose residual is the empty star.
- **The count (member_count): kept in all four [hand].**
  - In R10, on pure pairs, with each leaf held at most once.
  - In R01 and R11: the witness guardians, built by Girard's rules from generic wires, are tests. A member must form one acyclic class with the petiole and leave no site ray free. So d = 0 and m = k⊗ + 1, and partial members disappear.
- **Binarity at degree 0 (Theorem E's premises).**
  - **R10:** all premises transfer by Lemma T′ [hand].
  - **R01 and R11:** the tree premise and the count survive, but (S1)'s source does not, because the sign test is not a guardian.
    - Write G_ℓ₀ for the colour test whose petiole sits at leaf ℓ₀, with colour stars at the other leaves.
    - Passing every G_ℓ₀ forces every star of a design with at least two stars to be binary with a dual-signed shared variable, at every degree [hand; computed for n ≤ 6]. With the count, this confines such designs to degree 0, so the family over-selects at positive degree.
    - Single-star designs pass whenever no conflict survives the removal of any one leaf, for example [+x, −y].
  - **R01° and R11°:** an isolated-anchor sign test restores R00's premise [hand].

## E. The four regimes compared: criteria (i)–(iv)

| | R00 | R10 | R01 | R11 |
|---|---|---|---|---|
| (i) Duality | Involutive; interp_dual [Lean main] | Coherent: symmetric, interp_dual formal. ⟦X⟧ ⊊ ⟦X^⊥⟧, never equal [hand; computed] | A coherent two-sorted Galois connection between designs and guardians. Def 8 makes the guardian level symmetric, and interp_dual is formal there. Pruning is the only role exchange | As R01. In addition, ⟦X⟧ = ⟦X^⊥⟧ exactly for maximally unifiable typings (ヲ-like atoms) [hand; computed] |
| (ii) Self-duality | None (Theorem A) | Self-orthogonal: one star with one site ray. No self-dual behaviour (blocked by ∅, and by free rays on two or more sites). Refuted rel. R10 | None, apart from the degenerate pair. Refuted rel. R01 | Self-orthogonal: the wires. Self-dual: maximal unifiable wire families at one site. Established rel. R11 |
| (iii) L passes and N fails | Yes, by failure | Yes | No (R01°: yes) | No (R11°: yes) |
| O1 | Kept | Kept | Kept | Kept |
| Count | m + d = k⊗ + 1 | Kept | Kept, d = 0 | Kept, d = 0 |
| Binarity at δ = 0 | Sign test plus (Z) | Kept | Tree and count kept. (S1) needs petiole-at-a-leaf tests, which over-select | As R01 |
| (iv) Costs | — | Theorem A's separation fails at atoms. A single object has no links, and impure objects are identified with pure ones. Equality of behaviours with R00 is not checked | The empty test. Failure-acceptance: the L-passes direction, M2.4, and the sign test as a test. Partial members. One-sorted duality. Nothing gained | R10's and R01's costs together. Gain: guardian-level self-duality, atomic only |

## F. Part 2: what each impossibility actually needs
**C1 (P_inst; class: H3, members unchanged, position-by-position tests).**

| Candidate | Used? | Relaxed alone | Beyond the class |
|---|---|---|---|
| H3 | Yes. The only failure is a member ray with two partners | The proof breaks | Open. H-PI is one failed candidate (verifier E: saturation counts ports linkable only through incorrect extensions) |
| Members unchanged | Yes. One ray must answer every sub-position | The proof breaks | C1's conclusion fails: the η-expanded identity is a member at every instantiated placement, by soundness for proof vehicles [hand]. That route is §11's combinatorial check, which the switch rule excludes, so on my reading P_inst is not Established by it. The surviving grades under R are [hypothesis] |
| One-class pole | No. The failure is in the universe | Holds under the anchored and permissive poles | Holds [hand] |
| Intrinsic signs | No. Under role links the sub-position rays still give the member ray two partners | Holds | Holds [hand] |

**C2 (P_basis; class PB-H3).** Agent D's text was not available to me, so this analysis is relative to my reconstruction of the proof:
- the tests are unions T_a ⊎ T_b ⊎ T_c of one-site parts;
- the identity's survival, after relocation, gives the lone ray +c(Y) at most one partner;
- so the c-part is a pendant whose equation is free (Y is fresh).

| Candidate | Used? | Relaxed alone | Beyond the class |
|---|---|---|---|
| One-site bases | Yes, essentially | The proof breaks. A test star joining the two top-level positive occurrences a and c makes a double link with the lone-leaf star's own star, so it fails; the identity is untouched [hand] | The lone-leaf star dies under that join. But the same join kills the fused pair at ⊢ X, X^⊥, X, X^⊥. Together with the joint test of the tensor X^⊥ ⊗ X^⊥ at its two leaves, it also kills the MLL proof of ⊢ X, X, X^⊥ ⊗ X^⊥ [hand]. P_basis: Open |
| H3 | Yes (the pendant, and acyclicity) | The proof breaks. In the H3-free model's own basis family, take T_a and T_c with two dual rays each and T_b with one. Then I ⊎ T_a ⊎ T_b has exactly one class, while the lone-leaf star's union has infinitely many (every saturated diagram satisfies V = E = 3s) [hand] | Open. That the identity survives every test of this family is [hypothesis] |
| Members unchanged | Yes | Under position-by-position instantiation of members, the lone-leaf star dies at X := フ⊗フ, since |P′| = 2 ≠ k⊗′ + 1 = 3 [hand] | That is P_inst's mechanism, which also kills fusion. Open |
| Pole | No. Under the anchored pole the c-part is a consumed one-ray pendant | Holds | Holds [hand] |
| Intrinsic signs | No | Holds | Holds [hand] |

## G. Recommendation for D2's next step
**Recommended next step:** an H3-relaxed regime with a revised saturation, in which no port counts as linkable only through an incorrect extension. Keep members unchanged, the one-class pole and intrinsic signs, so the change stays isolated. Work it by hand against C1's position-by-position tests first, then against C2's witness.

The evidence:
- C1 rests exactly on H3 and unchanged members. Relaxing unchanged members only reproduces the excluded combinatorial check, so H3 is the one lever left for P_inst.
- H-PI failed through saturation, not through star reuse itself.
- C-a4's two changes leave C1 and C2 intact, so no change of polarity or pole can reopen P_inst or P_basis.
- For P_basis, the essential lever is one-site bases. My naive joins kill fusion or MLL proofs, so a principled notion of a multi-site basis should come after. RST's orientations, which act on members, are the hint.

What C-a4 has settled, at this level:
- Self-duality exists only in R11 and R11°, only at one site, and is classified.
- R10 is R00 on pure objects, with the flip as the role exchange.
- I suggest carrying forward R11° rather than R11: it keeps R11's self-duality and R00's failure-based distinctions. R11 is the variant faithful to Girard, at the cost of Lin being cut out by tests.

## H. Computed checks
Scripts are in evidence/foundational/agentR/:
- regimes.py is a simplified class model. Its stated approximation: a cyclic component with unsolvable equations counts as 0 classes.
- checks1.py covers self-orthogonality in all four regimes, and the R11 wire families at one and two sites.
- checks2.py and checks3.py cover the L/N separation in both directions, and the controls.
- checks4.py covers the R10 atom and the ∅ and free-ray remnants; checks5.py the R11 atom.
- checks6.py covers the petiole-at-a-leaf colour-test family.
- dbg.py is a single debugging case.

These support the hand proofs; none of them establishes a universal claim.

## I. Slips
1. **Constraint slip.** About 11 Bash commands began with `cd <session scratchpad>/next-phase || exit 1`. That is the parent of my scratch directory, not next-main or my scratch directory.
   - All of them were read-only: ls, cat, sed, grep and sha256sum on agent D's and agent L's files.
   - My first command, which created the scratch directory from the scratchpad root as instructed, also listed next-phase/ and next-phase/agentD.
   - No command ran in the user's checkout.
2. **Two reasoning errors, caught before reporting.**
   - My first separating guardian, a single four-ray petiole star, is wrong: it makes four parallel links with L's star, which is a cycle. A script exposed this.
   - My first example of a join that kills an MLL proof is wrong. A join of the positive occurrences under a tensor is already an ordinary test there. Both are corrected above.
3. **An overstatement in my definitions message.** I wrote that the anchored pole is "literally" the library's OrthogonalRootsClasses on padding-free objects. The two coincide there given hMGU, which the library's version needs to state its residual. My pole does not need hMGU.
4. I used gh only for reads, did not use Lean, and typed no clock time.
