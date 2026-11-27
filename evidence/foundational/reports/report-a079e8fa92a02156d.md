# Final report of agent a079e8fa92a02156d, relayed from the transcript; model output, not user text

M4 addendum (agent D): answers to the last two relays — the ヲ question for (a), and the separation and phase-semantics points for (b) and the candidate changes. The rest of my final report stands.

## 1. What makes "ヲ = ∼ヲ" consistent in Girard 2026, and which candidate change it matches
I downloaded wo.pdf myself; it is byte-identical to B's copy (sha256 e5a068f8…). Page numbers are the printed footers. B gives p. 9 for §2.2.5; it is p. 10.

**[reading]**
- **Rays without fixed polarity.** ヲ abbreviates the ray を(x), for a unary function fixed once and for all (§2.2.2, p. 8). The axiom is ⟦を_{k1}(x), …, を_{kn}(x)⟧ with at least one ray, and the cut "s'exprime au moyen de couleurs complémentaires" (p. 9). Then p. 9: "ヲ = ∼ヲ : ヲ est auto-duale mais en aucune façon antinomique".
- **An anchor outside every support.** Supports must be disjoint from を(x). ヲ is "une sorte de point d'ancrage extraterritorial : c'est l'endroit où s'opèrent les jugements finaux" (§2.2.5, p. 10).
- **Every guardian carries the anchor.** A guardian contains exactly one star with を(x), its pétiole; the singular guardian is {⟦を(x)⟧} (Def 3, p. 10).
- **Orthogonality is asymmetric and painted at test time.**
  - Def 4 (p. 11): a design D and a guardian G are orthogonal "quand D + G se normalise en ⟦を(x)⟧".
  - The colours are assigned by role: "On a colorié s[x] en cyan ou rouge, d'où D et G" (p. 11).
  - It is "une relation Objet/Sujet" (p. 12).
  - Two guardians are compared through pruning: G⁻ ⊥ J and J⁻ ⊥ G (Defs 7–8, p. 12).
- **ヲ as a behaviour is delocated to を′.** It has the unique dog {⟦を′(x), を(x)⟧} and the cerberi (p. 14; §4.1.1, p. 26). フ needs no delocation, and ⟦を′(x), ふ(x)⟧ is an invisible equivalence of weight −1 (p. 26). 1 and ⊥ give no behaviours (§4.1.2, p. 26).

**[hand]** The dog is orthogonal to itself: G⁻ = ⟦を′(x)⟧, and G⁻ + G, painted complementarily on を′, normalises into ⟦を(x)⟧.

**The feature, named precisely.** It is the pole together with role-painting:
- Polarity is assigned by role when testing, so a ray can meet its own copy. Theorem A's case 1 forbids exactly this for our fixed signs.
- Every test carries the anchor, and success means "the output is exactly ⟦を(x)⟧". So the empty constellation is never a test.

This matches my N2(ii) exactly:
- Role-painting is our global polarity flip f applied to one side.
- Under H3's pole, the flip-self-orthogonal constellations are exactly one star with one site ray. That is the shape of ヲ's dog: one support ray, plus the anchor acting as an unlinked ray.
- Our only remaining obstruction to self-duality was the empty test (∅ ∈ neg L A), and the anchor excludes it.

What the other two candidate features do:
- **Delocation** is technical: supports must avoid を(x) (pp. 10, 14). [hypothesis] It is not a source of self-duality.
- **Unary rays** are forced rather than a source: in N2(ii), two rays meeting their own copies give parallel links, hence a cycle.

**Which candidate change.**
- It is none of C-a1 (Girard's pole is strict, not permissive), C-a2 (no cycle is involved) or C-a3 (no substitution is involved).
- It is a fourth change, **C-a4: polarity painted by role, with an anchored, rooted pole** (exactly one class whose output is the anchor star). ES2022's ⊥R, "Ex(Φ1 ⊎ Φ2) = {Roots(Φ1 ⊎ Φ2)}" (Def 5.1, p. 44), is its stellar precedent at the level of the pole [reading].
- [hand] C-a4 removes both obstructions I found: fixed signs (Theorem A) and the empty test (N2(ii)).
- [hypothesis, Open] Whether C-a4 yields a non-degenerate self-dual behaviour in the localised model while keeping O1 and the count.

## 2. (b) What star reuse threatens: separation and observation
**[reading, checked]** Curien (cs/0501039): Theorem 4.14, Separation (p. 39). Remark 4.15 (p. 40): "We have made a crucial use of the affinity condition in the proof of the separation theorem". Locus Solum's Thm 2 and §3.2.2 are B's reading; I did not recheck them.

The stellar counterparts of affinity in the model [Lean main]:
- classes are components (classes_components_of_linksSolvedBySubstitutions);
- each star occurs at most once in a saturated diagram (TreeComponent.vertex_injective);
- tests can probe one ray at a time (orthogonal_addRay, no_wrongSign_ray).

Reuse removes all three.

**Assessment [hand].**
1. **Soundness of ~E survives reuse.** Plain rays never link in any execution (not_dual_plain_left/right). Erasing them changes no diagram, no correctness and no saturation. Only the AtMostOnePartner clause of the pole used linearity, and R₀ drops it.
2. **Untyped separation is not lost.** Reuse adds distinctions: I and η are separated both ways (B3), and also by ∅.
3. **Typed separation is lost.** This is the threat.
   - In the gabarit regime, where tests probe only the formula's leaves, I and η are both members. They have the same classes against every ordeal: B2's relabelling sends the copy of I at address u to η's star at u. If a reuse C = E holds (Open), they also compose alike.
   - Yet they are not ~E-equivalent. Only probes outside the behaviour's own tests separate them: ∅, T_ED, T''.
   - So under reuse, any equality that makes I a unit must be typed, like incarnation, which is relative to a behaviour. ~E is a fixed erasure with no reference to a behaviour, so it cannot be complete for folded objects within their behaviours. This is the stellar form of Remark 4.15.
4. **A second, direct loss (L2).** With reuse and the one-class pole, every member with a multi-variable star fails every covering test, so covering tests no longer distinguish sharing patterns. Under H3 they can.

**Conclusion.** B's tension is real. Reuse is what instantiation and copycat need, and it makes the natural observational equality typed. H-PI avoids the conflict: its objects are unfolded G-nets, and reuse happens only against instantiation tests.

**On the location discipline [reading].** Payload sub-addressing is ES2022's own convention: Def 4.9 (p. 34) gives addresses l·_ and r·_. Girard 2026 §4.2 (p. 27) presents "support unique" (sub-places x·g, x·d) and "support multiple" as equivalent in content, and chooses the multiple, locative one, as our model does. This supports my correction to B's item (b): H4 does not exclude payload sub-addressing; the model's choice of leaf sites does.

## 3. Weighing the permissive pole C-a1 against phase semantics and the stellar sources
**[reading]**
- ES2022 Def 5.1 (p. 44) defines ⊥fin, ⊥1 and ⊥R. p. 45: "⊥fin will define a fully complete model of MLL+MIX, while ⊥1 and ⊥R … MLL".
- ES2020 Def 58 (p. 17) takes strong normalisation as orthogonality; its Theorems 73 and 75 are for MLL+MIX.
- ES2020 Def 72 (p. 18) and ES2022 Def 6.9 (p. 56) both define "proof-like" as consisting of binary stars only.

So pole changes have precedents inside the model's own sources, and the sources presuppose binarity where the report derives it.

**[hand]** IndexedBehaviours' base pole (C-a1) validates both rules:
- MIX, by tensorAt_subset_parAt [Lean main];
- weakening for every A: if Φ ⊎ T_Γ lies in 𝒰, then so does Φ ⊎ T_Γ ⊎ T_A, because a base is closed under unions with no link across, and T_A sits at apart sites.

So in phase-semantic terms, C-a1 sits at the ideal end, where it buys MIX and weakening together. [hypothesis] I know of no stellar pole that gives MIX without weakening, which is phase semantics' intermediate case. TS IV's weight does not restore either exclusion: a unary link weighs +1 (p. 11).

So C-a1 is costly. It loses O1 (no MIX on members) and admits weakening at every formula, and only instantiation (as in H-PI) would exclude these at atoms. C-a4 is the better candidate: its pole is ⊥R-like and strict, so [hypothesis] it keeps O1 and excludes weakening at the pole.

## 4. Slips (additions)
- None new. I downloaded ES2022, ES2020, Curien's notes and wo.pdf, each into its own new directory. I listed B's directory and checksummed B's copy, both read-only.
- My final report's attribution of §2.2.5 follows the footers: p. 10, not p. 9.
