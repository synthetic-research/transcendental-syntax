# Agent R: the four regime definitions as approved (relayed from the transcript; model output, not user text)

Agent R, issue #58 D2: my four regime definitions for C-a4 (R00, R10, R01, R11), sent before the analysis as you asked. [reading] page numbers are the printed footers of Girard's 24 novembre 2026 revision (sha256 prefix e5a068f8616d1d02).

COMMON OBJECTS (all four regimes). Located constellations at L, with bounded support: site rays ±ℓ(t) (ℓ in L, t plain) and plain padding (Core: LocatedRay, Located). The execution is the library's: ray-injective correct saturated classes (RawConstellation.SingleClass). H3 is AtMostOnePartner, always evaluated on the links of the union being tested. H4 is unchanged: links only at equal sites, with unifiable payloads and variables kept apart.

AXIS 1, POLARITY.
- Intrinsic (R00, R01). Links(U) are the model's: opposite signs, same site, unifiable payloads (dual_siteRay_iff). Links may lie inside X, inside Y, or across.
- Role-assigned (R10, R11). The sign stored in a site ray is ignored. When X (role 1) meets Y (role 2), the links are exactly the pairs (r in X, u in Y) at the same site with unifiable payloads. Equivalently, they are the model's links of X⁺ ⊎ Y⁻, where X⁺ (Y⁻) resets every site-ray sign to + (−).
  - Consequences: no internal links within X or within Y; a ray can link with its own copy.
  - H3 constrains only the cross links: each ray of X has at most one same-site unifiable ray in Y, and vice versa. For X ⊎ X, this says that no two site rays of X at one site unify.
  - A test cannot carry internal links (a cut inside a test). Any such structure must be presented as separate objects in complementary roles.
  - The sign test's l/r colours are keyed to the formula's polarity at each leaf, not to ray signs, so the test is still expressible.
- Choice: a "relative polarity" variant keeps signs inside each object and flips the second object's signs. It is just R00 or R01 composed with the global flip, which N2(ii) already covers. I note it but do not treat it as R10 or R11.

AXIS 2, POLE.
- One class (R00, R10): U in 𝒰ᵒ_L and SingleClass(U).
- Anchored (R01, R11). The anchor ⚓ is a fixed plain ground ray with a reserved head symbol. It is never linked, and it is outside every location (§2.2.5, p. 10).
  - Designs (members) carry no anchor.
  - Guardians (tests) carry exactly one anchor occurrence. Its star is the petiole.
  - Def 3 (p. 10), adopted. The petiole is regular iff it holds a site ray. A guardian with a singular petiole is exactly {[⚓]}. The variant R01°/R11° drops this rule.
  - Success: U in 𝒰ᵒ_L (with ⚓ counted as plain) and exactly one correct saturated class, whose residual star contains no site ray and contains ⚓. Padding may appear in the residual.
  - On padding-free objects this is literally Ex(U) = {[⚓]} = {Roots(U)}, i.e. the library's OrthogonalRootsClasses, which is ES2022 ⊥R counted by classes (Def 5.1, p. 44). It is also Def 4 (p. 11) with Girard's residual policy replaced by the library's classes.

THE FOUR ORTHOGONALITIES.
- R00. The model's Orthogonal L X Y, with neg in 𝒰ᵒ_L.
- R10. X ⊥₁₀ Y :⟺ X⁺ ⊎ Y⁻ in 𝒰ᵒ_L and SingleClass(X⁺ ⊎ Y⁻).
  - Symmetric: the global flip preserves the links [hand].
  - The universe is every bounded located X, since X⁺ alone has no link. Negation is taken in it.
- R01. D ⊥₀₁ G (design against guardian) :⟺ Anchored(D ⊎ G), with intrinsic links. This gives a Galois connection between designs and guardians.
  - Guardian against guardian (Def 8, p. 12; dogs only, no exponentials or cerberi): G ⊥ J :⟺ G⁻ ⊥₀₁ J and J⁻ ⊥₀₁ G. Here G⁻ deletes ⚓ from the regular petiole (Def 7).
  - Guardian behaviours are the sets of regular guardians equal to their ⊥-biorthogonal (Def 9, p. 13; Def 9's base/anti-base condition is recorded separately).
- R11. D ⊥₁₁ G :⟺ Anchored(D⁺ ⊎ G⁻). Guardian against guardian is the same Def 8 symmetrisation.
- Self-duality.
  - R00 and R10: A = A^⊥, literally or up to observational equivalence.
  - R01 and R11: at the guardian level, 𝔾 = 𝔾^⊥ under Def 8. At the design level the two sides have different sorts. The only canonical role exchange is pruning (guardians to designs); none goes from designs to guardians (p. 12).

CHOICES I MADE, which you may want to override.
1. The anchor is plain and ground. This avoids Girard's strict variable tracking, under which the residual must be exactly ⟦を(x)⟧ with x not instantiated (Def 4, p. 11).
2. Classes follow the library, not Girard's residual policy, which erases stars with free coloured rays (§2.1.2, pp. 5–6). The two differ on components that are correct but leave coloured rays.
3. Def 3's singular-guardian rule is adopted. Without it, an isolated anchor star acts like R00's blank star, and failure-acceptance returns.
4. Dogs only.
5. Role links leave no internal links.
6. H3 is kept, unchanged.

Status: I have started on (i)–(iv) and Part 2.
