**C3: which ⅋? Decision note** (the study agreed on 2026-11-19, after #297; source claims qualified after #298's review). The Lean names below are in **#298, which is under review and not merged yet**; until it merges, treat them as proposed.


Labels: **Lean (name)** means a theorem in #298 (`ParDisjointnessExamples`, head `43c484f`) unless another module is named. **By hand** means argued here, not formalised. **Open** means not decided. Lean disjointness is `PreBehaviour.Disjoint` (no link across), which is stronger than Def 5.14. Def 3.15 is not formalised.

## 1. Is the source well defined, and is it vacuous?

**A well-definedness gap.** Def 5.18 purports to define `A ⅋ B` for disjoint `A` and `B`. Read with Def 5.16's tensor as partial, its right-hand side `(A^⊥ ⊗ B^⊥)^⊥` is not justified by those hypotheses, because they do not give `A^⊥` and `B^⊥` disjoint. Def 5.18 does not say the par is undefined; it purports to define it, and the mismatch is the defect. A reading with a total tensor would be a different source reading.
- By hand, unrestricted: `∅ = {V}^⊥` for #286's `V` (Lean `BehaviourNormalisationCounterexample.not_orthogonalFin_freeLoop`). So `A = B = ∅` are disjoint, but `A^⊥ = B^⊥` is every constellation, `[+c(X)]` and `[−c(X)]` included.
- Lean (`A_B_disjoint`, `orthogonals_not_disjoint`): located `A` and `B` with no link across have orthogonals in `𝒰_L` that are linked.

**The junk argument holds** (by hand, against Defs 2.27, 5.1 and 5.11). Take `A = T^⊥` for `⊥^fin` and `Φ ∈ A`, with no ray of `T` or `Φ` dual to `+c(X)`. Then `Φ ⊎ [+c(X)] ∈ A`: the star is isolated, so each execution gains exactly one diagram. Two behaviours leaving the same `c` unused hold `Φ ⊎ [+c(X)]` and `Ψ ⊎ [−c(X)]`, which are linked across. Dually, if the members of `A` and `B` avoid `c`, then `A^⊥` and `B^⊥` gain `τ ⊎ [±c(X)]`.
- Lean (`junk_not_disjoint`): `{[−(0,l)(X)]}^⊥` and `{[−(0,ε)(X)]}^⊥`, whose tests are at apart sites, hold `[+k(X)]` and `[−k(X)]`.
- A link across giving a Def 3.15 shared variable is a reading. ES2022's remark after Def 5.14 counts a ray as accessible from its own side. Under the literal edge-path wording, the junk star `[+c(X), +c(X)]` works instead. Thesis §64.7, which shares rays, gives it directly.
- ES2022 locates by terms (`+t.p_A(t)`), not by colours. A fresh head symbol gives the same argument (by hand).

**Consequence** (by hand). Def 6.1 itself requires `Ω(A,i,t)` and `Ω(B,j,u)` disjoint for `i ≠ j`, which a basis with tests confined to their addresses violates. The definitions are not strictly vacuous, since `∅` is disjoint from everything, but their domain excludes the located behaviours §6 uses. Read that way, Thm 6.7's MIX case would be **ill-posed, not false**. This is a **proposed diagnosis, by hand**: it rests on the unformalised junk argument and the Def 3.15 reading, not on a quantified result for Def 6.1 bases.

## 2. Global MIX in the normalising universe

**Refuted**, with `A` at `(0,l)` and `B` at three other sites, each relative to its own located universe, and every orthogonal in `𝒰_L`:
- `NormalisingEntries`: Lean (`mix_fails_entries`), for every `hMGU`;
- `NormalisingClasses`: Lean (`mix_fails_classes`).

**Mechanism.** In `𝒰_L`, any normalising constellation at `B`'s sites is a test of `A`: Lean (`crossed_test`, and in general form `parIn_crossed`). The witness:
- `∅ ⊎ b ∈ A ⊗ B`;
- `a′ ⊎ b′ ∈ A^⊥ ⊗ B^⊥`;
- the triangle of `a′`, `b′` and `b` diverges (`tri_not_finiteClasses`, `tri_not_finiteEntries`), while each constellation and each pair normalises (`*_finiteClasses`).

**What fails.** The witness uses a crossed link (`a′–b`) and a link between the orthogonals' members (`a′–b′`), as `mix_parIn_tests_twice` does. By hand, disjoint orthogonals alone would not exclude a cycle that uses two crossed links. Local orthogonals exclude crossed links altogether. Whether behaviours realise such a cycle is **open**.

**Entries and classes differ.** Without `b`'s free uncoloured `X`, every cover has the entry `[]`, so there are finitely many entries (by hand). The Lean witness includes the `X`.

## 3. The three pars

| Relation | Domain | Status |
|---|---|---|
| `parIn ⊆ localParAt` | any base, any pre-behaviours | Lean (`parIn_subset_localParAt`) |
| `localParAt ⊆ parIn` | normalising base, behaviours at disjoint sites | refuted: Lean (`localParAt_not_parIn`, with hypotheses discharged in `mix_fails_*`) |
| same | linear base | refuted: Lean (`ContextualFresheningExamples.local_mix`, `global_mix_fails`) |
| source ⅋ = `PreBehaviour.par` | where Def 5.18 is defined | the formula agrees: Lean (`PreBehaviour.parIn_univ`); disjointness is a side condition |
| source ⅋ vs `localParAt` | located behaviours | no common non-degenerate domain (by hand); open |
| MIX for `localParAt` | any base | Lean (`tensorIn_subset_localParAt`) |
| MIX for `parIn` | normalising or linear base | refuted: Lean (`mix_fails_*`, `global_mix_fails`) |
| MIX for source ⅋ | its own domain | open; the domain is degenerate (by hand) |

So `parIn` and `localParAt` **disagree** at disjoint locations over a normalising base.

## 4. The printed MIX argument

1. Taking members of `A ⊗ B` as `Φ₁ ⊎ Φ₂` ignores the closure. This is repairable, as `tensorIn_subset_localParAt` shows.
2. `Φ₁ ⊎ Φ₂ ⊥ Φ′₁ ⊎ Φ′₂`, from `Φ₁ ⊥ Φ′₁` and `Φ₂ ⊥ Φ′₂`, **fails**: Lean, the triangle, with `Φ₁ = ∅`, `Φ₂ = b`, `Φ′₁ = a′` and `Φ′₂ = b′`.
3. "No crossed infinite interaction", by strong normalisation and Lemma 6.6, **fails**. Every constellation and every pair normalises, and Lemma 6.6 holds relative to `𝒰_SN` (Lean `lemma6_6_normalisingClasses`), yet the union diverges. As printed, Lemma 6.6 is false anyway (#286).
4. The disjointness of `A^⊥` and `B^⊥` is never supplied, and in a common universe it fails (Lean `orthogonals_not_disjoint`; by hand, unrestricted).

Kept separate:
- **The printed argument fails:** Lean (steps 2 and 3).
- **The theorem is false:** not shown. The `A` and `B` of #298 are behaviours relative to located universes, not shown to be formula interpretations from a Def 6.1 basis. The paper's MIX claim concerns such interpretations, so these counterexamples refute the library's global `parIn` lemma, not the printed theorem. For located bases, the statement looks ill-posed (by hand).
- **It holds under restrictions:** with local orthogonals, Lean (`tensorIn_subset_localParAt`). By hand, under any condition excluding crossed links (`A^⊥` disjoint from `B`, and `B^⊥` from `A`).

## Recommendation

**A source-qualified, location-indexed reconstruction.**
- **A source-faithful reconstruction looks unavailable (proposed diagnosis, by hand, not a theorem).** Under the partial-tensor reading, Def 5.18's right-hand side needs disjoint orthogonals, which no common universe provided for the located behaviours tested here. This isn't proved for Def 6.1 bases or for Def 3.15 itself.
- The global `parIn` fails MIX in both bases tested.
- Orthogonals at each operand's own locations are the reading under which Def 5.16's hypothesis can hold. It matches §6's localised formulas (after Seiller [98, Def 46]) and the thesis's "disjoint support" connectives (§§33.23–33.26).

Label `localParAt` as a reconstruction under that reading, not as Def 5.18. Before soundness relies on it, prove its laws: involution in `𝒰_L`, De Morgan, associativity, and invariance under embeddings. All are **open**.
