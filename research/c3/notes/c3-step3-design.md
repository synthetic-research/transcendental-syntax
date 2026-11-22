**C3 step 3: design, after #287–#289**

**What steps 1–2 showed.** Relative to one universe (#287, #288), behaviours contain members at every location. Three things follow:
- Prop 5.23's pre-tensor hypothesis amounts to `A ⊆ B`.
- Lemma 6.4's hypotheses amount to `C ⊆ A`, `D ⊆ B` and `A ⊙ B ⊆ U`.
- MIX fails for operands that are not disjoint.

ES2022 §6 says that formula behaviours are "localised formulas", following Seiller [98, Def 46]. Step 3 makes this precise. It is a further restriction (evidence label 6), and the universe below is a reading of the sources, not printed in them.

1. **Located universes.**
   - **Locations** are ES2022 Def 4.9's addresses. A constellation is *located at* a set of locations `L` when each of its selected rays has the shape of a location in `L`: that location's address pattern, ending in one variable. Two things follow:
     - **(a)** rays at different locations are never dual;
     - **(b)** dual rays at one location are renamings of each other.
   - **The universe.** `𝒰_L` is the set of normalising constellations located at `L`, and `O_L X Y := 𝒰_L (X ⊎ Y)`.
   - **Each `(𝒰_L, O_L)` is a pole** (#288's `IsPole`, by `IsPole.of_iff`), so #287–#288's results hold inside it.
   - **Disjoint locations.** For disjoint `L₁` and `L₂`, (a) gives no link across between members. So pre-tensors of behaviours at `L₁` and `L₂` lie in `𝒰_{L₁∪L₂}`. This is gate (a) of #288's review in the form soundness uses.
   - **No inclusion is forced.** The single-pole inclusion `A ⊆ B` disappears: behaviours at disjoint locations live in different universes.
   - **What remains to state:** how behaviours at `L₁`, at `L₂` and at `L₁ ∪ L₂` relate.
2. **Lemma 5.2 for located pairs** (gate (b)).
   - **Where it is needed.** The ⊗ case of Thm 6.7 executes the part `P = Φ₁ ⊎ g` (a vehicle with a test of its context `Γ`) before it meets a test of `A`. That leaves `Γ`'s locations behind; currying alone keeps them.
   - **The split holds.** `P`'s links inside are at `Γ`'s locations and its links to the rest are at `A`'s, so no ray can be linked both ways. #284's split therefore holds, by recolouring `Γ`'s locations.
   - **H1′ holds.** It follows from (b) with one variable per ray (`RenamingLinked.renamesSelected`).
   - **Open item: H2** (`Normalising`) for `P`'s internal part. Either prove it in the universe, or refute it with a calibration.
   - **Why (b) is needed** (by hand here; #290 checks it in Lean, without the `f`): without renaming links, execution invariance, the conclusion of Lemma 5.2, fails even for a pair whose links split. Take `P = [−c(f(X)), +e(X)] + [+c(f(a))]` and `R = [−e(b)] + [d]`, with `d` uncoloured.
     - `P` links by `c` only inside and by `e` only outside.
     - Its `c`-link instantiates `X := a`, so `Ex(P) ⊎ R = [+e(a)] + [−e(b)] + [d]`, with three entries.
     - In `P ⊎ R`, the ray `+e(X)` can be linked to `−e(b)`, and the extension that does so, with `P`'s `c`-link, is incorrect (`a ≠ b`). So no diagram with `P`'s stars is saturated and correct, and `Ex(P ⊎ R)` has the one entry `[d]`.
     - So `P ⊥^1 R` holds while `Ex(P) ⊥^1 R` fails.
     - **Correction (2026-11-02, from #290's review):** this does not refute the printed Lemma 5.2. Its premise `P ⋒ R = ∅` fails here, as `X` is reached from `P` and from `R` (Def 3.15). It does refute Cor 5.22 as printed, with `Φf = [−c(X), +e(X)]`, `Φa = [+c(a)]` and `Φb = R`. The located pairs of this step do not meet the printed premise either, so what step 3b proves will not be an instance of the printed lemma.
3. **Order of work.**
   - **3a.** Located universes as poles; pre-tensors at disjoint locations; how behaviours at `L₁`, `L₂` and `L₁ ∪ L₂` relate; and the failure above as a calibration.
   - **3b.** Lemma 5.2 for located pairs, on sets of entries, through #284, with H2 settled.
   - **Then step 4.** Defs 6.1–6.2 with located bases and `⊆` in Def 6.1, and Thm 6.7 for MLL without MIX. Its ⅋ case uses #289's associativity, and its cut case Thm 4.19 (#214).

**Not claimed:** that ES2022's printed semantics is this one, or that the address-pattern universe is the only workable one. Counting classes, Lemma 3.17 fails even under H1′ and H2 (`MultiplicityCounterexample`), so step 3b is on sets of entries.
