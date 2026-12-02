# An abstract model of the pole and of composition, for the contextual-congruence track

`python3 -I evidence/c1-abstract-model/abstract_ctx.py > evidence/c1-abstract-model/abstract_ctx.out` (standard library only, a few seconds).

**This is a model of three Lean facts, not Lean.** It was written to compare candidate invariants before any Lean statement was written, and it is evidence about the model only.

## The three facts it encodes
- **`composite_perStarArrows`:** a composite's occurrences are the pairs of stars with a nonempty joined relation, each carrying that joined relation.
- **`not_psh_of_not_splitsWellShaped`:** a constellation with two stars whose input guards share a closed value fails every test.
- **D1-b, `equivC_iff_arrowRel`:** on well-split arrows the pole sees exactly the relation.

## The model
- **Sorts:** `1 = {*}` and `2 = {l, r}`.
- **A star `A → B`** is a nonempty relation of the form `{(tσ, uσ)}` for patterns `t` and `u`: a rectangle of pattern sets, or the diagonal when `A = B = 2`.
- **A family** is a finite multiset of stars.
- **The observation of a family** is "ill-split" if two of its stars have intersecting domains, and otherwise its relation, possibly empty.
- **Contexts:** a family of at most two stars on each side, from and to the sorts `1` and `2`.

## Results

| Arrows | Families of at most 3 stars | Capped branch multisets | Contextual classes | Capped hitting functions |
|---|---|---|---|---|
| `2 → 1` | 20 | 17 | 10 | 10 |
| `2 → 2` | 286 | 276 | 120 | 120 |
| `1 → 2` | 20 | 17 | 10 | 10 |

- **The capped hitting function is exactly contextual equivalence** in the model. For each pair of an input pattern and an output pattern, it records whether no star, one star, or several stars have a pair inside that window.
- **The branch multiset with multiplicities capped at two is sound and not complete.** With `R` the generic star `x ↦ *` and `T` the star `l ↦ *`, the families `(R, R, T)` and `(R, R)` are contextually equivalent and have different capped multisets.
- **On well-split families,** the relation with the partition of its domain into guards is exactly contextual equivalence.
- **Two identical stars and three** are contextually equivalent.

## Limits
- Small sorts, at most three stars, and contexts of at most two stars a side.
- No typing. Pairing contexts are in `product_ctx.py`, below.
- **The empty composite against an ill-split one.** The model keeps them apart. Lean supports that: the empty constellation passes the blank test (`psh_blank_empty` with `pshSymm_holds` and `testUniverse_blanks`), and an ill-split one passes no test (`not_psh_of_not_splitsWellShaped`). No single Lean theorem states the comparison.

# Product contexts: `product_ctx.py`

`python3 -I evidence/c1-abstract-model/product_ctx.py > evidence/c1-abstract-model/product_ctx.out` (standard library only; about eight minutes on an idle machine).

The same model, with pairing added to the contexts. It encodes one more fact, **beyond what Lean proves**: #519's `pairing_bijection` gives a pairing's occurrences as the compatible pairs of stars for R_c-shaped factors, and the model assumes it for every per-star family.

## The model
- **Sorts** are `1`, `2` and `2 × 2`.
- **A star `A → B`** is the instance set of one pattern of sort `A × B`. Each coordinate is a constant or a variable, and a variable may repeat, also between the input and the output.
- **Sequential contexts:** `h ∘ F ∘ p`, from and to `1`, `2` and `2 × 2`.
- **Product contexts:** `h ∘ ⟨F, G⟩ ∘ p` and `h ∘ ⟨G, F⟩ ∘ p`, with `G` into `1` or `2`, and `p` and `h` from and to `1` and `2`.
- Each of `p`, `G` and `h` has at most two stars.

## Results

| Arrows | Families of at most 3 stars | Classes, sequential contexts | Classes, with product contexts | Capped hitting on rectangles | Capped hitting on all patterns of `A × B` | Capped branch multisets |
|---|---|---|---|---|---|---|
| `2 → 1` | 20 | 10 | 10 | 10 | 10 | 17 |
| `1 → 2` | 20 | 10 | 10 | 10 | 10 | 17 |
| `2 → 2` | 286 | 120 | 124 | 120 | 124 | 276 |

- **Sequential contexts give exactly the capped hitting function on rectangles,** also with contexts from and to `2 × 2`.
- **With product contexts the classes are exactly the capped hitting function on all patterns of `A × B`.** At `2 → 2` the one pattern that is not a rectangle is the diagonal.
- **Ten pairs of families are equal for sequential contexts and separated with product contexts.** None has fewer than five stars in all.
- **One of that size,** checked in the script's last three lines: the identity star with the star `l ↦ r`, against the three stars `l ↦ l`, `l ↦ r` and `r ↦ r`. Pair with the identity, then one star whose guard is `(y, y)`, after the generic star from `1`: one occurrence against two. The script's search prints another pair of the same size.
- **No two well-split families are separated** by product contexts and not by sequential ones.
- **The capped branch multiset** refines both, and equals neither.

## Why, in the model
Write `n_F(z)` for the number of stars of `F` that have a pair in the pattern `z` of `A × B`.
- **The observation is a function of the capped counts:** `F` is ill-split iff `n_F ≥ 2` at some `{a} × B`, and otherwise its relation is where `n_F ≥ 1` at points.
- **Counts transport:** the count of a composite or of a pairing at `z` is the sum, over the context's stars, of counts of `F` at patterns obtained from `z` by unification. So equal capped counts stay equal in every context.
- **Every count is read by one context:** for `z`, the context of the pair above with `z` as the guard.
- **With sequential contexts only,** the transport of a rectangle is a rectangle, and a one-star context on each side reads it.

## `wide` mode
`python3 -I evidence/c1-abstract-model/product_ctx.py wide [n]` runs `2 × 2 → 2` and `2 → 2 × 2` with families of at most `n` stars and one-star contexts. With `n = 2` (`product_ctx_wide.out`) all 741 families are already distinct under every invariant, so that run confirms the two equalities and separates nothing.

With `n = 3` (`product_ctx_wide3.out`, about twenty minutes), there are 30 rectangles among the 37 patterns of `A × B`:

| Arrows | Families of at most 3 stars | Classes, sequential contexts | Classes, with product contexts | Capped hitting on rectangles | Capped hitting on all patterns of `A × B` | Capped branch multisets |
|---|---|---|---|---|---|---|
| `2 × 2 → 2` | 9,880 | 5,915 | 6,065 | 5,915 | 6,065 | 9,843 |
| `2 → 2 × 2` | 9,880 | 5,915 | 6,065 | 5,915 | 6,065 | 9,843 |

- **Both equalities hold again:** sequential contexts give the capped hitting function on rectangles, and product contexts give it on all patterns.
- **334 pairs of families are separated** by product contexts and not by sequential ones, at each of the two types. No two well-split families are.

## Limits
- Small sorts, at most three stars, and context pieces of at most two stars.
- No typing, and no execution: a composite is its multiset of joined relations.
- Pairing for ill-split factors is assumed, as said above.
