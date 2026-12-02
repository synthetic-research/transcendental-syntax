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
- No product or pairing contexts, and no typing.
- It assumes that an empty composite is distinguishable from an ill-split one.
