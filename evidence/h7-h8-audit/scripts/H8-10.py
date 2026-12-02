"""Blind reproduction of the computations reported in H8-10 (issue #58, comment 7341374762),
section "Actual computation in this turn / next gate".

My reading of the note's definitions (H8-10c, d).

All four carriers are two-point sets: V = X = W = Y = {0, 1}.  A = (V, X, R), R a relation on
V x X; B = (W, Y, S), S a relation on W x Y.  "Exhausted all 16 relations R and all 16 S".
* Parameter candidates: pairs (v, q), q a table indexed by X with entries in W + {pad}
  (two v, nine q per (R, S)).  Valid iff for every a: R(v,a) => q_a in W, not R(v,a) => q_a = pad.
* Pi decoder at (v, q): a table t indexed by X with entries in Y + {pad}, a member iff (v, q)
  is valid and for every a: R(v,a) => t_a in Y and S(q_a, t_a); not R(v,a) => t_a = pad.
  A "Pi membership comparison" = one (R, S, v, q, t): the local rule against the direct
  definition (t is the padding of a dependent function in prod_{a : R(v,a)} {b : S(q_a, b)},
  and the parameter is valid).
* Sigma decoder: pairs (a, b); a member iff (v, q) is valid, R(v, a) and S(q_a, b).  A "Sigma
  comparison" = one (R, S, v, q, a, b): the local rule against the direct definition.
* A "lambda/app padding round trip" = one dependent function d over a valid parameter:
  pad it to a table, read it back by evaluation at the active arguments, pad again.
* "Empty-domain Pi case" = a valid (R, S, v, q) with no active argument; "active empty
  codomain" = a valid (R, S, v, q) with an active a whose fibre {b : S(q_a, b)} is empty.
* Names and substitutions: contexts Gamma, Delta, Theta are two-point sets.  A name is
  rho : Gamma -> V and beta defined on the admitted pairs {(gamma, a) : R(rho gamma, a)} with
  values in W.  n(gamma) = (rho gamma, q(gamma)), q(gamma)_a = beta(gamma, a) if active, else
  pad.  For sigma : Delta -> Gamma and tau : Theta -> Delta, one comparison checks that packing
  commutes with sigma (n' = n sigma for the reindexed names) and with the composite sigma tau.
* Discrete Id: parameters (v, a, b) with R(v, a) and R(v, b); the decoder admits * iff a = b.
  A "path/refl instance" = one (R, v, a) with R(v, a).
* H8-9's two C2 cases: the extension C2 x_c C2 with c(g, h) = a*floor((g+h)/2); associativity on
  all triples; splittings.

Nothing below reads the note's numbers; they appear only in the final comparison.
Usage: python3 -I scripts/H8-10.py
"""
import itertools
import platform

TWO = (0, 1)
PAD = 'pad'
PAIRS = [(i, j) for i in TWO for j in TWO]
RELS = [frozenset(p for p, keep in zip(PAIRS, bits) if keep) for bits in itertools.product((0, 1), repeat=4)]


def valid_param(R, v, q):
    return all((q[a] != PAD) if (v, a) in R else (q[a] == PAD) for a in TWO)


def pi_local(R, S, v, q, t):
    if not valid_param(R, v, q):
        return False
    for a in TWO:
        if (v, a) in R:
            if t[a] == PAD or (q[a], t[a]) not in S:
                return False
        elif t[a] != PAD:
            return False
    return True


def sections(R, S, v, q):
    """The dependent functions prod_{a active} {b : S(q_a, b)}, as dicts on the active arguments."""
    active = [a for a in TWO if (v, a) in R]
    fibres = [[b for b in TWO if (q[a], b) in S] for a in active]
    return [dict(zip(active, ch)) for ch in itertools.product(*fibres)]


def pad_table(R, v, d):
    return tuple(d[a] if (v, a) in R else PAD for a in TWO)


def main():
    out = [f"Python {platform.python_version()}", ""]
    tables_W = list(itertools.product((0, 1, PAD), repeat=2))
    n_params = n_pi = n_sigma = n_round = n_empty_dom = n_empty_cod = 0
    fails = 0
    n_valid_params = 0
    for R in RELS:
        for S in RELS:
            for v in TWO:
                for q in tables_W:
                    n_params += 1
                    ok = valid_param(R, v, q)
                    n_valid_params += ok
                    secs = sections(R, S, v, q) if ok else []
                    padded = {pad_table(R, v, d) for d in secs}
                    for t in tables_W:          # entries in Y + {pad}
                        n_pi += 1
                        if pi_local(R, S, v, q, t) != (t in padded):
                            fails += 1
                    for a in TWO:
                        for b in TWO:
                            n_sigma += 1
                            local = ok and (v, a) in R and q[a] != PAD and (q[a], b) in S
                            direct = ok and a in [x for x in TWO if (v, x) in R] and b in [y for y in TWO if (q[a], y) in S]
                            if local != direct:
                                fails += 1
                    if ok:
                        active = [a for a in TWO if (v, a) in R]
                        for d in secs:
                            n_round += 1
                            t = pad_table(R, v, d)
                            back = {a: t[a] for a in active}          # application at each admitted argument
                            if back != d or pad_table(R, v, back) != t or not pi_local(R, S, v, q, t):
                                fails += 1
                        if not active:
                            n_empty_dom += 1
                            if padded != {(PAD, PAD)}:
                                fails += 1
                        if any(not [b for b in TWO if (q[a], b) in S] for a in active):
                            n_empty_cod += 1
                            if padded:
                                fails += 1
    out.append(f"relations R: {len(RELS)}; relations S: {len(RELS)}; parameter candidates {n_params} "
               f"(valid {n_valid_params})")
    out.append(f"Pi membership comparisons {n_pi}; Sigma comparisons {n_sigma}; lambda/app padding round trips {n_round}")
    out.append(f"valid empty-domain Pi cases {n_empty_dom}; valid parameter cases with an active empty codomain {n_empty_cod}")

    # names and two successive substitutions
    maps = list(itertools.product(TWO, repeat=2))     # a map from a two-point set, as (image of 0, image of 1)
    n_names = n_sub = 0
    for R in RELS:
        for rho in maps:
            admitted = [(g, a) for g in TWO for a in TWO if (rho[g], a) in R]
            for vals in itertools.product(TWO, repeat=len(admitted)):
                beta = dict(zip(admitted, vals))
                n_names += 1

                def pack(rho_, beta_):
                    return tuple((rho_[g], tuple(beta_[(g, a)] if (rho_[g], a) in R else PAD for a in TWO)) for g in TWO)
                n = pack(rho, beta)
                for sigma in maps:
                    rho_s = tuple(rho[sigma[d]] for d in TWO)
                    beta_s = {(d, a): beta[(sigma[d], a)] for d in TWO for a in TWO if (rho_s[d], a) in R}
                    n_s = pack(rho_s, beta_s)
                    first = n_s == tuple(n[sigma[d]] for d in TWO)
                    for tau in maps:
                        rho_st = tuple(rho_s[tau[e]] for e in TWO)
                        beta_st = {(e, a): beta_s[(tau[e], a)] for e in TWO for a in TWO if (rho_st[e], a) in R}
                        n_st = pack(rho_st, beta_st)
                        n_sub += 1
                        if not (first and n_st == tuple(n[sigma[tau[e]]] for e in TWO)
                                and n_st == tuple(n_s[tau[e]] for e in TWO)):
                            fails += 1
    out.append(f"names (R, rho, beta): {n_names}; with the 16 relations S: {n_names * len(RELS)}; "
               f"comparisons over (R, rho, beta, sigma, tau): {n_sub}; over (R, S, rho, beta, sigma, tau): {n_sub * len(RELS)}")

    # discrete identity
    n_refl = n_paths = 0
    for R in RELS:
        for v in TWO:
            for a in TWO:
                for b in TWO:
                    if (v, a) in R and (v, b) in R:
                        admits = a == b
                        n_paths += admits
                        if a == b:
                            n_refl += 1
    out.append(f"discrete identity: refl instances (R, v, a) {n_refl}; admitted path codes (R, v, a, b, *) {n_paths}")

    # H8-9's two C2 cases
    ext = []
    for a in (0, 1):
        E = [(g, k) for g in TWO for k in TWO]
        mul = lambda p, q, a=a: ((p[0] + q[0]) % 2, (p[1] + q[1] + a * ((p[0] + q[0]) // 2)) % 2)
        triples = sum(1 for p in E for q in E for r in E)
        assert all(mul(mul(p, q), r) == mul(p, mul(q, r)) for p in E for q in E for r in E)
        splits = sum(1 for s1 in TWO if mul((1, s1), (1, s1)) == (0, 0))
        ext.append((triples, splits))
    out.append(f"C2 extensions (a = 0, 1): associativity triples {[e[0] for e in ext]}; splittings {[e[1] for e in ext]}")
    out.append(f"failed assertions: {fails}")

    out.append("")
    out.append("## Comparison with H8-10 as posted")
    rep = [
        ("relations R and S", [16, 16], [len(RELS), len(RELS)]),
        ("parameter candidates", 4608, n_params),
        ("Pi membership comparisons", 41472, n_pi),
        ("Sigma comparisons", 18432, n_sigma),
        ("lambda/app padding round trips", 1280, n_round),
        ("valid empty-domain Pi cases", 128, n_empty_dom),
        ("valid parameter cases with active empty codomain", 304, n_empty_cod),
        ("comparisons across names and two substitutions", 92672, n_sub * len(RELS)),
        ("discrete identity path/refl instances", 32, n_refl),
        ("C2 associativity triples each", [64, 64], [e[0] for e in ext]),
        ("C2 splittings split / nonsplit", [2, 0], [e[1] for e in ext]),
        ("all assertions passed", 0, fails),
    ]
    for label, reported, got in rep:
        out.append(f"{'OK      ' if reported == got else 'DIFFERS '} {label}: reported {reported}; computed {got}")
    print("\n".join(out))


if __name__ == "__main__":
    main()
