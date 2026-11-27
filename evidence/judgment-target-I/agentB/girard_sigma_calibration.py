"""Agent B, target I (preparation for I(b)): Girard's first-order example as stellar unions.

Source: Girard, Transcendental syntax III (2018), section 5, pp. 15-18: relays (5.2, p. 16), the
ordeal of a universal quantifier (5.3, p. 16), the mould of sigma = beta (x) beta (5.4, p. 17) and the
ordeal of an existential quantifier (5.5, p. 18). Conventions of TS I (2016), sections 3.2-3.3, p. 10.

DATA ONLY. Agent B did not evaluate any union (the brief forbids running the experiment). Every
outcome in PREDICTIONS is a hypothesis. run_r00() is provided for the coordinator; it uses agent
M's R00 evaluator in the same way as next-phase-2/mainchecks/recombine.py.

Encoding into the localised model (sites, signs, payloads; agent M's tuple format):
- Girard's location p_X or q_X is the site 'pX' or 'qX'. Sub-locations are payloads.
- Colours (decoded from the greyscale PDF, legends on pp. 12 and 17): magenta = light box,
  green = framed light box, yellow = mid-grey box, blue = framed mid-grey box, cyan = black box,
  red = framed black box. Pairs become signs at a site: blue +1 / yellow -1 (p-sites), green +1 /
  magenta -1 (q-sites). TS II p. 6: green, blue and red are additive (conclusions), magenta,
  yellow and cyan subtractive (premises).
- Inner colours grn(.) and mag(.) are plain unary payload symbols.
- Uncoloured rays are plain rays (padding): they never link.
- The shorthand abc = a.(b.c) of p. 16 is right-nested 'dot'.

Departures from the printed text (each is a choice of agent B, labelled in the report):
- D2: the mosaic stars of p. 18 (cyan/red) are omitted: the printed mould has no mosaic rays
  (p. 17), so they would be isolated stars, hence extra classes under a one-class pole.
- D3: incoherent or weighted sums are replaced by deterministic variants, one per summand: the
  mould's 3/5 par_L + 4/5 par_R (p. 17), the duplicated alpha~ stars of the forall-tensor and
  forall-par switches and the coherent duplicates of forall-Id (pp. 16-17).
- D4: the mould's addresses come in two readings. 'printed' is x.(d.(l.y)) as on p. 17.
  'emended' is (l.x).(d.y). Agent B's hand trace finds that only the emended reading composes
  with the relays of p. 16 (see the report).
- K-mould for sigma = beta (the control) is agent B's analogue of p. 17 for a one-leaf individual;
  it is not printed.
- 'reduced' existential switch: [-qA(x), +qEx(x)] without the complementarity test (no d-branch,
  no identity link). Agent B's simplification, to isolate duplication.
"""

# ---------------------------------------------------------------- terms and rays (agent M format)


def V(n):
    return ('v', n)


def K(n):
    return ('f', n, ())


def dot(a, b):
    return ('f', 'dot', (a, b))


def seq(*ts):
    """Right-nested dot: seq(a, b, c) = a.(b.c), Girard's abc."""
    t = ts[-1]
    for a in reversed(ts[:-1]):
        t = dot(a, t)
    return t


def grn(t):
    return ('f', 'grn', (t,))


def mag(t):
    return ('f', 'mag', (t,))


def ray(sign, site, payload):
    return ('s', sign, site, payload)


def plain(t):
    return ('p', t)


x, y, u, w, z = V('x'), V('y'), V('u'), V('w'), V('z')
l, r, c, d = K('l'), K('r'), K('c'), K('d')
ANCHOR = plain(K('anchor'))

# ---------------------------------------------------------------- the mould (TS III p. 17)


def mould_beta():
    """Control: sigma = beta (agent B's one-leaf analogue of p. 17)."""
    G = [[ray(+1, 'pb', grn(seq(x, d, y))), ray(+1, 'pa', grn(dot(x, y)))],
         [ray(+1, 'pa', mag(dot(x, y))), ray(+1, 'pb', mag(seq(x, d, y)))]]
    Gt = [[ray(+1, 'pbt', grn(seq(x, d, y))), ray(+1, 'pat', grn(dot(x, y)))],
          [ray(+1, 'pat', mag(dot(x, y))), ray(+1, 'pbt', mag(seq(x, d, y)))]]
    return G + Gt


def _use(side, reading):
    """Address of the l- or r-use of beta inside sigma, at beta's d-branch."""
    if reading == 'printed':
        return seq(x, d, side, y)          # x.(d.(l.y)) as printed on p. 17
    if reading == 'emended':
        return dot(dot(side, x), dot(d, y))  # (l.x).(d.y), agent B's emendation
    raise ValueError(reading)


def mould_tensor(reading='emended', gt_choice='L'):
    """sigma = beta (x) beta (p. 17): G, and one deterministic summand of G~ (D3)."""
    G1 = [ray(+1, 'pb', grn(_use(l, reading))), ray(+1, 'pb', grn(_use(r, reading))),
          ray(+1, 'pa', grn(dot(x, y)))]
    G2 = [ray(+1, 'pa', mag(dot(x, y))), ray(+1, 'pb', mag(seq(x, d, y)))]
    keep, drop = (l, r) if gt_choice == 'L' else (r, l)
    P1 = [ray(+1, 'pbt', grn(_use(keep, reading))), ray(+1, 'pat', grn(dot(x, y)))]
    P2 = [ray(+1, 'pbt', grn(_use(drop, reading)))]
    Gt2 = [ray(+1, 'pat', mag(dot(x, y))), ray(+1, 'pbt', mag(seq(x, d, y)))]
    return [G1, G2, P1, P2, Gt2]


def mould_tensor_wrong_connective(reading='emended'):
    """Negative control N2: G~ built for beta~ (x) beta~ instead of beta~ par beta~."""
    G1 = [ray(+1, 'pb', grn(_use(l, reading))), ray(+1, 'pb', grn(_use(r, reading))),
          ray(+1, 'pa', grn(dot(x, y)))]
    G2 = [ray(+1, 'pa', mag(dot(x, y))), ray(+1, 'pb', mag(seq(x, d, y)))]
    Gt1 = [ray(+1, 'pbt', grn(_use(l, reading))), ray(+1, 'pbt', grn(_use(r, reading))),
           ray(+1, 'pat', grn(dot(x, y)))]
    Gt2 = [ray(+1, 'pat', mag(dot(x, y))), ray(+1, 'pbt', mag(seq(x, d, y)))]
    return [G1, G2, Gt1, Gt2]


def mould_tensor_wrong_arity(reading='emended'):
    """Negative control N3: G for beta (x) beta, but G~ for beta~ (one use only)."""
    G1 = [ray(+1, 'pb', grn(_use(l, reading))), ray(+1, 'pb', grn(_use(r, reading))),
          ray(+1, 'pa', grn(dot(x, y)))]
    G2 = [ray(+1, 'pa', mag(dot(x, y))), ray(+1, 'pb', mag(seq(x, d, y)))]
    Gt = [[ray(+1, 'pbt', grn(seq(x, d, y))), ray(+1, 'pat', grn(dot(x, y)))],
          [ray(+1, 'pat', mag(dot(x, y))), ray(+1, 'pbt', mag(seq(x, d, y)))]]
    return [G1, G2] + Gt

# ---------------------------------------------------------------- the vehicle (blue)
# Premise |-^beta sigma par sigma~ for A = alpha par alpha~; alpha_1 is at path l of A, alpha~_1 at r.


def vehicle_generic():
    """The identity on the witness, not eta-expanded: one star (TS I p. 10)."""
    return [[ray(+1, 'pa1', x), ray(+1, 'pat1', x)]]


def vehicle_eta():
    """The identity on beta (x) beta, eta-expanded: one star per leaf of sigma."""
    return [[ray(+1, 'pa1', dot(l, x)), ray(+1, 'pat1', dot(l, x))],
            [ray(+1, 'pa1', dot(r, x)), ray(+1, 'pat1', dot(r, x))]]

# ---------------------------------------------------------------- the ordeal


def relays():
    """Explicit substitution (p. 16) for alpha_1 (path l) and alpha~_1 (path r); no exponentials."""
    Ra1 = [ray(-1, 'qa', grn(seq(x, c, l))), ray(+1, 'qa1', x)]    # magenta / green
    Ra2 = [ray(-1, 'pa1', x), ray(+1, 'qa', mag(seq(x, c, l)))]    # yellow / green
    Rt1 = [ray(-1, 'qat', grn(seq(x, c, r))), ray(+1, 'qat1', x)]
    Rt2 = [ray(-1, 'pat1', x), ray(+1, 'qat', mag(seq(x, c, r)))]
    return [Ra1, Ra2, Rt1, Rt2]


def formula_par(choice='L'):
    """The par switch of A = alpha par alpha~ (TS I p. 10): premises magenta, conclusion green."""
    if choice == 'L':
        return [[ray(-1, 'qa1', x), ray(+1, 'qA', x)], [ray(-1, 'qat1', x)]]
    return [[ray(-1, 'qat1', x), ray(+1, 'qA', x)], [ray(-1, 'qa1', x)]]


def exists_bridges():
    """p. 18, first line: yellow/green and magenta/yellow."""
    E1 = [ray(-1, 'pa', grn(seq(x, c, y))), ray(+1, 'qa', grn(seq(x, c, y)))]
    E2 = [ray(-1, 'qa', mag(seq(x, c, y))), ray(-1, 'pa', mag(seq(x, c, y)))]
    E3 = [ray(-1, 'pat', grn(seq(x, c, y))), ray(+1, 'qat', grn(seq(x, c, y)))]
    E4 = [ray(-1, 'qat', mag(seq(x, c, y))), ray(-1, 'pat', mag(seq(x, c, y)))]
    return [E1, E2, E3, E4]


def exists_switch(choice):
    """p. 18: the four-ary switch with the identity link restricted to x.d.y, or 'reduced'."""
    if choice == 'reduced':
        return [[ray(-1, 'qA', x), ray(+1, 'qEx', x)]]
    tail = {'dd': seq(x, d, d), 'dx': seq(x, d, x)}[choice[1:]]
    main_site, other_site = ('pa', 'pat') if choice[0] == 'L' else ('pat', 'pa')
    main = [ray(-1, 'qA', x), ray(-1, main_site, grn(tail)), ray(+1, 'qEx', x)]
    other = [ray(-1, other_site, grn(tail))]
    ident = [ray(-1, 'pa', mag(seq(x, d, y))), ray(-1, 'pat', mag(seq(x, d, y)))]
    return [main, other, ident]


def forall_frame():
    """[ q_B(x) / q_forall(x) ] (p. 16) and the conclusion star [ q / p ] (TS I p. 10)."""
    Fa = [ray(-1, 'qEx', x), ray(+1, 'qAll', x)]
    Con = [ray(-1, 'qAll', x), plain(('f', 'pAll', (x,)))]
    return [Fa, Con]


def forall_bridges():
    """p. 16: magenta/yellow and yellow/green, at beta's d-branch."""
    B1 = [ray(-1, 'qb', grn(seq(x, d, y))), ray(-1, 'pb', grn(seq(x, d, y)))]
    B2 = [ray(-1, 'pb', mag(seq(x, d, y))), ray(+1, 'qb', mag(seq(x, d, y)))]
    B3 = [ray(-1, 'qbt', grn(seq(x, d, y))), ray(-1, 'pbt', grn(seq(x, d, y)))]
    B4 = [ray(-1, 'pbt', mag(seq(x, d, y))), ray(+1, 'qbt', mag(seq(x, d, y)))]
    return [B1, B2, B3, B4]


def _par_on(site, choice):
    """A deterministic par position at a q-site (D3): keep one premise, terminate the other."""
    keep, drop = (l, r) if choice == 'L' else (r, l)
    return [[ray(-1, site, mag(dot(dot(keep, x), y))), ray(+1, site, grn(dot(x, y)))],
            [ray(-1, site, mag(dot(dot(drop, x), y)))]]


def _tensor_on(site):
    return [[ray(-1, site, mag(dot(dot(l, x), y))), ray(-1, site, mag(dot(dot(r, x), y))),
             ray(+1, site, grn(dot(x, y)))]]


def forall_switch(choice):
    """p. 16: 'Id' (without its coherent duplicates), 'TL'/'TR' (forall-tensor, beta~ par L/R),
    'PL'/'PR' (forall-par, beta par L/R, beta~ tensor)."""
    if choice == 'Id':
        return [[ray(-1, 'qb', mag(dot(x, y))), ray(+1, 'qb', grn(dot(x, y)))],
                [ray(-1, 'qbt', mag(dot(x, y))), ray(+1, 'qbt', grn(dot(x, y)))]]
    if choice in ('TL', 'TR'):
        return _tensor_on('qb') + _par_on('qbt', choice[1])
    if choice in ('PL', 'PR'):
        return _par_on('qb', choice[1]) + _tensor_on('qbt')
    raise ValueError(choice)

# ---------------------------------------------------------------- unions


def union(mould, vehicle, beta_sw='Id', a_sw='L', ex_sw='reduced'):
    return (mould + vehicle + relays() + formula_par(a_sw) + exists_bridges()
            + exists_switch(ex_sw) + forall_frame() + forall_bridges() + forall_switch(beta_sw))


def sites(X):
    return {ry[2] for star in X for ry in star if ry[0] == 's'}


def cases():
    """Named calibration unions. K: Girard's example and its control; N: negative controls."""
    out = {
        'K0 control sigma=beta, Id, reduced, par L': union(mould_beta(), vehicle_generic()),
        'K0r control sigma=beta, Id, reduced, par R': union(mould_beta(), vehicle_generic(), a_sw='R'),
        'K1 sigma=b(x)b emended, Id, reduced, par L, eta': union(mould_tensor('emended'), vehicle_eta()),
        'K1g same, generic vehicle': union(mould_tensor('emended'), vehicle_generic()),
        'K2 sigma=beta, forall-tensor (par L on beta~), reduced': union(mould_beta(), vehicle_generic(), beta_sw='TL'),
        'K3 sigma=beta, Id, exists Ldd with identity link': union(mould_beta(), vehicle_generic(), ex_sw='Ldd'),
        'N1 sigma=b(x)b PRINTED, Id, reduced, par L, eta': union(mould_tensor('printed'), vehicle_eta()),
        'N2 wrong connective in G~, Id, reduced, par L': union(mould_tensor_wrong_connective(), vehicle_eta()),
        'N3 wrong arity in G~, Id, reduced, par R': union(mould_tensor_wrong_arity(), vehicle_eta(), a_sw='R'),
    }
    # K4: the full grid for sigma = beta (x) beta, emended reading.
    for bs in ('Id', 'TL', 'TR', 'PL', 'PR'):
        for a in ('L', 'R'):
            for ex in ('reduced', 'Ldd', 'Ldx', 'Rdd', 'Rdx'):
                for gt in ('L', 'R'):
                    for veh, vname in ((vehicle_eta(), 'eta'), (vehicle_generic(), 'gen')):
                        out['K4 %s par%s %s Gt%s %s' % (bs, a, ex, gt, vname)] = union(
                            mould_tensor('emended', gt), veh, beta_sw=bs, a_sw=a, ex_sw=ex)
    return out

# ---------------------------------------------------------------- micro-cases for the mechanisms
# |- ?X^, X (x) X with TS I's addresses (section 5.3, p. 16): dereliction t.d, contraction t.(l.u)
# and t.(r.u). Member sign at the leaves: - at e (X^ under ?), + at a1, a2. The test holds a generic
# ?-terminator (TS I's [ q_A(x.y) ] in the right switch of the ?-connective, p. 17) and an anchored
# tensor star joining a1 and a2.


def copy_member_good():
    return [[ray(-1, 'e', seq(x, l, d)), ray(+1, 'a1', x)],
            [ray(-1, 'e', seq(x, r, d)), ray(+1, 'a2', x)]]


def copy_member_bad():
    """Two derelictions of the same copy, no contraction: not deterministic in TS I's sense."""
    return [[ray(-1, 'e', dot(x, d)), ray(+1, 'a1', x)],
            [ray(-1, 'e', dot(x, d)), ray(+1, 'a2', x)]]


def copy_test():
    terminator = [ray(+1, 'e', dot(z, w))]               # designated / reusable in (i)
    tensor = [ray(-1, 'a1', u), ray(-1, 'a2', u), ANCHOR]
    return [terminator, tensor]


MICRO = {
    'F1 good copy': copy_member_good() + copy_test(),
    'F1 bad copy': copy_member_bad() + copy_test(),
}

# ---------------------------------------------------------------- predictions (all hypotheses)

PREDICTIONS = {
    'K0': 'R00: in the universe (every ray has one partner); one path of 24 stars; one class; '
          'residual = the plain conclusion ray. (i), (ii): the same.',
    'K0r': 'as K0.',
    'K1': 'R00: outside (Ra2, Rt2, B1, B3 have two partners). (i)/(ii): one forced tree; one class.',
    'K1g': 'R00: outside (B1, B3). (i)/(ii): one class; the generic vehicle is used twice.',
    'K2': 'R00: outside (B2, B4: the instantiation duplicates, as in PI-anchor). (i)/(ii): one class.',
    'K3': 'R00: outside (G1, G2 used on the c- and d-branches). (i)/(ii): one class.',
    'K4': '(i)/(ii): one class for every switching and both vehicles. R00: outside for all.',
    'N1': 'R00: outside. (i)/(ii): no class (static saturation forces links whose instances fail).',
    'N2': '(i)/(ii): a solvable diagram cycle, so infinitely many classes. Fails. (iii): the '
          'cycle uses each repeated star at distinct addresses, so it is coherent while its covers '
          'are not: exactly one (cyclic) class, so it PASSES unless the pole asks for a tree.',
    'N3': '(i)/(ii): one class whose residual has two conclusion rays. Passes a one-class pole; '
          'fails the strict anchored pole (two anchors) and Girard\'s normal-form criterion.',
    'F1': 'R00: both outside (the terminator has two partners). (i): both pass. (ii): the bad '
          'member is excluded (its two rays at e unify). (iii): the bad member has no class.',
}

# What each evaluator variant must implement (agent B's sketches; see the report).
MECHANISMS = {
    'R00': 'agent M stellar.evaluate: H3, static saturation, one class.',
    '(i)': 'H3 dropped for the rays of designated stars (here: every star with a multi-partner '
           'ray); diagrams ray-injective, statically saturated, correct; Lemma D no longer applies, '
           'so classes need a bounded search (forced growth: link each free port to its partners).',
    '(ii)': '(i) with H3 replaced by determinism: rays of one sign at one site pairwise '
            'non-unifiable (TS I/II); classes counted up to re-addressing of copy constants.',
    '(iii)': 'uses of one star are coherent iff their instances differ on the copy slot (TS II '
             'p. 2, ideals of forbidden substitutions); diagrams must be cliques.',
}


def run_r00(cover_degree=3):
    """For the coordinator: R00 verdicts with agent M's evaluator. NOT RUN BY AGENT B."""
    import os
    import sys
    M = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'foundational', 'agentM')
    sys.path.insert(0, M)
    from stellar import evaluate
    allcases = dict(cases())
    allcases.update(MICRO)
    for name, X in allcases.items():
        V_ = evaluate(X, sites(X), cover_degree)
        print(name, '| amop:', V_.amop, '| finite:', V_.finite, '| classes:', V_.classes,
              V_.comp_info)


if __name__ == '__main__':
    run_r00()
