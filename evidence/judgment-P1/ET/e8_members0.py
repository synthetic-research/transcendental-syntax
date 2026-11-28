"""e8 (gate E7, members layer): members of |- 0^bot, B of arbitrary shape (members0.members0: the
universe, since the sequent has no test), post-composed with RA members g : B -> C.  Under Ex0 every
composite is typed, located at {p: 0, q: C}, and in the universe alone, hence a member of
|- 0^bot, C; under freezing with VH's pad sorting some composites are untyped, hence not members.
=in identifies all members at an uninhabited domain, so =in is a congruence there.
Executor: my execution over vta.search (VB 12); typing and universe by vta.
"""
import os
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import et  # noqa: E402
import members0  # noqa: E402
from et import ONE, ZERO, TWO, Sum  # noqa: E402
from e1_ra import candidates  # noqa: E402


def located(R, sites):
    return all(r[0] == 'P' or r[2] in sites for s_ in R for r in s_)


def main():
    tot = dict(members=0, excluded=0, pairs=0, undefined=0, conceal_member=0, conceal_typed=0,
               conceal_located=0, freeze_typed_r00=0, freeze_typed_exempt=0, freeze_located=0)
    for B in [ONE, TWO, Sum(ONE, ZERO)]:
        mem, excl = members0.members0(B)
        tot['members'] += len(mem)
        tot['excluded'] += len(excl)
        for f, why in excl:
            key = 'excluded %s [%s]' % (et.vta.cstr(f), why)
            tot[key] = tot.get(key, 0) + 1
        for C in [ONE, TWO]:
            gs = [g for g in candidates(B, C, 2) if et.is_RA(g, B, C) and et.exhaustive(g, B)]
            TY = {'p': ZERO, 'q': C}
            for m in mem:
                for g in gs[:8]:
                    tot['pairs'] += 1
                    R0, i0 = et.compose(g, m, ZERO, B, C, mode='conceal')
                    R1, i1 = et.compose(g, m, ZERO, B, C, mode='freeze')
                    if R0 is None or R1 is None:
                        tot['undefined'] += 1
                        continue
                    R0, R1 = et.unlabel(R0), et.unlabel(R1)
                    tot['conceal_member'] += bool(members0.in_universe(R0, TY)[0])
                    tot['conceal_typed'] += et.vta.typed(R0, TY, True, True)
                    tot['conceal_located'] += located(R0, {'p', 'q'})
                    tot['freeze_typed_r00'] += et.vta.typed(R1, TY, True, True)
                    tot['freeze_typed_exempt'] += et.vta.typed(R1, TY, True, False)
                    tot['freeze_located'] += located(R1, {'p', 'q'})
    print('  %s' % tot)
    print('  (undefined: a cyclic correct saturated diagram or an overflow at VB 12; counted apart)')


if __name__ == '__main__':
    main()
