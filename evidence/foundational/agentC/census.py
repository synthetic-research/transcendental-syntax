"""Census of accepted configurations per (pole, local test, test family), n <= NMAX.

Records, per regime: the inhabited (delta, profile, E) signatures; whether the sw and wit families
accept the same configurations; and checks the family theorems' predictions.
Output: a pickle of the per-sequent acceptance data for later scripts, and a printed summary.
"""
import sys, pickle
sys.path.insert(0, sys.argv[1])
from regcore import *

NMAX = int(sys.argv[2])
OUT = sys.argv[3]

data = {}  # (seq) -> list of (P, prof_sw, prof_w)
for n in range(1, NMAX + 1):
    for seq in sequents(n):
        Tsw = seq_tests(seq, 'sw')
        Tw = seq_tests(seq, 'wit')
        rows = []
        for P in set_partitions(n):
            rows.append((P, profile(P, Tsw, n), profile(P, Tw, n)))
        data[seq] = rows

with open(OUT, 'wb') as f:
    pickle.dump(data, f)

# ---- summary: sw vs wit acceptance per pole ----
print("== sw vs wit: configurations accepted by one family and not the other ==")
for pole in POLES:
    only_sw = only_w = 0
    ex = None
    for seq, rows in data.items():
        for (P, psw, pw) in rows:
            a, b = accepted(psw, pole), accepted(pw, pole)
            if a and not b:
                only_sw += 1
                if ex is None:
                    ex = (seq, P, sorted(psw), sorted(pw))
            if b and not a:
                only_w += 1
    print(f"{pole:8s}: accepted by sw only: {only_sw}; by wit only: {only_w}")
    if ex:
        seq, P, psw, pw = ex
        print("   first example:", show_seq(seq), [sorted(b) for b in P], "sw-profile", psw, "wit-profile", pw)

# ---- inhabited signatures ----
print()
print("== inhabited (delta, c, b1, E) per pole and local test (family sw), n <=", NMAX, "==")
for pole in POLES:
    for loc in LOCAL:
        sigs = set()
        for seq, rows in data.items():
            d = seq_delta(seq)
            for (P, psw, pw) in rows:
                if LOCAL[loc](P) and accepted(psw, pole):
                    sigs.add((d, tuple(sorted(psw)), excess(P)))
        dvals = sorted({s[0] for s in sigs})
        print(f"{pole:8s} {loc:5s}: #signatures={len(sigs)} delta range={dvals[:3]}...{dvals[-3:]}")

# ---- theorem checks ----
print()
print("== theorem checks (both families) ==")
viol = {k: 0 for k in ['A_beta0_S1_d0', 'B_binary_delta', 'C_conn_beta_S1_d0', 'D_S1_kappa_bound',
                       'E_even_delta_even', 'F_rank1_S1_d0']}
for seq, rows in data.items():
    d = seq_delta(seq)
    n = seq_n(seq)
    kt = seq_kt(seq)
    for (P, psw, pw) in rows:
        kap = len(P) - kt
        E = excess(P)
        for prof in (psw, pw):
            s1 = LOCAL['S1'](P)
            # A: beta1 = 0 against every test, S1, delta = 0  =>  every test a tree, all cells binary
            if s1 and d == 0 and all(b == 0 for (c, b) in prof):
                if not (all(c == 1 for (c, b) in prof) and all(len(x) == 2 for x in P)):
                    viol['A_beta0_S1_d0'] += 1
            # B: all cells binary  =>  delta = 2(kappa - 1)
            if all(len(x) == 2 for x in P) and d != 2 * (kap - 1):
                viol['B_binary_delta'] += 1
            # C: connected with beta1 = b against every test, S1, delta = 0  =>  E = 2b
            if s1 and d == 0 and all(c == 1 for (c, b) in prof):
                for (c, b) in prof:
                    if E != 2 * b:
                        viol['C_conn_beta_S1_d0'] += 1
            # D: S1  =>  kappa <= 1 + delta/2
            if s1 and 2 * kap > 2 + d:
                viol['D_S1_kappa_bound'] += 1
            # E: even cells  =>  delta even
            if LOCAL['even'](P) and d % 2 != 0:
                viol['E_even_delta_even'] += 1
            # F: beta1 = 1 against every test, S1, delta = 0  =>  (c = 1, E = 2) or (c = 2, E = 0)
            if s1 and d == 0 and all(b == 1 for (c, b) in prof):
                for (c, b) in prof:
                    if not ((c == 1 and E == 2) or (c == 2 and E == 0)):
                        viol['F_rank1_S1_d0'] += 1
print(viol)
