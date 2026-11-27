"""f(n): largest family of distinct nonempty subsets of an n-set in which no member is the
disjoint union of two or more other members (main-session check of review 24's reduction)."""
import itertools, sys

def bad(fam):
    s = set(fam)
    for A in fam:
        others = [B for B in fam if B != A and (B & A) == B]   # proper subsets of A in fam
        # is A a disjoint union of >= 2 members of 'others'?  search exact covers of A
        def cover(rem, start):
            if rem == 0:
                return True
            for i in range(start, len(others)):
                B = others[i]
                if (B & rem) == B and cover(rem & ~B, i + 1):
                    return True
            return False
        for i, B in enumerate(others):
            if B != A and cover(A & ~B, i + 1) and (A & ~B) != 0:
                return True
    return False

def f(n):
    subsets = list(range(1, 2 ** n))
    best = 0; arg = None
    # brute force by decreasing size
    for size in range(len(subsets), 0, -1):
        for fam in itertools.combinations(subsets, size):
            if not bad(fam):
                return size, fam
    return 0, ()

for n in range(1, 5):
    size, fam = f(n)
    print(n, size, [bin(x)[2:].zfill(n) for x in fam])
