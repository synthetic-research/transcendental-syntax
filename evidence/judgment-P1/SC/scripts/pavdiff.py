"""Word-level diff of the main body of Pavaux's two versions (arXiv v1 vs CSL 2017).

Usage: python3 -I pavdiff.py <arxiv-plain.txt> <csl-plain.txt> <start-marker> <end-marker-arxiv> <end-marker-csl>
Prints every differing chunk with a few words of context.  Standard library only.
"""
import difflib
import re
import sys


def body(path, start, end):
    with open(path, encoding="utf-8", errors="replace") as fh:
        t = fh.read()
    i = t.find(start)
    j = t.find(end, i + 1)
    if i < 0 or j < 0:
        raise SystemExit("marker not found in %s: %r %r (%d, %d)" % (path, start, end, i, j))
    t = t[i:j]
    # drop running heads, page numbers and the CSL banner lines
    lines = []
    for ln in t.splitlines():
        s = ln.strip()
        if re.fullmatch(r"\d{1,2}", s):
            continue
        if re.fullmatch(r"(34:\d+\s+Inductive and Functional Types in Ludics|A\. Pavaux\s+34:\d+|CSL 2017)", s):
            continue
        lines.append(s)
    t = " ".join(lines)
    t = t.replace("­", "")
    t = re.sub(r"-\s+(?=[a-z])", "", t)  # re-join hyphenated words
    return t.split()


def main():
    a_path, c_path, start, end_a, end_c = sys.argv[1:6]
    a = body(a_path, start, end_a)
    c = body(c_path, start, end_c)
    sm = difflib.SequenceMatcher(a=a, b=c, autojunk=False)
    n = 0
    for tag, i1, i2, j1, j2 in sm.get_opcodes():
        if tag == "equal":
            continue
        n += 1
        ctx_a = " ".join(a[max(0, i1 - 8):i1])
        print("--- chunk %d (%s) after: ...%s" % (n, tag, ctx_a))
        print("    arXiv: %s" % " ".join(a[i1:i2]))
        print("    CSL  : %s" % " ".join(c[j1:j2]))
    print("total differing chunks: %d; words arXiv %d, CSL %d; ratio %.4f" % (n, len(a), len(c), sm.ratio()))


if __name__ == "__main__":
    main()
