"""Split a pdftotext output (pages separated by form feeds) into one file per page.

Usage: python3 -I splitpages.py <text-file> <out-prefix>
Writes <out-prefix>-p<NNN>.txt for each page, and prints a short index
(page number, first non-empty line) to stdout.
"""
import sys


def main():
    src, prefix = sys.argv[1], sys.argv[2]
    with open(src, encoding="utf-8", errors="replace") as fh:
        data = fh.read()
    pages = data.split("\f")
    for i, page in enumerate(pages, start=1):
        if not page.strip():
            continue
        with open(f"{prefix}-p{i:03d}.txt", "w", encoding="utf-8") as out:
            out.write(page)
        first = next((ln.strip() for ln in page.splitlines() if ln.strip()), "")
        print(f"{i:3d}  {first[:90]}")


if __name__ == "__main__":
    main()
