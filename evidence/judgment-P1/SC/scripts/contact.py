"""Tile binary PGM (P5) page renders into one grayscale PNG contact sheet.

Usage: python3 -I contact.py <out.png> <cols> <in1.pgm> [<in2.pgm> ...]
Standard library only (zlib + struct).
"""
import struct
import sys
import zlib


def read_pgm(path):
    with open(path, "rb") as fh:
        data = fh.read()
    # header: P5 <w> <h> <maxval> single whitespace, then raster
    parts = []
    i = 0
    while len(parts) < 4:
        while data[i:i + 1].isspace():
            i += 1
        if data[i:i + 1] == b"#":
            while data[i:i + 1] not in (b"\n", b""):
                i += 1
            continue
        j = i
        while not data[j:j + 1].isspace():
            j += 1
        parts.append(data[i:j])
        i = j
    i += 1
    if parts[0] != b"P5":
        raise SystemExit("not a binary PGM: %s" % path)
    w, h, mx = int(parts[1]), int(parts[2]), int(parts[3])
    if mx > 255:
        raise SystemExit("16-bit PGM not supported")
    return w, h, data[i:i + w * h]


def write_png(path, w, h, rows):
    raw = b"".join(b"\x00" + r for r in rows)

    def chunk(tag, body):
        c = struct.pack(">I", len(body)) + tag + body
        return c + struct.pack(">I", zlib.crc32(tag + body) & 0xFFFFFFFF)

    png = b"\x89PNG\r\n\x1a\n"
    png += chunk(b"IHDR", struct.pack(">IIBBBBB", w, h, 8, 0, 0, 0, 0))
    png += chunk(b"IDAT", zlib.compress(raw, 9))
    png += chunk(b"IEND", b"")
    with open(path, "wb") as fh:
        fh.write(png)


def main():
    out, cols = sys.argv[1], int(sys.argv[2])
    pages = [read_pgm(p) for p in sys.argv[3:]]
    pw = max(p[0] for p in pages)
    ph = max(p[1] for p in pages)
    gap = 6
    n = len(pages)
    nrows = (n + cols - 1) // cols
    W = cols * pw + (cols - 1) * gap
    H = nrows * ph + (nrows - 1) * gap
    canvas = [bytearray(b"\x80" * W) for _ in range(H)]
    for k, (w, h, px) in enumerate(pages):
        r, c = divmod(k, cols)
        x0, y0 = c * (pw + gap), r * (ph + gap)
        for y in range(h):
            canvas[y0 + y][x0:x0 + w] = px[y * w:(y + 1) * w]
    write_png(out, W, H, [bytes(r) for r in canvas])


if __name__ == "__main__":
    main()
