"""Print `module<TAB>declaration` for every declaration recorded in the main build's .ilean files.

Standard library only. Run as: python3 -I maindecls.py BUILD_LIB_DIR
"""
import json
import os
import sys


def main(argv):
    root = argv[1]
    for lib in ("TranscendentalSyntax", "Calibration", "Experiments"):
        base = os.path.join(root, lib)
        for dirpath, _, files in os.walk(base):
            for fn in sorted(files):
                if not fn.endswith(".ilean"):
                    continue
                path = os.path.join(dirpath, fn)
                with open(path, encoding="utf-8") as f:
                    data = json.load(f)
                mod = data.get("module", "")
                for name in data.get("decls", {}):
                    print(f"{mod}\t{name}")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
