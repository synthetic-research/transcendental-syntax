#!/usr/bin/env python3
"""Read-only Lean module dependency census; no imports, roles or files are modified.

Run from anywhere: python3 scripts/report_module_coupling.py

Uses the same Lean-header parser as CI's import-boundary checker rather than
inventing another interpretation of Lean imports.
"""
from collections import Counter
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / ".github" / "scripts"))
from check_import_boundary import imports  # noqa: E402

LIBRARIES = ("TranscendentalSyntax", "Calibration", "Experiments")
AGGREGATES = frozenset(LIBRARIES)
BRIDGE = "TranscendentalSyntax.BinaryUnifierCorrespondence"
SEEDS = (
    "TranscendentalSyntax.Syntax",
    "TranscendentalSyntax.Diagrams",
    "TranscendentalSyntax.UnderlyingEquations",
    "TranscendentalSyntax.Execution",
    "TranscendentalSyntax.Orthogonality",
    "TranscendentalSyntax.ContractionSequence",
    "TranscendentalSyntax.LogicalCorrectness",
)


def main() -> None:
    paths = [
        p
        for library in LIBRARIES
        for p in sorted((ROOT / library).rglob("*.lean"))
    ]
    paths += [ROOT / f"{name}.lean" for name in LIBRARIES]
    modules = {
        ".".join(p.relative_to(ROOT).with_suffix("").parts): p
        for p in paths
    }
    dependencies = {
        name: tuple(
            target
            for target in imports(path.read_text(encoding="utf-8"))
            if target in modules
        )
        for name, path in modules.items()
    }
    roles = {}
    for line in (ROOT / "docs" / "module-roles.tsv").read_text(
        encoding="utf-8"
    ).splitlines():
        if line and not line.startswith("#"):
            name, role, *rest = line.split("\t")
            roles[name] = (role, bool(rest and rest[0] == "root"))
    role_counts = Counter(role for role, _ in roles.values())
    root_imports = dependencies["TranscendentalSyntax"]
    inbound = Counter(
        target
        for source, targets in dependencies.items()
        if source not in AGGREGATES
        for target in targets
    )
    main_modules = sorted(
        name for name in modules
        if name.startswith("TranscendentalSyntax.")
        and not name.startswith("TranscendentalSyntax.FiniteModel.")
        and not name.startswith("TranscendentalSyntax.BinaryUnifier")
    )
    root_only = [
        name for name in main_modules
        if name in root_imports and inbound[name] == 0
    ]

    def closure(seed: str) -> set[str]:
        seen = set()
        pending = [seed]
        while pending:
            current = pending.pop()
            if current in seen or current not in modules:
                continue
            seen.add(current)
            pending.extend(dependencies[current])
        return seen

    print("# Read-only Lean module coupling census")
    print("Counts include every tracked .lean file in the three libraries.")
    print(f"Lean files (including aggregates): {len(modules)}")
    print(f"Module roles P/S/C/X: "
          f"{role_counts['P']}/{role_counts['S']}/"
          f"{role_counts['C']}/{role_counts['X']}")
    print(f"Direct primary root imports: {len(root_imports)}")
    print(f"Standalone unifier bridge imported by main root: "
          f"{BRIDGE in closure('TranscendentalSyntax')}")
    print(f"Primary modules imported only by the aggregate, "
          f"not directly by another project module: {len(root_only)}")
    print("These root-only modules are not dead code: they may be independent results.")
    print()
    print("## Example transitive dependency footprints")
    print("Module | Reachable project .lean modules (including itself)")
    for name in SEEDS:
        print(f"{name} | {len(closure(name))}")
    print()
    print("## Highest direct project-import fan-in, excluding aggregate roots")
    for name, count in sorted(inbound.items(), key=lambda x: (-x[1], x[0]))[:15]:
        print(f"{count:>3} {name}")
    print()
    print("## Largest source modules by bytes")
    for name in sorted(
        main_modules, key=lambda n: (-modules[n].stat().st_size, n)
    )[:12]:
        print(f"{modules[name].stat().st_size:>8} {name}")
    print()
    print("## Aggregate-only imports (sample, not removal candidates)")
    for name in root_only[:20]:
        print(name)


if __name__ == "__main__":
    main()
