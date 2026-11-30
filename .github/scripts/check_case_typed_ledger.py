#!/usr/bin/env python3
"""Check the generated/supplied ledger of R_c⁺ against the built CaseTyped modules.

`docs/case-typed-ledger.tsv` keys every public declaration of the case-typed
regime R_c⁺ (`Experiments/CaseTyped/`, #58 C3) to the synthesis's §4: what is
supplied, what is generated, and its status in Lean (the plan,
issuecomment-7284732686, §4). It is a tab-separated table whose first line
that is not a comment is the header

    declaration  module  scope  kind  item  given  records  lean

and whose `#` lines are comments. `declaration` is a declaration's full name
without the prefix `TranscendentalSyntax.MLL.`, as `CaseTyped.PSh`.

The check fails if:
- a public declaration of a CaseTyped module is not listed, or a row names a
  declaration that is not one, or names it under another module, or twice;
- a value is outside its closed vocabulary: `scope` (base, sliced, empty,
  naturals, recursion, shared-input), `kind` (supplied, generated, support,
  calibration, target), `item` (the ids below, or `-`), `given` (`-`, or ids
  of the supplied vocabulary separated by commas, where `S0.*` stands for its
  whole family), `records` (`-`, or #58 comment ids) or `lean` (target,
  proved, hand);
- a row's scope is not its module's: modules under `Sliced/`, `Empty/`,
  `Naturals/` and `Recursion/` have those scopes, `InputEquality` has scope
  `shared-input`, and every other CaseTyped module is in the base;
- a supplied row's item is not a supplied id of its own scope, a generated or
  target row's item is not a generated id, or a supplied row gives a `given`;
- a row's `given` cites a supplied id that is not of the base, of the row's own
  scope, or of a scope that the row's scope declares as a dependency;
- a CaseTyped module imports a CaseTyped module outside its own scope, the
  base and its declared dependencies. So no base module imports an extension.

A declaration is public when it is not private and Lean did not generate it:
recursors, `casesOn`, `noConfusion`, `below`, `brecOn`, `sizeOf` lemmas,
`injEq`, equation lemmas, `match_` and `proof_` auxiliaries, the per-
constructor `elim`, `ctorIdx` and `ofNat`, structure constructors `mk`, names
with a component that starts with `_`, and derived instances `inst…`. The
constructors of inductive types and the fields of structures are public, and
are listed.

The declarations come from ListDeclarations.lean, as for the blueprint ledger:

    lake env lean --run .github/scripts/ListDeclarations.lean > declarations.tsv
    python3 .github/scripts/check_case_typed_ledger.py declarations.tsv

Usage: check_case_typed_ledger.py DECLARATIONS [LEDGER [REPO_ROOT]]
"""
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))

from check_import_boundary import HeaderError, imports  # noqa: E402

LEDGER = Path("docs/case-typed-ledger.tsv")
COLUMNS = ["declaration", "module", "scope", "kind", "item", "given", "records", "lean"]
PREFIX = "TranscendentalSyntax.MLL."
CASE_TYPED = "Experiments.CaseTyped"

# The scopes, the subtrees that hold them, and the scopes each one rests on.
SCOPE_DEPENDENCIES = {
    "base": (),
    "sliced": ("base",),
    "empty": ("base", "shared-input"),
    "naturals": ("base",),
    "recursion": ("base", "naturals", "shared-input"),
    "shared-input": ("base",),
}
SUBTREE_SCOPES = {"Sliced": "sliced", "Empty": "empty", "Naturals": "naturals",
                  "Recursion": "recursion", "InputEquality": "shared-input"}

# The synthesis's §4 (issuecomment-7240184179), one id per bullet, with the plan's
# additions (G0.*, the base results, and L.*, which are Lean-only), each with its scope.
# G0.roles, the role swaps of the transported sequent convention, is the review of #474's
# addition (issuecomment-7288615250, its P1 gate requirement).
SUPPLIED = {
    "S0.regime": "base", "S0.duality": "base", "S0.universe": "base", "S0.H3c": "base",
    "S0.interface": "base", "S0.sequent": "base", "S0.exec": "base", "S0.sorts": "base",
    "S0.pres": "base", "S0.psh": "base",
    "S1.syntax": "base", "S1.wire": "base", "S1.sl": "sliced",
    "S2.zero": "empty", "S2.RA": "empty", "S2.Ex0": "empty", "S2.wire0": "empty",
    "S2.in": "shared-input", "S2.res": "empty",
    "S3.N": "naturals", "S3.grid": "naturals", "S3.phi": "naturals",
    "S4.int": "recursion", "S4.SCT": "recursion", "S4.convB": "recursion",
    "S4.comp": "recursion", "S4.blocks": "recursion", "S4.folds": "recursion",
    "L.hMGU": "base", "L.encoding": "base",
}
GENERATED = {
    "G0.lemmaB", "G0.copoints", "G0.members", "G0.biorth", "G0.exhaustive", "G0.DDc", "G0.roles",
    "G1.rel", "G1.eqc", "G1.D4", "G1.comp", "G1.cmor",
    "G2.T0", "G2.notest", "G2.strict", "G2.absorb", "G2.FinSet", "G2.trilemma",
    "G3.Kleene", "G3.IC", "G3.exact", "G3.PM", "G3.noinit", "G3.U",
    "G4.J1J3", "G4.CIR", "G4.runs", "G4.fold", "G4.iso", "G4.obstr",
}
KINDS = ("supplied", "generated", "support", "calibration", "target")
LEAN = ("target", "proved", "hand")
RECORD = re.compile(r"[0-9]{6,}")

# Components that Lean generates for inductive types, structures, definitions and proofs.
GENERATED_COMPONENTS = {
    "rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "brecOn",
    "binductionOn", "ibelow", "sizeOf_spec", "injEq", "inj", "eq_def", "elim", "ctorIdx",
    "toCtorIdx", "ofNat", "ofNat_ctorIdx", "ctorElim", "ctorElimType", "mk", "splitter", "go",
    "eq", "induct", "mutual_induct", "fun_cases", "induct_unfolding",
}
AUXILIARY = re.compile(r"^(match|proof|eq|_.*)(_[0-9]+)*$")


def is_generated(name):
    """Whether Lean generated the declaration `name` (a full name)."""
    parts = name.split(".")
    if any(p.startswith("_") or p in GENERATED_COMPONENTS or AUXILIARY.match(p) for p in parts):
        return True
    local = name[len(PREFIX):] if name.startswith(PREFIX) else name
    return any(re.match(r"inst[A-Z]", p) for p in local.split("."))


def module_scope(module):
    """The scope of a CaseTyped module, from its place in the subtree."""
    parts = module.split(".")
    return SUBTREE_SCOPES.get(parts[2], "base") if len(parts) > 2 else "base"


def allowed_scopes(scope):
    return {scope, "base", *SCOPE_DEPENDENCIES.get(scope, ())}


def read_declarations(path):
    """The CaseTyped modules, and the public declarations of each, from ListDeclarations."""
    modules, public = set(), {}
    for line in Path(path).read_text(encoding="utf-8").splitlines():
        fields = line.split("\t")
        if len(fields) == 1 and fields[0]:
            if fields[0].startswith(CASE_TYPED + "."):
                modules.add(fields[0])
        elif len(fields) in (2, 3):
            module, name = fields[0], fields[1]
            if not module.startswith(CASE_TYPED + "."):
                continue
            if len(fields) == 3:
                if fields[2] != "private":
                    raise ValueError(f"{path}: unexpected line {line!r}")
                continue
            if not is_generated(name):
                public.setdefault(name, set()).add(module)
        elif line.strip():
            raise ValueError(f"{path}: unexpected line {line!r}")
    return modules, public


def full_name(declaration):
    return declaration if declaration.startswith("TranscendentalSyntax.") else PREFIX + declaration


def expand(token):
    """The supplied ids a `given` token stands for, or None if it names none."""
    if token.endswith(".*"):
        family = [i for i in SUPPLIED if i.startswith(token[:-1])]
        return family or None
    return [token] if token in SUPPLIED else None


def check_rows(rows, public, modules):
    """Problems among the ledger rows: (line number, message) pairs."""
    problems, seen = [], {}
    for number, row in rows:
        decl, module, scope, kind, item, given, records, lean = row
        name = full_name(decl)
        if name in seen:
            problems.append((number, f"`{decl}` is listed twice (also on line {seen[name]})"))
        seen.setdefault(name, number)
        if module not in modules:
            problems.append((number, f"module {module} is not a built CaseTyped module"))
        elif name not in public:
            problems.append((number, f"`{decl}` is not a public declaration of a CaseTyped module"))
        elif module not in public[name]:
            problems.append((number, f"`{decl}` is in {', '.join(sorted(public[name]))}, "
                             f"not in {module}"))
        if scope not in SCOPE_DEPENDENCIES:
            problems.append((number, f"scope {scope!r} is not in the vocabulary"))
        elif module.startswith(CASE_TYPED + ".") and scope != module_scope(module):
            problems.append((number, f"scope {scope} is not that of {module}, "
                             f"{module_scope(module)}"))
        if kind not in KINDS:
            problems.append((number, f"kind {kind!r} is not in the vocabulary"))
        if lean not in LEAN:
            problems.append((number, f"lean {lean!r} is not in the vocabulary"))
        if item != "-" and item not in SUPPLIED and item not in GENERATED:
            problems.append((number, f"item {item!r} is not in the vocabulary"))
        if kind == "supplied":
            if item not in SUPPLIED:
                problems.append((number, f"a supplied row needs a supplied item, not {item!r}"))
            elif scope in SCOPE_DEPENDENCIES and SUPPLIED[item] != scope:
                problems.append((number, f"{item} is supplied in scope {SUPPLIED[item]}, "
                                 f"not {scope}"))
            if given != "-":
                problems.append((number, "a supplied row rests on nothing it is given"))
        if kind in ("generated", "target") and item not in GENERATED:
            problems.append((number, f"a {kind} row needs a generated item, not {item!r}"))
        if given != "-":
            for token in given.split(","):
                ids = expand(token)
                if ids is None:
                    problems.append((number, f"given {token!r} is not a supplied id"))
                    continue
                for i in ids:
                    if scope in SCOPE_DEPENDENCIES and SUPPLIED[i] not in allowed_scopes(scope):
                        problems.append((number, f"given {i} is of scope {SUPPLIED[i]}, which "
                                         f"scope {scope} does not rest on"))
        if records != "-" and not all(RECORD.fullmatch(r) for r in records.split(",")):
            problems.append((number, f"records {records!r} are not #58 comment ids"))
    for name in sorted(set(public) - set(seen)):
        local = name[len(PREFIX):] if name.startswith(PREFIX) else name
        problems.append((None, f"`{local}` ({', '.join(sorted(public[name]))}) is not listed"))
    return problems


def read_ledger(path):
    """The ledger's rows, as (line number, fields), and the problems found reading it."""
    rows, problems, header = [], [], None
    for number, line in enumerate(Path(path).read_text(encoding="utf-8").splitlines(), 1):
        if not line.strip() or line.startswith("#"):
            continue
        fields = line.split("\t")
        if header is None:
            header = fields
            if fields != COLUMNS:
                problems.append((number, f"header {fields}, expected {COLUMNS}"))
            continue
        if len(fields) != len(COLUMNS):
            problems.append((number, f"expected {len(COLUMNS)} fields, found {len(fields)}"))
            continue
        rows.append((number, fields))
    if header is None:
        problems.append((None, "no header"))
    return rows, problems


def check_imports(repo):
    """Problems with the imports between CaseTyped modules: (path, message) pairs."""
    problems = []
    directory = repo / "Experiments" / "CaseTyped"
    if not directory.is_dir():
        return problems
    for path in sorted(directory.rglob("*.lean")):
        module = ".".join(path.relative_to(repo).with_suffix("").parts)
        scope = module_scope(module)
        try:
            names = imports(path.read_text(encoding="utf-8"))
        except HeaderError as err:
            problems.append((path.relative_to(repo), str(err)))
            continue
        for name in names:
            within = name.startswith(CASE_TYPED + ".")
            if within and module_scope(name) not in allowed_scopes(scope):
                problems.append((path.relative_to(repo),
                                 f"a {scope} module imports {name}, of scope {module_scope(name)}"))
    return problems


def check(declarations_path, ledger_path, repo):
    """Return the problems, as printable lines, and the number of rows checked."""
    modules, public = read_declarations(declarations_path)
    rows, problems = read_ledger(ledger_path)
    problems += check_rows(rows, public, modules)
    report = [f"{ledger_path}:{number}: {message}" if number else f"{ledger_path}: {message}"
              for number, message in problems]
    report += [f"{path}: {message}" for path, message in check_imports(repo)]
    return report, len(rows)


def main(argv):
    if len(argv) not in (2, 3, 4):
        print(__doc__.strip().splitlines()[-1], file=sys.stderr)
        return 2
    ledger = Path(argv[2]) if len(argv) > 2 else LEDGER
    repo = Path(argv[3]) if len(argv) > 3 else Path.cwd()
    report, checked = check(Path(argv[1]), ledger, repo)
    if report:
        print("\n".join(report), file=sys.stderr)
        print(f"{len(report)} problem(s) in {ledger} or the CaseTyped imports.", file=sys.stderr)
        return 1
    print(f"Checked {checked} rows of {ledger}: every public CaseTyped declaration is listed, "
          "within the closed vocabularies, and no CaseTyped module imports outside its scope.")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
