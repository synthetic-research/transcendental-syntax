# Slips (running log)

1. `python3 -I -c 'print(1)'` ran once, inside a `which` check for OCR tools (command started with `cd <my folder> || exit 1`). It breaks rule 4 (no `-c`). The code was a constant print; its output was discarded.
2. Python wrote `ref-H/__pycache__/` (bytecode of the copied rc.py) in my folder; `-I` does not suppress bytecode.
3. Not a rule break, listed for transparency: I appended to my own notes file with shell heredocs (`cat >> notes/source-notes.md <<'EOF'`), inside my folder.
