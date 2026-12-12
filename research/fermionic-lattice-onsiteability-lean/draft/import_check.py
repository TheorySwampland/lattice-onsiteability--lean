"""Reject cycles of local Lean imports before the incremental checker starts."""

from pathlib import Path
import re
import sys

imports = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)
done = set()
active = []


def check(module):
    if module in done:
        return
    if module in active:
        cycle = active[active.index(module):] + [module]
        sys.exit("Cyclic Lean import " + " -> ".join(cycle))
    source = Path(module.replace(".", "/") + ".lean")
    if not source.is_file():
        return
    active.append(module)
    for child in imports.findall(source.read_text(encoding="utf-8")):
        check(child)
    active.pop()
    done.add(module)


for path in sys.argv[1:]:
    check(str(Path(path).with_suffix("")).replace("/", "."))
