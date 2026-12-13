# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The import graph as data for the viewer in `deps/` (`index.html`, `deps.css`, `deps.js`,
hand-written). Reads Detective's DOT output and writes `deps/data.js` (git-ignored: a build
product). Run through `scripts/deps.sh`, which builds and runs Detective first.

    uv run scripts/deps.py [path/to/imports.dot]

The DOT file has one line per node (`"A";`) and one per edge (`"A" -> "B";`, `A` imports `B`).
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = Path(sys.argv[1]) if len(sys.argv) > 1 else ROOT / ".lake" / "detective" / "imports.dot"
OUT = ROOT / "deps" / "data.js"

NODE = re.compile(r'^\s*"([^"]+)"\s*;\s*$')
EDGE = re.compile(r'^\s*"([^"]+)"\s*->\s*"([^"]+)"\s*;\s*$')


def main() -> None:
    imports: dict[str, list[str]] = {}
    for line in SRC.read_text().splitlines():
        if m := EDGE.match(line):
            imports.setdefault(m[1], []).append(m[2])
            imports.setdefault(m[2], [])
        elif m := NODE.match(line):
            imports.setdefault(m[1], [])
    graph = {name: sorted(deps) for name, deps in sorted(imports.items())}
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text("window.DEPS = " + json.dumps({"imports": graph}, ensure_ascii=False) + ";\n")
    print(f"{OUT.relative_to(ROOT)}: {len(graph)} modules, "
          f"{sum(len(v) for v in graph.values())} imports")


if __name__ == "__main__":
    main()
