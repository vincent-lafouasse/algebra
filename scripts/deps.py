# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""The import graph as data for the viewer in `deps/` (`index.html`, `deps.css`, `deps.js`,
hand-written). Writes `deps/data.js` (git-ignored: a build product). Run through
`scripts/deps.sh`, which builds, runs Detective and refreshes `check.py`'s cache first.

    uv run scripts/deps.py [path/to/imports.dot]

Inputs:
* Detective's DOT file: one line per node (`"A";`), one per edge (`"A" -> "B";`, `A` imports `B`).
* `check.py`'s cache (`.lake/check-cache.tsv`), read through `check.py` itself: each
  declaration's status and file, and the constant graph (which constants each one uses, and
  whether its own term contains `sorry`).

Outputs, for the page:
* `imports`: the graph.
* `stats`: per module, its declarations by status (`proved`, `postulated`, `conditional`).
* `stubs`: the pairs `A → B` where something in `A` uses a postulate that lives in `B`, with
  examples. The page draws them red.
* `svg`: two Graphviz layouts of the whole graph, directories as clusters: every import, and the
  transitive reduction (imports already implied by another import of the same file left out).
  Pairs in `stubs` with no drawn import edge are added as dashed edges that do not affect the
  layout. Nodes and edges carry `id`s (`n<i>`, `e<i>_<j>`) indexing `names`, for the page.
"""

import importlib.util
import json
import re
import subprocess
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRC = (
    Path(sys.argv[1])
    if len(sys.argv) > 1
    else ROOT / ".lake" / "detective" / "imports.dot"
)
OUT = ROOT / "deps" / "data.js"
EXAMPLES = 5  # stub uses kept per pair, for the page's hover card

NODE = re.compile(r'^\s*"([^"]+)"\s*;\s*$')
EDGE = re.compile(r'^\s*"([^"]+)"\s*->\s*"([^"]+)"\s*;\s*$')

spec = importlib.util.spec_from_file_location("check", ROOT / "scripts" / "check.py")
check = importlib.util.module_from_spec(spec)
spec.loader.exec_module(check)


def read_graph() -> dict[str, list[str]]:
    imports: dict[str, list[str]] = {}
    for line in SRC.read_text().splitlines():
        if m := EDGE.match(line):
            imports.setdefault(m[1], []).append(m[2])
            imports.setdefault(m[2], [])
        elif m := NODE.match(line):
            imports.setdefault(m[1], [])
    return {name: sorted(deps) for name, deps in sorted(imports.items())}


def read_check() -> tuple[bool, dict, dict]:
    """Per-module stats and stub pairs from `check.py`'s cache, and whether the cache matches
    the sources. No cache at all: empty."""
    try:
        key, body = check.CACHE.read_text().split("\n", 1)
    except (OSError, ValueError):
        return False, {}, {}
    fresh = key == check.source_hash()
    rows, graph = [], {}
    for line in body.splitlines():
        f = line.split("\t")
        if f[0] == "E":
            graph[f[1]] = (f[2] == "1", f[3].split(",") if f[3] else [])
        else:
            rows.append(f)
    module = lambda path: path.removesuffix(".lean").replace("/", ".")
    where = {r[2]: module(r[3]) for r in rows}
    fold = check.folder([(r[0], r[1], r[2], r[3], 0, []) for r in rows])

    stats: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
    for status, _kind, _name, path, *_ in rows:
        stats[module(path)][status] += 1

    stubs: dict[tuple[str, str], list[list[str]]] = defaultdict(list)
    for name, (_own, deps) in graph.items():
        user = fold(name)
        a = where.get(user)
        for d in deps:
            if not graph.get(d, (False,))[0]:
                continue
            stub = fold(d)
            b = where.get(stub)
            if a and b and a != b:
                ex = [user.removeprefix("My."), stub.removeprefix("My.")]
                if ex not in stubs[a, b] and len(stubs[a, b]) < EXAMPLES:
                    stubs[a, b].append(ex)
    return fresh, {m: dict(s) for m, s in stats.items()}, stubs


def reduce(imports: dict[str, list[str]]) -> dict[str, list[str]]:
    """The transitive reduction: drop `a → b` when another import of `a` already reaches `b`."""
    memo: dict[str, set[str]] = {}

    def below(n: str) -> set[str]:
        if n not in memo:
            memo[n] = set()
            for m in imports[n]:
                memo[n] |= {m} | below(m)
        return memo[n]

    return {
        a: [b for b in bs if not any(b in below(c) for c in bs if c != b)]
        for a, bs in imports.items()
    }


def layout(names: list[str], edges: dict[str, list[str]], stubs) -> str:
    """One Graphviz layout as SVG: a cluster per directory, nested; importers on the left."""
    ix = {n: i for i, n in enumerate(names)}
    tree: dict = {}
    for n in names:
        node = tree
        for part in n.split(".")[:-1]:
            node = node.setdefault(part, {})
        node.setdefault("", []).append(n)

    out = [
        "digraph imports {",
        "  rankdir=TB; newrank=true; nodesep=0.12; ranksep=0.9;",
        '  node [shape=box, style="rounded,filled", fontname="Helvetica", fontsize=11,'
        ' margin="0.08,0.03", height=0.3];',
        "  edge [arrowsize=0.6];",
    ]

    def emit(node: dict, prefix: str, depth: int) -> None:
        for n in node.get("", []):
            label = n[len(prefix) :] if prefix else n
            out.append(f'{"  " * depth}"{n}" [id="n{ix[n]}", label="{label}"];')
        for part, sub in sorted((k, v) for k, v in node.items() if k):
            path = prefix + part + "."
            out.append(
                f'{"  " * depth}subgraph "cluster_{path}" {{ id="c_{path}";'
                f' label="{path[:-1]}"; fontname="Helvetica"; fontsize=10; style=rounded;'
            )
            emit(sub, path, depth + 1)
            out.append(f'{"  " * depth}}}')

    emit(tree, "", 1)
    for a, bs in edges.items():
        for b in bs:
            out.append(f'  "{a}" -> "{b}" [id="e{ix[a]}_{ix[b]}"];')
    for a, b in stubs:
        if a in ix and b in ix and b not in edges.get(a, []):
            out.append(
                f'  "{a}" -> "{b}" [id="s{ix[a]}_{ix[b]}", style=dashed, constraint=false];'
            )
    out.append("}")
    res = subprocess.run(
        ["dot", "-Tsvg"], input="\n".join(out), capture_output=True, text=True
    )
    if res.returncode != 0:
        sys.exit("deps: dot failed\n" + res.stderr)
    # drop the XML prolog and doctype: the page inlines the `<svg>` element
    return res.stdout[res.stdout.index("<svg") :]


def main() -> None:
    graph = read_graph()
    fresh, stats, stubs = read_check()
    # the libraries' root files (`Core.lean`, …) import a whole layer: left out of the drawing
    drawn = {a: [b for b in bs if "." in b] for a, bs in graph.items() if "." in a}
    names = sorted(drawn)
    data = {
        "imports": graph,
        "names": names,
        "stats": stats,
        "fresh": fresh,
        "stubs": [[a, b, ex] for (a, b), ex in sorted(stubs.items())],
        "svg": {
            "all": layout(names, drawn, stubs),
            "reduced": layout(names, reduce(drawn), stubs),
        },
    }
    OUT.parent.mkdir(exist_ok=True)
    OUT.write_text("window.DEPS = " + json.dumps(data, ensure_ascii=False) + ";\n")
    print(
        f"{OUT.relative_to(ROOT)}: {len(graph)} modules, "
        f"{sum(len(v) for v in graph.values())} imports, {len(stubs)} stub dependencies"
        + ("" if fresh else " (check.py's cache is stale)")
    )


if __name__ == "__main__":
    main()
