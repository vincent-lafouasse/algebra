# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Bird's-eye view of the library: every declaration in Core/ and Algebra/, as data for the
viewer in `api/` (`index.html`, `api.css`, `api.js`, hand-written). This script only writes
the data, `api/data.js` (git-ignored: a build product). A stopgap until doc-gen4.

    uv run scripts/api.py && open api/index.html

No parsing: a declaration starts on a line beginning with a keyword, and its signature is
everything up to the first `:=`, a `where`, or the first line that is not a continuation
(column 0, blank, or a `|` arm of an inductive or a match).

Statuses (proved, postulated, conditional) come from `check.py`'s cache when it is up to date
with the sources; otherwise only "has a `sorry` in its own source" is known, and the page says
so.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRCS = [ROOT / "Core", ROOT / "Algebra"]
OUT = ROOT / "api" / "data.js"

DECL = re.compile(
    r"^((?:(?:@\[[^\]]*\]|noncomputable|protected|private|scoped)\s+)*"
    r"(?:class\s+inductive|theorem|lemma|def|instance|class|structure|abbrev|inductive))"
    r"\s+(\S+)(.*)"
)


def flat(text: str) -> str:
    return " ".join(text.split())


def assign(line: str, depth: int) -> int:
    """Index of the first `:=` outside brackets, or -1 (`{ toFun := g }` doesn't count)."""
    for k, c in enumerate(line):
        if c in "([{":
            depth += 1
        elif c in ")]}":
            depth -= 1
        elif depth == 0 and line.startswith(":=", k):
            return k
    return -1


def split(rest: str) -> tuple[str, str]:
    """Binders and statement: the statement starts at the first ` : ` outside brackets
    (colons inside binders like `(f : G →* H)` don't count)."""
    rest = " " + rest.strip()  # so a leading `: T` (anonymous instance) is found too
    depth = 0
    for k, c in enumerate(rest):
        if c in "([{⟨":
            depth += 1
        elif c in ")]}⟩":
            depth -= 1
        elif depth == 0 and rest[k - 1 : k + 2] == " : ":
            return rest[:k].strip(), rest[k + 1 :].strip()
    return rest.strip(), ""


def fields(body: list[str]) -> list[dict]:
    """Fields of a class/structure, constructors of an inductive: lines indented by exactly
    2, plus deeper continuations."""
    out: list[str] = []
    for line in body:
        if re.match(r"^  \S", line) and not line.lstrip().startswith("--"):
            out.append(line.strip())
        elif out and line.startswith("   "):
            out[-1] += " " + line.strip()
    result = []
    for f in out:
        f = re.sub(r"^(?:protected|private)\s+", "", flat(f).removeprefix("| "))
        if f.endswith("::"):  # `ofPred ::`, a constructor name
            continue
        name, _, rest = f.partition(" ")
        binders, statement = split(rest)
        result.append({"name": name, "binders": binders, "statement": statement})
    return result


def continues(line: str) -> bool:
    """Can `line` continue a signature? Not at column 0, not blank, not a `|` arm."""
    return (
        bool(line.strip()) and line[0].isspace() and not line.lstrip().startswith("|")
    )


def scan(path: Path) -> list[dict]:
    lines = path.read_text().splitlines()
    out: list[dict] = []
    namespaces: list[str] = []
    comment: list[str] = []
    attrs: list[str] = []
    i = 0
    while i < len(lines):
        line = lines[i]

        # comments: `/-- doc -/` and `--` lines become the description, `/- -/` is skipped
        if line.startswith("/-"):
            block = [line]
            while "-/" not in block[-1][2:] and i + 1 < len(lines):
                i += 1
                block.append(lines[i])
            if line.startswith("/--"):
                comment = [flat(" ".join(block).removeprefix("/--").removesuffix("-/"))]
            i += 1
            continue
        if line.startswith("--"):
            comment.append(line.removeprefix("--").strip())
            i += 1
            continue

        # an attribute on its own line belongs to the next declaration
        if re.match(r"^@\[[^\]]*\]\s*$", line):
            attrs.append(line.strip())
            i += 1
            continue

        if m := re.match(r"^namespace (\S+)", line):
            namespaces += m.group(1).split(".")
        elif m := re.match(r"^end (\S+)", line):
            del namespaces[-len(m.group(1).split(".")) :]
        elif m := DECL.match(line):
            lineno = i + 1
            # signature: up to `:=` (outside brackets), a `where`, or the end of the
            # continuation lines
            sig, body, depth = [], [], 0
            while i < len(lines):
                cur = lines[i]
                if (k := assign(cur, depth)) >= 0:
                    sig.append(cur[:k])
                    body = [cur[k + 2 :]]
                    break
                depth += sum(cur.count(c) for c in "([{") - sum(
                    cur.count(c) for c in ")]}"
                )
                if w := re.search(r"\bwhere\b", cur):
                    sig.append(cur[: w.start()])
                    body = [cur[w.end() :]]
                    break
                sig.append(cur)
                if i + 1 >= len(lines) or not continues(lines[i + 1]):
                    break
                i += 1
            # body: the rest of the line, then indented or blank lines
            i += 1
            while i < len(lines) and (not lines[i].strip() or lines[i][0].isspace()):
                body.append(lines[i])
                i += 1

            keyword, name = flat(m.group(1)), m.group(2)
            rest = flat(" ".join(sig))
            rest = rest[
                rest.index(keyword.split()[-1]) + len(keyword.split()[-1]) :
            ].lstrip()
            if name[0] in ":([{":  # anonymous instance
                name = ""
            else:
                rest = rest.removeprefix(name)
                prefix = ".".join(n for n in namespaces if n != "My")
                name = f"{prefix}.{name}" if prefix else name
            # `@[…]` and modifiers written on the keyword's line go with the attributes
            mods = keyword.split()
            kind = (
                mods[-1]
                if mods[-1] != "inductive" or len(mods) < 2 or mods[-2] != "class"
                else "class inductive"
            )
            mods = mods[: -len(kind.split())]
            binders, statement = split(rest)
            out.append(
                {
                    "kind": kind,
                    "mods": attrs + mods,
                    "name": name,
                    "binders": binders,
                    "statement": statement,
                    "sorry": bool(re.search(r"\bsorry\b", " ".join(body))),
                    "doc": " ".join(comment),
                    "fields": fields(body)
                    if kind in ("class", "structure", "class inductive", "inductive")
                    else [],
                    "line": lineno,
                    "first": lineno - len(attrs),
                }
            )
            comment, attrs = [], []
            continue

        comment, attrs = [], []
        i += 1
    return out


def statuses() -> tuple[dict, dict, bool]:
    """From `check.py`'s cache, if it matches the current sources: status by full name, and
    by (file, line) for anonymous instances. Fresh or not, as the third component."""
    sys.path.insert(0, str(Path(__file__).parent))
    try:
        import check

        key, text = check.CACHE.read_text().split("\n", 1)
        if key != check.source_hash():
            return {}, {}, False
    except (OSError, ValueError, ImportError):
        return {}, {}, False
    by_name, by_line = {}, {}
    for row in text.splitlines():
        if row.startswith("E\t"):
            continue
        status, _, name, path, line, _ = row.split("\t")
        by_name[name.removeprefix("My.")] = status
        by_line[(path, int(line))] = status
    return by_name, by_line, True


def main() -> None:
    by_name, by_line, fresh = statuses()
    data = []
    for path in [p for src in SRCS for p in sorted(src.rglob("*.lean"))]:
        rel = str(path.relative_to(ROOT))
        decls = scan(path)
        if not decls:
            continue
        for d in decls:
            status = by_name.get(d["name"]) if d["name"] else None
            if status is None:
                status = next(
                    (
                        by_line[(rel, n)]
                        for n in range(d["first"], d["line"] + 1)
                        if (rel, n) in by_line
                    ),
                    None,
                )
            if status is None and d["kind"] in (
                "class",
                "structure",
                "class inductive",
                "inductive",
            ):
                status = "n/a"  # a type: nothing to prove (its instances are counted)
            if status is None:
                status = "postulated" if d["sorry"] else "unknown"
            d["status"] = status
            del d["sorry"], d["first"]
        data.append({"path": rel, "decls": decls})
    # loaded by `api/index.html` with a <script> tag (a `fetch` of JSON fails on file://)
    payload = json.dumps({"fresh": fresh, "files": data}, ensure_ascii=False)
    OUT.write_text("window.API = " + payload + ";\n")
    total = sum(len(f["decls"]) for f in data)
    print(
        f"wrote {OUT.relative_to(ROOT)} ({total} declarations, statuses {'from check.py' if fresh else 'from sorry only'})"
    )


if __name__ == "__main__":
    main()
