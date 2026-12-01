# /// script
# requires-python = ">=3.12"
# dependencies = []
# ///
"""Bird's-eye view of the library: every declaration in Base/ and Algebra/, as one
self-contained page, `API.html` (git-ignored: a build product). A stopgap until doc-gen4.

    uv run scripts/api.py && open API.html

No parsing: a declaration starts on a line beginning with a keyword, and its signature is
everything up to the first `:=`, a `where`, or the first line that is not a continuation
(column 0, blank, or a `|` arm of an inductive or a match).

Statuses (proved, postulated, conditional) come from `check.py`'s cache when it is up to date
with the sources; otherwise only "has a `sorry` in its own source" is known, and the page says
so. The page has a search box (`/` to focus), and filters by kind and by status.
"""

import json
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
SRCS = [ROOT / "Base", ROOT / "Algebra"]
OUT = ROOT / "API.html"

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


PAGE = r"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>API</title>
<style>
:root {
  --bg: #fbfbfa; --fg: #1d1d1b; --dim: #6b6b66; --line: #e4e3df; --panel: #f2f1ee;
  --accent: #2f5fb3; --proved: #2e7d4f; --postulated: #b26b00; --conditional: #c0392b;
  --unknown: #8a8a85; --kind: #7a4fa0;
}
@media (prefers-color-scheme: dark) {
  :root {
    --bg: #17181a; --fg: #e6e5e1; --dim: #9a9993; --line: #2c2d30; --panel: #202124;
    --accent: #7fa7f0; --proved: #5cc48a; --postulated: #e6a23c; --conditional: #f0716a;
    --unknown: #8a8a85; --kind: #c39be6;
  }
}
* { box-sizing: border-box; }
body { margin: 0; background: var(--bg); color: var(--fg);
  font: 14px/1.45 -apple-system, BlinkMacSystemFont, "Segoe UI", sans-serif; }
code, .sig { font-family: "JetBrains Mono", "SF Mono", Menlo, Consolas, monospace; font-size: 12.5px; }
header { position: sticky; top: 0; z-index: 1; background: var(--bg);
  border-bottom: 1px solid var(--line); padding: 10px 16px; display: flex; flex-wrap: wrap;
  gap: 8px 16px; align-items: center; }
header h1 { font-size: 16px; margin: 0; }
#q { flex: 1 1 260px; min-width: 0; padding: 6px 10px; border: 1px solid var(--line);
  border-radius: 6px; background: var(--panel); color: var(--fg); font: inherit; }
.filters { display: flex; flex-wrap: wrap; gap: 4px; }
.filters button { border: 1px solid var(--line); background: var(--panel); color: var(--dim);
  border-radius: 999px; padding: 2px 10px; font: inherit; font-size: 12px; cursor: pointer; }
.filters button.on { color: var(--fg); border-color: var(--accent); }
#count { color: var(--dim); font-size: 12px; }
.note { margin: 10px 16px 0; padding: 6px 10px; border-left: 3px solid var(--postulated);
  background: var(--panel); color: var(--dim); font-size: 12px; }
main { padding: 8px 16px 40px; max-width: 1200px; }
details { border-bottom: 1px solid var(--line); }
summary { cursor: pointer; padding: 8px 0; font-weight: 600; display: flex; gap: 10px;
  align-items: baseline; list-style: none; }
summary::before { content: "▸"; color: var(--dim); width: 1em; }
details[open] > summary::before { content: "▾"; }
summary .tally { font-weight: 400; color: var(--dim); font-size: 12px; }
ul { list-style: none; margin: 0 0 10px; padding: 0 0 0 1em; }
li.decl { padding: 4px 0; border-top: 1px dashed var(--line); overflow-wrap: anywhere; }
li.decl:first-child { border-top: none; }
.kind { color: var(--kind); font-size: 11.5px; margin-right: 4px; }
.mods { color: var(--dim); font-size: 11.5px; margin-right: 4px; }
.name { font-weight: 700; }
.name a { color: inherit; text-decoration: none; }
.name a:hover { text-decoration: underline; }
.binders { color: var(--dim); }
.stmt { color: var(--fg); }
.dot { display: inline-block; width: 8px; height: 8px; border-radius: 50%; margin-right: 6px;
  vertical-align: 1px; }
.st-proved { background: var(--proved); } .st-postulated { background: var(--postulated); }
.st-conditional { background: var(--conditional); } .st-unknown { background: var(--unknown); }
.st-na { background: transparent; border: 1px solid var(--unknown); }
.label { font-size: 11px; margin-left: 6px; }
.label.postulated { color: var(--postulated); } .label.conditional { color: var(--conditional); }
.doc { color: var(--dim); margin: 2px 0 0 14px; }
.fields { margin: 2px 0 0 14px; padding: 0; }
.fields li { padding: 1px 0; }
.line { color: var(--dim); font-size: 11px; margin-left: 6px; }
</style>
</head>
<body>
<header>
  <h1>API</h1>
  <input id="q" type="search" placeholder="search names, statements, comments  ( / )" autocomplete="off">
  <div class="filters" id="kinds"></div>
  <div class="filters" id="statuses"></div>
  <span id="count"></span>
</header>
__NOTE__
<main id="main"></main>
<script>
const DATA = __DATA__;
const KINDS = ["theorem", "def", "instance", "class", "structure", "other"];
const STATUSES = ["proved", "postulated", "conditional", "unknown", "n/a"];
const on = { kind: new Set(KINDS), status: new Set(STATUSES) };
const esc = s => s.replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
const kindOf = d => KINDS.includes(d.kind) ? d.kind : (d.kind === "abbrev" ? "def" : (d.kind.includes("inductive") ? "class" : "other"));

function render() {
  const main = document.getElementById("main");
  main.innerHTML = "";
  for (const file of DATA) {
    const det = document.createElement("details");
    det.open = true;
    det.dataset.file = file.path;
    const n = file.decls.filter(d => d.status !== "n/a").length;
    const proved = file.decls.filter(d => d.status === "proved").length;
    det.innerHTML = `<summary><code>${esc(file.path)}</code><span class="tally">${proved} / ${n} proved</span></summary>`;
    const ul = document.createElement("ul");
    for (const d of file.decls) {
      const li = document.createElement("li");
      li.className = "decl";
      li.id = d.name || `${file.path}:${d.line}`;
      d.el = li;
      d.hay = (d.name + " " + d.binders + " " + d.statement + " " + d.doc + " " +
        d.fields.map(f => f.name + " " + f.statement).join(" ")).toLowerCase();
      const label = d.status === "postulated" || d.status === "conditional"
        ? `<span class="label ${d.status}">${d.status}</span>` : "";
      const mods = d.mods.length ? `<span class="mods">${esc(d.mods.join(" "))}</span>` : "";
      const name = d.name ? `<span class="name"><a href="#${esc(li.id)}">${esc(d.name)}</a></span> ` : "";
      const fields = d.fields.length ? `<ul class="fields">${d.fields.map(f =>
        `<li class="sig"><span class="name">${esc(f.name)}</span> <span class="binders">${esc(f.binders)}</span>${f.statement ? ` : <span class="stmt">${esc(f.statement)}</span>` : ""}</li>`).join("")}</ul>` : "";
      li.innerHTML =
        `<span class="dot st-${d.status === "n/a" ? "na" : d.status}" title="${d.status === "n/a" ? "a type: nothing to prove" : d.status}"></span>${mods}<span class="kind">${esc(d.kind)}</span>` +
        `<span class="sig">${name}<span class="binders">${esc(d.binders)}</span>` +
        `${d.statement ? ` : <span class="stmt">${esc(d.statement)}</span>` : ""}</span>${label}` +
        `<span class="line">:${d.line}</span>` +
        (d.doc ? `<div class="doc">${esc(d.doc)}</div>` : "") + fields;
      ul.appendChild(li);
    }
    det.appendChild(ul);
    main.appendChild(det);
  }
}

function apply() {
  const words = document.getElementById("q").value.toLowerCase().split(/\s+/).filter(Boolean);
  let shown = 0;
  for (const file of DATA) {
    let any = 0;
    for (const d of file.decls) {
      const ok = on.kind.has(kindOf(d)) && on.status.has(d.status) &&
        words.every(w => d.hay.includes(w) || file.path.toLowerCase().includes(w));
      d.el.hidden = !ok;
      if (ok) { any++; shown++; }
    }
    document.querySelector(`details[data-file="${CSS.escape(file.path)}"]`).hidden = !any;
  }
  document.getElementById("count").textContent = `${shown} shown`;
}

function buttons(id, values, set) {
  const box = document.getElementById(id);
  for (const v of values) {
    const b = document.createElement("button");
    b.textContent = v;
    b.className = "on";
    b.onclick = e => {
      // click: toggle; alt/option-click: only this one
      if (e.altKey) { set.clear(); set.add(v); }
      else if (set.has(v)) set.delete(v); else set.add(v);
      for (const c of box.children) c.classList.toggle("on", set.has(c.textContent));
      apply();
    };
    box.appendChild(b);
  }
}

render();
buttons("kinds", KINDS, on.kind);
buttons("statuses", STATUSES, on.status);
document.getElementById("q").addEventListener("input", apply);
document.addEventListener("keydown", e => {
  if (e.key === "/" && document.activeElement.id !== "q") { e.preventDefault(); document.getElementById("q").focus(); }
});
apply();
if (location.hash) document.getElementById(decodeURIComponent(location.hash.slice(1)))?.scrollIntoView();
</script>
</body>
</html>
"""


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
    note = (
        ""
        if fresh
        else '<p class="note">check.py\'s cache is missing or out of date: statuses only say '
        "whether a declaration has a <code>sorry</code> of its own (postulated) or not "
        "(unknown). Run <code>uv run scripts/check.py</code>, then this again.</p>"
    )
    # `</` inside the JSON would end the script element early
    payload = json.dumps(data, ensure_ascii=False).replace("</", "<\\/")
    OUT.write_text(PAGE.replace("__NOTE__", note).replace("__DATA__", payload))
    total = sum(len(f["decls"]) for f in data)
    print(
        f"wrote {OUT.relative_to(ROOT)} ({total} declarations, statuses {'from check.py' if fresh else 'from sorry only'})"
    )


if __name__ == "__main__":
    main()
