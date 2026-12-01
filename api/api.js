// `data.js`, written by `uv run scripts/api.py`, sets `window.API`
if (!window.API) {
  document.getElementById("main").innerHTML =
    '<p class="note">No data: run <code>uv run scripts/api.py</code>, then reload.</p>';
  throw new Error("api/data.js missing");
}
const DATA = window.API.files;
if (!window.API.fresh) {
  document.getElementById("note").innerHTML =
    '<p class="note">check.py\'s cache was missing or out of date when the data was written: ' +
    'statuses only say whether a declaration has a <code>sorry</code> of its own (postulated) ' +
    'or not (unknown). Run <code>uv run scripts/check.py</code>, then <code>uv run scripts/api.py</code>.</p>';
}
const KINDS = ["theorem", "def", "instance", "class", "structure", "other"];
const STATUSES = ["proved", "postulated", "conditional", "unknown", "n/a"];
const on = { kind: new Set(KINDS), status: new Set(STATUSES) };
const esc = s => s.replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
const kindOf = d => KINDS.includes(d.kind) ? d.kind : (d.kind === "abbrev" ? "def" : (d.kind.includes("inductive") ? "class" : "other"));

// Signatures. Binders split at their top-level brackets: `{…}` and `⦃…⦄` are implicit
// (dimmed until the row is hovered); `(…)` and `[…]` are shown in full. Inside, tokens are
// highlighted (`hl`): operators, brackets, numerals, sorts. Layout described in api.css.
const OPS = [":=", "=>", "↦", "↔", "→*", "→o", "→", "←", "⇒", "⊆", "⊂", "⊇", "⊃", "∈", "∉",
  "∀", "∃!", "∃", "≠", "≤", "≥", "≃*", "≃o", "≃", "∘*", "∘", "⁻¹'", "⁻¹", "''", "•", "*", "+",
  "-", "^", "⧸", "⊓", "⊔", "∩", "∪", "∣", "¬", "∧", "∨", "×", "ᵐᵒᵖ", "=", "<", ">", ":", "|",
  "λ", "∑", "∏"];
const ID = "[\\p{L}\\p{N}_'.₀-₉]";
const TOKEN = new RegExp(
  `(?<num>(?<!${ID})\\d+(?!${ID}))|(?<sort>(?<!${ID})(?:Type|Sort|Prop)(?!${ID}))` +
  `|(?<br>[()\\[\\]{}⦃⦄⟨⟩])|(?<op>${OPS.map(o => o.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")).join("|")})`,
  "gu");
function hl(text) {
  let out = "", last = 0;
  for (const m of text.matchAll(TOKEN)) {
    out += esc(text.slice(last, m.index));
    const cls = Object.keys(m.groups).find(k => m.groups[k] !== undefined);
    out += `<span class="t-${cls}">${esc(m[0])}</span>`;
    last = m.index + m[0].length;
  }
  return out + esc(text.slice(last));
}
function binders(text) {
  const out = [];
  let depth = 0, start = 0;
  const open = "({[⦃", close = ")}]⦄";
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (open.includes(c)) { if (depth === 0) { if (i > start) out.push([text.slice(start, i), false]); start = i; } depth++; }
    else if (close.includes(c)) { depth--; if (depth === 0) { out.push([text.slice(start, i + 1), "{⦃".includes(text[start])]); start = i + 1; } }
  }
  if (start < text.length) out.push([text.slice(start), false]);
  return out.map(([t, imp]) => t.trim() ? `<span class="${imp ? "imp" : "exp"}">${hl(t)}</span>` : esc(t)).join("");
}
const sig = (b, st) => `<span class="binders">${binders(b)}</span>` +
  (st ? `<span class="t-op"> : </span><span class="stmt">${hl(st)}</span>` : "");

// the copy button in a file header: copies the path, and does not fold the section
async function copyPath(e, path) {
  e.preventDefault();
  e.stopPropagation();
  const b = e.currentTarget;
  let ok = false;
  try {
    await navigator.clipboard.writeText(path);
    ok = true;
  } catch {
    // no async clipboard (not focused, or not a secure context): the old way
    const t = document.createElement("textarea");
    t.value = path;
    document.body.appendChild(t);
    t.select();
    ok = document.execCommand("copy");
    t.remove();
  }
  b.textContent = ok ? "✓" : "✗";
  setTimeout(() => { b.textContent = "⧉"; }, 1000);
}

function render() {
  const main = document.getElementById("main");
  main.innerHTML = "";
  for (const file of DATA) {
    const det = document.createElement("details");
    det.open = true;
    det.dataset.file = file.path;
    const n = file.decls.filter(d => d.status !== "n/a").length;
    const proved = file.decls.filter(d => d.status === "proved").length;
    const done = n === 0 ? "none" : proved === n ? "all" : proved === 0 ? "none" : "some";
    det.innerHTML = `<summary><code>${esc(file.path)}</code><button class="copy" title="copy the path">⧉</button><span class="tally ${done}">${proved} / ${n} proved</span></summary>`;
    det.querySelector(".copy").onclick = e => copyPath(e, file.path);
    const ul = document.createElement("ul");
    for (const d of file.decls) {
      const li = document.createElement("li");
      li.className = "decl";
      li.id = d.name || `${file.path}:${d.line}`;
      d.el = li;
      d.hay = (d.name + " " + d.binders + " " + d.statement + " " + d.doc + " " +
        d.fields.map(f => f.name + " " + f.statement).join(" ")).toLowerCase();
      const badge = d.status === "postulated" || d.status === "conditional"
        ? `<span class="badge ${d.status}">${d.status}</span>` : "";
      const mods = d.mods.length ? `<span class="mods">${esc(d.mods.join(" "))}</span>` : "";
      const name = d.name ? `<span class="name"><a href="#${esc(li.id)}">${esc(d.name)}</a></span> ` : "";
      const fields = d.fields.length ? `<ul class="fields">${d.fields.map(f =>
        `<li class="sig"><span class="name">${esc(f.name)}</span> ${sig(f.binders, f.statement)}</li>`).join("")}</ul>` : "";
      li.innerHTML =
        `<span class="dot st-${d.status === "n/a" ? "na" : d.status}" title="${d.status === "n/a" ? "a type: nothing to prove" : d.status}"></span>${badge}${mods}<span class="kind">${esc(d.kind)}</span>` +
        `<span class="sig">${name}${sig(d.binders, d.statement)}</span>` +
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
// collapse or expand every file at once; the label says what a click will do
const fold = document.getElementById("fold");
fold.onclick = () => {
  const open = fold.textContent === "expand all";
  for (const det of document.querySelectorAll("details")) det.open = open;
  fold.textContent = open ? "collapse all" : "expand all";
};
// back to the top, shown once the header has scrolled a screen away
const toTop = document.getElementById("top");
toTop.onclick = () => window.scrollTo({ top: 0, behavior: "smooth" });
window.addEventListener("scroll", () => { toTop.hidden = window.scrollY < window.innerHeight; },
  { passive: true });
apply();
if (location.hash) document.getElementById(decodeURIComponent(location.hash.slice(1)))?.scrollIntoView();
