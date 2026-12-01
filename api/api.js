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
