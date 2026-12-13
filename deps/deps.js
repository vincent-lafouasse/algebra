// `data.js`, written by `scripts/deps.sh`, sets `window.DEPS = { imports: { A: [B, …] } }`:
// module `A` imports each `B`. Everything below is computed here, in the page.
if (!window.DEPS) {
  document.getElementById("main").innerHTML =
    '<p class="note">No data: run <code>scripts/deps.sh</code>, then reload.</p>';
  throw new Error("deps/data.js missing");
}

const IMPORTS = new Map(Object.entries(window.DEPS.imports));
const NAMES = [...IMPORTS.keys()].sort();
const IMPORTERS = new Map(NAMES.map(n => [n, []]));
for (const [a, bs] of IMPORTS) for (const b of bs) IMPORTERS.get(b).push(a);
for (const v of IMPORTERS.values()) v.sort();

// Layers, bottom to top: a module may import from its own layer or a lower one.
const LAYERS = ["Base", "Core", "Algebra", "Exercises", "Applications"];
const layer = n => n.split(".")[0];
const rank = n => LAYERS.indexOf(layer(n));
// Library roots (`Core.lean`, `Algebra.lean`) import a whole layer; the checks skip them.
const isHub = n => !n.includes(".");

const esc = s => s.replace(/[&<>"]/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;"}[c]));
const link = n => `<a class="mod l-${esc(layer(n))}" href="#${encodeURIComponent(n)}">${esc(n)}</a>`;

// Everything reachable from `start` along `next`, not counting `start`.
function reach(start, next) {
  const seen = new Set(), stack = [...next.get(start)];
  while (stack.length) {
    const n = stack.pop();
    if (seen.has(n)) continue;
    seen.add(n);
    stack.push(...next.get(n));
  }
  return seen;
}
const memo = (f) => { const c = new Map(); return n => c.has(n) ? c.get(n) : (c.set(n, f(n)), c.get(n)); };
const ancestors = memo(n => reach(n, IMPORTS));     // what `n` depends on
const descendants = memo(n => reach(n, IMPORTERS)); // what rebuilds when `n` changes

// Direct imports of `n` that another of its imports already brings in.
const redundant = memo(n => {
  const out = new Map();
  for (const b of IMPORTS.get(n))
    for (const c of IMPORTS.get(n))
      if (c !== b && ancestors(c).has(b)) { out.set(b, c); break; }
  return out;
});

// One shortest path `from → … → to` along `next`, or null.
function path(from, to, next) {
  const prev = new Map([[from, null]]), queue = [from];
  while (queue.length) {
    const n = queue.shift();
    if (n === to) {
      const out = [];
      for (let m = n; m !== null; m = prev.get(m)) out.unshift(m);
      return out;
    }
    for (const m of next.get(n)) if (!prev.has(m)) { prev.set(m, n); queue.push(m); }
  }
  return null;
}

// Trees: one level open, children on demand. Imports already implied by a sibling are left
// out unless "all edges" is on; a module seen higher in the same branch cannot recur (no cycles).
const view = { all: false };
function tree(n, next, implied) {
  const kids = next.get(n).filter(m => view.all || !implied(n, m));
  if (!kids.length) return "";
  return `<ul class="tree">${kids.map(m => {
    const sub = next.get(m).length;
    return `<li>${sub ? `<details data-n="${esc(m)}"><summary>${link(m)} <span class="n">${sub}</span></summary></details>`
      : `<span class="leaf">${link(m)}</span>`}</li>`;
  }).join("")}</ul>`;
}
const impliedDown = (n, m) => redundant(n).has(m);
const impliedUp = (n, m) => redundant(m).has(n);
function wireTrees(root, next, implied) {
  root.addEventListener("toggle", e => {
    const d = e.target;
    if (d.open && !d.dataset.done) {
      d.dataset.done = 1;
      d.insertAdjacentHTML("beforeend", tree(d.dataset.n, next, implied) || '<p class="empty">all implied</p>');
    }
  }, true);
}

function list(names) {
  const by = new Map();
  for (const n of [...names].sort()) (by.get(layer(n)) || by.set(layer(n), []).get(layer(n))).push(n);
  return [...by].map(([l, ns]) =>
    `<div class="group"><span class="glabel l-${esc(l)}">${esc(l)} ${ns.length}</span> ${ns.map(link).join(" ")}</div>`).join("");
}

function showModule(n) {
  const anc = ancestors(n), desc = descendants(n), red = redundant(n);
  main.innerHTML = `
    <h2>${link(n)}</h2>
    <p class="stats">imports <b>${IMPORTS.get(n).length}</b> directly, <b>${anc.size}</b> in all ·
      imported by <b>${IMPORTERS.get(n).length}</b> directly, <b>${desc.size}</b> in all</p>
    <section><h3>Why does it depend on…</h3>
      <div class="pick"><input id="to" type="search" placeholder="another module" autocomplete="off" spellcheck="false">
      <ul id="tohits" class="hits" hidden></ul></div>
      <div id="path"></div></section>
    <label class="toggle"><input type="checkbox" id="all" ${view.all ? "checked" : ""}> all edges
      <span class="hint">(off: hide imports another import already brings in)</span></label>
    <div class="cols">
      <section><h3>Imports</h3>${tree(n, IMPORTS, impliedDown) || '<p class="empty">nothing from the repo</p>'}
        ${red.size ? `<p class="warn">redundant: ${[...red].map(([b, c]) => `${link(b)} <span class="hint">via</span> ${link(c)}`).join(", ")}</p>` : ""}</section>
      <section><h3>Imported by</h3>${tree(n, IMPORTERS, impliedUp) || '<p class="empty">nothing</p>'}</section>
    </div>
    <details class="flat"><summary><h3>Rebuilds when it changes <span class="n">${desc.size}</span></h3></summary>${list(desc)}</details>
    <details class="flat"><summary><h3>Depends on <span class="n">${anc.size}</span></h3></summary>${list(anc)}</details>`;
  wireTrees(main.querySelectorAll(".cols section")[0], IMPORTS, impliedDown);
  wireTrees(main.querySelectorAll(".cols section")[1], IMPORTERS, impliedUp);
  document.getElementById("all").onchange = e => { view.all = e.target.checked; showModule(n); };
  picker(document.getElementById("to"), document.getElementById("tohits"), m => {
    const out = document.getElementById("path");
    const down = path(n, m, IMPORTS), up = down ? null : path(m, n, IMPORTS);
    const chain = p => p.map(link).join(' <span class="arrow">imports</span> ');
    out.innerHTML = m === n ? '<p class="empty">same module</p>'
      : down ? `<p class="chain">${chain(down)}</p>`
      : up ? `<p class="chain">${chain(up)}</p><p class="hint">the other way round: ${esc(m)} depends on ${esc(n)}</p>`
      : `<p class="empty">unrelated: neither imports the other, even indirectly</p>`;
  });
}

function showHealth() {
  const mods = NAMES.filter(n => !isHub(n));
  const roots = mods.filter(n => !IMPORTS.get(n).length);
  const base = NAMES.filter(n => layer(n) === "Base");
  const noBase = base.length ? mods.filter(n => layer(n) !== "Base" && ![...ancestors(n)].some(a => layer(a) === "Base")) : [];
  const reds = mods.flatMap(n => [...redundant(n)].map(([b, c]) => [n, b, c]));
  const up = mods.flatMap(n => IMPORTS.get(n).filter(b => rank(b) > rank(n)).map(b => [n, b]));
  const unknown = [...new Set(NAMES.map(layer))].filter(l => !LAYERS.includes(l));
  const section = (title, count, body) =>
    `<section><h3>${title} <span class="n ${count ? "bad" : "ok"}">${count}</span></h3>${count ? body : '<p class="empty">none</p>'}</section>`;
  const rows = r => `<table>${r.join("")}</table>`;
  main.innerHTML = `
    <h2>Health</h2>
    <p class="stats"><b>${mods.length}</b> modules, <b>${mods.reduce((s, n) => s + IMPORTS.get(n).length, 0)}</b> imports</p>
    ${base.length
      ? section("Roots missing <code>Base</code>", noBase.filter(n => roots.includes(n)).length,
          `<p class="hint">${noBase.length} modules do not see <code>Base</code>; an <code>import Base</code>
            in each of these roots fixes all of them</p>${list(noBase.filter(n => roots.includes(n)))}`)
      : `<section><h3>Not under <code>Base</code></h3><p class="note">The graph has no <code>Base</code> modules:
          Detective does not walk <code>Base</code>, so this check cannot run.</p></section>`}
    <section><h3>Roots <span class="n">${roots.length}</span></h3>
      <p class="hint">modules that import nothing from the repo</p>${list(roots)}</section>
    ${section("Redundant imports", reds.length,
      `<p class="hint">already brought in by another import of the same file</p>` +
      rows(reds.map(([n, b, c]) => `<tr><td>${link(n)}</td><td>imports ${link(b)}</td><td><span class="hint">via</span> ${link(c)}</td></tr>`)))}
    ${section("Imports from a higher layer", up.length,
      `<p class="hint">layers, bottom to top: ${LAYERS.join(" → ")}</p>` +
      rows(up.map(([n, b]) => `<tr><td>${link(n)}</td><td>imports ${link(b)}</td></tr>`)))}
    ${unknown.length ? `<p class="note">Not in the layer list: ${unknown.map(esc).join(", ")}</p>` : ""}`;
}

// Search: substring match on the module name, best first (prefix of a component, then shortest).
function picker(input, hits, choose) {
  let sel = 0, found = [];
  const render = () => {
    hits.hidden = !found.length;
    hits.innerHTML = found.map((n, i) => `<li class="${i === sel ? "sel" : ""}" data-n="${esc(n)}">${esc(n)}</li>`).join("");
  };
  input.addEventListener("input", () => {
    const q = input.value.trim().toLowerCase();
    found = !q ? [] : NAMES.filter(n => n.toLowerCase().includes(q))
      .sort((a, b) => {
        const s = n => (n.toLowerCase().split(".").some(p => p.startsWith(q)) ? 0 : 1);
        return s(a) - s(b) || a.length - b.length || a.localeCompare(b);
      }).slice(0, 12);
    sel = 0; render();
  });
  input.addEventListener("keydown", e => {
    if (e.key === "ArrowDown") { sel = Math.min(sel + 1, found.length - 1); render(); e.preventDefault(); }
    else if (e.key === "ArrowUp") { sel = Math.max(sel - 1, 0); render(); e.preventDefault(); }
    else if (e.key === "Enter" && found[sel]) { pick(found[sel]); }
    else if (e.key === "Escape") { found = []; render(); input.blur(); }
  });
  hits.addEventListener("mousedown", e => { const li = e.target.closest("li"); if (li) { e.preventDefault(); pick(li.dataset.n); } });
  input.addEventListener("blur", () => { hits.hidden = true; });
  input.addEventListener("focus", render);
  function pick(n) { input.value = n; found = []; render(); input.blur(); choose(n); }
}

// The whole graph: one of the two Graphviz layouts from `deps.py`, inlined, then coloured and
// wired here. Node `n<i>` is NAMES_DRAWN[i]; edge `e<i>_<j>` an import, `s<i>_<j>` a stub use
// with no drawn import edge.
const DRAWN = window.DEPS.names || [];
const STATS = window.DEPS.stats || {};
const STUBS = new Map((window.DEPS.stubs || []).map(([a, b, ex]) => [`${a}|${b}`, ex]));
const graphView = { layout: "reduced", frontier: false, focus: null, box: null };

// check.py's colours: green when finished, dim when not started, red → yellow by the fraction
// proved in between (stopping short of green). Modules with no declarations (notation, tactics,
// `Base`) get none.
function progress(n) {
  const s = STATS[n];
  if (!s) return null;
  const done = s.proved || 0, total = (s.proved || 0) + (s.postulated || 0) + (s.conditional || 0);
  if (!total) return null;
  if (done === total) return "var(--ok)";
  if (!done) return "var(--none)";
  const hue = 120 * 0.7 * done / total, v = 0.9;
  const [r, g] = hue < 60 ? [v, v * hue / 60] : [v * (120 - hue) / 60, v];
  return `rgb(${Math.round(255 * r)} ${Math.round(255 * g)} 0)`;
}
const finished = n => { const s = STATS[n]; return !s || !(s.postulated || s.conditional); };
// Unfinished modules whose every ancestor is finished: work there inherits no `sorry`.
const frontier = memo(n => !finished(n) && [...ancestors(n)].every(finished));
const tally = n => {
  const s = STATS[n];
  if (!s) return "no declarations";
  const total = (s.proved || 0) + (s.postulated || 0) + (s.conditional || 0);
  return `${s.proved || 0} / ${total} proved` + (s.postulated ? ` · ${s.postulated} postulated` : "")
    + (s.conditional ? ` · ${s.conditional} conditional` : "");
};

function showGraph() {
  if (!window.DEPS.svg) { main.innerHTML = '<p class="note">No layout in the data: run <code>scripts/deps.sh</code>.</p>'; return; }
  main.innerHTML = `
    <div class="gbar">
      <label><input type="checkbox" id="g-all" ${graphView.layout === "all" ? "checked" : ""}> all edges</label>
      <label><input type="checkbox" id="g-frontier" ${graphView.frontier ? "checked" : ""}> frontier</label>
      <span class="legend"><i style="background:var(--ok)"></i>proved <i class="grad"></i>partly
        <i style="background:var(--none)"></i>not started <i class="empty-box"></i>no declarations
        <b class="red">→</b> uses a stub there <b class="red">⇢</b> same, imported indirectly</span>
      <span class="hint">click: focus · double-click: open · drag, scroll: move, zoom</span>
    </div>
    ${window.DEPS.fresh ? "" : '<p class="note">check.py\'s cache did not match the sources when the data was written: colours and red arrows may be out of date. Run <code>scripts/deps.sh</code>.</p>'}
    <div id="canvas">${window.DEPS.svg[graphView.layout]}</div>
    <div id="card" hidden></div>`;
  const canvas = document.getElementById("canvas"), svg = canvas.querySelector("svg"), card = document.getElementById("card");
  svg.removeAttribute("width"); svg.removeAttribute("height");
  const full = svg.viewBox.baseVal;
  const box = graphView.box || { x: full.x, y: full.y, w: full.width, h: full.height };
  const apply = () => { svg.setAttribute("viewBox", `${box.x} ${box.y} ${box.w} ${box.h}`); graphView.box = box; };
  apply();

  const node = i => svg.getElementById(`n${i}`);
  DRAWN.forEach((n, i) => {
    const g = node(i);
    if (!g) return;
    g.dataset.n = n;
    const c = progress(n);
    g.classList.add(c ? "has" : "nodecl");
    if (c) g.querySelector("path, polygon").style.fill = c;
    if (graphView.frontier && frontier(n)) g.classList.add("front");
  });
  const edges = [...svg.querySelectorAll("g.edge")].map(g => {
    const [, kind, i, j] = g.id.match(/^([es])(\d+)_(\d+)$/);
    const a = DRAWN[+i], b = DRAWN[+j];
    if (kind === "s" || STUBS.has(`${a}|${b}`)) g.classList.add("stub");
    return { g, a, b };
  });

  // focus: the node, what it depends on and what depends on it; the rest dimmed
  const focus = n => {
    graphView.focus = n;
    svg.classList.toggle("focused", !!n);
    const up = n ? ancestors(n) : new Set(), down = n ? descendants(n) : new Set();
    DRAWN.forEach((m, i) => {
      const g = node(i); if (!g) return;
      g.classList.toggle("on", m === n);
      g.classList.toggle("up", up.has(m));
      g.classList.toggle("down", down.has(m));
    });
    for (const { g, a, b } of edges)
      g.classList.toggle("lit", !!n && ((a === n || up.has(a)) && (b === n || up.has(b)) ||
        (a === n || down.has(a)) && (b === n || down.has(b))));
  };
  if (graphView.focus) focus(graphView.focus);

  // centre a node and show it larger than the whole graph
  graphView.center = n => {
    const g = node(DRAWN.indexOf(n));
    if (!g) return false;
    // node coordinates are inside Graphviz's top group, which is translated: map them out
    const b = g.getBBox(), m = svg.getElementById("graph0").transform.baseVal.consolidate()?.matrix;
    const cx = b.x + b.width / 2, cy = b.y + b.height / 2;
    const x = m ? m.a * cx + m.c * cy + m.e : cx, y = m ? m.b * cx + m.d * cy + m.f : cy;
    const w = Math.min(full.width, 900), h = w * canvas.clientHeight / canvas.clientWidth;
    Object.assign(box, { x: x - w / 2, y: y - h / 2, w, h });
    apply(); focus(n);
    g.classList.remove("ping"); void g.getBBox(); g.classList.add("ping");
    return true;
  };

  // pan and zoom
  let drag = null, moved = false;
  canvas.addEventListener("wheel", e => {
    e.preventDefault();
    const r = canvas.getBoundingClientRect(), k = Math.exp(e.deltaY * 0.0015);
    const px = box.x + (e.clientX - r.left) / r.width * box.w, py = box.y + (e.clientY - r.top) / r.height * box.h;
    box.w *= k; box.h *= k; box.x = px - (px - box.x) * k; box.y = py - (py - box.y) * k;
    apply();
  }, { passive: false });
  canvas.addEventListener("pointerdown", e => { drag = { x: e.clientX, y: e.clientY, bx: box.x, by: box.y }; moved = false; canvas.setPointerCapture(e.pointerId); });
  canvas.addEventListener("pointermove", e => {
    if (drag) {
      const r = canvas.getBoundingClientRect(), dx = e.clientX - drag.x, dy = e.clientY - drag.y;
      if (Math.abs(dx) + Math.abs(dy) > 3) moved = true;
      box.x = drag.bx - dx / r.width * box.w; box.y = drag.by - dy / r.height * box.h; apply();
      return;
    }
    hover(e);
  });
  canvas.addEventListener("pointerup", e => {
    canvas.releasePointerCapture(e.pointerId);
    const wasDrag = moved; drag = null;
    if (wasDrag) return;
    const g = document.elementsFromPoint(e.clientX, e.clientY).map(el => el.closest("g.node")).find(Boolean);
    focus(g && g.dataset.n !== graphView.focus ? g.dataset.n : null);
  });
  canvas.addEventListener("dblclick", e => {
    const g = e.target.closest("g.node");
    if (g) location.hash = encodeURIComponent(g.dataset.n);
  });
  canvas.addEventListener("pointerleave", () => { card.hidden = true; });

  function hover(e) {
    const n = e.target.closest("g.node"), ed = e.target.closest("g.edge");
    let html = "";
    if (n) html = `<b>${esc(n.dataset.n)}</b><br>${tally(n.dataset.n)}` +
      (frontier(n.dataset.n) ? '<br><span class="hint">frontier: everything it imports is proved</span>' : "");
    else if (ed) {
      const { a, b } = edges.find(x => x.g === ed), ex = STUBS.get(`${a}|${b}`);
      html = `<b>${esc(a)}</b> ${ed.id[0] === "s" ? "uses, through other imports," : "imports"} <b>${esc(b)}</b>` +
        (ex ? `<br><span class="red">uses stubs there:</span>${ex.map(([u, s]) => `<br><code>${esc(u)}</code> → <code>${esc(s)}</code>`).join("")}` : "");
    }
    card.hidden = !html;
    if (html) {
      card.innerHTML = html;
      card.style.left = `${Math.min(e.clientX + 14, innerWidth - card.offsetWidth - 8)}px`;
      card.style.top = `${Math.min(e.clientY + 14, innerHeight - card.offsetHeight - 8)}px`;
    }
  }

  document.getElementById("g-all").onchange = e => { graphView.layout = e.target.checked ? "all" : "reduced"; graphView.box = null; showGraph(); };
  document.getElementById("g-frontier").onchange = e => { graphView.frontier = e.target.checked; showGraph(); };
}

const main = document.getElementById("main");
const q = document.getElementById("q");
document.getElementById("count").textContent = `${NAMES.length} modules`;
// In the graph, search centres the node; elsewhere it opens the module's page.
picker(q, document.getElementById("hits"), n => {
  if (route.current === "graph" && graphView.center && graphView.center(n)) { q.value = ""; return; }
  location.hash = encodeURIComponent(n);
});
document.addEventListener("keydown", e => {
  if (e.key === "/" && !["INPUT", "TEXTAREA"].includes(document.activeElement.tagName)) { e.preventDefault(); q.focus(); }
});
function route() {
  const n = decodeURIComponent(location.hash.slice(1));
  route.current = n === "health" ? "health" : IMPORTS.has(n) ? "module" : "graph";
  document.body.dataset.view = route.current;
  document.getElementById("nav-graph").classList.toggle("on", route.current === "graph");
  document.getElementById("nav-health").classList.toggle("on", route.current === "health");
  if (route.current === "module") { q.value = ""; showModule(n); }
  else if (route.current === "health") showHealth();
  else showGraph();
  window.scrollTo(0, 0);
}
window.addEventListener("hashchange", route);
route();
