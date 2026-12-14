import re, pathlib, subprocess, json, collections
M = pathlib.Path.home()/'.cache/mathlib4-src/Mathlib'
REPO = pathlib.Path('.')
decl = re.compile(r'^\s*(?:@\[[^\]]*\]\s*)*(?:(?:protected|private|nonrec|noncomputable|scoped|unsafe|partial)\s+)*(theorem|lemma|def|instance|abbrev|structure|class|inductive)\s+([^\s:({\[]+)?')
def names(text, keep_kind=False):
    out = []; stack = []
    for l in text.split('\n'):
        m = re.match(r'^namespace (\S+)', l)
        if m: stack.append(m.group(1)); continue
        m = re.match(r'^end (\S+)', l)
        if m and stack and stack[-1].split('.')[-1] == m.group(1).split('.')[-1]: stack.pop(); continue
        if re.match(r'^\s*(private|@\[deprecated)', l): continue
        m = decl.match(l)
        if m and m.group(2):
            n = m.group(2)
            if n.startswith('_root_.'): full = n[7:]
            else: full = '.'.join([s for s in stack if s != 'My'] + [n])
            out.append((m.group(1), full))
    return out
ours = set()
files = sorted(str(p) for p in list(REPO.glob('Core/**/*.lean')) + list(REPO.glob('Algebra/**/*.lean')))
for f in files: ours |= {n for _, n in names(pathlib.Path(f).read_text())}
res = []
for f in files:
    t = pathlib.Path(f).read_text()
    live = 'sorry' in t
    hdr = t[:t.find('-/')] if '-/' in t else ''
    cites = []
    for c in re.findall(r'`(?:Mathlib/)?((?:[A-Z][A-Za-z0-9]*/)+[A-Z][A-Za-z0-9]*)(?:\.lean)?`', hdr):
        c = c[8:] if c.startswith('Mathlib/') else c
        if (M/(c+'.lean')).exists() and c not in cites: cites.append(c)
    mine = [n for _, n in names(t)]
    for c in cites:
        ml = [n for k, n in names((M/(c+'.lean')).read_text()) if k != 'instance' or '.' in n]
        ml = [n for n in ml if not n.endswith(('_iff_', 'Aux'))]
        have = [n for n in ml if n in ours]
        res.append(dict(file=f, live=live, mathlib=c, ours=len(mine), ml=len(ml), have=len(have), missing=[n for n in ml if n not in ours]))
json.dump(res, open('.claude/stub-survey/cov.json','w'))
for r in res:
    pct = 100*r['have']//max(r['ml'],1)
    print(f"{'L' if r['live'] else ' '} {pct:3d}% {r['have']:3d}/{r['ml']:<4d} ours={r['ours']:<3d} {r['file']:<48} {r['mathlib']}")
