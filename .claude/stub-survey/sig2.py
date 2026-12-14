# sig2.py MATHLIB_REL_FILE [name ...] : signatures (up to `:=`/`where`) with namespace resolution.
# With no names: print every declaration's full name and signature.
import re, sys, pathlib
t = pathlib.Path.home().joinpath('.cache/mathlib4-src/Mathlib', sys.argv[1] + '.lean').read_text()
lines = t.split('\n')
want = set(sys.argv[2:])
ns = []
decl = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:protected|private|nonrec|noncomputable|scoped)\s+)*(theorem|lemma|def|class|abbrev|structure|instance|alias)\s+([^\s:(\[{]+)')
out = {}
i = 0
while i < len(lines):
    l = lines[i]
    m = re.match(r'^namespace\s+(\S+)', l)
    if m: ns.append(m.group(1)); i += 1; continue
    m = re.match(r'^end\s+(\S+)\s*$', l)
    if m and ns and ns[-1] == m.group(1): ns.pop(); i += 1; continue
    m = decl.match(l)
    if m:
        n = m.group(2)
        full = n[7:] if n.startswith('_root_.') else '.'.join(ns + [n])
        sig = []; j = i
        while j < len(lines):
            sig.append(lines[j].strip())
            if ':=' in lines[j] or re.search(r'\bwhere\s*$', lines[j]) or j - i > 10: break
            j += 1
        s = ' '.join(sig).split(' :=')[0]
        if not want or full in want: out.setdefault(full, s)
    i += 1
for n in (sys.argv[2:] or out):
    print(out.get(n, '?? ' + n) if want else n + '  ::  ' + out[n])
