# sig.py MATHLIB_REL_FILE name1 name2 ... : print signature + nearest variable lines
import re, sys, pathlib
t = pathlib.Path.home().joinpath('.cache/mathlib4-src/Mathlib', sys.argv[1] + '.lean').read_text()
lines = t.split('\n')
for n in sys.argv[2:]:
    for i, l in enumerate(lines):
        m = re.match(r'\s*(?:@\[[^\]]*\]\s*)?(?:protected |nonrec |noncomputable )*(theorem|lemma|def|class|abbrev|structure|instance) ([^\s:(\[{]+)', l)
        if m and m.group(2) == n:
            j = i; sig = []
            while j < len(lines):
                sig.append(lines[j].strip())
                if ':=' in lines[j] or lines[j].rstrip().endswith('where') or j - i > 8: break
                j += 1
            v = [lines[k].strip() for k in range(i, 0, -1) if lines[k].startswith('variable')][:2]
            print(' '.join(sig).split(' :=')[0], '  ||', ' | '.join(v)); break
    else: print('??', n)
