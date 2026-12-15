"""List each Core/Algebra declaration with its Mathlib files, header citations, comment above.

Usage (repo root, after index.py): python3 -I .claude/tag-audit/scan.py  -> res.json
"""
import re, os, sys, json, glob
ML = os.path.expanduser('~/.cache/mathlib4-src/Mathlib/')
REPO = '.'
D = '.claude/tag-audit/'
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable|nonrec|partial|unsafe|scoped|local)\s+)*'
                  r'(theorem|lemma|def|instance|abbrev|class|structure|inductive|opaque|axiom)\b'
                  r'(?:\s*\(priority\s*:=\s*[^)]*\))?\s+([^\s:({\[]+)')
def scan(path):
    out = []; ns = []
    blk = []  # stack of ('ns', name) or ('sec', name)
    lines = open(path, encoding='utf-8').read().split('\n')
    for i, line in enumerate(lines):
        m = re.match(r'^namespace\s+(\S+)', line)
        if m: blk.append(('ns', m.group(1))); continue
        m = re.match(r'^(?:noncomputable\s+)?section\b\s*(\S*)', line)
        if m: blk.append(('sec', m.group(1))); continue
        m = re.match(r'^end\b\s*(\S*)', line)
        if m:
            if blk: blk.pop()
            continue
        m = DECL.match(line)
        if m:
            kind, name = m.group(1), m.group(2)
            if kind == 'instance' and (name.startswith(':') or name in ('where',)): continue
            pre = '.'.join(n for k, n in blk if k == 'ns' and n)
            full = name[6:] if name.startswith('_root_.') else (pre + '.' + name if pre else name)
            out.append((full, i))
    return out, lines
idx = json.load(open(D + 'idx.json'))
res = []
for root in ('Core', 'Algebra'):
    for f in sorted(glob.glob(os.path.join(REPO, root, '**/*.lean'), recursive=True)):
        rel = os.path.relpath(f, REPO)
        ds, lines = scan(f)
        text = '\n'.join(lines)
        m = re.search(r'/-!(.*?)-/', text, re.S)
        header = m.group(1) if m else ''
        cites = set(re.findall(r'Mathlib/[\w/]+\.lean', header))
        for full, i in ds:
            name = full[3:] if full.startswith('My.') else full
            # preceding comment block (skip attributes / blank-free)
            j = i - 1; tag = []
            while j >= 0 and (lines[j].startswith('@[') or lines[j].startswith('set_option')): j -= 1
            if j >= 0 and lines[j].rstrip().endswith('-/'):
                k = j
                while k >= 0 and '/-' not in lines[k]: k -= 1
                tag = lines[k:j+1]
            else:
                while j >= 0 and lines[j].lstrip().startswith('--'):
                    tag.insert(0, lines[j]); j -= 1
            tagtxt = ' '.join(tag)
            # trailing comment on the declaration line
            if '--' in lines[i]: tagtxt += ' ' + lines[i].split('--', 1)[1]
            tagged = 'Mathlib' in tagtxt
            F = idx.get(name, [])
            res.append(dict(file=rel, line=i+1, name=name, mathlib=F, cites=sorted(cites),
                            tagged=tagged, tag=tagtxt.strip()[:200]))
json.dump(res, open(D + 'res.json', 'w'), indent=0)
print(len(res))
