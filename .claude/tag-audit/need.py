"""Declarations whose Mathlib file is neither the repo file's own module/subtree cited in its
header nor named in a comment directly above the declaration.

Usage (repo root, after scan.py): python3 -I .claude/tag-audit/need.py
Output: FILE | LINE | NAME | MATHLIB FILES | COMMENT ABOVE; last line is the count.
"""
import json, re, os, sys
REPO='.'
D='.claude/tag-audit/'
idx=json.load(open(D+'idx.json')); res=json.load(open(D+'res.json'))
def norm(p):
    p=p.replace('Mathlib/','',1) if p.startswith('Mathlib/') else p
    return p[:-5] if p.endswith('.lean') else p
cache={}
def cites(f):
    if f in cache: return cache[f]
    t=open(os.path.join(REPO,f)).read()
    m=re.search(r'/-!(.*?)-/',t,re.S); h=m.group(1) if m else ''
    out=set(); last=None
    for c in re.findall(r'`([^`]*?(?:\.lean)?)`',h):
        c=c.strip()
        if c.startswith('…/') and last: c=last.rsplit('/',1)[0]+'/'+c[2:]
        if '/' in c and re.match(r'^[A-Z…][\w/…{},]*(\.lean)?$',c):
            c=norm(c)
            if not c.startswith('…'): out.add(c); last=c
    cache[f]=out; return out
need=[]
for r in res:
    MF=[norm(f) for f in idx.get(r['name'],[]) if f.startswith('Mathlib/')]
    if not MF: continue
    C=cites(r['file'])
    rel=r['file'][:-5]; own={rel, rel.split('/',1)[1]}
    def mine(m): return any(m==o or m.startswith(o+'/') for o in own)
    if any(m in own for m in MF): continue
    if any(m in C and mine(m) for m in MF): continue
    lines=open(os.path.join(REPO,r['file'])).read().split('\n')
    i=r['line']-1; j=i-1; com=[]
    while j>=0 and (lines[j].startswith('@[') or lines[j].startswith('set_option')): j-=1
    while j>=0 and lines[j].lstrip().startswith('--'): com.append(lines[j]); j-=1
    com.append(lines[i].split('--',1)[1] if '--' in lines[i] else '')
    txt=' '.join(com)
    if any(m in txt or m.split('/',1)[-1] in txt for m in MF): continue
    need.append((r['file'],r['line'],r['name'],MF[:3],txt.strip()[:90]))
for n in need: print(*n, sep=' | ')
print(len(need))
