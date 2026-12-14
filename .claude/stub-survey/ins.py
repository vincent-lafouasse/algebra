# ins.py FILE ANCHOR TEXTFILE : insert TEXT after the declaration block whose first line contains ANCHOR
# ANCHOR "END:Section" inserts before `end Section`
import sys, pathlib
f, anchor, tf = sys.argv[1:4]
lines = pathlib.Path(f).read_text().split('\n')
text = pathlib.Path(tf).read_text().rstrip('\n')
if anchor.startswith('END:'):
    idx = [i for i, l in enumerate(lines) if l == 'end ' + anchor[4:]]
    assert len(idx) == 1, idx
    i = idx[0]
    lines[i:i] = text.split('\n') + ['']
else:
    idx = [i for i, l in enumerate(lines) if anchor in l and not l.startswith(' ')]
    assert len(idx) == 1, (anchor, idx)
    j = idx[0] + 1
    while j < len(lines) and lines[j].strip() != '': j += 1
    lines[j:j] = [''] + text.split('\n')
pathlib.Path(f).write_text('\n'.join(lines))
