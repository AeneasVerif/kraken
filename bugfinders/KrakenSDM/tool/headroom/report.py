#!/usr/bin/env python3
"""Summarise a headroom audit directory: which declarations fail under the reduced limits."""
import collections
import os
import re
import sys

out, tree = sys.argv[1], os.path.expanduser(sys.argv[2])
DECL = re.compile(r'^(?:private |protected |public |noncomputable |@\[[^\]]*\] )*(theorem|def|lemma|instance|abbrev|structure|inductive)\s+(\S+)')
res = collections.defaultdict(lambda: collections.defaultdict(set))
other = collections.Counter()
for f in open(os.path.join(out, 'files.txt')).read().split():
    log = os.path.join(out, f.replace('/', '_') + '.log')
    if not os.path.exists(log):
        print('NO LOG', f)
        continue
    src = open(os.path.join(tree, f)).read().split('\n')
    text = open(log).read()
    for m in re.finditer(r'^(\S+?):(\d+):(\d+): error: (.*(?:\n(?!\S+:\d+:\d+: ).*)*)', text, re.M):
        line, msg = int(m.group(2)), m.group(4)
        if 'recursion depth' in msg:
            kind = 'rec'
        elif 'timeout' in msg or 'maxHeartbeats' in msg or 'heartbeats' in msg:
            kind = 'hb'
        else:
            kind = 'other'
        name = '?'
        for i in range(min(line, len(src)) - 1, -1, -1):
            d = DECL.match(src[i])
            if d:
                name = d.group(2)
                break
        if kind == 'other':
            other[(f, name, msg.split('\n')[0][:90])] += 1
        else:
            res[kind][f].add(name)
for kind in ('rec', 'hb'):
    n = sum(len(v) for v in res[kind].values())
    print(f'== {kind}: {n} declarations in {len(res[kind])} files')
    for f, names in sorted(res[kind].items(), key=lambda kv: -len(kv[1])):
        print(f'  {f.replace("bugfinders/KrakenSDM/", "")} ({len(names)}): {", ".join(sorted(names))}')
print('== other errors (usually knock-on):', sum(other.values()))
for k, v in other.most_common(12):
    print('  ', v, k)
times = [l.split() for l in open(os.path.join(out, 'times.txt'))]
print('== slowest files (s):', ', '.join(f'{f.replace("bugfinders/KrakenSDM/", "")} {t}' for f, t in sorted(times, key=lambda x: -int(x[1]))[:12]))
