#!/usr/bin/env python3
# compter.py SORTIE : d'apres une sortie --toolbox, combien d'obligations ont une reponse d'un prouveur,
# et combien de ces reponses viennent du fichier des resultats
import re, sys
t = open(sys.argv[1], errors='replace').read(); r = {}
for m in re.finditer(r'@!!BEGIN\n(.*?)@!!END', t, re.S):
    f = dict(re.findall(r'@!!(\w+):(.*)', m[1]))
    if f.get('type') == 'obligation' and f.get('status') in ('proved', 'failed', 'trivial', 'omitted'):
        r.setdefault(int(f['id']), []).append((f['status'], f.get('already') == 'true'))
n = [v for v in r.values() if not any(s in ('trivial', 'omitted') for s, _ in v)]
new = sum(not all(a for _, a in v) for v in n)
bad = sum(not any(s == 'proved' for s, _ in v) for v in n)
print(f'{len(r)} obligations, dont {len(n)} pour un prouveur : {len(n)-new} reprises du fichier, {new} refaites, {bad} non prouvees')
