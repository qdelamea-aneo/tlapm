#!/usr/bin/env python3
"""Controle du rapport : liens et ancres, sommaire, numeros de figures et de tableaux, renvois de sections,
chemins cites.   usage : verifie_rapport.py [racine du depot de tlapm]     code de retour 1 s'il y a une erreur"""
import re, os, sys, glob, unicodedata
R = os.path.dirname(os.path.dirname(os.path.abspath(__file__))); os.chdir(R)
D = sys.argv[1] if len(sys.argv) > 1 else os.environ.get('DEPOT', '../../..')
S = 'README.md' if os.path.exists('README.md') else 'sommaire.md'      # le sommaire
F = [S] + [f'partie{i}.md' for i in range(6)] + sorted(f for f in glob.glob('annexe-*.md'))
err = []
def slug(t):
    t = re.sub(r'\[([^\]]*)\]\([^)]*\)', r'\1', t.strip()).replace('`', '')
    t = re.sub(r'(?<!\w)\*([^*]+)\*(?!\w)', r'\1', t).lower()
    return ''.join(c for c in t if c in ' -_' or unicodedata.category(c)[0] in 'LNM').replace(' ', '-')
def lines(f):
    code = False
    for n, l in enumerate(open(f), 1):
        if l.lstrip().startswith('```'): code = not code; continue
        if not code: yield n, l
txt = {f: re.sub(r'<!--.*?-->', '', open(f).read(), flags=re.S) for f in F}
anc, titres = {}, {}
for f in F:
    anc[f] = {}
    for n, l in lines(f):
        m = re.match(r'(#+) (.*)', l)
        if m:
            s = slug(m[2]); k = anc[f].get(s, 0); anc[f][s] = k + 1
            titres.setdefault(f, []).append((len(m[1]), m[2].strip(), s))
# liens
nl = 0
for f in F:
    for n, l in lines(f):
        for t in re.findall(r'\]\(([^)\s]+)\)', l):
            if t.startswith('http'): continue
            nl += 1; p, _, a = t.partition('#'); g = p or f
            if not os.path.exists(g): err.append(f'{f}:{n} fichier absent {t}')
            elif a and a not in anc.get(g, {}): err.append(f'{f}:{n} ancre absente {t}')
# sommaire : chaque titre numerote de partie*.md y figure mot pour mot
som = open(S).read()
for f in F[1:7]:
    for d, t, s in titres[f]:
        if d <= 3 and re.match(r'\d+\.\d* ?', t) and f'[{t}]({f}#{s})' not in som and not (f == 'partie0.md' and d == 1):
            err.append(f'sommaire : titre absent ou different : {f} : {t}')
# figures et tableaux
sect = set()
for f in F:
    for d, t, s in titres.get(f, []):
        m = re.match(r'([A-G0-9]+(?:\.\d+)*)\.? ', t.replace('Annexe ', ''))
        if m: sect.add(m[1])
for nom, leg in (('figure', r'^\*Figure (\d+)\.'), ('tableau', r'^\*Tableau (\d+)\.')):
    L = [int(x) for f in F for x in re.findall(leg, txt[f], flags=re.M)]
    if L != list(range(1, len(L) + 1)): err.append(f'{nom}s : numeros non consecutifs {L}')
    for f in F:
        for x in re.findall(rf'\b{nom}s? (\d+)', txt[f], flags=re.I):
            if int(x) not in L: err.append(f'{f} : {nom} {x} sans legende')
    print(nom, len(L))
for f in F:
    for x in re.findall(r'\b(?:figure|tableau|section)s? [\d.]+ (?:bis|ter)\b', txt[f], flags=re.I): err.append(f'{f} : numero {x}')
    for i, g in re.findall(r'!\[Figure (\d+)[^\]]*\]\((fig/[^)]*)\)', txt[f]):
        if f'fig{i}-' not in g: err.append(f'{f} : image {g} pour la figure {i}')
    for x in re.findall(r'\b(?:sections?|chapitres?|annexes?) \[?((?:[A-G]|\d+)(?:\.\d+)*)\b', txt[f]):
        if x not in sect: err.append(f'{f} : renvoi {x} sans titre')
# chemins cites entre accents graves
# chemins sans fichier attendu : extensions seules, fichiers d'autres projets, noms generiques, fichiers crees par les controles
EXCL = {'.ml', '.thy', '\\/', 'TLA.thy', 'State.thy', 'test/test_reports/', 'library/X_proofs.tla', '_stest.tla', 'Naturals.tla',
        'test/tests.log', 'm_flatten.ml', '.tlacache/<Module>.tlaps/', 'Lemmes.tla', 'Principal.tla', 'ind/', '.tlacache/'}   # cree par les tests ; propre a l'amont ; les autres sont des noms d'exemples
racines = ['.', D, D + '/verified/temporal_quantifiers', D + '/examples/temporal_quantifiers', D + '/examples/temporal_quantifiers/6_combined',
           D + '/test/soundness_tests', D + '/library', D + '/src/expr', D + '/src/expr/temporal_quantifiers', D + '/src/proof', D + '/src/backend',
           'code/controler', 'code/partie3', 'code/partie3/trous', 'code/partie4/isabelle', 'code/confiance/cache', D + '/test/fast/language', D + '/test/fast', D + '/test', D + '/verified/temporal_quantifiers/checker', D + '/verified/temporal_quantifiers/proofs']
nc = 0
for f in F:
    for c in set(re.findall(r'`([^`\s]+)`', txt[f])):
        if not re.search(r'\.(tla|ml|mli|thy|md|py|sh|svg|txt|log|cfg)$|/$|/\*', c) or c in EXCL or c.startswith(('~', '/', '$', '-')): continue
        c2 = c[2:] if c.startswith('./') else c; nc += 1
        if not any(glob.glob(os.path.join(r, c2)) for r in racines): err.append(f'{f} : chemin introuvable {c}')
print('liens', nl, ' chemins', nc); print('\n'.join(err) or 'aucune erreur'); sys.exit(bool(err))
