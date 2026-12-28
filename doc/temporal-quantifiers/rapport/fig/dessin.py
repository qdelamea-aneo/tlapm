# Bibliotheque de dessin SVG commune a toutes les figures.  Fond blanc explicite, texte >= 13 px.
# Figures 1 a 17 : la couleur donne la nature d'une variable (KIND).
# Figures 18 et suivantes : elle dit ce qui est prouve, et ce qu'il faut croire (CONF).
from html import escape
FONT = "DejaVu Sans, Verdana, Arial, sans-serif"
MONO = "DejaVu Sans Mono, Menlo, Consolas, monospace"
INK, SOFT, LINE = "#1b1f24", "#57606a", "#8c959f"
VIS, INT, AUX, HID, BAD = "#d6e6f7", "#e7e9ec", "#fde3c0", "#d5edd3", "#b42318"
KIND = {"v": (VIS, "#3b6ea5"), "i": (INT, "#6b7280"), "a": (AUX, "#b8690b"), "h": (HID, "#3c7a37"), "n": ("#ffffff", "#8c959f")}
NAMES = {"v": "variable visible", "i": "variable interne de la réalisation", "a": "variable auxiliaire",
         "h": "variable cachée de la spécification", "n": "constante", "b": "variable liée par \\EE"}
KIND["b"] = KIND["h"]
PROVED, TRUSTED, FREE, NEUTRAL, WRONG, WHITE = "#d5edd3", "#fde3c0", "#e4e2f7", "#f3f4f6", "#f9d6d5", "#ffffff"
EDGE = {PROVED: "#3c7a37", TRUSTED: "#b8690b", FREE: "#6d5bd0", NEUTRAL: "#7b8794", WRONG: BAD, WHITE: "#7b8794"}
CONF = [(PROVED, "prouvé"), (TRUSTED, "à croire"), (FREE, "aucune erreur n'y fait accepter un énoncé faux")]

class Fig:
    def __init__(s, w, h, title):
        s.w, s.h, s.o = w, h, []
        s.title = title
    def add(s, x): s.o.append(x)
    def rect(s, x, y, w, h, fill="#fff", stroke=LINE, sw=1, dash=None, rx=3):
        s.add(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{rx}" fill="{fill}" stroke="{stroke}" stroke-width="{sw}"'
              + (f' stroke-dasharray="{dash}"' if dash else "") + "/>")
    def text(s, x, y, t, size=14, anchor="middle", fill=INK, mono=False, bold=False, italic=False):
        s.add(f'<text x="{x}" y="{y}" font-family="{MONO if mono else FONT}" font-size="{size}" text-anchor="{anchor}" fill="{fill}"'
              + (' font-weight="bold"' if bold else "") + (' font-style="italic"' if italic else "") + f">{escape(t)}</text>")
    def line(s, x1, y1, x2, y2, stroke=SOFT, sw=1.5, dash=None, arrow=False):
        s.add(f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="{stroke}" stroke-width="{sw}"'
              + (f' stroke-dasharray="{dash}"' if dash else "") + (' marker-end="url(#a%s)"' % stroke[1:] if arrow else "") + "/>")
        if arrow: s.arrows = getattr(s, "arrows", set()) | {stroke}
    def path(s, d, stroke=SOFT, sw=1.5, dash=None, arrow=False):
        s.add(f'<path d="{d}" fill="none" stroke="{stroke}" stroke-width="{sw}"'
              + (f' stroke-dasharray="{dash}"' if dash else "") + (' marker-end="url(#a%s)"' % stroke[1:] if arrow else "") + "/>")
        if arrow: s.arrows = getattr(s, "arrows", set()) | {stroke}
    def box(s, x, y, w, h, lines, fill=NEUTRAL, dash=False, size=14, thick=False):
        """lines : la premiere ligne est en gras ; une ligne qui commence par ` est en chasse fixe."""
        s.rect(x, y, w, h, fill, INK if thick else EDGE[fill], 3 if thick else 1.4, "5 4" if dash else None, 6)
        lh = size + 5; y0 = y + h / 2 - lh * (len(lines) - 1) / 2 + size * 0.35
        for i, t in enumerate(lines):
            m = t.startswith("`")
            s.text(x + w / 2, round(y0 + i * lh, 1), t.lstrip("`"), size if i == 0 else max(13, size - 1), fill=INK if i == 0 or m else SOFT, mono=m, bold=i == 0)
    def poly(s, pts, arrow=True, dash=None, stroke=LINE, sw=1.6):
        s.path("M " + " L ".join(f"{x} {y}" for x, y in pts), stroke, sw, dash, arrow)
    def legend2(s, x, y, which=(0, 1, 2), extra=()):
        for fill, name in [CONF[i] for i in which] + list(extra):
            s.rect(x, y - 13, 20, 16, fill, EDGE[fill], 1.4); s.text(x + 28, y, name, 13, "start", SOFT)
            x += 28 + 7.8 * len(name) + 26
    def legend(s, x, y, kinds, extra=(), gap=26):
        for k in kinds:
            s.rect(x, y - 12, 16, 15, KIND[k][0], KIND[k][1])
            s.text(x + 22, y, NAMES[k], 13, "start", SOFT)
            x += 22 + 7.6 * len(NAMES[k]) + gap
        for dash, name in extra:
            s.rect(x, y - 12, 16, 15, "none", "#7c3aed", 2, dash)
            s.text(x + 22, y, name, 13, "start", SOFT)
            x += 22 + 7.6 * len(name) + gap
    def save(s, name):
        defs = "".join(f'<marker id="a{c[1:]}" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="7" markerHeight="7" orient="auto-start-reverse">'
                       f'<path d="M0 0L10 5L0 10z" fill="{c}"/></marker>' for c in sorted(getattr(s, "arrows", set())))
        open(name, "w").write(
            f'<svg xmlns="http://www.w3.org/2000/svg" width="{s.w}" height="{s.h}" viewBox="0 0 {s.w} {s.h}" role="img">'
            f'<title>{escape(s.title)}</title><defs>{defs}</defs><rect width="{s.w}" height="{s.h}" fill="#ffffff"/>'
            + "".join(s.o) + "</svg>\n")

def grid(f, x, y, rows, cw=64, rh=30, lw=74, cols=None, inserted=(), head=None, steps=None, merge=(), bad=(), ce=None, ch=None):
    """rows : [(nom, genre, [valeurs])].  cols : position de chaque etat (par defaut 0, 1, 2...).
    inserted : etats qui sont une copie du precedent.  steps : nom de l'action entre deux etats."""
    ce, ch = ce or cw - 8, ch or rh - 6
    n = len(rows[0][2]); cols = cols or list(range(n))
    X = lambda i: x + lw + cols[i] * cw
    top = y
    if head:
        for i in range(n): f.text(X(i) + ce / 2, y + 12, head[i], 13, fill=SOFT)
        top = y + 20
    for r, (name, kind, vals) in enumerate(rows):
        yy = top + r * rh; fill, st = KIND[kind]
        f.text(x + lw - 10, yy + ch / 2 + 6, name, 14, "end", INK, mono=True, bold=True)
        if name in merge:
            f.rect(X(0), yy, X(n - 1) + ce - X(0), ch, fill, st)
            f.text((X(0) + X(n - 1) + ce) / 2, yy + ch / 2 + 5, str(vals[0]), 14, mono=True)
            continue
        for i, v in enumerate(vals):
            red = (name, i) in bad
            f.rect(X(i), yy, ce, ch, fill, BAD if red else st, 2.2 if red else 1)
            f.text(X(i) + ce / 2, yy + ch / 2 + 5, str(v), 14, mono=True, fill=BAD if red else INK)
    bot = top + len(rows) * rh
    for i in inserted:
        f.rect(X(i) - 4, top - 5, cw, len(rows) * rh + 4, "none", "#7c3aed", 2, "5 3", 5)
    if steps:
        for i, a in enumerate(steps):
            if a is None: continue
            a1, a2 = X(i) + ce / 2, X(i + 1) + ce / 2
            f.line(a1 + 6, bot + 9, a2 - 6, bot + 9, SOFT, 1.3, arrow=True)
            f.text((a1 + a2) / 2, bot + 25, a, 13, fill=SOFT)
        bot += 32
    return {"X": X, "top": top, "bot": bot, "rh": rh, "cw": cw}
