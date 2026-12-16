"""Rebuild the illustrated research note with ReportLab and vector mathtext."""

from pathlib import Path
import math
from itertools import combinations
import numpy as np
from reportlab.pdfgen import canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.platypus import Paragraph
from reportlab.lib.styles import ParagraphStyle
from matplotlib import rcParams
from matplotlib.textpath import TextPath
from matplotlib.font_manager import FontProperties
from matplotlib.path import Path as MP

rcParams["mathtext.fontset"] = "stix"
base = Path(__file__).resolve().parents[1]
file = base / "output/pdf/Thomson-27-v2.pdf"
file.parent.mkdir(exist_ok=True, parents=True)
W, H = 595, 842
X = 49
R = W - X
width = R - X
c = canvas.Canvas(str(file), pagesize=(W, H), pageCompression=1)
c.setTitle(
    "Twenty-seven charges on the sphere | The contact triangulation and the computational budget"
)
c.setAuthor("N = 27  /  Computational research note")
for name, font in [
    ("Ser", "Serif"),
    ("SerB", "Serif-Bold"),
    ("Sans", "Sans"),
    ("Bold", "Sans-Bold"),
    ("Mono", "SansMono"),
]:
    pdfmetrics.registerFont(
        TTFont(name, "/usr/share/fonts/truetype/dejavu/DejaVu" + font + ".ttf")
    )
pdfmetrics.registerFontFamily("Sans", normal="Sans", bold="Bold")
pdfmetrics.registerFontFamily("Ser", normal="Ser", bold="SerB")
ink = "#152C38"
green = "#00685E"
teal = "#147A73"
muted = "#465F6B"
clay = "#A4492D"
rule = "#C6D5D5"
pale = "#E9F4F2"
dark = "#133644"
light = "#F3F6F7"


def text(s, x, y, size=10, font="Sans", col=ink, align="left"):
    c.setFillColor(HexColor(col))
    c.setFont(font, size)
    getattr(
        c,
        {
            "left": "drawString",
            "right": "drawRightString",
            "center": "drawCentredString",
        }[align],
    )(x, H - y, s)


def line(x, y, x1, y1, col=rule, w=0.6):
    c.setLineWidth(w)
    c.setStrokeColor(HexColor(col))
    c.line(x, H - y, x1, H - y1)


def rect(x, y, w, h, col):
    c.setFillColor(HexColor(col))
    c.rect(x, H - y - h, w, h, fill=1, stroke=0)


def para(s, x, y, w, font="Ser", fs=10.6, leading=15.4, col=ink):
    style = ParagraphStyle(
        "p",
        fontName=font,
        textColor=HexColor(col),
        fontSize=fs,
        leading=leading,
        spaceAfter=0,
        spaceBefore=0,
        splitLongWords=False,
    )
    p = Paragraph(s, style)
    _, h = p.wrap(w, H)
    p.drawOn(c, x, H - y - h)
    return y + h


def formula(s, x, y, fs=15, maxw=width - 10, col=ink):
    path = TextPath(
        (0, 0),
        "$" + s + "$",
        size=fs,
        prop=FontProperties(family="DejaVu Serif"),
        usetex=False,
    )
    bb = path.get_extents()
    k = min(1.0, maxw / bb.width)
    c.saveState()
    c.translate(x - bb.xmin * k - bb.width * k / 2, H - y - bb.ymax * k)
    c.scale(k, k)
    c.setFillColor(HexColor(col))
    p = c.beginPath()
    for a, op in path.iter_segments(curves=True):
        if op == MP.MOVETO:
            p.moveTo(*a)
            last = a
        elif op == MP.LINETO:
            p.lineTo(*a)
            last = a
        elif op == MP.CURVE3:
            q = a[:2]
            end = a[2:]
            p.curveTo(*((last + 2 * q) / 3), *((end + 2 * q) / 3), *end)
            last = end
        elif op == MP.CURVE4:
            p.curveTo(*a)
            last = a[4:]
        elif op == MP.CLOSEPOLY:
            p.close()
    c.drawPath(p, fill=1, stroke=0, fillMode=1)
    c.restoreState()
    return y + bb.height * k


def top(n, tag, title=None):
    global Y, page
    page = n
    text("THOMSON     /     27", X, 34, 8.7, "Bold", green)
    text(tag.upper(), R, 34, 8.5, "Bold", muted, "right")
    line(X, 46, R, 46)
    if title:
        text(title, X, 88, 23, "SerB")
        Y = 107
    else:
        Y = 65


def end(ref):
    print(page, round(Y, 1), "body ends, maximum 771")
    if Y > 774:
        print("OVERFLOW")
    line(X, 791, R, 791)
    text(ref, X, 809, 8.1, "Mono", muted)
    text("%02d   /   06" % page, R, 809, 8.5, "Bold", green, "right")
    c.showPage()


def body(s, space=11):
    global Y
    Y = para(s, X, Y, width) + space


def head(s):
    global Y
    Y += 6
    text(s, X, Y + 12, 13, "Bold", green)
    Y += 22


def expr(s, fs=15):
    global Y
    Y = formula(s, W / 2, Y + 2, fs) + 14


def table(headers, vals, widths, sz=9.4):
    global Y
    assert sum(widths) == width
    for i, row in enumerate([headers] + vals):
        h = 25 if i == 0 else 26
        rect(X, Y, width, h, dark if i == 0 else (light if i % 2 else "#FFFFFF"))
        x = X
        for cell, w in zip(row, widths):
            font = "Bold" if i == 0 or x == X else "Sans"
            if pdfmetrics.stringWidth(cell, font, sz) > w - 13:
                print("CELL TOO WIDE", row, cell, w)
            text(cell, x + 7, Y + 16.5, sz, font, "#FFFFFF" if i == 0 else ink)
            x += w
        Y += h
    line(X, Y, R, Y)
    Y += 15


def note(label, s, accent=green):
    global Y
    style = ParagraphStyle(
        "box", fontName="Sans", fontSize=10.2, leading=15, textColor=HexColor(ink)
    )
    p = Paragraph(s, style)
    _, h = p.wrap(width - 34, H)
    ht = 40 + h
    rect(X, Y, width, ht, pale if accent == green else "#FBF1EA")
    rect(X, Y, 3, ht, accent)
    text(label.upper(), X + 16, Y + 17, 8.6, "Bold", accent)
    p.drawOn(c, X + 16, H - Y - 26 - h)
    Y += ht + 14


def dot(x, y, r, col):
    c.setFillColor(HexColor(col))
    c.circle(x, H - y, r, fill=1, stroke=0)


def sphere(x, y, r):
    a = 0.7538564449703483
    b = 0.35892427035648966
    pts = [[0, 0, 1]]
    for j, z in enumerate([a, b, 0, -b, -a]):
        f = math.sqrt(1 - z * z)
        for k in range(5):
            phi = math.pi * (2 * k + j % 2) / 5 + 0.14
            pts.append([f * math.cos(phi), f * math.sin(phi), z])
    pts = np.array(pts + [[0, 0, -1.0]])
    u = 0.29
    P = pts @ np.array(
        [[1, 0, 0], [0, -math.sin(u), math.cos(u)], [0, math.cos(u), math.sin(u)]]
    )
    dot(x, y, r, "#EDF5F4")
    E = [(i, j) for i, j in combinations(range(27), 2) if pts[i] @ pts[j] >= 0.595]
    assert len(E) == 75

    def pos(q):
        return (x + r * q[0], y - r * q[1])

    for front in (False, True):
        for i, j in E:
            last = P[i]
            for t in range(1, 21):
                cur = (20 - t) * P[i] + t * P[j]
                cur /= np.linalg.norm(cur)
                if ((cur[2] + last[2]) >= 0) == front:
                    line(
                        *pos(last),
                        *pos(cur),
                        green if front else "#CADFDD",
                        0.97 if front else 0.48,
                    )
                last = cur
        for i, q in enumerate(P):
            if (q[2] >= 0) == front:
                dot(*pos(q), 3.7 if front else 2.4, "#FFFFFF")
                dot(
                    *pos(q),
                    2.85 if front else 1.8,
                    (clay if i in (0, 26) else ink) if front else "#ABCAC7",
                )


top(1, "Research update    /    16 December 2026")
text("Twenty-seven charges", X, 102, 31, "SerB")
text("on the sphere", X, 142, 31, "SerB")
text(
    "The triangular contact case and the one-day computational target",
    X,
    172,
    12.1,
    "Sans",
    green,
)
line(X, 194, R, 194)
sphere(157, 318, 101)
y = 219
text("CANDIDATE STATIONARY POINT", 286, y, 9, "Bold", green)
y = para(
    "Two poles and five staggered pentagons. Their heights are approximately ±0.753856445, ±0.358924270 and zero. The exact two heights are isolated by interval arithmetic.",
    286,
    y + 13,
    257,
)
y = para(
    "The local comparison includes arbitrary perturbations of all 27 charges. Symmetry is used to construct the candidate.",
    286,
    y + 11,
    257,
)
text("Certified unordered Coulomb energy", 286, y + 23, 9, "Bold", muted)
text("287.30261503303916…", 286, y + 46, 15.2, "Mono")
Y = 429
note(
    "Main result",
    "At chord cutoff 0.90, a global minimizer with a triangular contact graph has the candidate’s graph. Across nine degree profiles the proof reduces 291,310 codes to one. The locations of the charges still require proof.",
)
head("A common target for two cases")
body(
    "With degrees five and six and just one quadrilateral among triangles, only code 434 out of 8,107 survives. Adding a diagonal of chord between 0.90 and 1.027875 gives the candidate graph in the same labeling."
)
body("Write X for the candidate. A rival Y in the respective cases must satisfy")
expr(
    r"G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2,\qquad 0.65<G_X<3.88\quad\mathrm{or}\quad 0.65<G_X<4.28.",
    13.4,
)
note(
    "Still open",
    "Both geometric intervals and the general graph cover remain open. The proved reductions replay in about 19 minutes. A one-day finish is unproven.",
    clay,
)
end("Results and status    /    README.md   +   ROUTE.md")

top(2, "Geometry", "What a minimizer must satisfy")
body(
    "Pairwise repulsion excludes collisions, so a minimizer exists and is stationary. Compare it with the trial energy. Complete positive harmonic squares after marking a pair, a direction, a support triangle or a vertex link. Tangential force equations may be added at the marks without changing the energy at a minimizer."
)
head("The graph at chord 0.90")
body(
    "Every contact is an exposed edge of the convex hull. Every direction has support height above 0.840, so each hull edge, including a diagonal of a flat facet, has chord below 1.08518. The separation exceeds 0.581. The contact graph is a 3-connected spherical map with strictly convex faces."
)
table(
    ["Quantity", "Necessary condition"],
    [
        ["Contacts m", "62 to 75 edges, degrees 3 through 7"],
        ["Quadrilaterals q and pentagons p", "q + 2p = 75 − m and p ≤ 3"],
        [
            "Vertices of contact degree 3",
            "At most 3. Each meets at least 2 nontriangles.",
        ],
        ["Vertices of contact degree 6", "Each meets at most 3 nontriangles."],
        [
            "Vertices of contact degree 7",
            "At most 4. Each meets at most 1 nontriangle.",
        ],
        ["Support triangle with a side ≥ 0.90", "The shortest side is less than 0.83."],
        ["With two sides ≥ 0.90", "The shortest side is less than 0.78."],
    ],
    [201, 296],
    9.1,
)
head("Why the new link bounds help")
body(
    "Two triangles at a three-valent vertex share a spoke. Its endpoints have two common contacts, and all 23 other unmarked points must lie outside the first cap. Pricing those two groups separately with different force multipliers at the two endpoints gives an energy contradiction."
)
body(
    "At degrees six and seven, charge half of each spoke to each adjacent sector. Keep the scalar residual of a triangular rim. At a polygon corner the rim exceeds 0.90, which supplies a lower angle. Summing the sector inequalities uses the exact angle sum of 2π."
)
note(
    "Consequence",
    "With just one quadrilateral there are no degree-three vertices. There are still 22 possible degree profiles. The 8,107-code calculation treats one of these profiles.",
)
end("Geometry    /    polygons, links, defects   +   global")

top(3, "Enumeration", "The full triangular census")
body(
    "For a triangular map let a and b count the degree-four and degree-seven vertices. The harmonic degree bounds leave nine possibilities. Euler’s formula fixes the remaining two counts. No symmetry of the point set is assumed."
)
expr(r"n_5=12-2a+b,\qquad n_6=15+a-2b,\qquad a+b\leq 3,\quad b\leq 2.")
table(
    ["a", "b", "Complete codes", "Remaining", "Method on the last cases"],
    [
        ["0", "0", "271", "1", "Angular bounds on 15 rivals"],
        ["1", "0", "1,416", "0", "Two split graphs"],
        ["0", "1", "2,784", "0", "Integer sweeps"],
        ["2", "0", "3,107", "0", "Integer sweeps"],
        ["3", "0", "2,796", "0", "Integer sweeps"],
        ["0", "2", "12,767", "0", "Integer sweeps"],
        ["1", "1", "24,816", "0", "One fixed terminal graph"],
        ["2", "1", "78,787", "0", "Integer sweeps"],
        ["1", "2", "164,566", "0", "Integer sweeps"],
        ["", "", "291,310", "1", "Candidate graph 161"],
    ],
    [34, 34, 113, 85, 231],
    9.4,
)
head("How to audit coverage")
body(
    "Root at an exceptional valence when present. Expose a triangle across a boundary edge of an unfinished disk. Its third vertex is new or on that boundary. Facial 3-cycles allow triangular holes to close. Compare complete cyclic neighbor lists from every eligible oriented root to retain a canonical representative."
)
body(
    "A numerical search proposes small harmonic matrices. A separate integer executable reads the actual graph, reconstructs the pair intervals and checks the lower bound. Every failed graph continues to the next pass. Complete surviving strings are checked against the terminal archive."
)
note(
    "Measured cost",
    "On the logged 12-worker replay, generating and excluding all 291,039 exceptional-degree codes took 238.52 seconds of wall time and 2,051.14 seconds of aggregate child CPU time.",
)
end("Coverage    /    census, families, engine   +   logs/v2/full.txt")

top(4, "Energy certificates", "How angles remove graph 209")
body(
    "Subtract positive spherical harmonic squares from the energy. For a matrix factor at degree l, write M for its column Gram matrix. This leaves a constant negative trace and one signed residual for each pair."
)
expr(r"\psi_{ij}(r)=\frac{1}{r}-2\sum_l M_{l,ij}P_l(1-r^2/2).")
body(
    "For nonedges keep the scalar minimum. Give half of each edge residual to each incident triangle. Transfer a quadratic polynomial in its chord between them, with opposite signs. Weight the corner angles by vertex numbers h. The remaining lower bound is"
)
expr(
    r"2\pi\sum_i h_i+\sum_f\min_{B_f}\left[\sum_{e\subset f}\left(\frac{1}{2}\psi_e+s_{fe}p_e\right)-\sum_{i\in f} h_i\alpha_{fi}\right].",
    15,
)
body(
    "The transfers cancel at the true lengths and the angles at each vertex add to 2π. All three angles in each triangle use the same three lengths. This coupling removes an obstruction that survives every Legendre degree when the pair distributions are independent."
)
head("A small interval cover")
body(
    "Of the 16 degree-five-and-six graphs left by the earlier calculation, 13 close at degree 15. Row 82 closes at degree 23. For row 209 split six contacts at chord 0.87009375. The 64 binary assignments reduce to 16 by checked graph permutations. Each representative has its own degree-21 certificate and a surplus above 0.000262."
)
head("The candidate neighborhood")
body(
    "On row 161 subtract 0.015 times the squared Gram error before taking lower bounds. The resulting ceiling on G is 3.88. A local quartic comparison gives three growth estimates."
)
table(
    ["Domain for positive G", "Certified lower bound on E(Y) − E(X)"],
    [
        ["G ≤ 0.36", "Greater than 0.003 G"],
        ["G ≤ 0.50", "Greater than 0.002 G"],
        ["G ≤ 0.65", "Greater than 0.00001 G"],
    ],
    [198, 299],
)
note(
    "Next geometric target",
    "After orthogonal alignment the displacement norm is between 0.270 and 0.666 in the triangular case. The quadrilateral raises the ceiling to 0.701.",
    clay,
)
end("Triangle bounds    /    angular, equilibrium   +   quadrangle")

top(5, "Families of deletions", "One bound for many graphs")
body(
    "Fix a hull triangulation T of degrees five and six. Delete all edges longer than 0.90. If no pentagon results, no triangle has two deleted sides. Thus the deleted edges form a matching in the dual graph on 50 triangles. The contact degrees can differ from the hull degrees."
)
head("Charge a price for every lost spoke")
body(
    "For a nonedge with k common neighbors in T, let v count deleted spokes from the endpoints to those neighbors. With a = 0.595, b = 0.83122 and l = 0.4112, Cauchy–Schwarz gives"
)
expr(r"t_{ij}\geq\frac{(2ka-v(a-l))^2}{2k(1+(k-1)b)}-1\qquad (k>0).")
body(
    "Tabulate certified prices for each possible v. Select a line through the original price lying below every resulting price, including the case where two deleted spokes hit a single path. Assign its slope to every participating spoke. This turns the energy test into a single affine inequality in the deletion indicators."
)
expr(r"c+\sum_{e\in D}w_e>0\quad\Longrightarrow\quad (T,D)\ \mathrm{excluded}.")
head("Count the positive sums exactly")
body(
    "Keep the unvisited dual vertices that are already matched, together with a histogram of the number of deletions and the total rounded price. The largest frontier had 840 states. No explicit list of all the matchings is generated."
)
table(
    ["Quadrilaterals", "Labeled choices", "Excluded by one bound per parent"],
    [
        ["2–6", "24,986,107,318", "12,485,425,357"],
        ["7–9", "4,304,639,099,596", "2,523,676,769,025"],
        ["10–13", "251,863,387,534,538", "174,515,276,816,380"],
        ["Total", "256,193,012,741,452", "177,051,439,010,762"],
    ],
    [101, 150, 246],
    9.0,
)
note(
    "Interpretation",
    "A choice specifies a parent row and a set of deleted edges. Several choices can represent the same map. Other necessary conditions also eliminate many choices. This count cannot be read as a fraction of the global proof.",
    clay,
)
end("Bulk exclusions    /    budget   +   logs/v2/weighted.txt")

top(6, "Computational budget", "What must fit into one day")
body(
    "The main replay and its final diagonal supplement are short enough to iterate locally. Their timings include generation and fitting where the large graph lists are regenerated. These times exclude discovery of the fixed certificates."
)
table(
    ["Stage", "Measured wall time"],
    [
        ["Geometry and strengthened profile bounds", "42.8 s"],
        ["Local comparisons", "145.2 s"],
        ["Original census and fixed tests", "55.2 s"],
        ["Triangular extension and angular proofs", "395.4 s"],
        ["Single quadrilateral and final diagonals", "302.2 s"],
        ["Other comparisons and bulk tests", "207.6 s"],
        ["Total across two runs", "1,148.3 s   /   19 min 08 s"],
    ],
    [302, 195],
    9.3,
)
head("The bottleneck")
body(
    "Before graph-specific energy tests, the degree and face counts alone permit at least 502,097,808 distinct combinatorial plane maps in a restricted deletion family. Applying the measured triangular rate of 7.05 milliseconds of CPU per code to that many maps would take about 55 hours even with perfect scaling across 18 physical cores."
)
body(
    "This extrapolation is a test of the proposed strategy. A mathematical reduction can bypass most of those maps. The bulk calculation does that for many choices, but leaves over 79 trillion labeled choices in its larger test, before combining other restrictions."
)
head("Two priorities")
body(
    "First, use joint inequalities on adjacent triangles and the equilibrium equations to bridge the remaining displacement interval on graph 161 and its one-edge extension. Second, price entire partially drawn patches before generating their completions. A complete runtime estimate needs a measured count of surviving patches and the cost of the hardest terminal comparisons."
)
note(
    "Status",
    "No complete global certificate or reliable 24-hour upper bound is available yet. The code, arguments and replay logs specify which parts are rigorous and where a new idea is needed.",
    clay,
)
end("Timing    /    logs/v2/full.txt   +   logs/v2/final-diagonals.txt")
c.save()
