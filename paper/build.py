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
file = base / "output/pdf/Thomson-27.pdf"
file.parent.mkdir(exist_ok=True, parents=True)
W, H = 595, 842
X = 49
R = W - X
width = R - X
c = canvas.Canvas(str(file), pagesize=(W, H), pageCompression=1)
c.setTitle(
    "Twenty-seven charges on the sphere | Rigorous reductions and a proposed proof"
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
    text("%02d   /   10" % page, R, 809, 8.5, "Bold", green, "right")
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


def faces():
    global Y
    for j, n in enumerate([3, 4, 5]):
        cx = X + width * (j + 0.5) / 3
        cy = Y + 47
        pts = [
            (
                cx + 43 * math.sin(2 * math.pi * i / n),
                cy - 43 * math.cos(2 * math.pi * i / n),
            )
            for i in range(n)
        ]
        for a, b in zip(pts, pts[1:] + pts[:1]):
            line(*a, *b, green, 1.8)
        c.setDash(4, 3)
        for i in range(2, n - 1):
            line(*pts[0], *pts[i], clay, 1.3)
        c.setDash()
        for v in pts:
            dot(*v, 2.7, dark)
        text(
            ["1 triangle", "2 triangles", "3 triangles"][j],
            cx,
            Y + 103,
            9.5,
            "Bold",
            ink,
            "center",
        )
        text(
            ["no deletion", "one diagonal", "two diagonals"][j],
            cx,
            Y + 117,
            8.6,
            "Sans",
            muted,
            "center",
        )
    Y += 136


top(1, "Research note    /    16 December 2026")
text("Twenty-seven charges", X, 102, 31, "SerB")
text("on the sphere", X, 142, 31, "SerB")
text(
    "Rigorous reductions and a proposed computer-assisted proof",
    X,
    172,
    12.4,
    "Sans",
    green,
)
line(X, 194, R, 194)
sphere(157, 318, 101)
y = 219
text("THE CANDIDATE", 286, y, 9, "Bold", green)
y = para(
    "Two poles and five regular pentagons. Adjacent rings are staggered by 36°. Reflection in the equator and the dihedral symmetries of a pentagon give a group of order 20.",
    286,
    y + 13,
    257,
    "Ser",
    10.7,
    15.4,
)
y = para(
    "The candidate is a strict local minimum modulo rotations. The local calculation allows all perturbations, including those breaking every symmetry.",
    286,
    y + 12,
    257,
    "Ser",
    10.7,
    15.4,
)
text("Certified candidate energy", 286, y + 24, 9, "Bold", muted)
text("287.30261503303916…", 286, y + 47, 15.4, "Mono", ink)
Y = 446
note(
    "Open problem",
    "The global comparison remains open. The checks here restrict every possible minimizer and settle one substantial part of the combinatorial search. They do not prove that the candidate is globally optimal.",
    clay,
)
head("The most useful reduction")
body(
    "Join two charges when their chord is at most 0.90. Every such pair is a true hull edge. The resulting graph is 3-connected, its faces are convex triangles, quadrilaterals or pentagons, and each vertex has three to seven neighbors."
)
body(
    "If every face is triangular and every vertex has five or six neighbors, an independent enumeration gives 271 graphs. Energy bounds eliminate 255, leaving 16 that include the candidate. Other degree patterns and nontriangular faces still require a cover."
)
expr(r"E(Y)=\sum_{1\leq i<j\leq 27}\frac{1}{\|y_i-y_j\|},\qquad y_i\in S^2.", 16)
end("Overview    /    README.md   +   ROUTE.md")

top(2, "Prior proofs", "What made 15 and 16 tractable")
body(
    "A minimizer exists by compactness, with infinite energy assigned at collisions. It is a smooth critical point. Thus every global exclusion can use equilibrium. Once all minimizers are classified, the energy inequality follows for every configuration, including its equality case."
)
head("The earlier non-Lean verification packages")
table(
    ["Feature", "15 points", "16 points"],
    [
        ["Contact threshold", "dot product ≥ 0.2", "dot product ≥ 0.3"],
        ["Upper dot bound", "0.701", "0.717"],
        ["Drawing", "Controlled crossings", "Planar after excluding K₄"],
        ["Complete keys", "250,732", "53,790 after count cuts"],
        ["First exclusions", "250,725", "53,765"],
        ["Residual graph cells", "7", "25"],
    ],
    [158, 151, 188],
    9.2,
)
body(
    "At 15 points the two crossing diagonals of certain four-cliques can be erased while recording their endpoints. At 16 points a geometric correction in a three-point inequality rules out the four-clique. Both proofs grow partial maps from restricted neighborhoods and test entire classes of completions at once."
)
head("Two different roles for harmonic positivity")
body(
    "The addition formula makes each Legendre matrix positive semidefinite. For a graph with chord intervals J and positive semidefinite matrices Z, summing the scalar minima gives a lower bound."
)
expr(
    r"E\ \geq\ -\sum_\ell\mathrm{tr}\,Z_\ell+\sum_{i<j}\min_{r\in J_{ij}}\left(\frac{1}{r}-2\sum_\ell (Z_\ell)_{ij}P_\ell(1-r^2/2)\right).",
    14.3,
)
body(
    "For local exclusions one also uses the positive kernels on the circle about a marked point. The pair potentials are distributed over triples, so that each verified exclusion constrains the whole configuration even when only a few adjacencies are specified."
)
note(
    "Lesson for 27",
    "Keep the inexpensive scalar inequalities for broad pruning. Reserve joint constraints and the local comparison for cases where independent pair minima give an artificially low energy.",
)
end("Sources    /    references/15-README.md   +   references/16-PROOF.md")

top(3, "Global inequalities", "Separation and exposed edges")
body(
    "A rational energy threshold U = 287.302616 suffices for the geometric reductions. A degree-15 Legendre minorant gives a universal lower bound of 287.179283324738025. Its remaining energy budget bounds all positive harmonic squares and scalar residuals together."
)
head("Mark two points and use equilibrium")
body(
    "For the marks X and Y write t = X·Y and d = |X − Y|. For another point z write u = X·z, v = Y·z, r = |X − z| and s = |Y − z|. Project the two force equations toward each other."
)
expr(r"\frac{1+t}{d}+\sum_z\left(\frac{v-tu}{r^3}+\frac{u-tv}{s^3}\right)=0.")
body(
    "Adding a multiple of this identity and completing the harmonic squares on the other 25 points makes the exclusion a test in d, r and s. The closest-pair argument proves d > 0.581. If a pair has no common contact the domain shrinks further."
)
table(
    ["Contact cutoff", "Chord interval forcing a common contact", "Pairs below cutoff"],
    [
        ["0.89", "[0.887, 1.095]", "at least 59"],
        ["0.90", "[0.865, 1.120]", "at least 60"],
        ["0.95", "[0.780, 1.220]", "at least 64"],
    ],
    [105, 268, 124],
    9,
)
head("Two witnesses to failure of exposure")
body(
    "Let n be a unit normal to the two marks, w = n·z and D = u + v − 1 − t. A vector X + Y + λn strictly exposes the segment if D + λw is negative for every other point. For d ≤ 0.90, separation excludes w = 0 whenever D ≥ 0. Incompatible bounds on λ therefore give two points with opposite signs of w."
)
expr(r"\frac{D_1}{|w_1|}+\frac{D_2}{|w_2|}\geq0,\qquad D_i\geq-0.11.")
body(
    "A quadratic majorant of (d/2)D/|w| lets the marked-pair bound charge these two witnesses separately. Three rational chord intervals suffice to rule them out. This proves exposure even at the cutoff and in the presence of coplanar hull faces."
)
expr(r"\frac{dD}{2|w|}\leq D+3.6D^2+0.0003.")
body(
    "Subtract a nonnegative multiple of this upper bound on the two designated points. The sum of their corrections is nonnegative. On the other 23 charges the original bound remains available."
)
end("Proofs    /    zonal/README.md   +   global/README.md, sections 1–2")

top(4, "Plane geometry", "Why the faces have at most five sides")
body(
    "Every direction has a charge with dot product above 0.829. This follows by shifting the harmonic squares towards the center of a hypothetical empty cap. The origin is inside the hull, and every edge of any triangulation of its boundary has chord below 1.12."
)
head("Erase the longer diagonals")
body(
    "The hull triangulation has minimum degree four. The proof uses three cap normals simultaneously, retaining their cross terms. An area comparison then makes every 3-cycle facial. Thus the endpoints of every erased edge have a common contact forming a triangle with two retained sides."
)
body(
    "Mark the erased edges in the dual graph. Each marked edge has an endpoint of marked degree one. A separate three-point calculation, using the supporting plane and stationarity, excludes a triangle with three long sides. The marked components are therefore single edges or paths of length two, together with isolated vertices."
)
faces()
body(
    "The dashed diagonals are erased. Each connected group of triangles becomes one face. The two outside triangles of a three-triangle group cannot add the same vertex, because this would produce a four-clique in a triangulation with all 3-cycles facial."
)
head("Every face is strictly convex")
body(
    "A separate single-point calculation excludes an empty open tangent semicircle of contacts. Every corner is therefore strictly below 180°. Each face fits in a hemisphere, so central projection gives a convex polygon. Two distinct faces cannot share an open diagonal. This rules out a two-vertex separator."
)
expr(r"60\leq m\leq75,\qquad f_4+2f_5=75-m,\qquad 3\leq d_i\leq7.")
body(
    "The upper degree bound uses eight cyclic angle gaps and the residual of a radial energy inequality. Here m counts contacts and f counts faces of the indicated length."
)
end("Proofs    /    fan/TRIANGLE.md   +   global/README.md, sections 3–5")

top(5, "Local comparison", "A target for the global proof")
body(
    "The five ring heights are a, b, 0, −b and −a. The two positive heights begin 0.7538564449703483 and 0.3589242703564897. Outward signs on a two-dimensional parameter box give an interior critical point. The symmetries imply stationarity in every tangent direction."
)
expr(r"G_X(Y)=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2.")
note(
    "Verified local theorem",
    "For any labeled configuration with 0 &lt; G ≤ 0.14, the energy exceeds E(X) + 0.003 G. In particular any global minimizer entering this closed neighborhood must be congruent to X. The squared error counts each unordered pair once.",
)
head("Why this is stronger than a Hessian check")
body(
    "The tangent Hessian is positive by more than 0.35759 perpendicular to the rotation orbit. For a useful radius, align by an orthogonal transformation and retain the cubic terms together. A majorant of the quartic error becomes an inequality on 3,321 quadratic monomials. A Schur complement reduces the main matrix verification to size 459."
)
body(
    "The local comparison also works for an optimally aligned Frobenius displacement at most 1/8. A separate stationarity check excludes a second critical point at positive squared Gram error up to 0.072. The candidate energy has a certified enclosure of width 10 to the power −100."
)
head("A scalar certificate sufficient for localization")
body(
    "Let τ contain rational approximations to the 351 reference dot products with error below 0.000001. For each minimizer it suffices to find one labeling satisfying the following inequality."
)
expr(r"E(Y)-0.003\,G_{\tau}(Y)\ \geq\ 287.3022 .", 17)
body(
    "The upper threshold gives Gτ below 0.138667. The triangle inequality in the 351 components gives G below 0.14. A separate verified test uses a linear functional of the Gram matrix instead, with weights supplied by the code."
)
body(
    "Two close competing centers also have certified exclusion neighborhoods. Squared Gram radii 0.24 and 0.25 suffice for centers 29 and 209. Both have negative-curvature directions. Exact stationarity of those centers is unnecessary."
)
end("Proofs    /    local/README.md   +   local/projection.py")

top(6, "Conditional census", "A complete enumeration in one class")
note(
    "Hypothesis for this page",
    "Suppose the 0.90 contact graph is already a triangulation, and every vertex has degree five or six. This hypothesis remains unproved for a global minimizer.",
    clay,
)
body(
    "Euler forces 12 vertices of degree five and 15 of degree six. Start with a pentagonal fan. Across a chosen boundary edge of an unfilled disk, the next triangle introduces a new vertex or uses one of the disk’s boundary vertices. The two possible subdisks have determined boundaries. A triangular hole closes immediately."
)
body(
    "Reject excessive degrees and any third common neighbor of an edge. Once a vertex no longer occurs on a boundary, its degree is final. A code rooted at an ordered triangle records every adjacency after deterministic relabeling. Membership is checked by full equality."
)
table(
    ["Independent replay", "Count", "Meaning"],
    [
        ["Search nodes", "1,392,854", "All continuations before final matching"],
        ["Rooted leaves", "27,462", "Every leaf matches a catalogue row"],
        ["Catalogue", "271", "Distinct unrooted graphs"],
        ["Direct exclusions", "254", "One inequality per graph"],
        ["Additional exclusion", "1", "Two closed children for row 4"],
        ["Still open", "16", "Including the candidate, row 161"],
    ],
    [159, 87, 251],
    9.2,
)
head("The remaining zero-based row numbers")
text(
    "7   27   32   39   46   81   82   112   122   150   159   161   178   209   244   245",
    X,
    Y + 11,
    9.25,
    "Mono",
    ink,
)
Y += 30
body(
    "The split for row 4 uses the dot product of labels 8 and 14 at −0.315. The two degree-17 inequalities clear the sharper upper bound by more than 0.000439 and 0.000948 respectively."
)
head("Reuse across a different class")
body(
    "If the completed hull triangulation has these degrees and one edge is missing from the contact graph, recomputing the interval tables with the same factors excludes 11,795 of 20,325 row/edge choices. The count includes repetitions under isomorphism."
)
end("Proofs    /    census/README.md   +   graph/check_split.py")

top(7, "Additional cases", "When a single feature changes")
body(
    "The same recursion gives covers in four further classes. A vertex exception requires all faces to be triangular and every other vertex to have degree five or six. A face exception requires all vertices to have degree five or six and every other face to be triangular."
)
head("A temporary center reduces a polygon to a fan")
body(
    "Insert one artificial vertex in the exceptional polygon and join it to all corners. This creates a triangulation with 28 vertices. Convexity forbids a diagonal among the old contacts in the polygon, so the new 3-cycles are facial. Discount the auxiliary spokes when checking degrees. The center is removed before any energy calculation."
)
table(
    ["Unique exception", "Graph codes", "Reused exclusions", "Fresh exclusions"],
    [
        ["Degree four", "1,416", "343", "–"],
        ["Degree seven", "2,784", "342", "–"],
        ["Quadrilateral", "8,107", "1,300", "–"],
        ["Pentagon", "1,311", "0", "1,311"],
    ],
    [153, 97, 131, 116],
    9.1,
)
body(
    "The canonical codes retain the full adjacency lists and both choices of orientation. An exclusion is valid for a code even if the corresponding spherical realization is unknown."
)
head("What can be shared")
body(
    "The harmonic factors are positive semidefinite for every permutation of their columns. For a new graph, recompute the 351 pair types, then look up the verified scalar prices. This reuses the ordinary archive for 1,985 more exclusions. Recording those assignments takes about 34 kB."
)
body(
    "Fresh factors exclude 1,300 of the 1,311 pentagon codes. The remaining 11 close after splitting over the five possible tips of the pentagon triangulation. Both inserted diagonals share a supporting triangle. Its plane gives a linear inequality between the three dot products, which costs only a change to the first harmonic."
)
note(
    "Verified exclusion",
    "A minimizer cannot have exactly one pentagon, all other faces triangular, and every contact degree five or six. This result leaves maps with additional exceptions open. These families may overlap the deletion counts on page 6.",
)
end("Proofs    /    census/EXCEPTIONS.md   +   census/pentagon.py")

top(8, "A limitation and a remedy", "Where pairwise inequalities fail")
body(
    "For each pair assign a rational probability distribution to its dot product. If the matrices of expected Legendre values are positive semidefinite for every degree, averaging the scalar inequalities bounds the best possible zonal lower bound by the expected energy."
)
expr(
    r"B_\ell=\left[\int P_\ell(t)\,d\mu_{ij}(t)\right]_{ij}\succeq 0\quad(\ell=0,1,\ldots).",
    16,
)
body(
    "Three exact examples have this property. Each passes the first 1,800 degrees by integer computation and all higher ones by a decreasing recurrence norm and weighted diagonal dominance. These are formal distributions. They need not arise from configurations in three dimensions."
)
table(
    ["Example", "Upper bound on mean energy", "Rank violation factor"],
    [
        ["Candidate, small box", "287.302515230", "> 17.578"],
        ["Candidate, larger box", "287.296870789", "> 1.473"],
        ["Competitor 209", "287.300733099", "> 1.219"],
    ],
    [161, 183, 153],
    9.1,
)
body(
    "The larger box has dot errors at most 0.050001 and still permits an expected sum of squared Gram errors above 0.19. Thus a single graph-wide pairwise certificate with the exterior penalty cannot guarantee entry into the local region."
)
head("A four-point cut in three dimensions")
body(
    "Take a triangle whose row matrix B has BBᵀ ≥ γI. Add a fourth point, use T for this four-point Gram matrix, and choose a reference M of unit diagonal. Take a vector z with (Mz)ₐ = 0 on the three anchors. Since B is square, its lower singular value also controls the norm of the vector sum with coefficients z."
)
expr(
    r"\gamma z^{\mathsf{T}}Tz\ \leq\ \sum_{a=1}^3\left(\sum_i z_i(T_{ai}-M_{ai})\right)^2.",
    15,
)
body(
    "Weighted Cauchy turns the right side into six scalar quadratics. This rejects each of the three witnesses by the factors in the table. Numerical reoptimization still finds other relaxed solutions. Joint triangle constraints and subdivision remain important."
)
note(
    "What the ratios measure",
    "Each factor is a lower bound for the ratio of the averaged left side to the Cauchy upper bound for the right side. A ratio above one rules out that specific distribution.",
)
end("Proofs    /    graph/README.md   +   rank/README.md")

top(9, "Proposed computation", "The next two decisive tests")
head("1     Close graphs 161 and 209 first")
body(
    "For 161, search the exterior of the local neighborhood. For 209, exclude the exterior of its competitor ball. Use a labeled face as an anchor. Every contact triangle has Gram matrix A strictly above 0.08 I, by checking the eight corners of the contact box."
)
body(
    "For another label v let qᵥ be its three products with the anchor. Rank three imposes an exact shared equation. Require it also on the diagonal."
)
expr(r"(\det A)\,T_{ij}=q_i^{\mathsf{T}}\mathrm{adj}(A)\,q_j .", 16.5)
body(
    "For adjacent triangular faces use their common two-point base C. The opposite vertices k and l have base product vectors b and positive height magnitudes h. They lie on opposite sides, so the sign in the next formula is fixed."
)
expr(
    r"T_{kl}=b_k^{\mathsf{T}}C^{-1}b_l-h_k h_l,\qquad h_v^2=1-b_v^{\mathsf{T}}C^{-1}b_v.",
    15.2,
)
body(
    "Start with interval contraction of all six products. Add four-point cuts, force identities and shared triangle bounds to the residual cells. Split a pair whose scalar minima stay far apart. Reuse an automorphism only after proving the images cover the parent."
)
head("2     Prune exceptional neighborhoods before expanding")
body(
    "Start with a pentagon, then a quadrilateral when no pentagon exists. For fully triangular maps with exceptional degrees, start at a vertex of degree four or seven. Mark only the offending patch and put the unseen points into classes. A patch inequality valid for every completion removes an entire subtree."
)
body(
    "The next test is a pentagon in an arbitrary map. Use the supporting-plane bound from page 7 on its central triangle, which has two long edges. Include the two outer tips and their opposite-side equations. If the whole patch resists exclusion, pass its narrowed intervals to every later occurrence."
)
note(
    "Decision criterion",
    "Measure checked bytes and surviving cases on these tests before expanding the census. The size of the full computation is still uncertain. A finite fallback follows from compactness if the conjectured uniqueness is true.",
)
end("Plan and stopping argument    /    ROUTE.md")

top(10, "Reproducibility", "How to audit the result")
body(
    "The verification package is self-contained apart from Python, NumPy, python-flint and a C++20 compiler. The optional searches also use numerical optimizers. The proof checks consume the rounded data directly. They make no network calls."
)
rect(X, Y, width, 53, dark)
text(".venv/bin/python verify.py", X + 13, Y + 21, 11, "Mono", "#FFFFFF")
text(
    "Runs all five stages from the project directory.",
    X + 13,
    Y + 40,
    9.1,
    "Sans",
    "#D2EBE6",
)
Y += 67
table(
    ["Stage", "Checked scope"],
    [
        ["geometry", "Separation, cap, contacts, convex faces and local obstructions"],
        ["local", "Stationary candidate, local growth and competitor regions"],
        ["graph", "Disk recursion, graph bounds and one-edge deletions"],
        ["methods", "All-degree obstructions and exact four-point tests"],
        ["extra", "Alternative thresholds and conditional graph bounds"],
    ],
    [100, 397],
    9.7,
)
body(
    "The full replay took a few minutes on the development machine. This timing covers the results in this note. The uncompleted global comparison has no measured runtime. The log records margins and the exact list of checked programs."
)
head("Sources and conventions")
body(
    "The two earlier repositories were studied through their analytic manuscripts and the independent non-Lean verification packages. Their archived computations were not rerun. The distinctions between those packages and the formalized graph counts matter for reproducing the comparison on page 2."
)
links = [
    (
        "15-point proof  /  reduction/twelve",
        "https://github.com/lukasliehr/Thomson-15-Points/tree/dfd99ebf0dd46cd001c20d7a79033d0934b56c69/Certificates/Reference/reduction/twelve",
    ),
    (
        "16-point proof  /  smaller",
        "https://github.com/lukasliehr/Thomson-16-Points/tree/094168ed9815742b62607a49b38f8a9c9fc9f3be/Certificates/Reference/smaller",
    ),
    (
        "Cambridge Cluster Database  /  Thomson candidates",
        "https://www-wales.ch.cam.ac.uk/~wales/CCD/Thomson/table.html",
    ),
    (
        "Related use of hull triangulations for 11 points",
        "https://hexagonmath.org/2612.01999v1",
    ),
]
for s, url in links:
    text(s, X, Y + 10, 9.7, "Bold", green)
    c.linkURL(
        url,
        (X, H - Y - 13, X + pdfmetrics.stringWidth(s, "Bold", 9.7), H - Y + 1),
        relative=0,
        thickness=0,
    )
    Y += 21
Y += 7
body(
    "The Cambridge table identifies the candidate family. Its stationary parameters and all local energy bounds were computed independently. Integer row numbers are zero-based. Throughout the note a chord is a Euclidean distance on the unit sphere, and the energy counts unordered pairs once."
)
end("Replay    /    verify.py   +   logs/replay.txt")
c.save()
