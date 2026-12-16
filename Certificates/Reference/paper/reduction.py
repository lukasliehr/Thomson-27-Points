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
file = base / "output/pdf/Thomson-27-v3.pdf"
file.parent.mkdir(exist_ok=True, parents=True)
W, H = 595, 842
X = 49
R = W - X
width = R - X
c = canvas.Canvas(str(file), pagesize=(W, H), pageCompression=1)
c.setTitle("Twenty-seven charges on the sphere | Reduction to quadrilaterals")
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
    text("%02d   /   07" % page, R, 809, 8.5, "Bold", green, "right")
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


top(1, "Worldstream    /    16 December 2026")
text("Twenty-seven charges", X, 102, 31, "SerB")
text("on the sphere", X, 142, 31, "SerB")
text(
    "A computer-assisted reduction to one through seven quadrilaterals",
    X,
    172,
    12.1,
    "Sans",
    green,
)
line(X, 194, R, 194)
sphere(157, 318, 101)
y = 219
text("THE REFERENCE CONFIGURATION", 286, y, 9, "Bold", green)
y = para(
    "Two poles and five staggered pentagons. The nonzero heights are approximately ±0.753856445 and ±0.358924270. The exact heights are isolated by interval arithmetic.",
    286,
    y + 13,
    257,
)
y = para(
    "A minimizer’s symmetry is never assumed. Orthogonal transformations and arbitrary relabelings are allowed.",
    286,
    y + 11,
    257,
)
text("Certified unordered Coulomb energy", 286, y + 23, 9, "Bold", muted)
text("287.30261503303916…", 286, y + 46, 15.2, "Mono")
Y = 429
note(
    "The triangular contact case is settled",
    "Join the pairs of a global minimizer at chord distance at most 0.90. If every face is triangular, the minimizer is congruent to the reference. This covers all possible degree patterns.",
)
head("What a different minimizer would require")
body(
    "There must be one to seven quadrilaterals. With just one, the contact graph and every hull triangulation must each have a degree outside five and six."
)
body(
    "The proof couples all 351 dot changes and uses a quartic estimate from stationarity."
)
expr(r"E(Y)=\sum_{1\leq i<j\leq27}\frac{1}{\|y_i-y_j\|},\qquad y_i\in S^2.", 16)
note(
    "Global problem remains open",
    "There are 176 contact count profiles left. The first screening pass looks feasible in one day. The full runtime is unknown.",
    clay,
)
end("Overview    /    PROOF.md   +   README.md")

top(2, "The contact graph", "From a minimizer to a plane map")
body(
    "Choose any global minimizer Y. Its tangential forces vanish. A trial configuration bounds its energy, which in turn limits the harmonic moments. Completing squares with marked points or a supporting normal gives strong geometric restrictions."
)
head("Two graphs on the same charges")
body(
    "H joins every chord through 0.90. T triangulates the boundary of the convex hull, with arbitrary diagonals on flat facets. Every edge of H is strictly exposed. Projecting radially gives a spherical embedding with strictly convex contact faces. All 3-cycles of T are faces."
)
table(
    ["Geometric condition", "Rigorous implication"],
    [
        ["Any pair", "Chord greater than 0.581"],
        ["Any direction", "Support height greater than 0.840"],
        ["Hull triangles", "All sides below 1.08518, one below 0.856"],
        ["Nonedge with no common contact", "Chord greater than 1.190"],
        ["With just one common contact", "Chord greater than 0.980"],
        ["With two adjacent common contacts", "Chord greater than 0.905"],
    ],
    [218, 279],
    9.2,
)
head("Why the pentagons disappear")
body(
    "At each inserted diagonal the opposite Euclidean angles have cosines with nonnegative sum. Multiply by a nonnegative function of the diagonal length. Combine these terms with vertex angle sums, harmonic lower bounds and residual costs for the opposite pairs."
)
body(
    "A marked pentagon has five corners in three distinct roles. Price those roles separately and transfer quadratic polynomials on the boundary edges between the inside and the outside. The terms cancel on the actual map. The final marked computation rules out every remaining one-pentagon profile, with energy surplus above 0.0000347."
)
note(
    "The resulting restriction",
    "T has 75 edges. The contact graph has 75 − q, where q is the number of quadrilaterals and q ≤ 7. No two deleted sides lie in the same triangle. In the dual graph they form a matching.",
)
end("Global geometry    /    narrow   +   geometry3")

top(3, "Geometric comparison", "A bound on all 351 changes")
body(
    "The triangular census has one surviving graph, row 161. With one quadrilateral and contact degrees five and six, code 434 is the last candidate. Its geometric completion has the same 74 mandatory contacts and one exceptional chord. Use the same labeling in both cases."
)
expr(
    r"T_Y=YY^{\top},\quad G=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2,\quad D=\min_{O\in O(3)}\|YO-X\|_F.",
    14,
)
head("Use the dimension of the sphere")
body(
    "The second harmonic gives a bound of 0.469 on each eigenvalue deviation of the three-dimensional second moment from 9. Project off the columns of X. The squared length left after projecting Y is at most the squared displacement in an optimal alignment."
)
expr(r"P=X(X^{\top}X)^{-1}X^{\top},\qquad Y^{\top}(I-P)Y\preceq D^2I.")
body(
    "Given the preceding Gram bound, one can bound D and allow for rounding P. With a safe number η just above the resulting squared radius, congruence by Y gives"
)
expr(
    r"(8.53-\eta)T_Y\preceq T_YP T_Y\preceq9.47T_Y,\qquad T_Y(I-P)T_Y\preceq\eta T_Y.",
    14,
)
head("Turn the matrix constraint into triangle tests")
body(
    "Take positive semidefinite multipliers on these inequalities and expand at a rational Gram center. Retain the diagonal quadratic terms and the cross terms between sides of each face. A positive matrix of order 351 proves the remaining square may be dropped after a suitable linear shift."
)
body(
    "The remaining lower bound separates into pairs and triangles. The angles in each triangle share three lengths. Summing the angles around a vertex gives exactly 2π. Opposite polynomial transfers cancel on the shared sides."
)
table(
    ["Case", "Incoming G ceiling", "Final G ceiling"],
    [
        ["161, triangular", "3.88", "1.861"],
        ["434, one variable diagonal", "4.28", "2.387"],
    ],
    [218, 151, 128],
    9.3,
)
note(
    "A strict margin",
    "The worst long-edge window gives G below 2.378268 before the conservative rounding in the table. The stationary comparison reaches 2.38892992.",
)
end("Exterior comparison    /    rigidity   +   angular")

top(4, "Stationary comparison", "Why the two bounds now overlap")
body(
    "Write d = Y − X after alignment. Pair the difference between the two constrained gradients with d and denote the result by J. Both configurations are stationary, so J vanishes. For a fitted positive number γ, prove strict positivity of"
)
expr(r"(1+2\gamma)(E(Y)-E(X))-\gamma J.")
body(
    "This combination preserves the quadratic term and changes the higher order costs. At each pair let s be the reference chord, r the new chord, v the old chord vector, and e its change. Put u = r/s − 1. The energy remainder after the linear term in the dot product, in units of 1/s, has the simple form"
)
expr(r"\frac{u^2(3+u)}{2(1+u)},\qquad 2v\cdot e+\|e\|^2=s^2(2u+u^2).")
body(
    "The force correction and this identity permit a two-variable polynomial bound for each pair. The resulting quartic is checked on all 81 displacement coordinates. A matrix on linear and quadratic monomials has order 3,402. Exact monomial identities and an integer residual verify positivity."
)
head("The local domains")
table(
    ["Displacement range", "Allowed lengths among ten specified edges"],
    [
        ["0 < D ≤ 0.475", "All ten at most 1.027875"],
        ["0.475 < D ≤ 0.500", "At most one above 0.90, through 1.027875"],
        ["0.500 < D ≤ 0.520", "At most one above 0.90, through 1.027875"],
        ["0 < D ≤ 0.520", "Additional case with all ten at most 0.93"],
    ],
    [163, 334],
    9.2,
)
body(
    "The other 65 reference edges stay at most 0.90. Reference nonedges obey the indicated distance windows in the proof. In the middle rows only one exceptional interval incurs a loss. The previous displacement bound absorbs that loss."
)
expr(r"G\geq D^4/12,\qquad G\geq 8.97D^2-D^4/2.")
note(
    "Conclusion",
    "For the two remaining graphs, the new Gram bounds imply D below 0.520. A different stationary configuration in these domains costs more energy. Equality gives exactly the reference, which also eliminates code 434.",
)
end("Interior comparison    /    shell   +   equilibrium")

top(5, "Enumeration", "The full domain of parent graphs")
body(
    "Write a and b for the numbers of hull vertices of degrees four and seven. No other degree outside five and six is possible. Vertex roles in each quadrilateral and harmonic matrices indexed by hull degree give"
)
expr(r"a\leq3,\quad b\leq3,\quad a+b\leq4,\quad n_5=12-2a+b,\quad n_6=15+a-2b.", 14)
body(
    "The following table counts complete parent codes, before identifying long edges. Each entry is generated by a disk recursion that tests complete cyclic neighbor lists. The count is for a covering list, which can include unrealizable maps."
)
table(
    ["a     /     b", "0", "1", "2", "3"],
    [
        ["0", "271", "2,784", "12,767", "27,108"],
        ["1", "1,416", "24,816", "164,566", "506,930"],
        ["2", "3,107", "78,787", "755,285", "—"],
        ["3", "2,796", "107,546", "—", "—"],
    ],
    [97, 100, 100, 100, 100],
    9.7,
)
note(
    "1,688,179 parent codes",
    "The entire parent domain now has 13 degree pairs. No decision about which chords exceed 0.90 is needed to generate this list.",
)
head("How the counts are coupled")
body(
    "At each vertex record x incident quadrilaterals opposite a deleted edge and y at its endpoints. The contact degree is the hull degree minus y. The two totals over all vertices must both equal 2q. A discrete recurrence prices these incidences using a lower bound for each star."
)
body(
    "A class-dependent outer bound then rules out further hull profiles. Each harmonic degree has a positive matrix on at most four classes. The checker verifies scalar residuals for nonedges and angular inequalities for every ordered triple of classes in a face."
)
body(
    "For q = 1 the special pair (1, 3) is excluded as well. If the hull has only degrees five and six, all 20,325 single-edge deletions are now excluded, including those that produce a degree-four contact vertex."
)
end("Combinatorial cover    /    valence   +   hulls   +   deletion")

top(6, "What remains", "One inequality for many choices")
body(
    "A parent has 75 edges. Even restricting to seven deletions leaves far too many possibilities to refit a separate matrix for each one. The new screening test fits a single family of matrices and assigns signed prices to the missing edges."
)
head("An affine price for a lost path")
body(
    "Suppose a nonedge has k selected common neighbors in the parent and v of the 2k spokes are deleted. Compute the certified scalar residual price c(v) for each possible v. For any slope s the inequality"
)
expr(r"c(v)\geq\min_j\{c(j)-sj\}+sv")
body(
    "moves the variable part to a weight on each contributing spoke. Each triangular face allows at most one deletion. A nonnegative face multiplier therefore gives a further valid change of weights. Sum the q smallest weights to bound every choice of size q."
)
head("Results of the stratified pilot")
body(
    "Worldstream processed every parent in profile (0, 0) and 400 sampled parents from each other profile. The last column counts sampled parents on which the test excluded every matching of that size."
)
table(
    [
        "Quadrilaterals",
        "Contact count profiles still open",
        "Parents screened out of 5,071",
    ],
    [
        ["1", "15", "4,543"],
        ["2", "26", "4,471"],
        ["3", "29", "4,361"],
        ["4", "31", "4,176"],
        ["5", "31", "3,889"],
        ["6", "30", "3,521"],
        ["7", "14", "3,098"],
    ],
    [99, 199, 199],
    8.9,
)
note(
    "Different units",
    "The 176 contact profiles describe necessary counts. The pilot counts labeled parent codes. The two columns cannot be added or interpreted as a fraction of the full proof.",
    clay,
)
end("Shared bounds    /    hulls   +   logs/worldstream/hulls.txt")

top(7, "Computational budget", "What fits into one day")
body(
    "The Worldstream core replay used an AMD EPYC 9355P with 20 workers. It regenerated all parent codes and verified the proved reductions. Fresh numerical proposals in the large sweeps are included. Discovery of the fixed certificates is separate."
)
table(
    ["Stage", "Elapsed time"],
    [
        ["Global geometry and strengthened initial profiles", "30.8 s"],
        ["Initial graph cover and triangular exclusions", "164.8 s"],
        ["Single quadrilateral and both diagonal choices", "135.7 s"],
        ["Polygon, rank and stationary comparisons", "82.3 s"],
        ["Hull valences and full parent enumeration", "39.9 s"],
        ["One deleted edge in the degree-five-and-six hulls", "69.4 s"],
        ["Core replay", "522.9 s   /   8 min 43 s"],
    ],
    [339, 158],
    9.0,
)
head("What the pilot supports")
body(
    "In a separate 14-worker run, the two shared tests took about 115 seconds for 5,071 parents including the census. Scaling the observed processing time of each degree pair to its population projects about 4.2 hours for the first pass under similar load."
)
body(
    "The same weighting projects roughly 288,000 parents still needing work at one or more cardinalities. Their harder cases could dominate the total time. The exhaustive first pass has not been run."
)
head("Next computation")
body(
    "Accumulate several affine prices per remaining parent and minimize their nonnegative combinations over matchings. Generate additional cuts only on the masks that survive. When those cuts stall, use angle constraints on each face with a separate price for each possible long side."
)
note(
    "Assessment",
    "The first pass looks feasible within a day. There is no verified 24-hour bound for the complete proof. The remaining task is to exclude the full set of admissible quadrilateral configurations.",
    clay,
)
end("Timing    /    logs/worldstream/core.txt   +   ROUTE.md")
c.save()
