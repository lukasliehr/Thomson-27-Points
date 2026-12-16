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
file = base / "output/pdf/Thomson-27-CAP.pdf"
file.parent.mkdir(exist_ok=True, parents=True)
W, H = 595, 842
X = 49
R = W - X
width = R - X
c = canvas.Canvas(str(file), pagesize=(W, H), pageCompression=1, invariant=1)
c.setTitle("Twenty-seven charges on the sphere | Computer-assisted proof")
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
    assert pdfmetrics.stringWidth(s,font,size) <= width+1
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
    c.bookmarkPage(str(n))
    c.addOutlineEntry(title or "The 27-point Thomson problem",str(n))
    text("THOMSON     /     27", X, 34, 8.7, "Bold", green)
    text(tag.upper(), R, 34, 8.5, "Bold", muted, "right")
    line(X, 46, R, 46)
    if title:
        assert pdfmetrics.stringWidth(title,"SerB",22.2)<width
        text(title,X,88,22.2,"SerB")
        Y = 107
    else:
        Y = 65


def end(ref):
    print(page, round(Y, 1), "body ends, maximum 774")
    assert Y <= 774, (page,Y)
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
                raise ValueError((row,cell,w))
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



def diagram():
    global Y
    y=Y
    # Schematic, intentionally not a metric drawing.
    def picture(cx,diagonal):
        corners=[(cx-61,y+66),(cx-8,y+13),(cx+61,y+54),(cx+6,y+105)]
        if diagonal:
            c.setDash(4,3)
            line(*corners[0],*corners[2],clay,1.7)
            c.setDash()
        for i,z in enumerate(corners):
            line(*corners[i-1],*z,teal,1.4)
        for i,(x0,y0)in enumerate(corners):
            dot(x0,y0,3.8,clay if i%2==0 else ink)
            text("XZYV"[i],x0+[-14,-3,8,-3][i],y0+[3,-6,3,14][i],9,"Bold",ink)
        text("Triangulated hull" if diagonal else "Contact graph",cx,y+140,9.3,"Bold",green,"center")
    rect(X,y-4,width,158,light)
    picture(X+124,True)
    picture(X+373,False)
    text("remove XY",W/2,y+52,8.2,"Bold",clay,"center")
    line(W/2-24,y+64,W/2+24,y+64,clay,1.2)
    for sign in (-1,1):line(W/2+18,y+64+sign*4,W/2+24,y+64,clay,1.2)
    Y+=169

top(1,"Computational geometry    /    16 December 2026")
text("The 27-point",X,99,31,"SerB")
text("Thomson problem",X,139,31,"SerB")
text("A guide to the computer-assisted proof and its verification",X,169,12,"Sans",green)
line(X,190,R,190)
sphere(157,311,100)
y=218
text("THE REFERENCE CONFIGURATION",285,y,8.8,"Bold",green)
y=para("The north and south poles together with five regular pentagons form a stationary configuration. Successive rings differ in longitude by 36 degrees.",285,y+13,257)
y=para("The two positive heights are about 0.753856445 and 0.358924270. The calculation uses an isolating box for the exact heights.",285,y+10,257)
text("Energy, one term per unordered pair",285,y+24,9,"Bold",muted)
text("287.30261503303916…",285,y+48,15.2,"Mono")
Y=429
note("Theorem subject to the supplied checks","The configuration above minimizes Coulomb energy among 27 points on the unit sphere in three dimensions. Equality determines it up to an orthogonal transformation and relabeling.")
expr(r"E(Y)=\sum_{1\leq i<j\leq 27}\frac{1}{\|y_i-y_j\|},\qquad \|y_i\|=1.",16)
head("What the argument has to exclude")
body("Choose any global minimizer. An analytic reduction places it in a finite collection of contact maps. The triangular case ends in a local uniqueness proof. All nontriangular cases are excluded by energy or stationarity.")
body("This note explains how the comparisons fit together. The mathematical lemmas, source, certificate data and replay instructions are part of the proof. Page 10 gives a reading order and the full command.")
text("github.com/lukasliehr/Thomson-27-Points",X,Y+7,9.4,"Mono",green)
c.linkURL("https://github.com/lukasliehr/Thomson-27-Points",(X,H-Y-12,X+238,H-Y+6),relative=0)
Y+=20
end("Overview    /    README.md   +   PROOF.md")

top(2,"Geometric reduction","Two graphs on the same points")
body("Take the energy to be infinite at a collision. Compactness gives a minimizer Y. Its tangential forces vanish, and its energy is at most the energy of the reference X. The construction imposes no symmetry or proximity condition on Y.")
head("From chords to faces")
body("Join all pairs at chord distance at most 0.90 to make the contact graph H. Triangulate the boundary of the convex hull, choosing a diagonal on a flat face as needed, and project radially. Call the triangulation T. Every contact is an exposed edge, and every 3-cycle of T bounds a face.")
table(["Necessary condition","Certified geometric bound"],[
    ["Separation of any pair","Chord greater than 0.581"],
    ["Support in every direction","Height greater than 0.840"],
    ["Hull side","Chord below 1.08518"],
    ["No common contact","Nonedge chord greater than 1.190"],
    ["One common contact","Nonedge chord greater than 0.980"],
    ["Two adjacent common contacts","Nonedge chord greater than 0.905"]],[227,270],9.2)
head("The only nontriangular faces")
body("The exposed-edge argument and the structure of long chords leave triangles, quadrilaterals and pentagons. Harmonic and angular inequalities remove all pentagons and limit the number q of quadrilaterals to seven. The last two nonedge bounds above apply in this reduced domain.")
diagram()
body("No triangle belongs to two mergers. The long edges form a dual matching. The 50 triangles have 75 distinct sides in total, giving 75 minus q contacts.")
end("Geometry    /    zonal   +   global   +   fan   +   narrow   +   geometry3")

top(3,"Harmonic bounds","A lower bound that can be shared")
body("For degree l let M be a positive semidefinite matrix indexed by the points. The addition formula for spherical harmonics makes the Legendre matrix of the pair products positive semidefinite as well. The trace of their product is nonnegative.")
expr(r"R_{ij}(r)=\frac{1}{r}-\sum_{\ell=1}^{d}M_{\ell,ij}P_\ell(1-r^2/2).")
expr(r"2E(Y)\ \geq\ -\sum_{\ell=1}^{d}\mathrm{tr}\,M_\ell+2\sum_{i<j}R_{ij}(r_{ij}).")
body("Some comparisons also subtract degree-zero constants and add back their exactly known total. A single polynomial works on large families. Later comparisons distinguish classes of vertices or even give every labeled pair its own polynomial.")
head("Price an actual triangle")
body("Reserve the charges described on the next page before bounding the 276 outside pairs on their chord intervals. On each of the 50 faces f, let Y<sub>f</sub> be the sum of its three edge residuals and the face adjustments. Bound the following expression throughout its chord box.")
expr(r"m_f\ \leq\ Y_f-\sum_{i\in f}b_i\,\theta_{fi}-\sum_{e\subset f}\sigma_{fe}P_e(r_e).")
body("The spherical angle at corner i is θ. Use a single coefficient b at that vertex in all its incident faces. Use opposite signs on the two copies of the polynomial at each edge. Summing restores 2π times the sum of b and cancels all polynomial transfers.")
head("At most 200 local minima per parent")
body("A face has one all-short state and at most three states with one long edge. Relative to the all-short price, changing edge e affects two faces. Let its weight be the sum of those two price differences. With c the baseline after subtracting the trial energy U, the bound is")
expr(r"2(E-U)\ \geq\ c+\sum_{e\in D}w_e,\qquad D=E(T)\setminus E(H).",15)
note("Why this saves work","For fixed coefficients, any matching selects exactly 50 of these local prices. One certificate can exclude many thousands of different assignments. Each assignment is checked against its own sum.")
end("Shared inequality    /    valence   +   endgame/SIX.md   +   frontier/SHARED.md")

top(4,"A four-point comparison","Using the opposite diagonal")
body("Let X and Y be the endpoints of a long side of length d. The opposite vertices of its two triangles are Z and V. Write ρ for the length of ZV and S for the sum of squares of the four perimeter lengths. Both diagonals exceed 0.90.")
head("Two estimates across the same edge")
body("First, the two Euclidean angles opposite the hull edge have a nonnegative sum of cosines. This follows by rescaling a supporting normal and using that Z and V lie on opposite sides of the plane through the origin and XY. The nonnegative multiplier μ depends only on d. For a face with other sides r and s, subtract")
expr(r"\mu(d)\,\frac{r^2+s^2-d^2}{rs}.")
body("Second, expanding the squared norm of Z + V minus λ times X + Y gives an upper bound valid for every real λ.")
expr(r"\rho^2\leq 4+\lambda^2(4-d^2)-8\lambda+\lambda S.")
body("Suppose the otherwise unused residual of the opposite pair pays an affine function a minus b times its squared length, with b nonnegative. Add the following term at each incident face.")
expr(r"a-b[4+\lambda^2(4-d^2)-8\lambda+2\lambda(r^2+s^2)].")
body("The average of the two terms is at most the available charge. The last certificates take λ = 0.96 + 0.72(d − 0.90) and interpolate between two affine minorants with weight")
expr(r"1-\left(\frac{1.086-d}{0.186}\right)^8.")
head("Accounting for an opposite pair only once")
body("A positive charge across a short side needs four short perimeter sides and an opposite chord below the square root of 1.085. The lens bound then gives exactly two common contacts. Those determine the charged side uniquely and prevent overlap with the other diagonal of a quadrilateral.")
note("The geometric hypothesis matters","The cosine inequality uses a genuine hull edge. An arbitrary diagonal inserted into a convex contact face can be used for angle closure without assuming this stronger property.",clay)
end("Diagonal transfers    /    narrow/README.md   +   wedge/README.md")

top(5,"Census and marked vertices","Counting without choosing long edges")
body("Let a and b count the degree-four and degree-seven vertices of T. The initial local estimates give hull degrees from four to seven. A class-dependent harmonic bound gives the following restrictions and Euler identities.")
expr(r"a,b\leq 3,\quad a+b\leq4,\quad n_5=12-2a+b,\quad n_6=15+a-2b.")
table(["a     /     b","0","1","2","3"],[
    ["0","271","2,784","12,767","27,108"],["1","1,416","24,816","164,566","506,930"],["2","3,107","78,787","755,285",""],["3","2,796","107,546","",""]],[97,100,100,100,100],9.7)
body("The entries count complete codes in a recursive disk enumeration. The recursion retains at least one representation of every required triangulation. It need not test geometric realizability.")
head("Mark a root of degree h")
body("Call its neighbors N and all other nonroot vertices F. The neighbor ring is induced because every 3-cycle bounds a face. Exactly h faces contain the root, and h others contain two neighbors. The number of faces with just one neighbor is")
expr(r"t=\sum_{v\in N}(\deg_T(v)-4).")
body("Separate harmonic classes for the root, N and F restrict t and the two roles in a quadrilateral. If a vertex is opposite x long edges and meets y long edges, its contact degree is h − y. Summing x and summing y both give 2q. The recurrence also keeps the two totals separately in N and F.")
head("A price for every degree triple")
body("The sorted corner degrees take 20 possible values on a triangle. Add an arbitrary signed constant for each triple. Its total depends only on the parent. Constants have no interpolation cost. The inequalities for all allowed triples must still be verified.")
note("First intersection","The census has 1,688,179 codes. Joint use of the triangle prices and marked-star bounds leaves 96,443 before testing individual matchings.")
end("Combinatorics    /    hulls   +   radial   +   spectrum   +   corona")

top(6,"Near the candidate","Localizing a stationary minimizer")
body("In the triangular case a separate census with nine degree profiles covers 291,310 codes. The 271 triangulations with only degrees five and six are catalogued individually. Harmonic bounds and angle tests leave only graph 161, the graph of X.")
body("One other calculation leads to the same neighborhood. With exactly one quadrilateral and all contact degrees five or six, 8,107 codes reduce to a completion of number 434. Its extra diagonal is at most 1.027875. Relabeling the completed graph gives 161.")
head("Use the rank constraint on all 351 dot products")
expr(r"G=\sum_{i<j}(y_i\cdot y_j-x_i\cdot x_j)^2,\qquad D=\min_{O\in O(3)}\|YO-X\|_F.")
body("The Gram matrix of Y has rank at most three. Projecting relative to the column space of X and controlling the second moment gives quadratic inequalities on all pair changes simultaneously. A certified matrix comparison transfers the resulting penalty to pairs and triangles.")
table(["Contact case","Initial G","After projection"],[
    ["161","below 3.88","below 1.861"],
    ["434, diagonal up to 1.0104375","below 4.28","at most 2.202"],
    ["434, remaining interval","below 4.28","below 2.387"]],[221,123,153],9.2)
body("Choose an optimal alignment, so XᵀY is positive semidefinite. The two bounds below first force D² below 8 and then give D at most 0.520 whenever G is at most 2.38892992.")
expr(r"G\geq D^4/12,\qquad G\geq (8.97-D^2/2)D^2.")
head("Exploit the exact force equation")
body("Let J be the inner product of Y minus X with the difference of the constrained gradients. Both gradients vanish. Adding a multiple of this identity preserves the quadratic term while changing the cubic and quartic costs.")
expr(r"(1+2\gamma)(E(Y)-E(X))-\gamma J,\qquad \gamma>-1/2.")
body("Pairwise Bernstein bounds and a positive matrix on 3,402 linear and quadratic monomials prove strict positivity for 0 &lt; D ≤ 0.520 under these chord conditions. Thus D vanishes. The 434 case cannot give equality since its additional diagonal would have to be a contact.")
end("Localization    /    families   +   quadrangle   +   rigidity   +   shell")

top(7,"Matching enumeration","Six and seven quadrilaterals")
body("For positive q, index each pattern by its hull triangulation and the chosen long edges. The dual matching condition by itself leaves very many choices. The cyclic order of faces at each vertex provides a more selective inequality.")
head("Retain the two neighboring faces")
table(["Letter","Contact face at this vertex","Hull sectors used"],[
    ["0","Triangle","One"],
    ["1","Quadrilateral, opposite the diagonal","One"],
    ["2","Quadrilateral, on the diagonal","Two"]],[72,280,145])
body("A triangle corner or a tip sees an unordered pair of neighboring letters, with six possibilities. A diagonal endpoint contributes two sectors, each seeing one adjacent letter. This gives 6 + 6 + 3 = 15 roles. The two ends of a shared contact see complementary letters, exchanging 1 and 2 and fixing 0.")
body("For each vertex a single row of constants and an angle coefficient must work around the whole link. The local test allows the worst eligible row at each corner. Hence closure permits the following bound using the counts of roles in the actual word w.")
expr(r"p(w)=\max_{j\ \mathrm{eligible}}\left(\sum_{r=0}^{14}c_{jr}\,n_r(w)+2\pi\beta_j\right).")
head("From local prices to complete exclusions")
table(["Matching size","Parents","Eligible matchings","After all word tests"],[
    ["Seven","271","44,546,092","0"],
    ["Six","42,842","7,186,713,807","101,990"]],[110,80,150,157],9.3)
body("At size seven, 22 comparisons suffice. At size six another 24 tables are used. Pricing the actual triples of angle coefficients on each face leaves 2,602 matchings. Explicit permutations of the 27 vertices reduce this list to 671 representatives.")
note("The last 671","A scalar Legendre polynomial, one angle coefficient per vertex and a signed quadratic per edge exclude each representative. The smallest certified excess over 287.302616 is 8,004,035 divided by 2,000,000,000,000.")
end("Large matchings    /    wedge   +   endgame/README.md   +   endgame/SIX.md")

top(8,"Shared comparisons","One through five quadrilaterals")
body("Enumerate all eligible matchings. Apply the word, triangle, marked vertex and degree triple tests. Column three counts assignments reaching the shared comparison.")
table(["q","Eligible matchings","After these tests","After sharing","Final list"],[
    ["1","654,313","92,126","0","0"],
    ["2","30,610,315","735,632","3,059","672"],
    ["3","514,648,858","1,005,412","14,485","3,099"],
    ["4","3,881,807,171","444,558","19,358","4,440"],
    ["5","7,588,071,986","71,346","10,426","2,198"]],[34,145,131,105,82],9.4)
head("One set of coefficients for many matchings")
body("After the first tests there are 2,349,074 assignments on 21,545 parents. Just 25,585 sets of coefficients are needed for the shared comparison on page 3. The 47,328 assignments left lie on ten parents. Each has twelve vertices of degree five and fifteen of degree six. There are no single deletions.")
body("Explicit permutations preserving every hull edge reduce the list to 10,447 representatives. A symmetry of the graph need not be a symmetry of the point set.")
head("Ten distinguished edges of the reference")
body("In the natural ordering starting with the north pole at zero, mark the ten pairs (i, i + 10) with i from 1 to 5 or 11 to 15. A separate argument treats all 957 choices of two through seven marked edges on parent 161.")
body("The last ten images of one pattern need a sharper allowance. For a selected chord d, put x = (d² − 0.81)/0.246. Define its cost by")
expr(r"c(d)=0.106x+0.482x^2+0.412x^3.")
body("Overlapping stationary comparisons exclude total cost at most 1.073. In the complementary range a stronger supporting-plane estimate and two angular tests give strict excess.")
note("Final input to the individual checks","The distinguished set accounts for 38 representatives. The verifier reconstructs the remaining 10,409 entries of the last column with all their labels.")
end("Small matchings    /    frontier   +   multiple   +   multiple/layers")

top(9,"Final comparisons","The last forty cases")
body("Individual scalar certificates exclude 10,369 of the 10,409 representatives. The others have the following parent labels. The verifier compares the entire remaining set to the input of the last calculation.")
table(["Catalogue number","81","82","161","209","Total"],[
    ["Representatives","2","20","5","13","40"]],[172,65,65,65,65,65])
head("Allow a different polynomial on every pair")
body("For each degree from 1 to 34 the final comparison supplies a full symmetric matrix of order 27. The checker uses exact leading principal minors. For each of the 276 pairs outside the hull triangulation it subtracts the largest applicable opposite-pair charge from the residual on page 3. Let p denote the resulting lower prices.")
expr(r"2(E-U)\geq-2U-\sum_\ell\mathrm{tr}\,M_\ell+2\sum_{ij\notin T}p_{ij}+2\pi\sum_i b_i+\sum_f m_f.",14.3)
body("For a smooth function whose pure second derivatives are bounded above by C along each axis, linear interpolation in each variable costs at most the following amount on a box with side lengths h. This applies separately to every smooth branch of a minimum.")
expr(r"\mathrm{loss}\leq\frac{C}{8}\sum_j h_j^2.")
body("The edge residuals use Bernstein bounds and the angles use certified cosine and arccosine intervals. Integer floors at vertices and an upward rounding of the loss bound every point of each closed box.")
head("Branch on the first chord above a cut")
body("At a cut, put all short chords below the threshold in one child. For each possible first chord at or above the cut, restrict the earlier chords to the lower interval and that chord to the upper interval. Later chords keep their incoming intervals. Allow equality on both sides.")
body("To omit a high branch, recompute prices on the two affected triangles using just the upper interval. If these two changes suffice for strict excess on the parent box, every surviving child can keep that chord low. The cuts are 0.82025 and 0.860125.")
note("Coverage","Twenty-two cases need no subdivision. In the full set of 701 matrix comparisons, all 640 leaves require strict excess. The other 1,087 strict comparisons cover omitted upper intervals. This exhausts the last finite list.")
end("Final exclusion    /    finish/README.md   +   finish/coverage.py")

top(10,"Reproduction","How to check the proof")
body("Use x86-64 Linux, Python 3.12 and a C++20 compiler with OpenMP and signed 128-bit integers. Keep assertions enabled.")
rect(X,Y,width,126,dark)
for j,s in enumerate([
    "git clone https://github.com/lukasliehr/Thomson-27-Points.git",
    "cd Thomson-27-Points",
    "sha256sum --quiet -c SHA256SUMS",
    "python3 -m venv .venv",
    ".venv/bin/python -m pip install -r requirements.txt",
    ".venv/bin/python -Bu verify.py cap --jobs 24",
]):
    text(s,X+13,Y+21+17*j,9.2,"Mono","#FFFFFF")
Y+=140
body("Select cap explicitly. The default core stage stops after the six-edge calculation. The reduction option stops at the 10,409-row list.")
head("What to inspect")
table(["File or directory","Role in verification"],[
    ["PROOF.md","Mathematical implications and hypotheses"],
    ["local/candidate.py","Exact box for the two heights and the energy"],
    ["frontier/residual.txt","Parent labels and selected pairs before the last step"],
    ["finish/","Complete scalar and matrix comparisons"],
    ["logs/progress/cap.txt","Worldstream replay, 3048.1 seconds with 24 workers"]],[173,324],9.2)
head("Trust and scope")
body("Numerical searches propose inequalities. Exclusion requires an integer or interval proof. Some early graph checks regenerate proposals and can stop if a proposal fails.")
body("The proof relies on the mathematical arguments, coverage, code, arithmetic ranges, compilers and libraries. It has no proof-assistant dependency. Independent review remains valuable.")
note("Conclusion","A global minimizer exists. Every positive number of quadrilaterals has been excluded. With only triangular faces the localization and force comparison imply D = 0. This proves uniqueness up to relabeling and orthogonal transformations.")
end("Audit    /    verify.py cap   +   SHA256SUMS   +   SERVER.md")
c.save()
