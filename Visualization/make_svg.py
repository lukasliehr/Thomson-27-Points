#!/usr/bin/env python3
"""Regenerate the script-free SVG of the 27-charge minimizer with Python 3.

The view turns by 72 degrees, exactly one step around each ring. The decimal
heights are for drawing. The reference verifier encloses the exact solution
in Certificates/Reference/local/candidate.py.
"""

from collections import Counter
from itertools import combinations
from math import cos, dist, isclose, pi, radians, sin, sqrt
from pathlib import Path
from xml.etree import ElementTree as ET


A, B = 0.7538564449703483, 0.35892427035648966
HEIGHTS = [A, B, 0.0, -B, -A]
POINTS = [(0.0, 0.0, 1.0)]
for j, height in enumerate(HEIGHTS):
    radius = sqrt(1 - height**2)
    for k in range(5):
        phase = (2 * k + j % 2) * pi / 5
        POINTS.append((radius * cos(phase), radius * sin(phase), height))
POINTS.append((0.0, 0.0, -1.0))
N = len(POINTS)
TURN = [0] + [1 + j * 5 + (k + 1) % 5 for j in range(5) for k in range(5)] + [26]
ORBIT = [0] + [1] * 5 + [2] * 5 + [3] * 5 + [2] * 5 + [1] * 5 + [0]
COLORS = ["#b46c22", "#149a6b", "#2a78d6", "#8554b6"]
LEGEND = ["Two poles", "Ten points at heights ±0.75386", "Ten points at heights ±0.35892",
          "Five points on the equator"]
STEPS, EYE = 48, 5.4
CX, CY, RADIUS = 227, 210, 165
ENERGY = sum(1 / dist(a, b) for a, b in combinations(POINTS, 2))


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def delta(a, b):
    return tuple(x - y for x, y in zip(a, b))


def hull():
    """Use supporting planes of triples, independently of the chord cutoff."""
    triangles = []
    for face in combinations(range(N), 3):
        a, b, c = (POINTS[i] for i in face)
        u, v = delta(b, a), delta(c, a)
        n = tuple(u[i - 2] * v[i - 1] - u[i - 1] * v[i - 2] for i in range(3))
        if dot(n, a) < 0:
            n = tuple(-x for x in n)
        if all(dot(n, delta(p, a)) < -1e-10 for j, p in enumerate(POINTS) if j not in face):
            triangles.append((face, tuple(x / sqrt(dot(n, n)) for x in n)))
    incidences = Counter(e for f, _ in triangles for e in combinations(f, 2))
    assert len(triangles) == 50 and len(incidences) == 75
    assert set(incidences.values()) == {2}
    assert set(incidences) == {
        (i, j) for i, j in combinations(range(N), 2) if dist(POINTS[i], POINTS[j]) <= 0.90
    }
    assert {tuple(sorted(TURN[i] for i in f)) for f, _ in triangles} == {f for f, _ in triangles}
    return triangles, sorted(incidences)


FACES, EDGES = hull()


def clamp(t):
    return max(0.0, min(1.0, t))


def frame(index):
    a = radians(8 + 72 * index / STEPS)
    t = radians(17)

    def rotate(p):
        x, y, z = p
        right = x * cos(a) - y * sin(a)
        toward = x * sin(a) + y * cos(a)
        return right, z * cos(t) - toward * sin(t), z * sin(t) + toward * cos(t)

    projected = []
    for p in POINTS:
        x, y, z = rotate(p)
        k = RADIUS * sqrt(EYE**2 - 1) / (EYE - z)
        projected.append((CX + k * x, CY - k * y, k * 0.046, clamp(0.5 + 6 * (z - 1 / EYE))))
    face_shade = []
    edge_shade = {e: 0.0 for e in EDGES}
    for face, normal in FACES:
        x, y, z = rotate(normal)
        toward_eye = z - dot(POINTS[face[0]], normal) / EYE
        visible = clamp(toward_eye * 16)
        light = clamp(0.74 * y - 0.45 * x + 0.5 * z)
        face_shade.append(visible * (0.32 - 0.27 * light))
        for e in combinations(face, 2):
            edge_shade[e] = max(edge_shade[e], visible)
    return projected, face_shade, edge_shade


FRAMES = [frame(j) for j in range(STEPS + 1)]


def check():
    assert N == 27 and isclose(ENERGY, 287.30261503303916, abs_tol=1e-10, rel_tol=0)
    first, last = FRAMES[0], FRAMES[-1]
    for i, image in enumerate(TURN):
        assert ORBIT[image] == ORBIT[i]
        assert dist(last[0][i], first[0][image]) < 1e-9
    for edge in EDGES:
        image = tuple(sorted(TURN[i] for i in edge))
        assert abs(last[2][edge] - first[2][image]) < 1e-9
    indices = {face: i for i, (face, _) in enumerate(FACES)}
    for face, j in indices.items():
        image = tuple(sorted(TURN[i] for i in face))
        assert abs(last[1][j] - first[1][indices[image]]) < 1e-9


def num(x):
    return f"{x:.2f}".rstrip("0").rstrip(".")


def element(parent, tag, **attrs):
    return ET.SubElement(parent, tag, {k.replace("_", "-"): str(v) for k, v in attrs.items()})


def animate(node, key, values):
    vals = [v if isinstance(v, str) else num(v) for v in values]
    node.set(key, vals[0])  # A complete static view for renderers without animation.
    if len(set(vals)) > 1:
        element(node, "animate", attributeName=key, dur="10s", repeatCount="indefinite",
                values=";".join(vals))


def render():
    svg = ET.Element("svg", {"xmlns": "http://www.w3.org/2000/svg", "width": "840",
                             "height": "440", "viewBox": "0 0 840 440", "role": "img",
                             "aria-labelledby": "title desc",
                             "font-family": "Inter,system-ui,Helvetica,Arial,DejaVu Sans,sans-serif"})
    element(svg, "title", id="title").text = "The Thomson minimizer for 27 points"
    element(svg, "desc", id="desc").text = (
        "Two poles and five staggered pentagons rotate about the fivefold axis. "
        "Their convex hull has 75 edges and 50 triangular faces."
    )
    defs = element(svg, "defs")
    glass = element(defs, "radialGradient", id="sphere", cx=".4", cy=".34", r=".68")
    for pos, color in [(0, "#ffffff"), (0.76, "#edf2f7"), (0.96, "#dce5ef"), (1, "#c8d7e5")]:
        element(glass, "stop", offset=pos, stop_color=color)
    shadow = element(defs, "radialGradient", id="shadow")
    for pos, alpha in [(0, 0.17), (1, 0)]:
        element(shadow, "stop", offset=pos, stop_color="#23334c", stop_opacity=alpha)
    for j, color in enumerate(COLORS):
        grad = element(defs, "radialGradient", id=f"p{j}", cx=".30", cy=".25", r=".8")
        for pos, val in [(0, "#ffffff"), (0.38, color), (0.76, color), (1, "#172c43")]:
            element(grad, "stop", offset=pos, stop_color=val)
    element(svg, "rect", x=".5", y=".5", width=839, height=439, rx=14, fill="#f9f9f7",
            stroke="#12151a", stroke_opacity=".1")
    element(svg, "ellipse", cx=CX, cy=400, rx=130, ry=13, fill="url(#shadow)")
    element(svg, "circle", cx=CX, cy=CY, r=RADIUS, fill="url(#sphere)", stroke="#a8b8c5",
            stroke_width=".9")

    def coordinates(face):
        return [" ".join(num(p[i][0]) + "," + num(p[i][1]) for i in face) for p, _, _ in FRAMES]

    def spheres(front):
        layer = element(svg, "g")
        for i in range(N):
            positions = [f[0][i] for f in FRAMES]
            opacity = [p[3] if front else 0.33 * (1 - p[3]) for p in positions]
            if max(opacity) == 0:
                continue
            ball = element(layer, "circle", fill=f"url(#p{ORBIT[i]})")
            for j, key in enumerate(("cx", "cy", "r")):
                animate(ball, key, [p[j] for p in positions])
            animate(ball, "opacity", opacity)

    spheres(False)
    faces = element(svg, "g", fill="#6a7f9e")
    for j, (face, _) in enumerate(FACES):
        node = element(faces, "polygon")
        animate(node, "points", coordinates(face))
        animate(node, "opacity", [f[1][j] for f in FRAMES])
    edges = element(svg, "g", fill="none", stroke="#465b70", stroke_width=1.35,
                    stroke_linecap="round")
    for edge in EDGES:
        node = element(edges, "polyline")
        animate(node, "points", coordinates(edge))
        animate(node, "opacity", [0.13 + 0.62 * f[2][edge] for f in FRAMES])
    spheres(True)

    def label(y, size, s, x=475, fill="#151a20", weight=400):
        element(svg, "text", x=x, y=y, fill=fill, font_size=size, font_weight=weight).text = s

    label(72, 14, "Thomson problem for 27 points", fill="#606660")
    label(108, 24, "Polyhedron with", weight=600)
    label(138, 24, "50 triangular faces", weight=600)
    for j, s in enumerate(LEGEND):
        y = 181 + 29 * j
        element(svg, "circle", cx=482, cy=y - 5, r=6, fill=f"url(#p{j})")
        label(y, 15, s, x=501, fill="#40484f")
    element(svg, "line", x1=475, x2=790, y1=296, y2=296, stroke="#d7dddf")
    label(326, 13, "Minimal Coulomb energy", fill="#606660")
    label(364, 27, f"{ENERGY:.9f}…", weight=600)
    ET.indent(svg, space="  ")
    return ET.tostring(svg, encoding="unicode") + "\n"


if __name__ == "__main__":
    check()
    target = Path(__file__).with_name("thomson-27-minimizer.svg")
    target.write_text(render(), encoding="utf-8")
    print(f"{N} points, {len(EDGES)} edges, {len(FACES)} faces. Verified the 72-degree loop.")
