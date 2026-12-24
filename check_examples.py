#!/usr/bin/env python3
"""Small independent checks for "Boxes in tall blocks". Python 3 only, no packages. Not part of the Lean proof.

1. Builds the filled block of Theorem 1 for several sizes, and checks its size and that no box is filled.
2. Goes through every set of cells on the 3x3 and 4x4 grids: with one cell more than the best, how few
   filled rectangles are possible? (Theorem 3 needs exactly 1.)
3. Reads the example blocks for the seven small bases out of the Lean files, and checks them directly.
4. Checks that every other base with sides 2 to 7 has a one-box set, so the layer bound is reached there.
"""
import re
from pathlib import Path
from itertools import combinations as pairs


def one_box_set(a, b, rows, cols):
    """Cells (x, y) whose only filled rectangle is rows x cols. Needs b > C(a,2)."""
    others = [p for p in pairs(range(a), 2) if p != rows]
    free = [y for y in range(b) if y not in cols]
    column = {cols[0]: rows, cols[1]: rows}
    column.update(zip(free, others + [(0,)] * (len(free) - len(others))))
    return {(x, y) for y, xs in column.items() for x in xs}


def full_rectangles(cells, a, b):
    return [(r, c) for r in pairs(range(a), 2) for c in pairs(range(b), 2)
            if all((x, y) in cells for x in r for y in c)]


def check_block(a, b, c):
    rectangles = [(r, q) for r in pairs(range(a), 2) for q in pairs(range(b), 2)]
    assert a >= 2 and b > a * (a - 1) // 2 and c >= len(rectangles)
    layers = [one_box_set(a, b, r, q) for r, q in rectangles]
    r, q = rectangles[0]
    layers += [one_box_set(a, b, r, q) - {(r[0], q[0])}] * (c - len(layers))
    seen = set()
    for layer in layers:                       # a box is a rectangle filled in two different layers
        for rect in full_rectangles(layer, a, b):
            assert rect not in seen, "a box is filled"
            seen.add(rect)
    total = sum(map(len, layers))
    formula = c * (b + a * (a - 1) // 2) + len(rectangles)
    assert total == formula
    print(f"{a} x {b} x {c}: {total} filled cells, no box, equals the formula")


def fewest_rectangles(n):
    masks = [sum(1 << (x * n + y) for x in r for y in c) for r in pairs(range(n), 2) for c in pairs(range(n), 2)]
    best, fewest = 0, {}
    for s in range(1 << (n * n)):
        size, k = bin(s).count("1"), sum(s & m == m for m in masks)
        if k == 0:
            best = max(best, size)
        fewest[size] = min(k, fewest.get(size, k))
    print(f"{n} x {n} grid: best without a rectangle {best}; "
          f"with {best + 1} cells there are always at least {fewest[best + 1]} filled rectangles")


def cells_of(number, a, b):
    """The layer stored as a number: bit b*x + y is cell (x, y)."""
    assert 0 <= number < 1 << (a * b)
    return {(x, y) for x in range(a) for y in range(b) if number >> (b * x + y) & 1}


def lean_numbers(file, name):
    text = (Path(__file__).parent / "TallBox" / file).read_text()
    body = re.search(rf"def {name}\b.*?:=(.*?)(?=\n\n|\n/--)", text, re.S)[1]
    return [int(x) for x in re.findall(r"\b\d+\b", re.search(r"\[(.*?)\]", body, re.S)[1] if "[" in body else body)]


def check_small_base(a, b, layers, free, slope, extra):
    """`layers` is a block with no box; `free` is a layer with no rectangle, repeated as often as you like."""
    seen = set()
    for number in layers:
        for rect in full_rectangles(cells_of(number, a, b), a, b):
            assert rect not in seen, "a box is filled"
            seen.add(rect)
    assert not full_rectangles(free, a, b) and len(free) == slope
    total = sum(len(cells_of(number, a, b)) for number in layers)
    assert total == slope * len(layers) + extra
    print(f"{a} x {b} base: {total} cells in {len(layers)} layers, no box; "
          f"with more layers {slope}c + {extra}")


def check_other_bases():
    """Bases a <= b with sides 2 to 7 outside the seven. If b > C(a,2), the construction above works.
    Otherwise 2|A| <= 3b + C(a,2) + (filled rectangles) gives the best size z, and an example is listed."""
    seven = {(3, 3), (4, 4), (4, 6), (5, 6), (6, 6), (6, 7), (7, 7)}
    listed = {(4, 5): 637368, (5, 5): 14307142, (5, 7): 23666602412}
    for a in range(2, 8):
        for b in range(a, 8):
            if (a, b) in seven:
                continue
            c2 = a * (a - 1) // 2
            if b > c2:
                cells, z = one_box_set(a, b, (0, 1), (0, 1)), b + c2
            else:
                cells, z = cells_of(listed.pop((a, b)), a, b), (3 * b + c2) // 2
            assert len(cells) == z + 1 and len(full_rectangles(cells, a, b)) == 1
    assert not listed
    print("every other base with sides 2 to 7 has a one-box set")


if __name__ == "__main__":
    for size in [(2, 2, 1), (2, 5, 12), (3, 4, 18), (3, 4, 25), (3, 6, 45), (4, 7, 126), (4, 7, 130)]:
        check_block(*size)
    fewest_rectangles(3)
    fewest_rectangles(4)
    small = (Path(__file__).parent / "TallBox" / "Small.lean").read_text()
    for n, slope, extra in [(3, 6, 4), (4, 9, 18)]:
        text = re.search(rf"def wit{n}{n}\b.*?!\[(.*?)\]", small, re.S)[1]
        base = re.search(rf"def base{n}{n}\b.*?:= \{{(.*?)\}}\n", small, re.S)[1]
        free = {(int(x), int(y)) for x, y in re.findall(r"\((\d),(\d)\)", base)}
        check_small_base(n, n, [int(x) for x in text.split(",")], free, slope, extra)
    for a, b, file, slope, extra in [(4, 6, "Bases.lean", 12, 45), (5, 6, "Bases.lean", 14, 75),
                                     (6, 6, "Six.lean", 16, 150), (6, 7, "Bases.lean", 18, 157),
                                     (7, 7, "Bases.lean", 21, 147)]:
        layers = lean_numbers(file, f"layers{a}{b}")
        [number] = lean_numbers(file, f"free{a}{b}")
        check_small_base(a, b, layers, cells_of(number, a, b), slope, extra)
    check_other_bases()
