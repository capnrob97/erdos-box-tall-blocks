#!/usr/bin/env python3
"""Small independent checks for "Boxes in tall blocks". Python 3 only, no packages. Not part of the Lean proof.

1. Builds the filled block of Theorem 1 for several sizes, and checks its size and that no box is filled.
2. Goes through every set of cells on the 3x3 and 4x4 grids: with one cell more than the best, how few
   filled rectangles are possible? (Theorem 3 needs exactly 1.)
"""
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


if __name__ == "__main__":
    for size in [(2, 2, 1), (2, 5, 12), (3, 4, 18), (3, 4, 25), (3, 6, 45), (4, 7, 126), (4, 7, 130)]:
        check_block(*size)
    fewest_rectangles(3)
    fewest_rectangles(4)
