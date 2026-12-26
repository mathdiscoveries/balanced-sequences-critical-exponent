#!/usr/bin/env python3
"""Section 2 figure: the initial 32 letters of v7 and its Sturmian skeleton.

Run:  python3 figures/make_colouring_v7.py
Print size 3.40 in x 1.06 in at 300 DPI; every label is 8 pt or larger.
The letters are computed by compute.py's exact routines, not typed in.
"""
# Standard Library
import pathlib
import sys

# Third Party
from matplotlib.patches import Rectangle

# First Party
import figstyle as fs

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
import compute  # noqa: E402

WIDTH, HEIGHT, COUNT = 3.40, 1.06, 32
LEFT, CELL = 0.33, 0.0945


def main():
    alpha, y, y2 = compute.witness(7)
    u = compute.sturmian(COUNT, alpha)
    v = compute.colour(u, y, y2)
    assert compute.has_period(v, 0, 6, 5)
    fig, ax = fs.canvas(WIDTH, HEIGHT)
    rows = [(0.70, 'u'), (0.42, 'v')]
    for y, name in rows:
        ax.text(0.05, y, name, fontsize=9.0, fontweight='bold',
                color=fs.NAVY, va='center', style='italic')
    for n in range(COUNT):
        x = LEFT + CELL * n
        hot = u[n]
        for y, _ in rows:
            ax.add_patch(Rectangle(
                (x + 0.004, y - 0.115), CELL - 0.008, 0.23,
                fc=fs.GOLD if hot else fs.TINT, ec='none',
                alpha=0.55 if hot else 1.0))
        ax.text(x + CELL / 2, 0.70, 'a' if hot else 'b', fontsize=8.0,
                ha='center', va='center', color=fs.INK,
                fontweight='bold' if hot else 'normal')
        ax.text(x + CELL / 2, 0.42, str(v[n]), fontsize=8.0, ha='center',
                va='center', color=fs.INK,
                fontweight='bold' if hot else 'normal')
        if n % 5 == 0:
            ax.text(x + CELL / 2, 0.17, str(n), fontsize=8.0, ha='center',
                    va='center', color=fs.MUTED)
    x0, x1 = LEFT + 0.01, LEFT + 6 * CELL - 0.01
    ax.plot([x0, x0, x1, x1], [0.86, 0.92, 0.92, 0.86], color=fs.NAVY,
            lw=1.0)
    ax.text(x1 + 0.08, 0.955, 'length 6, period 5: exponent 6/5',
            fontsize=8.0, color=fs.NAVY, va='center')
    ax.text(0.05, 0.17, 'n', fontsize=8.0, color=fs.MUTED, va='center',
            style='italic')
    fs.save(fig, 'colouring_v7', [
        'size %.2f in x %.2f in at %d DPI; smallest label 8 pt' % (
            WIDTH, HEIGHT, fs.DPI),
        'u: ' + ''.join('a' if t else 'b' for t in u),
        'v7: ' + ' '.join(map(str, v)),
    ])


if __name__ == '__main__':
    main()
