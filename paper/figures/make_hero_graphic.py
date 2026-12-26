#!/usr/bin/env python3
"""Page-1 banner: the three thresholds that move, on one number line.

Run:  python3 figures/make_hero_graphic.py   (writes hero_graphic.png/.out)
Print size 6.30 in x 1.52 in at 300 DPI; every label is 8.5 pt or larger.
"""
# Standard Library
from fractions import Fraction

# Third Party
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch

# First Party
import figstyle as fs

WIDTH, HEIGHT = 6.30, 1.52
ROWS = [(7, Fraction(5, 4), Fraction(6, 5), 0.985),
        (9, Fraction(7, 6), Fraction(8, 7), 0.765),
        (10, Fraction(8, 7), Fraction(9, 8), 0.545)]
TICKS = [Fraction(9, 8), Fraction(8, 7), Fraction(7, 6), Fraction(6, 5),
         Fraction(5, 4)]
X0, X1, V0, V1 = 0.78, 3.52, Fraction(9, 8), Fraction(5, 4)
AXIS_Y = 0.335


def xpos(value):
    return X0 + (X1 - X0) * float((value - V0) / (V1 - V0))


def main():
    fig, ax = fs.canvas(WIDTH, HEIGHT)
    ax.text(0.06, 1.385, 'Least critical exponent of a balanced word on '
            'd letters', fontsize=9.2, fontweight='bold', color=fs.NAVY,
            va='center')
    ax.plot([0.14], [1.19], marker='o', ms=5.6, mfc='white', mec=fs.MUTED,
            mew=1.1)
    ax.text(0.25, 1.19, 'listed in the literature', fontsize=8.5,
            color=fs.MUTED, va='center')
    ax.plot([1.78], [1.19], marker='o', ms=5.8, mfc=fs.NAVY, mec=fs.NAVY)
    ax.text(1.89, 1.19, 'proved in this paper', fontsize=8.5, color=fs.NAVY,
            va='center')
    for t in TICKS:
        ax.plot([xpos(t)] * 2, [AXIS_Y, 1.08], color='#D5DBDF', lw=0.6,
                zorder=1)
        ax.plot([xpos(t)] * 2, [AXIS_Y - 0.035, AXIS_Y + 0.035],
                color=fs.INK, lw=0.8)
        ax.text(xpos(t), AXIS_Y - 0.155, '%d/%d' % (t.numerator,
                                                    t.denominator),
                fontsize=8.8, ha='center', va='center', color=fs.INK)
    ax.plot([X0 - 0.14, X1 + 0.14], [AXIS_Y] * 2, color=fs.INK, lw=0.8)
    for d, listed, proved, y in ROWS:
        ax.text(0.06, y, 'd = %d' % d, fontsize=9.2, fontweight='bold',
                color=fs.INK, va='center')
        ax.add_patch(FancyArrowPatch(
            (xpos(listed) - 0.07, y), (xpos(proved) + 0.085, y),
            arrowstyle='-|>', mutation_scale=9, lw=1.5, color=fs.GOLD,
            zorder=2))
        ax.plot([xpos(listed)], [y], marker='o', ms=6.4, mfc='white',
                mec=fs.MUTED, mew=1.2, zorder=3)
        ax.plot([xpos(proved)], [y], marker='o', ms=6.8, mfc=fs.NAVY,
                mec=fs.NAVY, zorder=3)
    ax.add_patch(FancyBboxPatch(
        (3.86, 0.07), 2.38, 1.38, boxstyle='round,pad=0,rounding_size=0.05',
        fc=fs.TINT, ec='none'))
    # The tree holds only the balanced finite words, named in order of
    # earliest appearance, all of whose factor exponents stay below the
    # bound; the set of all balanced words is infinite.
    notes = [('Lower bound', 'balanced prefixes avoiding the bound'),
             ('Upper bound', 'one explicit word, every period'),
             ('Formal proof', '19 of 19 claims proved in Lean 4')]
    for k, (head, body) in enumerate(notes):
        y = 1.265 - 0.435 * k
        ax.text(3.98, y, head, fontsize=9.0, fontweight='bold',
                color=fs.NAVY, va='center')
        ax.text(3.98, y - 0.185, body, fontsize=8.5, color=fs.INK,
                va='center')
    fs.save(fig, 'hero_graphic', [
        'size %.2f in x %.2f in at %d DPI; smallest label 8.5 pt' % (
            WIDTH, HEIGHT, fs.DPI),
        'rows: ' + '; '.join('d=%d listed %s proved %s' % (d, a, b)
                             for d, a, b, _ in ROWS),
        'notes: ' + '; '.join('%s: %s' % note for note in notes),
    ])


if __name__ == '__main__':
    main()
