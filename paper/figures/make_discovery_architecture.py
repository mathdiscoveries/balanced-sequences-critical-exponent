#!/usr/bin/env python3
"""Section 1 figure: what was found, how it was found, how it is proved.

Run:  python3 figures/make_discovery_architecture.py
Print size 7.00 in x 2.70 in at 300 DPI; every label is 8.5 pt or larger.
"""
# Third Party
from matplotlib.patches import FancyBboxPatch

# First Party
import figstyle as fs

WIDTH, HEIGHT = 7.00, 2.95
PANELS = [(0.03, 1.72, 'What was found'),
          (1.84, 2.50, 'How it was found'),
          (4.43, 2.54, 'How each part is proved')]
TABLE = [('7', '5/4', '6/5'), ('9', '7/6', '8/7'), ('10', '8/7', '9/8')]
# The order and the counts follow the archived discovery dossier
# (section 10): the 9- and 10-letter words
# were built before the 7-letter word, which came from a later, separate
# search.
STEPS = [('1', ['d = 9 and d = 10: known patterns',
                 'tried at other parameters.']),
         ('2', ['d = 7 came later: the search tree', 'did not end between '
                '6/5 and 5/4.']),
         ('3', ['Of 2244 slopes scanned, two fell', 'below 5/4; one was '
                'proved at 6/5.']),
         ('4', ['Finite scans guided the search; the', 'proof covers every '
                'period.'])]
PROOFS = [('Lower bound, every word', 'finite tree, evaluated by the '
           'kernel', 'Lean 4'),
          ('The explicit word is balanced', 'colouring words have '
           'constant gaps', 'Lean 4'),
          ('Upper bound, every period', 'short periods: all factors; '
           'long: three gaps', 'Lean 4'),
          ('Aperiodicity & recurrence', 'irrational rotation, bounded gaps',
           'Lean 4'),
          ('d = 5, 6, 8 and d \u2265 11', 'outside the scope of this paper',
           'Not addressed')]


def panel(ax, x, w, title):
    ax.add_patch(FancyBboxPatch(
        (x, 0.04), w, HEIGHT - 0.08,
        boxstyle='round,pad=0,rounding_size=0.05', fc=fs.TINT, ec='none'))
    ax.add_patch(FancyBboxPatch(
        (x, HEIGHT - 0.40), w, 0.36,
        boxstyle='round,pad=0,rounding_size=0.05', fc=fs.NAVY, ec='none'))
    ax.text(x + 0.11, HEIGHT - 0.225, title, fontsize=9.6,
            fontweight='bold', color='white', va='center')


def main():
    fig, ax = fs.canvas(WIDTH, HEIGHT)
    for x, w, title in PANELS:
        panel(ax, x, w, title)

    # (i) what was found
    x, w, _ = PANELS[0]
    cols = [x + 0.22, x + 0.78, x + 1.36]
    ax.text(x + 0.11, 2.30, 'Least critical exponent', fontsize=8.5,
            color=fs.INK, va='center')
    for cx, head in zip(cols, ['d', 'listed', 'proved']):
        ax.text(cx, 2.00, head, fontsize=8.5, color=fs.MUTED, ha='center',
                va='center')
    ax.plot([x + 0.10, x + w - 0.10], [1.87, 1.87], color=fs.MUTED, lw=0.6)
    for k, (d, listed, proved) in enumerate(TABLE):
        y = 1.62 - 0.32 * k
        ax.text(cols[0], y, d, fontsize=9.6, fontweight='bold',
                color=fs.INK, ha='center', va='center')
        ax.text(cols[1], y, listed, fontsize=9.6, color=fs.MUTED,
                ha='center', va='center')
        ax.plot([cols[1] - 0.17, cols[1] + 0.17], [y, y], color=fs.RED,
                lw=0.9)
        ax.text(cols[2], y, proved, fontsize=9.6, fontweight='bold',
                color=fs.NAVY, ha='center', va='center')
    for k, line in enumerate(['Each value is attained',
                              'by an explicit word.']):
        ax.text(x + 0.11, 0.56 - 0.19 * k, line, fontsize=8.5, color=fs.INK,
                va='center')

    # (ii) how it was found
    x, w, _ = PANELS[1]
    for k, (num, lines) in enumerate(STEPS):
        y = 2.28 - 0.45 * k
        ax.text(x + 0.11, y, num, fontsize=9.6, fontweight='bold',
                color=fs.GOLD, va='center')
        for j, line in enumerate(lines):
            ax.text(x + 0.30, y - 0.18 * j, line, fontsize=8.5,
                    color=fs.INK, va='center')
    ax.text(x + 0.11, 0.30, 'As the evidence folder reports; not re-run.',
            fontsize=8.5, color=fs.MUTED, style='italic', va='center')

    # (iii) how each part is proved
    x, w, _ = PANELS[2]
    for k, (claim, method, tag) in enumerate(PROOFS):
        y = 2.33 - 0.455 * k
        ax.text(x + 0.11, y, claim, fontsize=8.6, fontweight='bold',
                color=fs.INK, va='center')
        ax.text(x + 0.11, y - 0.175, method, fontsize=8.5, color=fs.MUTED,
                va='center')
        if tag == 'Lean 4':
            ax.add_patch(FancyBboxPatch(
                (x + w - 0.58, y - 0.085), 0.48, 0.17,
                boxstyle='round,pad=0,rounding_size=0.03', fc=fs.NAVY,
                ec='none'))
            ax.text(x + w - 0.34, y - 0.003, tag, fontsize=8.5,
                    fontweight='bold', color='white', ha='center',
                    va='center')
        else:
            # Flat, borderless tag: not a button, not a status pill.
            ax.text(x + w - 0.10, y, tag, fontsize=8.5, fontweight='bold',
                    color='#8A6410', ha='right', va='center')
        if k < len(PROOFS) - 1:
            ax.plot([x + 0.10, x + w - 0.10], [y - 0.295] * 2,
                    color='#CBD5DC', lw=0.6)
    fs.save(fig, 'discovery_architecture', [
        'size %.2f in x %.2f in at %d DPI; smallest label 8.5 pt' % (
            WIDTH, HEIGHT, fs.DPI),
        'table: ' + '; '.join('d=%s listed %s proved %s' % r for r in TABLE),
        'steps: ' + ' / '.join('%s. %s' % (num, ' '.join(lines))
                               for num, lines in STEPS),
        'proof rows: ' + ' / '.join('%s: %s [%s]' % row for row in PROOFS),
    ])


if __name__ == '__main__':
    main()
