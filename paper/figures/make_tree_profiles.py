#!/usr/bin/env python3
"""Section 4 figure: words by length in the three lower-bound trees.

Run:  python3 figures/make_tree_profiles.py
Print size 3.40 in x 2.05 in at 300 DPI; every label is 8 pt or larger.
The counts are computed by compute.grow_tree, not read from a file.
"""
# Standard Library
import pathlib
import sys

# First Party
import figstyle as fs

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
import compute  # noqa: E402

WIDTH, HEIGHT = 3.40, 2.05
SERIES = [(7, fs.NAVY, (39.5, 13.0)), (9, fs.GOLD, (51.0, 38.0)),
          (10, fs.GREEN, (62.5, 55.0))]


def main():
    fig = fs.plt.figure(figsize=(WIDTH, HEIGHT))
    ax = fig.add_axes([0.125, 0.19, 0.855, 0.775])
    facts = ['size %.2f in x %.2f in at %d DPI; smallest label 8 pt' % (
        WIDTH, HEIGHT, fs.DPI)]
    for d, colour, label_at in SERIES:
        by_len, stats = compute.grow_tree(d, d - 1, d - 2)
        xs = sorted(n for n in by_len if n > 0)
        ys = [by_len[n] for n in xs]
        ax.step(xs + [xs[-1] + 1], ys + [0], where='post', color=colour,
                lw=1.3)
        ax.text(label_at[0], label_at[1], 'd = %d' % d, fontsize=8.5,
                fontweight='bold', color=colour, va='center')
        facts.append('d=%d: %d words, longest %d, peak %d words at length '
                     '%d' % (d, sum(ys), xs[-1], max(ys),
                             xs[ys.index(max(ys))]))
    ax.set_xlim(0, 80)
    ax.set_ylim(0, 76)
    ax.set_xticks(range(0, 81, 10))
    ax.set_yticks(range(0, 71, 10))
    ax.tick_params(labelsize=8.0, length=2.5, width=0.6)
    ax.set_xlabel('word length', fontsize=8.5, labelpad=2)
    ax.set_ylabel('words in the tree', fontsize=8.5, labelpad=2)
    for side in ('top', 'right'):
        ax.spines[side].set_visible(False)
    ax.grid(axis='y', color='#E3E8EC', lw=0.5)
    ax.set_axisbelow(True)
    fs.save(fig, 'tree_profiles', facts)


if __name__ == '__main__':
    main()
