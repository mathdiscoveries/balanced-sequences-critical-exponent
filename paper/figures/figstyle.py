"""Shared style and receipt helper for the figure scripts of this paper."""
# Standard Library
import hashlib
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
NAVY, DARK, GOLD = '#1B4F72', '#163A54', '#D49B1A'
TINT, AMBER, PANEL = '#EDF3F7', '#FDF6E7', '#F2F4F6'
GREEN, RED, MUTED, INK = '#1E6B45', '#A62626', '#5D6D7E', '#1C2833'
DPI = 300

plt.rcParams.update({
    'font.family': 'sans-serif',
    'font.sans-serif': ['Helvetica Neue', 'Helvetica', 'Arial',
                        'DejaVu Sans'],
    'mathtext.fontset': 'dejavusans',
    'font.size': 8.5,
    'axes.linewidth': 0.6,
    'savefig.dpi': DPI,
})


def canvas(width, height):
    """A figure whose single axes is measured in inches, origin lower left."""
    fig = plt.figure(figsize=(width, height))
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_xlim(0, width)
    ax.set_ylim(0, height)
    ax.axis('off')
    return fig, ax


def save(fig, name, facts):
    """Write figures/<name>.png and a receipt <name>.out listing `facts`."""
    png = HERE / (name + '.png')
    fig.savefig(png, dpi=DPI, facecolor='white')
    plt.close(fig)
    digest = hashlib.sha256(png.read_bytes()).hexdigest()
    lines = ['%s.png: %d bytes, sha256 %s' % (name, png.stat().st_size,
                                             digest)]
    lines += list(facts)
    (HERE / (name + '.out')).write_text('\n'.join(lines) + '\n',
                                        encoding='utf-8')
    print('\n'.join(lines))
