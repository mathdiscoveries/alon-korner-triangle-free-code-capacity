#!/usr/bin/env python3
"""Page-1 hero banner, drawn at 1:1 print scale (6.42 in x 1.60 in, 300 DPI).

Four panels: the rule of a triangle code on an example, the exponents of the
values for n = 3..8, the dual value, and the members with four edges of a
code on eight vertices.  The exponents are computed here as
C(n,2) - floor(n^2/4).  Every label is at least 8 pt at print size.  Writes
hero_graphic.png and hero_graphic.out.
"""
# Standard Library
from math import comb, cos, pi, sin
import pathlib

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
# Drawn at its printed size: \graphicalabstract places it at 0.94 of a
# 490.32 pt line, 460.90 pt = 6.3775 in (HCS_HERO_DIMS in the build log).
W, H = 6.3775, 1.60
PLACED = 6.3775
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#B07D0E', '#1A1A1A'
MUTED, TINT, AMBER, GREY = '#4A5568', '#EDF3F7', '#FDF6E7', '#9AA5B1'
FS = 8.0


def panel(ax, x0, w, title, fill):
    ax.add_patch(FancyBboxPatch(
        (x0, 0.03), w, 0.94, boxstyle='round,pad=0,rounding_size=0.015',
        linewidth=0.8, edgecolor=NAVY, facecolor=fill,
        transform=ax.transAxes))
    ax.text(x0 + 0.010, 0.875, title, transform=ax.transAxes,
            fontsize=FS + 0.4, fontweight='bold', color=DARK, va='center',
            ha='left')


def graph(ax, cx, cy, r, n, edges, hot=(), start=pi / 2):
    """Vertices on a circle; r is in inches, cx and cy are figure shares."""
    pts = [(cx + r / W * cos(start - 2 * pi * i / n),
            cy + r / H * sin(start - 2 * pi * i / n)) for i in range(n)]
    for a, b in edges:
        on = (a, b) in hot
        ax.plot([pts[a][0], pts[b][0]], [pts[a][1], pts[b][1]],
                color=GOLD if on else NAVY, linewidth=1.8 if on else 1.0,
                transform=ax.transAxes, solid_capstyle='round')
    for x, y in pts:
        ax.plot([x], [y], marker='o', markersize=2.6, color=DARK,
                transform=ax.transAxes, linestyle='none')
    return pts


def main():
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    ax.set_xlim(0, 1)
    ax.set_ylim(0, 1)
    t = ax.transAxes
    gap = 0.007
    widths = [0.258, 0.256, 0.238, 0.213]
    xs, x = [], gap
    for w in widths:
        xs.append(x)
        x += w + gap

    # Panel 1: A + B contains a triangle
    panel(ax, xs[0], widths[0], '1  Triangle code', TINT)
    a = {(0, 1), (1, 2), (2, 3)}
    b = {(0, 2), (2, 3), (3, 4)}
    diff = sorted(a ^ b)
    hot = {(0, 1), (1, 2), (0, 2)}
    assert hot <= set(diff)
    for cx, e, h, name in ((0.045, sorted(a), (), '$A$'),
                           (0.128, sorted(b), (), '$B$'),
                           (0.215, diff, hot, r'$A\oplus B$')):
        graph(ax, xs[0] + cx, 0.555, 0.185, 5, e, h)
        ax.text(xs[0] + cx, 0.335, name, transform=t, fontsize=FS,
                ha='center', va='center', color=INK)
    ax.text(xs[0] + 0.0865, 0.56, r'$\oplus$', transform=t, fontsize=FS + 1,
            ha='center', va='center', color=INK)
    ax.text(xs[0] + 0.1715, 0.56, '=', transform=t, fontsize=FS + 1,
            ha='center', va='center', color=INK)
    ax.text(xs[0] + 0.010, 0.135, r'a triangle in each $A\oplus B$',
            transform=t, fontsize=FS, color=INK, va='center')

    # Panel 2: values
    panel(ax, xs[1], widths[1], r'2  $\log_2 M_{K_3}(n)$', AMBER)
    ns = list(range(3, 9))
    vals = [comb(n, 2) - n * n // 4 for n in ns]
    sub = fig.add_axes([xs[1] + 0.012, 0.30, widths[1] - 0.085, 0.44])
    sub.set_facecolor(AMBER)
    sub.bar(ns, vals, width=0.72,
            color=[GOLD if n >= 7 else GREY for n in ns])
    for n, v in zip(ns, vals):
        sub.text(n, v + 0.5, str(v), fontsize=FS, ha='center', va='bottom',
                 color=INK)
    sub.set_ylim(0, 15.5)
    sub.set_xlim(2.5, 8.5)
    sub.set_yticks([])
    sub.set_xticks(ns)
    sub.tick_params(labelsize=FS, length=0, pad=1.5, colors=INK)
    sub.minorticks_off()
    for side in ('top', 'right', 'left'):
        sub.spines[side].set_visible(False)
    ax.text(xs[1] + widths[1] - 0.066, 0.60, '$n\\geq 9$:', transform=t,
            fontsize=FS, color=MUTED, va='center')
    ax.text(xs[1] + widths[1] - 0.066, 0.46, 'open', transform=t,
            fontsize=FS, color=MUTED, va='center')
    ax.text(xs[1] + 0.010, 0.100, 'here: 7, 8; earlier: $n\\leq 6$',
            transform=t, fontsize=FS, color=INK, va='center')

    # Panel 3: the dual problem
    panel(ax, xs[2], widths[2], '3  Dual, every $n$', TINT)
    left = [(xs[2] + 0.030, 0.69 - 0.115 * i) for i in range(4)]
    right = [(xs[2] + 0.082, 0.69 - 0.115 * i) for i in range(4)]
    for p in left:
        for q in right:
            ax.plot([p[0], q[0]], [p[1], q[1]], color=NAVY, linewidth=0.7,
                    transform=t)
    for p in left + right:
        ax.plot([p[0]], [p[1]], marker='o', markersize=2.6, color=DARK,
                transform=t, linestyle='none')
    ax.text(xs[2] + 0.100, 0.61, 'no triangle in', transform=t, fontsize=FS,
            color=INK, va='center')
    ax.text(xs[2] + 0.100, 0.47, 'any difference:', transform=t, fontsize=FS,
            color=INK, va='center')
    ax.text(xs[2] + 0.100, 0.32, r'max $2^{\lfloor n^2/4\rfloor}$',
            transform=t, fontsize=FS + 0.5, color=DARK, va='center',
            fontweight='bold')
    ax.text(xs[2] + 0.010, 0.135, r'e.g. subgraphs of $K_{4,4}$',
            transform=t, fontsize=FS, color=INK, va='center')

    # Panel 4: weight-four members
    panel(ax, xs[3], widths[3], '4  Two codes at 8', AMBER)
    i = 0
    tri = [(i, i + 1), (i + 1, i + 5), (i, i + 5)]
    pts = graph(ax, xs[3] + 0.056, 0.515, 0.265, 7, tri, set(tri))
    c = (xs[3] + 0.056, 0.515)
    ax.plot([c[0], pts[i + 3][0]], [c[1], pts[i + 3][1]], color=NAVY,
            linewidth=1.2, transform=t)
    ax.plot([c[0]], [c[1]], marker='o', markersize=2.8, color=DARK,
            transform=t, linestyle='none')
    ax.text(xs[3] + 0.118, 0.65, '4-edge', transform=t, fontsize=FS,
            color=INK, va='center')
    ax.text(xs[3] + 0.118, 0.51, 'members:', transform=t, fontsize=FS,
            color=INK, va='center')
    ax.text(xs[3] + 0.118, 0.37, '7 and 0', transform=t, fontsize=FS,
            color=INK, va='center')
    ax.text(xs[3] + 0.010, 0.135, 'symmetry of order 7', transform=t,
            fontsize=FS, color=INK, va='center')

    fig.savefig(HERE / 'hero_graphic.png', dpi=300)
    plt.close(fig)
    receipt = [
        'hero_graphic.png %.2f in x %.2f in at 300 DPI, aspect %.2f:1'
        % (W, H, W / H),
        'placed at %.4f in, scale %.3f' % (PLACED, PLACED / W),
        'minimum label size %.1f pt at print scale' % (FS * PLACED / W),
        'exponents for n = 3..8: ' + ' '.join(map(str, vals)),
    ]
    (HERE / 'hero_graphic.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
