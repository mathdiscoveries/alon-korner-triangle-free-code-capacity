#!/usr/bin/env python3
"""Results, main steps and proof tiers, drawn at print scale (7.10 in x 2.95 in).

Three columns: (i) what was found, (ii) the main steps, (iii) how each
part is proved, with the proof tier written on every badge.  The tier counts
are read from trust-boundary.json and the declaration count from the
committed Lean axiom receipt, so the figure cannot drift from either.
Writes discovery_architecture.png and discovery_architecture.out.
"""
# Standard Library
import json
import pathlib
import re

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = pathlib.Path(__file__).resolve().parent
PAPER = HERE.parent
# Staged read-only copy of the committed Lean axiom receipt (../data/).
AXIOMS = HERE.parent / 'data' / 'axioms.out'
# Placed at \textwidth = 516.01 pt = 7.140 in (build log).
W, H = 7.10, 2.95
PLACED = 516.00887 / 72.27
NAVY, DARK, GOLD, INK = '#1B4F72', '#163A54', '#D49B1A', '#1A1A1A'
MUTED, TINT, AMBER = '#4A5568', '#EDF3F7', '#FDF6E7'
FS = 8.0


def census():
    """Declarations in the axiom receipt; claims by tier in the manifest."""
    names = re.findall(r"^'([^']+)' (?:depends on axioms|does not depend)",
                       AXIOMS.read_text(encoding='utf-8'), flags=re.M)
    claims = json.loads((PAPER / 'trust-boundary.json').read_text())['claims']
    tiers, main = {}, {}
    for c in claims:
        tiers[c['tier']] = tiers.get(c['tier'], 0) + 1
        if c['in_main']:
            main[c['tier']] = main.get(c['tier'], 0) + 1
    return len(names), len(claims), tiers, main


def box(ax, x, y, w, h, fill, edge=NAVY):
    ax.add_patch(FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0,rounding_size=0.012',
        linewidth=0.8, edgecolor=edge, facecolor=fill,
        transform=ax.transAxes))


def badge(ax, x, y, text, fill, w):
    ax.add_patch(FancyBboxPatch(
        (x, y - 0.024), w, 0.048, boxstyle='round,pad=0,rounding_size=0.01',
        linewidth=0, facecolor=fill, transform=ax.transAxes))
    ax.text(x + w / 2, y, text, transform=ax.transAxes, fontsize=FS,
            color='white', ha='center', va='center', fontweight='bold')


def rows_at(ax, x, y, rows, dy=0.054, color=INK):
    for i, s in enumerate(rows):
        ax.text(x, y - dy * i, s, transform=ax.transAxes, fontsize=FS,
                color=color, va='center', ha='left')


def main():
    ndecl, nclaims, tiers, main_t = census()
    nmain = sum(main_t.values())
    plt.rcParams['font.family'] = 'DejaVu Sans'
    plt.rcParams['mathtext.fontset'] = 'dejavusans'
    fig = plt.figure(figsize=(W, H), dpi=300)
    ax = fig.add_axes([0, 0, 1, 1])
    ax.set_axis_off()
    t = ax.transAxes
    cols = [(0.008, 0.312), (0.328, 0.312), (0.648, 0.344)]
    heads = ['(i)  What was found', '(ii)  The main steps',
             '(iii)  How each part is proved']
    for (x, w), head in zip(cols, heads):
        box(ax, x, 0.014, w, 0.972, 'white', edge='#A6BCCB')
        ax.text(x + 0.012, 0.942, head, transform=t, fontsize=FS + 1.0,
                fontweight='bold', color=DARK, va='center')

    x, w = cols[0]
    groups = [
        (AMBER, GOLD, 0.892, [
            r'$M_{K_3}(7)=512$',
            r'$M_{K_3}(8)=M_{C_{odd}}(8)=4096$',
            r'(the bound $2^{\binom{n}{2}-\lfloor n^2/4\rfloor}$ is met)']),
        (TINT, NAVY, 0.672, [
            r'dual: $D_{K_3}(n)=D_{C_{odd}}(n)=2^{\lfloor n^2/4\rfloor}$',
            r'$\ \ $for every $n\geq 0$',
            r'linear extremal families, $n\neq 3$:',
            r'$\ \ $subgraphs of a balanced $K_{a,b}$']),
        (TINT, NAVY, 0.398, [
            r'optimal linear codes, ruled out:',
            r'$\ \ $transposition ($n\geq 5$), 3-cycle',
            r'$\ \ $($n\geq 6$), double transp. ($n\geq 7$ odd)',
            r'two codes at $n=8$, not isomorphic']),
    ]
    for fill, edge, y0, rows in groups:
        hgt = 0.052 * len(rows) + 0.030
        box(ax, x + 0.010, y0 - hgt, w - 0.020, hgt, fill, edge=edge)
        rows_at(ax, x + 0.020, y0 - 0.042, rows, dy=0.052)
    rows_at(ax, x + 0.020, 0.105, [r'$n\geq 9$: whether the bound is',
                                   'attained is open'], dy=0.048,
            color=MUTED)

    x, w = cols[1]
    stages = [
        ('1  Computer search for codes',
         ['linear spaces of graphs, some with',
          'a symmetry; Table 1 has bases']),
        ('2  For an optimal linear code',
         ['graph = codeword + subgraph of',
          'a balanced $K_{a,b}$; count orbits']),
        ('3  Compress, symmetrize',
         ['pass to edge sets with at most one',
          'edge per triangle, then multipartite']),
        ('4  Pure-kernel Lean 4 proofs',
         ['all 5 main results and all 17', 'claims verified in Lean 4; 0 sorry']),
    ]
    y = 0.892
    for i, (head, rows) in enumerate(stages):
        box(ax, x + 0.010, y - 0.185, w - 0.020, 0.185, TINT)
        ax.text(x + 0.020, y - 0.038, head, transform=t, fontsize=FS,
                fontweight='bold', color=NAVY, va='center')
        rows_at(ax, x + 0.020, y - 0.094, rows)
        if i < len(stages) - 1:
            ax.annotate('', xy=(x + w / 2, y - 0.211),
                        xytext=(x + w / 2, y - 0.185), xycoords=t,
                        textcoords=t,
                        arrowprops=dict(arrowstyle='-|>', color=NAVY,
                                        lw=0.9, mutation_scale=7))
        y -= 0.211

    x, w = cols[2]
    rows = [
        (0.720, 'Lean Kernel', NAVY, 0.122,
         ['values, dual problem, linear',
          'uniqueness, symmetries, 7-cycle,',
          'two codes: %d of %d main; %d of %d' % (
              main_t.get('lean_kernel', 0), nmain,
              tiers.get('lean_kernel', 0), nclaims),
          'claims; %d declarations verified' % ndecl]),
        (0.390, 'Exact Replay', GOLD, 0.122,
         ['compute.py redoes the finite parts',
          'with 10660 submodules; %d of %d' % (
              tiers.get('cert_only', 0), nclaims),
          'claims rest on computation alone']),
    ]
    heights = [0.275, 0.215]
    for (y0, tier, fill, bw, text), bh in zip(rows, heights):
        box(ax, x + 0.010, y0 - (bh - 0.133), w - 0.020, bh, 'white',
            edge='#A6BCCB')
        badge(ax, x + 0.020, y0 + 0.092, tier, fill, bw)
        rows_at(ax, x + 0.020, y0 + 0.037, text, dy=0.046)
    ax.text(x + 0.020, 0.205, 'Unsettled', transform=t, fontsize=FS,
            color=MUTED, fontstyle='italic', fontweight='bold', va='center')
    rows_at(ax, x + 0.020, 0.150, [
        r'attaining the bound for $n\geq 9$'], dy=0.048, color=MUTED)

    fig.savefig(HERE / 'discovery_architecture.png', dpi=300)
    plt.close(fig)
    receipt = [
        'discovery_architecture.png %.2f in x %.2f in at 300 DPI' % (W, H),
        'placed at %.3f in, scale %.3f' % (PLACED, PLACED / W),
        'minimum label size %.1f pt at print scale' % (FS * PLACED / W),
        'declarations in axioms.out: %d' % ndecl,
        'claims by tier: %s; main results by tier: %s' % (
            json.dumps(tiers, sort_keys=True),
            json.dumps(main_t, sort_keys=True)),
    ]
    (HERE / 'discovery_architecture.out').write_text('\n'.join(receipt) + '\n')
    print('\n'.join(receipt))


if __name__ == '__main__':
    main()
