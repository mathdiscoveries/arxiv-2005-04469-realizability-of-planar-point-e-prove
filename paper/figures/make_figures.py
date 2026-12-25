"""Generate publication-grade 300-DPI PNG figures for Planar Angle Realizability.

Outputs (written into this directory):
  1. hero_graphic.png (~3.7:1 wide banner): N=4 clockwise-list twins (444* vs 33*3)
     and Theorem 3 uniform hub-budget transition chart (3 -> 2 -> 1).
  2. fig_counts_and_budgets.png: (a) Exact nonlinear constraint counts across N=4..12
     comparing fixed-branch C(N-2,2), reference-free rank R, and raw K=C(N,4);
     (b) N=4 37-code partition and 346-table pi/6 four-fan hub-pass census.
  3. fig_witness_and_semicircle.png: (a) The four independent planar unit-vector fans
     of the pi/6 witness table 3142 (hubs 1,2 pass; hubs 3,4 fail);
     (b) Open-semicircle fan at extreme vertex v and K_{p,q} bipartite spanning tree.
"""

# Standard Library
from math import comb, cos, pi, sin
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Arc, FancyArrowPatch, Polygon
import numpy as np


OUTDIR = Path(__file__).resolve().parent

NAVY = '#1e3a5f'
TEAL = '#0f766e'
AMBER = '#b45309'
CRIMSON = '#b91c1c'
SLATE = '#475569'
LIGHT = '#f8fafc'
BORDER = '#cbd5e1'


def set_style():
    plt.rcParams.update({
        'font.family': 'serif',
        'font.size': 9.5,
        'axes.titlesize': 10.2,
        'axes.labelsize': 9.2,
        'legend.fontsize': 8.0,
        'xtick.labelsize': 8.5,
        'ytick.labelsize': 8.5,
        'axes.spines.top': False,
        'axes.spines.right': False,
        'figure.facecolor': 'white',
        'axes.facecolor': 'white',
    })


def _draw_twin(ax, pts, labels, inner_idx, title_str, code_str):
    xs = [p[0] for p in pts]
    ys = [p[1] for p in pts]
    outer = [i for i in range(4) if i != inner_idx]
    # Order outer CCW
    cx = sum(xs[i] for i in outer) / 3.0
    cy = sum(ys[i] for i in outer) / 3.0
    outer.sort(key=lambda i: np.arctan2(ys[i] - cy, xs[i] - cx))
    tri_xy = [(xs[i], ys[i]) for i in outer]
    ax.add_patch(Polygon(tri_xy, closed=True, facecolor='#eff6ff',
                         edgecolor=NAVY, lw=1.6, zorder=1))
    # Spokes to interior point
    ix, iy = pts[inner_idx]
    for i in outer:
        ax.plot([ix, xs[i]], [iy, ys[i]], color=TEAL, lw=1.25, ls='--', zorder=2)
    # Points
    for i, (x, y) in enumerate(pts):
        col = CRIMSON if i == inner_idx else NAVY
        ax.scatter([x], [y], s=48, color=col, edgecolor='white', lw=0.9, zorder=4)
        # Smart label offsets
        if (x, y) == (0, 0):
            dx, dy = -0.85, -0.75
        elif (x, y) == (9, 0):
            dx, dy = 0.45, -0.75
        elif (x, y) == (0, 9):
            dx, dy = -0.85, 0.35
        else:
            dx, dy = 0.55, 0.45
        ax.text(x + dx, y + dy, f'${labels[i]}$', fontsize=9.5,
                fontweight='bold', color=col, zorder=5)
    ax.set_xlim(-1.9, 10.6)
    ax.set_ylim(-1.9, 10.5)
    ax.set_aspect('equal')
    ax.axis('off')
    ax.set_title(title_str, fontsize=9.2, fontweight='bold', color='#0f172a', pad=4)
    ax.text(4.5, -1.65, f'Code $\\mathtt{{{code_str}}}$ · CCW lists $-+-+$',
            ha='center', va='center', fontsize=8.0, color=SLATE,
            bbox=dict(boxstyle='round,pad=0.22', facecolor=LIGHT, edgecolor=BORDER, lw=0.7))


def make_hero():
    set_style()
    fig = plt.figure(figsize=(11.6, 3.15))
    gs = fig.add_gridspec(1, 3, width_ratios=[1.0, 1.0, 1.85], wspace=0.22)

    ax1 = fig.add_subplot(gs[0, 0])
    _draw_twin(ax1, [(0, 0), (9, 0), (0, 9), (3, 3)],
               ['1', '2', '3', '4'], 3,
               'Config. 1 (4 interior)', '444*')

    ax2 = fig.add_subplot(gs[0, 1])
    _draw_twin(ax2, [(0, 0), (0, 9), (3, 3), (9, 0)],
               ['1', '2', '3', '4'], 2,
               'Config. 2 (3 interior)', '33*3')

    ax3 = fig.add_subplot(gs[0, 2])
    ns = np.arange(4, 13)
    r_vals = np.array([2 * comb(int(n), 3) - comb(int(n), 2) + 1 for n in ns])
    k_vals = np.array([comb(int(n), 4) for n in ns])
    ratios = r_vals / k_vals
    cols = [CRIMSON if n <= 5 else (AMBER if n <= 9 else NAVY) for n in ns]
    ax3.bar(ns, ratios, color=cols, width=0.60, edgecolor='white', lw=0.9, alpha=0.9)
    for n, rat in zip(ns, ratios):
        ax3.text(n, rat + 0.09, f'{rat:.2f}', ha='center', va='bottom', fontsize=7.6, color='#0f172a',
                 bbox=dict(facecolor='white', edgecolor='none', pad=0.4, alpha=0.85))
    for y_t, lbl in [(1.0, '$k=1$'), (2.0, '$k=2$'), (3.0, '$k=3$')]:
        ax3.plot([3.4, 12.4], [y_t, y_t], color=SLATE, lw=0.95, ls=':', alpha=0.75)
        ax3.text(12.52, y_t, lbl, va='center', ha='left', fontsize=8.0, color=SLATE)
    ax3.text(4.5, 3.44, '$k_{\\min}=3$', ha='center', fontsize=8.3, fontweight='bold', color=CRIMSON)
    ax3.text(7.5, 2.28, '$k_{\\min}=2$', ha='center', fontsize=8.3, fontweight='bold', color=AMBER)
    ax3.text(11.0, 1.28, '$k_{\\min}=1$', ha='center', fontsize=8.3, fontweight='bold', color=NAVY)
    ax3.set_xticks(ns)
    ax3.set_xlim(3.35, 13.35)
    ax3.set_ylim(0, 3.82)
    ax3.set_xlabel('Number of planar points $N$', fontsize=8.8)
    ax3.set_ylabel('Mean hubs $R / \\binom{N}{4}$', fontsize=8.8)
    ax3.set_title('Reference-free uniform hub-budget cutoffs (Theorem 6)', fontsize=9.2, fontweight='bold', color='#0f172a', pad=4)
    ax3.grid(True, axis='y', alpha=0.20, lw=0.6)

    fig.subplots_adjust(left=0.02, right=0.985, top=0.88, bottom=0.17)
    fig.savefig(OUTDIR / 'hero_graphic.png', dpi=300)
    plt.close(fig)


def make_fig_counts_and_budgets():
    set_style()
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.4, 3.85))

    # Panel (a): exact nonlinear constraint counts across N=4..12
    ns = np.arange(4, 13)
    c_fixed = np.array([comb(int(n) - 2, 2) for n in ns])
    r_free = np.array([2 * comb(int(n), 3) - comb(int(n), 2) + 1 for n in ns])
    k_quads = np.array([comb(int(n), 4) for n in ns])

    ax1.plot(ns, k_quads, 's--', color=CRIMSON, lw=1.9, ms=5.0,
             label=r'Raw four-sets $K = \binom{N}{4}$')
    ax1.plot(ns, r_free, 'D-', color=TEAL, lw=2.1, ms=5.0,
             label=r'Single-fan rank $R = \binom{N-2}{2} + 2\binom{N-1}{3}$')
    ax1.plot(ns, c_fixed, 'o-', color=NAVY, lw=2.1, ms=5.0,
             label=r'Fixed-branch sharp min $\binom{N-2}{2}$')
    ax1.annotate('Crossover $R \\leq K$\n($196 \\leq 210$ at $N=10$)',
                 xy=(10, 196), xytext=(6.6, 330),
                 arrowprops=dict(arrowstyle='->', color=SLATE, lw=1.0),
                 fontsize=8.0, color='#0f172a',
                 bbox=dict(boxstyle='round,pad=0.25', facecolor=LIGHT, edgecolor=BORDER, lw=0.7))
    ax1.set_xticks(ns)
    ax1.set_xlabel('Number of planar points $N$')
    ax1.set_ylabel('Number of nonlinear sine-law tests')
    ax1.set_title('(a) Nonlinear test counts vs. raw four-set count $K$', fontweight='bold', color='#0f172a')
    ax1.legend(loc='upper left', frameon=True, framealpha=0.94, edgecolor=BORDER)
    ax1.grid(True, alpha=0.20, lw=0.6)

    # Panel (b): N=4 four-fan pi/6 grid census by passing hub count [234, 48, 24, 0, 40]
    hub_counts = np.arange(5)
    grid_vals = [234, 48, 24, 0, 40]
    bar_cols = ['#94a3b8', '#cbd5e1', AMBER, CRIMSON, TEAL]
    bars = ax2.bar(hub_counts, grid_vals, color=bar_cols, width=0.58,
                   edgecolor='white', lw=1.0)
    for x, y in zip(hub_counts, grid_vals):
        lbl = f'{y}' if y > 0 else '0 (exact gap)'
        col = CRIMSON if y == 0 else '#0f172a'
        fw = 'bold' if y in (0, 24, 40) else 'normal'
        ax2.text(x, y + 6.5, lbl, ha='center', va='bottom', fontsize=8.2,
                 color=col, fontweight=fw)
    ax2.annotate('24 false positives\n(all 6 hub pairs;\nincludes 3142)',
                 xy=(2, 42), xytext=(1.55, 146),
                 arrowprops=dict(arrowstyle='->', color=AMBER, lw=1.1),
                 fontsize=7.9, color='#78350f', ha='center',
                 bbox=dict(boxstyle='round,pad=0.24', facecolor='#fffbeb', edgecolor='#fcd34d', lw=0.8))
    ax2.annotate('40 realizable\n(all 7 ref. codes)',
                 xy=(4, 58), xytext=(3.62, 172),
                 arrowprops=dict(arrowstyle='->', color=TEAL, lw=1.1),
                 fontsize=7.9, color='#115e59', ha='center',
                 bbox=dict(boxstyle='round,pad=0.24', facecolor='#f0fdfa', edgecolor='#99f6e4', lw=0.8))
    ax2.set_xticks(hub_counts)
    ax2.set_xticklabels(['0 hubs', '1 hub', '2 hubs', '3 hubs', '4 hubs'])
    ax2.set_ylim(0, 275)
    ax2.set_xlabel('Number of passing sine-law hubs')
    ax2.set_ylabel('Valid four-fan tables on $\\pi/6$ grid (total 346)')
    ax2.set_title('(b) $N=4$ four-fan $\\pi/6$ grid: 3-hub gap & 2-hub false positives', fontweight='bold', color='#0f172a')
    ax2.grid(True, axis='y', alpha=0.20, lw=0.6)

    fig.tight_layout(pad=1.2)
    fig.savefig(OUTDIR / 'fig_counts_and_budgets.png', dpi=300, bbox_inches='tight')
    plt.close(fig)


def make_fig_witness_and_semicircle():
    set_style()
    fig = plt.figure(figsize=(10.6, 4.1))
    gs = fig.add_gridspec(1, 2, width_ratios=[1.15, 1.0], wspace=0.18)

    # Panel (a): 2x2 sub-grid of the four independent planar unit-vector fans of witness 3142
    sub = gs[0, 0].subgridspec(2, 2, wspace=0.20, hspace=0.34)
    # Vertex fans (angles in units of pi/6):
    # v=1 (code 3): neighbors 2,3,4 with theta_1(2,3)=1, theta_1(3,4)=1, theta_1(2,4)=2 -> rays 2 at 0, 3 at pi/6, 4 at 2pi/6
    # v=2 (code 1): theta_2(3,1)=2, theta_2(1,4)=1, theta_2(3,4)=3 -> rays 3 at 0, 1 at 2pi/6, 4 at 3pi/6
    # v=3 (code 4): theta_3(1,4)=1, theta_3(4,2)=2, theta_3(1,2)=3 -> rays 1 at 0, 4 at pi/6, 2 at 3pi/6
    # v=4 (code 2): theta_4(1,2)=3, theta_4(2,3)=1, theta_4(1,3)=4 -> rays 1 at 0, 2 at 3pi/6, 3 at 4pi/6
    fan_specs = [
        (1, [(2, 0), (3, 1), (4, 2)], 3, 'Hub 1: pass ($12=12$)', TEAL),
        (2, [(3, 0), (1, 2), (4, 3)], 1, 'Hub 2: pass ($12=12$)', TEAL),
        (3, [(1, 0), (4, 1), (2, 3)], 4, 'Hub 3: fail ($12\\neq 3$)', CRIMSON),
        (4, [(1, 0), (2, 3), (3, 4)], 2, 'Hub 4: fail ($12\\neq 3$)', CRIMSON),
    ]
    for idx, (v, rays, mid, verdict, col) in enumerate(fan_specs):
        ax = fig.add_subplot(sub[idx // 2, idx % 2])
        # Subtle unit semicircle guide
        th = np.linspace(-0.08, 4.3 * pi / 6, 80)
        ax.plot(np.cos(th), np.sin(th), color=BORDER, lw=0.85, ls=':')
        ax.scatter([0], [0], s=26, color='#0f172a', zorder=5)
        for nb, k6 in rays:
            ang = k6 * pi / 6.0
            rx, ry = cos(ang), sin(ang)
            is_mid = (nb == mid)
            rcol = AMBER if is_mid else NAVY
            rlw = 2.0 if is_mid else 1.35
            ax.annotate('', xy=(rx, ry), xytext=(0, 0),
                        arrowprops=dict(arrowstyle='->', color=rcol, lw=rlw))
            lx, ly = 1.18 * rx, 1.18 * ry
            ax.text(lx, ly, f'${nb}$' + ('*' if is_mid else ''),
                    ha='center', va='center', fontsize=8.4,
                    fontweight='bold' if is_mid else 'normal', color=rcol)
        # Angle step labels between consecutive rays
        for (nb1, k1), (nb2, k2) in zip(rays[:-1], rays[1:]):
            mid_ang = 0.5 * (k1 + k2) * pi / 6.0
            ax.text(0.56 * cos(mid_ang), 0.56 * sin(mid_ang),
                    f'${k2-k1}$', ha='center', va='center', fontsize=7.6, color=SLATE)
        ax.set_xlim(-0.78, 1.42)
        ax.set_ylim(-0.28, 1.38)
        ax.set_aspect('equal')
        ax.axis('off')
        ax.set_title(f'Vertex {v} (mid {mid}) · {verdict}',
                     fontsize=8.0, fontweight='bold', color=col, pad=2)

    # Overall title for Panel (a) via invisible frame text
    fig.text(0.285, 0.965, '(a) Independent planar fans of $\\pi/6$ witness $\\mathtt{3142}$ (middle rays starred)',
             ha='center', va='top', fontsize=9.8, fontweight='bold', color='#0f172a')

    # Panel (b): Open-semicircle fan at extreme vertex v + bipartite spanning tree at middle b
    axb = fig.add_subplot(gs[0, 1])
    # Separating line through v=(0,0)
    axb.plot([-1.25, 1.25], [0, 0], color=SLATE, lw=1.0, ls='--')
    axb.fill_between([-1.25, 1.25], [0, 0], [1.45, 1.45], color='#f8fafc', zorder=0)
    axb.text(-1.18, 0.06, 'strictly separating line at $v$', fontsize=7.6, color=SLATE, style='italic')

    # 5 ordered rays a1 < a2 < b < c1 < c2 inside open semicircle (0, pi)
    ray_degs = [26, 52, 86, 124, 154]
    ray_lens = [1.18, 1.05, 1.15, 1.08, 1.16]
    ray_lbls = ['$a_1$', '$a_2$', '$b$', '$c_1$', '$c_2$']
    pts = [(r * cos(np.radians(d)), r * sin(np.radians(d)))
           for r, d in zip(ray_lens, ray_degs)]

    # Draw line through v and b separating earlier {a1,a2} from later {c1,c2}
    bx, by = pts[2]
    axb.plot([-0.03 * bx, 1.24 * bx], [-0.03 * by, 1.24 * by],
             color=AMBER, lw=1.35, ls='-.', zorder=2)
    axb.text(1.22 * bx + 0.10, 1.21 * by, 'line $vb$', fontsize=8.0,
             fontweight='bold', color=AMBER, va='center')

    # Rays from v
    axb.scatter([0], [0], s=42, color='#0f172a', zorder=6)
    axb.text(0.0, -0.14, '$v$ (extreme)', ha='center', va='top',
             fontsize=8.6, fontweight='bold', color='#0f172a')
    for idx, ((x, y), lbl) in enumerate(zip(pts, ray_lbls)):
        col = AMBER if idx == 2 else (NAVY if idx < 2 else TEAL)
        axb.plot([0, x], [0, y], color=col, lw=1.25, alpha=0.85, zorder=3)
        axb.scatter([x], [y], s=40, color=col, edgecolor='white', lw=0.8, zorder=5)
        if idx == 2:
            lx, ly = x - 0.16, y + 0.04
        else:
            lx, ly = x * 1.12, y * 1.09
        axb.text(lx, ly, lbl, ha='center', va='center',
                 fontsize=8.8, fontweight='bold', color=col,
                 bbox=dict(facecolor='#f8fafc', edgecolor='none', pad=0.6, alpha=0.85) if idx == 2 else None)

    # Spanning tree of K_{2,2} between earlier {a1,a2} and later {c1,c2} (3 edges = N-3 for N=6)
    tree_edges = [(0, 3), (1, 3), (1, 4)]
    for u, w in tree_edges:
        ux, uy = pts[u]
        wx, wy = pts[w]
        axb.plot([ux, wx], [uy, wy], color=CRIMSON, lw=1.45, ls='-', alpha=0.82, zorder=4)
    # Dashed non-tree edge (a1, c2) implied automatically by 2-coloring!
    axb.plot([pts[0][0], pts[4][0]], [pts[0][1], pts[4][1]],
             color='#94a3b8', lw=1.0, ls=':', zorder=2)

    # Region labels positioned cleanly off rays
    axb.text(0.95, 0.14, 'earlier ($<b$)\ncolor $+$', fontsize=7.6,
             color=NAVY, ha='center',
             bbox=dict(boxstyle='round,pad=0.2', facecolor='#eff6ff', edgecolor='#bfdbfe', lw=0.7))
    axb.text(-0.95, 0.14, 'later ($>b$)\ncolor $-$', fontsize=7.6,
             color=TEAL, ha='center',
             bbox=dict(boxstyle='round,pad=0.2', facecolor='#f0fdfa', edgecolor='#99f6e4', lw=0.7))
    axb.text(0.0, -0.35, 'Tree edges test $A_b \\geq U_b$ ($N-3$ per $b \\Rightarrow (N-3)^2$ total)',
             ha='center', va='top', fontsize=8.0, color=CRIMSON, fontweight='bold')

    axb.set_xlim(-1.32, 1.32)
    axb.set_ylim(-0.46, 1.46)
    axb.set_aspect('equal')
    axb.axis('off')
    axb.set_title('(b) Open-semicircle fan & $K_{p,q}$ spanning tree (Theorem 9)',
                  fontsize=9.8, fontweight='bold', color='#0f172a', pad=8)

    fig.subplots_adjust(left=0.02, right=0.98, top=0.87, bottom=0.04)
    fig.savefig(OUTDIR / 'fig_witness_and_semicircle.png', dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    make_hero()
    make_fig_counts_and_budgets()
    make_fig_witness_and_semicircle()
    print('GENERATED:', sorted(p.name for p in OUTDIR.glob('*.png')))
