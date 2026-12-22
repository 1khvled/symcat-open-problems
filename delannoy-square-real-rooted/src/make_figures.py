import numpy as np
import mpmath as mp
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import sympy as sp

mp.mp.dps = 40
s2 = mp.sqrt(2)
w_crit = float(5 + 4*s2)
x0 = float(-3 - 2*s2)
xL = float(-4 - 3*s2)
xR = float(-3 + 2*s2)

# Publication typography
plt.rcParams.update({
    'font.family': 'serif',
    'font.serif': ['DejaVu Serif', 'Times New Roman', 'Palatino'],
    'mathtext.fontset': 'stix',
    'font.size': 9.5,
    'axes.titlesize': 10.5,
    'axes.labelsize': 9.5,
    'axes.linewidth': 0.8,
    'xtick.labelsize': 8.5,
    'ytick.labelsize': 8.5,
    'legend.fontsize': 8.0,
    'axes.spines.top': False,
    'axes.spines.right': False,
})

NAVY = '#1B365D'
TEAL = '#2A7B88'
CRIMSON = '#9E2A2B'
SLATE = '#5C6B73'
GOLD = '#C48F2D'

def qp(wv):
    Bv = ((2 + s2) - wv*(2 - s2)) / (1 - wv)
    Cv = (-(1 + s2) - wv*(s2 - 1)) / (1 - wv)
    d = mp.sqrt(Bv**2 - 4*Cv)
    r1 = (-Bv + d)/2
    r2 = (-Bv - d)/2
    if abs(r1) > abs(r2):
        r1, r2 = r2, r1
    return r1, r2

# =========================================================================
# FIGURE 1: Root trajectories in the complex t-plane & modulus separation
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.85))
fig.subplots_adjust(wspace=0.30, left=0.07, right=0.98, top=0.88, bottom=0.15)

# Panel A: Complex t-plane
s_I2 = np.logspace(-3, 2.8, 350)
r1_I2 = [qp(mp.mpc(0, float(sv)))[0] for sv in s_I2]
s_I1 = np.concatenate([np.linspace(w_crit + 1e-4, 25, 200), np.logspace(np.log10(25), 3.0, 150)])
rm_I1 = [qp(mp.mpf(-float(sv)))[0] for sv in s_I1]
rm_I1 = [r if r.imag >= 0 else mp.conj(r) for r in rm_I1]
rp_I1 = [qp(mp.mpf(float(sv)))[0] for sv in s_I1]
rp_I1 = [r if r.imag >= 0 else mp.conj(r) for r in rp_I1]

r0 = qp(mp.mpf('1e30'))[0]
if r0.imag < 0: r0 = mp.conj(r0)

# Circle |t - 1| = sqrt(2) (faint dashed reference)
ang = np.linspace(0, 2*np.pi, 300)
ax1.plot(1 + np.sqrt(2)*np.cos(ang), np.sqrt(2)*np.sin(ang), color='#CBD5E1', ls='--', lw=0.9, label=r'$|t-1|=\sqrt{2}$')

ax1.plot([float(r.real) for r in r1_I2], [float(r.imag) for r in r1_I2], color=TEAL, lw=2.0, label=r'$r_1(s)$ on $I_2$')
ax1.plot([float(r.real) for r in rm_I1], [float(r.imag) for r in rm_I1], color=NAVY, lw=2.0, label=r'$r_-(s)e^{i\theta_-(s)}$ on $I_1$')
ax1.plot([float(r.real) for r in rp_I1], [float(r.imag) for r in rp_I1], color=CRIMSON, lw=1.6, ls='-.', label=r'$r_+(s)e^{i\theta_+(s)}$ on $I_1$')

ax1.scatter([float(r0.real)], [float(r0.imag)], s=48, color=GOLD, edgecolor='black', lw=0.8, zorder=5, label=r'Double root $r_0$ ($x=x_0$)')
ax1.scatter([1 - np.sqrt(2)], [0], s=32, color=NAVY, zorder=5)
ax1.annotate(r'$1-\sqrt{2}$', xy=(1-np.sqrt(2), 0), xytext=(-0.56, 0.08), fontsize=7.5, color=NAVY)
ax1.scatter([0.60123], [0], s=32, color=TEAL, zorder=5)
ax1.annotate(r'$x_R$', xy=(0.60123, 0), xytext=(0.56, 0.07), fontsize=7.5, color=TEAL)

ax1.axhline(0, color='#94A3B8', lw=0.6)
ax1.axvline(0, color='#94A3B8', lw=0.6)
ax1.set_xlim(-0.62, 0.72)
ax1.set_ylim(-0.08, 0.92)
ax1.set_xlabel(r'$\operatorname{Re}(t)$')
ax1.set_ylabel(r'$\operatorname{Im}(t)$')
ax1.set_title('(A) Dominant roots in the complex $t$-plane', fontweight='bold', pad=8)
ax1.legend(loc='upper right', frameon=True, facecolor='white', framealpha=0.92, edgecolor='#E2E8F0')
ax1.set_aspect('equal', adjustable='box')

# Panel B: Modulus separation across x in (x_L, x_R)
x_I1 = np.linspace(xL + 1e-3, x0 - 0.02, 220)
rm_mod, rp_mod = [], []
for xv in x_I1:
    zv = (1 + (3 + 2*s2)*xv) / (1 + (3 - 2*s2)*xv)
    sv = mp.sqrt(zv)
    rm_mod.append(float(abs(qp(-sv)[0])))
    rp_mod.append(float(abs(qp(sv)[0])))

x_I2 = np.linspace(x0 + 0.02, xR - 1e-3, 220)
r1_mod, r2_mod = [], []
for xv in x_I2:
    zv = (1 + (3 + 2*s2)*xv) / (1 + (3 - 2*s2)*xv)
    sv = mp.sqrt(-zv)
    r1, r2 = qp(mp.mpc(0, sv))
    r1_mod.append(float(abs(r1)))
    r2_mod.append(float(abs(r2)))

ax2.plot(x_I1, rm_mod, color=NAVY, lw=2.0, label=r'Dominant root ($r_-, |r_1|$)')
ax2.plot(x_I1, rp_mod, color=CRIMSON, lw=1.6, ls='--', label=r'Subdominant root ($r_+, |r_2|$)')
ax2.plot(x_I2, r1_mod, color=NAVY, lw=2.0)
ax2.plot(x_I2, r2_mod, color=CRIMSON, lw=1.6, ls='--')
ax2.axvline(x0, color=GOLD, ls=':', lw=1.3, label=r'$x_0 = -3-2\sqrt{2}$')
ax2.scatter([x0], [float(abs(r0))], s=42, color=GOLD, edgecolor='black', lw=0.8, zorder=5)

ax2.set_xlim(xL - 0.2, xR + 0.2)
ax2.set_ylim(0.32, 1.38)
ax2.set_xlabel(r'$x$')
ax2.set_ylabel(r'Root modulus $|t|$')
ax2.set_title('(B) Strict modulus separation on $I_1$ and $I_2$', fontweight='bold', pad=8)
ax2.text(-7.2, 1.15, r'$I_1$', fontsize=9.5, color=SLATE, fontweight='bold')
ax2.text(-2.6, 1.15, r'$I_2$', fontsize=9.5, color=SLATE, fontweight='bold')
ax2.legend(loc='upper right', frameon=True, facecolor='white', framealpha=0.92, edgecolor='#E2E8F0')

fig.savefig('figs/fig1_root_trajectories.pdf', dpi=300)
plt.close(fig)

# =========================================================================
# FIGURE 2: Roots of G_n(x) for n = 1..30 & alternating sample points (n=12)
# =========================================================================
fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(9.2, 3.85))
fig.subplots_adjust(wspace=0.28, left=0.07, right=0.98, top=0.88, bottom=0.15)

# Panel A: Normalized G_12(x) showing exact oscillations across I1 and I2
x_sym = sp.Symbol('x')
G = [sp.Integer(1), x_sym + 2, x_sym**2 + 6*x_sym + 5, x_sym**3 + 10*x_sym**2 + 25*x_sym + 12]
for n in range(4, 31):
    G.append(sp.expand((x_sym+3)*G[-1] + (x_sym-1)*G[-2] + (x_sym-1)*G[-3] + x_sym*G[-4]))

n_show = 12
def eval_scaled_G(xv, n=n_show):
    zv = (1 + (3 + 2*s2)*xv) / (1 + (3 - 2*s2)*xv)
    c1 = s2/8 * (1 + (3 - 2*s2)*xv)
    if zv > 0:
        sv = mp.sqrt(zv)
        rm = qp(-sv)[0]; rp = qp(sv)[0]
        am = (mp.conj(rm)**(-n-1) - rm**(-n-1)) / (rm - mp.conj(rm))
        ap = (mp.conj(rp)**(-n-1) - rp**(-n-1)) / (rp - mp.conj(rp))
        gv = ((ap - am) / (4*s2*c1*sv)).real
        return float(gv * abs(rm)**(n+2) * c1) # smooth envelope scaling
    else:
        sv = mp.sqrt(-zv)
        r1, r2 = qp(mp.mpc(0, sv))
        a1 = (r2**(-n-1) - r1**(-n-1)) / (r1 - r2)
        gv = (a1.imag / (2*s2*c1*sv))
        return float(gv * abs(r1)**(n+1) * abs(r1 - r2) * c1 * sv)

xs = np.linspace(xL + 0.01, xR - 0.01, 500)
ys = []
for xv in xs:
    if abs(xv - x0) < 0.03:
        ys.append(np.nan)
    else:
        zv = (1 + (3 + 2*s2)*xv) / (1 + (3 - 2*s2)*xv)
        c1 = float(s2/8 * (1 + (3 - 2*s2)*xv))
        if zv > 0:
            sv = mp.sqrt(zv)
            rm, rp = qp(-sv)[0], qp(sv)[0]
            thm, thp = abs(mp.arg(rm)), abs(mp.arg(rp))
            val = float(mp.sin((n_show+1)*thm) - (abs(rm)/abs(rp))**(n_show+2)*(mp.sin(thm)/mp.sin(thp))*mp.sin((n_show+1)*thp))
            ys.append(val)
        else:
            sv = mp.sqrt(-zv)
            r1, r2 = qp(mp.mpc(0, sv))
            psi = (n_show+1)*mp.arg(r1) + mp.arg(r1 - r2)
            psi2 = (n_show+1)*mp.arg(r2) + mp.arg(r1 - r2)
            val = float(mp.sin(psi) - (abs(r1)/abs(r2))**(n_show+1)*mp.sin(psi2))
            ys.append(val)

ax1.plot(xs, ys, color=NAVY, lw=1.5)
ax1.axhline(0, color='#94A3B8', lw=0.7)
ax1.axvline(x0, color=GOLD, ls=':', lw=1.4, label=r'$x_0 = -3-2\sqrt{2}$')
ax1.set_xlim(xL - 0.15, xR + 0.15)
ax1.set_ylim(-1.35, 1.35)
ax1.set_xlabel(r'$x$')
ax1.set_ylabel(r'Envelope-normalized $G_{12}(x)$')
ax1.set_title(r'(A) Dominant-wave oscillation of $G_{12}(x)$', fontweight='bold', pad=8)
ax1.text(-7.15, 1.12, r'$I_1$ (5 sample pts)', fontsize=7.8, color=NAVY, fontweight='bold')
ax1.text(-4.35, 1.12, r'$I_2$ (9 sample pts)', fontsize=7.8, color=TEAL, fontweight='bold')
ax1.legend(loc='lower right', frameon=True, facecolor='white', framealpha=0.92, edgecolor='#E2E8F0')

# Panel B: Root cloud for n = 1..30 (computed via numpy/mpmath with high prec)
all_n, all_r = [], []
for n in range(1, 25):
    coeffs = [float(c) for c in sp.Poly(G[n], x_sym).all_coeffs()]
    rs = np.roots(coeffs)
    for rv in rs:
        all_n.append(n)
        all_r.append(rv.real)

ax2.scatter(all_r, all_n, s=9, color=NAVY, alpha=0.82, edgecolors='none')
ax2.axvline(xL, color=CRIMSON, ls='--', lw=0.9, label=r'$x_L = -4-3\sqrt{2}$')
ax2.axvline(x0, color=GOLD, ls=':', lw=1.3, label=r'$x_0 = -3-2\sqrt{2}$')
ax2.axvline(xR, color=TEAL, ls='--', lw=0.9, label=r'$x_R = -3+2\sqrt{2}$')
ax2.set_xlim(xL - 0.45, xR + 0.45)
ax2.set_ylim(0, 25.5)
ax2.set_xlabel(r'Real root $x$')
ax2.set_ylabel(r'Degree $n$')
ax2.set_title(r'(B) All roots of $G_n(x)$ for $n = 1, \dots, 24$', fontweight='bold', pad=8)
ax2.legend(loc='lower right', frameon=True, facecolor='white', framealpha=0.92, edgecolor='#E2E8F0')

fig.savefig('figs/fig2_gn_roots_distribution.pdf', dpi=300)
plt.close(fig)
print("Generated fig1_root_trajectories.pdf and fig2_gn_roots_distribution.pdf successfully.")
