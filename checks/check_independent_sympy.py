"""Independent symbolic integration, 100 digit checks and class number formula."""
import json
from pathlib import Path
import re
import sys

import mpmath as mp
import sympy as sp
from sympy import Rational as Q

mp.mp.dps = 100
FAILURES = []


def ok(cond, label):
    status = "OK" if cond else "FAIL"
    if not cond:
        FAILURES.append(label)
    return status


def mpf(x):
    """Convert a SymPy number to an mpmath number at full precision."""
    return mp.mpf(sp.N(x, 100).__str__()) if not isinstance(x, mp.mpf) else x


# ---------------------------------------------------------------- profile
# a(z) = 1_[1,9/2)(z) + 1_[4/3,4)(z)
CUTS = [Q(1), Q(4, 3), Q(4), Q(9, 2)]


def order(z):
    return int(bool(1 <= z) and bool(z < Q(9, 2))) + int(bool(Q(4, 3) <= z) and bool(z < 4))


z = sp.symbols("z", positive=True)
R = sp.integrate(1 / z**2, (z, 1, Q(9, 2))) + sp.integrate(1 / z**2, (z, Q(4, 3), 4))
BSTAR = sp.simplify(sp.integrate(1 / z, (z, 1, Q(9, 2))) + sp.integrate(1 / z, (z, Q(4, 3), 4)))
print("== Profile")
print(f"  R = {R}  [{ok(R == Q(23, 18), 'R')}],  B_* = {sp.nsimplify(sp.expand_log(BSTAR))}"
      f"  [{ok(sp.simplify(BSTAR - sp.log(Q(27, 2))) == 0, 'B*')}]")

# ---------------------------------------------------------------- 1. fee Phi
print("\n== 1. Spectral fee Phi (Proposition 4.1)")
s, t = sp.symbols("s t", positive=True)
# reciprocal frequency s = 1/z: intervals [l,h] with order w
IV = [(Q(2, 9), Q(1, 4), 1), (Q(1, 4), Q(3, 4), 2), (Q(3, 4), Q(1), 1)]
gamma = mp.euler
GAM = gamma + mp.log(2 * mp.pi)


def Hfun(T):
    T = mp.mpf(T)
    return (T * mp.log(T) - (T - 1) * mp.log(T - 1)) / (T - 1)


# C_P = 1/2 sum a_I^2 R(I)(H(T_I) - Gamma_0) - 1/2 sum_{I<J} a_I a_J int int 1/|s-s'|
CP = mp.mpf(0)
for (l, h, w) in IV:
    CP += mp.mpf(w * w) / 2 * mpf(h - l) * (Hfun(mpf(h) / mpf(l)) - GAM)
for i, (l, h, w) in enumerate(IV):
    for (u, v, j) in IV[i + 1:]:
        cross = sp.integrate(sp.integrate(1 / (t - s), (t, u, v)), (s, l, h))
        CP -= mp.mpf(w * j) / 2 * mpf(cross)
# D_+ = 1/4 int int a(1/s)a(1/s')/(s+s') ds ds'  (reflection sign +1)
DP = mp.mpf(0)
for (l, h, w) in IV:
    for (u, v, j) in IV:
        DP += mp.mpf(w * j) / 4 * mpf(sp.integrate(sp.integrate(1 / (s + t), (t, u, v)), (s, l, h)))
# C^0 = sum_p log p sum_{i>=1} int a(z) a(z/p^i) dz/z^2, computed in z-frequency
C0 = mp.mpf(0)
coef = {}
for p in sp.primerange(2, 50):
    for i in range(1, 8):
        q = p**i
        pts = sorted(set(CUTS + [c * q for c in CUTS]))
        tot = Q(0)
        for a_, b_ in zip(pts, pts[1:]):
            mid = (a_ + b_) / 2
            tot += order(mid) * order(mid / q) * (1 / a_ - 1 / b_)
        if tot:
            coef[q] = tot
            C0 += mpf(tot) * mp.log(p)
print(f"  overlap coefficients by prime power: {coef}  "
      f"[{ok(coef == {2: Q(29, 36), 3: Q(2, 9), 4: Q(1, 36)}, 'overlaps')}]")
PHI = (CP + DP + C0) / (2 * mpf(R))
L = mp.log
PHI_CLOSED = (100 * L(2) + 626 * L(3) - 160 * L(5) - 88 * L(11) + 34 * L(17)
              - 38 * L(19) - 164 * GAM) / 368
print(f"  C_P = {mp.nstr(CP, 30)}")
print(f"  D_+ = {mp.nstr(DP, 30)}")
print(f"  C^0 = {mp.nstr(C0, 30)}")
print(f"  Phi (definitions)  = {mp.nstr(PHI, 50)}")
print(f"  Phi (closed form)  = {mp.nstr(PHI_CLOSED, 50)}  "
      f"[{ok(abs(PHI - PHI_CLOSED) < mp.mpf(10)**-50, 'Phi closed form')}]")
print(f"  Phi < -.33454 with margin {mp.nstr(mp.mpf('-0.33454') - PHI, 12)}  "
      f"[{ok(PHI < mp.mpf('-0.33454'), 'fee')}]")
print(f"  Gamma = {mp.nstr(GAM, 20)} > 2.41508  [{ok(GAM > mp.mpf('2.41508'), 'Gamma')}]")
print(f"  B_*/2 = {mp.nstr(mpf(BSTAR) / 2, 15)} < 1.302  [{ok(mpf(BSTAR) / 2 < mp.mpf('1.302'), 'B*/2')}]")
print(f"  r_* = (3-sqrt5)/2 = {mp.nstr((3 - mp.sqrt(5)) / 2, 15)};  log(1/.381966)/2 = "
      f"{mp.nstr(L(1 / mp.mpf('.381966')) / 2, 15)} < s = .48122  "
      f"[{ok((3 - mp.sqrt(5)) / 2 > mp.mpf('.381966') and L(1 / mp.mpf('.381966')) / 2 < mp.mpf('.48122'), 's')}]")

# ---------------------------------------------------------------- 2. calibration
print("\n== 2. Calibration rows of Section 6 (I_j = RI_j / R; margins in units of 1e-8)")
S = [L(2) / 2 - L(3) / 4, L(2) / 2 + L(3) / 4]
PSCALE = mp.mpf(10)**8
ROWS = [(1, 1, 0, 436, 31262342), (1, 1, 1, 331, 14878602), (3, 2, 0, 1233, 82082528),
        (3, 2, 1, 1000, 35414709), (5, 4, 0, 2135, 149420226), (5, 4, 1, 1622, 69156625),
        (6, 5, 0, 2578, 181849129), (6, 5, 1, 1959, 84921635), (7, 6, 0, 3020, 213938527),
        (7, 6, 1, 2294, 100428661), (8, 7, 0, 3460, 245818291), (8, 7, 1, 2628, 115776409),
        (Q(7, 2), Q(5, 2), 0, 1462, 99465213), (Q(9, 2), Q(7, 2), 1, 1453, 61121364),
        (2, 1, 0, 750, 44200000), (2, 1, 1, 750, 12001123),
        (Q(5, 2), 1, 0, 1000, 45500000), (Q(5, 2), 1, 1, 500, 19000000)]


def gainI(c0, d0, j, w):
    """I_j(c0,d0,w) of Lemma 5.1, by quadrature with every kink as a breakpoint."""
    c0, d0, w = mpf(c0), mpf(d0), mpf(w)

    def integrand(zz):
        x = w * zz
        o = (1 if 1 <= zz < 4.5 else 0) + (1 if mp.mpf(4) / 3 <= zz < 4 else 0)
        if o == 1:
            return min(x / 2, c0 - x / 2) / zz**2
        if o == 2:
            return min(x, d0, 2 * c0 - x) / zz**2
        return mp.mpf(0)

    pts = {mp.mpf(1), mp.mpf(4) / 3, mp.mpf(4), mp.mpf(9) / 2}
    for k in (c0 / w, 2 * c0 / w, d0 / w, (2 * c0 - d0) / w):
        if 1 < k < 4.5:
            pts.add(k)
    pts = sorted(pts)
    total = mp.mpf(0)
    for a_, b_ in zip(pts, pts[1:]):
        total += mp.quad(integrand, [a_, b_])
    return (total - w * S[j]) / mpf(R)


VAL = {}
tuned, extra = [], []
print(f"  {'c0':>4} {'d0':>4} {'j':>2} {'1000w':>6} {'P*I_j':>22} {'listed':>10} {'margin/1e-8':>16}")
for (c0, d0, j, wm, lb) in ROWS:
    v = gainI(c0, d0, j, Q(wm, 1000))
    VAL[(c0, d0, j)] = v
    marg = v * PSCALE - lb
    # Exact symbolic value, with no numerical quadrature input.
    wq = Q(wm,1000)
    sj = sp.log(2)/2 + (-1 if j == 0 else 1)*sp.log(3)/4
    if c0 == Q(5,2):
        exact = (sp.log(Q(4,3))/2+Q(1,2)+Q(5,72)-sp.log(Q(9,8))/2-sj if j == 0
                 else 3*sp.log(Q(3,2))/4+Q(1,4)-sj/2)
    else:
        xx = d0**2*(2*c0-d0)**2/(24*wq**4)
        exact = wq*(sp.log(xx)/2-sj)+2*wq-17*Q(c0)/36
    delta = exact/R-Q(lb,10**8)
    ok(abs(mpf(delta)-marg/PSCALE)<mp.mpf('1e-50'),f"symbolic margin {c0},{d0},{j}")
    (extra if (c0,d0,j) in [(2,1,0),(Q(5,2),1,0),(Q(5,2),1,1)]
     else tuned).append(((c0, d0, j), marg))
    # closed form (6.1) where its hypothesis holds
    w = mpf(Q(wm, 1000))
    cf = ""
    if mp.mpf(4) / 3 <= mpf(d0) / w <= (2 * mpf(c0) - mpf(d0)) / w <= 4:
        X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
        closed = (w * (L(X0) / 2 - S[j]) + 2 * w - 17 * mpf(c0) / 36) / mpf(R)
        cf = "closed form " + ok(abs(closed - v) < mp.mpf(10)**-55, f"closed {c0},{d0},{j}")
        flo = int(mp.floor(PSCALE * L(X0)))
    print(f"  {str(c0):>4} {str(d0):>4} {j:>2} {wm:>6} {mp.nstr(v * PSCALE, 18):>22} {lb:>10} "
          f"{mp.nstr(marg, 10):>16}  [{ok(marg > 0, f'row {c0},{d0},{j}')}] {cf}")
ok(len(tuned)==15 and len(extra)==3,"margin split")
mt = [m for _, m in tuned]
print(f"  15 tuned rows: margins from {mp.nstr(min(mt), 14)} to {mp.nstr(max(mt), 14)} units of 1e-8")
for key, m in extra:
    print(f"  coarse row {key}: margin {mp.nstr(m / PSCALE, 14)} (= {mp.nstr(m, 8)} units of 1e-8)")
print(f"  [{ok(mp.mpf('0.29') <= min(mt) and max(mt) <= mp.mpf('9.70'), 'tuned margin range 0.29-9.70')}]"
      " tuned margins lie in [0.29, 9.70] units of 1e-8")
print(f"  [{ok(all(mp.mpf('4.3e-4') <= m / PSCALE <= mp.mpf('8.5e-4') for _, m in extra), 'coarse margin range')}]"
      " coarse margins lie in [4.3e-4, 8.5e-4]")
# R I_j values of the last two rows, as printed after the table
v1 = (L(mp.mpf(4) / 3) / 2 + mp.mpf(1) / 2 + mp.mpf(5) / 72 - L(mp.mpf(9) / 8) / 2 - S[0])
v2 = (3 * L(mp.mpf(3) / 2) / 4 + mp.mpf(1) / 4 - S[1] / 2)
print(f"  printed R*I_j for (5/2,1,0),(5/2,1,1): "
      f"[{ok(abs(v1 / mpf(R) - VAL[(Q(5, 2), 1, 0)]) < 1e-55 and abs(v2 / mpf(R) - VAL[(Q(5, 2), 1, 1)]) < 1e-55, 'last two closed')}]")
# floors of P log X0 printed in the table
FLOORS = [14239831, 124449378, 14302835, 98082925, 14418724, 124341400, 14458667, 124290573,
          14332086, 124316011, 14314126, 124332321, 14346098, 124244675, 16989903, 16989903]
fl_ok = True
for (c0, d0, j, wm, lb), fl in zip(ROWS, FLOORS):
    w = mpf(Q(wm, 1000))
    X0 = mpf(d0)**2 * (2 * mpf(c0) - mpf(d0))**2 / (24 * w**4)
    fl_ok &= int(mp.floor(PSCALE * L(X0))) == fl
print(f"  column floor(P log X_0) for 16 rows  [{ok(fl_ok, 'floor column')}]")

# ---------------------------------------------------------------- 3. Lemma 6.1
print("\n== 3. Calibration consequences (Lemma 6.1)")
T = Q(11535, 100000)
DK = {5: Q(3030790, 10**8), 6: Q(2517312, 10**8), 7: Q(2153207, 10**8), 8: Q(1881325, 10**8)}
d = lambda k: DK[min(k, 8)]
G = lambda k: T - d(k) / k
LB = {(c0, d0, j): Q(lb, 10**8) for (c0, d0, j, wm, lb) in ROWS}
first = LB[(1, 1, 0)] + LB[(1, 1, 1)]
print(f"  first two lower bounds {float(first)} > 4T = {float(4 * T)}  [{ok(first > 4 * T, 'increment')}]")
for k in range(5, 9):
    pair = LB[(k, k - 1, 0)] + LB[(k, k - 1, 1)]
    print(f"  k={k}: {float(pair):.8f} >= 4(kT-d_k) = {float(4 * (k * T - d(k))):.8f}  "
          f"[{ok(pair >= 4 * (k * T - d(k)), f'pair {k}')}]")
print(f"  2(T+d_5-d_6) = {float(2 * (T + d(5) - d(6))):.8f} < .241  "
      f"[{ok(2 * (T + d(5) - d(6)) < Q(241, 1000), 'dyadic Y rate')}]")

# ---------------------------------------------------------------- 4. budgets
print("\n== 4. Local budgets (Propositions 5.3, 7.1-7.3), exact rationals")
RR = Q(23, 18)
D0 = lambda l: (Q(l) / 2 - Q(3, 8)) / RR
D1 = lambda l: (Q(l) / 2 - Q(29, 72)) / RR
# Proposition 5.3 word sums
for Lv in [Q(1), Q(3, 2), Q(2), Q(19, 8), Q(15, 8), Q(5, 2)]:
    close = Q(1, 9) * ((1 - Lv) / 2 + Q(1, 4)) + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    anyc = Q(1, 9) * (1 - Lv) / 2 + Q(5, 36) * (1 - Lv) / 2 + Q(1, 4) * (2 - 3 * Lv) / 2
    ok(close == -(Lv / 2 - Q(29, 72)) and anyc == -(Lv / 2 - Q(3, 8)), f"dyadic words {Lv}")
for Lv, c in [(Q(1), Q(7, 23)), (Q(1, 2), Q(5, 46))]:
    tot = Q(1, 12) * min(Q(1, 2), 1 - Lv) + Q(1, 36) * min(Q(0), 1 - 3 * Lv) - Lv / 3
    ok(-tot / RR == c, f"ternary words {Lv}")
ok(Q(1, 2) / (2 * RR) == Q(9, 46), "1/(4R)")
print(f"  Prop 5.3 cost table: D_1, D_0, 7/23, 5/46, 1/(4R)=9/46  "
      f"[{'FAIL' if any(f.startswith(('dyadic words', 'ternary words', '1/(4R)')) for f in FAILURES) else 'OK'}]")
a = lambda key: LB[key]
J = (a((Q(7, 2), Q(5, 2), 0)) + a((Q(9, 2), Q(7, 2), 1))) / 4
BUD = [
    ("7.1 X, e=2", 2 * T - (a((2, 1, 0)) + a((2, 1, 1))) / 4 + 1 / (24 * RR), Q(9, 46), "<"),
    ("7.1 Y, e=2", 6 * T - (a((3, 2, 0)) + a((3, 2, 1))) / 2, Q(9, 46), "<"),
    ("7.2 X, e=2", 5 * T / 2 + Q(7, 46) - Q(1, 8) - a((2, 1, 1)) / 4, Q(7, 23), "<"),
    ("7.2 Y, e=2", 5 * T - Q(1, 4) - a((2, 1, 1)) / 2, Q(7, 23), "<"),
    ("7.2 X, e=1", 5 * T + Q(5, 92) - Q(1, 8) - J, Q(5, 46), "<"),
    ("7.2 Y, e=1", 10 * T - Q(1, 4) - 2 * J, Q(5, 46), "<"),
    ("7.3 X unit, odd D: D_1(1)", D1(1), Q(7, 92), "<="),
    ("7.3 X unit, even D: D_1(19/8)", D1(Q(19, 8)), Q(113, 184), "<="),
    ("7.3 X nu(A)=5/2, even D", 5 * T / 2 + D0(Q(2)) - Q(1, 6), Q(113, 184), "<"),
    ("7.3 X m>=3 unramified", 5 * T - Q(1, 4) - (a((3, 2, 0)) + a((3, 2, 1))) / 4, Q(7, 92), "<"),
    ("7.3 X m>=3, even D", 3 * T - Q(1, 4) + D0(Q(2)) / 2 + 1 / (4 * RR), Q(113, 184), "<"),
    ("7.3 Y unit, odd D: D_0(1)", D0(1), Q(241, 1000), "<="),
    ("7.3 Y unit, even D: D_0(5/2)", D0(Q(5,2)), 6*T, "<"),
    ("7.3 Y even D, zero weight start", 6*T - 2*Q(0), Q(6921,10000), "<="),
]
for k in range(6, 13):
    BUD.append((f"7.3 Y unramified k={k}", 2 * (T + d(k - 1) - d(k)), Q(241, 1000), "<"))
for name, lhs, rhs, rel in BUD:
    good = lhs < rhs if rel == "<" else lhs <= rhs
    print(f"  {name:<30} {float(lhs):.10f} {rel} {float(rhs):.10f}  margin {float(rhs - lhs):.3e}  "
          f"[{ok(good, name)}]")

# ---------------------------------------------------------------- 5. caps
print("\n== 5. Cap cells of Theorem 1.2 and reciprocal constants")
P = 10**8
U = lambda p: Q(1 + int(mp.floor(P * L(p))), P)
ROOT = Path(__file__).resolve().parents[1]
src = (ROOT / 'paper' / 'main.tex').read_text()
logs = (ROOT / 'verify' / 'endpoints.txt').read_text().splitlines()
constants, logs, cubics, leanrows, unitlogs, gainlogs = json.loads('['+re.sub(r'\]\n\[', '],[', '\n'.join(logs))+']')
ok(constants == [41,48122,36800000,27280000,130200000,33454000,241], 'reported constants')
for i,(c0,d0,j,wm,lb) in enumerate(ROWS):
    tableline = '&'.join(map(str,[c0,d0,j,wm,FLOORS[i] if i<16 else '',lb]))
    margin = int(mp.floor((VAL[c0,d0,j]-mp.mpf(lb)/P)*10**16))
    tableline += '&'+str(margin)
    ok(tableline in src,f'printed calibration {i+1}')
args = [(2,1),(3,1),(5,1),(11,1),(17,1),(19,1),(4,1),(7,1),(23,1),(13,1),(27,2),
        (4357,1000),(17256,10000),(1852,1000),(100,1),(62831852,10**7),
        (1000000,381966),(4,3),(9,8),(3,2)]
ok([(a,b) for a,b,_,_ in logs]==args,'log inputs')
ok(len(gainlogs)==len(FLOORS),'calibration log count')
for (a,b,lo,hi),(c0,d0,j,wm,_),f0 in zip(gainlogs,ROWS[:16],FLOORS,strict=True):
    ok(Q(a,b)==d0**2*(2*c0-d0)**2/(24*Q(wm,1000)**4) and lo==f0,
       f'calibration input {c0},{d0},{j}')
for a,b,lo,hi in logs+gainlogs:
    val = P*L(mp.mpf(a)/b)
    ok(abs(val/P-mpf(sp.log(Q(a,b))))<mp.mpf('1e-60'),f'log precision {a}/{b}')
    ok(lo < val < hi == lo+1,f'log enclosure {a}/{b}')
ok(mp.floor(10**5*L(1/mp.mpf('.381966'))/2)+1 == constants[1], 'shift rounding')
ok((mp.floor(1000*L(mp.mpf('4.357'))/4)+1)*100000 == constants[2], 'X rounding')
ok((mp.floor(10000*L(mp.mpf('1.7256'))/2)+1)*10000 == constants[3], 'Y rounding')
ok((mp.floor(1000*mpf(BSTAR)/2)+1)*100000 == constants[4], 'mass rounding')
ok(mp.floor(-PHI*10**5)*1000 == constants[5], 'fee grid')
ok(sp.floor(2000*(T+d(5)-d(6)))+1 == constants[6], 'dyadic grid')
ok(len(cubics)==32,'number of cells')
for i,(xx,yy) in enumerate(cubics):
    for v,z_ in [(33+i,xx),(32-i,yy)]:
        pol = lambda w: w**3-3*mp.root((mp.mpf(v)/32)**2,3)*w-2*mp.mpf(33+i)/32
        zr = mp.findroot(pol,(mp.mpf('1.5'),mp.mpf('3')))
        ok(z_-1 <= 10000*zr < z_ and xx*yy < 435700000, f'cubic {i},{v}')
        ok(abs(pol(zr))<mp.mpf('1e-60'),f'cubic precision {i},{v}')
ok(mp.mpf('2.087')**3-3*mp.mpf('2.087') > 2*mp.sqrt(2) and
   mp.mpf('2.087')**2<mp.mpf('4.357'), 'common leader')
ok(L(2)/6+L(mp.mpf('1.852'))/4 < mp.mpf('.2728') and
   mp.mpf('.852')**3 > mp.mpf('.618034') and
   mp.mpf('.7256')**3 > 1-mp.sqrt((3-mp.sqrt(5))/2), 'sixth roots')
print("  Cross-checked the 20 basic and 16 calibration log intervals, 64 cubic bounds and all global rounding grids.")
SH = Q(48122, 100000)


def L2(D, k):
    if k == 5:
        return Q(113,184) if D%2==0 else Q(7,92)
    return 6*T if D%2==0 else Q(241,1000)


def cap(D, k):
    r = 1 if k == 5 else 2
    Fn = Q(368, 1000) if k == 5 else Q(2728, 10000)
    L3 = Q(7, 23) if 3 in sp.factorint(D) else Q(5, 46)
    B = Fn - Q(33454, 100000) + L2(D, k) * U(2) + (Q(1, 4) + L3) * U(3)
    for p in sp.factorint(D):
        if p > 3:
            B += Q(9,46)*U(p)
    return (B + r * G(k) * SH) / (r * (G(k) - Q(1, 12)))


FIELDS = (40,60,65,85,104)
rtext = (ROOT / 'verify' / 'results.txt').read_text()
TABLE, RESULTS, JSTAR = {}, {}, {}
for row in leanrows:
    D,js,N,C,*cells = row
    JSTAR[D] = js
    TABLE[D] = [(Q(cells[i],100000),cells[i+1]) for i in range(0,16,4)]+[N,C]
    ok(f'D={D} N={N} C={C}' in rtext, f'transcript N,C {D}')
    textrow = [str(D),*[txt for h,b in TABLE[D][:4] for txt in
             [f'{int(h)}.{int(h*100000)%100000:05d}',str(b)]],str(N),str(C)]
    ok('&'.join(textrow) in re.sub(r'\s+', '', src),f'printed caps {D}')
    ok(f'{D}&6&5&(2^{{41}},\\exp\\Cal_{{{D}}}(5))&2^{{{cells[1]}}}' in src,f'open interval {D}')
    for k in range(5,9):
        off = (k-5)*4
        RESULTS[D,k] = Q(cells[off+2],100000*cells[off+3])
        ok(RESULTS[D,k]==cap(D,k),f'kernel ratio {D},{k}')
ok(tuple(TABLE)==FIELDS,'fields in report')
for D in FIELDS:
    line, = [l for l in rtext.splitlines() if l.startswith(f'join {D} 5 41 ')]
    info = line.split()
    counts = [info[i] for i in [1,4,5,6,8,9,10]]
    ok('&'.join(counts) in src,f'printed join {D}')
checked = set()
for line in rtext.splitlines():
    if line.startswith("D="):
        cur = int(line.split()[0][2:])
    elif "comparison=" in line:
        _,comp,hw,bw = line.split()
        kk = int(line.split()[0][2:])
        h,b = TABLE[cur][kk-5]
        ok(Q(comp.split('=')[1])==RESULTS[cur,kk] and Q(hw[2:])==h and int(bw[4:])==b,
           f'transcript cap {cur},{kk}')
        checked.add((cur,kk))
ok(len(checked)==20,'transcript coverage')
l2 = U(2)-Q(1,P)
lq = {85: U(3)-Q(1,P)}
for D in FIELDS:
    cells = []
    for k in range(5, 9):
        h, b = TABLE[D][k - 5]
        c = cap(D, k)
        good = (h - Q(1, 10**5) <= c < h < b * l2) and ((b - 1) * U(2) <= c)
        good &= RESULTS[D,k]==c and mp.floor(mpf(c)/L(2))+1==b
        good &= mp.floor(mpf(c)*10**5)+1==h*10**5
        ok(abs(mpf(c)-mp.mpf(int(sp.numer(c)))/int(sp.denom(c)))<mp.mpf('1e-60'),
           f'cap precision {D},{k}')
        cells.append(f"k={k}: {float(c):.7f} < {float(h)}, 2^{b} [{ok(good, f'cap {D},{k}')}]")
    print(f"  D={D:>2}  " + ";  ".join(cells))
    N, C = TABLE[D][4], TABLE[D][5]
    lqD = lq.get(D, l2)
    lastN = 2 * cap(D, N + 1) < (N + 1) * lqD and 2 * cap(D, N) >= N * lqD
    goodC = all((j - 1) * cap(D, j) < C for j in range(5, N + 1)) and \
        max((j - 1) * cap(D, j) for j in range(5, N + 1)) > C - 1
    mono = all(cap(D, k) > cap(D, k + 1) for k in range(6, N + 2)) and cap(D, 5) > 30 and cap(D, 5) > cap(D, 6)
    k0 = cap(D, 6) <= 41 * mpf(L(2)) and cap(D, 5) > 41 * mpf(L(2))
    print(f"        N={N} (2Cal(N+1)<(N+1)l_q, sharp) [{ok(lastN, f'N {D}')}],  C={C} [{ok(goodC, f'C {D}')}],"
          f"  strict decrease [{ok(mono, f'mono {D}')}],  k_0=6 [{ok(k0, f'k0 {D}')}]")
print(f"  {len(checked)} comparisons checked against the exact transcript and Lean report.")

# ---------------------------------------------------------------- 6. unit sieve
print("\n== 6. Unit sieve (Section 9)")
UNITS = {40:(3,1),60:(4,1),65:(7,2),85:(4,1),104:(5,1)}
BEXP = {D: TABLE[D][0][1] for D in TABLE}
SURV = {D:{60:[(2,1,64)],65:[(2,-1,256)]}.get(D,[]) for D in FIELDS}

def five_full(n):
    if n == 1:
        return True
    f = sp.factorint(n, limit=10**5)
    rest = 1
    for p, e in f.items():
        if p < 10**5:
            if e < 5:
                return False
        else:
            rest *= p**e
    if rest == 1:
        return True
    # every prime factor of rest exceeds 1e5 and rest < 10^50 = (1e5)^10,
    assert rest < 10**50
    # so rest must be p^e with e >= 5 for a single prime p
    pp = sp.perfect_power(rest)
    return bool(pp) and all(ee * pp[1] >= 5 for ee in sp.factorint(pp[0]).values())


ok([x[0] for x in unitlogs]==list(UNITS),'regulator table')
for (D, root, lower, upper) in unitlogs:
    ea, eb = UNITS[D]
    th = (D % 2 + sp.sqrt(D)) / 2
    eps = ea + eb * th
    epsf = mpf(sp.N(eps, 100))
    ok(root < mp.sqrt(D)*10**12 < root+1 and lower < P*L(epsf) < upper == lower+1,
       f'regulator grid {D}')
    for sqbound in (root,root+1):
        ep = ea + eb*(D%2 + mp.mpf(sqbound)/10**12)/2
        ok(lower < P*L(ep) < upper, f'unit arguments {D}')
    ok(abs(L(epsf)-mpf(sp.log(eps)))<mp.mpf('1e-60'),f'unit log precision {D}')
    js = 1+int(mp.floor(2 * BEXP[D] * L(2) / L(epsf)))
    jok = epsf**(js - 1) < mp.mpf(2)**(2 * BEXP[D]) <= epsf**js and js == JSTAR[D]
    ok(str(D)+'&'+str(js)+'&' in src and f'{D} {js} {SURV[D]}' in rtext,
       f'unit exponent in paper and transcript {D}')
    # Check all possible traces by the Pell equations in SymPy.
    Neps = sp.expand(eps * (ea + eb * ((D % 2 - sp.sqrt(D)) / 2)))
    t_, c_ = D % 2, D // 4
    smaller = []
    for y in range(1,1+int(sp.floor((eps+1)/sp.sqrt(D)))):
        for rhs in (4,-4):
            u,exact = sp.integer_nthroot(D*y*y+rhs,2)
            if exact and (u-y*t_)%2==0 and 1 < (u+y*sp.sqrt(D))/2 < eps:
                smaller.append((u,y))
    tr = int(sp.expand(2 * ea + eb * t_))
    u_ = int(Neps)
    Lseq = [2, tr]
    while len(Lseq) < js:
        Lseq.append(tr * Lseq[-1] - u_ * Lseq[-2])
    found = []
    for j in range(js):
        for eta in (1, -1):
            n = abs(1 + u_**j + eta * Lseq[j])
            if n == 0:
                continue
            if five_full(n):
                found.append((j, eta, n))
    # exact check of the Lucas formula at the survivors
    luc = all(abs(sp.expand((1 + eta * eps**j) * (1 + eta * (ea + eb * ((D % 2 - sp.sqrt(D)) / 2))**j))) == n
              for (j, eta, n) in found)
    print(f"  D={D:>2}  eps={eps}, N(eps)={Neps} [{ok(2 < epsf < 40 and not smaller and Neps in (1, -1), f'unit {D}')}]  "
          f"j_*={js} [{ok(jok, f'jstar {D}')}]  survivors={found} [{ok(found == SURV[D] and luc, f'sieve {D}')}]")

from ast import literal_eval
from math import gcd

print("== 7. Proper cycles and the analytic class number formula")
lines = (ROOT/'verify'/'cycles.txt').read_text().splitlines()[1:]
expected = sorted( (u if u%4==1 else 4*u) for u in range(2,121)
                  if sp.mobius(u) and (u%4==1 or 4*u<=120) )
ok([int(line.split()[0]) for line in lines]==expected,'fundamental discriminants')
twos = []
for line in lines:
    *cols,cs = line.split(maxsplit=6)
    D,h,hp,x,y,n = map(int,cols)
    eps = (x+y*mp.sqrt(D))/2
    ok(x*x-D*y*y==4*n and abs(n)==1 and (x-y*D)%2==0 and eps>1,f'Pell {D}')
    charsum = mp.fsum(int(sp.kronecker_symbol(D,a))*mp.log(2*mp.sin(mp.pi*a/D))
                      for a in range(1,D))
    hnum = -charsum/(2*mp.log(eps))
    ok(abs(hnum-h)<mp.mpf('1e-87') and hp==(2 if n>0 else 1)*h,f'class formula {D}')
    if h==2:
        twos.append(D)
    cyc = literal_eval(cs)
    want = set()
    for b in range(1,int(mp.sqrt(D))+1):
        for u in sp.divisors(D-b*b):
            if (D-b*b)%(4*u)==0 and abs(mp.sqrt(D)-2*u)<b:
                for a in [u,-u]:
                    want.add((a,b,(b*b-D)//(4*a)))
    ok(len(cyc)==hp and sum(map(len,cyc))==len(want)
       and set(sum(cyc,[]))==want,f'reduced forms {D}')
    for row in cyc:
        for (a,b,c),u in zip(row,row[1:]+row[:1],strict=True):
            s = int(mp.floor((mp.sqrt(D)+b)/(2*abs(c))))*(1 if c>0 else -1)
            ok(u==(c,2*c*s-b,a-b*s+c*s*s),f'unimodular move {D}')
ok(twos==[*FIELDS,105,120],'wide list')
print('  h = 2 through 120',twos)

print('== 8. Norms, ideals and units')
for D in FIELDS:
    t,c = D%2,D//4
    m = 13 if D==104 else 5
    p = 3 if D==85 else 2
    r = int(D==60)
    residues = {(a*a+t*a*b-c*b*b)%m for a in range(m) for b in range(m)}
    ok(p%m not in residues and (-p)%m not in residues,f'obstruction {D}')
    w = sp.Matrix([[0,c],[1,t]])
    E = UNITS[D][0]*sp.eye(2)+UNITS[D][1]*w
    ok(E.det()==(1 if D==60 else -1),f'norm {D}')
    # Compare both lattices via Hermite normal form.
    from sympy.matrices.normalforms import hermite_normal_form as hnf
    A = sp.Matrix([[p,-r],[0,1]])
    prod = sp.Matrix.hstack(p*A,(w-r*sp.eye(2))*A)
    v,b = {65:(4,1),85:(3,1)}.get(D,(2,0))
    ok(hnf(prod)==hnf(v*sp.eye(2)+b*w) and hnf(prod).det()==p*p,f'Q square {D}')
    rows=[]
    for j in range(25):
        for sign in [1,-1]:
            z = sp.eye(2)+sign*E**j
            if z.det()==0:
                continue
            g = gcd(*map(int,z[:,0]))
            vals=[]
            for l,k in sp.factorint(abs(z.det())).items():
                a = int(sp.multiplicity(l,g))
                symbol = sp.kronecker_symbol(D,l)
                vals += ([k] if symbol==0 else [k//2] if symbol==-1 else [a,k-a])
            vals = sorted(int(i) for i in vals if i)
            if min(vals,default=10)>=2:
                rows.append((j,sign,vals))
    ok(f'squareful through exponent 24 {D} {rows}' in rtext,f'small units {D}')
    print(' ',D,'squareful',rows)

hits = [list(map(int,l.split()[1:])) for l in rtext.splitlines() if l.startswith('hit ')]
ok(len(hits)==1,'occurrences')
a,b,u,v,g,j = hits[0]
sq = sp.sqrt(15)
A,B,C = a+b*sq,u+v*sq,g+j*sq
ok(sp.expand(A+B+C)==0 and u*u-15*v*v==1 and sp.expand(A-B*(4+sq)**2)==0
   and sp.expand(C+8*(4+sq)*B)==0,'raw orbit')
ok(max(abs(4+sq),abs(4-sq),8)**2==64 and 2*sp.multiplicity(2,8)==6,'height and order')
if FAILURES:
    print("FAILURES",FAILURES)
    sys.exit(1)
print("ALL INDEPENDENT CHECKS PASSED")
