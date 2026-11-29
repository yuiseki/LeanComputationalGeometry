#!/usr/bin/env python3
"""Search for Heilbronn configurations (numerical; nothing here is a proof).

Maximizes the least triangle value over n points in the unit square
(value = area) or in the triangle (0,0), (1,0), (0,1) (value = area as a
fraction of its area 1/2, i.e. |det|), the normalisations of Leaps in Bounds.

Method: sequential linear programming on the epigraph form
    max t  s.t.  s_ijk * det_ijk(z) >= t  for the near-active triples,
with the signs s fixed at the current point, a box trust region, and the
region's linear constraints kept exactly. Each LP step is accepted only if
the true least value (over all triples) increases. This converges to points
where no first-order improving direction exists (a local optimum in the KKT
sense), not to a global optimum.

Candidates are then snapped to rationals (boundary coordinates made exact)
and re-checked in exact rational arithmetic by `exact_min`. Only the exact
value is ever reported as a candidate bound.

Usage:
  heilbronn_search.py REGION N STARTS SEED [--records FILE] [--time SECONDS]
"""
import argparse
import itertools
import json
import sys
import time
from fractions import Fraction

import numpy as np
from scipy.optimize import linprog


def region_constraints(region, n):
    """A z <= b for z = (x_0, y_0, x_1, y_1, ...)."""
    rows, rhs = [], []
    per = ([(-1, 0, 0), (1, 0, 1), (0, -1, 0), (0, 1, 1)] if region == "square"
           else [(-1, 0, 0), (0, -1, 0), (1, 1, 1)])
    for i in range(n):
        for a, b, c in per:
            r = np.zeros(2 * n)
            r[2 * i], r[2 * i + 1] = a, b
            rows.append(r)
            rhs.append(c)
    return np.array(rows), np.array(rhs, dtype=float)


class Problem:
    def __init__(self, region, n):
        self.region, self.n = region, n
        self.T = np.array(list(itertools.combinations(range(n), 3)))
        self.scale = 0.5 if region == "square" else 1.0
        self.A, self.b = region_constraints(region, n)

    def dets(self, z):
        P = z.reshape(-1, 2)
        i, j, k = self.T.T
        return ((P[j, 0] - P[i, 0]) * (P[k, 1] - P[i, 1])
                - (P[k, 0] - P[i, 0]) * (P[j, 1] - P[i, 1]))

    def value(self, z):
        return self.scale * np.abs(self.dets(z)).min()

    def grads(self, z, idx):
        """Gradient rows of det for the triples idx (dense, 2n columns)."""
        P = z.reshape(-1, 2)
        i, j, k = self.T[idx].T
        G = np.zeros((len(idx), 2 * self.n))
        r = np.arange(len(idx))
        G[r, 2 * i] += P[j, 1] - P[k, 1]
        G[r, 2 * i + 1] += P[k, 0] - P[j, 0]
        G[r, 2 * j] += P[k, 1] - P[i, 1]
        G[r, 2 * j + 1] += P[i, 0] - P[k, 0]
        G[r, 2 * k] += P[i, 1] - P[j, 1]
        G[r, 2 * k + 1] += P[j, 0] - P[i, 0]
        return G

    def project(self, z):
        P = z.reshape(-1, 2).copy()
        if self.region == "square":
            P = np.clip(P, 0, 1)
        else:
            P = np.clip(P, 0, None)
            s = P.sum(axis=1)
            over = s > 1
            P[over] /= s[over][:, None]
        return P.ravel()

    def slp(self, z, iters=400, rho=0.05, tol=1e-15, band=2.0):
        z = self.project(z)
        best = self.value(z)
        for _ in range(iters):
            D = self.dets(z)
            a = np.abs(D)
            m = a.min()
            act = np.nonzero(a <= band * m + 1e-12)[0]
            if len(act) > 4000:
                act = np.argsort(a)[:4000]
            s = np.sign(D[act])
            s[s == 0] = 1
            G = self.grads(z, act) * s[:, None]
            # variables (dz, dt); maximize dt
            nv = 2 * self.n + 1
            c = np.zeros(nv)
            c[-1] = -1
            A1 = np.hstack([-G, np.ones((len(act), 1))])
            b1 = np.abs(D[act]) - m
            A2 = np.hstack([self.A, np.zeros((len(self.A), 1))])
            b2 = self.b - self.A @ z
            bounds = [(-rho, rho)] * (2 * self.n) + [(None, None)]
            res = linprog(c, A_ub=np.vstack([A1, A2]), b_ub=np.concatenate([b1, b2]),
                          bounds=bounds, method="highs")
            if res.status != 0:
                rho *= 0.5
                if rho < tol:
                    break
                continue
            zn = self.project(z + res.x[:-1])
            vn = self.value(zn)
            if vn > best * (1 + 1e-15):
                z, best = zn, vn
                rho = min(rho * 1.5, 0.2)
            else:
                rho *= 0.4
                if rho < tol:
                    break
        return z, best


def soft_anneal(prob, z, rng, betas=(30, 100, 300, 1000, 3000, 10000)):
    """Continuation on a smooth surrogate of the least |det|: maximize
    softmin_beta(|det|) = -log(sum exp(-beta |det|)) / beta with |det|
    smoothed, by L-BFGS-B in coordinates (u, v) in [0, 1]^2 per point
    (the triangle is reached by x = u, y = v (1 - u)), raising beta."""
    from scipy.optimize import minimize
    n, tri = prob.n, prob.region == "triangle"

    def to_z(w):
        U = w.reshape(-1, 2)
        if not tri:
            return U.ravel()
        return np.c_[U[:, 0], U[:, 1] * (1 - U[:, 0])].ravel()

    def from_z(z):
        P = z.reshape(-1, 2)
        if not tri:
            return P.ravel()
        u = P[:, 0]
        v = np.where(u < 1 - 1e-12, P[:, 1] / np.maximum(1 - u, 1e-12), 0.5)
        return np.c_[u, np.clip(v, 0, 1)].ravel()

    def fg(w, beta):
        z = to_z(w)
        D = prob.dets(z)
        a = np.sqrt(D * D + 1e-12)
        e = -beta * a
        mx = e.max()
        ex = np.exp(e - mx)
        S = ex.sum()
        f = -(mx + np.log(S)) / beta          # softmin, to be maximized
        wts = ex / S                           # d f / d a
        dD = wts * D / a
        G = prob.grads(z, np.arange(len(D)))
        gz = G.T @ dD
        if tri:
            U = w.reshape(-1, 2)
            gZ = gz.reshape(-1, 2)
            gu = gZ[:, 0] - gZ[:, 1] * U[:, 1]
            gv = gZ[:, 1] * (1 - U[:, 0])
            gw = np.c_[gu, gv].ravel()
        else:
            gw = gz
        return -f, -gw

    w = np.clip(from_z(z), 0, 1)
    for beta in betas:
        r = minimize(fg, w, args=(beta / max(prob.scale, 1e-9),), jac=True, method="L-BFGS-B",
                     bounds=[(0, 1)] * (2 * n), options={"maxiter": 300})
        w = r.x
    return to_z(w)


def random_start(region, n, rng):
    P = rng.random((n, 2))
    if region == "triangle":
        flip = P.sum(axis=1) > 1
        P[flip] = 1 - P[flip]
    return P.ravel()


def snap(region, z, den=10 ** 15):
    """Rational coordinates; coordinates within 1e-11 of the boundary are put
    on it exactly."""
    P = z.reshape(-1, 2)
    out = []
    for x, y in P:
        fx = Fraction(round(x * den), den)
        fy = Fraction(round(y * den), den)
        for f in ("x", "y"):
            v = fx if f == "x" else fy
            if abs(v) < Fraction(1, 10 ** 11):
                v = Fraction(0)
            if region == "square" and abs(v - 1) < Fraction(1, 10 ** 11):
                v = Fraction(1)
            if f == "x":
                fx = v
            else:
                fy = v
        if region == "triangle" and abs(fx + fy - 1) < Fraction(1, 10 ** 11):
            fy = 1 - fx
        if region == "triangle" and fx + fy > 1:
            fy = 1 - fx
        fx, fy = max(fx, Fraction(0)), max(fy, Fraction(0))
        if region == "square":
            fx, fy = min(fx, Fraction(1)), min(fy, Fraction(1))
        out.append((fx, fy))
    return out


def exact_min(region, pts):
    """The exact least value (area, or fraction of the triangle's area)."""
    for x, y in pts:
        assert x >= 0 and y >= 0
        assert (x <= 1 and y <= 1) if region == "square" else (x + y <= 1)
    best = None
    for (x1, y1), (x2, y2), (x3, y3) in itertools.combinations(pts, 3):
        d = abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))
        if best is None or d < best:
            best = d
    return best / 2 if region == "square" else best


def parse_value(v):
    """A record value as written in the certificates: decimal or \\frac{a}{b}."""
    import re
    m = re.fullmatch(r"\\frac\{(\d+)\}\{(\d+)\}", v)
    return Fraction(int(m[1]), int(m[2])) if m else Fraction(v)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("region", choices=["square", "triangle"])
    ap.add_argument("n", type=int)
    ap.add_argument("starts", type=int)
    ap.add_argument("seed", type=int)
    ap.add_argument("--records")
    ap.add_argument("--time", type=float, default=1e9)
    ap.add_argument("--perturb", type=float, default=0.0,
                    help="if > 0, start from the record perturbed by this much")
    ap.add_argument("--hop", action="store_true",
                    help="basin hopping: after 20 random starts, repeatedly re-sample 1 to 3 "
                         "points of the best configuration (or jitter all), re-optimize, keep "
                         "if better")
    ap.add_argument("--soft", action="store_true",
                    help="run the soft-min continuation before each local solve")
    ap.add_argument("--out")
    args = ap.parse_args()
    rng = np.random.default_rng(args.seed)
    prob = Problem(args.region, args.n)
    rec_val, rec_z = None, None
    if args.records:
        recs = json.load(open(args.records))
        r = recs.get(f"heilbronn-{args.region}-{args.n}")
        if r:
            rec_val = float(parse_value(r["value"]))
            rec_z = np.array([float(Fraction(c)) for p in r["points"] for c in p])
    t0 = time.time()
    vals = []
    best = (-1, None)
    for s in range(args.starts):
        if time.time() - t0 > args.time:
            break
        from_rec = args.hop and rec_z is not None and args.perturb > 0
        if from_rec and s == 0:
            z0 = rec_z.copy()
        elif args.hop and (s >= 20 or (from_rec and s >= 1)):
            z0 = best[1].copy()
            if rng.random() < 0.7:
                for i in rng.choice(args.n, size=rng.integers(1, 4), replace=False):
                    z0[2 * i:2 * i + 2] = random_start(args.region, 1, rng)
            else:
                z0 = z0 + rng.choice([0.01, 0.03, 0.1]) * rng.normal(size=z0.shape)
        elif args.perturb > 0 and rec_z is not None:
            z0 = rec_z + args.perturb * rng.normal(size=rec_z.shape)
        else:
            z0 = random_start(args.region, args.n, rng)
        if args.soft:
            z0 = soft_anneal(prob, z0, rng)
        z, v = prob.slp(z0)
        z, v = prob.slp(z, rho=1e-4, band=1.5)
        vals.append(v)
        if v > best[0]:
            best = (v, z)
    v, z = best
    pts = snap(args.region, z)
    ex = exact_min(args.region, pts)
    vals = np.array(vals)
    summary = {
        "region": args.region, "n": args.n, "starts": len(vals), "seed": args.seed,
        "perturb": args.perturb, "seconds": round(time.time() - t0, 1),
        "best_float": v, "best_exact": str(ex), "best_exact_float": float(ex),
        "record": rec_val,
        "exact_minus_record": (float(ex) - rec_val) if rec_val is not None else None,
        "within_1e-6_of_best": int((vals >= v - 1e-6).sum()),
        "median": float(np.median(vals)),
        "points": [[str(x), str(y)] for x, y in pts],
    }
    if args.out:
        json.dump(summary, open(args.out, "w"))
    print(json.dumps({k: summary[k] for k in summary if k != "points"}))


if __name__ == "__main__":
    main()
