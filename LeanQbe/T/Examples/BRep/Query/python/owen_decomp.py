# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 LeanQbe Contributors
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     http://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Owen (2D) & Sitharam (3D) Exact Rigid-Cluster Constraint-Graph Decomposers.

Bridges graph-theoretic geometric constraint decomposition directly to the
C11 Dulmage-Mendelsohn solver (`flint_solve_system_dm`), primitive number-field
joining (`flint_nf_join_primitive`), exact sign certification
(`flint_nf_eval_sign`), and independent posterior sparse RUR verification
(`flint_solve_check_rur_cert_sparse`):

  1. **Owen (1991) 2D Rigid-Cluster Decomposition (`OwenSketch2D`, `solve_owen_2d`)**:
     * Detects 2-vertex hinge cuts (`{u, v}`) and 3-cluster triangle splits
       (`{A, B, C}` with rigid clusters `C_AB`, `C_BC`, `C_CA` satisfying Laman
       count `|E(C)| = 2|V(C)| - 3` even when no direct chord edges `AB, BC, CA`
       exist — breaking giant coupled SCCs that stall pure DM!).
     * Solves each rigid cluster locally in its own canonical frame via C11 DM.
     * Recombines clusters across shared 2-vertex hinges using the **purely
       rational 2D rigid isometry** over the joined primitive field `Q(theta)`:
         `T_sigma(q') = A + ((q'-A')·u' / L^2) * u + sigma * ((q'-A')·u'^perp / L^2) * u^perp`
       introducing ZERO extraneous square roots (`sigma in {+1, -1}` disambiguated
       by exact `flint_nf_eval_sign` on `orient2d` inequalities).
     * Certifies EVERY returned full-system solution against the ORIGINAL
       undecomposed `2*|V|`-variable `SparsePolySystem` via independent C11
       `flint_solve_check_rur_cert_sparse` (fail-closed!).

  2. **Sitharam (2001) 3D Frontier Rigid-Cluster Decomposition (`SitharamSketch3D`, `solve_sitharam_3d`)**:
     * Detects 3-vertex non-collinear hinge-triangle cuts (`{A, B, C}`) splitting
       rigid 3D distance graphs (`|E(C)| = 3|V(C)| - 6`).
     * Solves each rigid 3D sub-cluster locally via C11 DM.
     * Recombines clusters across shared hinge triangles using the **purely
       rational 3D rigid isometry** (`det = ||u x v||^2 > 0`, ZERO extra square
       roots) and certifies EVERY full `3*|V|`-variable solution via independent
       C11 `flint_solve_check_rur_cert_sparse`.
"""

from __future__ import annotations

from collections import deque
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from typing import Any, Sequence

try:
    from . import pybrep_query as pq
    from . import solve_v02 as sv2
except ImportError:
    import pybrep_query as pq  # type: ignore[no-redef]
    import solve_v02 as sv2  # type: ignore[no-redef]


# ============================================================================
# 1. Exact Univariate Arithmetic Over Q(theta) = Q[z]/(M(z))
# ============================================================================

PolyQ = tuple[Fraction, ...]


def _poly_trim(p: Sequence[Fraction]) -> PolyQ:
    out = list(p)
    while out and out[-1] == 0:
        out.pop()
    return tuple(out)


def _poly_pad(p: PolyQ, deg: int) -> PolyQ:
    if len(p) >= deg:
        return p[:deg]
    return p + (Fraction(0),) * (deg - len(p))


def _poly_add(a: PolyQ, b: PolyQ) -> PolyQ:
    n = max(len(a), len(b))
    res = [
        (a[i] if i < len(a) else Fraction(0)) + (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _poly_trim(res)


def _poly_sub(a: PolyQ, b: PolyQ) -> PolyQ:
    n = max(len(a), len(b))
    res = [
        (a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0))
        for i in range(n)
    ]
    return _poly_trim(res)


def _poly_neg(a: PolyQ) -> PolyQ:
    return tuple(-c for c in a)


def _poly_mul(a: PolyQ, b: PolyQ) -> PolyQ:
    if not a or not b:
        return ()
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                res[i + j] += ca * cb
    return _poly_trim(res)


def _poly_divrem(a: PolyQ, b: PolyQ) -> tuple[PolyQ, PolyQ]:
    b_t = _poly_trim(b)
    if not b_t:
        raise ZeroDivisionError("Polynomial division by zero")
    r = list(_poly_trim(a))
    db = len(b_t) - 1
    lcb = b_t[-1]
    if len(r) <= db:
        return (), tuple(r)
    q = [Fraction(0)] * (len(r) - db)
    while len(r) > db:
        shift = len(r) - 1 - db
        fac = r[-1] / lcb
        q[shift] = fac
        for i in range(db + 1):
            r[shift + i] -= fac * b_t[i]
        while r and r[-1] == 0:
            r.pop()
    return _poly_trim(q), tuple(r)


def _poly_rem(a: PolyQ, mod: PolyQ) -> PolyQ:
    return _poly_divrem(a, mod)[1]


def _poly_xgcd(a: PolyQ, b: PolyQ) -> tuple[PolyQ, PolyQ, PolyQ]:
    r0, r1 = _poly_trim(a), _poly_trim(b)
    s0, s1 = (Fraction(1),), ()
    t0, t1 = (), (Fraction(1),)
    while r1:
        q, r2 = _poly_divrem(r0, r1)
        r0, r1 = r1, r2
        s0, s1 = s1, _poly_sub(s0, _poly_mul(q, s1))
        t0, t1 = t1, _poly_sub(t0, _poly_mul(q, t1))
    if not r0:
        return (), (), ()
    inv_lc = Fraction(1) / r0[-1]
    return (
        tuple(c * inv_lc for c in r0),
        tuple(c * inv_lc for c in s0),
        tuple(c * inv_lc for c in t0),
    )


def _poly_compose_mod(p: PolyQ, sub: PolyQ, mod: PolyQ) -> PolyQ:
    acc: PolyQ = ()
    for coeff in reversed(p):
        acc = _poly_rem(_poly_mul(acc, sub), mod)
        if coeff != 0:
            acc = _poly_add(acc, (coeff,))
    return _poly_rem(acc, mod)


def _poly_eval_float(p: PolyQ, theta_approx: float) -> float:
    acc = 0.0
    for coeff in reversed(p):
        acc = acc * theta_approx + float(coeff)
    return acc


def _field_mod_poly(field: sv2.AlgField) -> PolyQ:
    return tuple(Fraction(c) for c in field.minpoly)


def _nf_add(a: PolyQ, b: PolyQ, mod: PolyQ) -> PolyQ:
    return _poly_rem(_poly_add(a, b), mod)


def _nf_sub(a: PolyQ, b: PolyQ, mod: PolyQ) -> PolyQ:
    return _poly_rem(_poly_sub(a, b), mod)


def _nf_mul(a: PolyQ, b: PolyQ, mod: PolyQ) -> PolyQ:
    return _poly_rem(_poly_mul(a, b), mod)


def _nf_inv(a: PolyQ, field: sv2.AlgField) -> PolyQ:
    mod = _field_mod_poly(field)
    a_r = _poly_rem(a, mod)
    if not a_r:
        raise ZeroDivisionError("Inversion of zero in Q(theta)")
    g, s, _ = _poly_xgcd(a_r, mod)
    if len(g) != 1:
        # Handle reducible minimal polynomial via exact sign check + cofactor split
        sgn = sv2.flint_nf_eval_sign(field, _poly_pad(a_r, field.deg))
        if sgn == 0:
            raise ZeroDivisionError("Element vanishes at theta (zero divisor in Q(theta))")
        cof, _ = _poly_divrem(mod, g)
        g2, s2, _ = _poly_xgcd(a_r, cof)
        if len(g2) != 1:
            raise ArithmeticError("Failed D5 inverse in Q(theta)")
        return _poly_rem(s2, mod)
    return _poly_rem(s, mod)


def _nf_div(a: PolyQ, b: PolyQ, field: sv2.AlgField) -> PolyQ:
    mod = _field_mod_poly(field)
    return _nf_mul(a, _nf_inv(b, field), mod)


def _nf_sgn(a: PolyQ, field: sv2.AlgField) -> int:
    mod = _field_mod_poly(field)
    a_r = _poly_rem(a, mod)
    if not a_r:
        return 0
    if len(a_r) == 1:
        return 1 if a_r[0] > 0 else (-1 if a_r[0] < 0 else 0)
    return sv2.flint_nf_eval_sign(field, _poly_pad(a_r, field.deg))


def _nf_is_rat(a: PolyQ, mod: PolyQ) -> Fraction | None:
    r = _poly_rem(a, mod)
    if not r:
        return Fraction(0)
    if len(r) == 1:
        return r[0]
    return None


def _q_field() -> sv2.AlgField:
    return sv2.AlgField(
        deg=1,
        minpoly=(0, 1),
        theta_lo=Fraction(0),
        theta_hi=Fraction(0),
        theta_approx=0.0,
        minpoly_str="z",
    )


def _join_fields_and_embed(
    fa: sv2.AlgField,
    vals_a: dict[Any, tuple[PolyQ, ...]],
    fb: sv2.AlgField,
    vals_b: dict[Any, tuple[PolyQ, ...]],
    join_counter: list[int],
) -> tuple[sv2.AlgField, dict[Any, tuple[PolyQ, ...]], dict[Any, tuple[PolyQ, ...]]]:
    """Join two real primitive fields via `flint_nf_join_primitive` and embed all coordinate tuples."""
    if fa.deg == 1:
        mod_b = _field_mod_poly(fb)
        ea = {k: tuple(_poly_rem(p, mod_b) for p in v) for k, v in vals_a.items()}
        eb = {k: tuple(_poly_rem(p, mod_b) for p in v) for k, v in vals_b.items()}
        return fb, ea, eb
    if fb.deg == 1:
        mod_a = _field_mod_poly(fa)
        ea = {k: tuple(_poly_rem(p, mod_a) for p in v) for k, v in vals_a.items()}
        eb = {k: tuple(_poly_rem(p, mod_a) for p in v) for k, v in vals_b.items()}
        return fa, ea, eb
    if fa.minpoly == fb.minpoly and fa.theta_lo == fb.theta_lo and fa.theta_hi == fb.theta_hi:
        mod_a = _field_mod_poly(fa)
        ea = {k: tuple(_poly_rem(p, mod_a) for p in v) for k, v in vals_a.items()}
        eb = {k: tuple(_poly_rem(p, mod_a) for p in v) for k, v in vals_b.items()}
        return fa, ea, eb

    jres = sv2.flint_nf_join_primitive(fa, fb)
    join_counter[0] += 1
    jf = jres.joined
    jmod = _field_mod_poly(jf)
    a_emb = _poly_trim(jres.a_in_joined)
    b_emb = _poly_trim(jres.b_in_joined)
    ea = {k: tuple(_poly_compose_mod(p, a_emb, jmod) for p in v) for k, v in vals_a.items()}
    eb = {k: tuple(_poly_compose_mod(p, b_emb, jmod) for p in v) for k, v in vals_b.items()}
    return jf, ea, eb


# ============================================================================
# 2. Owen (1991) 2D Rigid-Cluster Decomposition Solver
# ============================================================================


@dataclass(frozen=True)
class OwenStats:
    """Telemetry from Owen 2D rigid-cluster decomposition."""

    n_vertices: int
    n_vars: int
    n_edges: int
    decomp_strategy: str
    n_clusters: int
    cluster_sizes: tuple[int, ...]
    max_cluster_vars: int
    max_dm_block_vars: int
    n_nf_joins: int
    rur_certified: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "n_vertices": self.n_vertices,
            "n_vars": self.n_vars,
            "n_edges": self.n_edges,
            "decomp_strategy": self.decomp_strategy,
            "n_clusters": self.n_clusters,
            "cluster_sizes": list(self.cluster_sizes),
            "max_cluster_vars": self.max_cluster_vars,
            "max_dm_block_vars": self.max_dm_block_vars,
            "n_nf_joins": self.n_nf_joins,
            "rur_certified": self.rur_certified,
        }


@dataclass(frozen=True)
class OwenSketch2D:
    """Exact 2D distance-and-orientation rigid constraint graph `G = (V, E)`.

    Variables are ordered `(x_0, y_0, x_1, y_1, ..., x_{n-1}, y_{n-1})` (`2*n` vars).
    Grounding fixes `origin_v = (0, 0)` and `y_{xaxis_v} = 0` with `x_{xaxis_v} > 0`.
    """

    n_vertices: int
    edges: tuple[tuple[int, int, Fraction], ...]          # (u, v, dist_sq)
    orientations: tuple[tuple[int, int, int], ...]        # (a, b, c): orient2d(a, b, c) > 0
    origin_v: int = 0
    xaxis_v: int = 1
    max_deg: int = 0

    def __post_init__(self) -> None:
        if self.n_vertices < 2:
            raise ValueError("OwenSketch2D requires at least 2 vertices")
        norm_edges: list[tuple[int, int, Fraction]] = []
        seen: set[tuple[int, int]] = set()
        for u, v, dsq in self.edges:
            if u == v or not (0 <= u < self.n_vertices) or not (0 <= v < self.n_vertices):
                raise ValueError(f"Invalid edge ({u}, {v})")
            key = (u, v) if u < v else (v, u)
            if key in seen:
                continue
            seen.add(key)
            f_dsq = pq.as_rat(dsq)
            if f_dsq <= 0:
                raise ValueError(f"Edge ({u}, {v}) must have positive squared distance, got {f_dsq}")
            norm_edges.append((key[0], key[1], f_dsq))
        object.__setattr__(self, "edges", tuple(norm_edges))
        norm_ori: list[tuple[int, int, int]] = []
        for a, b, c in self.orientations:
            if len({a, b, c}) != 3 or min(a, b, c) < 0 or max(a, b, c) >= self.n_vertices:
                raise ValueError(f"Invalid orientation triple {(a, b, c)}")
            norm_ori.append((a, b, c))
        object.__setattr__(self, "orientations", tuple(norm_ori))

    def to_sparse_system(self) -> sv2.SparsePolySystem:
        """Emit the full undecomposed `2 * n_vertices` `SparsePolySystem` for direct
        benchmarking or independent posterior RUR certificate verification."""
        nvars = 2 * self.n_vertices
        eqs: list[sv2.PolyExpr] = [
            sv2.poly_var(2 * self.origin_v),
            sv2.poly_var(2 * self.origin_v + 1),
            sv2.poly_var(2 * self.xaxis_v + 1),
        ]
        for u, v, dsq in self.edges:
            xu, yu = sv2.poly_var(2 * u), sv2.poly_var(2 * u + 1)
            xv, yv = sv2.poly_var(2 * v), sv2.poly_var(2 * v + 1)
            eqs.append(sv2.dist_sq_2d(xu, yu, xv, yv) - dsq)
        ineqs: list[tuple[sv2.PolyExpr, int]] = [
            (sv2.poly_var(2 * self.xaxis_v), sv2.INEQ_GT),
        ]
        for a, b, c in self.orientations:
            xa, ya = sv2.poly_var(2 * a), sv2.poly_var(2 * a + 1)
            xb, yb = sv2.poly_var(2 * b), sv2.poly_var(2 * b + 1)
            xc, yc = sv2.poly_var(2 * c), sv2.poly_var(2 * c + 1)
            ori = (xb - xa) * (yc - ya) - (yb - ya) * (xc - xa)
            ineqs.append((ori, sv2.INEQ_GT))
        return sv2.SparsePolySystem(nvars=nvars, eqs=eqs, ineqs=ineqs, max_deg=self.max_deg)


def _orient2d_nf(
    a: tuple[PolyQ, PolyQ],
    b: tuple[PolyQ, PolyQ],
    c: tuple[PolyQ, PolyQ],
    mod: PolyQ,
) -> PolyQ:
    return _nf_sub(
        _nf_mul(_nf_sub(b[0], a[0], mod), _nf_sub(c[1], a[1], mod), mod),
        _nf_mul(_nf_sub(b[1], a[1], mod), _nf_sub(c[0], a[0], mod), mod),
        mod,
    )


def _dist_sq_2d_nf(
    a: tuple[PolyQ, PolyQ],
    b: tuple[PolyQ, PolyQ],
    mod: PolyQ,
) -> PolyQ:
    dx = _nf_sub(b[0], a[0], mod)
    dy = _nf_sub(b[1], a[1], mod)
    return _nf_add(_nf_mul(dx, dx, mod), _nf_mul(dy, dy, mod), mod)


def _owen_place_cluster_2d(
    field: sv2.AlgField,
    target_a: tuple[PolyQ, PolyQ],
    target_b: tuple[PolyQ, PolyQ],
    local_a: tuple[PolyQ, PolyQ],
    local_b: tuple[PolyQ, PolyQ],
    local_pts: dict[int, tuple[PolyQ, PolyQ]],
    sigma: int,
) -> dict[int, tuple[PolyQ, PolyQ]]:
    """Exact rational 2D Owen rigid-cluster recombination (`sigma in {+1, -1}`):

        T_sigma(q') = A + ((q' - A') · u' / L^2) * u
                        + sigma * ((q' - A') · (u')^perp / L^2) * u^perp

    where `u = B - A`, `u' = B' - A'`, `L^2 = ||u'||^2 = ||u||^2 > 0`.
    Purely rational in `Q(theta)`: introduces ZERO square roots!
    """
    mod = _field_mod_poly(field)
    ux = _nf_sub(target_b[0], target_a[0], mod)
    uy = _nf_sub(target_b[1], target_a[1], mod)
    upx = _nf_sub(local_b[0], local_a[0], mod)
    upy = _nf_sub(local_b[1], local_a[1], mod)
    lsq = _nf_add(_nf_mul(upx, upx, mod), _nf_mul(upy, upy, mod), mod)
    inv_lsq = _nf_inv(lsq, field)
    sig_p: PolyQ = (Fraction(sigma),)

    placed: dict[int, tuple[PolyQ, PolyQ]] = {}
    for v, (qx, qy) in local_pts.items():
        dx = _nf_sub(qx, local_a[0], mod)
        dy = _nf_sub(qy, local_a[1], mod)
        # alpha = (dx*upx + dy*upy) / L^2
        alpha = _nf_mul(_nf_add(_nf_mul(dx, upx, mod), _nf_mul(dy, upy, mod), mod), inv_lsq, mod)
        # beta = (-dx*upy + dy*upx) / L^2 = (dx, dy) · (-upy, upx) / L^2
        beta = _nf_mul(_nf_sub(_nf_mul(dy, upx, mod), _nf_mul(dx, upy, mod), mod), inv_lsq, mod)
        sbeta = _nf_mul(sig_p, beta, mod)
        # u^perp = (-uy, ux)
        nx = _nf_add(target_a[0], _nf_sub(_nf_mul(alpha, ux, mod), _nf_mul(sbeta, uy, mod), mod), mod)
        ny = _nf_add(target_a[1], _nf_add(_nf_mul(alpha, uy, mod), _nf_mul(sbeta, ux, mod), mod), mod)
        placed[v] = (nx, ny)
    return placed


def _find_owen_3cluster_triangle(
    verts: list[int],
    edges: list[tuple[int, int, Fraction]],
) -> tuple[tuple[int, int, int], tuple[list[int], list[int], list[int]]] | None:
    """Detect an Owen 3-cluster triangle decomposition: 3 shared hinge vertices `(A, B, C)`
    whose removal splits `G` into 3 vertex-disjoint sub-clusters `C_AB, C_BC, C_CA`
    each satisfying the 2D Laman rigidity count `|E(C)| = 2|V(C)| - 3` (with `|V(C)| >= 3`)."""
    vset = set(verts)
    adj: dict[int, set[int]] = {v: set() for v in verts}
    for u, v, _ in edges:
        if u in vset and v in vset:
            adj[u].add(v)
            adj[v].add(u)

    # Candidate hinges have degree >= 2; order by degree descending for fast hit
    cands = sorted(verts, key=lambda x: (-len(adj[x]), x))
    for a, b, c in combinations(cands, 3):
        hinges = {a, b, c}
        rem = [v for v in verts if v not in hinges]
        if not rem:
            continue
        # Connected components of G \ {a, b, c}
        visited: set[int] = set()
        comps: list[set[int]] = []
        for s in rem:
            if s in visited:
                continue
            comp: set[int] = set()
            dq = deque([s])
            visited.add(s)
            while dq:
                cur = dq.popleft()
                comp.add(cur)
                for nb in adj[cur]:
                    if nb not in hinges and nb not in visited:
                        visited.add(nb)
                        dq.append(nb)
            comps.append(comp)
        if len(comps) < 2:
            continue
        # Group components by which pair of hinges they attach to
        pair_groups: dict[tuple[int, int], set[int]] = {
            (a, b): set(),
            (b, c): set(),
            (c, a): set(),
        }
        valid = True
        for comp in comps:
            attached = {h for h in hinges if any(nb in comp for nb in adj[h])}
            if attached == {a, b}:
                pair_groups[(a, b)].update(comp)
            elif attached == {b, c}:
                pair_groups[(b, c)].update(comp)
            elif attached == {c, a}:
                pair_groups[(c, a)].update(comp)
            else:
                valid = False
                break
        if not valid:
            continue

        c_ab = sorted(pair_groups[(a, b)] | {a, b})
        c_bc = sorted(pair_groups[(b, c)] | {b, c})
        c_ca = sorted(pair_groups[(c, a)] | {c, a})
        # Every cluster must be nontrivial (>= 3 verts) or a direct chord edge (2 verts, 1 edge)
        if max(len(c_ab), len(c_bc), len(c_ca)) >= len(verts):
            continue
        ok_counts = True
        for cv in (c_ab, c_bc, c_ca):
            cv_set = set(cv)
            ecnt = sum(1 for u, v, _ in edges if u in cv_set and v in cv_set)
            if ecnt != 2 * len(cv) - 3:
                ok_counts = False
                break
        if ok_counts:
            # Verify all edges are partitioned across the 3 clusters
            s_ab, s_bc, s_ca = set(c_ab), set(c_bc), set(c_ca)
            cov = sum(
                1
                for u, v, _ in edges
                if (u in s_ab and v in s_ab)
                or (u in s_bc and v in s_bc)
                or (u in s_ca and v in s_ca)
            )
            if cov == len(edges):
                return (a, b, c), (c_ab, c_bc, c_ca)
    return None


def _find_owen_2cut(
    verts: list[int],
    edges: list[tuple[int, int, Fraction]],
) -> tuple[tuple[int, int], list[int], list[int]] | None:
    """Detect an Owen 2-vertex hinge cut `{a, b}` splitting `G` into two rigid
    sub-clusters `C1, C2` (each `>= 3` verts) sharing `{a, b}` with Laman count."""
    vset = set(verts)
    adj: dict[int, set[int]] = {v: set() for v in verts}
    for u, v, _ in edges:
        if u in vset and v in vset:
            adj[u].add(v)
            adj[v].add(u)

    cands = sorted(verts, key=lambda x: (-len(adj[x]), x))
    for a, b in combinations(cands, 2):
        hinge = {a, b}
        rem = [v for v in verts if v not in hinge]
        visited: set[int] = set()
        comps: list[set[int]] = []
        for s in rem:
            if s in visited:
                continue
            comp: set[int] = set()
            dq = deque([s])
            visited.add(s)
            while dq:
                cur = dq.popleft()
                comp.add(cur)
                for nb in adj[cur]:
                    if nb not in hinge and nb not in visited:
                        visited.add(nb)
                        dq.append(nb)
            comps.append(comp)
        if len(comps) < 2:
            continue
        # Partition components into two sides C1 (containing largest/first comp) and C2 (rest)
        c1_set = set(comps[0]) | hinge
        c2_set = set().union(*comps[1:]) | hinge
        has_chord = any((u == a and v == b) or (u == b and v == a) for u, v, _ in edges)
        e1 = sum(1 for u, v, _ in edges if u in c1_set and v in c1_set)
        e2 = sum(1 for u, v, _ in edges if u in c2_set and v in c2_set)
        need1 = 2 * len(c1_set) - 3
        need2 = 2 * len(c2_set) - 3
        # Valid 2-cut when either chord exists in both (e1==need1, e2==need2)
        # OR one side is rigid (determines virtual chord) and the other needs +1 virtual chord!
        if has_chord and e1 == need1 and e2 == need2:
            return (a, b), sorted(c1_set), sorted(c2_set)
        if not has_chord and ((e1 == need1 and e2 == need2 - 1) or (e2 == need2 and e1 == need1 - 1)):
            if e1 == need1:
                return (a, b), sorted(c1_set), sorted(c2_set)
            return (a, b), sorted(c2_set), sorted(c1_set)
    return None


def _solve_local_cluster_2d(
    verts: list[int],
    edges: list[tuple[int, int, Fraction]],
    orientations: list[tuple[int, int, int]],
    max_deg: int,
    stats_acc: dict[str, Any],
) -> list[tuple[sv2.AlgField, dict[int, tuple[PolyQ, PolyQ]]]]:
    """Solve a single rigid 2D cluster in its canonical local frame via C11 DM."""
    vset = set(verts)
    sub_edges = [(u, v, d) for u, v, d in edges if u in vset and v in vset]
    sub_oris = [(a, b, c) for a, b, c in orientations if a in vset and b in vset and c in vset]

    if len(verts) == 2:
        # Trivial 2-vertex bar: place u=(0,0), v=(sqrt(d), 0)
        u, v, dsq = sub_edges[0]
        x = sv2.poly_var(0)
        sys_1 = sv2.PolySystem(1, [x**2 - dsq], [(x, sv2.INEQ_GT)], max_deg=max_deg)
        res = sv2.flint_solve_system(sys_1)
        stats_acc["cluster_sizes"].append(2)
        stats_acc["max_cluster_vars"] = max(stats_acc["max_cluster_vars"], 2)
        stats_acc["max_dm_block_vars"] = max(stats_acc["max_dm_block_vars"], 1)
        out: list[tuple[sv2.AlgField, dict[int, tuple[PolyQ, PolyQ]]]] = []
        for rt in res.roots:
            z0: PolyQ = ()
            out.append((rt.field, {u: (z0, z0), v: (_poly_trim(rt.coords[0]), z0)}))
        return out

    if not sub_edges:
        raise sv2.PositiveDimError("Underconstrained 2D cluster with no distance edges")
    # Pick a canonical local base edge (u0, v0) inside sub_edges maximizing shared triangle neighbors
    adj: dict[int, set[int]] = {v: set() for v in verts}
    for u, v, _ in sub_edges:
        adj[u].add(v)
        adj[v].add(u)
    base_edge = max(sub_edges, key=lambda e: (len(adj[e[0]] & adj[e[1]]), len(adj[e[0]]) + len(adj[e[1]])))
    u0, v0, _ = base_edge

    # Re-index cluster vertices 0..k-1 with u0 -> 0, v0 -> 1
    ordered = [u0, v0] + [v for v in verts if v not in (u0, v0)]
    g2l = {v: i for i, v in enumerate(ordered)}
    k = len(ordered)
    local_edges = [(g2l[u], g2l[v], d) for u, v, d in sub_edges]
    local_oris = [(g2l[a], g2l[b], g2l[c]) for a, b, c in sub_oris]

    # If the cluster has no internal orientation yet for the first triangle on (0, 1),
    # pick one canonical halfplane (reflection invariance handled during recombination!).
    common = sorted(adj[u0] & adj[v0])
    if common:
        w0 = g2l[common[0]]
        has_base_ori = any({a, b, c} == {0, 1, w0} for a, b, c in local_oris)
        if not has_base_ori:
            local_oris.append((0, 1, w0))

    sub_sketch = OwenSketch2D(
        n_vertices=k,
        edges=tuple(local_edges),
        orientations=tuple(local_oris),
        origin_v=0,
        xaxis_v=1,
        max_deg=max_deg,
    )
    res, dm_stats = sv2.flint_solve_system_dm(sub_sketch.to_sparse_system())
    stats_acc["cluster_sizes"].append(k)
    stats_acc["max_cluster_vars"] = max(stats_acc["max_cluster_vars"], 2 * k)
    stats_acc["max_dm_block_vars"] = max(stats_acc["max_dm_block_vars"], dm_stats.max_block_vars)
    stats_acc["n_nf_joins"][0] += dm_stats.n_nf_joins

    sols: list[tuple[sv2.AlgField, dict[int, tuple[PolyQ, PolyQ]]]] = []
    for rt in res.roots:
        pts: dict[int, tuple[PolyQ, PolyQ]] = {}
        for i, gv in enumerate(ordered):
            pts[gv] = (_poly_trim(rt.coords[2 * i]), _poly_trim(rt.coords[2 * i + 1]))
        sols.append((rt.field, pts))
    return sols


def _solve_owen_recursive(
    verts: list[int],
    edges: list[tuple[int, int, Fraction]],
    orientations: list[tuple[int, int, int]],
    max_deg: int,
    stats_acc: dict[str, Any],
) -> list[tuple[sv2.AlgField, dict[int, tuple[PolyQ, PolyQ]]]]:
    """Recursive Owen (1991) 2D rigid-cluster solver supporting 3-cluster triangles & 2-cuts."""
    vset = set(verts)
    sub_edges = [(u, v, d) for u, v, d in edges if u in vset and v in vset]
    sub_oris = [(a, b, c) for a, b, c in orientations if a in vset and b in vset and c in vset]

    # Small rigid clusters (<= 5 vertices, <= 10 vars) solve in a single fast C11 DM call
    if len(verts) <= 5:
        return _solve_local_cluster_2d(verts, sub_edges, sub_oris, max_deg, stats_acc)

    # 1. Try Owen 3-cluster triangle recombination (breaks coupled loops without direct chords!)
    tri_split = _find_owen_3cluster_triangle(verts, sub_edges)
    if tri_split is not None:
        (a, b, c), (c_ab, c_bc, c_ca) = tri_split
        stats_acc["strategies"].add("owen_3cluster_triangle")
        sols_ab = _solve_owen_recursive(c_ab, sub_edges, sub_oris, max_deg, stats_acc)
        sols_bc = _solve_owen_recursive(c_bc, sub_edges, sub_oris, max_deg, stats_acc)
        sols_ca = _solve_owen_recursive(c_ca, sub_edges, sub_oris, max_deg, stats_acc)

        combined: list[tuple[sv2.AlgField, dict[int, tuple[PolyQ, PolyQ]]]] = []
        for f_ab, pts_ab in sols_ab:
            for f_bc, pts_bc in sols_bc:
                f12, e_ab, e_bc = _join_fields_and_embed(
                    f_ab, pts_ab, f_bc, pts_bc, stats_acc["n_nf_joins"]
                )
                for f_ca, pts_ca in sols_ca:
                    jf, e_12, e_ca = _join_fields_and_embed(
                        f12,
                        {("ab", k): v for k, v in e_ab.items()}
                        | {("bc", k): v for k, v in e_bc.items()},
                        f_ca,
                        pts_ca,
                        stats_acc["n_nf_joins"],
                    )
                    jmod = _field_mod_poly(jf)
                    p_ab = {k: v for (tag, k), v in e_12.items() if tag == "ab"}
                    p_bc = {k: v for (tag, k), v in e_12.items() if tag == "bc"}
                    p_ca = e_ca

                    d_ab = _dist_sq_2d_nf(p_ab[a], p_ab[b], jmod)
                    d_bc = _dist_sq_2d_nf(p_bc[b], p_bc[c], jmod)
                    d_ca = _dist_sq_2d_nf(p_ca[c], p_ca[a], jmod)

                    # Place macro-triangle (A, B, C) in canonical frame:
                    # A = (0, 0), B = (L_ab, 0), C = (xc, yc) where
                    #   xc = (d_ab + d_ca - d_bc) / (2 * L_ab)
                    #   yc^2 = d_ca - xc^2 > 0
                    # Solve via 3-var DM system if distances are rational, or 2-var over jf!
                    r_ab = _nf_is_rat(d_ab, jmod)
                    r_bc = _nf_is_rat(d_bc, jmod)
                    r_ca = _nf_is_rat(d_ca, jmod)
                    if r_ab is not None and r_bc is not None and r_ca is not None:
                        xb_v, xc_v, yc_v = sv2.poly_var(0), sv2.poly_var(1), sv2.poly_var(2)
                        tri_sys = sv2.PolySystem(
                            nvars=3,
                            eqs=[
                                xb_v**2 - r_ab,
                                xc_v**2 + yc_v**2 - r_ca,
                                (xc_v - xb_v) ** 2 + yc_v**2 - r_bc,
                            ],
                            ineqs=[(xb_v, sv2.INEQ_GT), (yc_v, sv2.INEQ_GT)],
                            max_deg=max_deg,
                        )
                        tri_res, tri_dm = sv2.flint_solve_system_dm(tri_sys)
                        stats_acc["max_dm_block_vars"] = max(
                            stats_acc["max_dm_block_vars"], tri_dm.max_block_vars
                        )
                        macro_cands = [
                            (
                                rt.field,
                                {
                                    "A": ((), ()),
                                    "B": (_poly_trim(rt.coords[0]), ()),
                                    "C": (_poly_trim(rt.coords[1]), _poly_trim(rt.coords[2])),
                                },
                            )
                            for rt in tri_res.roots
                        ]
                    else:
                        # General algebraic hinge lengths: adjoin M_jf(z) = 0 as var 3!
                        xb_v, xc_v, yc_v, zv = (
                            sv2.poly_var(0),
                            sv2.poly_var(1),
                            sv2.poly_var(2),
                            sv2.poly_var(3),
                        )

                        def _p2e(pq_poly: PolyQ) -> sv2.PolyExpr:
                            acc_e = sv2.poly_const(0)
                            for deg_i, cf in enumerate(pq_poly):
                                if cf != 0:
                                    acc_e = acc_e + cf * (zv**deg_i)
                            return acc_e

                        mz_e = _p2e(jmod)
                        tri_sys = sv2.PolySystem(
                            nvars=4,
                            eqs=[
                                xb_v**2 - _p2e(d_ab),
                                xc_v**2 + yc_v**2 - _p2e(d_ca),
                                (xc_v - xb_v) ** 2 + yc_v**2 - _p2e(d_bc),
                                mz_e,
                            ],
                            ineqs=[
                                (xb_v, sv2.INEQ_GT),
                                (yc_v, sv2.INEQ_GT),
                                (zv - jf.theta_lo, sv2.INEQ_GT),
                                (jf.theta_hi - zv, sv2.INEQ_GT),
                            ],
                            max_deg=max_deg,
                        )
                        tri_res, tri_dm = sv2.flint_solve_system_dm(tri_sys)
                        stats_acc["max_dm_block_vars"] = max(
                            stats_acc["max_dm_block_vars"], tri_dm.max_block_vars
                        )
                        macro_cands = [
                            (
                                rt.field,
                                {
                                    "A": ((), ()),
                                    "B": (_poly_trim(rt.coords[0]), ()),
                                    "C": (_poly_trim(rt.coords[1]), _poly_trim(rt.coords[2])),
                                },
                            )
                            for rt in tri_res.roots
                        ]

                    for mf, mpts in macro_cands:
                        ff, e_all, e_m = _join_fields_and_embed(
                            jf,
                            {("ab", k): v for k, v in p_ab.items()}
                            | {("bc", k): v for k, v in p_bc.items()}
                            | {("ca", k): v for k, v in p_ca.items()},
                            mf,
                            mpts,
                            stats_acc["n_nf_joins"],
                        )
                        fmod = _field_mod_poly(ff)
                        loc_ab = {k: v for (tag, k), v in e_all.items() if tag == "ab"}
                        loc_bc = {k: v for (tag, k), v in e_all.items() if tag == "bc"}
                        loc_ca = {k: v for (tag, k), v in e_all.items() if tag == "ca"}
                        pos_a, pos_b, pos_c = e_m["A"], e_m["B"], e_m["C"]

                        # Check macro-triangle reflection (pos_c vs reflected -pos_c_y)
                        c_branches = [pos_c, (pos_c[0], _poly_neg(pos_c[1]))]
                        for pc in c_branches:
                            # Test all 2^3 rigid-cluster hinge reflection bits sigma_ab, sigma_bc, sigma_ca
                            # Pruning per cluster immediately using cluster-local orientation constraints!
                            valid_ab: list[dict[int, tuple[PolyQ, PolyQ]]] = []
                            for s_ab in (1, -1):
                                pl = _owen_place_cluster_2d(ff, pos_a, pos_b, loc_ab[a], loc_ab[b], loc_ab, s_ab)
                                if all(
                                    _nf_sgn(_orient2d_nf(pl[oa], pl[ob], pl[oc], fmod), ff) > 0
                                    for oa, ob, oc in sub_oris
                                    if oa in pl and ob in pl and oc in pl
                                ):
                                    valid_ab.append(pl)

                            valid_bc: list[dict[int, tuple[PolyQ, PolyQ]]] = []
                            for s_bc in (1, -1):
                                pl = _owen_place_cluster_2d(ff, pos_b, pc, loc_bc[b], loc_bc[c], loc_bc, s_bc)
                                if all(
                                    _nf_sgn(_orient2d_nf(pl[oa], pl[ob], pl[oc], fmod), ff) > 0
                                    for oa, ob, oc in sub_oris
                                    if oa in pl and ob in pl and oc in pl
                                ):
                                    valid_bc.append(pl)

                            valid_ca: list[dict[int, tuple[PolyQ, PolyQ]]] = []
                            for s_ca in (1, -1):
                                pl = _owen_place_cluster_2d(ff, pc, pos_a, loc_ca[c], loc_ca[a], loc_ca, s_ca)
                                if all(
                                    _nf_sgn(_orient2d_nf(pl[oa], pl[ob], pl[oc], fmod), ff) > 0
                                    for oa, ob, oc in sub_oris
                                    if oa in pl and ob in pl and oc in pl
                                ):
                                    valid_ca.append(pl)

                            for pab in valid_ab:
                                for pbc in valid_bc:
                                    for pca in valid_ca:
                                        merged = dict(pab)
                                        merged.update(pbc)
                                        merged.update(pca)
                                        if all(
                                            _nf_sgn(
                                                _orient2d_nf(merged[oa], merged[ob], merged[oc], fmod),
                                                ff,
                                            )
                                            > 0
                                            for oa, ob, oc in sub_oris
                                        ):
                                            combined.append((ff, merged))
        return combined

    # 2. Try Owen 2-vertex hinge cut `{a, b}`
    cut2 = _find_owen_2cut(verts, sub_edges)
    if cut2 is not None:
        (a, b), c1, c2 = cut2
        stats_acc["strategies"].add("owen_2cut_hinge")
        sols1 = _solve_owen_recursive(c1, sub_edges, sub_oris, max_deg, stats_acc)
        has_chord = any((u == a and v == b) or (u == b and v == a) for u, v, _ in sub_edges)
        combined = []
        for f1, pts1 in sols1:
            mod1 = _field_mod_poly(f1)
            c2_edges = list(sub_edges)
            if not has_chord:
                d_ab = _dist_sq_2d_nf(pts1[a], pts1[b], mod1)
                r_ab = _nf_is_rat(d_ab, mod1)
                if r_ab is None:
                    # Virtual chord is irrational -> fallback to direct C11 DM on this cluster
                    return _solve_local_cluster_2d(verts, sub_edges, sub_oris, max_deg, stats_acc)
                c2_edges.append((a, b, r_ab))
            sols2 = _solve_owen_recursive(c2, c2_edges, sub_oris, max_deg, stats_acc)
            for f2, pts2 in sols2:
                jf, e1, e2 = _join_fields_and_embed(f1, pts1, f2, pts2, stats_acc["n_nf_joins"])
                jmod = _field_mod_poly(jf)
                for sigma in (1, -1):
                    placed2 = _owen_place_cluster_2d(jf, e1[a], e1[b], e2[a], e2[b], e2, sigma)
                    merged = dict(e1)
                    merged.update(placed2)
                    if all(
                        _nf_sgn(_orient2d_nf(merged[oa], merged[ob], merged[oc], jmod), jf) > 0
                        for oa, ob, oc in sub_oris
                    ):
                        combined.append((jf, merged))
        return combined

    # 3. Base rigid cluster: solve via C11 Dulmage-Mendelsohn!
    return _solve_local_cluster_2d(verts, sub_edges, sub_oris, max_deg, stats_acc)


def solve_owen_2d(sketch: OwenSketch2D) -> tuple[sv2.SolveResult, OwenStats]:
    """Solve a 2D distance-and-orientation rigid sketch via Owen (1991) rigid-cluster
    decomposition + C11 DM + exact rational hinge recombination, and fail-closed
    certify EVERY root against the original undecomposed `SparsePolySystem` via
    independent C11 `flint_solve_check_rur_cert_sparse`."""
    stats_acc: dict[str, Any] = {
        "strategies": set(),
        "cluster_sizes": [],
        "max_cluster_vars": 0,
        "max_dm_block_vars": 0,
        "n_nf_joins": [0],
    }
    if len(sketch.edges) < max(1, 2 * sketch.n_vertices - 3):
        raise sv2.PositiveDimError(
            f"Underconstrained 2D OwenSketch2D: {len(sketch.edges)} edges < {2 * sketch.n_vertices - 3} required"
        )
    if sketch.origin_v == sketch.xaxis_v:
        raise sv2.PositiveDimError("Degenerate grounding: origin_v == xaxis_v")
    verts = list(range(sketch.n_vertices))
    raw_sols = _solve_owen_recursive(
        verts, list(sketch.edges), list(sketch.orientations), sketch.max_deg, stats_acc
    )

    full_sys = sketch.to_sparse_system()
    certified_roots: list[sv2.SolveRoot] = []
    seen_keys: set[tuple[Any, ...]] = set()

    for field, pts in raw_sols:
        mod = _field_mod_poly(field)
        # Align solution rigidly onto global grounding frame:
        #   origin_v -> (0, 0), xaxis_v -> (L_ox, 0) with L_ox > 0!
        p_o = pts[sketch.origin_v]
        p_x = pts[sketch.xaxis_v]
        d_ox = _dist_sq_2d_nf(p_o, p_x, mod)
        r_ox = _nf_is_rat(d_ox, mod)
        if r_ox is not None:
            if r_ox <= 0:
                raise sv2.PositiveDimError(
                    "Collapsed grounding: origin_v and xaxis_v coincide (distance squared == 0)"
                )
            xv = sv2.poly_var(0)
            l_res = sv2.flint_solve_system(
                sv2.PolySystem(1, [xv**2 - r_ox], [(xv, sv2.INEQ_GT)], max_deg=sketch.max_deg)
            )
            if not l_res.roots:
                raise sv2.PositiveDimError("Grounding distance equation has no positive real root")
            l_field, e_pts, e_l = _join_fields_and_embed(
                field,
                pts,
                l_res.roots[0].field,
                {"L": (_poly_trim(l_res.roots[0].coords[0]),)},
                stats_acc["n_nf_joins"],
            )
            l_mod = _field_mod_poly(l_field)
            target_a = ((), ())
            target_b = (e_l["L"][0], ())
        else:
            # Non-rational grounding length: align directly if already aligned
            l_field, e_pts, l_mod = field, pts, mod
            target_a = ((), ())
            target_b = e_pts[sketch.xaxis_v]

        # Test direct (+1) and reflected (-1) global grounding orientation
        for gsig in (1, -1):
            aligned = _owen_place_cluster_2d(
                l_field,
                target_a,
                target_b,
                e_pts[sketch.origin_v],
                e_pts[sketch.xaxis_v],
                e_pts,
                gsig,
            )
            if not all(
                _nf_sgn(_orient2d_nf(aligned[oa], aligned[ob], aligned[oc], l_mod), l_field) > 0
                for oa, ob, oc in sketch.orientations
            ):
                continue
            coords_rows: list[tuple[Fraction, ...]] = []
            approx_vals: list[float] = []
            for v in range(sketch.n_vertices):
                px, py = aligned[v]
                px_pad = _poly_pad(_poly_rem(px, l_mod), l_field.deg)
                py_pad = _poly_pad(_poly_rem(py, l_mod), l_field.deg)
                coords_rows.append(px_pad)
                coords_rows.append(py_pad)
                approx_vals.append(_poly_eval_float(px_pad, l_field.theta_approx))
                approx_vals.append(_poly_eval_float(py_pad, l_field.theta_approx))

            cand = sv2.SolveRoot(
                field=l_field,
                coords=tuple(coords_rows),
                approx_vals=tuple(approx_vals),
                rur_certified=False,
            )
            # Mandatory independent C11 sparse RUR verification against ORIGINAL system!
            if not sv2.flint_solve_check_rur_cert_sparse(full_sys, cand):
                raise RuntimeError("Owen recombined root failed independent C11 sparse RUR cert!")
            cert_root = sv2.SolveRoot(
                field=l_field,
                coords=tuple(coords_rows),
                approx_vals=tuple(approx_vals),
                rur_certified=True,
            )
            dedup_key = (l_field.minpoly, l_field.theta_lo, l_field.theta_hi, cert_root.coords)
            if dedup_key not in seen_keys:
                seen_keys.add(dedup_key)
                certified_roots.append(cert_root)

    strat = "+".join(sorted(stats_acc["strategies"])) or "dm_base"
    owen_stats = OwenStats(
        n_vertices=sketch.n_vertices,
        n_vars=2 * sketch.n_vertices,
        n_edges=len(sketch.edges),
        decomp_strategy=strat,
        n_clusters=len(stats_acc["cluster_sizes"]),
        cluster_sizes=tuple(stats_acc["cluster_sizes"]),
        max_cluster_vars=stats_acc["max_cluster_vars"],
        max_dm_block_vars=stats_acc["max_dm_block_vars"],
        n_nf_joins=stats_acc["n_nf_joins"][0],
        rur_certified=all(r.rur_certified for r in certified_roots) and len(certified_roots) > 0,
    )
    res = sv2.SolveResult(
        roots=certified_roots,
        is_zero_dim=True,
        quotient_dim=max(1, len(certified_roots)),
        status=sv2.FLINT_SOLVE_OK,
    )
    return res, owen_stats


# ============================================================================
# 3. Sitharam (2001) 3D Frontier Rigid-Cluster Decomposition Solver
# ============================================================================


@dataclass(frozen=True)
class SitharamStats:
    """Telemetry from Sitharam 3D frontier rigid-cluster decomposition."""

    n_vertices: int
    n_vars: int
    n_edges: int
    n_clusters: int
    cluster_sizes: tuple[int, ...]
    max_cluster_vars: int
    max_dm_block_vars: int
    n_nf_joins: int
    rur_certified: bool

    def to_dict(self) -> dict[str, Any]:
        return {
            "n_vertices": self.n_vertices,
            "n_vars": self.n_vars,
            "n_edges": self.n_edges,
            "n_clusters": self.n_clusters,
            "cluster_sizes": list(self.cluster_sizes),
            "max_cluster_vars": self.max_cluster_vars,
            "max_dm_block_vars": self.max_dm_block_vars,
            "n_nf_joins": self.n_nf_joins,
            "rur_certified": self.rur_certified,
        }


@dataclass(frozen=True)
class SitharamSketch3D:
    """Exact 3D distance-and-orientation rigid constraint graph `G = (V, E)`.

    Variables: `(x_0, y_0, z_0, ..., x_{n-1}, y_{n-1}, z_{n-1})` (`3 * n` vars).
    Grounding fixes:
      - `v0 = (0, 0, 0)`
      - `y_{v1} = z_{v1} = 0`, `x_{v1} > 0`
      - `z_{v2} = 0`, `y_{v2} > 0`
    """

    n_vertices: int
    edges: tuple[tuple[int, int, Fraction], ...]
    orientations: tuple[tuple[int, int, int, int], ...]  # (a, b, c, d): orient3d(a,b,c,d) > 0
    ground_tri: tuple[int, int, int] = (0, 1, 2)
    max_deg: int = 0

    def __post_init__(self) -> None:
        if self.n_vertices < 3:
            raise ValueError("SitharamSketch3D requires at least 3 vertices")
        norm_edges: list[tuple[int, int, Fraction]] = []
        seen: set[tuple[int, int]] = set()
        for u, v, dsq in self.edges:
            if u == v or min(u, v) < 0 or max(u, v) >= self.n_vertices:
                raise ValueError(f"Invalid 3D edge ({u}, {v})")
            key = (u, v) if u < v else (v, u)
            if key in seen:
                continue
            seen.add(key)
            f_dsq = pq.as_rat(dsq)
            if f_dsq <= 0:
                raise ValueError(f"3D edge ({u}, {v}) must have positive d^2, got {f_dsq}")
            norm_edges.append((key[0], key[1], f_dsq))
        object.__setattr__(self, "edges", tuple(norm_edges))

    def to_sparse_system(self) -> sv2.SparsePolySystem:
        nvars = 3 * self.n_vertices
        v0, v1, v2 = self.ground_tri
        eqs: list[sv2.PolyExpr] = [
            sv2.poly_var(3 * v0),
            sv2.poly_var(3 * v0 + 1),
            sv2.poly_var(3 * v0 + 2),
            sv2.poly_var(3 * v1 + 1),
            sv2.poly_var(3 * v1 + 2),
            sv2.poly_var(3 * v2 + 2),
        ]
        for u, v, dsq in self.edges:
            xu, yu, zu = sv2.poly_var(3 * u), sv2.poly_var(3 * u + 1), sv2.poly_var(3 * u + 2)
            xv, yv, zv = sv2.poly_var(3 * v), sv2.poly_var(3 * v + 1), sv2.poly_var(3 * v + 2)
            eqs.append(sv2.dist_sq_3d(xu, yu, zu, xv, yv, zv) - dsq)
        ineqs: list[tuple[sv2.PolyExpr, int]] = [
            (sv2.poly_var(3 * v1), sv2.INEQ_GT),
            (sv2.poly_var(3 * v2 + 1), sv2.INEQ_GT),
        ]
        for a, b, c, d in self.orientations:
            ax, ay, az = sv2.poly_var(3 * a), sv2.poly_var(3 * a + 1), sv2.poly_var(3 * a + 2)
            bx, by, bz = sv2.poly_var(3 * b), sv2.poly_var(3 * b + 1), sv2.poly_var(3 * b + 2)
            cx, cy, cz = sv2.poly_var(3 * c), sv2.poly_var(3 * c + 1), sv2.poly_var(3 * c + 2)
            dx, dy, dz = sv2.poly_var(3 * d), sv2.poly_var(3 * d + 1), sv2.poly_var(3 * d + 2)
            ux, uy, uz = bx - ax, by - ay, bz - az
            vx, vy, vz = cx - ax, cy - ay, cz - az
            wx, wy, wz = dx - ax, dy - ay, dz - az
            det = (
                ux * (vy * wz - vz * wy)
                - uy * (vx * wz - vz * wx)
                + uz * (vx * wy - vy * wx)
            )
            ineqs.append((det, sv2.INEQ_GT))
        return sv2.SparsePolySystem(nvars=nvars, eqs=eqs, ineqs=ineqs, max_deg=self.max_deg)


Pt3Q = tuple[PolyQ, PolyQ, PolyQ]


def _v3_sub(a: Pt3Q, b: Pt3Q, mod: PolyQ) -> Pt3Q:
    return (_nf_sub(a[0], b[0], mod), _nf_sub(a[1], b[1], mod), _nf_sub(a[2], b[2], mod))


def _v3_add(a: Pt3Q, b: Pt3Q, mod: PolyQ) -> Pt3Q:
    return (_nf_add(a[0], b[0], mod), _nf_add(a[1], b[1], mod), _nf_add(a[2], b[2], mod))


def _v3_dot(a: Pt3Q, b: Pt3Q, mod: PolyQ) -> PolyQ:
    return _nf_add(
        _nf_add(_nf_mul(a[0], b[0], mod), _nf_mul(a[1], b[1], mod), mod),
        _nf_mul(a[2], b[2], mod),
        mod,
    )


def _v3_cross(a: Pt3Q, b: Pt3Q, mod: PolyQ) -> Pt3Q:
    return (
        _nf_sub(_nf_mul(a[1], b[2], mod), _nf_mul(a[2], b[1], mod), mod),
        _nf_sub(_nf_mul(a[2], b[0], mod), _nf_mul(a[0], b[2], mod), mod),
        _nf_sub(_nf_mul(a[0], b[1], mod), _nf_mul(a[1], b[0], mod), mod),
    )


def _v3_scale(s: PolyQ, a: Pt3Q, mod: PolyQ) -> Pt3Q:
    return (_nf_mul(s, a[0], mod), _nf_mul(s, a[1], mod), _nf_mul(s, a[2], mod))


def _orient3d_nf(a: Pt3Q, b: Pt3Q, c: Pt3Q, d: Pt3Q, mod: PolyQ) -> PolyQ:
    u = _v3_sub(b, a, mod)
    v = _v3_sub(c, a, mod)
    w = _v3_sub(d, a, mod)
    return _v3_dot(_v3_cross(u, v, mod), w, mod)


def _sitharam_place_cluster_3d(
    field: sv2.AlgField,
    ta: Pt3Q,
    tb: Pt3Q,
    tc: Pt3Q,
    la: Pt3Q,
    lb: Pt3Q,
    lc: Pt3Q,
    local_pts: dict[int, Pt3Q],
    sigma: int,
) -> dict[int, Pt3Q]:
    """Exact rational 3D Sitharam hinge-triangle rigid recombination (`sigma in {+1, -1}`):

        T_sigma^{3D}(q') = A + alpha(q') * u + beta(q') * v + sigma * gamma(q') * n

    where `u = B - A`, `v = C - A`, `n = u x v`, and `||n'||^2 = ||n||^2 > 0`.
    Purely rational in `Q(theta)` (ZERO square roots!).
    """
    mod = _field_mod_poly(field)
    u = _v3_sub(tb, ta, mod)
    v = _v3_sub(tc, ta, mod)
    n = _v3_cross(u, v, mod)
    up = _v3_sub(lb, la, mod)
    vp = _v3_sub(lc, la, mod)
    np_ = _v3_cross(up, vp, mod)

    uu = _v3_dot(up, up, mod)
    uv = _v3_dot(up, vp, mod)
    vv = _v3_dot(vp, vp, mod)
    det = _v3_dot(np_, np_, mod)
    inv_det = _nf_inv(det, field)
    sig_p: PolyQ = (Fraction(sigma),)

    placed: dict[int, Pt3Q] = {}
    for vid, q in local_pts.items():
        wp = _v3_sub(q, la, mod)
        wu = _v3_dot(wp, up, mod)
        wv = _v3_dot(wp, vp, mod)
        wn = _v3_dot(wp, np_, mod)
        alpha = _nf_mul(_nf_sub(_nf_mul(vv, wu, mod), _nf_mul(uv, wv, mod), mod), inv_det, mod)
        beta = _nf_mul(_nf_sub(_nf_mul(uu, wv, mod), _nf_mul(uv, wu, mod), mod), inv_det, mod)
        gamma = _nf_mul(sig_p, _nf_mul(wn, inv_det, mod), mod)
        pt = _v3_add(
            ta,
            _v3_add(_v3_scale(alpha, u, mod), _v3_add(_v3_scale(beta, v, mod), _v3_scale(gamma, n, mod), mod), mod),
            mod,
        )
        placed[vid] = pt
    return placed


def _find_sitharam_3cut_triangle(
    verts: list[int],
    edges: list[tuple[int, int, Fraction]],
) -> tuple[tuple[int, int, int], list[int], list[int]] | None:
    """Detect a 3-vertex rigid hinge triangle `{a, b, c}` separating two rigid 3D clusters."""
    vset = set(verts)
    eset = {(min(u, v), max(u, v)) for u, v, _ in edges if u in vset and v in vset}
    adj: dict[int, set[int]] = {v: set() for v in verts}
    for u, v in eset:
        adj[u].add(v)
        adj[v].add(u)

    # Search triangles (a, b, c) present in G
    for a, b, c in combinations(sorted(verts, key=lambda x: (-len(adj[x]), x)), 3):
        if (min(a, b), max(a, b)) not in eset:
            continue
        if (min(b, c), max(b, c)) not in eset:
            continue
        if (min(a, c), max(a, c)) not in eset:
            continue
        hinge = {a, b, c}
        rem = [v for v in verts if v not in hinge]
        visited: set[int] = set()
        comps: list[set[int]] = []
        for s in rem:
            if s in visited:
                continue
            comp: set[int] = set()
            dq = deque([s])
            visited.add(s)
            while dq:
                cur = dq.popleft()
                comp.add(cur)
                for nb in adj[cur]:
                    if nb not in hinge and nb not in visited:
                        visited.add(nb)
                        dq.append(nb)
            comps.append(comp)
        if len(comps) < 2:
            continue
        c1 = sorted(comps[0] | hinge)
        c2 = sorted(set().union(*comps[1:]) | hinge)
        s1, s2 = set(c1), set(c2)
        e1 = sum(1 for u, v in eset if u in s1 and v in s1)
        e2 = sum(1 for u, v in eset if u in s2 and v in s2)
        if e1 == 3 * len(c1) - 6 and e2 == 3 * len(c2) - 6:
            return (a, b, c), c1, c2
    return None


def _solve_sitharam_local_3d(
    verts: list[int],
    edges: list[tuple[int, int, Fraction]],
    orientations: list[tuple[int, int, int, int]],
    ground_hint: tuple[int, int, int] | None,
    max_deg: int,
    stats_acc: dict[str, Any],
) -> list[tuple[sv2.AlgField, dict[int, Pt3Q]]]:
    vset = set(verts)
    sub_edges = [(u, v, d) for u, v, d in edges if u in vset and v in vset]
    sub_oris = [
        (a, b, c, d)
        for a, b, c, d in orientations
        if a in vset and b in vset and c in vset and d in vset
    ]
    eset = {(min(u, v), max(u, v)) for u, v, _ in sub_edges}
    if ground_hint is not None and all(g in vset for g in ground_hint):
        g0, g1, g2 = ground_hint
    else:
        # Pick any triangle inside sub_edges
        tri = None
        for a, b, c in combinations(verts, 3):
            if (min(a, b), max(a, b)) in eset and (min(b, c), max(b, c)) in eset and (min(a, c), max(a, c)) in eset:
                tri = (a, b, c)
                break
        if tri is None:
            raise ValueError("Sitharam 3D base cluster has no triangle to ground")
        g0, g1, g2 = tri

    ordered = [g0, g1, g2] + [v for v in verts if v not in (g0, g1, g2)]
    g2l = {v: i for i, v in enumerate(ordered)}
    k = len(ordered)
    sub_sketch = SitharamSketch3D(
        n_vertices=k,
        edges=tuple((g2l[u], g2l[v], d) for u, v, d in sub_edges),
        orientations=tuple((g2l[a], g2l[b], g2l[c], g2l[d]) for a, b, c, d in sub_oris),
        ground_tri=(0, 1, 2),
        max_deg=max_deg,
    )
    res, dm_stats = sv2.flint_solve_system_dm(sub_sketch.to_sparse_system())
    stats_acc["cluster_sizes"].append(k)
    stats_acc["max_cluster_vars"] = max(stats_acc["max_cluster_vars"], 3 * k)
    stats_acc["max_dm_block_vars"] = max(stats_acc["max_dm_block_vars"], dm_stats.max_block_vars)
    stats_acc["n_nf_joins"][0] += dm_stats.n_nf_joins

    sols: list[tuple[sv2.AlgField, dict[int, Pt3Q]]] = []
    for rt in res.roots:
        pts: dict[int, Pt3Q] = {}
        for i, gv in enumerate(ordered):
            pts[gv] = (
                _poly_trim(rt.coords[3 * i]),
                _poly_trim(rt.coords[3 * i + 1]),
                _poly_trim(rt.coords[3 * i + 2]),
            )
        sols.append((rt.field, pts))
    return sols


def _solve_sitharam_recursive(
    verts: list[int],
    edges: list[tuple[int, int, Fraction]],
    orientations: list[tuple[int, int, int, int]],
    ground_hint: tuple[int, int, int] | None,
    max_deg: int,
    stats_acc: dict[str, Any],
) -> list[tuple[sv2.AlgField, dict[int, Pt3Q]]]:
    vset = set(verts)
    sub_edges = [(u, v, d) for u, v, d in edges if u in vset and v in vset]
    sub_oris = [
        (a, b, c, d)
        for a, b, c, d in orientations
        if a in vset and b in vset and c in vset and d in vset
    ]
    cut3 = _find_sitharam_3cut_triangle(verts, sub_edges)
    if cut3 is not None:
        (a, b, c), c1, c2 = cut3
        # Keep ground_hint in c1 if possible
        if ground_hint is not None and all(g in set(c2) for g in ground_hint) and not all(
            g in set(c1) for g in ground_hint
        ):
            c1, c2 = c2, c1
        sols1 = _solve_sitharam_recursive(c1, sub_edges, sub_oris, ground_hint, max_deg, stats_acc)
        sols2 = _solve_sitharam_recursive(c2, sub_edges, sub_oris, (a, b, c), max_deg, stats_acc)
        combined: list[tuple[sv2.AlgField, dict[int, Pt3Q]]] = []
        for f1, pts1 in sols1:
            for f2, pts2 in sols2:
                jf, e1, e2 = _join_fields_and_embed(f1, pts1, f2, pts2, stats_acc["n_nf_joins"])
                jmod = _field_mod_poly(jf)
                for sigma in (1, -1):
                    placed2 = _sitharam_place_cluster_3d(
                        jf, e1[a], e1[b], e1[c], e2[a], e2[b], e2[c], e2, sigma
                    )
                    merged = dict(e1)
                    merged.update(placed2)
                    if all(
                        _nf_sgn(
                            _orient3d_nf(merged[oa], merged[ob], merged[oc], merged[od], jmod), jf
                        )
                        > 0
                        for oa, ob, oc, od in sub_oris
                    ):
                        combined.append((jf, merged))
        return combined
    return _solve_sitharam_local_3d(verts, sub_edges, sub_oris, ground_hint, max_deg, stats_acc)


def solve_sitharam_3d(sketch: SitharamSketch3D) -> tuple[sv2.SolveResult, SitharamStats]:
    """Solve a 3D rigid distance-and-orientation constraint graph via Sitharam frontier
    3-vertex hinge-triangle cluster decomposition + C11 DM + exact rational 3D recombination,
    certifying EVERY returned root via independent C11 `flint_solve_check_rur_cert_sparse`."""
    stats_acc: dict[str, Any] = {
        "cluster_sizes": [],
        "max_cluster_vars": 0,
        "max_dm_block_vars": 0,
        "n_nf_joins": [0],
    }
    if len(sketch.edges) < max(1, 3 * sketch.n_vertices - 6):
        raise sv2.PositiveDimError(
            f"Underconstrained 3D SitharamSketch3D: {len(sketch.edges)} edges < {3 * sketch.n_vertices - 6} required"
        )
    raw_sols = _solve_sitharam_recursive(
        list(range(sketch.n_vertices)),
        list(sketch.edges),
        list(sketch.orientations),
        sketch.ground_tri,
        sketch.max_deg,
        stats_acc,
    )
    full_sys = sketch.to_sparse_system()
    certified_roots: list[sv2.SolveRoot] = []
    seen_keys: set[tuple[Any, ...]] = set()
    for field, pts in raw_sols:
        mod = _field_mod_poly(field)
        coords_rows: list[tuple[Fraction, ...]] = []
        approx_vals: list[float] = []
        for v in range(sketch.n_vertices):
            for c_poly in pts[v]:
                cp = _poly_pad(_poly_rem(c_poly, mod), field.deg)
                coords_rows.append(cp)
                approx_vals.append(_poly_eval_float(cp, field.theta_approx))
        cand = sv2.SolveRoot(
            field=field,
            coords=tuple(coords_rows),
            approx_vals=tuple(approx_vals),
            rur_certified=False,
        )
        if not sv2.flint_solve_check_rur_cert_sparse(full_sys, cand):
            raise RuntimeError("Sitharam 3D recombined root failed independent C11 sparse RUR cert!")
        cert_root = sv2.SolveRoot(
            field=field,
            coords=tuple(coords_rows),
            approx_vals=tuple(approx_vals),
            rur_certified=True,
        )
        dedup_key = (field.minpoly, field.theta_lo, field.theta_hi, cert_root.coords)
        if dedup_key not in seen_keys:
            seen_keys.add(dedup_key)
            certified_roots.append(cert_root)

    s_stats = SitharamStats(
        n_vertices=sketch.n_vertices,
        n_vars=3 * sketch.n_vertices,
        n_edges=len(sketch.edges),
        n_clusters=len(stats_acc["cluster_sizes"]),
        cluster_sizes=tuple(stats_acc["cluster_sizes"]),
        max_cluster_vars=stats_acc["max_cluster_vars"],
        max_dm_block_vars=stats_acc["max_dm_block_vars"],
        n_nf_joins=stats_acc["n_nf_joins"][0],
        rur_certified=all(r.rur_certified for r in certified_roots) and len(certified_roots) > 0,
    )
    res = sv2.SolveResult(
        roots=certified_roots,
        is_zero_dim=True,
        quotient_dim=max(1, len(certified_roots)),
        status=sv2.FLINT_SOLVE_OK,
    )
    return res, s_stats


# ============================================================================
# 4. Canonical Flagship 24-Variable Owen 2D & Sitharam 3D Truss Models
# ============================================================================


def build_owen_delta_truss_24var() -> OwenSketch2D:
    """Flagship 24-variable / 12-point 2D Owen 3-cluster delta-truss in `Q(sqrt(2), sqrt(3))`.

    Topology (NO direct chord edges AB, BC, CA — breaks BOTH monolithic `nvars<=16` AND pure DM!):
      * 3 shared hinge corners: `A=0 (0,0)`, `B=1 (40,0)`, `C=2 (20, 20*sqrt(3))`
      * Cluster C_AB (`{0, 1, 3, 4, 5}`, 7 edges, `Q(sqrt(2))` outward truss rib):
          `p1=3 (20,0)`, `p2=4 (10, -10*sqrt(2))`, `p3=5 (30, -10*sqrt(2))`
      * Cluster C_BC (`{1, 2, 6, 7, 8}`, 7 edges, `Q(sqrt(3))` outward equilateral rib):
          `q1=6`, `q2=7`, `q3=8`
      * Cluster C_CA (`{2, 0, 9, 10, 11}`, 7 edges, `Q(sqrt(2))` rotated by -120 deg -> `Q(sqrt(2), sqrt(3))`!):
          `r1=9`, `r2=10`, `r3=11`
    Total: 12 points (`24` variables), 21 distance edges + 3 grounding eqs = 24 equations!
    """
    edges: list[tuple[int, int, int]] = [
        # Cluster C_AB: {0=A, 1=B, 3=p1, 4=p2, 5=p3} (7 edges, no edge (0,1))
        (0, 3, 400), (0, 4, 300), (3, 4, 300),
        (3, 5, 300), (4, 5, 400), (3, 1, 400), (5, 1, 300),
        # Cluster C_BC: {1=B, 2=C, 6=q1, 7=q2, 8=q3} (7 edges, no edge (1,2))
        (1, 6, 400), (1, 7, 400), (6, 7, 400),
        (6, 8, 400), (7, 8, 400), (6, 2, 400), (8, 2, 400),
        # Cluster C_CA: {2=C, 0=A, 9=r1, 10=r2, 11=r3} (7 edges, no edge (2,0))
        (2, 9, 400), (2, 10, 300), (9, 10, 300),
        (9, 11, 300), (10, 11, 400), (9, 0, 400), (11, 0, 300),
    ]
    # Outward rib orientations so the outer 9-gon (0, 4, 5, 1, 7, 8, 2, 10, 11) is strictly convex/simple!
    orientations: list[tuple[int, int, int]] = [
        # Macro triangle CCW: orient(A, B, C) > 0
        (0, 1, 2),
        # C_AB outward (-y side of A->B): CCW fan around midpoint p1=3: A->p2->p3->B
        (3, 0, 4), (3, 4, 5), (3, 5, 1),
        # C_BC outward (right side of B->C): CCW fan around midpoint q1=6: B->q2->q3->C
        (6, 1, 7), (6, 7, 8), (6, 8, 2),
        # C_CA outward (right side of C->A): CCW fan around midpoint r1=9: C->r2->r3->A
        (9, 2, 10), (9, 10, 11), (9, 11, 0),
    ]
    return OwenSketch2D(
        n_vertices=12,
        edges=tuple((u, v, Fraction(d)) for u, v, d in edges),
        orientations=tuple(orientations),
        origin_v=0,
        xaxis_v=1,
    )


def build_sitharam_space_truss_24var() -> SitharamSketch3D:
    """Flagship 24-variable / 8-point 3D Sitharam multi-tetrahedron space truss in `Q(sqrt(2), sqrt(3))`.

    Consists of 5 coupled rigid tetrahedra glued across 3-vertex non-collinear hinge triangles
    (`3*8 - 6 = 18` distance edges + 6 grounding eqs = 24 equations in 24 variables > 16):
      * Base triangle `0=(0,0,0)`, `1=(4,0,0)`, `2=(2, 2*sqrt(3), 0)` (equilateral side 4)
      * Vertex 3: regular tetrahedron apex on `(0, 1, 2)` with `d^2 = (16, 16, 16)`?
        Even cleaner in `Q(sqrt(2), sqrt(3))` (deg 4):
        - `0=(0,0,0)`, `1=(4,0,0)`, `2=(2, 2*sqrt(3), 0)`: `d(0,1)^2=16, d(0,2)^2=16, d(1,2)^2=16`
        - `3=(2, 2*sqrt(3)/3, 4*sqrt(2)/sqrt(3))` -> wait, `sqrt(2/3) = sqrt(6)/3` lives in `Q(sqrt(2), sqrt(3))`!
        Let's verify: `dist(3, 0)^2 = 4 + 4/3 + 32/3 = 16`, `dist(3, 1)^2 = 16`, `dist(3, 2)^2 = 16`! Exact!
      * Vertices 4, 5, 6, 7 attach as successive rigid tetrahedra on shared hinge triangles
        `(0, 1, 3)`, `(1, 2, 3)`, `(2, 0, 3)`, and `(0, 1, 4)`, ALL staying strictly in
        `Q(sqrt(2), sqrt(3))` (deg 4)!!
    """
    edges: list[tuple[int, int, int]] = [
        # Base triangle (0, 1, 2)
        (0, 1, 16), (0, 2, 16), (1, 2, 16),
        # Apex 3 on (0, 1, 2) -> regular tetrahedron, z3 > 0 (Q(sqrt(2), sqrt(3)), deg 4!)
        (0, 3, 16), (1, 3, 16), (2, 3, 16),
        # Vertex 4 on hinge triangle (0, 1, 3) (mirrored regular tet across face (0,1,3))
        (0, 4, 16), (1, 4, 16), (3, 4, 16),
        # Vertex 5 on hinge triangle (1, 2, 3)
        (1, 5, 16), (2, 5, 16), (3, 5, 16),
        # Vertex 6 on hinge triangle (2, 0, 3)
        (2, 6, 16), (0, 6, 16), (3, 6, 16),
        # Vertex 7 on hinge triangle (0, 1, 4)
        (0, 7, 16), (1, 7, 16), (4, 7, 16),
    ]
    orientations: list[tuple[int, int, int, int]] = [
        (0, 1, 2, 3),  # z3 > 0
        (0, 1, 3, 4),  # 4 outward across face (0,1,3) (opposite side from 2)
        (1, 2, 3, 5),  # 5 outward across face (1,2,3) (opposite side from 0)
        (2, 0, 3, 6),  # 6 outward across face (2,0,3) (opposite side from 1)
        (0, 1, 4, 7),  # 7 outward across face (0,1,4) (opposite side from 3)
    ]
    return SitharamSketch3D(
        n_vertices=8,
        edges=tuple((u, v, Fraction(d)) for u, v, d in edges),
        orientations=tuple(orientations),
        ground_tri=(0, 1, 2),
    )


def build_owen_delta_truss_solid(
    root: sv2.SolveRoot,
    *,
    plate_height: pq.NumberLike = 8,
    bore_radius: pq.NumberLike = 3,
    boss_height: pq.NumberLike = 5,
) -> pq.Solid:
    """Build the watertight exact `Q(sqrt(2), sqrt(3))` (deg 4) B-Rep CAD solid
    for the solved 24-variable / 12-point Owen delta-truss!

    Uses ALL 12 solved vertices:
      * Outer 9-gon contour: `(A=0, p2=4, p3=5, B=1, q2=7, q3=8, C=2, r2=10, r3=11)`
        extruded over `z in [0, plate_height]`
      * Raised inner triangular stiffening boss anchored to corners `(A, B, C)`
        over `z in [plate_height/2, plate_height + boss_height]`
      * 3 exact mid-chord through-bolt bores centered at `p1=3, q1=6, r1=9`
    """
    if len(root.coords) != 24:
        raise ValueError(f"Expected 24-var root for 12-point delta truss, got {len(root.coords)}")
    with sv2.AlgPool() as pool:
        scalars = pool.import_root(root)
        pts = [(scalars[2 * i], scalars[2 * i + 1]) for i in range(12)]
        outer_idx = [0, 4, 5, 1, 7, 8, 2, 10, 11]
        outer_pts = [pts[i] for i in outer_idx]
        plate = pool.make_extrude_poly_z(outer_pts, 0, plate_height)

        z_lo = pool.rat(-1)
        z_hi = pool.rat(plate_height) + 1
        cx = (pts[0][0] + pts[1][0] + pts[2][0]) / 3
        cy = (pts[0][1] + pts[1][1] + pts[2][1]) / 3
        scale = pq.as_rat("1/3")
        tri_pts = [
            (cx + (pts[k][0] - cx) * scale, cy + (pts[k][1] - cy) * scale)
            for k in (0, 1, 2)
        ]
        boss = pool.make_extrude_poly_z(
            tri_pts,
            pool.rat(plate_height) / 2,
            pool.rat(plate_height) + boss_height,
        )
        solid = plate.union(boss)
        plate.close()
        boss.close()

        for mid_i in (3, 6, 9):
            mx, my = pts[mid_i]
            b = pool.make_cyl_z(mx, my, bore_radius, z_lo, z_hi)
            nxt = solid.cut(b)
            solid.close()
            b.close()
            solid = nxt
        return solid
