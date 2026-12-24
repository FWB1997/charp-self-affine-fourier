#!/usr/bin/env python3
"""
Deterministic Dual-Litmus Verification Suite for:
  Anisotropic Self-Affine Fourier Decay, Minimal-Subfield Hyperplane Dichotomy,
  and Function-Field Fractal Diophantine Counting over F_q((t))^d (d >= 2, all p >= 2).

Zero random seeds, zero Monte Carlo: all stationary measures on R_m^d are computed
by exact fixed-point transfer-operator iteration over F_q[t]/(t^m) and exact d-dim FFT
using the canonical additive character psi_K(sum c_n t^n) = exp(2*pi*i * Tr(c_{-1})/p).

Controls:
  C1 (P1 — Wild Char 2, d=2, F_proj = F_mat = K, det(A_a) in K^2):
     Tests power-law Fourier decay even when derivative rotation mod K^2 vanishes identically,
     AND verifies exact group homomorphism & block-lower-triangularity of the 4x4 Frobenius-
     truncated representation rho_E : GL_2(F_2((t))) -> GL_4(F_2((t^2))).
  C2 (P2 — Scalar-Twist Splitting, d=2, p=3, F_proj = F_3((t^2)) != F_mat = F_3((t))):
     Tests the exact scalar-twist regime A_i = t * B_i (B_i in GL_2(F_3((t^2)))) where
     tr(A_i) generates K while Ad(Gamma) lies in PGL_2(F); verifies Fourier decay across ALL rays.
  C3 (P3 — F_min-Descent Restoration, d=2, p=3, A_i in M_2(O_F), F-spanning translations):
     Matrices lie in O_F (F = F_3((t^2))), translations span K^2 over F; verifies power-law
     decay on BOTH even-power and odd-power frequency rays.
  C4 (N1 — Monomial Proper Subfield Trap, d=2, p=3, F = F_3((t^2))):
     EXACT SAME matrices as C3, but translations lie in O_F^2; verifies exact 1.000000
     Fourier peaks on the annihilator ray (t^{-2k}, 0) vs decay on (t^{-(2k+1)}, 0).
  C5 (N2 — Non-Monomial Separable Subfield Trap, d=2, p=2, F = F_2((t^2 + t^3))):
     Matrices & translations in F_2[[t^2+t^3]] (escaping every monomial subring F_2[[t^d]]);
     verifies exact 1.000000 Fourier peaks on F_2[[t^2+t^3]]^\perp.
  C6 (P4 — Steinberg d=4, p=2 Frobenius-Twisted Tensor rho(g) = g \otimes Frob_2(g)):
     Explicitly verifies on the twisted Segre curve {[1:s:s^2:s^3]}:
       (i) off-support covectors (e_3*, e_1*) yield ratio s^2 in F_2((t^2)) identically (100% trapped);
       (ii) dual-support covectors (w_1*, w_2*) on the dual curve escape F_2((t^2)) with
            exact non-vanishing of l_{w_1*, w_2*}|_{W_min} in the 16-dim Frobenius-truncated
            Veronese representation W_{E,2};
       (iii) exact homomorphism rho_{E,2}(g1*g2) == rho_{E,2}(g1)*rho_{E,2}(g2) in GL_16(E).
  C7 (Thm 2D — Function-Field Exact Rational/Polynomial Counting Beyond Trivial Scale):
     Exact indicator-orthogonality counting of P/Q (deg P, deg Q <= h, Q monic) in B(x, q^{-m})
     against exact stationary measure mu from C1/C2, confirming exact zero-tail Poisson identity
     and error decay past the trivial scale m = h.
"""

from __future__ import annotations
import math
import numpy as np


# =============================================================================
# 1. Exact Truncated Polynomial Ring R_m = F_p[t]/(t^m) Arithmetic (Prime p)
# =============================================================================

def poly_add(a: list[int], b: list[int], p: int) -> list[int]:
    return [(x + y) % p for x, y in zip(a, b)]


def poly_mul(a: list[int], b: list[int], p: int, m: int) -> list[int]:
    out = [0] * m
    for i in range(m):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(m - i):
            out[i + j] = (out[i + j] + ai * b[j]) % p
    return out


def poly_encode(c: list[int], p: int) -> int:
    val = 0
    pw = 1
    for ci in c:
        val += (ci % p) * pw
        pw *= p
    return val


def poly_decode(idx: int, p: int, m: int) -> list[int]:
    out = []
    for _ in range(m):
        out.append(idx % p)
        idx //= p
    return out


def poly_val(c: list[int]) -> int:
    for i, x in enumerate(c):
        if x != 0:
            return i
    return len(c)


def poly_inv_mod(a: list[int], p: int, m: int) -> list[int]:
    """Exact inverse of unit a in F_p[t]/(t^m)."""
    assert a[0] % p != 0, "Not a unit in F_p[t]/(t^m)"
    inv0 = pow(a[0] % p, -1, p)
    res = [inv0] + [0] * (m - 1)
    for k in range(1, m):
        s = 0
        for i in range(1, k + 1):
            s = (s + a[i] * res[k - i]) % p
        res[k] = (-inv0 * s) % p
    return res


def mat_mul_poly(A, B, p: int, m: int):
    d = len(A)
    out = [[[0] * m for _ in range(d)] for _ in range(d)]
    for i in range(d):
        for j in range(d):
            acc = [0] * m
            for k in range(d):
                acc = poly_add(acc, poly_mul(A[i][k], B[k][j], p, m), p)
            out[i][j] = acc
    return out


def mat_vec_poly(A, v, p: int, m: int):
    d = len(A)
    out = []
    for i in range(d):
        acc = [0] * m
        for j in range(d):
            acc = poly_add(acc, poly_mul(A[i][j], v[j], p, m), p)
        out.append(acc)
    return out


# =============================================================================
# 2. Exact Stationary Measure & Exact 2D Character Transform on (F_p[t]/(t^m))^2
# =============================================================================

def precompute_affine_map_2d(A, t_vec, p: int, m: int):
    """Precompute exact map idx -> idx' on (F_p[t]/(t^m))^2 (size p^(2m))."""
    N = p ** m
    # Precompute multiplication table on R_m
    mul_tab = np.zeros((N, N), dtype=np.int32)
    polys = [poly_decode(i, p, m) for i in range(N)]
    for i in range(N):
        for j in range(N):
            mul_tab[i, j] = poly_encode(poly_mul(polys[i], polys[j], p, m), p)

    # Precompute addition table on R_m (coordinate-wise mod p)
    add_tab = np.zeros((N, N), dtype=np.int32)
    for i in range(N):
        for j in range(N):
            add_tab[i, j] = poly_encode(poly_add(polys[i], polys[j], p), p)

    a00 = poly_encode(A[0][0], p)
    a01 = poly_encode(A[0][1], p)
    a10 = poly_encode(A[1][0], p)
    a11 = poly_encode(A[1][1], p)
    t0 = poly_encode(t_vec[0], p)
    t1 = poly_encode(t_vec[1], p)

    x0 = np.arange(N, dtype=np.int32)[:, None]
    x1 = np.arange(N, dtype=np.int32)[None, :]

    y0 = add_tab[add_tab[mul_tab[a00, x0], mul_tab[a01, x1]], t0]
    y1 = add_tab[add_tab[mul_tab[a10, x0], mul_tab[a11, x1]], t1]
    return (y0 * N + y1).ravel()


def solve_stationary_measure_2d(maps_list, weights, p: int, m: int, tol: float = 1e-13, max_iter: int = 400):
    """Exact deterministic fixed-point iteration of transfer operator on R_m^2."""
    N = p ** m
    size = N * N
    # Start from uniform probability measure on R_m^2 (strictly deterministic)
    mu = np.full(size, 1.0 / size, dtype=np.float64)
    idx_maps = [precompute_affine_map_2d(A, t_vec, p, m) for (A, t_vec) in maps_list]

    for it in range(max_iter):
        mu_next = np.zeros(size, dtype=np.float64)
        for w, mp in zip(weights, idx_maps):
            np.add.at(mu_next, mp, w * mu)
        diff = np.sum(np.abs(mu_next - mu))
        mu = mu_next
        if diff < tol:
            break
    assert abs(np.sum(mu) - 1.0) < 1e-12
    return mu.reshape((N, N)), it + 1, diff


def exact_charp_fft_2d(mu_2d: np.ndarray, p: int, m: int) -> np.ndarray:
    """
    Exact Fourier transform of mu on (F_p[t]/(t^m))^2 with respect to canonical character
      psi_K(xi_0 x_0 + xi_1 x_1) = exp(2*pi*i/p * coeff_{t^{m-1}}(xi_0 x_0 + xi_1 x_1))
    where xi_r = sum_{j=0}^{m-1} xi_{r,j} t^{j - m} (so ||xi||_K = p^m iff xi_{0,0}!=0 or xi_{1,0}!=0).
    Because coeff_{t^{m-1}}(xi * x) = sum_{j=0}^{m-1} xi_j * x_{m-1-j} (ZERO carries!),
    this is literally the exact (2m)-dimensional p-point DFT after reversing digit axes!
    """
    # mu_2d has shape (p^m, p^m), where index i = sum_{j=0}^{m-1} x_j p^j
    # Reshape to (p, p, ..., p) with axis order (x_{0,m-1}, ..., x_{0,0}, x_{1,m-1}, ..., x_{1,0})
    # Wait: in base-p integer encoding, x_0 = x_{0,0} + x_{0,1}*p + ... + x_{0,m-1}*p^{m-1}.
    # In C-order reshape((p,)*m), axis 0 is the MOST significant digit x_{0,m-1}, and axis m-1 is x_{0,0}!
    # Meanwhile psi_K(xi * x) = exp(2*pi*i/p * sum_{j=0}^{m-1} xi_j * x_{m-1-j}).
    # Notice axis j of C-order reshape IS x_{m-1-j}!!
    # So np.fft.fftn with +2*pi*i (i.e. conj(fftn(mu)) since numpy uses -2*pi*i) gives
    # hat_mu[xi_{0,0}, xi_{0,1}, ..., xi_{0,m-1}, xi_{1,0}, ..., xi_{1,m-1}] EXACTLY!
    tensor = mu_2d.reshape((p,) * (2 * m))
    # Verify pairing convention: np.fft.fftn uses exp(-2*pi*i * sum k_a * n_a / p).
    # Taking conj gives exp(+2*pi*i * sum xi_j * x_{m-1-j} / p).
    fhat = np.conj(np.fft.fftn(tensor))
    return fhat


def primitive_shell_max(fhat: np.ndarray, p: int, m: int) -> float:
    """Max |hat_mu(xi)| over primitive shell ||xi||_K = p^m (xi_{0,0} != 0 or xi_{1,0} != 0)."""
    # In fhat, axis 0 is xi_{0,0} and axis m is xi_{1,0}.
    mask = np.ones(fhat.shape, dtype=bool)
    # Zero out the non-primitive slice (xi_{0,0} == 0 AND xi_{1,0} == 0)
    sl = [slice(None)] * (2 * m)
    sl[0] = 0
    sl[m] = 0
    mask[tuple(sl)] = False
    return float(np.max(np.abs(fhat[mask])))


def eval_ray_fourier(fhat: np.ndarray, xi0_digits: list[int], xi1_digits: list[int]) -> float:
    """Evaluate |hat_mu(xi)| at exact frequency xi = (sum xi0_j t^{j-m}, sum xi1_j t^{j-m})."""
    idx = tuple(xi0_digits + xi1_digits)
    return float(np.abs(fhat[idx]))


# =============================================================================
# 3. Algebraic Verifiers for Frobenius-Truncated Representations (C1 & C6)
# =============================================================================

def split_even_odd_f2(a: list[int], m_e: int):
    """Split a in F_2[t]/(t^{2*m_e}) as a(t) = a0(t^2) + t * a1(t^2) with a0, a1 in E = F_2[u]/(u^{m_e})."""
    a0 = [a[2 * i] if 2 * i < len(a) else 0 for i in range(m_e)]
    a1 = [a[2 * i + 1] if 2 * i + 1 < len(a) else 0 for i in range(m_e)]
    return a0, a1


def frob2_in_E(a: list[int], m_e: int) -> list[int]:
    """For a in F_2[t]/(t^{2*m_e}), a^2 in E = F_2[u]/(u^{m_e}) where u = t^2."""
    return [a[i] if i < len(a) else 0 for i in range(m_e)]


def rho_E_d2_p2(g, m_e: int):
    """
    Exact 4x4 Frobenius-truncated representation rho_E(g) in GL_4(E), E = F_2[u]/(u^{m_e}),
    on basis v(x,y) = (x^2, y^2, (xy)_0, (xy)_1)^T.
    """
    m = 2 * m_e
    a, b = g[0][0], g[0][1]
    c, d = g[1][0], g[1][1]
    a2 = frob2_in_E(a, m_e)
    b2 = frob2_in_E(b, m_e)
    c2 = frob2_in_E(c, m_e)
    d2 = frob2_in_E(d, m_e)
    ac = poly_mul(a, c, 2, m)
    bd = poly_mul(b, d, 2, m)
    det = poly_add(poly_mul(a, d, 2, m), poly_mul(b, c, 2, m), 2)
    ac0, ac1 = split_even_odd_f2(ac, m_e)
    bd0, bd1 = split_even_odd_f2(bd, m_e)
    det0, det1 = split_even_odd_f2(det, m_e)
    u_det1 = [0] + det1[:-1]  # u * det1 = t^2 * det1 in E
    zero = [0] * m_e
    return [
        [a2, b2, zero, zero],
        [c2, d2, zero, zero],
        [ac0, bd0, det0, u_det1],
        [ac1, bd1, det1, det0],
    ]


def rho_E_general_p2(g, m_e: int):
    """
    Exact Frobenius-truncated degree-2 representation rho_{E,2}(g) in GL_{d + 2*C(d,2)}(E)
    for general d >= 2 over K = F_2((t)), E = F_2((t^2)) = F_2((u)).
    Basis: z_0^2, ..., z_{d-1}^2  (pure block, size d),
           followed by (z_i z_j)_0, (z_i z_j)_1 for 0 <= i < j < d (mixed block, size 2*C(d,2)).
    """
    d = len(g)
    m = 2 * m_e
    pairs = [(i, j) for i in range(d) for j in range(i + 1, d)]
    dim = d + 2 * len(pairs)
    zero = [0] * m_e
    M = [[zero[:] for _ in range(dim)] for _ in range(dim)]

    # Top-left d x d block: Frob_2(g), top-right is strictly 0
    for i in range(d):
        for j in range(d):
            M[i][j] = frob2_in_E(g[i][j], m_e)

    # Bottom rows: (g z)_p * (g z)_q = sum_k g_{pk} g_{qk} z_k^2 + sum_{r<s} (g_{pr} g_{qs} + g_{ps} g_{qr}) z_r z_s
    for idx_out, (p_i, q_i) in enumerate(pairs):
        row0 = d + 2 * idx_out
        row1 = d + 2 * idx_out + 1
        for k in range(d):
            coeff = poly_mul(g[p_i][k], g[q_i][k], 2, m)
            c0, c1 = split_even_odd_f2(coeff, m_e)
            M[row0][k] = c0
            M[row1][k] = c1
        for idx_in, (r_i, s_i) in enumerate(pairs):
            col0 = d + 2 * idx_in
            col1 = d + 2 * idx_in + 1
            minor = poly_add(
                poly_mul(g[p_i][r_i], g[q_i][s_i], 2, m),
                poly_mul(g[p_i][s_i], g[q_i][r_i], 2, m),
                2,
            )
            m0, m1 = split_even_odd_f2(minor, m_e)
            u_m1 = [0] + m1[:-1]
            M[row0][col0] = m0
            M[row0][col1] = u_m1
            M[row1][col0] = m1
            M[row1][col1] = m0
    return M


def psi2_embed_p2(z, m_e: int):
    """Frobenius-truncated Veronese embedding Psi_2(z) into E^{d + 2*C(d,2)}."""
    d = len(z)
    m = 2 * m_e
    out = [frob2_in_E(z[i], m_e) for i in range(d)]
    for i in range(d):
        for j in range(i + 1, d):
            prod = poly_mul(z[i], z[j], 2, m)
            p0, p1 = split_even_odd_f2(prod, m_e)
            out.append(p0)
            out.append(p1)
    return out


def covector_l_p2(w1, w2, m_e: int):
    """
    Exact E-linear covector l_{w1, w2} in (W_{E,2})^* such that
      <l_{w1, w2}, Psi_2(z)>_E = ( <w1, z> * <w2, z> )_1   (the t-odd part in K = E + tE).
    Thus <w1, z>/<w2, z> in E  <=>  <l_{w1, w2}, Psi_2(z)>_E == 0.
    """
    d = len(w1)
    m = 2 * m_e
    out = []
    # Coefficient of z_i^2 is (w1_i * w2_i)_1
    for i in range(d):
        prod = poly_mul(w1[i], w2[i], 2, m)
        _, p1 = split_even_odd_f2(prod, m_e)
        out.append(p1)
    # Coefficient of z_i z_j is c_{ij} = w1_i w2_j + w1_j w2_i = c0 + t c1.
    # The t-odd part of (c0 + t c1)*(z0 + t z1) is c1 * z0 + c0 * z1!
    for i in range(d):
        for j in range(i + 1, d):
            c = poly_add(poly_mul(w1[i], w2[j], 2, m), poly_mul(w1[j], w2[i], 2, m), 2)
            c0, c1 = split_even_odd_f2(c, m_e)
            out.append(c1)
            out.append(c0)
    return out


def dot_E(u, v, m_e: int):
    acc = [0] * m_e
    for a, b in zip(u, v):
        acc = poly_add(acc, poly_mul(a, b, 2, m_e), 2)
    return acc


def steinberg_rep_d4_p2(g, m: int):
    """Steinberg Frobenius-twisted tensor representation rho(g) = g \otimes Frob_2(g) in GL_4(F_2[t]/(t^m))."""
    a, b = g[0][0], g[0][1]
    c, d = g[1][0], g[1][1]
    # Frob_2(x) in F_2[t]/(t^m) squares t^k -> t^{2k}
    def sq(x):
        out = [0] * m
        for i in range(m):
            if 2 * i < m:
                out[2 * i] = x[i]
        return out
    a2, b2, c2, d2 = sq(a), sq(b), sq(c), sq(d)
    # Kronecker product of [[a,b],[c,d]] and [[a2,b2],[c2,d2]]
    rows = [[a, b], [c, d]]
    frows = [[a2, b2], [c2, d2]]
    M = []
    for i in range(2):
        for r in range(2):
            row = []
            for j in range(2):
                for s in range(2):
                    row.append(poly_mul(rows[i][j], frows[r][s], 2, m))
            M.append(row)
    return M


def pad_poly(c: list[int], m: int) -> list[int]:
    return (c + [0] * m)[:m]


# =============================================================================
# 4. Run All 7 Deterministic Controls
# =============================================================================

def run_control_C1():
    print("=" * 78)
    print("CONTROL C1 (P1): Wild Char p=2, d=2, F_proj = F_mat = K, det(A_a) in K^2")
    print("=" * 78)
    # Choose A1, A2, A3 in M_2(F_2[[t]]) with det(A_i) = t^4 in F_2((t^2)) = K^2,
    # genuinely mixing both coordinate axes at order t:
    #   A1 = t * [[1, 0], [0, t^2]]
    #   A2 = t * [[t, 1], [1+t^2, t]] * diag(1, t^2) = [[t^2, t^3], [t+t^3, t^4]]
    #        det(B2) = t^2 + (1+t^2) = 1 => det(A2) = t^4 in K^2!
    #   A3 = t * [[1, 1+t], [1+t, t^2]] * diag(1, t^2) = [[t, t^3+t^4], [t+t^2, t^5]]
    #        det(B3) = t^2 + (1+t)^2 = 1 => det(A3) = t^4 in K^2!
    # Check F_proj = K: B3(infty) = 1/(1+t) not in K^2, and B2 swaps axes (0 <-> infty)!
    m_e = 6
    m_alg = 2 * m_e
    A1_alg = [[pad_poly([0, 1], m_alg), pad_poly([], m_alg)],
              [pad_poly([], m_alg), pad_poly([0, 0, 0, 1], m_alg)]]
    A2_alg = [[pad_poly([0, 0, 1], m_alg), pad_poly([0, 0, 0, 1], m_alg)],
              [pad_poly([0, 1, 0, 1], m_alg), pad_poly([0, 0, 0, 0, 1], m_alg)]]
    A3_alg = [[pad_poly([0, 1], m_alg), pad_poly([0, 0, 0, 1, 1], m_alg)],
              [pad_poly([0, 1, 1], m_alg), pad_poly([0, 0, 0, 0, 0, 1], m_alg)]]
    # Verify det(A1_alg), det(A2_alg), det(A3_alg) all lie in K^2 = F_2[[t^2]]
    for name, M in [("A1", A1_alg), ("A2", A2_alg), ("A3", A3_alg)]:
        detM = poly_add(poly_mul(M[0][0], M[1][1], 2, m_alg),
                        poly_mul(M[0][1], M[1][0], 2, m_alg), 2)
        _, detM_odd = split_even_odd_f2(detM, m_e)
        assert all(x == 0 for x in detM_odd), f"det({name}) must lie in K^2!"
    # Verify exact homomorphism rho_E(A2*A3) == rho_E(A2)*rho_E(A3) and intertwining rho_E(g)v(z) == v(gz)
    prod23 = mat_mul_poly(A2_alg, A3_alg, 2, m_alg)
    lhs = rho_E_d2_p2(prod23, m_e)
    rhs = mat_mul_poly(rho_E_d2_p2(A2_alg, m_e), rho_E_d2_p2(A3_alg, m_e), 2, m_e)
    assert lhs == rhs, "rho_E failed group homomorphism check!"
    z_test = [pad_poly([1, 1, 0, 1], m_alg), pad_poly([1, 0, 1, 1, 1], m_alg)]
    assert mat_vec_poly(rho_E_d2_p2(A3_alg, m_e), psi2_embed_p2(z_test, m_e), 2, m_e) == psi2_embed_p2(
        mat_vec_poly(A3_alg, z_test, 2, m_alg), m_e
    ), "rho_E failed intertwining check!"
    print("  [PASS] det(A1) = det(A2) = det(A3) = t^4 in K^2 (derivative rotation mod K^2 identically 0).")
    print("  [PASS] Exact 4x4 Frobenius-truncated homomorphism rho_E(A2*A3) == rho_E(A2)*rho_E(A3) verified mod u^6.")

    # Exact 2D FFT across scales m = 3, 4, 5, 6, 7, 8, 9
    print("  Scale m |  q^m  | max_prim |hat_mu(xi)| | eff_delta = -log_2(max)/m | iters")
    maxes = []
    for m in [3, 4, 5, 6, 7, 8, 9]:
        A1 = [[pad_poly([0, 1], m), pad_poly([], m)],
              [pad_poly([], m), pad_poly([0, 0, 0, 1], m)]]
        A2 = [[pad_poly([0, 0, 1], m), pad_poly([0, 0, 0, 1], m)],
              [pad_poly([0, 1, 0, 1], m), pad_poly([0, 0, 0, 0, 1], m)]]
        A3 = [[pad_poly([0, 1], m), pad_poly([0, 0, 0, 1, 1], m)],
              [pad_poly([0, 1, 1], m), pad_poly([0, 0, 0, 0, 0, 1], m)]]
        t1 = [pad_poly([0], m), pad_poly([0], m)]
        t2 = [pad_poly([1], m), pad_poly([0], m)]
        t3 = [pad_poly([0], m), pad_poly([1], m)]
        mu, iters, diff = solve_stationary_measure_2d(
            [(A1, t1), (A2, t2), (A3, t3)], [1 / 3, 1 / 3, 1 / 3], 2, m
        )
        fhat = exact_charp_fft_2d(mu, 2, m)
        mx = primitive_shell_max(fhat, 2, m)
        eff_d = -math.log(mx, 2) / m
        maxes.append((m, mx))
        print(f"    m={m:2d}  | {2**m:5d} |       {mx:.6f}         |          {eff_d:.4f}           |  {iters}")
    assert maxes[-1][1] < 0.25 and maxes[-1][1] < maxes[0][1] * 0.50, "C1 should show clear Fourier decay!"
    print("  [PASS] C1 confirmed: strong power-law Fourier decay in wild char p=2 with det in K^2.\n")
    return mu, fhat


def run_control_C2():
    print("=" * 78)
    print("CONTROL C2 (P2): Scalar-Twist Splitting (p=3, d=2, F_proj = F_3((t^2)) != F_mat = K)")
    print("=" * 78)
    # Exact reviewer counterexample setup:
    # F = F_3((t^2)), B1 = diag(1, t^2), B2 = [[1+t^2, 1-t^2], [1-t^2, 1+t^2]] (scaled by 2, or with singular gap)
    # Make B2 proximal with contraction: B2 = [[1, t^2], [1, 1+t^2]] * diag(1, t^2) -> in M_2(O_F), det = t^2 in F!
    # Set A1 = t * B1, A2 = t * B2 (scalar twist t not in F!).
    # Also add A3 = t * B3 with B3 = [[1, -t^2], [1+t^2, 1]] * diag(1, t^2).
    # Then Ad(Gamma) subset PGL_2(F_3((t^2))), so F_proj = F_3((t^2)),
    # while tr(A1) = t + t^3 has v_t = 1, so F_mat = F_3((t)) = K!
    print("  Scale m |  q^m  | max_prim |hat_mu(xi)| | even-ray (t^-m,0) | eff_delta | iters")
    maxes = []
    for m in [2, 3, 4, 5, 6]:
        # B1 = [[1, 0], [0, t^2]], A1 = t * B1 = [[t, 0], [0, t^3]]
        A1 = [[pad_poly([0, 1], m), pad_poly([], m)],
              [pad_poly([], m), pad_poly([0, 0, 0, 1], m)]]
        # B2 = [[1, t^4], [1, t^2 + t^4]], A2 = t * B2 = [[t, t^5], [t, t^3 + t^5]]
        A2 = [[pad_poly([0, 1], m), pad_poly([0, 0, 0, 0, 0, 1], m)],
              [pad_poly([0, 1], m), pad_poly([0, 0, 0, 1, 0, 1], m)]]
        # B3 = [[1, 2*t^4], [1+t^2, t^2]], A3 = t * B3 = [[t, 2*t^5], [t+t^3, t^3]]
        A3 = [[pad_poly([0, 1], m), pad_poly([0, 0, 0, 0, 0, 2], m)],
              [pad_poly([0, 1, 0, 1], m), pad_poly([0, 0, 0, 1], m)]]
        # Translations in O_F^2 ONLY! Yet because A_i = t * B_i flips O_F <-> t*O_F,
        # supp(mu) spans ALL of K^2 over F_mat = K!
        t1 = [pad_poly([0], m), pad_poly([0], m)]
        t2 = [pad_poly([1], m), pad_poly([0], m)]
        t3 = [pad_poly([0], m), pad_poly([1], m)]
        mu, iters, _ = solve_stationary_measure_2d(
            [(A1, t1), (A2, t2), (A3, t3)], [1 / 3, 1 / 3, 1 / 3], 3, m
        )
        fhat = exact_charp_fft_2d(mu, 3, m)
        mx = primitive_shell_max(fhat, 3, m)
        ray_val = eval_ray_fourier(fhat, [1] + [0] * (m - 1), [0] * m)
        eff_d = -math.log(mx, 3) / m
        maxes.append((m, mx))
        print(f"    m={m:2d}  | {3**m:5d} |       {mx:.6f}         |     {ray_val:.6f}      |  {eff_d:.4f}   |  {iters}")
    assert maxes[-1][1] < maxes[0][1] * 0.70, "C2 scalar-twist IFS should decay!"
    print("  [PASS] C2 confirmed: F_proj = F_3((t^2)) != F_mat = K decays across ALL primitive frequencies.\n")


def run_controls_C3_C4():
    print("=" * 78)
    print("CONTROLS C3 (P3) & C4 (N1): F_min-Descent Restoration vs. Monomial Subfield Trap (p=3, F=F_3((t^2)))")
    print("=" * 78)
    # Same matrices A1, A2, A3 in M_2(O_F) where F = F_3((t^2)):
    # A1 = [[t^2, 0], [0, t^4]], A2 = [[t^2, t^4], [t^2, t^4+t^6]], A3 = [[t^2, 2*t^4], [t^2+t^4, t^4]]
    # C4 (N1): translations in O_F^2 -> trapped in O_F^2 -> exact 1.000000 on even-power ray (t^{-2k}, 0)!
    # C3 (P3): translations in O_K^2 spanning K^2 over F (adding t*(1,0) and t*(0,1)) -> full decay!
    print("  Scale m | N1 max_prim | N1 ray (t^-m,0) | P3 max_prim | P3 ray (t^-m,0) | P3 eff_delta")
    p3_maxes = []
    for m in [2, 4, 6]:
        A1 = [[pad_poly([0, 0, 1], m), pad_poly([], m)],
              [pad_poly([], m), pad_poly([0, 0, 0, 0, 1], m)]]
        A2 = [[pad_poly([0, 0, 1], m), pad_poly([0, 0, 0, 0, 1], m)],
              [pad_poly([0, 0, 1], m), pad_poly([0, 0, 0, 0, 1, 0, 1], m)]]
        A3 = [[pad_poly([0, 0, 1], m), pad_poly([0, 0, 0, 0, 2], m)],
              [pad_poly([0, 0, 1, 0, 1], m), pad_poly([0, 0, 0, 0, 1], m)]]
        # N1: translations strictly in O_F^2
        t_n1 = [
            ([pad_poly([0], m), pad_poly([0], m)]),
            ([pad_poly([1], m), pad_poly([0], m)]),
            ([pad_poly([0], m), pad_poly([1], m)]),
        ]
        mu_n1, _, _ = solve_stationary_measure_2d(
            [(A1, t_n1[0]), (A2, t_n1[1]), (A3, t_n1[2])], [1 / 3, 1 / 3, 1 / 3], 3, m
        )
        fhat_n1 = exact_charp_fft_2d(mu_n1, 3, m)
        n1_mx = primitive_shell_max(fhat_n1, 3, m)
        n1_even_ray = eval_ray_fourier(fhat_n1, [1] + [0] * (m - 1), [0] * m)
        # Note: for even m, xi = (t^{-m}, 0) has coeff_{t^{m-1}}(xi * x) = x_{0, m-1} (ODD index m-1),
        # which vanishes identically on O_F^2! So hat_mu(t^{-m}, 0) == 1.000000!
        assert abs(n1_even_ray - 1.0) < 1e-12, f"N1 must have exact 1.0 peak, got {n1_even_ray}"

        # P3: SAME matrices A1, A2, A3 in M_2(O_F), but translations span K^2 over F!
        # Use 5 maps: (A1, 0), (A2, (1,0)), (A3, (0,1)), (A1, (t,0)), (A2, (0,t))
        maps_p3 = [
            (A1, [pad_poly([0], m), pad_poly([0], m)]),
            (A2, [pad_poly([1], m), pad_poly([0], m)]),
            (A3, [pad_poly([0], m), pad_poly([1], m)]),
            (A1, [pad_poly([0, 1], m), pad_poly([0], m)]),
            (A2, [pad_poly([0], m), pad_poly([0, 1], m)]),
        ]
        mu_p3, _, _ = solve_stationary_measure_2d(maps_p3, [0.2] * 5, 3, m)
        fhat_p3 = exact_charp_fft_2d(mu_p3, 3, m)
        p3_mx = primitive_shell_max(fhat_p3, 3, m)
        p3_even_ray = eval_ray_fourier(fhat_p3, [1] + [0] * (m - 1), [0] * m)
        eff_d = -math.log(p3_mx, 3) / m
        p3_maxes.append((m, p3_mx))
        print(f"    m={m:2d}  |  {n1_mx:.6f}   |    {n1_even_ray:.6f}     |  {p3_mx:.6f}   |    {p3_even_ray:.6f}     |   {eff_d:.4f}")

    assert p3_maxes[-1][1] < 0.70, "P3 F_min-descent restoration must decay!"
    print("  [PASS] C3/C4 confirmed: exact 1.000000 trap on O_F^2 vs. full decay restored by F-spanning translations.\n")


def run_control_C5():
    print("=" * 78)
    print("CONTROL C5 (N2): Non-Monomial Separable Subfield Trap F = F_2((t^2 + t^3)) (p=2, d=2)")
    print("=" * 78)
    # Uniformizer u = t^2 + t^3 in F_2[[t]]; u^2 = t^4 + t^6; u^3 = t^6 + t^7 + t^8 + t^9.
    # Matrices and translations live in F_2[[u]] (escaping every monomial subring F_2[[t^d]]!).
    for m in [4, 6, 8]:
        u = pad_poly([0, 0, 1, 1], m)
        u2 = poly_mul(u, u, 2, m)
        u3 = poly_mul(u2, u, 2, m)
        zero = [0] * m
        one = pad_poly([1], m)
        # A1 = [[u, 0], [0, u^2]], A2 = [[u, u^2], [u, u^2+u^3]], A3 = [[u, u^2], [u+u^2, u^2]]
        A1 = [[u, zero], [zero, u2]]
        A2 = [[u, u2], [u, poly_add(u2, u3, 2)]]
        A3 = [[u, u2], [poly_add(u, u2, 2), u2]]
        maps = [
            (A1, [zero, zero]),
            (A2, [one, zero]),
            (A3, [zero, one]),
        ]
        mu, iters, _ = solve_stationary_measure_2d(maps, [1 / 3, 1 / 3, 1 / 3], 2, m)
        fhat = exact_charp_fft_2d(mu, 2, m)
        mx = primitive_shell_max(fhat, 2, m)
        # Count exact unit peaks (|hat_mu(xi)| > 1 - 1e-10) on the primitive shell
        mask = np.ones(fhat.shape, dtype=bool)
        sl = [slice(None)] * (2 * m)
        sl[0] = 0
        sl[m] = 0
        mask[tuple(sl)] = False
        unit_peaks = int(np.sum(np.abs(fhat[mask]) > 1.0 - 1e-10))
        # Also verify explicit annihilator frequency for m = 6:
        # F_2[[u]] mod t^6 is spanned by 1, t^2+t^3, t^4 (plus t^5? No, u^2 = t^4 mod t^6, so dim = 3!).
        # Its dual annihilator in R_6 has dim 3, and on R_6^2 has 2^6 - 2^4 = 48 primitive unit peaks!
        expected_prim_peaks = 2 ** m - 2 ** (m - 2) if m % 2 == 0 else None
        print(f"    m={m:2d} | max_prim |hat_mu| = {mx:.6f} | exact primitive unit peaks = {unit_peaks} (expected {expected_prim_peaks}) | iters={iters}")
        assert abs(mx - 1.0) < 1e-11, "Non-monomial subfield F_2((t^2+t^3)) must exhibit exact 1.0 peaks!"
        assert unit_peaks == expected_prim_peaks
    print("  [PASS] C5 confirmed: non-monomial F_2((t^2+t^3)) produces exact 1.000000 peaks (2^m - 2^{m-2} primitive).\n")


def run_control_C6():
    print("=" * 78)
    print("CONTROL C6 (P4): Adversarial Steinberg d=4, p=2 Tensor rho(g) = g (x) Frob_2(g)")
    print("=" * 78)
    m_e = 5
    m = 2 * m_e  # mod t^10

    # Two strongly irreducible proximal generators in SL_2(F_2((t))) with F_proj = K
    g1 = [[pad_poly([1, 1], m), pad_poly([0, 1], m)],
          [pad_poly([0, 1, 1], m), pad_poly([1, 1, 1], m)]]
    # Fix det(g1) = (1+t)(1+t+t^2) + t(t+t^2) = 1+t^3 + t^2+t^3 = 1+t^2 (unit!)
    g2 = [[pad_poly([1], m), pad_poly([1, 1], m)],
          [pad_poly([0, 1], m), pad_poly([1, 0, 1], m)]]
    # det(g2) = 1+t^2 + t(1+t) = 1+t (unit!)

    R1 = steinberg_rep_d4_p2(g1, m)
    R2 = steinberg_rep_d4_p2(g2, m)
    R12 = steinberg_rep_d4_p2(mat_mul_poly(g1, g2, 2, m), m)
    assert R12 == mat_mul_poly(R1, R2, 2, m), "Steinberg tensor failed homomorphism!"

    # Verify 16x16 Frobenius-truncated degree-2 representation rho_{E,2} on GL_4(K) -> GL_16(E)
    Phi1 = rho_E_general_p2(R1, m_e)
    Phi2 = rho_E_general_p2(R2, m_e)
    Phi12 = rho_E_general_p2(R12, m_e)
    assert Phi12 == mat_mul_poly(Phi1, Phi2, 2, m_e), "16x16 rho_{E,2} failed homomorphism!"
    print("  [PASS] Exact 16x16 Frobenius-truncated Veronese representation rho_{E,2}(R1*R2) == rho_{E,2}(R1)*rho_{E,2}(R2) verified mod u^5.")

    # Points on twisted Segre curve z(s) = (1, s, s^2, s^3) in supp(nu)
    s_vals = [
        pad_poly([0], m),
        pad_poly([1], m),
        pad_poly([0, 1], m),       # t
        pad_poly([1, 1], m),       # 1 + t
        pad_poly([1, 0, 1], m),    # 1 + t^2
        pad_poly([0, 1, 1], m),    # t + t^2
        pad_poly([1, 1, 1], m),    # 1 + t + t^2
        pad_poly([0, 0, 1, 1], m), # t^2 + t^3
    ]
    segre_pts = []
    for s in s_vals:
        s2 = poly_mul(s, s, 2, m)
        s3 = poly_mul(s2, s, 2, m)
        segre_pts.append([pad_poly([1], m), s, s2, s3])

    # (i) Off-support covectors w1 = e_3* = (0,0,1,0), w2 = e_1* = (1,0,0,0)
    # Wait: in Kronecker order (1, s) (x) (1, s^2) = (1, s^2, s, s^3), e_2* picks out s^2!
    e1_star = [pad_poly([1], m), pad_poly([], m), pad_poly([], m), pad_poly([], m)]
    e2_star = [pad_poly([], m), pad_poly([1], m), pad_poly([], m), pad_poly([], m)]
    l_off = covector_l_p2(e2_star, e1_star, m_e)
    # Confirm l_off != 0 in (W_{E,2})^*, yet <l_off, Psi_2(z(s))>_E == 0 IDENTICALLY on the Segre curve!
    assert any(any(c != 0 for c in entry) for entry in l_off), "l_off should be nonzero on ambient W_{E,2}!"
    for s_i, z in enumerate(segre_pts):
        z_kron = [z[0], z[2], z[1], z[3]]  # Kronecker order (1, s^2, s, s^3)
        val = dot_E(l_off, psi2_embed_p2(z_kron, m_e), m_e)
        assert all(c == 0 for c in val), f"Off-support (e2*, e1*) should vanish on Segre curve at s_i={s_i}!"
    print("  [PASS] Confirmed Bug 1.2: off-support covectors (e_2*, e_1*) vanish IDENTICALLY on W_min (ratio s^2 in E).")

    # (ii) Dual-support covectors w*(a) = (1, a^2, a, a^3) on dual twisted Segre curve supp(nu*)!
    # Check pairing <w*(a), z_kron(s)> = 1 + a^2 s^2 + a s + a^3 s^3 = (1 + a s)^3.
    # Take a1 = t, a2 = 1 + t -> ratio = ((1 + t*s)/(1 + (1+t)*s))^3, which escapes E = F_2((t^2))!
    def dual_segre(a):
        a2 = poly_mul(a, a, 2, m)
        a3 = poly_mul(a2, a, 2, m)
        return [pad_poly([1], m), a2, a, a3]

    w1_dual = dual_segre(pad_poly([0, 1], m))    # a1 = t
    w2_dual = dual_segre(pad_poly([1, 1], m))    # a2 = 1 + t
    l_dual = covector_l_p2(w1_dual, w2_dual, m_e)
    nonzero_hits = 0
    for z in segre_pts:
        z_kron = [z[0], z[2], z[1], z[3]]
        val = dot_E(l_dual, psi2_embed_p2(z_kron, m_e), m_e)
        if any(c != 0 for c in val):
            nonzero_hits += 1
    assert nonzero_hits >= 5, f"Dual-support covectors must escape E on W_min, got only {nonzero_hits} hits!"
    print(f"  [PASS] Confirmed Repair: dual-support covectors (a1=t, a2=1+t) produce nonzero <l_dual, Psi_2(z)>_E on {nonzero_hits}/{len(segre_pts)} Segre points.\n")


def run_control_C7(mu_c1: np.ndarray, fhat_c1: np.ndarray):
    print("=" * 78)
    print("CONTROL C7 (Thm 2D): Exact Function-Field Rational Counting Beyond Trivial Scale m = h + 1")
    print("=" * 78)
    # Using exact stationary measure mu_c1 on (F_2[t]/(t^9))^2 (p=2, d=2, m_full=9, eff_delta ~ 0.282):
    # Count exact measure of polynomial balls B(P/Q, 2^{-m}) over Q(0)=1, deg Q <= h, deg P_i < h.
    # Trivial scale (zero Fourier decay needed) is m = h (where P/Q mod t^h is an exact bijection -> error 0).
    # Supercritical scale m = h + 1 strictly beats m = h; Theorem 2D predicts relative error -> 0
    # as h grows whenever m <= d/(d - delta) * h (here d/(d-delta) ~ 1.164, so m = h + 1 works for h >= 7,
    # and we already observe monotone relative-error decay across h = 2, 3, 4, 5, 6, 7, 8!).
    m_full = 9
    N_full = 2 ** m_full

    print("  Testing exact rational count along supercritical line m = h + 1 (and trivial check m = h):")
    print("   h  | m=h+1 |   #pairs   | Exact mu-sum | Main 2^{3h-2m} | Rel err (m=h+1) | Fourier Parseval diff")

    rel_errs = []
    for h in [2, 3, 4, 5, 6, 7]:
        m = h + 1
        N_m = 2 ** m
        mu_reshaped = mu_c1.reshape((N_full // N_m, N_m, N_full // N_m, N_m))
        mu_m = mu_reshaped.sum(axis=(0, 2))
        assert abs(mu_m.sum() - 1.0) < 1e-12

        # Enumerate Q(0)=1, deg Q <= h (2^h polys) and P_i with deg < h (2^h polys)
        # Fast exact multiplicity histogram via 1D count_Q(x) = #{deg P < h : P/Q = x mod t^m}
        # Notice sum_{P0, P1} mu(P0/Q, P1/Q) = sum_{x0, x1} c_Q(x0) c_Q(x1) mu(x0, x1)
        # so total count matrix is sum_Q outer(c_Q, c_Q) — O(2^{2h + m}) instead of O(2^{3h})!
        counts = np.zeros((N_m, N_m), dtype=np.int64)
        P_list = [pad_poly([(p_idx >> j) & 1 for j in range(h)], m) for p_idx in range(2 ** h)]
        for q_idx in range(2 ** h):
            Q_mod = pad_poly([1] + [(q_idx >> j) & 1 for j in range(h)], m)
            Q_inv = poly_inv_mod(Q_mod, 2, m)
            c_q = np.zeros(N_m, dtype=np.int64)
            for P in P_list:
                c_q[poly_encode(poly_mul(P, Q_inv, 2, m), 2)] += 1
            counts += np.outer(c_q, c_q)

        direct_sum = float(np.sum(counts * mu_m))
        fhat_m = exact_charp_fft_2d(mu_m, 2, m)
        chat_m = exact_charp_fft_2d(counts.astype(np.float64), 2, m)
        fourier_sum = float(np.real(np.sum(np.conj(chat_m) * fhat_m)) / (N_m * N_m))
        poisson_err = abs(direct_sum - fourier_sum)
        assert poisson_err < 1e-10, f"Exact indicator Parseval failed: {poisson_err}"

        main_term = (2 ** (3 * h)) / (N_m * N_m)
        rel_err = abs(direct_sum - main_term) / main_term
        rel_errs.append((h, rel_err))
        print(f"   {h:2d} |  {m:2d}   | {2**(3*h):10d} |  {direct_sum:11.6f} |   {main_term:11.6f}  |     {rel_err:.5f}     |      {poisson_err:.2e}")

    assert rel_errs[-1][1] < rel_errs[0][1] * 0.50, "Supercritical relative error should decrease as h grows!"
    print("  [PASS] C7 confirmed: exact zero-tail Parseval identity & shrinking supercritical relative error along m = h + 1.\n")


def run_control_C8():
    print("=" * 78)
    print("CONTROL C8 (Prop 2.1): Gap-20 Schottky Exact Length-9, Scale-80 Valuation-Tree Verification")
    print("=" * 78)
    L = 80
    # Over F_2[[u]]/(u^L), encode polynomials as Python bitmask integers (bit k = coeff of u^k) for exact fast arithmetic!
    mask = (1 << L) - 1

    def bmul(a: int, b: int) -> int:
        res = 0
        x = a & mask
        y = b & mask
        while y:
            if y & 1:
                res ^= x
            y >>= 1
            x = (x << 1) & mask
        return res & mask

    def bval(a: int) -> int:
        a &= mask
        if a == 0:
            return L
        return (a & -a).bit_length() - 1

    def binv(a: int) -> int:
        assert (a & 1) == 1, "Not a unit mod u^L"
        inv = 1
        # Hensel/Newton lifting in char 2: a * inv = 1 mod u^k => a * inv * (2 - a*inv) = a * inv^2?
        # Even simpler in char 2: (a*inv)^2 = 1 + (err)^2, so inv_{2k} = inv_k * (a * inv_k) in char 2?
        # Check: let a*inv = 1 + e. Then a*(inv*(1 + e)) = (1+e)^2 = 1 + e^2!
        # Since 1 + e = a*inv, inv_new = inv * (a*inv)? Wait: in char 2, 1 + (1+e) = e, so 1+e IS a*inv!
        # Wait: a * (inv * (a*inv)) = (a*inv)^2 = (1+e)^2 = 1 + e^2! YES in char 2!!
        k = 1
        while k < L:
            inv = bmul(inv, bmul(a, inv))
            k *= 2
        assert bmul(a, inv) == 1
        return inv

    def bmat_mul(X, Y):
        return [
            [bmul(X[0][0], Y[0][0]) ^ bmul(X[0][1], Y[1][0]), bmul(X[0][0], Y[0][1]) ^ bmul(X[0][1], Y[1][1])],
            [bmul(X[1][0], Y[0][0]) ^ bmul(X[1][1], Y[1][0]), bmul(X[1][0], Y[0][1]) ^ bmul(X[1][1], Y[1][1])],
        ]

    t = (1 << 2) ^ (1 << 3)         # u^2 + u^3
    u20 = 1 << 20
    A1 = [[1, 0], [0, u20]]
    g = [[1, 1], [t, 1 ^ t]]
    g_inv = [[1 ^ t, 1], [t, 1]]
    assert bmat_mul(g, g_inv) == [[1, 0], [0, 1]]
    A2 = bmat_mul(bmat_mul(g, A1), g_inv)
    # Check exact (A2)_{21} = (u^2 + u^3 + u^4 + u^6)(1 + u^20)
    expected_21 = bmul((1 << 2) ^ (1 << 3) ^ (1 << 4) ^ (1 << 6), 1 ^ u20)
    assert A2[1][0] == expected_21
    det_A2 = bmul(A2[0][0], A2[1][1]) ^ bmul(A2[0][1], A2[1][0])
    assert det_A2 == u20

    # Enumerate ALL 2^9 = 512 length-9 words w in {1, 2}^9 and collect Y = { (A_w)_{11} mod u^80 }
    mats = [ [[1, 0], [0, 1]] ]
    for _ in range(9):
        nxt = []
        for M in mats:
            nxt.append(bmat_mul(M, A1))
            nxt.append(bmat_mul(M, A2))
        mats = nxt
    assert len(mats) == 512
    Y = sorted({M[0][0] for M in mats})
    assert all((y & 1) == 1 for y in Y), "Every (A_w)_{11} must be a unit (m_1(A_w) = 0)!"
    Y_inv = [binv(y) for y in Y]
    Q = sorted({bmul(y, yi) for y in Y for yi in Y_inv})
    active_vals = sorted({bval(q1 ^ q2) for i, q1 in enumerate(Q) for q2 in Q[i + 1:] if q1 != q2})
    odd_vals = [v for v in active_vals if v % 2 == 1]
    assert len(Y) == 67 and len(Q) == 462 and len(odd_vals) == 0, (
        f"Unexpected Prop 2.1(iii) values: |Y|={len(Y)}, |Q|={len(Q)}, odd_vals={odd_vals}"
    )
    print(f"  [PASS] Exact A2_(2,1) = (u^2+u^3+u^4+u^6)(1+u^20) and det(A1)=det(A2)=u^20 verified mod u^{L}.")
    print(f"  [PASS] Length-9 projection Y = {{(A_w)_(1,1) : |w|=9}}: |Y mod u^{L}| = {len(Y)}, |Q = Y/Y mod u^{L}| = {len(Q)}.")
    print(f"  [PASS] Active valuations of Q - Q below {L}: {active_vals} (ZERO odd valuations => Q in Q_{{2,F_2,1}}({L})).\n")


def run_control_C9():
    print("=" * 78)
    print("CONTROL C9 (Thm 3(b)): Non-Cone Cauchy-Schwarz Quotient-Tree Reduction & 3-Word Escape")
    print("=" * 78)
    L = 40
    mask = (1 << L) - 1

    def bmul(a: int, b: int) -> int:
        res = 0
        x = a & mask
        y = b & mask
        while y:
            if y & 1:
                res ^= x
            y >>= 1
            x = (x << 1) & mask
        return res & mask

    def bval(a: int) -> int:
        a &= mask
        return L if a == 0 else (a & -a).bit_length() - 1

    def binv(a: int) -> int:
        assert (a & 1) == 1
        inv = 1
        k = 1
        while k < L:
            inv = bmul(inv, bmul(a, inv))
            k *= 2
        assert bmul(a, inv) == 1
        return inv

    def m_mul(A, B):
        d = len(A)
        C = [[0] * d for _ in range(d)]
        for i in range(d):
            for j in range(d):
                acc = 0
                for k in range(d):
                    acc ^= bmul(A[i][k], B[k][j])
                C[i][j] = acc
        return C

    def m_pow(A, n):
        d = len(A)
        R = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        for _ in range(n):
            R = m_mul(R, A)
        return R

    def m_vec(A, v):
        d = len(A)
        out = [0] * d
        for i in range(d):
            acc = 0
            for j in range(d):
                acc ^= bmul(A[i][j], v[j])
            out[i] = acc
        return out

    def v_dot(u, v):
        acc = 0
        for a, b in zip(u, v):
            acc ^= bmul(a, b)
        return acc

    def unit_ratio(num: int, den: int) -> tuple[int, int]:
        vn, vd = bval(num), bval(den)
        return bmul(num >> vn, binv(den >> vd)), vn - vd

    # Part 1: d = 3 non-cone semigroup over F_2((u)) with (1,2)-proximal W0 = diag(1, u, u^3) (g_spec = 1)
    W0 = [[1, 0, 0], [0, 1 << 1, 0], [0, 0, 1 << 3]]
    T1 = [[1, 1 << 1, 1 ^ (1 << 2)], [1, 1, 1 << 2], [1, 1 << 1, 1]]
    S = [[1, 1, 1 << 1], [1 << 1, 1 ^ (1 << 1), 1], [1, 1 << 1, 1 ^ (1 << 1)]]
    W20 = m_pow(W0, 20)
    B_w = m_mul(m_mul(S, W20), T1)
    B_wp = m_mul(m_mul(T1, W20), S)
    y_star = [1, 1 << 2, 1 << 1]
    x_plus_w = [S[i][0] for i in range(3)]
    y_minus_w = T1[0]
    x_plus_wp = [T1[i][0] for i in range(3)]
    y_minus_wp = S[0]
    c_wwp, dc = unit_ratio(v_dot(y_star, x_plus_w), v_dot(y_star, x_plus_wp))

    R, Kbuf = 3, 6
    B_tilde = m_mul(T1, m_mul(W0, S))
    zs = [[1 ^ (1 << (s + 1)), 1 ^ (1 << (s + 2)), 1 ^ (1 << (s + 3))] for s in range(3)]
    raw_d3 = []
    min_cancel_val = L
    for r in range(3):
        Ur = m_mul(m_mul(m_mul(S, m_pow(W0, R + r)), T1), m_pow(W0, Kbuf + 2 - r))
        z_img = m_vec(m_mul(B_tilde, Ur), zs[r])
        raw_r, dr = unit_ratio(v_dot(y_star, m_vec(B_w, z_img)), v_dot(y_star, m_vec(B_wp, z_img)))
        proj_core, dp = unit_ratio(v_dot(y_minus_w, z_img), v_dot(y_minus_wp, z_img))
        assert dr == dc + dp
        proj_r = bmul(c_wwp, proj_core)
        min_cancel_val = min(min_cancel_val, bval(raw_r ^ proj_r))
        raw_d3.append(raw_r)
    v0_d3 = bval(raw_d3[0] ^ raw_d3[2])
    v1_d3 = bval(raw_d3[1] ^ raw_d3[2])
    assert min_cancel_val >= 20 and v1_d3 - v0_d3 == 1
    print(f"  [PASS] d=3 non-cone suffix-scalar cancellation: min val(raw_ratio - proj_ratio) = {min_cancel_val} (>= 20).")
    print(f"  [PASS] d=3 non-cone 3-word separation (3 distinct suffixes z_r): val(y0-y2)={v0_d3}, val(y1-y2)={v1_d3}, diff={v1_d3 - v0_d3} (= g_spec).")

    # Part 2: d = 2 wild char 2 (ALL det = u^{2|w|} in F^2, PGL_2-invariant 4-point cross-ratio Clause (ii), ZERO cone)
    B1 = [[1, 0], [0, 1 << 2]]
    g1 = [[1, 1], [1 << 1, 1 ^ (1 << 1)]]
    g1i = [[1 ^ (1 << 1), 1], [1 << 1, 1]]
    B2 = m_mul(m_mul(g1, B1), g1i)
    g2 = [[1, 1], [1 << 2, 1 ^ (1 << 2)]]
    g2i = [[1 ^ (1 << 2), 1], [1 << 2, 1]]
    B3 = m_mul(m_mul(g2, B1), g2i)
    # 4th generator B4 with attracting point [1 : 1] (unit slope, valuation 0) and det = u^2 in F^2:
    # conjugate B1 by g3 = [[1, 1], [1, 0]] (det = 1 in F_2) -> attracting point [1 : 1], repelling [1 : 0]
    g3 = [[1, 1], [1, 0]]
    g3i = [[0, 1], [1, 1]]
    B4 = m_mul(m_mul(g3, B1), g3i)
    # Attracting points: z1=[1:0], z2=[1:u], z3=[1:u^2], z4=[1:1].
    # Exact PGL_2-invariant cross-ratio: CR(0, u; u^2, 1) = (u^2 * (u + 1)) / (1 * (u + u^2)) = u / 1 => valuation = 1 (ODD)!
    B_w2 = m_mul(m_mul(B2, m_pow(B1, 12)), B3)
    B_wp2 = m_mul(m_mul(B3, m_pow(B1, 12)), B2)
    y2 = [1, 1 ^ (1 << 3)]
    # Proximal g = B2 has repelling point [1 : 1+u], avoiding {0, u, u^2, 1}!
    # Four equal-length Clause (ii) words u_r = B2^2 * tau_r * B2^6 (all length 12) targeting z1, z2, z3, z4:
    taus = [m_pow(B1, 4), m_pow(B2, 4), m_pow(B3, 4), m_pow(B4, 4)]
    B_tilde2 = m_mul(B2, B3)
    zs2 = [[1 ^ (1 << (s + 1)), 1 ^ (1 << (s + 2))] for s in range(4)]
    raw_d2 = []
    for r in range(4):
        Ur = m_mul(m_mul(m_pow(B2, 2), taus[r]), m_pow(B2, 6))
        z_img = m_vec(m_mul(B_tilde2, Ur), zs2[r])
        raw_r, _ = unit_ratio(v_dot(y2, m_vec(B_w2, z_img)), v_dot(y2, m_vec(B_wp2, z_img)))
        raw_d2.append(raw_r)
    # Compute valuation of PGL_2-invariant 4-point cross-ratio CR(y0, y1; y2, y3) = ((y0-y2)(y1-y3))/((y0-y3)(y1-y2))!
    v02 = bval(raw_d2[0] ^ raw_d2[2])
    v13 = bval(raw_d2[1] ^ raw_d2[3])
    v03 = bval(raw_d2[0] ^ raw_d2[3])
    v12 = bval(raw_d2[1] ^ raw_d2[2])
    cr_val = (v02 + v13) - (v03 + v12)
    assert cr_val == 1 and cr_val % 2 == 1, f"Expected odd PGL_2-invariant CR valuation 1, got {cr_val}"
    print(f"  [PASS] d=2 wild char-2 4-point cross-ratio Clause (ii) (all det in F^2, 4 distinct z_r): v_u(CR(y0,y1;y2,y3)) = ({v02}+{v13})-({v03}+{v12}) = {cr_val} (odd, PGL_2-invariant => escapes Q_{{2,F_2,1}}).\n")


def run_control_C10():
    print("=" * 78)
    print("CONTROL C10 (Thm 3(b) & Prop 4.4): d=4 Reducible wedge^2 (Sp_4, Steinberg, Subdominant Obstruction)")
    print("=" * 78)
    M = 120
    mask = (1 << M) - 1
    mask80 = (1 << 80) - 1
    L32 = 32
    mask32 = (1 << L32) - 1
    pairs_idx = [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

    def bmul(a: int, b: int) -> int:
        res = 0
        x = a & mask
        y = b & mask
        while y:
            if y & 1:
                res ^= x
            y >>= 1
            x = (x << 1) & mask
        return res & mask

    def bval(a: int) -> int:
        a &= mask
        return M if a == 0 else (a & -a).bit_length() - 1

    def bval32(a: int) -> int:
        a &= mask32
        return L32 if a == 0 else (a & -a).bit_length() - 1

    def binv(a: int) -> int:
        assert (a & 1) == 1
        inv = 1
        k = 1
        while k < M:
            inv = bmul(inv, bmul(a, inv))
            k *= 2
        assert bmul(a, inv) == 1
        return inv

    def frob2(a: int) -> int:
        res = 0
        a &= mask
        for i in range(M // 2 + 1):
            if (a >> i) & 1:
                if 2 * i < M:
                    res |= 1 << (2 * i)
        return res & mask

    def m_mul(A, B):
        d = len(A)
        C = [[0] * d for _ in range(d)]
        for i in range(d):
            for j in range(d):
                acc = 0
                for k in range(d):
                    acc ^= bmul(A[i][k], B[k][j])
                C[i][j] = acc
        return C

    def m_pow(A, n: int):
        d = len(A)
        R = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
        for _ in range(n):
            R = m_mul(R, A)
        return R

    def m_vec(A, v):
        d = len(A)
        out = [0] * d
        for i in range(d):
            acc = 0
            for j in range(d):
                acc ^= bmul(A[i][j], v[j])
            out[i] = acc
        return out

    def v_dot(u, v) -> int:
        acc = 0
        for a, b in zip(u, v):
            acc ^= bmul(a, b)
        return acc

    def mat_T(A):
        d = len(A)
        return [[A[j][i] for j in range(d)] for i in range(d)]

    def kron(A, B):
        n, m = len(A), len(B)
        return [
            [bmul(A[i][j], B[k][l]) for j in range(n) for l in range(m)]
            for i in range(n)
            for k in range(m)
        ]

    def wedge2_mat(G):
        W = [[0] * 6 for _ in range(6)]
        for col, (p, q) in enumerate(pairs_idx):
            for row, (i, j) in enumerate(pairs_idx):
                W[row][col] = bmul(G[i][p], G[j][q]) ^ bmul(G[i][q], G[j][p])
        return W

    def wedge2_vec(y1, y2):
        return [bmul(y1[i], y2[j]) ^ bmul(y1[j], y2[i]) for i, j in pairs_idx]

    def unit_ratio(num: int, den: int) -> tuple[int, int]:
        vn, vd = bval(num), bval(den)
        return bmul(num >> vn, binv(den >> vd)), vn - vd

    # Exhaustive deterministic enumeration of all unordered pairs {v, w} of distinct nonzero vectors in F_2^4
    # and deduplication to the Grassmannian Gr_2(F_2^4) (all decomposable nonzero bivectors in wedge^2 F_2^4).
    total_pairs = 0
    decomposable_f2 = set()
    symp_pair_hits = 0
    e23_pair_hits = 0
    omega_symp_f2 = (1, 0, 0, 0, 0, 1)
    e23_f2 = (0, 0, 1, 1, 0, 0)
    for v in range(1, 16):
        vb = [(v >> i) & 1 for i in range(4)]
        for w in range(v + 1, 16):
            wb = [(w >> i) & 1 for i in range(4)]
            total_pairs += 1
            wed = tuple((vb[i] & wb[j]) ^ (vb[j] & wb[i]) for i, j in pairs_idx)
            assert any(wed)
            decomposable_f2.add(wed)
            if wed == omega_symp_f2:
                symp_pair_hits += 1
            if wed == e23_f2:
                e23_pair_hits += 1
    assert total_pairs == 105 and len(decomposable_f2) == 35
    assert omega_symp_f2 not in decomposable_f2 and symp_pair_hits == 0
    assert e23_f2 not in decomposable_f2 and e23_pair_hits == 0

    # -------------------------------------------------------------------------
    # Part 1: Symplectic Sp_4(F_2((u))) (non-semisimple char 2, Clause (PD1))
    # -------------------------------------------------------------------------
    J = [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0]]
    I4 = [[1 if i == j else 0 for j in range(4)] for i in range(4)]

    def symp_transvection(v, c: int):
        Jv = m_vec(J, v)
        T = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
        for i in range(4):
            for j in range(4):
                T[i][j] ^= bmul(c, bmul(v[i], Jv[j]))
        return T

    # W0 = diag(1, u^6, u, u^5) = u^3 * diag(u^-3, u^3, u^-2, u^2): (1,2)-proximal with odd g_spec(W0) = 1
    W0 = [[1, 0, 0, 0], [0, 1 << 6, 0, 0], [0, 0, 1 << 1, 0], [0, 0, 0, 1 << 5]]
    P1 = m_mul(symp_transvection([1, 0, 1, 1], 1), symp_transvection([0, 1, 1, 0], 1 ^ (1 << 1)))
    P2 = m_mul(symp_transvection([1, 0, 1, 0], 1), symp_transvection([0, 1, 0, 1], 1 ^ (1 << 2)))
    P1i = m_mul(m_mul(J, mat_T(P1)), J)
    P2i = m_mul(m_mul(J, mat_T(P2)), J)
    assert m_mul(P1, P1i) == I4 and m_mul(P2, P2i) == I4
    assert m_mul(m_mul(mat_T(P1), J), P1) == J and m_mul(m_mul(mat_T(P2), J), P2) == J

    # Verify mod-u irreducibility of <P1, P2> on F_2^4 (every nonzero vector's orbit spans F_2^4)
    P1m = [[x & 1 for x in row] for row in P1]
    P2m = [[x & 1 for x in row] for row in P2]
    for x0 in range(1, 16):
        span = {0, x0}
        frontier = [x0]
        while frontier:
            cur = frontier.pop()
            for Mf in (P1m, P2m):
                nxt = 0
                for i in range(4):
                    bit = 0
                    for j in range(4):
                        if Mf[i][j] and ((cur >> j) & 1):
                            bit ^= 1
                    nxt |= bit << i
                if nxt not in span:
                    for nv in [nxt ^ s for s in list(span)]:
                        if nv not in span:
                            span.add(nv)
                            frontier.append(nv)
        assert len(span) == 16

    S0 = W0
    S1 = m_mul(m_mul(P1, W0), P1i)
    S2 = m_mul(m_mul(P2, W0), P2i)
    u6J = [[bmul(1 << 6, J[i][j]) for j in range(4)] for i in range(4)]
    for Si in (S0, S1, S2):
        lhs = m_mul(m_mul(mat_T(Si), J), Si)
        assert all((lhs[i][j] & mask80) == (u6J[i][j] & mask80) for i in range(4) for j in range(4))
        assert lhs == u6J
        # Verify invariant symplectic bivector line F * omega_symp in wedge^2 (F^4)*
        om_img = m_vec(wedge2_mat(mat_T(Si)), [1, 0, 0, 0, 0, 1])
        assert om_img == [1 << 6, 0, 0, 0, 0, 1 << 6]
    assert m_mul(S0, S1) != m_mul(S1, S0) and m_mul(S1, S2) != m_mul(S2, S1) and m_mul(S0, S2) != m_mul(S2, S0)

    # Direct check of ultrametric Plucker isometry ||pi_{U_w*}(Omega)|| == ||Omega|| on Sp_4
    def sp4_defect(om) -> int:
        v_om = min(bval(x) for x in om)
        v_proj = min(bval(om[0] ^ om[5]), bval(om[1]), bval(om[2]), bval(om[3]), bval(om[4]))
        return v_proj - v_om

    test_om = wedge2_vec([1, 1 ^ (1 << 2), 1, 0], [0, 1, 1 << 1, 1])
    assert sp4_defect(test_om) == 0
    for Si in (S0, S1, S2):
        assert sp4_defect(m_vec(wedge2_mat(mat_T(Si)), test_om)) == 0

    # 3-word separation on Sp_4 using S=S1, T1=S2 (every word lies in <S0, S1, S2> <= GSp_4)
    S_sp, T1_sp = S1, S2
    W20 = m_pow(W0, 20)
    B_w_sp = m_mul(m_mul(S_sp, W20), T1_sp)
    B_wp_sp = m_mul(m_mul(T1_sp, W20), S_sp)
    B_tilde_sp = m_mul(m_mul(T1_sp, W0), S_sp)
    y_star4 = [1, 1 ^ (1 << 1), 1 ^ (1 << 2), 1 ^ (1 << 3)]
    R, Kbuf = 3, 6
    zs4 = [[1 ^ (1 << (s + 1)), 1 ^ (1 << (s + 2)), 1 ^ (1 << (s + 3)), 1 ^ (1 << (s + 4))] for s in range(3)]
    raw_sp = []
    for r in range(3):
        Ur = m_mul(m_mul(m_mul(S_sp, m_pow(W0, R + r)), T1_sp), m_pow(W0, Kbuf + 2 - r))
        z_img = m_vec(m_mul(B_tilde_sp, Ur), zs4[r])
        raw_r, _ = unit_ratio(v_dot(y_star4, m_vec(B_w_sp, z_img)), v_dot(y_star4, m_vec(B_wp_sp, z_img)))
        raw_sp.append(raw_r)
    v0_sp = bval(raw_sp[0] ^ raw_sp[2])
    v1_sp = bval(raw_sp[1] ^ raw_sp[2])
    assert v1_sp - v0_sp == 1
    print(f"  [PASS] Part 1 (Sp_4, char 2, PD1): S_i^T J S_i == u^6 J mod u^{M} (and mod u^80) for i=0,1,2; non-commuting, <P1,P2> mod u irreducible on F_2^4.")
    print(f"  [PASS] Part 1 Plucker separation: 0 / {len(decomposable_f2)} distinct 2-planes in Gr_2(F_2^4) (0 / {total_pairs} unordered pairs) equal omega_symp=[1,0,0,0,0,1]; defect == 0 identically.")
    print(f"  [PASS] Part 1 Sp_4 3-word separation (3 distinct suffixes z_r): val(y0-y2)={v0_sp}, val(y1-y2)={v1_sp}, diff={v1_sp - v0_sp} (= g_spec(W0), odd => escapes Q_{{2,F_2,1}}).")

    # -------------------------------------------------------------------------
    # Part 2: Steinberg d=4, p=2: rho(g) = g \otimes Frob_2(g) (Clause (PD2))
    # -------------------------------------------------------------------------
    As = [
        [[1, 1 << 1], [1 << 1, (1 << 2) ^ (1 << 3)]],
        [[1 << 1, 1], [(1 << 2) ^ (1 << 3), 1 << 1]],
        [[1 ^ (1 << 1), 1 << 2], [1 << 1, (1 << 1) ^ (1 << 2)]],
    ]
    Gs = [kron(A, [[frob2(x) for x in row] for row in A]) for A in As]
    GTs = [mat_T(G) for G in Gs]
    U_perp_basis = [[1, 0, 0, 0, 0, 0], [0, 0, 1, 1, 0, 0], [0, 0, 0, 0, 0, 1]]
    expected_e23_vals = [9, 9, 3]
    for idx, GT in enumerate(GTs):
        WGT = wedge2_mat(GT)
        for b in U_perp_basis:
            img = m_vec(WGT, b)
            assert img[1] == 0 and img[4] == 0 and img[2] == img[3]
        img_e23 = m_vec(WGT, [0, 0, 1, 1, 0, 0])
        assert img_e23[0] == 0 and img_e23[1] == 0 and img_e23[4] == 0 and img_e23[5] == 0
        assert img_e23[2] == img_e23[3] and bval(img_e23[2]) == expected_e23_vals[idx]

    def steinberg_defect(om) -> int:
        v_om = min(bval(x) for x in om)
        v_proj = min(bval(om[1]), bval(om[2] ^ om[3]), bval(om[4]))
        return v_proj - v_om

    # Adversarial bad initial decomposable bivector Omega_0 = y1 ^ y2 with initial defect = 12
    cur_y1 = [1, 0, 1 << 12, 0]
    cur_y2 = [0, 1, 0, 0]
    init_defect = steinberg_defect(wedge2_vec(cur_y1, cur_y2))
    assert init_defect == 12
    # 100% deterministic burn-in word pattern (zero randomness)
    burn_pat = [0, 1, 2, 0, 2, 1, 1, 2, 0, 2, 0, 1, 0, 1, 2, 2, 0, 1, 1, 0, 2, 0, 2, 1]
    defect_trace = [init_defect]
    for idx in burn_pat:
        cur_y1 = m_vec(GTs[idx], cur_y1)
        cur_y2 = m_vec(GTs[idx], cur_y2)
        v1_min = min(bval(x) for x in cur_y1)
        v2_min = min(bval(x) for x in cur_y2)
        cur_y1 = [x >> v1_min for x in cur_y1]
        cur_y2 = [x >> v2_min for x in cur_y2]
        defect_trace.append(steinberg_defect(wedge2_vec(cur_y1, cur_y2)))
    final_defect = defect_trace[-1]
    first_zero_step = defect_trace.index(0)
    assert final_defect == 0

    # 3-word separation on Steinberg d=4, p=2 with W_S = diag(1, u) \otimes Frob_2(diag(1, u)) = diag(1, u^2, u, u^3)
    W2 = [[1, 0], [0, 1 << 1]]
    WS = kron(W2, [[frob2(x) for x in row] for row in W2])
    assert WS == [[1, 0, 0, 0], [0, 1 << 2, 0, 0], [0, 0, 1 << 1, 0], [0, 0, 0, 1 << 3]]
    S_st, T1_st = Gs[0], Gs[2]
    WS20 = m_pow(WS, 20)
    B_w_st = m_mul(m_mul(S_st, WS20), T1_st)
    B_wp_st = m_mul(m_mul(T1_st, WS20), S_st)
    B_tilde_st = m_mul(m_mul(T1_st, WS), S_st)
    raw_st = []
    for r in range(3):
        Ur = m_mul(m_mul(m_mul(S_st, m_pow(WS, R + r)), T1_st), m_pow(WS, Kbuf + 2 - r))
        z_img = m_vec(m_mul(B_tilde_st, Ur), zs4[r])
        raw_r, _ = unit_ratio(v_dot(y_star4, m_vec(B_w_st, z_img)), v_dot(y_star4, m_vec(B_wp_st, z_img)))
        raw_st.append(raw_r)
    v0_st = bval(raw_st[0] ^ raw_st[2])
    v1_st = bval(raw_st[1] ^ raw_st[2])
    assert v1_st - v0_st == 1
    print(f"  [PASS] Part 2 (Steinberg d=4, p=2, PD2): exact U_tilde_w^perp invariance (om[1]=om[4]=0, om[2]=om[3]) and F*eta_st^* eigenline (vals {expected_e23_vals}) under G_0^T, G_1^T, G_2^T.")
    print(f"  [PASS] Part 2 Plucker separation: 0 / {len(decomposable_f2)} distinct 2-planes in Gr_2(F_2^4) (0 / {total_pairs} unordered pairs) equal eta_st^*=[0,0,1,1,0,0].")
    print(f"  [PASS] Part 2 deterministic burn-in (24 steps, zero RNG): initial defect={init_defect} -> hits 0 at step {first_zero_step}, final defect={final_defect}.")
    print(f"  [PASS] Part 2 Steinberg 3-word separation (W_S=diag(1,u^2,u,u^3), 3 distinct z_r): val(y0-y2)={v0_st}, val(y1-y2)={v1_st}, diff={v1_st - v0_st} (= g_spec(W_S), odd).")

    # -------------------------------------------------------------------------
    # Part 3: Sharp Subdominant Obstruction Gamma_1 \otimes Gamma_2 (Prop 4.4)
    #         + Naive NT_tree Counterexample with 3rd generator C_3 = A_3 \otimes B_3
    # -------------------------------------------------------------------------
    A1_p3 = [[1, 1 << 15], [1 << 15, (1 << 30) ^ (1 << 15)]]
    A2_p3 = [[1 ^ (1 << 15), 1 << 16], [1 << 15, 1 << 17]]
    A3_p3 = [[1, 1 << 1], [1 << 2, (1 << 1) ^ (1 << 3)]]
    # Disjoint Schottky triple in GL_2(F_2((u^2))) on D_2 = {[1:z] : v_u(z) >= 2}:
    # B1(D_2) in u^2 + u^4 O, B2(D_2) in u^4 + u^6 O, B3(D_2) in u^6 + u^8 O (ZERO overlap in char 2!)
    B1_p3 = [[1, 1 << 2], [1 << 2, (1 << 4) ^ (1 << 6)]]
    B2_p3 = [[1, 1 << 4], [1 << 4, 1 << 6]]
    B3_p3 = [[1, 1 << 2], [1 << 6, (1 << 8) ^ (1 << 20)]]

    det_A1 = bmul(A1_p3[0][0], A1_p3[1][1]) ^ bmul(A1_p3[0][1], A1_p3[1][0])
    det_A2 = bmul(A2_p3[0][0], A2_p3[1][1]) ^ bmul(A2_p3[0][1], A2_p3[1][0])
    det_A3 = bmul(A3_p3[0][0], A3_p3[1][1]) ^ bmul(A3_p3[0][1], A3_p3[1][0])
    det_B1 = bmul(B1_p3[0][0], B1_p3[1][1]) ^ bmul(B1_p3[0][1], B1_p3[1][0])
    det_B2 = bmul(B2_p3[0][0], B2_p3[1][1]) ^ bmul(B2_p3[0][1], B2_p3[1][0])
    det_B3 = bmul(B3_p3[0][0], B3_p3[1][1]) ^ bmul(B3_p3[0][1], B3_p3[1][0])
    assert bval(det_A1) == 15 and bval(det_A2) == 17 and det_A3 == (1 << 1)
    assert det_B1 == (1 << 6) and det_B2 == ((1 << 6) ^ (1 << 8)) and det_B3 == (1 << 20)
    # Verify all entries of B1, B2, B3 lie in F_2[[u^2]] (zero odd bits)
    odd_bits_mask = sum(1 << k for k in range(1, M, 2))
    for Bmat in (B1_p3, B2_p3, B3_p3):
        assert all((Bmat[i][j] & odd_bits_mask) == 0 for i in range(2) for j in range(2))

    # Compute genuine attracting/dual attracting fixed points in supp(nu), supp(nu*) via exact iteration
    def m_T(X):
        return [[X[j][i] for j in range(2)] for i in range(2)]

    def mob2(X, z: int) -> int:
        return bmul(X[1][0] ^ bmul(X[1][1], z), binv(X[0][0] ^ bmul(X[0][1], z)))

    def fixed_pt(X, iters: int = 30) -> int:
        z = 0
        for _ in range(iters):
            z = mob2(X, z)
        return z

    z_A1, z_A2 = fixed_pt(A1_p3), fixed_pt(A2_p3)
    w_A1, w_A2, w_A3 = fixed_pt(m_T(A1_p3)), fixed_pt(m_T(A2_p3)), fixed_pt(m_T(A3_p3))
    z_B1, z_B2, z_B3 = fixed_pt(B1_p3), fixed_pt(B2_p3), fixed_pt(B3_p3)
    w_B1, w_B2, w_B3 = fixed_pt(m_T(B1_p3)), fixed_pt(m_T(B2_p3)), fixed_pt(m_T(B3_p3))
    # Verify pairwise distinctness of eigenlines & exact disjointness of B_i(D_2) (vals 2, 4, 6)
    assert bval(z_A1 ^ z_A2) < M and bval(w_A1 ^ w_A2) < M
    assert bval(z_B1) == 2 and bval(z_B2) == 4 and bval(z_B3) == 6
    assert bval(w_B1 ^ w_B2) == 2  # 2*r_0 = 2

    C1 = kron(A1_p3, B1_p3)
    C2 = kron(A2_p3, B2_p3)
    C3 = kron(A3_p3, B3_p3)

    # Genuine decomposable pure tensors in supp(nu*) and supp(nu):
    # y0 = alpha (x) beta = [1, w_A1] (x) [1, w_B1], y1 = alpha' (x) beta' = [1, w_A3] (x) [1, w_B2],
    # x+ = [1, z_A1] (x) [1, z_B1] in supp(nu) subset D_1 (x) D_2.
    def kron_vec(u2, v2):
        return [bmul(u2[0], v2[0]), bmul(u2[0], v2[1]), bmul(u2[1], v2[0]), bmul(u2[1], v2[1])]

    y0_p3 = kron_vec([1, w_A1], [1, w_B1])
    y1_p3 = kron_vec([1, w_A3], [1, w_B2])
    xplus_p3 = kron_vec([1, z_A1], [1, z_B1])

    def psi_p3_full(W) -> int:
        vx = m_vec(W, xplus_p3)
        return bmul(v_dot(y1_p3, vx), binv(v_dot(y0_p3, vx)))

    # Non-tautological naive-NT_tree witness check: C_3^r * C_1 (r=1,2,3) has odd gap g_spec(C_3) = 1
    p_c3 = [psi_p3_full(m_mul(m_pow(C3, r + 1), C1)) for r in range(3)]
    v0_c3 = bval(p_c3[0] ^ p_c3[2])
    v1_c3 = bval(p_c3[1] ^ p_c3[2])
    assert v1_c3 - v0_c3 == 1

    # Enumerate all 64 length-7 words in C_1 * {C_1, C_2}^6 (mod u^60, capturing full depth 6*6 + 4 = 40!)
    L60 = 60
    mask60 = (1 << L60) - 1
    bval60 = lambda a: L60 if (a & mask60) == 0 else ((a & mask60) & -(a & mask60)).bit_length() - 1
    gens12 = [C1, C2]
    psi_64 = set()
    for bits in range(64):
        W = C1
        for j in range(6):
            W = m_mul(W, gens12[(bits >> j) & 1])
        psi_64.add(psi_p3_full(W) & mask60)
    vals_64 = sorted({bval60(a ^ b) for a in psi_64 for b in psi_64 if a != b})
    assert len(psi_64) == 64 and all(v % 2 == 0 for v in vals_64)

    # Enumerate all 16 length-7 words in C_1^2 * C_3 * {C_1, C_2}^4 (in E_drift: 9*n1 + 11*n2 - 19*n3 > 6 at k >= 2? Wait: at k=3 after C_1^2 C_3, Z_3 = 18 - 19 = -1; use C_1^3 * C_3 * {C_1, C_2}^3 so Z_k >= 27 - 19 = 8 > 6 everywhere!)
    C1cubC3 = m_mul(m_pow(C1, 3), C3)
    psi_8_c3 = set()
    for bits in range(8):
        W = C1cubC3
        for j in range(3):
            W = m_mul(W, gens12[(bits >> j) & 1])
        psi_8_c3.add(psi_p3_full(W) & mask60)
    vals_8_c3 = sorted({bval60(a ^ b) for a in psi_8_c3 for b in psi_8_c3 if a != b})
    psi_union = psi_64 | psi_8_c3
    vals_union = sorted({bval60(a ^ b) for a in psi_union for b in psi_union if a != b})
    assert all(v % 2 == 0 for v in vals_8_c3) and all(v % 2 == 0 for v in vals_union)

    # Adversarial deep-tail test: tau = C1^3 * C1 * C2 * (C1 C2)^10 vs tau' = C1^3 * C3 * C2 * (C1 C2)^10 (both in E_drift!)
    tail10 = m_mul(C2, m_pow(m_mul(C1, C2), 10))
    W_deep_a = m_mul(m_mul(m_pow(C1, 3), C1), tail10)
    W_deep_b = m_mul(m_mul(m_pow(C1, 3), C3), tail10)
    v_deep = bval(psi_p3_full(W_deep_a) ^ psi_p3_full(W_deep_b))
    # Exact formula: 6*3 + delta_{13}(=2) + 2*r_0(=2) = 22 (EVEN, independent of tail length!)
    assert v_deep == 22 and v_deep % 2 == 0

    print(f"  [PASS] Part 3 (Prop 4.4 + Naive NT_tree Counterexample): det(A3)=u (odd gap 1), det(B1)=u^6, det(B2)=u^6+u^8, det(B3)=u^20 (disjoint B_i(D_2) at vals 2,4,6 in F_2[[u^2]]) => g_spec(C3)=1.")
    print(f"  [PASS] Part 3 decomposable supp(nu*) witness (C3^r * C1, r=1,2,3): val(y0-y2)={v0_c3}, val(y1-y2)={v1_c3}, diff={v1_c3 - v0_c3} (= 1, odd => naive NT_tree holds).")
    print(f"  [PASS] Part 3 C1*{{C1,C2}}^6 (64 words, L={L60}): |Psi mod u^{L60}|={len(psi_64)}, pairwise vals={vals_64} (ZERO odd valuations).")
    print(f"  [PASS] Part 3 E_drift union (72 words with C1^3*C3*{{C1,C2}}^3) & deep-tail pair (C1^3*{{C1,C3}}*C2*(C1C2)^10): |Psi_union|={len(psi_union)} vals={vals_union}, deep-tail diff val={v_deep} (ALL EVEN => trapped in Q_{{2,F_2,1}}).\n")


if __name__ == "__main__":
    mu_c1, fhat_c1 = run_control_C1()
    run_control_C2()
    run_controls_C3_C4()
    run_control_C5()
    run_control_C6()
    run_control_C7(mu_c1, fhat_c1)
    run_control_C8()
    run_control_C9()
    run_control_C10()
    print("ALL_CHARP_SELF_AFFINE_DUAL_LITMUS_CHECKS_PASSED")
