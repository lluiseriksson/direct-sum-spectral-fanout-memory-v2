"""
Deterministic numerical stress-test campaign and vector PDF figure generator for:
  "Exact Memory of Direct-Sum Spectral Fan-Out:
   Generic Maximality, Colliding Targets, and the Three-Line Phase Diagram"
  (AIRR ARR-2026-33BE6K3HW78F4T7F, v2)

Strictly separated from the AST-audited zero-float exact symbolic verifier
(`src/verify_exact_sympy.py`). All parameters, seeds, noise models, shift rules,
and tolerances are fully documented and frozen into `artifacts/campaign_summary.json`.
"""

from __future__ import annotations

import json
from pathlib import Path
from typing import Dict, List, Tuple

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
import numpy as np
from scipy.optimize import minimize_scalar


SEED = 20261205


def haar_isometry(rng: np.random.Generator, N: int, k: int) -> np.ndarray:
    """Draw a Haar-distributed isometric frame W in C^{N x k} via QR with positive R-diagonal."""
    Z = rng.standard_normal((N, k)) + 1j * rng.standard_normal((N, k))
    Q, R = np.linalg.qr(Z)
    diag = np.diag(R)
    phases = np.where(np.abs(diag) > 0, diag / np.abs(diag), 1.0)
    return Q * phases[np.newaxis, :]


def sample_separated_nodes(
    rng: np.random.Generator, L: int, min_gap: float = 0.15
) -> np.ndarray:
    """Sample L distinct unit-circle nodes with pairwise chordal distance >= min_gap."""
    for _ in range(10000):
        angles = np.sort(rng.uniform(0.0, 2.0 * np.pi, size=L))
        nodes = np.exp(1j * angles)
        dists = np.abs(nodes[:, None] - nodes[None, :]) + 10.0 * np.eye(L)
        if np.min(dists) >= min_gap:
            return nodes
    raise RuntimeError("Failed to sample separated nodes")


def offdiag_pick_blocks(
    nodes: np.ndarray, frames: List[np.ndarray]
) -> Tuple[np.ndarray, np.ndarray, np.ndarray]:
    """Compute A0, B0, and full block Gram matrix G for boundary subspace data."""
    L = len(nodes)
    k = frames[0].shape[1]
    m = (L - 1) * k
    W = np.hstack(frames)
    G = W.conj().T @ W
    A0 = np.zeros((m, m), dtype=np.complex128)
    B0 = np.zeros((m, k), dtype=np.complex128)
    Ik = np.eye(k, dtype=np.complex128)
    for i in range(L - 1):
        for j in range(L - 1):
            if i != j:
                denom = 1.0 - np.conj(nodes[i]) * nodes[j]
                A0[i * k : (i + 1) * k, j * k : (j + 1) * k] = (
                    Ik - frames[i].conj().T @ frames[j]
                ) / denom
        denom_L = 1.0 - np.conj(nodes[i]) * nodes[L - 1]
        B0[i * k : (i + 1) * k, :] = (
            Ik - frames[i].conj().T @ frames[L - 1]
        ) / denom_L
    # Enforce exact Hermitian symmetry numerically
    A0 = 0.5 * (A0 + A0.conj().T)
    return A0, B0, G


def optimal_delay_shift(A0: np.ndarray, B0: np.ndarray) -> Tuple[float, float]:
    """Find t_min = -lambda_min(A0) and the unique strictly convex minimizer t* of tr(P(t))."""
    m = A0.shape[0]
    eigs, V = np.linalg.eigh(A0)
    t_min = float(max(0.0, -eigs[0]))
    C = V.conj().T @ B0
    weights = np.sum(np.abs(C) ** 2, axis=1)
    if float(np.sum(weights)) <= 1e-30:
        return t_min, t_min + 1.0

    def obj(t: float) -> float:
        return float(m * t + np.sum(weights / (t + eigs)))

    upper = t_min + max(2.0, 4.0 * (np.linalg.norm(A0, 2) + np.linalg.norm(B0, 2) + 1.0))
    res = minimize_scalar(obj, bounds=(t_min + 1e-6, upper), method="bounded")
    return t_min, float(res.x)


def zero_schur_completion(
    A0: np.ndarray, B0: np.ndarray, shift_t: float
) -> Tuple[np.ndarray, np.ndarray]:
    """Build P(t) = [Q, B0; B0*, B0* Q^{-1} B0] with Q = t I + A0."""
    m = A0.shape[0]
    Q = shift_t * np.eye(m, dtype=np.complex128) + A0
    Qinv_B0 = np.linalg.solve(Q, B0)
    P_LL = B0.conj().T @ Qinv_B0
    P_LL = 0.5 * (P_LL + P_LL.conj().T)
    P = np.block([[Q, B0], [B0.conj().T, P_LL]])
    P = 0.5 * (P + P.conj().T)
    return P, Q


def synthesize_unitary_colligation(
    nodes: np.ndarray,
    frames: List[np.ndarray],
    X: np.ndarray,
    P: np.ndarray,
    rank_q: int,
) -> Tuple[np.ndarray, np.ndarray, np.ndarray, np.ndarray, np.ndarray]:
    """Lurking-isometry unitary colligation synthesis from rank-q PSD completion P."""
    L = len(nodes)
    N, k = X.shape
    eigs, U_p = np.linalg.eigh(P)
    idx = np.argsort(eigs)[::-1][:rank_q]
    eigs_pos = np.maximum(eigs[idx], 0.0)
    F = (np.sqrt(eigs_pos)[:, None]) * U_p[:, idx].conj().T  # q x (Lk)

    # Build domain M_in = [zeta_i F_i; X] and range M_out = [F_i; W_i] of size (q+N) x (Lk)
    M_in_cols = []
    M_out_cols = []
    for i in range(L):
        Fi = F[:, i * k : (i + 1) * k]
        M_in_cols.append(np.vstack([nodes[i] * Fi, X]))
        M_out_cols.append(np.vstack([Fi, frames[i]]))
    M_in = np.hstack(M_in_cols)
    M_out = np.hstack(M_out_cols)

    # Orthonormal basis for col(M_in) via SVD (preserving exact isometric action)
    u_in, s_in, vh_in = np.linalg.svd(M_in, full_matrices=True)
    tol = 1e-12 * max(1.0, float(s_in[0]))
    r_dom = int(np.sum(s_in > tol))
    Q_dom = u_in[:, :r_dom]
    Q_dom_perp = u_in[:, r_dom:]

    # Image of Q_dom under V0: V0 Q_dom = M_out @ vh_in[:r_dom].H @ diag(1/s_in[:r_dom])
    Q_ran = (M_out @ vh_in[:r_dom, :].conj().T) / s_in[:r_dom][None, :]
    # Complete Q_ran to full unitary basis of C^{q+N}
    u_ran, _, _ = np.linalg.svd(Q_ran, full_matrices=True)
    Q_ran_perp = u_ran[:, r_dom:]

    U = Q_ran @ Q_dom.conj().T + Q_ran_perp @ Q_dom_perp.conj().T
    A = U[:rank_q, :rank_q]
    B = U[:rank_q, rank_q:]
    C = U[rank_q:, :rank_q]
    D = U[rank_q:, rank_q:]
    return U, A, B, C, D


def run_campaign(out_dir: Path) -> Dict[str, object]:
    rng = np.random.default_rng(SEED)
    summary: Dict[str, object] = {
        "seed": SEED,
        "parameters": {
            "block1_trials": 512,
            "block1_L_range": [3, 8],
            "block1_k_range": [1, 3],
            "block1_ambient_rule": "N = L*k + 2",
            "block1_node_min_gap": 0.15,
            "block1_shift_rule": "optimal-delay shift t* = argmin_{t > -lambda_min(A0)} tr(P(t))",
            "block2_collision_fixtures": 20,
            "block2_L": 6,
            "block2_k": 1,
            "block2_N": 7,
            "block2_eps_range": [1e-4, 1e-1],
            "block3_colligations": 6,
            "block4_noisy_trials": 1024,
            "block4_falsification_trials": 64,
            "block4_noise_model": "Hermitian Gaussian Wigner scaled to exact operator norm eps_i",
            "block5_clustered_gaps": [1e-2, 1e-4, 1e-6, 1e-8],
            "block5_stein_tolerance": 1e-11,
        },
    }

    # --- Block 1: 512 arbitrary-node non-orthogonal completions ---
    worst_stein = 0.0
    worst_psd = 0.0
    rank_matches = 0
    for trial in range(512):
        L = 3 + (trial % 6)
        k = 1 + ((trial // 6) % 3)
        N = L * k + 2
        nodes = sample_separated_nodes(rng, L, min_gap=0.15)
        frames = [haar_isometry(rng, N, k) for _ in range(L)]
        A0, B0, G = offdiag_pick_blocks(nodes, frames)
        _, t_star = optimal_delay_shift(A0, B0)
        P, _ = zero_schur_completion(A0, B0, t_star)

        Z = np.diag(np.repeat(nodes, k))
        rhs = np.kron(np.ones((L, L)), np.eye(k)) - G
        stein_res = np.linalg.norm(P - Z.conj().T @ P @ Z - rhs, "fro") / np.linalg.norm(
            rhs, "fro"
        )
        eigs_p = np.linalg.eigvalsh(P)
        psd_viol = max(0.0, float(-np.min(eigs_p))) / float(np.max(eigs_p))
        num_rank = int(np.sum(eigs_p > 1e-10 * float(np.max(eigs_p))))

        worst_stein = max(worst_stein, float(stein_res))
        worst_psd = max(worst_psd, float(psd_viol))
        if num_rank == k * (L - 1):
            rank_matches += 1

    summary["block1_completions"] = {
        "trials": 512,
        "exact_rank_matches": rank_matches,
        "worst_rel_stein_residual": worst_stein,
        "worst_rel_psd_violation": worst_psd,
    }

    # --- Block 2: 20 near-collision fixtures ---
    eps_grid = np.geomspace(1e-4, 1e-1, 20)
    L_col = 6
    N_col = L_col + 1
    nodes_col = np.exp(2j * np.pi * np.arange(L_col) / L_col)
    max_eig_err = 0.0
    col_rank_ok = 0
    for eps in eps_grid:
        frames_col = []
        for i in range(L_col):
            v = np.zeros((N_col, 1), dtype=np.complex128)
            v[0, 0] = 1.0 / np.sqrt(1.0 + eps**2)
            v[i + 1, 0] = eps / np.sqrt(1.0 + eps**2)
            frames_col.append(v)
        A0, B0, G = offdiag_pick_blocks(nodes_col, frames_col)
        eigs_g = np.sort(np.linalg.eigvalsh(G))
        exact_low = (eps**2) / (1.0 + eps**2)
        exact_top = (L_col + eps**2) / (1.0 + eps**2)
        err = max(abs(eigs_g[0] - exact_low), abs(eigs_g[-1] - exact_top))
        max_eig_err = max(max_eig_err, float(err))
        _, t_star = optimal_delay_shift(A0, B0)
        P, _ = zero_schur_completion(A0, B0, t_star)
        eigs_p = np.linalg.eigvalsh(P)
        if int(np.sum(eigs_p > 1e-10 * np.max(eigs_p))) == L_col - 1:
            col_rank_ok += 1

    summary["block2_collisions"] = {
        "fixtures": 20,
        "max_gram_eigenvalue_error": max_eig_err,
        "exact_pick_rank_matches": col_rank_ok,
    }

    # --- Block 3: 6 representative unitary colligations ---
    coll_specs = [
        (3, 1, 4),
        (4, 1, 5),
        (3, 2, 7),
        (4, 2, 9),
        (5, 2, 11),
        (6, 1, 8),
    ]
    coll_table = []
    for L, k, N in coll_specs:
        nodes = sample_separated_nodes(rng, L, min_gap=0.35)
        frames = [haar_isometry(rng, N, k) for _ in range(L)]
        X = np.eye(N, k, dtype=np.complex128)
        A0, B0, _ = offdiag_pick_blocks(nodes, frames)
        t_min, t_star = optimal_delay_shift(A0, B0)
        q = k * (L - 1)
        P, _ = zero_schur_completion(A0, B0, t_star)
        U, A, B, C, D = synthesize_unitary_colligation(nodes, frames, X, P, q)

        unit_err = float(np.linalg.norm(U.conj().T @ U - np.eye(q + N), 2))
        interp_err = 0.0
        for i in range(L):
            Si = D + nodes[i] * C @ np.linalg.solve(np.eye(q) - nodes[i] * A, B)
            interp_err = max(interp_err, float(np.linalg.norm(Si @ X - frames[i], 2)))
        rho_opt = float(np.max(np.abs(np.linalg.eigvals(A))))
        tr_opt = float(np.real(np.trace(P)))

        # Compare against inflated shift t_hi = t_min + 5*(t_star - t_min) + 5
        t_hi = t_min + 5.0 * max(1.0, t_star - t_min) + 5.0
        P_hi, _ = zero_schur_completion(A0, B0, t_hi)
        _, A_hi, _, _, _ = synthesize_unitary_colligation(nodes, frames, X, P_hi, q)
        rho_hi = float(np.max(np.abs(np.linalg.eigvals(A_hi))))
        tr_hi = float(np.real(np.trace(P_hi)))

        coll_table.append(
            {
                "L": L,
                "k": k,
                "N": N,
                "states": q,
                "t_star": round(t_star, 4),
                "interp_err": interp_err,
                "unitarity_err": unit_err,
                "rho_A_opt": round(rho_opt, 4),
                "tr_P_opt": round(tr_opt, 3),
                "rho_A_inflated": round(rho_hi, 4),
                "tr_P_inflated": round(tr_hi, 3),
            }
        )
    summary["block3_colligations"] = coll_table

    # --- Block 4: 1,024 noisy projector-sum trials + 64 falsification trials ---
    ds_certified = 0
    overcertified = 0
    for trial in range(1024):
        L = 3 + (trial % 4)
        k = 1 + ((trial // 4) % 2)
        N = L * k + 2
        is_ds = trial < 512
        if is_ds:
            frames = [haar_isometry(rng, N, k) for _ in range(L)]
            true_r = L * k
        else:
            # Force rank-deficient span by drawing all frames inside a subspace of dim r < Lk
            true_r = int(rng.integers(k, L * k))
            sub_basis = haar_isometry(rng, N, true_r)
            frames = [sub_basis @ haar_isometry(rng, true_r, k) for _ in range(L)]
            # Recompute exact true rank of H
            H_tmp = sum(W @ W.conj().T for W in frames)
            true_r = int(np.sum(np.linalg.eigvalsh(H_tmp) > 1e-10))

        H = sum(W @ W.conj().T for W in frames)
        eigs_H = np.linalg.eigvalsh(H)
        lam_pos_min = float(np.min(eigs_H[eigs_H > 1e-10]))

        eta = 0.0
        H_hat = np.zeros((N, N), dtype=np.complex128)
        for i in range(L):
            E = rng.standard_normal((N, N)) + 1j * rng.standard_normal((N, N))
            Delta = 0.5 * (E + E.conj().T)
            Delta /= np.linalg.norm(Delta, 2)
            scale = float(rng.uniform(0.1, 0.7)) * lam_pos_min / (2.0 * L)
            Delta *= scale
            eps_i = float(np.linalg.norm(Delta, 2))
            eta += eps_i
            H_hat += frames[i] @ frames[i].conj().T + Delta
        H_hat = 0.5 * (H_hat + H_hat.conj().T)
        q_eta = int(np.sum(np.linalg.eigvalsh(H_hat) > eta))
        if q_eta > true_r:
            overcertified += 1
        if is_ds and q_eta == L * k:
            ds_certified += 1

    # 64 falsification trials (true negative perturbation exceeds declared eta)
    falsified_detected = 0
    for trial in range(64):
        L, k, N = 4, 1, 6
        frames = [haar_isometry(rng, N, k) for _ in range(L)]
        H = sum(W @ W.conj().T for W in frames)
        # Subtract 0.5 * v v^* along nullspace vector v of H while declaring eta = 0.1
        eigs_H, V_H = np.linalg.eigh(H)
        v_null = V_H[:, 0:1]
        H_hat = H - 0.5 * (v_null @ v_null.conj().T)
        if float(np.min(np.linalg.eigvalsh(H_hat))) < -0.1:
            falsified_detected += 1

    summary["block4_noisy_certificates"] = {
        "total_trials": 1024,
        "direct_sum_trials": 512,
        "direct_sum_certified": ds_certified,
        "overcertifications": overcertified,
        "falsification_trials": 64,
        "falsification_detected": falsified_detected,
    }

    # --- Block 5: 4 clustered-node fixtures ---
    clustered = []
    base_frames = [haar_isometry(rng, 5, 1) for _ in range(4)]
    for gap in (1e-2, 1e-4, 1e-6, 1e-8):
        nodes_cl = np.array([1.0 + 0j, np.exp(1j * gap), np.exp(2j * np.pi / 3), np.exp(4j * np.pi / 3)])
        A0, B0, G = offdiag_pick_blocks(nodes_cl, base_frames)
        t_min, _ = optimal_delay_shift(A0, B0)
        t_use = t_min + 1.0
        P, _ = zero_schur_completion(A0, B0, t_use)
        Z = np.diag(nodes_cl)
        rhs = np.ones((4, 4)) - G
        stein_res = float(
            np.linalg.norm(P - Z.conj().T @ P @ Z - rhs, "fro") / np.linalg.norm(rhs, "fro")
        )
        eigs_p = np.linalg.eigvalsh(P)
        fp_rank = int(np.sum(eigs_p > 1e-12 * np.max(eigs_p)))
        clustered.append(
            {
                "gap": gap,
                "rel_stein_residual": stein_res,
                "within_tol_1e-11": stein_res < 1e-11,
                "fp_rank": fp_rank,
                "exact_theoretical_rank": 3,
                "norm_P": float(np.max(eigs_p)),
            }
        )
    summary["block5_clustered_nodes"] = clustered

    # Write summary JSON
    art_dir = out_dir / "artifacts"
    art_dir.mkdir(parents=True, exist_ok=True)
    (art_dir / "campaign_summary.json").write_text(
        json.dumps(summary, indent=2), encoding="utf-8"
    )

    # Generate publication-grade vector PDF figures
    fig_dir = out_dir / "figures"
    fig_dir.mkdir(parents=True, exist_ok=True)
    _make_figures(fig_dir, rng)
    return summary


def _make_figures(fig_dir: Path, rng: np.random.Generator) -> None:
    plt.rcParams.update(
        {
            "font.family": "serif",
            "font.size": 9.5,
            "axes.titlesize": 10.5,
            "axes.labelsize": 9.5,
            "legend.fontsize": 8.2,
            "xtick.labelsize": 8.5,
            "ytick.labelsize": 8.5,
            "axes.spines.top": False,
            "axes.spines.right": False,
        }
    )

    # --- Figure 1: Collision discontinuity & Pairwise vs Global scaling ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.3), dpi=300)
    eps = np.geomspace(1e-4, 1e-1, 300)
    overlap = 1.0 / (1.0 + eps**2)
    margin = (eps**2) / (1.0 + eps**2)

    c_blue = "#1b4f72"
    c_red = "#b03a2e"
    c_teal = "#117864"

    l1 = ax1.semilogx(eps, overlap, color=c_blue, lw=2.0, label=r"Pairwise overlap $(1+\varepsilon^2)^{-1}$")
    ax1.set_xlabel(r"Direct-sum opening $\varepsilon$")
    ax1.set_ylabel("Pairwise target overlap", color=c_blue)
    ax1.tick_params(axis="y", labelcolor=c_blue)
    ax1.set_ylim(0.985, 1.002)
    ax1.grid(True, which="major", ls=":", alpha=0.45)

    ax1r = ax1.twinx()
    ax1r.spines["top"].set_visible(False)
    l2 = ax1r.loglog(eps, margin, color=c_red, lw=2.0, ls="--", label=r"Gram margin $\varepsilon^2/(1+\varepsilon^2)$")
    ax1r.set_ylabel("Smallest Gram eigenvalue", color=c_red)
    ax1r.tick_params(axis="y", labelcolor=c_red)
    ax1r.set_ylim(5e-9, 2e-2)

    ax1.text(
        1.4e-4,
        0.9875,
        r"$L=6, k=1$: $d_{\min}(\varepsilon) \equiv 5$ for all $\varepsilon > 0$"
        + "\n"
        + r"drops to $d_{\min}(0) = 0$ at collision",
        fontsize=8.0,
        bbox=dict(boxstyle="round,pad=0.3", fc="#f8f9f9", ec="#abb2b9", lw=0.8),
    )
    lines = l1 + l2
    labels = [ln.get_label() for ln in lines]
    ax1.legend(lines, labels, loc="center left", frameon=True, framealpha=0.92)
    ax1.set_title("(a) Colliding Direct-Sum Family")

    Ls = np.arange(2, 13)
    ax2.plot(Ls, Ls - 1, "o-", color=c_blue, lw=2.0, ms=4.5, label=r"Global $d_{\min}=k(L-1)$ ($k=1$)")
    ax2.plot(Ls, 2 * (Ls - 1), "s--", color=c_teal, lw=1.8, ms=4.2, label=r"Global $d_{\min}=k(L-1)$ ($k=2$)")
    ax2.plot(Ls, np.ones_like(Ls), "^:", color=c_red, lw=1.8, ms=4.5, label=r"Every pair ($k=1$): $d_{\mathrm{pair}} = 1$")
    ax2.set_xlabel(r"Number of frequency nodes $L$")
    ax2.set_ylabel(r"Minimum McMillan degree $d_{\min}$")
    ax2.set_xticks(range(2, 13, 2))
    ax2.set_ylim(0, 24)
    ax2.grid(True, ls=":", alpha=0.45)
    ax2.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax2.set_title(r"(b) Global-to-Pairwise Ratio $L - 1$")

    fig.tight_layout(pad=1.2)
    fig.savefig(fig_dir / "fig1_collision_and_scaling.pdf", bbox_inches="tight")
    plt.close(fig)

    # --- Figure 2: Three-Line Phase Diagram & Bloch-Sphere Latitude Compiler ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.4), dpi=300)

    # Left panel: Clean 2D cross-section / orthographic projection of Bloch sphere latitude circle
    th = np.linspace(0, 2 * np.pi, 300)
    ax1.plot(np.cos(th), np.sin(th), color="#34495e", lw=1.3)
    # Equator dashed
    ax1.plot(np.cos(th), 0.25 * np.sin(th), color="#95a5a6", lw=0.9, ls=":")
    # Latitude circle at height h = 0.45, radius r_lat = sqrt(1 - h^2)
    h = 0.45
    r_lat = np.sqrt(1.0 - h**2)
    ax1.plot(r_lat * np.cos(th), h + 0.22 * r_lat * np.sin(th), color=c_teal, lw=2.0, label=r"Bloch circle $n\cdot p = h$")
    # Three distinct target points on the latitude circle
    angs = [0.25, 2.25, 4.35]
    lbls = [r"$\ell_1 = [\alpha u + \beta\tau_1 v]$", r"$\ell_2$", r"$\ell_3$"]
    offsets = [(0.08, 0.08), (-0.20, 0.10), (-0.18, -0.17)]
    for ang, lb, (dx, dy) in zip(angs, lbls, offsets):
        px = r_lat * np.cos(ang)
        py = h + 0.22 * r_lat * np.sin(ang)
        ax1.plot(px, py, "o", color=c_red, ms=6.0, zorder=5)
        ax1.text(px + dx, py + dy, lb, fontsize=8.3, color="#1c2833")
    # Normal vector n
    ax1.annotate("", xy=(0, 1.12), xytext=(0, h), arrowprops=dict(arrowstyle="->", color=c_blue, lw=1.4))
    ax1.text(0.05, 0.88, r"$n$", color=c_blue, fontsize=9.5)
    ax1.set_xlim(-1.25, 1.38)
    ax1.set_ylim(-1.15, 1.22)
    ax1.set_aspect("equal")
    ax1.axis("off")
    ax1.set_title(r"(a) Degree-1 Bloch Latitude Circle ($L=3$)")
    ax1.legend(loc="lower center", frameon=True, framealpha=0.92)

    # Right panel: Complete Phase Stratification Table / Visual Map for L = 3, k = 1
    ax2.axis("off")
    ax2.set_xlim(0, 10)
    ax2.set_ylim(0, 10)
    boxes = [
        (0.4, 7.2, 9.2, 2.1, "#eafaf1", c_teal, r"$\mathbf{d_{\min} = 0}$  (Coincident stratum, $r = 1$)",
         r"$Y_1 = Y_2 = Y_3$: realized by constant unitary $S(z) \equiv U$."),
        (0.4, 4.1, 9.2, 2.3, "#ebf5fb", c_blue, r"$\mathbf{d_{\min} = 1}$  (Distinct coplanar stratum, $r = 2$)",
         r"$Y_1, Y_2, Y_3$ pairwise distinct in a 2-plane $H$:" + "\n" + r"unique Bloch circle $\Rightarrow$ $S(z) = U\mathrm{diag}(1, b(z), I_{N-2})V$."),
        (0.4, 0.6, 9.2, 2.7, "#fdedec", c_red, r"$\mathbf{d_{\min} = 2}$  (Generic $r = 3$  OR  Repeated coplanar $r = 2$)",
         r"Either $\dim\mathrm{span} = 3$ (direct-sum generic maximum)" + "\n" + r"or 2 distinct lines with one repeated (M\"obius injectivity" + "\n" + r"forbids $d=1$: repeating a target raises cost $1 \to 2$)."),
    ]
    for x, y, w, bh, fc, ec, title, body in boxes:
        rect = plt.Rectangle((x, y), w, bh, facecolor=fc, edgecolor=ec, lw=1.5, joinstyle="round")
        ax2.add_patch(rect)
        ax2.text(x + 0.3, y + bh - 0.45, title, fontsize=8.8, color=ec, va="top", fontweight="bold")
        ax2.text(x + 0.3, y + bh - 1.02, body, fontsize=8.0, color="#1c2833", va="top", linespacing=1.25)
    ax2.set_title(r"(b) Complete $L=3, k=1$ Phase Diagram")

    fig.tight_layout(pad=1.0)
    fig.savefig(fig_dir / "fig2_three_line_phase_diagram.pdf", bbox_inches="tight")
    plt.close(fig)

    # --- Figure 3: Delay-Conditioning-Pole Trade-off (Proposition 3.2) ---
    # Deterministic representative dense non-orthogonal L=4, k=1, N=5 instance
    rng_f3 = np.random.default_rng(20261205)
    L3, k3, N3 = 4, 1, 5
    nodes3 = np.exp(1j * np.array([0.0, 1.1, 2.7, 4.5]))
    frames3 = [haar_isometry(rng_f3, N3, k3) for _ in range(L3)]
    X3 = np.eye(N3, k3, dtype=np.complex128)
    A0, B0, _ = offdiag_pick_blocks(nodes3, frames3)
    eigs_a0 = np.linalg.eigvalsh(A0)
    t_min, t_star = optimal_delay_shift(A0, B0)
    lam_min_a0 = float(eigs_a0[0])
    lam_max_a0 = float(eigs_a0[-1])
    norm_b0 = float(np.linalg.norm(B0, 2))

    ts = t_min + np.geomspace(0.06, 25.0, 80)
    tr_vals = []
    kap_exact = []
    kap_bound = []
    rho_vals = []
    for t in ts:
        P, _ = zero_schur_completion(A0, B0, float(t))
        tr_vals.append(float(np.real(np.trace(P))))
        ev = np.sort(np.linalg.eigvalsh(P))
        ev_pos = ev[1:]  # rank L3 - 1 = 3 nonzero eigenvalues
        kap_exact.append(float(ev_pos[-1] / ev_pos[0]))
        kap_bound.append(
            float((t + lam_max_a0) / (t + lam_min_a0) + (norm_b0**2) / ((t + lam_min_a0) ** 2))
        )
        _, A_c, _, _, _ = synthesize_unitary_colligation(nodes3, frames3, X3, P, L3 - 1)
        rho_vals.append(float(np.max(np.abs(np.linalg.eigvals(A_c)))))

    P_star, _ = zero_schur_completion(A0, B0, t_star)
    tr_star = float(np.real(np.trace(P_star)))

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(8.2, 3.3), dpi=300)
    ax1.semilogx(ts - t_min, tr_vals, color=c_blue, lw=2.0, label=r"$\operatorname{tr}(P(t))$ (total projected delay)")
    ax1.plot(t_star - t_min, tr_star, "o", color=c_red, ms=6.5, zorder=5,
             label=rf"Unique minimum $t^\star - t_{{\min}} \approx {t_star - t_min:.2f}$")
    ax1.set_xlabel(r"Shift margin $t - t_{\min}$ ($t_{\min} = -\lambda_{\min}(A_0)$)")
    ax1.set_ylabel(r"Total projected Wigner--Smith delay $\operatorname{tr}(P(t))$")
    ax1.set_ylim(0, min(110.0, max(tr_vals) * 0.9))
    ax1.grid(True, ls=":", alpha=0.45)
    ax1.legend(loc="upper left", frameon=True, framealpha=0.92)
    ax1.set_title("(a) Strict Convexity of Delay Trace")

    l1 = ax2.semilogx(ts - t_min, kap_exact, color=c_teal, lw=2.0, label=r"Exact $\kappa_+(P(t))$")
    l2 = ax2.semilogx(ts - t_min, kap_bound, color=c_teal, lw=1.4, ls="--", label=r"Prop. 3.2 upper bound")
    ax2.set_xlabel(r"Shift margin $t - t_{\min}$")
    ax2.set_ylabel(r"Positive-spectrum condition $\kappa_+(P(t))$", color=c_teal)
    ax2.tick_params(axis="y", labelcolor=c_teal)
    ax2.set_ylim(0.8, 12.0)
    ax2.grid(True, ls=":", alpha=0.45)

    ax2r = ax2.twinx()
    ax2r.spines["top"].set_visible(False)
    l3 = ax2r.semilogx(ts - t_min, rho_vals, color=c_red, lw=2.0, ls="-.", label=r"Pole radius $\rho(A_s(t))$")
    ax2r.set_ylabel(r"Colligation spectral radius $\rho(A_s(t))$", color=c_red)
    ax2r.tick_params(axis="y", labelcolor=c_red)
    ax2r.set_ylim(0.55, 1.02)

    lines = l1 + l2 + l3
    ax2.legend(lines, [ln.get_label() for ln in lines], loc="center right", frameon=True, framealpha=0.92)
    ax2.set_title(r"(b) Conditioning vs. Pole Radius Trade-off")

    fig.tight_layout(pad=1.2)
    fig.savefig(fig_dir / "fig3_delay_conditioning_tradeoff.pdf", bbox_inches="tight")
    plt.close(fig)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    res = run_campaign(root)
    print(json.dumps(res, indent=2))
