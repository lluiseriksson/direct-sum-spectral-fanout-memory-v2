# Exact Memory of Direct-Sum Spectral Fan-Out (v2)

Verification repository accompanying:

> **Lluis Eriksson**, *Exact Memory of Direct-Sum Spectral Fan-Out: Generic Maximality, Colliding Targets, and the Three-Line Phase Diagram*, AI Research Repository, Record [`ARR-2026-33BE6K3HW78F4T7F`](https://airr.science/papers/ARR-2026-33BE6K3HW78F4T7F/) (v2, 2026).

## Verification Layers

1. **Standalone Zero-Mathlib Lean 4.36.0 (`lean/DirectSumFanOutCore.lean`, `lean/AuditAxioms.lean`):**
   - 22 audited public theorems covering the universal sandwich & direct-sum exactness (`sandwich_implies_direct_sum_exact`, `pairwise_global_ratio`, `edge_cases_zero_degree`), generic zero-Schur quadratic-form factorization and kernel exactness over any `StarCommRing` (`zero_schur_completion_quadform`, `zero_schur_kernel_exact`), unitary-colligation de Branges–Rovnyak kernel identity (`colligation_kernel_identity`), resolvent difference containment (`resolvent_output_difference_in_ran_C`), Blaschke injectivity & degree-1 no-repeat obstruction (`blaschke_numerator_eq_iff`, `degree1_orbit_no_repeat`), cross-ratio reality & Möbius invariance on $\mathbb{T}$ (`cross_ratio_real_on_T`, `cross_ratio_blaschke_invariant`), exact colliding-target Gram spectrum & discontinuity (`collision_gram_top_eigenvalue`, `collision_gram_diff_eigenvalue`, `collision_gram_quadform`, `collision_gram_strict_pos_eps_ne_zero`, `collision_gram_kernel_at_zero`), fail-closed noisy span certificate & falsification (`weyl_strict_pos_cert`, `noisy_certificate_rank_lower_bound`, `noisy_certificate_sound`, `noisy_certificate_falsification`), and exact $\mathbb{Z}[i]$ witnesses (`witness_nonorthogonal_direct_sum_L3`, `witness_L4_cross_ratio_obstruction`).
   - Compiles with `lean -DwarningAsError=true` with `0 sorry`, `0 warnings`, `0 native_decide`, and `0 custom axioms`.

2. **AST-Audited Zero-Float Exact SymPy Verifier (`src/verify_exact_sympy.py`, `tests/test_exact_sympy.py`):**
   - Static AST gate enforcing `0` float/complex literals and `0` numeric-approximation imports/calls (`numpy`, `scipy`, `mpmath`, `float`, `evalf`, `N`).
   - Runs under `pytest -W error` (5/5 tests passing).

3. **Separated Deterministic Numerical Stress-Test Campaign (`src/numerical_campaign.py`):**
   - Fixed NumPy PCG64 seed `20261205`; reproduces all 512 arbitrary-node completions, 20 near-collision fixtures, 6 optimal-delay vs. inflated-shift unitary colligations, 1,024 noisy projector-sum trials + 64 falsification trials, 4 clustered-node fixtures, frozen `artifacts/campaign_summary.json`, and vector PDF figures in `figures/`.

## Reproduction

```bash
# 1. Lean 4.36.0 formalization + axiom audit
cd lean
lean -DwarningAsError=true -o DirectSumFanOutCore.olean DirectSumFanOutCore.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean

# 2. AST-audited zero-float SymPy verification
cd ..
pytest -v -W error tests/test_exact_sympy.py

# 3. Deterministic numerical campaign & figures
python3 src/numerical_campaign.py
```

## License

Code and Lean formalization are licensed under the [MIT License](LICENSE).
