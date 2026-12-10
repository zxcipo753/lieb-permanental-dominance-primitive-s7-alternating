# Lieb's Permanental Dominance Conjecture for Primitive Groups, All Subgroups of $S_7$, and Large-Degree Alternating and Symmetric Characters

**Authors:** Qian Peng (corresponding author, `qianpeng@student.unimelb.edu.au`, ORCID [0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)) and Peiwei Wu (ORCID [0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669))

**Preprint DOI:** [10.5281/zenodo.25069537](https://doi.org/10.5281/zenodo.25069537) (Concept DOI: [10.5281/zenodo.25053875](https://doi.org/10.5281/zenodo.25053875))  
**Version:** `1.1.0` (December 11, 2026)

---

## Overview

This repository contains the complete LaTeX manuscript (`main.tex`), compiled PDF (`main.pdf`, 55 pages), standalone zero-floating-point exact Python verification suite (`verify.py`, `verification_summary.json`), and a pure-kernel, zero-Mathlib Lean 4.35.0 formalization (`lean/`, 50 files, 12,552 lines, 4-kernel verified including Rust `nanoda_bin`) establishing five main theorems toward E. H. Lieb's 1966 permanental dominance conjecture for complex Hermitian positive semidefinite matrices of arbitrary rank (including singular matrices):

1. **Theorem A (All Primitive Groups, $n \ge 532$, Zero Cameron Exceptions):** Every primitive subgroup $H \le S_n$ not containing $A_n$ in every degree $n \ge 532$ satisfies homogeneous absolute-monomial dominance $\sum_{g \in H\setminus\{1\}} |p_g(A)| \le \operatorname{per}(A) - \prod_{i=1}^n a_{ii}$ (and hence $\bar d_\chi^H(A) \le \operatorname{per}(A)$ for every $\chi \in \operatorname{Irr}(H)$), together with finite Cameron-action closures including $S_5 \wr S_2$ on 25 points.
2. **Theorem B (Complete $S_7$ Subgroup Closure — All 96 Conjugacy Classes):** Every subgroup $H \le S_7$ (all 96 conjugacy classes of subgroups) and every $\chi \in \operatorname{Irr}(H)$ satisfies $\bar d_\chi^H(A) \le \operatorname{per}(A)$, closing all 89 intransitive classes (including all non-direct subdirect products with quotients $C_2, C_3, S_3$) and all 7 transitive classes, with complete absolute-monomial dominance for $\mathrm{PSL}_2(7)$ across all $P \ge 1$ via a six-set first-exchange inequality, sharpened symmetric-tensor spectral caps, and a Fano $M$-deficit coupling.
3. **Theorem C (All-Rank Split Suppression and Fixed/Log-Rank $A_n$):** Uniformly across all self-conjugate partitions $\lambda = \lambda' \vdash n$ of arbitrary Frobenius rank $1 \le d \le \sqrt{n}$, the alternating split correction satisfies $|\Delta_\lambda(A)| \le 2^{-n/2 + o(n)}(P - 1)$ (and $\exp(-\Omega_\epsilon(n\log n))(P - 1)$ for $d \ge \epsilon\sqrt{n}$) via complex-Gaussian scaling and a cross-cycle alternating determinant. For all self-conjugate profiles with $d^2 \log(d+2) = o(\log n)$, a falling-factorial total-order Pieri inverse proves $P - x_\lambda \ge (1/2 - o(1))(P - 1)$ and both split inequalities with no arm-separation assumptions.
4. **Theorem D (Whole-Diagram Sublinear-Width Closure, Almost-Linear Cores, and Matrix-Regime Closures):** Combining a diluted-Cholesky spectral-dispersion permanent lower bound, a cardioid complex random-variable cycle sieve, and selective overloaded-label scaling, every partition $\lambda \vdash n$ (self-conjugate or not) with $\max(\lambda_1, \lambda_1') \le n^{1-\epsilon}$ satisfies $x_\lambda(A) \le P(A)^{1 - c_\epsilon}$ across the entire permanent axis, and $\max(\lambda_1, \lambda_1') \le n / (\log n)^{11}$ gives gap $\ge c \frac{\log\log n}{\log n}(P - 1)$ — unconditionally closing all squares, staircases, and Plancherel-scale diagrams in both $S_n$ and $A_n$. We also close all self-conjugate shapes with core size $t = n - h_1 = O(n / (\log n)^3)$, as well as arbitrary self-conjugate shapes under $\log P \ge C[(1+z^2)L^2 + L^{26}]$, $z \ge C L^{25}$, $\|E\| \le s_0$, or $\min(2\|E\|, \|\,|E|\,\|) \le b_0, z^2 \le \epsilon_0 L$.
5. **Theorem E (Two-Row, Two-Column, Long-Column, and Row-Lifting Theorems for $S_n$ and $A_n$):** Complete self-contained proof of strict ordinary dominance $x_{(n-k,k)}(A) \le P(A)$ for all $n, k$ via binary-cut double-coset twirling, $x_{(2^k, 1^{n-2k})} \le 1 + (C/n)(P - 1)$ via midpoint-symmetric second-difference telescoping, long-column closure $t/n \le c_0 \sqrt{\log L}\, L^{-5/2}$, arbitrary-core $qz \le c$ closure, strict fixed-core lifting, macroscopic column-heavy peeling, and a weak-core cushion for nonsplit $A_n$ characters.

## Files

- `main.pdf` — Compiled 55-page preprint PDF (built with Tectonic, zero warnings).
- `main.tex` — Complete LaTeX source of the manuscript.
- `verify.py` — Standalone pure-Python 3 standard-library exact verifier (zero external packages, zero floating-point arithmetic in certified inequalities, zero bare `assert` statements; safe under `-O`).
- `verification_summary.json` — Machine-readable summary output of `verify.py`.
- `lean/` — Pure-kernel Lean 4.35.0 formalization (`LiebP1`, 50 `.lean` files, 12,552 lines, zero Mathlib/external dependencies, zero `sorry`, zero custom axioms, zero `native_decide`, `rfl`-locked `SpecGate.lean` / `Audit.lean`), together with `lean/check_lean.py` and `lean/audit_report.json`.
- `CITATION.cff` / `.zenodo.json` / `LICENSE` / `SHA256SUMS.txt` — Citation, archive metadata, license, and checksums.

## Reproducing the Exact Verification

### 1. Standalone Python Exact Verifier (~0.5 s)

Requires only Python 3 (standard library only; enforces all checks via explicit runtime exceptions, safe under `-O`):

```bash
python3 -I -B verify.py
python3 -I -B -O verify.py
```

The full exact verification suite completes in under 1 second and certifies:
- The global Maróti / Liebeck–Saxl cutoff $n \ge 532$ (and sharpness at $531$), wreath/pair/grid moved-letter tails, and finite Cameron actions including all 10 subgroups of $S_5 \wr S_2$ containing $A_5^2$ on 25 points.
- The exact rational $F_{42}$ certificate, $A_7$ split-pair and $\mathrm{PSL}_2(7)$ character constants, and the complete $\mathrm{PSL}_2(7)$ absolute-monomial certificates across all permanent windows $[1,2]$, $(2,59/25]$, $[59/25,3]$, $[3,179/4]$, $[179/4,62)$, $[62,120]$, $[120,168]$, and $[168,\infty)$.
- Algebraic identity checks for the falling-factorial Pieri inverse, surrounding-hook Jacobi–Trudi expansion, cardioid complex cycle sieve, two-column and row-peeling dimension formulas, and the $S_3$-subdirect polynomial identity.

### 2. Pure-Kernel Lean 4.35.0 + Multi-Kernel Audit (`lean/`)

Every finite, rational, combinatorial, and algebraic certificate in `verify.py` is formalized in pure Lean 4.35.0 stdlib (`lean/`, zero Mathlib, capped at `-M 4096` per module), with all 16 public theorems strictly within `{propext, Classical.choice, Quot.sound}` and `rfl`-locked against `SpecGate.lean` (`5,028` exported declarations; independently replayed through `lake --wfail build`, `leanchecker --from-export`, `leanchecker-paranoid --from-export`, `leanchecker --fresh`, and Rust `nanoda_bin` checking `5,463` declarations with `0` errors). The analytic matrix, variational, spectral-dispersion, Johnson-scheme positivity, line-deletion, and representation-theoretic bridges to general complex PSD matrices remain prose-proved.

```bash
cd lean
LEAN_NUM_THREADS=1 python3 check_lean.py --fresh --threads 2 --json-out audit_report.json
```

## Building the PDF

```bash
tectonic -X compile main.tex
```
