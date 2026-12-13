# Asymmetric Bernoulli Khintchine and Khinchine-Kahane Inequalities

Public MIT verification repository accompanying the manuscript *Asymmetric Bernoulli Khintchine and Khinchine-Kahane Inequalities: Exact Constants, Sub-Critical Gaussian Extinction, and Finite-Dimensional Symmetry Breaking* (`paper/main.tex` / `paper/main.pdf`).

## Main Theorems

For $p \in (0, 1/2]$, $q = 1 - p$, and i.i.d. standardized asymmetric Bernoulli random variables $X_i \in \{\sqrt{q/p}, -\sqrt{p/q}\}$ with $\mathbb{P}(X_i = \sqrt{q/p}) = p$:

1. **Theorem 1 (Global exact $A_r(p)$ for $0 < r \le 1$):** $A_r(p) = (2pq)^{1/r - 1/2} = \|(X_1 - X_2)/\sqrt{2}\|_r$ for all $r \in (0, 1]$ and $p \in (0, 1/2]$, with exact antisymmetric uniqueness $a = \pm(e_i - e_j)/\sqrt{2}$ for $p < 1/2$.
2. **Theorem 2 (Hilbert spaces, $L_s(\mu)$ spaces, and Banach-space endpoints):** Exact sharp constant $(2pq)^{1/r - 1/2}$ in every real or complex Hilbert space for all $r \in (0, 1]$ with rank-one antisymmetric rigidity; exact $L_1$-$L_2$ Khinchine-Kahane constant $C_{2,1}^E(p) = (2pq)^{-1/2}$ for every real or complex subspace $E \subset L_s(\mu)$ ($1 \le s \le 2$); universal fixed-dimension small-bias limit $\lim_{p \to 0^+} \sqrt{p}\,C_{2,1}^{B,n}(p) = 1/\sqrt{2}$ for every nontrivial normed space $B$ and fixed $n \ge 2$.
3. **Theorem 3 (Sub-critical phase diagram on $0 < r < 2$ and Gaussian extinction):** For $\max_j |a_j| \le 1/\sqrt{2}$, sharp lower bound $\min((2pq)^{1/r - 1/2}, \|Z\|_r)$ across all $(p, r) \in (0, 1/2] \times (0, 2)$, with exact Gaussian extinction cutoff $p_* = (1 - \sqrt{1 - 4 e^{\gamma - 2}})/2 \approx 0.405352972332049$ below which the Gaussian regime vanishes identically on $(0, 2)$.
4. **Theorem 4 (Upper moments $r > 2$ and skewness-driven breakdown of $\{1, \infty\}$-dichotomy):** Elementary $L_4$-$L_2$ transition at $p_4 = (1 - 1/\sqrt{3})/2$; exact $L_6$-$L_2$ Gaussian optimality boundary $p_6 = (1 - \sqrt{3/13})/2 \approx 0.259807769292369$; exact critical value $B_6(p_4) = 19^{1/6}$ attained iff $a$ is a permutation of $\pm(1/\sqrt{2}, 1/\sqrt{2}, 0, \dots)$ or $\pm(1/\sqrt{3}, 1/\sqrt{3}, 1/\sqrt{3}, 0, \dots)$; and strict finite-$n$ breakdown of $\{1, \infty\}$-dichotomy for $r = 6$ (symmetric sums on $(p_6^{\mathrm{low}}, p_6)$) and $r = 3$ (antisymmetric pairs on $((1 - \sqrt{\sqrt{2}-1})/2, (1 - \sqrt{1-\pi/4})/2)$).

## Five-Layer Verification Suite

```bash
# Layer 1: AST (0,0,0) zero-float exact-Q + FLINT-Arb certificate suite
python3 verify/check_ast_zero_float.py verify/verify_zero_float.py
python3 verify/verify_zero_float.py

# Layer 1b: independent second implementation of Certificate C3 (mpmath interval arithmetic,
# termwise g_1', Stirling-number Cauchy coefficients, adaptive bisection; prints per-region margins)
python3 verify/c3_independent_mpmath.py

# Layer 2: 50-digit mpmath independent cross-check
python3 verify/hp_check.py

# Layer 3: Adversarial pytest suite (warnings as errors)
PYTHONPATH=. pytest -W error -v

# Layer 4: Pure Init-only Lean 4.36.0 integer/list formalization & axiom audit
(cd lean && lake build && lake env lean AsymKhintchine/AuditAxioms.lean)

# Layer 5: Publication-grade LaTeX build (zero warnings, zero overfull/underfull boxes)
(cd paper && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex && pdflatex -interaction=nonstopmode -halt-on-error main.tex)
```
