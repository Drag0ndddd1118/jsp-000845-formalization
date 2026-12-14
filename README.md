# JSP-000845 / Erdős Problem #1015 Formalization

Complete Lean 4 formalization of **JSP-000845 / Erdős Problem #1015** (disjoint monochromatic cliques in 2-edge-colored complete graphs), covering:

1. **Moon (1966) complete triangle theorem (`t = 3`)** for all `n ≥ 2` with `n ≠ 5`, plus the sharp `n = 5` pentagon exception (`C_5`).
2. **Burr–Erdős–Spencer (1975, Theorem 6) general clique theorem** for all `t ≥ 3` and sufficiently large `n`, together with all four theorems aligned verbatim with `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/1015.lean`).

## Main Theorems

### Triangles (`t = 3`, `JSP000845/LowerBound.lean` & `JSP000845/UpperBound.lean`)
- `JSP000845.jsp000845_lower_bound_proven`: for every `n ≥ 2`, there exists a 2-coloring of $K_n$ where any packing of pairwise disjoint monochromatic triangles leaves at least `2 + (n - 2) % 3` vertices uncovered.
- `JSP000845.jsp000845_upper_bound_proven`: for every `n ≥ 2` with `n ≠ 5`, every 2-coloring of $K_n$ admits a packing of pairwise disjoint monochromatic triangles leaving at most `2 + (n - 2) % 3` vertices uncovered (proved via `R(3,3) = 6`, `K_8 → 2K_3`, and step-3 induction).
- `JSP000845.pentagon_five_lower_bound` / `pentagon_five_leaves_five`: the Red/Blue pentagon $C_5$ on $K_5$ has no monochromatic triangle, leaving all 5 vertices uncovered (the unique exception to Moon's formula).
- `JSP000845.jsp000845_exact_triangles`: combines the lower and upper bounds for all `n ≥ 2, n ≠ 5`.

### General Cliques (`t ≥ 3`, `JSP000845/GeneralClique.lean`)
Aligned verbatim with `FormalConjectures/ErdosProblems/1015.lean` (`IsGraphRamsey`, `classicalRamsey`, `CanLeave`, `f`, `erdos_1015_answer`):
- `JSP000845.erdos_1015`: `∀ t ≥ 3, ∀ᶠ n in atTop, f t n = R(t, t - 1) - 1 + (n - (R(t, t - 1) - 1)) % t`.
- `JSP000845.erdos_1015_variants_linear`: `¬ ∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * t`.
- `JSP000845.erdos_1015_variants_root`: `¬ ∀ ε > (0 : ℝ), ∀ᶠ t : ℕ in atTop, ∀ᶠ n in atTop, (f t n : ℝ) ^ (1 / (t : ℝ)) ≤ 1 + ε`.
- `JSP000845.erdos_1015_variants_upper`: `∃ C : ℝ, ∀ t ≥ 1, ∀ᶠ n in atTop, (f t n : ℝ) ≤ C * 4 ^ t`.

Self-contained Ramsey prerequisites included: Erdős–Szekeres upper bound `R(k, l) ≤ C(k + l - 2, k - 1)`, `t ≤ R(t, t - 1)` (`t ≥ 3`), and the Erdős (1947) counting lower bound `2^((m - 1) / 2) < R(m, m)` (`m ≥ 3`).

## Build & Audit

```bash
lake exe cache get
lake build
lake env lean Proof.lean
```

`Proof.lean` prints axioms for all exported theorems. All proofs use only the standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, custom `axiom`, or `native_decide`.

## Attribution & License

- **Mathematical proofs:**
  - J. W. Moon (1966), *Disjoint triangles in chromatic graphs*, Math. Mag. 39(5): 259–261.
  - S. A. Burr, P. Erdős, and J. H. Spencer (1975), *Ramsey theorems for multiple copies of graphs*, Trans. Amer. Math. Soc. 209: 87–99 (Theorem 6).
  - P. Erdős (1947), *Some remarks on the theory of graphs*, Bull. AMS 53: 292–294.
- **Lean 4 formalization:** Qin Zhao (`Drag0ndddd1118`), 2026.
- **License:** Apache-2.0 (see `LICENSE` and `NOTICE`).
- **Prior work disclosure:** Earlier community formalizations of Erdős #1015 exist on `TheJustinSunPrize/awards` (e.g., PR `#1115`). This repository is maintained with `Eligible to claim | No`.
