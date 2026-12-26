# Alon–Tarsi Conjecture for Order $p - 1$ (Glynn 2010)

A self-contained Lean 4 formalization of David G. Glynn's theorem [Gl10] proving the Alon–Tarsi conjecture for Latin squares of order $p - 1$ where $p$ is prime:

```lean
theorem EvenOddLatinSquares.alon_tarsi.variants.prime_sub_one (p : ℕ) (hp : p.Prime) :
    numEven (p - 1) ≠ numOdd (p - 1)
```

This matches the statement in `google-deepmind/formal-conjectures` (`FormalConjectures/Other/EvenOddLatinSquares.lean`).

## Proof Outline

Working over $\mathbb{F}_p = \operatorname{ZMod} p$ for any prime $p$ and $n = p - 1$:

1. **Multivariate Vanishing Lemma**: Any polynomial $Q \in \mathbb{F}_p[x_1, \dots, x_N]$ of degree strictly less than $p$ in each variable that vanishes on all of $\mathbb{F}_p^N$ is identically zero.
2. **Power-Sum Coefficient Extraction**: For any $P \in \mathbb{F}_p[y_1, \dots, y_n]$ of total degree at most $n(p - 1)$,
   $$\sum_{y \in \mathbb{F}_p^n} P(y) = (-1)^n \left[\prod_{j=1}^n y_j^{p-1}\right] P(y).$$
3. **Pointwise Determinant Identity**: For every $A \in M_n(\mathbb{F}_p)$, counting $y \in \mathbb{F}_p^n$ with $(Ay)_i \ne 0$ for all $i$ (giving $(p-1)^n \equiv (-1)^n \pmod p$ when $\det A \ne 0$, and $0 \pmod p$ via kernel translation when $\det A = 0$) yields
   $$\left[\prod_{j=1}^n y_j^{p-1}\right] \prod_{i=1}^n \left(\sum_{j=1}^n A_{i,j} y_j\right)^{p-1} = (\det A)^{p-1}.$$
4. **Glynn's Polynomial Identity**: Both sides have degree at most $p - 1$ in every entry indeterminate $X_{i,j}$, so the identity lifts to $\mathbb{F}_p[X_{i,j}]$.
5. **Multilinear Coefficient & Triple-Sign Identity**: For $n = p - 1$, extracting the coefficient of $\prod_{i,j} X_{i,j}$ gives $((p-1)!)^{p-1} \equiv 1 \pmod p$ on the left (by Wilson's theorem), and $\operatorname{sign}(\text{swap}) \cdot (\text{ELS}(p-1) - \text{OLS}(p-1))$ on the right (via the triple-sign identity linking symbol permutations to row/column permutations). Hence $\text{ELS}(p - 1) \ne \text{OLS}(p - 1)$.

## Verification

- **Toolchain**: `leanprover/lean4:v4.36.0`
- **Mathlib**: `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `[propext, Classical.choice, Quot.sound]`
- **Build**: `lake build Challenge Solution` (0 errors, 0 warnings, 0 `sorry` in `Solution.lean`)

## Reference

- D. G. Glynn, *The conjectures of Alon–Tarsi and Rota in dimension prime minus one*, SIAM J. Discrete Math. **24** (2010), no. 2, 394–399.

[Publication](https://doi.org/10.1137/090773751)

## Contributions

洪浩淼 (Hong Haomiao) ([@dumbjack](https://github.com/dumbjack))

Hong Haomiao directed the project and maintains the repository. Gemini Neon generated and debugged the Lean proofs. Codex reviewed the metadata, recompiled the Lean files and checked the target signatures and axioms. The intentional placeholders in `Challenge.lean` specify the comparison targets.
