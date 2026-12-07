# RFHeisenberg: Zero-temperature boundary selection for the random-field XY model

This Lean 4 repository formalizes the **continuous-circle case of (T.2)** in Theorem 1.1 of the manuscript *Zero-Temperature Boundary Selection in the Hard Clock Model with Square-Uniform Random Fields* (translated title, 6 December 2026, main text, p. 1). For nearest-neighbor XY spins in dimension $d\ge5$ with independent square-uniform random fields, a constant exterior spin selects ground states whose mean squared angular deviation from that spin is of order at most $(t/J)^2$ in disorder expectation. The estimate holds for every sufficiently large box at fixed weak disorder and takes the worst case over all ground states of each field realization.

## Result and verification

| Result | Formal statement and proof | Verification |
| --- | --- | --- |
| Continuous-circle (T.2) | [Public proposition](RFHeisenberg/Statement.lean) · [Proof of `RFHeisenberg.continuousT2`](RFHeisenberg/ContinuousT2.lean) | [Expanded statement and axiom check](AuditT2.lean) · [Kernel replay](ReplayT2.lean) |

The public theorem concerns zero-temperature finite boxes with spins taking values on the full unit circle. The manuscript also states a finite-clock extension under (T.3). That extension and infinite-volume coexistence are outside the scope of this Lean theorem.

## Model and theorem

**Lattice, spins, and boundary.** Let $d,N$ be positive integers, let $\Lambda_N=\lbrace 1,\ldots,N\rbrace^d\subset\mathbb Z^d$, and write $V=N^d$. Sites $x,y\in\mathbb Z^d$ are neighbors, denoted $x\sim y$, when $\sum_{i=1}^d\lvert x_i-y_i\rvert=1$. Set $\mathbb T=\mathbb R/(2\pi\mathbb Z)$, $n(s)=(\cos s,\sin s)$, and $p=n(0)=(1,0)$. A configuration assigns $U_x\in n(\mathbb T)$ to every $x\in\Lambda_N$ and is extended by $U_x=p$ at every exterior site. For angle classes with real representatives $s,u$, the shortest-arc metric is

$$
d_{\mathbb T}(n(s),n(u))=\min_{k\in\mathbb Z}\lvert s-u+2\pi k\rvert.
$$

**Energy and disorder.** For $J>0$ and $t>0$, let $g$ be a field of two-dimensional vectors $g_x\in\mathbb R^2$ indexed by $x\in\Lambda_N$. The fields at different sites are independent, and the two coordinates at each site are independent and uniform on $[-t,t]$. Let $\mathcal E_N$ be the set of unordered nearest-neighbor edges $\lbrace x,y\rbrace$ with at least one endpoint in $\Lambda_N$. Define the dimensionless field strength $\lambda=t/J$ and the energies

$$
E_0(U)=\frac J2
 \sum_{\lbrace x,y\rbrace\in\mathcal E_N}
 \lVert U_x-U_y\rVert_2^2,
\qquad
H_g(U)=E_0(U)-\sum_{x\in\Lambda_N}g_x\cdot U_x .
$$

Each unordered edge meeting the box is counted once, including every edge crossing the boundary. The interaction uses squared Euclidean chord length. The theorem's observable uses squared shortest-arc length. [Model definitions](RFHeisenberg/Model.lean) · [Field law](RFHeisenberg/FieldLaw.lean)

**Ground states.** For a fixed field $g$, let $\mathcal M_{N,\infty}(g)$ be the set of all configurations $U$ such that $H_g(U)\le H_g(W)$ for every admissible continuous-circle configuration $W$ with the same exterior pins. The set is nonempty and compact. The angular average is continuous in $U$, so its maximum over the set is attained. As a function of the field, that maximum is measurable, bounded by $\pi^2$, and integrable. [Ground-state and measurability lemmas](RFHeisenberg/ModelLemmas.lean)

**Theorem (continuous-circle (T.2)).** For every integer $d\ge5$ there are constants $C_d>0$ and $\lambda_d>0$, depending only on $d$, such that for every $J,t>0$ with $0<\lambda=t/J\le\lambda_d$ and every integer $N\ge\lceil\lambda^{-2}\rceil$,

$$
\mathbb E_g\left[
  \max_{U\in\mathcal M_{N,\infty}(g)}
  \frac{1}{N^d}\sum_{x\in\Lambda_N} d_{\mathbb T}(U_x,p)^2
\right]\le C_d\lambda^2 .
\tag{T.2}
$$

The maximum is taken separately for each realization $g$ before the expectation over the product field law. The same constants apply to all eligible $J,t,N$. [Lean statement](RFHeisenberg/Statement.lean) · [Proof](RFHeisenberg/ContinuousT2.lean)

## Repository organization

| Path | Role |
| --- | --- |
| [RFHeisenberg.lean](RFHeisenberg.lean) | Default library entry point |
| [RFHeisenberg/](RFHeisenberg/) | Model, estimates, and main proof |
| [ObservedPhysicalProbability.lean](RFHeisenberg/ObservedPhysicalProbability.lean) | Bounds the probability of an exceptional observed block |
| [TwoChartMeanComparison.lean](RFHeisenberg/TwoChartMeanComparison.lean) | Converts the block probability and energy estimates into the expected angular bound |
| [AuditT2.lean](AuditT2.lean) | Checks the expanded inequality, the shortest-arc formula, and the axiom list |
| [ReplayT2.lean](ReplayT2.lean) | Rechecks the project's logical declarations in the theorem's import closure |
| [lean-toolchain](lean-toolchain) · [lake-manifest.json](lake-manifest.json) | Pin Lean 4.24.0, mathlib v4.24.0, and transitive packages |

## Reproduce the checks

Install Lean with Elan and run the following commands from the repository root. The toolchain pin selects Lean 4.24.0. The second command fetches the mathlib build cache. [Elan installation](https://github.com/leanprover/elan#installation)

```sh
lake --version
lake exe cache get
lake build
lake env lean --trust=0 AuditT2.lean
lake env lean --trust=0 --run ReplayT2.lean
```

`AuditT2.lean` checks that `#print axioms RFHeisenberg.continuousT2` reports exactly `propext`, `Classical.choice`, and `Quot.sound`. The guarded check succeeds silently. `ReplayT2.lean` starts with the external library environment, skips unsafe and partial declarations, and submits the remaining project declarations to the Lean kernel in dependency order. It rejects project axioms among the replayed declarations and checks that the reconstructed environment contains the theorem. [Statement check](AuditT2.lean) · [Replay implementation](ReplayT2.lean)

