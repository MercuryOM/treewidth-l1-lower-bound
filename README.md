# An additive recurrence for L1 distortion of graphs of bounded treewidth

**MercuryOM · v0.1 · 28 December 2026 · Preprint, not peer reviewed**

[Read the four-page paper](M1.pdf) · [LaTeX source](M1.tex) · [Finite checks](check.py) · [SHA-256](SHA256SUMS)

For finite connected graphs with positive edge lengths, let $T_k$ be the supremum of the least real $L_1$ distortion of shortest-path metrics of graphs of treewidth at most $k$. Let $L_p$ be the maximum such distortion over connected unweighted simple graphs on at most $p$ vertices.

For integers $k\ge 2p\ge 4$, the proposed recurrence is

$$T_{k+2}\ge T_k+L_p.$$

The key step is to charge every auxiliary edge against the same endpoint distance budget using a single sum of layer metrics. Iteration yields

- $T_k=\Omega(k\log k)$ for treewidth at most $k$.
- $U_r=\Omega(r\log r)$ for the worst distortion of graphs excluding a complete graph on $r$ vertices as a minor.

Unweighted bipartite simple graphs suffice as witnesses. The parameter grows with the construction. These bounds are compatible with a finite upper bound for every fixed excluded minor. No matching upper bound or priority claim is made.

## Verification

This release presents a mathematical argument. The earlier Lean checks of a linear lower bound do not certify this stronger recurrence. No Lean code is included here.

Run `python -B check.py` with Python 3.10 or newer and NetworkX, assertions enabled. Compare the output with [checks.json](checks.json). The short test exercises the layer inequality on a finite instance. The other tests concern related constructions. These computations do not establish the asymptotic claims. Compile the paper with Tectonic.

MercuryOM directed the research and participated in verification. AI systems contributed substantially to mathematical reasoning, proof development, internal checks, implementation and writing.

© 2026 MercuryOM. All rights reserved for original contributions.
