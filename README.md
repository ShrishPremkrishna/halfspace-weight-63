# A lower bound of 63/100 for the Fourier weight of halfspaces

Shrish Premkrishna · December 26, 2026

[Paper (PDF)](paper/global.pdf) · [LaTeX source](paper/global.tex) · [Lean proof](lean/README.md) · [Each statement and its Lean theorem](claims.md)

A halfspace is a function f(x) = sgn(a·x − s) on the cube {−1, 1}ⁿ, with one fixed sign, 1 or −1, on all ties a·x = s. Its Fourier weight on degrees 0 and 1 is (E f)² + ∑ (E f xᵢ)².

**Theorem.** For every n, all real coefficients a, every threshold s and either sign on ties, the weight is at least 63/100.

A conjecture usually attributed to Benjamini, Kalai and Schramm (1999) says that the weight is always at least 2/π = 0.6366… **It was open when this paper was written. [A later paper](https://github.com/ShrishPremkrishna/halfspace-two-over-pi) proves it.** The best earlier bound known to us is 625/1024 = 0.6103…, by Eriksson ([ARR-2026-3VQD8RRE3H8E6925](https://airr.science/papers/ARR-2026-3VQD8RRE3H8E6925/)). Before it there were 0.55100929 by Fang and Wang ([arXiv:2608.27908](https://arxiv.org/abs/2608.27908)), 1/2 + c by De, Diakonikolas and Servedio ([arXiv:1207.2229](https://arxiv.org/abs/1207.2229)), and 1/2 by Gotsman and Linial (1994).

**The proof in short.** A halfspace of small weight has a coefficient vector a, with the threshold as one more coefficient and |a| = 1, for which E|a·x| is small. If a is close to the direction of a block (2, …, 2, 1, …, 1, 0, …, 0) with an even number of ones, the ties of the block supply a second direction, and the weight is at least 63/100. If a is not close to a block, a finite sum of cosines below |y| bounds E|a·x| from below by at most 40 products of cosines. A tree with 4601 nodes covers the sorted vectors a in all dimensions at once: at most eight coefficients are enclosed in intervals, and all later ones are treated together.

**What it takes from others.** The plan is Eriksson’s: the projections on a form and on its ties, with random matchings, and a covering of the other vectors in all dimensions, which branches on the sorted coefficients with a common bound for the tail and uses the distance to the even lattice. Finite cosine minorants, checked on a grid, together with trees of boxes that do not depend on the number of coefficients are the method of Nichols for the first moment ([The exact two-coordinate profile of the first Rademacher moment](https://github.com/MostlySubsonic/rademacher-two-coordinate-profile), Appendix A). Section 4 there also has the projection bound for flat blocks, for the first moment. The four sums of cosines are, up to rounding, known extremal polynomials (Ganelius 1956, [Carneiro 2008](https://arxiv.org/abs/0809.4049)). The paper adds the estimates near the blocks: a joint test for the first two pairs of coefficients, projections for blocks with any numbers of twos and ones, and two sharper estimates for one and two twos. The introduction of the paper has the details.

**Our earlier papers.** The bound 2/π itself holds for small coefficients ([first paper](https://github.com/ShrishPremkrishna/halfspace-fourier-weight)), with an explicit cutoff, and for halfspaces that agree with a majority up to its ties ([second paper](https://github.com/ShrishPremkrishna/halfspace-ties)).

**What is formal.** The theorem is proved in Lean 4 with mathlib, including all finite calculations. The [audit](lean/audit.txt) reports only the three standard axioms. Two independent kernels, con-leche and nanoda, check the proof. The [source index](claims.md) connects the steps in the paper to Lean. The accounts of other authors’ results and of priority are bibliographic.

**Provenance.** AI systems found the proof, wrote the Lean formalization and the programs, searched the literature and wrote the paper (Anthropic Claude and OpenAI Codex). No person has checked the arguments. The literature search was not exhaustive.

`make pdf` builds the paper, under [CC BY 4.0](LICENSE-PAPER.txt). `make check` runs three programs in Python 3.10 or later, without other packages. [check.py](check.py) checks the numbers in the paper, small examples and the names in the source index. [global_630_check.py](global_630_check.py) checks the [certificate](global_630.json) in exact arithmetic. [test_certificate.py](test_certificate.py) compares the certificate with the data in Lean. The code is under the [MIT license](lean/LICENSE).
