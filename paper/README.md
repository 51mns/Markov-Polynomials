# Entropy and eventual interior log-concavity of Markov polynomial coefficients

[Read the preprint](markov.pdf) · [Edit the LaTeX source](markov.tex) · [Project sources](https://github.com/51mns/Markov-Polynomials/tree/0e35ae7ebf861b6422177eba688a02e825d5d84a)

AIMath Project, 12 December 2026. Research direction and coordination by なしみるく. AI-assisted work, without external peer review.

Theorem 1 treats entropy for denominators tending to infinity and limiting sites strictly inside the scaled polygon. Theorem 8 gives interior log-concavity for the three coefficient directions under the explicit distance and length conditions. The boundary-strip result is discussed separately in Section 8. The full log-concavity conjecture remains open in this work.

To reproduce the finite coordinate checks and build the PDF, run the following commands in this directory with Python 3.10 or later and a complete TeX Live installation.

```sh
python3 -B check_markov.py
pdflatex -halt-on-error markov.tex
pdflatex -halt-on-error markov.tex
```

The script enumerates marked paths at 21 reduced slopes and evaluates four specializations per slope. It also checks the matrix product at slope 1/2. The proof of the asymptotic theorems is in the text. See the pinned project for the Lean statements and replay instructions.

This version revises the project's [research materials](https://github.com/51mns/Markov-Polynomials/tree/0e35ae7ebf861b6422177eba688a02e825d5d84a) under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). It brings E1 and I1 together, expands the explicit bounds and adds a worked normalization check.
