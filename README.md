# Sharp Query Complexity and Voter-Supported Regret in the Hotelling-Downs Model

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24940187.svg)](https://doi.org/10.5281/zenodo.24940187)

Yuanhongde Wang · December 2026 · cs.GT / cs.DS · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[Read the preprint](paper/main.pdf) · [TeX source](paper/main.tex) · [Build and verification status](BUILD_STATUS.txt)

This preprint follows *Equilibrium Computation in the Hotelling-Downs Model of Spatial Competition* by Umang Bhaskar and Soumyajit Pyne, accepted at ACM EC 2026. [Versioned source paper](https://arxiv.org/abs/2412.12523v2)

## Results

- Four candidates are enough to make exact pure-equilibrium existence undecidable by finitely many adaptive CDF and Cut queries. Candidates may co-locate and the continuous density lies between 1/2 and 3/2. A cell perturbation preserves all three uniform quartiles while making an interior move profitable.
- Distinguishing exact existence from the absence of an additive $\varepsilon$-equilibrium costs $\Theta(1/\varepsilon)$ queries, also with bounded-error randomization. For any candidate count, $K$ midpoint-quantile Cuts produce a profile within $4/K$ of the infimum of regret. The computation after the queries depends on the candidate count. With a known unit $\alpha$-Hölder density bound the four-player promise rate is $\Theta(\varepsilon^{-1/(1+\alpha)})$.
- On m+1 voter sites, the sharp worst-case regret of the best supported profile is 1/(m+3) for m ≥ 3 distinct candidates. Deviations range over the full legal interval. The extremal example has an unrestricted pure equilibrium for m ≥ 5. The result covers mere distinctness and any prescribed separation up to the minimum voter gap.
- With integral voter sites and domain endpoints, a denominator of m+1 preserves each mover's full menu of vote allocations under co-location or mere distinctness. For rational atomic input, exact minimum regret is computable in polynomial bit time at every fixed m, including with prescribed rational separation.

## Reproduce the checks

Run the commands from the repository root. The paper uses pdfLaTeX, BibTeX and standard TeX Live packages.

```sh
(cd paper && pdflatex -halt-on-error main.tex && bibtex main && \
 pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex)
```

The exact verifier uses the Python 3.9+ standard library. It generates the certificate transcript without reading the expected output. In Bash, a successful run produces an empty diff.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

The verifier checks 421,362 individual atomic best replies and computes continuous deviation suprema for 210 four-player profiles. It also checks hidden-cell transcripts, quantile error, the alternating-gap family, grid compression and samples of the exact atomic optimization algorithm. [Verifier](scripts/verify.py) · [Expected transcript](scripts/results.txt)

Lean 4.33.1 with Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474` checks the rational inequalities used in the proofs. The command below uses the existing local Lake project. On another installation, supply the path to a project with the same Lean and Mathlib versions.

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" \
  env lean lean/HotellingDownsQueryComplexity.lean
```

Each of the 16 theorems prints its axiom dependencies. The paper supplies the geometric arguments, the integration step and the adaptive oracle lower bound. [Lean source](lean/HotellingDownsQueryComplexity.lean) · [Verification log](lean/verification.log)

## Citation and licenses

The manuscript, bibliography and PDF are © 2026 Yuanhongde Wang, licensed under Creative Commons Attribution 4.0 International. The Python and Lean code and companion repository documentation use the MIT License. The citation record includes a preferred citation for the preprint. A Zenodo DOI is pending. [Paper license](paper/LICENSE) · [MIT license](LICENSE) · [Citation record](CITATION.cff)
