# Stat-Lean — the interactive website

A React + Vite + Tailwind front-end that aligns informal mathematical statements
with their Lean 4 / Mathlib formalizations, organized across twelve categories
of statistical theory. Deployed to GitHub Pages at
`https://statlean.github.io/website/`.

## Contributing

Authoring standards for result pages, graphs, references, the index and topics
are in [CONTRIBUTING.md](CONTRIBUTING.md). Read it before opening a PR.

## Develop

```bash
cd website
npm install
npm run dev            # http://localhost:5173/website/
npm run validate:data  # strict data validation (results/references/graphs/targets)
npm run build          # validate + type-check + production build into dist/
```

`validate:data` runs automatically as the first step of `npm run build`. It
checks the entire data layer: results.json schema and KaTeX-parseability,
hypothesis-token allocation against each Lean signature, docGenUrl derivation,
`file`/`leanName` existence against the Lean sources, references.json keys,
targets.txt ordering, and per-graph structural invariants. Run it from the
`website/` directory of a full repo checkout (it reads `../StatLean/**.lean`).

## How it works

The site is driven by two data layers:

1. **`src/data/results.json`** — authored content. One entry per result
   (informal statement with `$…$` KaTeX math and `<span data-link="hN">` hover
   anchors, the exact Lean statement signature, the hypothesis ↔ informal-text
   correspondence, citation, and doc-gen4 URL). The schema is in
   `src/lib/types.ts`.

2. **`src/data/graphs/<id>.json`** — generated dependency graphs. Produced by
   the Lean executable `Scripts/ExtractDeps.lean`:

   ```bash
   # from the repository root, after `lake build`
   lake exe deps
   ```

   For each target it walks the declaration's statement/proof dependencies
   *through repository lemmas*, stopping at the first Mathlib (or core)
   declaration, and emits a `{ root, nodes, edges }` graph. Nodes are
   colour-coded (this result / repository lemma / Mathlib leaf); Mathlib leaves
   link to the Mathlib docs. The targets list is `website/targets.txt`
   (`<id>\t<fullName>` per line), regenerated from `results.json`.

## Categories

Results are organized into nineteen categories (defined in `src/lib/categories.ts`, listed here in
the order they appear there):

| Category | `id` | Content |
|---|---|---|
| Parametric Statistics | `parametric` | Local asymptotic normality, DQM, LAN expansion, Hájek–Le Cam bounds |
| Hypothesis Tests | `hypothesistesting` | Neyman–Pearson, MLR and UMP tests, Neyman structure, invariance, goodness-of-fit, permutation tests, bootstrap |
| Point Estimation | `pointestimation` | Exponential families, sufficiency, completeness, Rao–Blackwell/Lehmann–Scheffé, Cramér–Rao, equivariance |
| Semiparametric Statistics | `semiparametric` | Tangent spaces, efficient influence functions, score operators |
| Probability Inequalities | `concentration` | Sub-Gaussian/sub-exponential tails, Bernstein, McDiarmid, chaining, empirical processes |
| High-Dimensional Statistics | `highdim` | OLS, Lasso rates, support recovery, compressed sensing, M-estimators |
| Multiple Testing | `multipletesting` | FDR/FWER control, knockoffs, e-values, goodness-of-fit |
| Minimaxity | `minimaxity` | Le Cam, Fano, local packing, minimax lower bounds |
| Optimization | `optimization` | Gradient, proximal, Frank–Wolfe & accelerated methods |
| Bayesian Statistics | `bayesian` | Posteriors, conjugacy, hierarchical/empirical Bayes, MCMC, posterior contraction |
| Nonparametric Statistics | `nonparametric` | Kernel density estimation, local polynomial regression, projection estimators, RKHS & Mercer theory |
| Statistical Models | `statisticalmodels` | Survival analysis & the Cox model, mixed effects & BLUP, GEE, missing data & coarsening, factor models, graphical models |
| Robust Statistics | `robust` | Contamination & breakdown, influence functions, Huber M-estimation, minimax bias, quantile regression, sub-Gaussian mean estimation under heavy tails |
| Miscellaneous Results | `probability` | Prékopa–Leindler, Anderson's lemma, Le Cam lemmas, multivariate CLT |
| Time Series | `timeseries` | Stationarity, Herglotz & spectra, mixing limit theorems, ARMA/ARCH/GARCH/TAR, point processes (Poisson, Cox, cluster, Hawkes) |
| Causal Inference | `causal` | Potential outcomes, Neyman randomization, adjustment & matching, AIPW, IV/LATE |
| Statistical Learning | `statlearning` | ERM & uniform convergence, PAC learnability, VC dimension, Rademacher, stability, PAC-Bayes |
| Experimental Design | `expdesign` | Randomization designs, blocking, ANOVA identity, factorial characters, Horvitz–Thompson |
| Computational Statistics | `compstat` | Monte Carlo & importance sampling, rejection sampling, bootstrap & jackknife identities, cross-validation |

## Key features

- **Side-by-side panes** — informal statement (left) vs. Lean code (right).
- **Bidirectional hover-linking** — hovering a Lean hypothesis highlights the
  corresponding informal phrase and the legend entry, and vice-versa
  (`src/pages/ResultDetail.tsx`, driven by `data-link` ids).
- **Note on informalization** — each result has a dedicated note box explaining
  design choices, typeclass decisions, and how the Lean encoding relates to the
  textbook statement.
- **Dependency graphs** — Cytoscape + fcose, lazy-loaded on demand.
- **doc-gen4 + source links** per result, pointing to
  `https://statlean.github.io/docs/`.
- **Team page** — linked from the top navigation bar.
- Light / dark dual theme (defaults to light) with a per-category accent system.

## Deployment

Website and doc-gen4 builds and deployments live in the external
[`StatLean/statlean.github.io`](https://github.com/StatLean/statlean.github.io)
repository's workflows, not in this repository's local `.github/` directory.
Those workflows publish the landing page, API docs, and this site at `…/`,
`…/docs/`, and `…/website/`, respectively.
