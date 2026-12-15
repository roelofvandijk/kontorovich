# Kontorovich

Lean formalizations of papers by Alex Kontorovich and collaborators. The collection
uses Lean, Mathlib and TauCeti v4.36.0 with PaperLib pinned in lake-manifest.json.

## Papers

| Paper | Build target | Notes |
|---|---|---|
| Bourgain–Kontorovich, [On the Local-Global Conjecture for Integral Apollonian Gaskets](https://arxiv.org/abs/1205.4416), with an appendix by Varjú | `Kontorovich.ApollonianLocalGlobal` | [Blueprint](docs/index.html) · [Formalization status](Kontorovich/ApollonianLocalGlobal/plan.md) · [Mathematical changes in the Lean proof versus the paper](Kontorovich/ApollonianLocalGlobal/math_deviations.md) |

Theorem, lemma and equation numbers follow the [published version](https://doi.org/10.1007/s00222-013-0475-y) and may differ from the arXiv version.

For every primitive integral packing $P$, [Theorem 1.2](docs/index.html#node-packingthm) bounds the number of missing admissible integers up to $N$ by $C(P)N^{1-\eta}$. The proof gives an [explicit rational exponent](docs/index.html#Kontorovich.ApollonianLocalGlobal.explicitEta) independent of $P$. It has no admissions.
The [proof of (4.8)](docs/index.html#node-spectral-mixing)
estimates the spherical and nonspherical parts separately. This differs from
the tensor-product argument in Kontorovich–Oh, Proposition 5.3.

The [unit circle example](Kontorovich/ApollonianLocalGlobal/PackingExample.lean) realizes the bends (−1, 2, 2, 3). Admissibility tests every positive modulus. The reduction to 24 is a theorem.

## Build

Run `lake build Kontorovich` for the collection or `lake build Kontorovich.ApollonianLocalGlobal`
for the gasket paper. On a cold checkout, `lake exe mathlib/cache get` retrieves
Mathlib artifacts. Import `Kontorovich.ApollonianLocalGlobal` for the packing model, admissibility and
`PrimitiveIntegralPacking.theorem_1_2` and `PrimitiveIntegralPacking.theorem_1_2_effective`. Import `Kontorovich.ApollonianLocalGlobal.PackingEffective`
for bounds with explicit rate hypotheses. Use `Kontorovich.ApollonianLocalGlobal.All`
for the full development, including the paper corrections and auxiliary estimates.

## License

Original code is licensed under the [Apache License 2.0](LICENSE). Vendored code retains the licenses and notices in [Kontorovich/Vendored](Kontorovich/Vendored).
