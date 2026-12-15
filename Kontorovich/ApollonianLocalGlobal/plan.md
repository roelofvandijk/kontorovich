# Integral Apollonian gaskets · formalization status

[Theorem 1.2](https://doi.org/10.1007/s00222-013-0475-y) · [Blueprint](../../docs/index.html) · [Mathematical changes in the Lean proof versus the paper](math_deviations.md)

**Theorem 1.2 · zero inherited admissions.** `PrimitiveIntegralPacking.theorem_1_2` and `PrimitiveIntegralPacking.theorem_1_2_effective` prove the density-one power saving with the single concrete positive rational `explicitEta : ℚ` for every primitive integral packing. The constant may depend on the packing. Their only axioms are `propext`, `Classical.choice` and `Quot.sound`. The geometric correspondence and the mod-24 criterion are proved without admissions.

Import `Kontorovich` for Theorem 1.2, `theorem_1_2_effective` and the packing model, `Kontorovich.ApollonianLocalGlobal.PackingEffective` for the quantitative bounds, or `Kontorovich.ApollonianLocalGlobal.All` for the complete development.

**Effectivity.** All three lower bounds entering `BKCountingInputs.fromGaps` are evaluated explicitly in Lean: `1/100` for δ−1 (`Growth.exponent_bounds`), `scalarExplicitGap = (1/3)^11234000` for the uniform scalar gap in (4.6) (`EffectiveGap.lean`, using `EffectiveSmooth.lean`, `SelbergGapBrooks.lean` and `EffectiveExpansion.lean`), and `capExplicitSaving = scalarExplicitGap / 16000` for the common cap saving δ−θ in (4.10) (`EffectiveBisector.lean`). For 0 < h ≤ 1 both cap boundary bounds are at most max(D,8) h^min(κ,1/2), so one application of (4.10) supplies both rates with identical constants. The resulting margin is `explicitMargin = capExplicitSaving / 22` and `explicitEta = effectiveSaving explicitMargin`.

The definition of `missing` tests every positive modulus. `gasket_admissible` proves the reduction to 24. `unitGasket` applies `CircleFrame.ofEuclideanPacking` to the four circles given by their centers and signed curvatures. `unitGasket_bends` checks the initial bends (−1, 2, 2, 3).

## Dependency status

The proof of `theorem_1_2` uses `theorem_1_2_effective`. The explicit counting estimates give `BKApprox.rates`, then `shell_estimate_at`, `analytic_estimate_at` and `exception_count_effective` give the bound for a seed. The statements `shell_estimate` and `analytic_estimate` with existential rates are separate corollaries.

| Result | Hypotheses supplied by caller | Project admissions inherited by the proof |
|---|---|---|
| `PrimitiveIntegralPacking.theorem_1_2`, `PrimitiveIntegralPacking.theorem_1_2_effective`, `exists_explicit_counting_approx` | None beyond their packing or seed data | None |
| `PrimitiveIntegralPacking.effective_from_counting` | `BKCountingInputs` and `BKApprox` | None |
| `bk_counting_inputs_effective`, `varju_theorem_A1_effective` | None | None |
| `exists_poincare_data_for_mode`, `selberg_hasCongruenceSpectralGap` | Positive level divisible by four. The first also takes a mode m ≥ 1. | None |
| `selberg_brooks_congruence_gap` | A subgroup containing Γ(4) with a nonempty finite symmetric generating set. | None |
| `sl2_congruence_dirichlet_gap_explicit` | Selberg’s variational bound 3/16 at every positive level divisible by four. In `varjuReal_congruence_gap_explicit`, `selberg_hasCongruenceSpectralGap` supplies this bound. | None |
| `bkH3_level_one_base_gap_explicit`, `bk_apollonian_combinatorial_to_geometric_effective` | 101/100 ≤ δ < 2 and a probability ν whose Poisson transform, scaled by a positive constant, is invariant at level one and has unit L² norm on the base domain. The proof of `bk_counting_inputs_effective` supplies these data. | None |
| `patterson_sullivan_square_integrable` | Signed level-one exponent, orbital probability with the cap bound, and a fundamental domain | None. `bk_counting_inputs_effective` obtains the probability from `shell_base_geometry`, proves the cap bound and normalizes the Poisson transform. |
| `PrimitiveIntegralPacking.effective_bound`, `shell_estimate_at`, `analytic_estimate_at` | `BKRateData g` | None |
| `shell_base_geometry` | None | None |
| `shell_window_data` | Cap rates and geometric data | None |
| `PrimitiveIntegralPacking.gasketBends_eq`, `PrimitiveIntegralPacking.gasket_disjoint`, `admissible_iff_mod24`, `apollonian_critical_exponent_bounds` | The stated model data | None |
| `BKApprox.margin_spec`, `WordShell.small_arc_bound`, `WordShell.medium_range`, `WordShell.energy_of_ranges`, `shell_scale_selection`, `exception_count_of_label_estimates` | The stated approximation or estimate data | None |

## Proof by section

[Numbered estimates](NumberedEstimates.lean) gives the seven statements for §§5–9. Theorem 1.2 and these corollaries use the same construction in `paper_shells_at`. The latter specialize it to `explicitEta` via `paper_shell_exists`. The threshold depends on the seed and works simultaneously for every label and residue. The corollaries require no analytic estimates from the caller. Import `Kontorovich.ApollonianLocalGlobal` for the seven estimates and `Kontorovich.ApollonianLocalGlobal.All` for the additional matrix check `lemma_2_2_generators`.

| Paper | Lean results | Status |
|---|---|---|
| §§1–2 | `CircleFrame.ofEuclideanPacking`, `fills_gap_iff`, `gap_refined_iff`, `gasket_disjoint`, `gasketBends_eq` | Euclidean contact, recursive insertion, global non-overlap and orbit correspondence proved |
| §2 | `admissible_iff_mod24`, `label_admissible_iff_mod24`, `count_le_label_losses`, `lemma_2_2_generators`, `spin_group_iff`, `localOrbit_crt`, `localOrbit_eq_primitiveCone` | Mod-24 criterion proved for the orbit and each label |
| §3 | `bkWeightedUpsilon_eq`, `bkSpatialBox_grid`, `spinList_exists`, `WordShell.spin_fibre`, `shell_fibre_scale` | Unit-integral cutoff with the compensating mass squared. One lift per central pair. Product multiplicities retained and bounded |
| Remark 4.2 | `Growth.exponent_bounds`, `apollonian_critical_exponent_bounds` | 101/100 ≤ δ ≤ 7/4 for the orbital series, without using Hausdorff dimension |
| §4 and Appendix A | `h3BaseDomain_fundamental`, `varju_large_prime_word`, `varju_lemma_A3`, `varju_theorem_A1_effective`, `bk_apollonian_combinatorial_to_geometric_effective` | Fundamental domain and expansion proved. At most 72 pairs for p ≥ 5 and 10¹³ uniformly. Decay uses the matrix coefficient estimate |
| Lemmas 5.1–5.3 | `lemma_5_1`, `lemma_5_2`, `SpinKernel.sharp_weighted`, `spin_bend_band_count`, `shell_modular_scale` | Two-sided annular discrepancy and modular count for the selected lists. The weighted comparison includes both boundary layers and phase variation. |
| Lemma 5.4 | `spin_double_pole`, `spinFirstBand_count`, `spin_inner_cells`, `shell_window_data` | Disjoint sectors and positive angular mass proved under the stated geometry and cap count |
| §5.2 | `minor_equal_bend_bound`, `collision_primitive_representation_normal_form`, `collision_prop_5_14_indexed` | The paired estimate uses the scaled dual difference. The collision estimate counts occurrences with multiplicity. |
| §6 | `theorem_6_1`, `theorem_6_2` | On the open shell the normalized major term is at least 2−1/R. The truncated major term is at least 1/2 outside at most 152N/R exceptions. |
| §§7–9 | `theorem_7_3`, `theorem_8_5`, `theorem_9_5` | Each sum of arc integrals is at most N/(3R) for the same selected shell, where N = 2ᵏ and R = N^η. |
| Conclusion | `paper_shells_at`, `shell_estimate_at`, `analytic_estimate_at`, `exception_count_effective` | The same weighted family satisfies all four bounds using the proved counting estimates |

`PaperCorrections.lean` contains 17 independent checks of formulas, conventions and omitted cases. The [comparison](math_deviations.md) identifies the scope of each witness. The raw bisector convention is tested separately in `BisectorCountMain.lean`.

**Ground state.** `h3_core_l2` treats the separated part of the simple chamber. `h3_simple_l2` covers the six coordinate pairs by moving each to the north end. `h3_doubled_l2` treats the reflected half by translation by two. `ps_l2_of_chamber_box` then transfers the estimate to any base fundamental domain.

## Analytic inputs

The proof of Theorem 1.2 uses `spin_boundary_probability_and_cap_bound`, `bkH3_level_one_base_gap_explicit`, `bk_apollonian_combinatorial_to_geometric_effective` and `bk_spherical_rayleigh_witness`. The separate qualitative transfer `bk_scalar_gap_of_expansion` takes expansion as a premise. The count uses the forward endpoints of g and g⁻¹. `raw_right_bisector_formula_false` explains why testing both north-pole images would require reflecting the second cap.

The boundary measure supplies both the angular count and the normalized ground state. The signed chamber proof gives square integrability for that same probability.

**Matrix coefficients · proof deviation.** [Kontorovich–Oh, Proposition 5.3](https://arxiv.org/pdf/0811.2236#page=27) uses a direct integral and a tensor product with the complementary series at 3−s₀. The Lean proof uses the Bochner–Godement measure for the spherical part and a minimal compact type for nonspherical irreducibles. `bk_irreducible_nonspherical_norm` proves reduced norm domination on irreducibles. `bk_nonspherical_norm` transfers it through pure states. `kontorovich_oh_matrix_coefficient` combines the spherical lift and CHH estimates. No external assumptions remain in Theorem 1.2.

**Angular counting.** In `EffectiveBisector.lean`, `bk_counting_inputs_effective` uses `eff_complete_caps` to supply the common `CapRate.count` with saving at least `scalarExplicitGap / 16000`. Both cap families use the same normalized ground state and boundary probability.

## Reuse

Direct imports from TauCeti, PaperLib and the vendored sources, grouped by module prefix.

| Prefix | Modules |
|---|---|
| `Kontorovich.Vendored.DZ` | `HarmonicAnalysis.Fourier.Sphere.PolynomialFunkHecke`, `HarmonicAnalysis.Fourier.SphericalHarmonics.LegendreBeta`, `MeasureTheory.Sphere.HeightDistribution`, `MeasureTheory.StereographicProjection.MeasureTransport` |
| `Kontorovich.Vendored.OAI` | `Uniform` |
| `PaperLib` | `InformationTheory.QuantumEntropy.BlochSphere`, `NumberTheory.Analytic.FareyArcs.Basic`, `NumberTheory.Analytic.FareyArcs.Defs`, `NumberTheory.DirichletCharacter.RamanujanPrimePower`, `NumberTheory.DirichletCharacter.RamanujanSum`, `NumberTheory.Kloosterman.CompositeBound`, `RepresentationTheory.Compact.PeterWeylCharInterop.IsotypicProjectionSchurBridge` |
| `TauCeti.Analysis` | `Calculus.IteratedFDeriv.Prod`, `Calculus.LineDeriv.Basic`, `Calculus.ParametricIntegral.Basic`, `Distribution.DuBoisReymond`, `Fourier.ChangeOfVariables`, `Fourier.PoissonSummation`, `InnerProductSpace.ProjValMeasure.Representation.OfRepresentation`, `Normed.Operator.Basic`, `Sobolev.WeakDeriv.Interval`, `VonNeumannAlgebra.Density`, `VonNeumannAlgebra.Kaplansky` |
| `TauCeti` | `Data.ZMod.Count`, `Data.ZMod.PrincipalUnits`, `LinearAlgebra.Matrix.SpecialLinearGroup.Cartan`, `MeasureTheory.Function.Lp.GroupConvolution`, `MeasureTheory.Group.Convolution.Pointwise`, `MeasureTheory.Group.Convolution.Support`, `MeasureTheory.Integral.Bochner.Set`, `MeasureTheory.Integral.IntervalIntegral.Primitive`, `NumberTheory.BinaryQuadraticForm.Basic`, `RepresentationTheory.Compact.Haar`, `RepresentationTheory.Compact.UnitaryModel`, `RepresentationTheory.Continuous.Character`, `RepresentationTheory.Continuous.LeftRegular.Basic`, `RepresentationTheory.SU2.Exhaustion`, `RepresentationTheory.SU2.Weyl.Integration` |

## Checking dependencies

After building `Kontorovich`, run `lake env lean --stdin` from the project root with the following input. Both declarations return `#[propext, Classical.choice, Quot.sound]`.

```lean
import Lean
import Kontorovich
open Lean Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
#eval show Lean.CoreM Unit from do
  for n in [``theorem_1_2, ``theorem_1_2_effective] do
    IO.println s!"{n}: {← Lean.collectAxioms n}"
```
