/-
Adapted from DedekindZetaZeroFree, commit 896b6774bdc04a2817877c333878d9b6738eb543.
Source: DedekindZetaZeroFree/RepresentationTheory/PrincipalSeries/Complex/HarmonicKTypes.lean.
Licensed under Apache-2.0. See Kontorovich/Vendored/DZ/LICENSE.
Uses the local namespace on Lean 4.36.
-/
module
public import Mathlib.Algebra.MvPolynomial.PDeriv

public import Kontorovich.Vendored.DZ.RepresentationTheory.PrincipalSeries.ComplexChartsAndSphericalSections
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

@[expose] public section

namespace Kontorovich.Vendored.DZ.KPCplxHarmonicIntertwinerSpectrum
open KPCplxCharacterHaar KPCplxPrincipalSeriesCharts MeasureTheory
open scoped BigOperators

noncomputable def compactSphereCoordinate (k : ComplexSU2) : Fin 3 → ℂ :=
  let m : Matrix (Fin 2) (Fin 2) ℂ := k
  ![(2 * (m 1 0 * star (m 1 1)).re : ℝ),
    (2 * (m 1 0 * star (m 1 1)).im : ℝ),
    (‖m 1 0‖ ^ 2 - ‖m 1 1‖ ^ 2 : ℝ)]

noncomputable def polynomialLaplacian :
    MvPolynomial (Fin 3) ℂ →ₗ[ℂ] MvPolynomial (Fin 3) ℂ :=
  ∑ i : Fin 3, (MvPolynomial.pderiv i).toLinearMap.comp
    (MvPolynomial.pderiv i).toLinearMap

noncomputable def harmonicPolynomials (ℓ : ℕ) : Submodule ℂ (MvPolynomial (Fin 3) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin 3) ℂ ℓ ⊓ polynomialLaplacian.ker

noncomputable def compactRestriction (s : ℝ) : PrincipalSeries s →ₗ[ℂ] (ComplexSU2 → ℂ) where
  toFun f k := f (complexSU2Embedding k)
  map_add' _f _h := rfl
  map_smul' _c _f := rfl

noncomputable def polynomialCompactRestriction :
    MvPolynomial (Fin 3) ℂ →ₗ[ℂ] (ComplexSU2 → ℂ) where
  toFun p k := MvPolynomial.eval (compactSphereCoordinate k) p
  map_add' p q := by ext k; simp
  map_smul' c p := by ext k; simp

noncomputable def harmonicKType (s : ℝ) (ℓ : ℕ) : Submodule ℂ (PrincipalSeries s) :=
  ((harmonicPolynomials ℓ).map polynomialCompactRestriction).comap (compactRestriction s)

def IsKInvariant (s : ℝ) (U : Submodule ℂ (PrincipalSeries s)) : Prop :=
  ∀ (k : compactSubgroup) (f : PrincipalSeries s), f ∈ U → pi s k f ∈ U

def KEquivalent (s : ℝ) (U V : Submodule ℂ (PrincipalSeries s)) : Prop :=
  ∃ e : U ≃ₗ[ℂ] V, ∀ (k : compactSubgroup) (u v : U),
    (v : PrincipalSeries s) = pi s k u →
      (e v : PrincipalSeries s) = pi s k (e u)

end Kontorovich.Vendored.DZ.KPCplxHarmonicIntertwinerSpectrum
