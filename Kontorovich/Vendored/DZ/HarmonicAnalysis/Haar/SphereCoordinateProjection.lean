/-
Adapted from DedekindZetaZeroFree, commit 896b6774bdc04a2817877c333878d9b6738eb543.
Source: DedekindZetaZeroFree/HarmonicAnalysis/Haar/SphereCoordinateProjection.lean.
Licensed under Apache-2.0. See Kontorovich/Vendored/DZ/LICENSE.
Uses the local namespace on Lean 4.36.
-/
module

public import Kontorovich.Vendored.DZ.MeasureTheory.Sphere.HeightDistribution

@[expose] public section

namespace Kontorovich.Vendored.DZ.ComplexFractionalInverse.KernelMass
open MeasureTheory Set
open scoped ENNReal Pointwise

theorem normalized_area_coordinate_projection :
    Measure.map
      (fun y : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
        (1 - (y : EuclideanSpace ℝ (Fin 3)) 0) / 2)
      (((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ)⁻¹ •
        (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) =
      (volume : Measure ℝ).restrict (Icc 0 1) := by
  exact RawSphereProjection.normalized_coordinate_projection

end Kontorovich.Vendored.DZ.ComplexFractionalInverse.KernelMass
