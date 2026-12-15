module

public import Kontorovich.ApollonianLocalGlobal.BisectorCountBump
public import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere

/-! Compact averaging for the zero twist mode of BK (4.10). -/

public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory

/-- On the compact subgroup, projective normalization is trivial.
The inverse orbit of any point therefore has normalized spherical area law. -/
theorem bcr_k_avg_eq_sphere (μK : Measure bkRayleighCompactSubgroup)
    [IsProbabilityMeasure μK] [μK.IsMulLeftInvariant]
    {h : BisectorSphere → ℝ} (hh : Continuous h) (w : BisectorSphere) :
    (∫ k : bkRayleighCompactSubgroup, h (bkBoundaryAction k⁻¹.val w) ∂μK) =
      ∫ u : BisectorSphere, h u ∂bkSphereArea := by
  have hact (k : bkRayleighCompactSubgroup) : bkBoundaryAction k.val w = su2SphereAct k w := by
    apply spinLine_injective
    have htr : (bisectorHyperbolicAction k.val (spinLine w)).trace = 1 := by
      unfold bisectorHyperbolicAction
      rw [Matrix.trace_mul_cycle, k.property, one_mul, spinLine_trace]
    rw [spinLine_bkBoundaryAction, boundaryProjectorAction, htr, inv_one, one_smul,
      su2SphereAct_spinLine]
  simp_rw [hact]
  exact su2_sphere_avg_eq_sphere_integral μK hh w

end Kontorovich.ApollonianLocalGlobal
