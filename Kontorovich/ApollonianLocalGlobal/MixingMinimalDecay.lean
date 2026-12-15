module
public import Kontorovich.ApollonianLocalGlobal.MixingAlmostL2
import Kontorovich.ApollonianLocalGlobal.MixingRadialMotion
import Kontorovich.ApollonianLocalGlobal.MixingRadialBound
import Kontorovich.ApollonianLocalGlobal.MixingRadialCartan
import Kontorovich.ApollonianLocalGlobal.MixingNonsphericalMinimum
import Kontorovich.ApollonianLocalGlobal.MixingNonsphericalMultiplicity

/-! BK following (4.7). A minimal nonzero compact type in a nonspherical
irreducible action supplies a diagonal coefficient with almost L² decay. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

public theorem bk_irreducible_nonspherical_norm (hirr : BKTopologicallyIrreducible ρ)
    (hk : bkKFixedSubspace ρ = ⊥) (f : BKTestFun) :
    ‖bkIntRep ρ f‖ ≤ ‖bkIntRep bkLeftReg f‖ := by
  let : Nontrivial V := hirr.1
  obtain ⟨n,hn,hne,hmin⟩ := bk_exists_pos_least_nonzero_ktype ρ hk
  let : Module.Finite ℂ (LinearMap.range (bkKTypeProj ρ n).toLinearMap) :=
    bkIrreducible_ktype_finite ρ hirr n
  obtain ⟨x,hx⟩ : ∃ x : V, bkKTypeProj ρ n x ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  let y := bkKTypeProj ρ n x
  let v := ((‖y‖ : ℂ)⁻¹) • y
  have hv : ‖v‖ = 1 := by
    unfold v
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg y),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]
  have hp : bkKTypeProj ρ n v = v := by
    unfold v y
    rw [map_smul,bkKTypeProj_comp,ite_eq_left rfl]
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  exact bk_almostL2_intRep_norm_le ρ hirr v hv0
    (bk_minimal_cartan_bound ρ n (bk_radial_bound ρ n (bk_minimal_contact ρ n hn hmin)) hp hv) f

end Kontorovich.ApollonianLocalGlobal
