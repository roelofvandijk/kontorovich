module
public import Kontorovich.ApollonianLocalGlobal.MixingBoostDeriv
public import Kontorovich.ApollonianLocalGlobal.MixingKCasimir
import Kontorovich.ApollonianLocalGlobal.MixingSmoothDomain
import Kontorovich.ApollonianLocalGlobal.MixingCross
import Kontorovich.ApollonianLocalGlobal.MixingBoostBracket
import Mathlib.Tactic.Choose

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

public theorem bk_minimal_transverse (n : ℕ) (hmin : ∀ m < n, bkKTypeProj ρ m = 0)
    {v : V} (hv : bkSmoothVector ρ v) (hp : bkKTypeProj ρ n v = v) :
    bkBoostDerivative ρ 1 (bkKDerivative ρ 2 v) -
      bkBoostDerivative ρ 2 (bkKDerivative ρ 1 v) + (n:ℂ) • bkBoostDerivative ρ 0 v =
    ((n:ℂ)+2) • bkKTypeProj ρ n (bkBoostDerivative ρ 0 v) := by
  choose U hU using fun i => bk_curve_linear ρ (bkKCurve i) (bkKDerivative ρ i)
    (fun _ hx => (bkSmoothVector_kOrbit_differentiableAt ρ hx i).hasDerivAt)
    (fun _ hx => bkKDerivative_smooth ρ i hx)
  choose P hP using fun i => bk_curve_linear ρ (bkBoost i) (bkBoostDerivative ρ i)
    (fun _ hx => bkBoost_orbit_hasDerivAt_zero ρ hx i)
    (fun _ hx => bkBoostDerivative_smooth ρ hx i)
  have sm (x : bkSmoothDomain ρ) := (bkSmoothDomain_iff ρ _).mp x.property
  have hu : BKRotationTriple U U := by
    constructor <;> intro i x <;> apply Subtype.ext <;>
      simp only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,hU]
    · exact bkKDerivative_compact_cyclic ρ (sm x) i
    · exact bkKDerivative_compact_reverse ρ (sm x) i
  have hb : BKRotationTriple U P := by
    constructor <;> intro i x <;> apply Subtype.ext <;>
      simp only [Submodule.coe_add,Submodule.coe_sub,Submodule.coe_smul_of_tower,hU,hP]
    · exact bkKDerivative_boost_diagonal ρ (sm x) i
    · exact bkKDerivative_boost_cyclic ρ (sm x) i
    · exact bkKDerivative_boost_reverse ρ (sm x) i
  have hc (x : bkSmoothDomain ρ) : (bkCompactSquare U x).val = bkCasimir ρ x.val := by
    simp [bkCompactSquare,bkCasimir,LinearMap.sum_apply,hU]
  let z : bkSmoothDomain ρ := ⟨v,(bkSmoothDomain_iff ρ v).mpr hv⟩
  have hz : bkCompactSquare U z = (-((n:ℂ)*(n+2))) • z := by
    apply Subtype.ext
    rw [hc]
    exact bkCasimir_of_kType ρ n hv hp
  have hh := bk_minimal_boost_identity U P hu hb n z hz (bkSmoothDomain ρ).subtype
    (fun m => (bkKTypeProj ρ m).toLinearMap) (fun _ _ => bkKTypeProj_ext ρ)
    (by
      intro m
      simp only [ContinuousLinearMap.coe_coe,bkKTypeProj_comp]
      split
      · subst m; rfl
      · rfl)
    (by intro m hm; rw [hmin m hm]; rfl)
    (by
      intro m x
      simp only [Submodule.subtype_apply,ContinuousLinearMap.coe_coe,hc]
      exact bkKTypeProj_casimir ρ m (sm x))
  simpa only [Submodule.subtype_apply,Submodule.coe_add,Submodule.coe_sub,
    Submodule.coe_smul_of_tower,hP,hU,ContinuousLinearMap.coe_coe,z] using hh

end Kontorovich.ApollonianLocalGlobal
