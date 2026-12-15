module
public import Kontorovich.ApollonianLocalGlobal.MixingBoostMinimal
public import Kontorovich.ApollonianLocalGlobal.MixingRadialEnergy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

theorem bk_projected_longitudinal (n : ℕ) {v w : V} (hv : bkSmoothVector ρ v)
    (hp : bkKTypeProj ρ n v = v) (t D : ℝ)
    (hl : ∀ x ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      (⟪ρ.operator (bkBoost 0 t) x,w⟫_ℂ).re = D * (⟪x,v⟫_ℂ).re) :
    (⟪ρ.operator (bkBoost 0 t) (bkKTypeProj ρ n (bkBoostDerivative ρ 0 v)),w⟫_ℂ).re = 0 := by
  rw [hl (bkKTypeProj ρ n (bkBoostDerivative ρ 0 v)) ⟨bkBoostDerivative ρ 0 v,rfl⟩,bkKTypeProj_selfAdjoint, hp]
  have h := congrArg Complex.re (bkBoostDerivative_skew_adjoint ρ 0 hv hv)
  rw [Complex.neg_re, ← inner_conj_symm v (bkBoostDerivative ρ 0 v), Complex.conj_re] at h
  have he : (⟪bkBoostDerivative ρ 0 v,v⟫_ℂ).re = 0 := by linarith
  rw [he,mul_zero]

public theorem bk_transverse_coefficient (n : ℕ) {v w : V} (hv : bkSmoothVector ρ v)
    (hp : bkKTypeProj ρ n v = v) (t D : ℝ)
    (hl : ∀ x ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      (⟪ρ.operator (bkBoost 0 t) x,w⟫_ℂ).re = D * (⟪x,v⟫_ℂ).re) (hmin : ∀ m < n, bkKTypeProj ρ m = 0) :
    (⟪ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 1 (bkKDerivative ρ 2 v)),w⟫_ℂ).re -
    (⟪ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 2 (bkKDerivative ρ 1 v)),w⟫_ℂ).re +
    (n:ℝ) * (⟪ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 0 v),w⟫_ℂ).re = 0 := by
  have h := congrArg (fun z : V => (⟪ρ.operator (bkBoost 0 t) z,w⟫_ℂ).re)
    (bk_minimal_transverse ρ n hmin hv hp)
  simpa [map_add,map_sub,map_smul,inner_add_left,inner_sub_left,inner_smul_left,
    bk_projected_longitudinal ρ n hv hp t D hl] using h

end Kontorovich.ApollonianLocalGlobal
