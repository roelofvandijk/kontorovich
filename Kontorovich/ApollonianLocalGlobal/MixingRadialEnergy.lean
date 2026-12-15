module
public import Kontorovich.ApollonianLocalGlobal.MixingKCasimir
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

omit [CompleteSpace V] in
public theorem bk_rotation_energy (i : Fin 3) {v : V} (hv : bkSmoothVector ρ v) :
    (⟪bkKDerivative ρ i (bkKDerivative ρ i v),v⟫_ℂ).re = -‖bkKDerivative ρ i v‖^2 := by
  rw [bkKDerivative_skew_adjoint ρ i
    (bkSmoothVector_kOrbit_differentiableAt ρ (bkKDerivative_smooth ρ i hv) i)
    (bkSmoothVector_kOrbit_differentiableAt ρ hv i), Complex.neg_re, inner_self_eq_norm_sq_to_K]
  simp [pow_two]

public theorem bk_type_energy (n : ℕ) {v : V} (hv : bkSmoothVector ρ v)
    (hp : bkKTypeProj ρ n v = v) (hn : ‖v‖ = 1) :
    ‖bkKDerivative ρ 0 v‖^2 + ‖bkKDerivative ρ 1 v‖^2 + ‖bkKDerivative ρ 2 v‖^2 =
      (n:ℝ)*(n+2) := by
  have h := congrArg (fun x : V => (⟪x,v⟫_ℂ).re) (bkCasimir_of_kType ρ n hv hp)
  simp [bkCasimir, Fin.sum_univ_succ, inner_add_left, bk_rotation_energy ρ _ hv,
    inner_smul_left, inner_self_eq_norm_sq_to_K, hn] at h
  linarith


public theorem bk_rotation_support (n : ℕ) {v w : V} (hv : bkSmoothVector ρ v)
    (hp : bkKTypeProj ρ n v = v) (T : V ≃ₗᵢ[ℂ] V) (D : ℝ)
    (h : ∀ x ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      (⟪T x,w⟫_ℂ).re = D * (⟪x,v⟫_ℂ).re) (i : Fin 3) :
    (⟪T (bkKDerivative ρ i (bkKDerivative ρ i v)),w⟫_ℂ).re =
      D * (-‖bkKDerivative ρ i v‖^2) := by
  have hh := bkKTypeProj_kDerivative_of_eq ρ n i (bkKDerivative_smooth ρ i hv)
    (bkKTypeProj_kDerivative_of_eq ρ n i hv hp)
  rw [h _ ⟨_,hh⟩,bk_rotation_energy ρ i hv]

omit [CompleteSpace V] in
public theorem bk_rotation_skew (i : Fin 3) {v w : V}
    (hv : bkSmoothVector ρ v) (hw : bkSmoothVector ρ w) :
    (⟪bkKDerivative ρ i v,w⟫_ℂ).re = -(⟪v,bkKDerivative ρ i w⟫_ℂ).re := by
  rw [bkKDerivative_skew_adjoint ρ i (bkSmoothVector_kOrbit_differentiableAt ρ hv i)
    (bkSmoothVector_kOrbit_differentiableAt ρ hw i),Complex.neg_re]

end Kontorovich.ApollonianLocalGlobal
