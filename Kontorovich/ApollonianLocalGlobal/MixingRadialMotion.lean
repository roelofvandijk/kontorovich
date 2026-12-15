module
public import Kontorovich.ApollonianLocalGlobal.MixingRadialEquation
import Kontorovich.ApollonianLocalGlobal.MixingBoostAdjoint
import Kontorovich.ApollonianLocalGlobal.MixingKWeight
import Kontorovich.ApollonianLocalGlobal.MixingContact
import Kontorovich.ApollonianLocalGlobal.MixingRadialBound
import Kontorovich.ApollonianLocalGlobal.MixingRadialSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

theorem bk_equal_axis (n : ℕ) {v w : V} (hv : bkSmoothVector ρ v)
    (hp : bkKTypeProj ρ n v = v) (t D : ℝ)
    (hl : ∀ x ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      (⟪ρ.operator (bkBoost 0 t) x,w⟫_ℂ).re = D * (⟪x,v⟫_ℂ).re) (hw : bkSmoothVector ρ w)
    (hq : bkKTypeProj ρ n w = w)
    (hr : ∀ y ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      (⟪ρ.operator (bkBoost 0 t) v,y⟫_ℂ).re = D * (⟪w,y⟫_ℂ).re)
    (hD : 0 < D) :
    ‖bkKDerivative ρ 0 v‖^2 = ‖bkKDerivative ρ 0 w‖^2 := by
  have he := bk_rotation_support ρ n hv hp (ρ.operator (bkBoost 0 t)) D hl 0
  have hu := bkKDerivative_smooth ρ 0 hv
  have hv' := bkSmoothVector_boost_translate ρ hv (bkBoost 0 t)
  have hw' := bkKDerivative_smooth ρ 0 hw
  have hq' := bkKTypeProj_kDerivative_of_eq ρ n 0 hw' (bkKTypeProj_kDerivative_of_eq ρ n 0 hw hq)
  rw [bkBoost_adjoint_kDerivative_zero ρ hu, bkBoost_adjoint_kDerivative_zero ρ hv,
    bk_rotation_skew ρ 0 (bkKDerivative_smooth ρ 0 hv') hw,
    bk_rotation_skew ρ 0 hv' hw', neg_neg, hr _ ⟨_,hq'⟩,
    ← inner_conj_symm w (bkKDerivative ρ 0 (bkKDerivative ρ 0 w)),Complex.conj_re,
    bk_rotation_energy ρ 0 hw] at he
  exact (neg_inj.mp (mul_left_cancel₀ hD.ne' he)).symm

theorem bk_radial_equation (n : ℕ) {v w : V} (hv : bkSmoothVector ρ v)
    (hp : bkKTypeProj ρ n v = v) (t D : ℝ)
    (hl : ∀ x ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      (⟪ρ.operator (bkBoost 0 t) x,w⟫_ℂ).re = D * (⟪x,v⟫_ℂ).re) (hw : bkSmoothVector ρ w)
    (hmin : ∀ m < n, bkKTypeProj ρ m = 0) :
    Real.sinh (2*t) * ((n:ℝ) * (⟪ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 0 v),w⟫_ℂ).re) =
    (⟪ρ.operator (bkBoost 0 t) (bkKDerivative ρ 1 v),bkKDerivative ρ 1 w⟫_ℂ).re +
    (⟪ρ.operator (bkBoost 0 t) (bkKDerivative ρ 2 v),bkKDerivative ρ 2 w⟫_ℂ).re -
    Real.cosh (2*t)*D*(‖bkKDerivative ρ 1 v‖^2+‖bkKDerivative ρ 2 v‖^2) := by
  have h := bk_transverse_coefficient ρ n hv hp t D hl hmin
  have hu1 := bkKDerivative_smooth ρ 1 hv
  have hu2 := bkKDerivative_smooth ρ 2 hv
  have h1 := congrArg (fun z : V => (⟪z,w⟫_ℂ).re) (bkBoost_sinh_operator_boostDerivative_one ρ hu2 t)
  have h2 := congrArg (fun z : V => (⟪z,w⟫_ℂ).re) (bkBoost_sinh_operator_boostDerivative_two ρ hu1 t)
  simp only [inner_smul_left,inner_sub_left,Complex.sub_re,Complex.conj_ofReal,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at h1 h2
  rw [bk_rotation_skew ρ 2 (bkSmoothVector_boost_translate ρ hu2 _) hw,
      bk_rotation_support ρ n hv hp _ D hl 2] at h1
  rw [bk_rotation_skew ρ 1 (bkSmoothVector_boost_translate ρ hu1 _) hw,
      bk_rotation_support ρ n hv hp _ D hl 1] at h2
  linear_combination Real.sinh (2*t) * h - h1 + h2

public theorem bk_minimal_contact (n : ℕ)
    [Module.Finite ℂ (LinearMap.range (bkKTypeProj ρ n).toLinearMap)]
    (hn : 0 < n) (hmin : ∀ m < n, bkKTypeProj ρ m = 0) (t : ℝ) (ht : 0 < t) (v w : V)
    (hv : v ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap)
    (hw : w ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap)
    (hv1 : ‖v‖ = 1) (hw1 : ‖w‖ = 1)
    (hmax : ∀ x ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap,
      ∀ y ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap, ‖x‖ = 1 → ‖y‖ = 1 →
      (⟪ρ.operator (bkBoost 0 t) x,y⟫_ℂ).re ≤ (⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ).re)
    (hD : 0 < (⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ).re) :
    (⟪ρ.operator (bkBoost 0 t) (bkBoostDerivative ρ 0 v),w⟫_ℂ).re ≤
      -2 * Real.tanh t * (⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ).re := by
  let W := LinearMap.range (bkKTypeProj ρ n).toLinearMap
  let : ProperSpace W := FiniteDimensional.proper ℂ W
  let T := ρ.operator (bkBoost 0 t)
  let D := (⟪T v,w⟫_ℂ).re
  obtain ⟨hb,hl,hr⟩ := bk_matrixCoefficient_real_maximality W T D hD hv hw hv1 hw1 rfl hmax
  have fix (x : V) (hx : x ∈ W) : bkKTypeProj ρ n x = x := by
    obtain ⟨z,rfl⟩ := hx
    change bkKTypeProj ρ n (bkKTypeProj ρ n z) = bkKTypeProj ρ n z
    rw [bkKTypeProj_comp,ite_eq_left rfl]
  have sv := bkSmoothVector_of_mem_kTypeProj_range ρ n hv
  have sw := bkSmoothVector_of_mem_kTypeProj_range ρ n hw
  have pv := fix v hv
  have pw := fix w hw
  have ev := bk_type_energy ρ n sv pv hv1
  have ew := bk_type_energy ρ n sw pw hw1
  have e0 := bk_equal_axis ρ n sv pv t D hl sw pw hr hD
  have bd := bkKDerivative_zero_norm_le_of_type ρ n v pv
  rw [hv1,mul_one] at bd
  have hx (i : Fin 3) := hb (bkKDerivative ρ i v) ⟨_,bkKTypeProj_kDerivative_of_eq ρ n i sv pv⟩
    (bkKDerivative ρ i w) ⟨_,bkKTypeProj_kDerivative_of_eq ρ n i sw pw⟩
  refine bk_radial_contact (by exact_mod_cast hn : 0 < (n:ℝ)) ht hD
    (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) ?_ ?_ (hx 1) (hx 2)
    (bk_radial_equation ρ n sv pv t D hl sw hmin)
  · nlinarith only [ev,pow_le_pow_left₀ (norm_nonneg _) bd 2]
  · linarith only [ev,ew,e0]

end Kontorovich.ApollonianLocalGlobal
