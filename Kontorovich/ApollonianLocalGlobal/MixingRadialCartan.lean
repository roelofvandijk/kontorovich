module
public import Kontorovich.ApollonianLocalGlobal.MixingBoost
public import Kontorovich.ApollonianLocalGlobal.MixingKCasimirBasic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable (ρ : BKUnitaryAction V)
local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

theorem bk_cartan_boost (t : ℝ) : bkCartanA t = bkBoost 0 (t/2) := by
  apply Subtype.ext
  change (bkCartanA t : Matrix (Fin 2) (Fin 2) ℂ) = (bkBoost 0 (t/2) : Matrix (Fin 2) (Fin 2) ℂ)
  rw [bkBoost_zero_matrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bkCartanA]

theorem bk_cosh_bound (g : BKSpinGroup) :
    1 / Real.cosh (bkCartanT g / 2)^2 ≤ 4 * (bkFrobenius g)^(-(2:ℝ)) := by
  have hh := Real.cosh_two_mul (bkCartanT g / 2)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at hh
  have hg := bkFrobenius_pos g
  have hc := Real.cosh_pos (bkCartanT g / 2)
  rw [Real.rpow_neg hg.le, Real.rpow_two]
  field_simp
  linarith [two_mul_cosh_bkCartanT g, Real.cosh_sq_sub_sinh_sq (bkCartanT g / 2)]

public theorem bk_minimal_cartan_bound (n : ℕ)
    (h : ∀ t : ℝ, 0 ≤ t → ∀ v w : V, bkKTypeProj ρ n v = v → bkKTypeProj ρ n w = w →
      ‖v‖ = 1 → ‖w‖ = 1 → ‖⟪ρ.operator (bkBoost 0 t) v,w⟫_ℂ‖ ≤ 1 / Real.cosh t ^ 2)
    {v : V} (hp : bkKTypeProj ρ n v = v) (hv : ‖v‖ = 1) (g : BKSpinGroup) :
    ‖⟪ρ.operator g v,v⟫_ℂ‖ ≤ 4 * (bkFrobenius g)^(-(2:ℝ)) := by
  obtain ⟨k,l,he⟩ := bkCartanKAK g
  refine le_trans ?_ (bk_cosh_bound g)
  conv_lhs => rw [he, ρ.map_mul, ρ.map_mul, bkUnitaryAction_inner_inv, bk_cartan_boost]
  change ‖⟪ρ.operator (bkBoost 0 (bkCartanT g / 2)) (ρ.operator l.val v), ρ.operator (k⁻¹).val v⟫_ℂ‖ ≤ _
  exact h (bkCartanT g / 2) (div_nonneg (bkCartanT_nonneg g) (by norm_num)) _ _
    (bkKTypeProj_operator_of_eq ρ n l hp) (bkKTypeProj_operator_of_eq ρ n k⁻¹ hp)
    ((ρ.operator l.val).norm_map v |>.trans hv) ((ρ.operator (k⁻¹).val).norm_map v |>.trans hv)

end Kontorovich.ApollonianLocalGlobal
