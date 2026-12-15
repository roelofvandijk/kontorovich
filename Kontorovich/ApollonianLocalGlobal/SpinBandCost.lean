module
public import Kontorovich.ApollonianLocalGlobal.SpinSectorWidth

/-! BK (5.22)–(5.23). Balance cap radius and the accumulated count errors. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

private theorem spin_net_cost (Y δ θ α : ℝ) (hy : 1 ≤ Y) (ht : θ ≤ δ-7*α) :
    (512 * (Y^(-α))^(-3:ℝ))^2 * Y^θ ≤ 512^2 * Y^(δ-α) := by
  have hp := zero_lt_one.trans_le hy
  rw [mul_pow,← Real.rpow_mul hp.le,← Real.rpow_two (Y^(-α * (-3:ℝ))),
    ← Real.rpow_mul hp.le,mul_assoc,← Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hy (by linarith)) (by norm_num)

theorem spin_band_cost (Y δ θ α ξ K c L B : ℝ)
    (hy : 1 ≤ Y) (ht : θ ≤ δ-7*α) (ha : α ≤ 1) (hξ : 0 < ξ) (hk : 1 ≤ K)
    (hc : 0 < c) (hl : 1 ≤ L) (hb : 0 ≤ B) :
    8*c*(2*spinSectorWidth L Y ξ (Y^(-α)))*Y^δ*729^2 +
      (512*(Y^(-α))^(-3:ℝ))^2*(32*B*Y^θ) ≤
      (32*1000000*c*L*729^2 + 512^2*32*B)*(ξ*K*Y^δ + Y^(δ-α)) := by
  have hp := zero_lt_one.trans_le hy
  have hl' := zero_lt_one.trans_le hl
  have he : Y⁻¹ ≤ Y^(-α) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hy (by linarith)
  have hw : (ξ + Y^(-α) + Y⁻¹)*Y^δ ≤ 2*(ξ*K*Y^δ + Y^(δ-α)) := by
    have hh : Y^(-α)*Y^δ = Y^(δ-α) := by rw [← Real.rpow_add hp]; ring_nf
    have h₁ := mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ Y^δ)
    have h₂ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hξ.le hk) (by positivity : 0 ≤ Y^δ)
    linarith only [hh,h₁,h₂,show 0 ≤ ξ*Y^δ by positivity]
  have hn := spin_net_cost Y δ θ α hy ht
  have hh := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ c*L)
  have hj := mul_le_mul_of_nonneg_left hn hb
  have hk' := zero_lt_one.trans_le hk
  unfold spinSectorWidth
  linarith only [hh,hj,show 0 ≤ B*ξ*K*Y^δ by positivity]

end Kontorovich.ApollonianLocalGlobal
