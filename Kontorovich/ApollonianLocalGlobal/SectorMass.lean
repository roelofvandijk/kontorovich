module
public import Kontorovich.ApollonianLocalGlobal.InnerCells

/-! BK (5.23). Sum over the first factor before bounding the sector
errors. Angular mass is over tagged cells, counting repeated products. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory

theorem inner_angular_count {ι τ : Type*} (ν : Measure BisectorSphere)
    (S : Finset τ) (C : τ → InnerCell ι)
    (c B R K δ θ A L : ℝ) (hc : 0 ≤ c) (hb : 0 ≤ B) (hr : 0 < R)
    (hk : 0 < K) (hd : 1 < δ) (ht : 0 ≤ θ)
    (h : ∀ i ∈ S, R ≤ (C i).lo ∧ (C i).lo + R/K ≤ (C i).hi ∧ (C i).hi ≤ 2*R)
    (ha : A ≤ ∑ i ∈ S, (C i).angular ν) (hl : (S.card:ℝ) ≤ L)
    (he : 4*B*L*(2*R)^θ*K ≤ c*A*R^δ) :
    2*(c*A*R^δ/(4*K)) ≤ c * (∑ i ∈ S, (C i).main ν δ) -
      B * (∑ i ∈ S, (C i).error θ) := by
  refine le_trans ?_ (inner_cell_budget ν S C c B R K δ θ hc hb hr hk hd ht h)
  refine le_trans (b := c*(A*(R^δ/K))-B*(L*(2*(2*R)^θ))) ?_
    (sub_le_sub (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha (by positivity)) hc)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (by positivity)) hb))
  field_simp
  linarith only [he]

theorem inner_mass_scale (N R X s c A Y K F δ : ℝ)
    (hn : 0 < N) (hk : 0 < K) (hf : 0 < F)
    (h : 1280000*N*R*F ≤ X^2*s*c*A*Y^δ) :
    8*R ≤ K/(2*(2*N)) * (X^2/10000*s*(c*A*Y^δ/(4*(F*K)))) := by
  field_simp
  linarith only [h]

end Kontorovich.ApollonianLocalGlobal
