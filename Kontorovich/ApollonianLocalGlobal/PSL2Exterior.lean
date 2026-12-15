module

public import Kontorovich.ApollonianLocalGlobal.PSIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sullivan (1984), §5. Poisson decay along exterior normals to the convex core. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory

theorem ps_l2_exterior_kernel {δ R : ℝ} (hδ : 0 ≤ δ)
    {p q : BKH3Coordinates} (hp : p ∈ bkH3) (hq : q ∈ bkH3) (v : BisectorSphere)
    (hs : Real.cosh R * (psQ q v.val / q.2) ≤ psQ p v.val / p.2) :
    psKernel δ p v.val ≤ ((2 : ℝ) ^ δ * Real.exp (-δ * R)) * psKernel δ q v.val := by
  have hp' : 0 < p.2 := hp
  have hq' : 0 < q.2 := hq
  have hP := ps_q_pos v hp
  have hQ := ps_q_pos v hq
  have he : Real.exp R / 2 ≤ Real.cosh R := by
    rw [Real.cosh_eq]
    linarith [Real.exp_pos (-R)]
  have ht := (mul_le_mul_of_nonneg_right he (div_pos hQ hq').le).trans hs
  have hbase : p.2 / psQ p v.val ≤ (2 * Real.exp (-R)) * (q.2 / psQ q v.val) := by
    calc
      _ = (psQ p v.val / p.2)⁻¹ := (inv_div _ _).symm
      _ ≤ ((Real.exp R / 2) * (psQ q v.val / q.2))⁻¹ :=
        (inv_le_inv₀ (div_pos hP hp') (by positivity)).mpr ht
      _ = _ := by
        rw [Real.exp_neg]
        field_simp [hq'.ne', hQ.ne', (Real.exp_pos R).ne']
  rw [ps_kernel_rpow δ v hp, ps_kernel_rpow δ v hq]
  calc
    _ ≤ ((2 * Real.exp (-R)) * (q.2 / psQ q v.val)) ^ δ :=
      Real.rpow_le_rpow (div_pos hp' hP).le hbase hδ
    _ = _ := by
      rw [Real.mul_rpow (by positivity) (div_pos hq' hQ).le,
        Real.mul_rpow (by norm_num) (Real.exp_pos (-R)).le, ← Real.exp_mul]
      rw [show -R * δ = -δ * R by ring]

theorem ps_l2_exterior_decay {δ R : ℝ} (hδ : 0 ≤ δ)
    (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    {p q : BKH3Coordinates} (hp : p ∈ bkH3) (hq : q ∈ bkH3)
    (hs : ∀ᵐ v : BisectorSphere ∂ν,
      Real.cosh R * (psQ q v.val / q.2) ≤ psQ p v.val / p.2) :
    psPoissonIntegral δ ν p ≤ ((2 : ℝ) ^ δ * Real.exp (-δ * R)) * psPoissonIntegral δ ν q := by
  let _ : CompactSpace BisectorSphere :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hk {z : BKH3Coordinates} (hz : z ∈ bkH3) :
      Integrable (fun v : BisectorSphere => psKernel δ z v.val) ν := by
    have hcont : Continuous (fun v : BisectorSphere => psKernel δ z v.val) :=
      (ps_kernel_smooth δ).continuousOn.comp_continuous
        (continuous_const.prodMk continuous_subtype_val)
        (fun v => ⟨hz, ps_q_pos v hz⟩)
    exact integrableOn_univ.mp (hcont.continuousOn.integrableOn_compact isCompact_univ)
  unfold psPoissonIntegral
  rw [← integral_const_mul]
  apply integral_mono_ae (hk hp) ((hk hq).const_mul _)
  filter_upwards [hs] with v hv
  exact ps_l2_exterior_kernel hδ hp hq v hv

end Kontorovich.ApollonianLocalGlobal
