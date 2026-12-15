module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapSobolevBase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Green's identity on one period rectangle. The horizontal boundary
terms cancel by periodicity. The vertical derivative of the test
vanishes on the top and bottom. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set

private theorem strip_parts {a b : ℝ} (hab : a ≤ b) {u v du dv : ℝ → ℂ}
    (hu : ∀ x ∈ Icc a b, HasDerivAt u (du x) x)
    (hv : ∀ x ∈ Icc a b, HasDerivAt v (dv x) x)
    (hdu : ContinuousOn du (Icc a b)) (hdv : ContinuousOn dv (Icc a b))
    (h : u b * v b = u a * v a) :
    (∫ x in Ioc a b, u x * dv x) = ∫ x in Ioc a b, -(du x * v x) := by
  rw [← intervalIntegral.integral_of_le hab, integral_neg,
    ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (by simpa only [uIcc_of_le hab] using hu) (by simpa only [uIcc_of_le hab] using hv)
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hdu.integrableOn_Icc)
    (by rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]; exact hdv.integrableOn_Icc),
    h, sub_self, zero_sub]

theorem selberg_strip_green {N a b : ℝ} (hN : 0 ≤ N) (hab : a ≤ b)
    (v dx dy X Y XX YY : ℝ × ℝ → ℂ)
    (hv : ContinuousOn v (Icc 0 N ×ˢ Icc a b))
    (hdx : ContinuousOn dx (Icc 0 N ×ˢ Icc a b))
    (hdy : ContinuousOn dy (Icc 0 N ×ˢ Icc a b))
    (hx : ContinuousOn X (Icc 0 N ×ˢ Icc a b))
    (hy : ContinuousOn Y (Icc 0 N ×ˢ Icc a b))
    (hxx : ContinuousOn XX (Icc 0 N ×ˢ Icc a b))
    (hyy : ContinuousOn YY (Icc 0 N ×ˢ Icc a b))
    (h1 : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 N, HasDerivAt (fun t => v (t,y)) (dx (x,y)) x)
    (h2 : ∀ x ∈ Icc 0 N, ∀ y ∈ Icc a b, HasDerivAt (fun t => v (x,t)) (dy (x,y)) y)
    (h3 : ∀ y ∈ Icc a b, ∀ x ∈ Icc 0 N, HasDerivAt (fun t => X (t,y)) (XX (x,y)) x)
    (h4 : ∀ x ∈ Icc 0 N, ∀ y ∈ Icc a b, HasDerivAt (fun t => Y (x,t)) (YY (x,y)) y)
    (h5 : ∀ y ∈ Icc a b, X (N,y) * v (N,y) = X (0,y) * v (0,y))
    (h6 : ∀ x ∈ Icc 0 N, Y (x,b) = 0 ∧ Y (x,a) = 0) :
    (∫ y in Ioc a b, ∫ x in Ioc 0 N, X (x,y) * dx (x,y) + Y (x,y) * dy (x,y)) =
      ∫ y in Ioc a b, ∫ x in Ioc 0 N, -(XX (x,y) + YY (x,y)) * v (x,y) := by
  let μ := (volume.restrict (Ioc (0:ℝ) N)).prod (volume.restrict (Ioc a b))
  have hi {f : ℝ × ℝ → ℂ} (h : ContinuousOn f (Icc 0 N ×ˢ Icc a b)) : Integrable f μ := by
    unfold μ
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (h.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have ix : Integrable (fun p => X p * dx p) μ := hi (hx.mul hdx)
  have iy : Integrable (fun p => Y p * dy p) μ := hi (hy.mul hdy)
  have jx : Integrable (fun p => -(XX p * v p)) μ := hi (hxx.mul hv).neg
  have jy : Integrable (fun p => -(YY p * v p)) μ := hi (hyy.mul hv).neg
  have ex : (∫ p, X p * dx p ∂μ) = ∫ p, -(XX p * v p) ∂μ := by
    rw [integral_prod_symm _ ix, integral_prod_symm _ jx]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro y hy'
    have h := Ioc_subset_Icc_self hy'
    exact strip_parts hN (h3 y h) (h1 y h)
      (hxx.comp (continuousOn_id.prodMk continuousOn_const) fun _ hh => ⟨hh,h⟩)
      (hdx.comp (continuousOn_id.prodMk continuousOn_const) fun _ hh => ⟨hh,h⟩) (h5 y h)
  have ey : (∫ p, Y p * dy p ∂μ) = ∫ p, -(YY p * v p) ∂μ := by
    rw [integral_prod _ iy, integral_prod _ jy]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x hx'
    have h := Ioc_subset_Icc_self hx'
    exact strip_parts hab (h4 x h) (h2 x h)
      (hyy.comp (continuousOn_const.prodMk continuousOn_id) fun _ hh => ⟨h,hh⟩)
      (hdy.comp (continuousOn_const.prodMk continuousOn_id) fun _ hh => ⟨h,hh⟩)
      (by simp only [(h6 x h).1,(h6 x h).2,zero_mul])
  have eq := congrArg₂ (· + ·) ex ey
  erw [← integral_add ix iy, ← integral_add jx jy,
    integral_prod_symm _ (ix.add iy), integral_prod_symm _ (jx.add jy)] at eq
  (have h_simpa_ := (eq); (simp only [neg_mul, add_mul, neg_add] at h_simpa_ ⊢; dsimp only [MeasureTheory.Measure.restrict]; (expose_names; exact Complex.ext (congrArg Complex.re eq) (congrArg Complex.im eq))))

end Kontorovich.ApollonianLocalGlobal
