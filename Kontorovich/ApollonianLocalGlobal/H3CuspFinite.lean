module
public import Kontorovich.ApollonianLocalGlobal.PSL2CuspCoordinates
public import Kontorovich.ApollonianLocalGlobal.H3CuspSplit
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Tactic.Linarith

/-! Sullivan §5. The plane measure has finite mass on a bounded parabolic
slice. Compare its mass to the integral of the basepoint kernel. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped ENNReal

theorem ps_cusp_slice_finite {δ : ℝ} (hd : 0 ≤ δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (S : Set (ℝ × ℝ)) {B : ℝ} (hb : 0 ≤ B)
    (hs : ∀ᵐ x ∂(psL2CuspMeasure δ ν).restrict S, x.1^2 + x.2^2 ≤ B) :
    IsFiniteMeasure ((psL2CuspMeasure δ ν).restrict S) := by
  let μ := psL2CuspMeasure δ ν
  let F (x : ℝ × ℝ) := psL2CuspTerm δ 1 (x.1^2 + x.2^2)
  have ho : (0,1) ∈ bkH3 := show (0 : ℝ) < 1 from zero_lt_one
  have he : psPoissonIntegral δ ν (0,1) = ∫ x, F x ∂μ := by
    simpa [F,μ] using ps_l2_cusp_poisson_representation δ ν hn ho
  have hi : Integrable F μ := by
    by_contra h
    exact (ps_poisson_integral_pos δ ν (IsProbabilityMeasure.ne_zero _) ho).ne'
      (he.trans (integral_undef h))
  let c := (1 / (B + 1)) ^ δ
  have hc : 0 < c := by unfold c; positivity
  have hI : IntegrableOn (fun _ => c) S μ := by
    apply (hi.integrableOn (s := S)).mono' (aestronglyMeasurable_const)
    filter_upwards [hs] with x hx
    rw [Real.norm_eq_abs, abs_of_pos hc]
    unfold F psL2CuspTerm
    apply Real.rpow_le_rpow (by positivity) _ hd
    rw [one_pow]
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left hx _)
  exact (integrable_const_iff.mp hI).resolve_left hc.ne'

theorem ps_cusp_square_finite {δ : ℝ} (hd : 0 ≤ δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1) :
    IsFiniteMeasure ((psL2CuspMeasure δ ν).restrict {x | (⌊x.1⌋,⌊x.2⌋) = (0,0)}) := by
  refine ps_cusp_slice_finite hd ν hn _ (B := 2) (by norm_num) ?_
  have hm : MeasurableSet {x : ℝ × ℝ | (⌊x.1⌋,⌊x.2⌋) = (0,0)} :=
    (measurable_fst.floor.prodMk measurable_snd.floor) (measurableSet_singleton _)
  filter_upwards [ae_restrict_mem hm] with x hx
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj (show (⌊x.1⌋,⌊x.2⌋) = (0,0) from hx)
  obtain ⟨a,b⟩ := Int.floor_eq_zero_iff.mp h₁
  obtain ⟨c,d⟩ := Int.floor_eq_zero_iff.mp h₂
  nlinarith

/-- At a bounded rank-one parabolic point, a horizontal period strip has
bounded transverse support. This replaces compactness of the rank-two square. -/
theorem ps_cusp_strip_finite {δ : ℝ} (hd : 0 ≤ δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    {B : ℝ} (hb : ∀ᵐ x ∂psL2CuspMeasure δ ν, |x.2| ≤ B) :
    IsFiniteMeasure ((psL2CuspMeasure δ ν).restrict {x | ⌊x.1⌋ = 0}) := by
  refine ps_cusp_slice_finite hd ν hn _ (B := 1 + B^2) (by positivity) ?_
  have hm : MeasurableSet {x : ℝ × ℝ | ⌊x.1⌋ = 0} :=
    measurable_fst.floor (measurableSet_singleton _)
  filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae hb] with x hx hy
  obtain ⟨a,b⟩ := Int.floor_eq_zero_iff.mp (show ⌊x.1⌋ = 0 from hx)
  have he := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at he
  nlinarith

end Kontorovich.ApollonianLocalGlobal
