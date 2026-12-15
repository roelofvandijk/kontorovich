module

public import Kontorovich.ApollonianLocalGlobal.SelbergModeGraph
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! Dominated limits for the mass and the Laplacian of periodized tests. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane Filter
open scoped InnerProductSpace Topology MatrixGroups

theorem selberg_L2_limit {N : ℕ} [NeZero N]
    (f : ℕ → Lp ℂ 2 (hypMeas N)) (F : Lp ℂ 2 (hypMeas N))
    {B : ℍ → ℝ} (hB : MemLp B 2 (hypMeas N))
    (h : ∀ᵐ z ∂hypMeas N, (∀ n, ‖f n z‖ ≤ B z) ∧ Tendsto (fun n => f n z) atTop (𝓝 (F z))) :
    Tendsto f atTop (𝓝 F) := by
  let μ := hypMeas N
  have ht : Tendsto (fun n => ⟪f n - F, f n - F⟫_ℂ) atTop (𝓝 0) := by
    simp_rw [MeasureTheory.L2.inner_def]
    rw [← integral_zero ℍ ℂ (μ := μ)]
    refine tendsto_integral_of_dominated_convergence (F := fun n z => ⟪(f n - F) z, (f n - F) z⟫_ℂ) (fun z => (B z + ‖F z‖)^2)
      (fun n => (Lp.aestronglyMeasurable (f n - F)).inner (Lp.aestronglyMeasurable (f n - F)))
      (hB.add (Lp.memLp F).norm).integrable_sq ?_ ?_
    · intro n
      filter_upwards [h,Lp.coeFn_sub (f n) F] with z hz he
      rw [he, Pi.sub_apply]
      refine (norm_inner_le_norm _ _).trans ?_
      rw [← sq]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
        (add_le_add_left (hz.1 n) _)) 2
    · filter_upwards [h,ae_all_iff.mpr (fun n => Lp.coeFn_sub (f n) F)] with z hz he
      have hh := hz.2.sub (tendsto_const_nhds (x := F z))
      simp only [he,Pi.sub_apply]
      simpa using hh.inner (𝕜 := ℂ) hh
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hr := (Complex.continuous_re.tendsto _).comp ht
  have hh := (Real.continuous_sqrt.tendsto _).comp hr
  have hs (x : Lp ℂ 2 (hypMeas N)) : Real.sqrt (⟪x,x⟫_ℂ).re = ‖x‖ := by
    change Real.sqrt (RCLike.re ⟪x,x⟫_ℂ) = _
    rw [← norm_sq_eq_re_inner, Real.sqrt_sq (norm_nonneg _)]
  simpa only [Function.comp_def,hs,Complex.zero_re,Real.sqrt_zero] using hh

theorem selberg_period_limit {N : ℕ} [NeZero N]
    (f : ℕ → Lp ℂ 2 (hypMeas N)) (F : Lp ℂ 2 (hypMeas N))
    {ι : Type} (p : ℕ → ℍ → ι → ℂ) (P : ℍ → ι → ℂ) (b : ℍ → ι → ℝ)
    (hf : ∀ n, ⇑(f n) =ᵐ[hypMeas N] fun z => ∑' i, p n z i)
    (hF : ⇑F =ᵐ[hypMeas N] fun z => ∑' i, P z i)
    (hb : ∀ z, Summable (b z))
    (hB : MemLp (fun z => ∑' i, b z i) 2 (hypMeas N))
    (hp : ∀ z i, Tendsto (fun n => p n z i) atTop (𝓝 (P z i)))
    (hle : ∀ n z i, ‖p n z i‖ ≤ b z i) :
    Tendsto f atTop (𝓝 F) := by
  apply selberg_L2_limit f F hB
  filter_upwards [ae_all_iff.mpr hf,hF] with z hz he
  simp only [hz,he]
  refine ⟨fun n => ?_,tendsto_tsum_of_dominated_convergence (hb z) (hp z)
    (Eventually.of_forall fun n => hle n z)⟩
  have hs := (hb z).of_nonneg_of_le (fun i => norm_nonneg _) (hle n z)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (hle n z) (hb z))

end Kontorovich.ApollonianLocalGlobal
