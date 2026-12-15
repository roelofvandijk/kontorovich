module
public import Kontorovich.ApollonianLocalGlobal.SpinHaar
public import Kontorovich.ApollonianLocalGlobal.SpinBallChart
public import Kontorovich.ApollonianLocalGlobal.SpinBallGrid
public import Kontorovich.ApollonianLocalGlobal.SpinBallScales

/-! BK (5.10). The exponent two is for squared Frobenius radius.
Use dyadic upper half-space boxes instead of the Cartan integration formula. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory
open scoped Classical

private theorem spin_ball_volume (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (Y : ℝ) (hy : 1 ≤ Y) :
    μ.real {g | bisectorFrobeniusSq g < 2*Y} ≤ (1024*μ.real spinUnitBall)*Y^2 := by
  obtain ⟨S,hS,hs,h⟩ := spin_ball_scales Y hy
  have hb (g : BKSpinGroup) (hg : bisectorFrobeniusSq g < 2*Y) :=
    h _ (bkH3Act_mem g (show ((0,1) : BKH3Coordinates) ∈ bkH3 from (show (0:ℝ) < 1 by norm_num)))
      ((spin_origin_height g).symm.trans_lt hg)
  suffices hh : ∃ F : Finset BKSpinGroup, (F.card:ℝ) ≤ 1024*Y^2 ∧
      ∀ g : BKSpinGroup, bisectorFrobeniusSq g < 2*Y →
        ∃ k ∈ F, bisectorFrobeniusSq (k⁻¹*g) ≤ 10 by
    obtain ⟨F,hF,hg⟩ := hh
    exact spin_volume_cover μ Y F hF hg
  refine spin_centers_union Y S hs ?_ hb
  intro t ht
  obtain ⟨ht₀,ht₁⟩ := hS t ht
  obtain ⟨G,hG,hgrid⟩ := spin_ball_grid Y t hy ht₀ ht₁
  refine ⟨G.image (fun z => spinSimilarity z t ht₀),
    (Nat.cast_le.mpr card_image_le).trans hG,?_⟩
  intro g _ z hl hu hd
  obtain ⟨w,hw,hd'⟩ := hgrid z.1 hd
  exact ⟨_,mem_image_of_mem _ hw,spin_ball_translate g w t ht₀ hl hu hd'⟩

theorem spin_haar_moment (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {Θ Y δ α : ℝ} (hΘ : Θ ≤ 2) (hY : 1 ≤ Y) (he : Θ ≤ δ-α) :
    Integrable (fun g => spinAnnulus Y g * bkMixingDecay Θ g) μ ∧
      (∫ g, spinAnnulus Y g * bkMixingDecay Θ g ∂μ) ≤
        (1024*μ.real spinUnitBall)*Y^(δ-α) := by
  exact spinAnnulus_mixing_moment_le μ hΘ hY
    (mul_nonneg (by norm_num) measureReal_nonneg) he (spin_ball_volume μ Y hY)

end Kontorovich.ApollonianLocalGlobal
