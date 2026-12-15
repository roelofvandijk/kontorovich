module
public import Kontorovich.ApollonianLocalGlobal.SpinFourth
public import Kontorovich.ApollonianLocalGlobal.SpinBaseNorm

/-! Scale the fourth power of one cutoff, then normalize by its mass. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff

def spinProfile (f : SpinEntries → ℝ) (r : ℝ) (x : SpinEntries) := (f (spinZoom r x))^4

private theorem spin_profile_bound (f : SpinEntries → ℝ) (hf : ContDiff ℝ ∞ f)
    (hu : ∀ z, ‖f z‖ ≤ 1) (hs : ∀ z, f z ≠ 0 → ‖z‖ ≤ 1) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ x : SpinEntries,
      let G := fun z => (spinProfile f r z : ℂ)
      let B := 16 * (r⁻¹*C)^2 * ‖f (spinZoom r x)‖^2
      ‖G x‖ ≤ B ∧ (∀ i, ‖spinKD i G x‖ ≤ B) ∧
        ∀ i j, ‖spinKD i (spinKD j G) x‖ ≤ B := by
  let F (z : SpinEntries) := (f z : ℂ)
  have hc : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp hf
  obtain ⟨C,hC,h⟩ := spin_zoom_bound F hc
  refine ⟨C,hC,?_⟩
  intro r hr hr' x G B
  let H := F ∘ spinZoom r
  have hh : ContDiff ℝ ∞ H := hc.comp (by unfold spinZoom; fun_prop)
  have he : G = fun z => H z ^ 4 := by funext z; simp [G,spinProfile,H,F]
  rw [he]
  by_cases hx : f (spinZoom r x) = 0
  · have hz : H x = 0 := by simp [H,F,hx]
    refine ⟨by simp [hz,B,hx],?_,?_⟩
    · intro i; rw [spinKD_four i hh]; simp [hz,B,hx]
    · intro i j; rw [spinKD_four_two i j hh]; simp [hz,B,hx]
  have hb : ‖H x‖ = ‖f (spinZoom r x)‖ := Complex.norm_real _
  have ha : 1 ≤ r⁻¹*C := one_le_mul_of_one_le_of_one_le (one_le_inv₀ hr |>.mpr hr') hC
  have hs' := h r hr hr' x (hs _ hx)
  have he' := spin_four_bound H hh x (hb.trans_le (hu _)) _ ha
    (fun i => (hs' i i).1) (fun i j => (hs' i j).2.trans (by
      rw [mul_pow,← sq]
      exact mul_le_mul_of_nonneg_left (by nlinarith : C ≤ C^2) (sq_nonneg _)))
  simpa only [hb] using he'

private theorem spin_profile_normalize {r C M : ℝ} (hm : 0 < M) (u : ℝ) (z : ℂ)
    (hz : ‖z‖ ≤ 16 * (r⁻¹*C)^2 * ‖u‖^2) :
    ‖M⁻¹ • z‖^2 ≤ (16*(r⁻¹*C)^2/Real.sqrt M)^2 * (M⁻¹*u^4) := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),div_pow,Real.sq_sqrt hm.le]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hz (by positivity)) 2).trans_eq ?_
  rw [Real.norm_eq_abs,sq_abs]
  ring

theorem spin_profile_size (f : SpinEntries → ℝ) (hf : ContDiff ℝ ∞ f)
    (hu : ∀ z, ‖f z‖ ≤ 1) (hs : ∀ z, f z ≠ 0 → ‖z‖ ≤ 1)
    (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → ∀ M : ℝ, 0 < M → ∀ K : SpinKernel μ,
      K.F = (fun z => M⁻¹ * spinProfile f r z) →
      K.base.size ≤ 13 * (16*(r⁻¹*C)^2/Real.sqrt M) := by
  obtain ⟨C,hC,h⟩ := spin_profile_bound f hf hu hs
  refine ⟨C,hC,?_⟩
  intro r hr hr' M hM K hK
  apply K.size_le _ (by positivity)
  intro g z
  let G (x) := (spinProfile f r x : ℂ)
  have hg : ContDiff ℝ ∞ G := Complex.ofRealCLM.contDiff.comp
    (show ContDiff ℝ ∞ (spinProfile f r) from
      (hf.comp (show ContDiff ℝ ∞ (spinZoom r) by unfold spinZoom; fun_prop)).pow 4)
  have he : K.ambient = fun x => M⁻¹ • G x := by
    funext x
    simp [SpinKernel.ambient,hK,G,Complex.real_smul]
  obtain ⟨h₀,h₁,h₂⟩ := h r hr hr' z
  rw [he,hK]
  refine ⟨spin_profile_normalize hM _ _ h₀,?_,?_⟩
  · intro i
    rw [spinKD_smul i hg]
    exact spin_profile_normalize hM _ _ (h₁ i)
  intro i j
  rw [spinKD_smul j hg,spinKD_smul i (spinKD_smooth j hg)]
  exact spin_profile_normalize hM _ _ (h₂ i j)

end Kontorovich.ApollonianLocalGlobal
