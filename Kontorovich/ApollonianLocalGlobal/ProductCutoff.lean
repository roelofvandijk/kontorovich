module

public import Kontorovich.ApollonianLocalGlobal.QuadraticNonstationary
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! BK §3. Choose the smooth cutoff once and use its two product rescalings. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ContDiff

def bkUpsilonBump : ContDiffBump (3/2 : ℝ) where
  rIn := 1/4
  rOut := 1/2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The unit-mass cutoff of (3.5). -/
def bkUpsilon (x : ℝ) : ℝ := bkUpsilonBump.normed MeasureTheory.volume x

theorem bkUpsilon_integral : (∫ x, bkUpsilon x) = 1 := by exact bkUpsilonBump.integral_normed

theorem bkUpsilon_smooth : ContDiff ℝ ∞ bkUpsilon := by exact bkUpsilonBump.contDiff_normed

theorem bkUpsilon_nonneg (x : ℝ) : 0 ≤ bkUpsilon x := by exact bkUpsilonBump.nonneg_normed x

/-- Each spatial variable contributes one mass factor. Thus (3.5)
uses the unit-integral bump with the compensating square in the weight. -/
def bkCutoffMass : ℝ := ∫ x, bkUpsilonBump x

def bkWeightedUpsilon (x : ℝ) : ℝ := bkCutoffMass * bkUpsilon x

theorem bkWeightedUpsilon_eq (x : ℝ) : bkWeightedUpsilon x = bkUpsilonBump x := by
  have hp : 0 < bkCutoffMass := bkUpsilonBump.integral_pos
  change bkCutoffMass * (bkUpsilonBump x / bkCutoffMass) = _
  field_simp

theorem bkUpsilon_compensation (x y : ℝ) :
    bkWeightedUpsilon x * bkWeightedUpsilon y =
      bkCutoffMass ^ 2 * (bkUpsilon x * bkUpsilon y) := by unfold bkWeightedUpsilon; ring

theorem bkWeightedUpsilon_nonneg (x : ℝ) : 0 ≤ bkWeightedUpsilon x := by rw [bkWeightedUpsilon_eq]; exact bkUpsilonBump.nonneg

theorem bkWeightedUpsilon_le_one (x : ℝ) : bkWeightedUpsilon x ≤ 1 := by rw [bkWeightedUpsilon_eq]; exact bkUpsilonBump.le_one

private theorem bkWeightedUpsilon_contDiff : ContDiff ℝ ∞ bkWeightedUpsilon := by
  rw [show bkWeightedUpsilon = ⇑bkUpsilonBump from funext bkWeightedUpsilon_eq]
  exact bkUpsilonBump.contDiff

private theorem bkWeightedUpsilon_hasCompactSupport : HasCompactSupport bkWeightedUpsilon := by
  rw [show bkWeightedUpsilon = ⇑bkUpsilonBump from funext bkWeightedUpsilon_eq]
  exact bkUpsilonBump.hasCompactSupport

theorem bkWeightedUpsilon_one {x : ℝ} (hx : x ∈ Set.Icc (5/4 : ℝ) (7/4)) : bkWeightedUpsilon x = 1 := by
  rw [bkWeightedUpsilon_eq]
  apply bkUpsilonBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
  dsimp only [bkUpsilonBump]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem bkWeightedUpsilon_support : Function.support bkWeightedUpsilon = Set.Ioo (1 : ℝ) 2 := by
  rw [show bkWeightedUpsilon = ⇑bkUpsilonBump from funext bkWeightedUpsilon_eq, bkUpsilonBump.support_eq]
  ext x
  rw [Metric.mem_ball, Real.dist_eq, abs_lt, Set.mem_Ioo]
  dsimp only [bkUpsilonBump]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem bkWeightedUpsilon_zero {x : ℝ} (hx : x ∉ Set.Ioo (1 : ℝ) 2) : bkWeightedUpsilon x = 0 := by
  rwa [← Function.notMem_support, bkWeightedUpsilon_support]

def bkCutoff (e : Bool) (x : OscillatoryPlane) : ℂ :=
  ((bkWeightedUpsilon ((if e then 1 else 2) * x 0) * bkWeightedUpsilon (x 1) : ℝ) : ℂ)

theorem bkCutoff_contDiff (e : Bool) : ContDiff ℝ ∞ (bkCutoff e) := by
  unfold bkCutoff
  have h₀ : ContDiff ℝ ∞ (fun x : OscillatoryPlane ↦ x 0) :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 0).contDiff
  have h₁ : ContDiff ℝ ∞ (fun x : OscillatoryPlane ↦ x 1) :=
    (EuclideanSpace.proj (ι := Fin 2) (𝕜 := ℝ) 1).contDiff
  exact Complex.ofRealCLM.contDiff.comp
    ((bkWeightedUpsilon_contDiff.comp (contDiff_const.mul h₀)).mul (bkWeightedUpsilon_contDiff.comp h₁))

theorem bkCutoff_tsupport_subset (e : Bool) : tsupport (bkCutoff e) ⊆ Metric.closedBall 0 3 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro x hx
  have hn : bkCutoff e x ≠ 0 := Function.mem_support.mp hx
  unfold bkCutoff at hn
  have h₀ : (if e then (1 : ℝ) else 2) * x 0 ∈ Set.Ioo (1 : ℝ) 2 := by
    by_contra ht
    exact hn (by rw [bkWeightedUpsilon_zero ht]; simp)
  have h₁ : x 1 ∈ Set.Ioo (1 : ℝ) 2 := by
    by_contra ht
    exact hn (by rw [bkWeightedUpsilon_zero ht]; simp)
  have h₀' : 0 < x 0 ∧ x 0 < 2 := by
    obtain ⟨hl, hu⟩ := h₀
    cases e <;> simp only [Bool.false_eq_true, ite_false, ite_true, one_mul] at hl hu <;>
      exact ⟨by linarith, by linarith⟩
  have h₁' : 0 < x 1 ∧ x 1 < 2 := ⟨by linarith [h₁.1], h₁.2⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hs : ‖x‖^2 = (x 0)^2 + (x 1)^2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]
  have hsq₀ := pow_le_pow_left₀ h₀'.1.le h₀'.2.le 2
  have hsq₁ := pow_le_pow_left₀ h₁'.1.le h₁'.2.le 2
  nlinarith [norm_nonneg x]

theorem bkCutoff_hasCompactSupport (e : Bool) : HasCompactSupport (bkCutoff e) := by
  exact (isCompact_closedBall (0 : OscillatoryPlane) 3).of_isClosed_subset
    isClosed_closure (bkCutoff_tsupport_subset e)

end Kontorovich.ApollonianLocalGlobal
