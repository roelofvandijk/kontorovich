module

public import Kontorovich.ApollonianLocalGlobal.SelbergModeGradient
public import Kontorovich.ApollonianLocalGlobal.SelbergWeak
import Mathlib.Tactic

/-! Compact Fourier tests and the mean-zero variational equation. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane
open scoped ContDiff InnerProductSpace MatrixGroups

def selbergModeLap (a : ℝ) (φ : ℝ → ℝ) (y : ℝ) :=
  y^2 * (a^2 * φ y - deriv (deriv φ) y)

theorem selbergModeLap_smooth (a : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (selbergModeLap a φ) := by
  have hd := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hφ).2).2
  exact (contDiff_id.pow 2).mul ((contDiff_const.mul hφ).sub hd)

theorem selbergModeLap_support (a : ℝ) (φ : ℝ → ℝ) :
    tsupport (selbergModeLap a φ) ⊆ tsupport φ := by
  apply closure_minimal _ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hd : x ∉ tsupport (deriv (deriv φ)) :=
    fun h => hn (tsupport_deriv_subset (tsupport_deriv_subset h))
  exact hx (by simp [selbergModeLap, image_eq_zero_of_notMem_tsupport hn,
    image_eq_zero_of_notMem_tsupport hd])

theorem selberg_seed_mass_test {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi 0)
    {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    let F (z : ℍ) := star (selbergModeSeed N m φ (ofUHP z)) * v (ofUHP z)
    IntegrableOn F (stripSet N) volume ∧
    ⟪(embedTest N _ (selbergModePeriod_test h4 hm hφ hc hs)) 0, (embedTest N v hv) 0⟫_ℂ =
      ∫ z in stripSet N, F z ∂volume := by
  intro F
  have hV : Continuous (fun z : ℍ => v (ofUHP z)) := hv.1.continuousOn.comp_continuous
    (continuous_re.prodMk continuous_im) ofUHP_mem_uhp
  have hS : Continuous (fun z : ℍ => selbergModeSeed N m φ (ofUHP z)) :=
    (selbergModeSeed_smooth N m hφ).continuous.comp (continuous_re.prodMk continuous_im)
  have hF : Continuous F := hS.star.mul hV
  obtain ⟨B,hB,hvB⟩ := isTestFn_bounded_and_grad hv
  have hi : IntegrableOn F (stripSet N) volume := by
    refine ((selbergModeSeed_integrable N m hφ hc hs).norm.mul_const B).mono'
      hF.aestronglyMeasurable ?_
    filter_upwards with z
    unfold F
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (hvB z).1 (norm_nonneg _)
  refine ⟨hi,?_⟩
  have hinv (γ : CongruenceSubgroup.Gamma N) (z : ℍ) :
      v (ofUHP (γ.val • z)) = v (ofUHP z) := by
    rw [← mobiusAct_ofUHP]
    exact hv.2.1 _ γ.2 _ (ofUHP_mem_uhp z)
  have hper (τ : gammaInfPlus N) (z : ℍ) : F (τ.val • z) = F z := by
    unfold F
    rw [selbergModeSeed_periodic]
    exact congrArg (fun x => star (selbergModeSeed N m φ (ofUHP z)) * x)
      (hinv ⟨τ.val,gammaInfPlus_le_gamma N τ.2⟩ z)
  rw [← integral_fundDom_tsum_eq_strip h4 hF.measurable hper hi, MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp (isTestFn_memLp (selbergModePeriod_test h4 hm hφ hc hs)).1,
    MemLp.coeFn_toLp (isTestFn_memLp hv).1] with z hz hvz
  change ⟪((isTestFn_memLp (selbergModePeriod_test h4 hm hφ hc hs)).1.toLp _) z,
    ((isTestFn_memLp hv).1.toLp _) z⟫_ℂ = _
  rw [hz,hvz,RCLike.inner_apply']
  simp only [F,hinv,selbergModePeriod,mobiusAct_ofUHP]
  rw [starRingEnd_apply, tsum_star,tsum_mul_right]

end Kontorovich.ApollonianLocalGlobal
