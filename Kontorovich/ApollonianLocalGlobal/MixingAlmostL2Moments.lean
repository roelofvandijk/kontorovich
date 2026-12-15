module

public import Kontorovich.ApollonianLocalGlobal.MixingAlmostL2Algebra
import all Kontorovich.ApollonianLocalGlobal.MixingAlmostL2Algebra
public import Kontorovich.ApollonianLocalGlobal.MixingAlmostL2Radial
import all Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Growth of integrated operator moments for a vector with borderline decay. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory Filter Function
open scoped InnerProductSpace Pointwise Topology

universe u

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

private theorem bk_almostL2_integral_sq (f : BKTestFun) :
    (∫ g, ‖f g‖ ^ 2 ∂bkCHHHaar) = ‖f.almostL2Vector‖ ^ 2 := by
  have hf : MemLp f 2 bkCHHHaar := f.continuous'.memLp_of_hasCompactSupport f.compact'
  let u := f.almostL2Vector
  have he : (∫ g, ((‖f g‖ ^ 2 : ℝ) : ℂ) ∂bkCHHHaar) = ⟪u,u⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with g hg
    change u g = f g at hg
    rw [hg, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [integral_complex_ofReal, inner_self_eq_norm_sq_to_K] at he
  erw [← Complex.ofReal_pow] at he
  exact Complex.ofReal_injective he

theorem bk_almostL2_moment {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (w : V) {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hc : ∀ g, ‖⟪w, ρ.operator g w⟫_ℂ‖ * bkFrobenius g ^ 2 ≤ C)
    (n : ℕ) (hn : 0 < n) (f : BKTestFun)
    (hf : ∀ g ∈ support f, bkFrobenius g ≤ R^n) :
    ‖⟪w, bkIntRep ρ f w⟫_ℂ‖ ≤
      C * Real.sqrt ((1024*bkCHHHaar.real spinUnitBall)*R^4) * n * ‖f.almostL2Vector‖ := by
  let S : Set BKSpinGroup := {g | bkFrobenius g ≤ R^n}
  let μ := bkCHHHaar
  let F (g : BKSpinGroup) := ‖f g‖
  let G (g : BKSpinGroup) := ‖⟪w, ρ.operator g w⟫_ℂ‖
  let A := (1024*μ.real spinUnitBall)*R^4
  have hS : IsCompact S := bk_almostL2_frob_ball_compact (by positivity)
  have hcG : Continuous G := (continuous_const.inner (ρ.strong_continuous w)).norm
  have hiF : IntegrableOn (fun g => F g ^ 2) S μ := f.continuous'.norm.pow 2 |>.continuousOn.integrableOn_compact hS
  have hiG : IntegrableOn (fun g => G g ^ 2) S μ := (hcG.pow 2).continuousOn.integrableOn_compact hS
  have hiFG : IntegrableOn (fun g => F g * G g) S μ :=
    (f.continuous'.norm.mul hcG).continuousOn.integrableOn_compact hS
  have hdiag : ⟪w, bkIntRep ρ f w⟫_ℂ = ∫ g in S, f g * ⟪w, ρ.operator g w⟫_ℂ ∂μ := by
    change ⟪w, ∫ g, f g • ρ.operator g w ∂μ⟫_ℂ = _
    rw [← integral_inner (bkIntRep_integrable ρ f w) w]
    simp_rw [inner_smul_right]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_
    have hz : f g = 0 := by
      by_contra hf'
      exact hg (hf g hf')
    simp [hz]
  have hF : (∫ g in S, F g ^ 2 ∂μ) = ‖f.almostL2Vector‖^2 := by
    rw [← bk_almostL2_integral_sq]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun g hg => ?_
    have hz : f g = 0 := by
      by_contra hf'
      exact hg (hf g hf')
    simp [F, hz]
  have hG : (∫ g in S, G g ^ 2 ∂μ) ≤ C^2 * A * n := by
    have hpt (g : BKSpinGroup) : G g ^ 2 ≤ C^2 * (bkFrobenius g ^ 4)⁻¹ := by
      have hp := bkFrobenius_pos g
      have hr := (le_div_iff₀ (pow_pos hp 2)).mpr (hc g)
      refine (pow_le_pow_left₀ (norm_nonneg _) hr 2).trans_eq ?_
      rw [div_pow, ← pow_mul, div_eq_mul_inv]
    have hiQ : IntegrableOn (fun g => C^2 * (bkFrobenius g ^ 4)⁻¹) S μ :=
      (continuous_const.mul ((bk_almostL2_frob_continuous.pow 4).inv₀
        (fun g => (pow_pos (bkFrobenius_pos g) _).ne'))).continuousOn.integrableOn_compact hS
    refine (setIntegral_mono_on hiG hiQ hS.isClosed.measurableSet (fun g _ => hpt g)).trans ?_
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (bk_almostL2_radial_truncation hR n) (sq_nonneg C)).trans_eq (by ring)
  have hnr : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hA : 0 ≤ A := by dsimp [A]; exact mul_nonneg (by positivity [measureReal_nonneg (μ := μ) (s := spinUnitBall)]) (by positivity)
  have hroot : Real.sqrt (C^2 * A * n) ≤ C*Real.sqrt A*n := by
    rw [Real.sqrt_mul (mul_nonneg (sq_nonneg C) hA), Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]
    have hn' : Real.sqrt (n:ℝ) ≤ n := (Real.sqrt_le_left (by positivity)).2 (by
      nlinarith [mul_nonneg (sub_nonneg.mpr hnr) (show (0:ℝ) ≤ n by positivity)])
    exact mul_le_mul_of_nonneg_left hn' (by positivity)
  rw [hdiag]
  calc
    _ ≤ ∫ g in S, F g * G g ∂μ := by
      simpa only [norm_mul] using norm_integral_le_integral_norm
        (μ := μ.restrict S) (fun g => f g * ⟪w, ρ.operator g w⟫_ℂ)
    _ ≤ Real.sqrt (∫ g in S, F g ^ 2 ∂μ) * Real.sqrt (∫ g in S, G g ^ 2 ∂μ) :=
      integral_mul_le_sqrt_mul_sqrt hiF hiG hiFG
    _ ≤ _ := by
      rw [hF, Real.sqrt_sq (norm_nonneg _), mul_comm ‖f.almostL2Vector‖]
      exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_sqrt hG).trans hroot) (norm_nonneg _)

/-- The subexponential factor in a self-adjoint power estimate disappears on extracting roots. -/
theorem bk_almostL2_norm_apply_of_moments {V : Type u} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (B : V →L[ℂ] V) (hB : IsSelfAdjoint B)
    (w : V) {b M : ℝ} (hb : 0 ≤ b) (hM : 0 ≤ M)
    (h : ∀ n : ℕ, 0 < n → ‖⟪w, (B^(2*n)) w⟫_ℂ‖ ≤ M*n*b^(2*n-1)) :
    ‖B w‖ ≤ b*‖w‖ := by
  by_contra! hbad
  have hw : 0 < ‖w‖ := by
    by_contra! hh
    have hz : w = 0 := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    simp [hz] at hbad
  let A := ‖B w‖ / ‖w‖
  have hba : b < A := (lt_div_iff₀ hw).2 hbad
  have hA : 0 < A := hb.trans_lt hba
  let c := (A+b)/2
  have hbc : b ≤ c := by dsimp [c]; linarith
  have hc : 0 < c := by dsimp [c]; linarith
  have hca : c < A := by dsimp [c]; linarith
  have hinner (n : ℕ) : ‖⟪w, (B^(2*n)) w⟫_ℂ‖ = ‖(B^n) w‖^2 := by
    have hs : ContinuousLinearMap.adjoint (B^n) = B^n := by
      rw [← ContinuousLinearMap.star_eq_adjoint, star_pow, hB.star_eq]
    have he : ⟪w, (B^(2*n)) w⟫_ℂ = ⟪(B^n) w, (B^n) w⟫_ℂ := by
      rw [two_mul, pow_add, mul_apply_eq_comp]
      simpa only [hs] using ContinuousLinearMap.adjoint_inner_right (B^n) w ((B^n) w)
    rw [he, inner_self_eq_norm_sq_to_K]; ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); erw [← Complex.ofReal_pow, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)])
  have hsquare (n : ℕ) : (‖(B^n) w‖/‖w‖)^2 ≤ ‖(B^(2*n)) w‖/‖w‖ := by
    have hh : ‖⟪w, (B^(2*n)) w⟫_ℂ‖ ≤ ‖w‖ * ‖(B^(2*n)) w‖ := norm_inner_le_norm _ _
    rw [hinner n] at hh
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hw 2) hw).2
    convert mul_le_mul_of_nonneg_right hh hw.le using 1; ring
  have hg (k : ℕ) : A^((2:ℕ)^k) ≤ ‖(B^((2:ℕ)^k)) w‖/‖w‖ := by
    induction k with
    | zero => simp [A]
    | succ k ih =>
      calc
        A^((2:ℕ)^(k+1)) = (A^((2:ℕ)^k))^2 := by rw [pow_succ, pow_mul]
        _ ≤ ‖(B^(2*((2:ℕ)^k))) w‖/‖w‖ :=
          (pow_le_pow_left₀ (pow_nonneg hA.le _) ih 2).trans (hsquare _)
        _ = _ := by rw [pow_succ, Nat.mul_comm (2:ℕ)]
  let r := (c/A)^2
  have hr0 : 0 ≤ r := sq_nonneg _
  have hr1 : r < 1 := by
    dsimp [r]
    have hp : c/A < 1 := (div_lt_one hA).2 hca
    nlinarith [sq_nonneg (c/A), div_nonneg hc.le hA.le]
  have hbound (k : ℕ) :
      1 ≤ (M/(c*‖w‖^2)) * ((2:ℕ)^k : ℕ) * r^((2:ℕ)^k) := by
    let n := (2:ℕ)^k
    have hn : 0 < n := by dsimp [n]; positivity
    have hh := pow_le_pow_left₀ (pow_nonneg hA.le n) (hg k) 2
    change (A^n)^2 ≤ (‖(B^n) w‖/‖w‖)^2 at hh
    rw [← pow_mul A, Nat.mul_comm n 2, div_pow ‖(B^n) w‖ ‖w‖ 2] at hh
    have hlow : A^(2*n) * ‖w‖^2 ≤ ‖(B^n) w‖^2 :=
      (le_div_iff₀ (pow_pos hw 2)).1 hh
    have hpow : c^(2*n) = c^(2*n-1)*c := by
      rw [← pow_succ]
      congr 1
      omega
    have hu : ‖(B^n) w‖^2 ≤ (M/c)*n*c^(2*n) := by
      rw [← hinner]
      refine ((h n hn).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ hb hbc _) (by positivity))).trans_eq ?_
      rw [hpow]
      field_simp [hc.ne']
    change 1 ≤ (M/(c*‖w‖^2))*(n:ℝ)*r^n
    rw [show r^n = c^(2*n)/A^(2*n) by dsimp only [r]; rw [← pow_mul, div_pow], ← mul_div_assoc]
    apply (le_div_iff₀ (pow_pos hA _)).2
    rw [one_mul, ← div_div]
    have he : (M/c/‖w‖^2)*(n:ℝ)*c^(2*n) = ((M/c)*n*c^(2*n))/‖w‖^2 := by ring
    rw [he]
    exact (le_div_iff₀ (pow_pos hw 2)).2 (hlow.trans hu)
  have ht := ((tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul (M/(c*‖w‖^2))).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show 1 < (2:ℕ) by decide))
  rw [mul_zero] at ht
  have hf : Tendsto (fun k : ℕ => (M/(c*‖w‖^2))*((2:ℕ)^k : ℕ)*r^((2:ℕ)^k)) atTop (𝓝 0) := by
    simpa [Function.comp_def, mul_assoc] using ht
  exact (by norm_num : ¬ (1:ℝ) ≤ 0) (ge_of_tendsto' hf hbound)

end Kontorovich.ApollonianLocalGlobal
