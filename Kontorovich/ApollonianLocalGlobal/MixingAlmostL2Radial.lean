module

public import Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import all Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import all Kontorovich.ApollonianLocalGlobal.SpinVolume
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The truncated squared coefficient bound at the borderline exponent. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

private theorem bk_almostL2_frob_eq (g : BKSpinGroup) :
    bkFrobenius g ^ 2 = bisectorFrobeniusSq g := by
  rw [bkFrobenius_sq_eq]
  simp only [bisectorFrobeniusSq, Complex.sq_norm]

theorem bk_almostL2_frob_continuous : Continuous bkFrobenius := by
  have he : bkFrobenius = fun g => Real.sqrt (bisectorFrobeniusSq g) := by
    funext g
    rw [← bk_almostL2_frob_eq, Real.sqrt_sq (bkFrobenius_pos g).le]
  rw [he]
  exact continuous_bisectorFrobeniusSq.sqrt

open scoped Matrix.Norms.Frobenius in
theorem bk_almostL2_frob_mul (g h : BKSpinGroup) :
    bkFrobenius (g*h) ≤ bkFrobenius g * bkFrobenius h := by
  have he (k : BKSpinGroup) : ‖k.val‖ = bkFrobenius k := by
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
    simp only [bkFrobenius, Real.rpow_two]
  rw [← he, ← he, ← he]
  exact Matrix.frobenius_norm_mul g.val h.val

theorem bk_almostL2_frob_ball_compact {R : ℝ} (hR : 0 ≤ R) :
    IsCompact {g | bkFrobenius g ≤ R} := by
  convert isCompact_spin_radial_le (R^2) using 1
  ext g
  simp only [Set.mem_ofPred_eq, ← bk_almostL2_frob_eq]
  exact sq_le_sq₀ (bkFrobenius_pos g).le hR |>.symm

private theorem bk_almostL2_ball_volume {R : ℝ} (hR : 1 ≤ R) :
    bkCHHHaar.real {g | bkFrobenius g ≤ R} ≤ (1024*bkCHHHaar.real spinUnitBall)*R^4 := by
  have hp : 0 ≤ R := by linarith
  have hr₂ : 1 ≤ R^2 := one_le_pow₀ hR
  have hsub : {g | bkFrobenius g ≤ R} ⊆ {g | bisectorFrobeniusSq g < 2*(R^2)} := by
    intro g hg
    change bkFrobenius g ≤ R at hg
    change bisectorFrobeniusSq g < 2*(R^2)
    rw [← bk_almostL2_frob_eq]
    exact ((sq_le_sq₀ (bkFrobenius_pos g).le hp).2 hg).trans_lt (by linarith)
  have htop : bkCHHHaar {g | bisectorFrobeniusSq g < 2*(R^2)} ≠ ⊤ :=
    ((measure_mono (fun g hg => (show bisectorFrobeniusSq g < 2*(R^2) from hg).le)).trans_lt
      ((isCompact_spin_radial_le (2*R^2)).measure_lt_top (μ := bkCHHHaar))).ne
  exact ((measureReal_mono hsub htop).trans (spin_ball_volume bkCHHHaar (R^2) hr₂)).trans_eq (by ring)

theorem bk_almostL2_radial_truncation {R : ℝ} (hR : 1 ≤ R) (n : ℕ) :
    (∫ g in {g | bkFrobenius g ≤ R^n}, (bkFrobenius g ^ 4)⁻¹ ∂bkCHHHaar) ≤
      (1024*bkCHHHaar.real spinUnitBall)*R^4*(n:ℝ) := by
  let B (k : ℕ) : Set BKSpinGroup := {g | bkFrobenius g ≤ R^k}
  let f (g : BKSpinGroup) := (bkFrobenius g ^ 4)⁻¹
  let C := 1024 * bkCHHHaar.real spinUnitBall
  have hRc : 0 < R := zero_lt_one.trans_le hR
  have hcomp (k : ℕ) : IsCompact (B k) := bk_almostL2_frob_ball_compact (by positivity)
  have hmeas (k : ℕ) : MeasurableSet (B k) := (hcomp k).isClosed.measurableSet
  have hi (k : ℕ) : IntegrableOn f (B k) bkCHHHaar :=
    ((bk_almostL2_frob_continuous.pow 4).inv₀ (fun g => (pow_pos (bkFrobenius_pos g) _).ne')).continuousOn.integrableOn_compact (hcomp k)
  change (∫ g in B n, f g ∂bkCHHHaar) ≤ C*R^4*(n:ℝ)
  induction n with
  | zero =>
    have h0 : B 0 = ∅ := by
      ext g
      simp only [B, Set.mem_ofPred_eq, pow_zero, Set.mem_empty_iff_false, iff_false]
      nlinarith [bkFrobenius_pos g, bkFrobenius_sq_ge_two g]
    simp [h0]
  | succ n ih =>
    let S := B (n+1) \ B n
    have hsub : B n ⊆ B (n+1) := by
      intro g hg
      change bkFrobenius g ≤ R^n at hg
      change bkFrobenius g ≤ R^(n+1)
      exact hg.trans (by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hR)
    have hS : MeasurableSet S := (hmeas _).diff (hmeas _)
    have hSt : bkCHHHaar S ≠ ⊤ :=
      ((measure_mono Set.sdiff_subset).trans_lt ((hcomp (n+1)).measure_lt_top (μ := bkCHHHaar))).ne
    have hmono : (∫ g in S, f g ∂bkCHHHaar) ≤ ∫ _ in S, ((R^n)^4)⁻¹ ∂bkCHHHaar := by
      refine setIntegral_mono_on ((hi _).mono_set Set.sdiff_subset)
        (integrableOn_const hSt) hS ?_
      intro g hg
      have hh : R^n < bkFrobenius g := lt_of_not_ge hg.2
      exact inv_anti₀ (pow_pos (pow_pos hRc _) _) (pow_le_pow_left₀ (by positivity) hh.le _)
    rw [setIntegral_const, smul_eq_mul] at hmono
    have hvol : bkCHHHaar.real S ≤ C*(R^(n+1))^4 :=
      (measureReal_mono Set.sdiff_subset ((hcomp (n+1)).measure_lt_top (μ := bkCHHHaar)).ne).trans
        (bk_almostL2_ball_volume (one_le_pow₀ hR))
    have hshell : (∫ g in S, f g ∂bkCHHHaar) ≤ C*R^4 := by
      refine (hmono.trans (mul_le_mul_of_nonneg_right hvol (by positivity))).trans_eq ?_
      rw [show R^(n+1) = R^n * R from pow_succ R n, mul_pow]
      field_simp [hRc.ne']
    have hsplit : (∫ g in S, f g ∂bkCHHHaar) =
        (∫ g in B (n+1), f g ∂bkCHHHaar) - ∫ g in B n, f g ∂bkCHHHaar :=
      setIntegral_sdiff (hmeas _) (hi _) hsub
    rw [hsplit] at hshell
    rw [Nat.cast_succ]
    linarith

end Kontorovich.ApollonianLocalGlobal
