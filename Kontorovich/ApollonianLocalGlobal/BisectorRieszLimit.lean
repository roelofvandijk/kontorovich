module

public import Kontorovich.ApollonianLocalGlobal.BisectorRiesz
public import Kontorovich.ApollonianLocalGlobal.BisectorDual
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The limiting complementary-series kernel is the Riesz transform at the south pole. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped ComplexConjugate

private theorem bcrRiesz_southPole_eq : bkSouthPole = sphereNeg bkNorthPole := by
  apply Subtype.ext
  ext i
  fin_cases i <;> norm_num [bkSouthPole, bkNorthPole, sphereNeg, PiLp.neg_apply]

public theorem bcrRiesz_south (s : ℝ) (hs : 1 < s) (G : BisectorSphere → ℂ) :
    (∫ x : BisectorSphere,
      G x * (((1 - dist bkNorthPole x ^ 2 / 4) ^ (-(2 - s)) : ℝ) : ℂ) ∂bkSphereArea) =
      bcrRiesz s G bkSouthPole / ((s - 1 : ℝ) : ℂ) := by
  rw [bcrRiesz, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hs.ne'))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hd : dist bkSouthPole x ^ 2 / 4 = 1 - dist bkNorthPole x ^ 2 / 4 := by
    rw [bcrRiesz_southPole_eq, dist_sphereNeg_sq]
    ring
  change G x * (((1 - dist bkNorthPole x ^ 2 / 4) ^ (-(2 - s)) : ℝ) : ℂ) =
    (((dist bkSouthPole x ^ 2 / 4) ^ (-(2 - s)) : ℝ) : ℂ) * G x
  rw [hd, mul_comm (G x)]

public theorem bcrRiesz_conj (s : ℝ) (G : BisectorSphere → ℂ) (x : BisectorSphere) :
    bcrRiesz s (fun z => conj (G z)) x = conj (bcrRiesz s G x) := by
  rw [bcrRiesz, bcrRiesz, map_mul, ← integral_conj, Complex.conj_ofReal]
  simp only [map_mul, Complex.conj_ofReal]

public theorem bcr_model_main_term_riesz {s q L B : ℝ}
    (hq : 0 < q) (hs : 1 < s-q) (hs' : s < 2) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (F G : BisectorSphere → ℂ) (hf : Continuous F) (hg : Continuous G)
    (hl : ∀ x, ‖F x - F bkNorthPole‖ ≤ L * (dist bkNorthPole x ^ 2 / 4) ^ q)
    (hb : ∀ x, ‖G x‖ ≤ B) (t : ℝ) (ht : 1 ≤ t) :
    let a := bkCartanRay t
    ‖(Real.exp ((2-s)*t) : ℂ) *
        (∫ x : BisectorSphere, F x * (G (bkBoundaryAction a⁻¹ x) *
          (psKernel s (spinFoot a) x.val : ℂ)) ∂bkSphereArea) -
        F bkNorthPole * bcrRiesz s G bkSouthPole / ((s - 1 : ℝ) : ℂ)‖ ≤
      (L * B * (s-q-1)⁻¹ + ‖F bkNorthPole‖ * B * (2 * (s-1)⁻¹)) * Real.exp (-2*q*t) := by
  have h := bcr_model_main_term hq hs hs' hL hB G hg hb F hf hl t ht
  dsimp only at h ⊢
  rw [bcrRiesz_south s (by linarith) G, ← mul_div_assoc] at h
  exact h

public theorem bcrRiesz_ray_error {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    ∃ q C : ℝ, 0 < 2*q ∧ 2*q < s-1 ∧ 0 < C ∧
      ∀ (H G : BisectorSphere → ℂ), Continuous H → Continuous G →
        ∀ B₁ B₂ : ℝ, (∀ x, ‖H x‖ ≤ B₁) → (∀ x, ‖G x‖ ≤ B₂) →
          ∀ t : ℝ, 1 ≤ t →
            let a := bkCartanRay t
            ‖(Real.exp ((2-s)*t) : ℂ) *
                (∫ x : BisectorSphere, bcrRiesz s H x *
                  (G (bkBoundaryAction a⁻¹ x) * (psKernel s (spinFoot a) x.val : ℂ)) ∂bkSphereArea) -
                bcrRiesz s H bkNorthPole * bcrRiesz s G bkSouthPole / ((s - 1 : ℝ) : ℂ)‖ ≤
              C*B₁*B₂*Real.exp (-2*q*t) := by
  obtain ⟨q, M, hq, hqs, hM, hh⟩ := bcrRiesz_holder hs hs'
  have hq' : 0 < q := by linarith
  have hsq : 1 < s-q := by linarith
  have hp : 0 ≤ (s-q-1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hsq.le)
  have hk : 0 < 2*(s-1)⁻¹ := mul_pos (by norm_num) (inv_pos.mpr (sub_pos.mpr hs))
  refine ⟨q, M*(s-q-1)⁻¹ + 2*(s-1)⁻¹, hq, hqs,
    add_pos_of_nonneg_of_pos (mul_nonneg hM.le hp) hk, ?_⟩
  intro H G hH hG B₁ B₂ hB₁ hB₂ t ht
  have hB₁' : 0 ≤ B₁ := (norm_nonneg _).trans (hB₁ bkNorthPole)
  have hB₂' : 0 ≤ B₂ := (norm_nonneg _).trans (hB₂ bkNorthPole)
  have h := bcr_model_main_term_riesz hq' hsq hs' (mul_nonneg hM.le hB₁') hB₂'
    (bcrRiesz s H) G (bcrRiesz_continuous hs hs' hH) hG (fun x => by
      simpa only [dist_comm x bkNorthPole] using hh H hH B₁ hB₁ x bkNorthPole) hB₂ t ht
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  calc
    _ ≤ M*B₁*B₂*(s-q-1)⁻¹ + B₁*B₂*(2*(s-1)⁻¹) :=
      add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (bcrRiesz_norm_le hs hs' hH hB₁ bkNorthPole) hB₂') hk.le) _
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
