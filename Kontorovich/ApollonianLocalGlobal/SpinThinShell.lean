module

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! The radial upper bound for the thin shells in BK (5.9), Lemma 5.1. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory

private theorem thin_shell_rpow_le (δ ξ Y a b : ℝ)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2) (hξ : 0 < ξ) (hξ₄ : ξ ≤ 1/4) (hY : 0 < Y)
    (ha : Y/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3*Y) (hgap : b-a ≤ ξ*Y) :
    b^δ - a^δ ≤ 12*ξ*Y^δ := by
  let t := b/a
  have ha₀ : 0 < a := (by positivity : 0 < Y/2).trans_le ha
  have ht : 1 ≤ t := (one_le_div ha₀).mpr hab
  have hta : t*a = b := div_mul_cancel₀ _ ha₀.ne'
  have ht₃ : t+1 ≤ 3 := by
    have hab₂ : b ≤ 2*a := by
      linarith only [ha, hY, hgap, mul_le_mul_of_nonneg_right hξ₄ hY.le]
    have ht₂ : t ≤ 2 := (div_le_iff₀ ha₀).mpr hab₂
    linarith
  have hr (x : ℝ) (hx : 0 < x) : x^δ = x*x^(δ-1) := by
    conv_lhs => rw [show δ = 1 + (δ-1) by ring, Real.rpow_add hx, Real.rpow_one]
  have hpow : a^(δ-1) ≤ 3*Y^(δ-1) := by
    calc
      _ ≤ (3*Y)^(δ-1) :=
        Real.rpow_le_rpow ha₀.le (hab.trans hb) (sub_nonneg.mpr hδ₁.le)
      _ = (3:ℝ)^(δ-1)*Y^(δ-1) := Real.mul_rpow (by norm_num) hY.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
          (by linarith : δ-1 ≤ 1)).trans_eq (Real.rpow_one 3)) (Real.rpow_nonneg hY.le _)
  have he : b^δ - a^δ ≤ (t^2 - 1)*a^δ := by
    rw [← hta, Real.mul_rpow (zero_le_one.trans ht) ha₀.le, ← sub_one_mul, ← Real.rpow_ofNat t 2]
    exact mul_le_mul_of_nonneg_right
      (sub_le_sub_right (Real.rpow_le_rpow_of_exponent_le ht hδ₂.le) 1) (Real.rpow_nonneg ha₀.le _)
  calc
    _ ≤ (t^2 - 1)*a^δ := he
    _ = (t+1)*(b-a)*a^(δ-1) := by rw [hr a ha₀, ← hta]; ring
    _ ≤ 3*(ξ*Y)*(3*Y^(δ-1)) := by
      exact mul_le_mul (mul_le_mul ht₃ hgap (sub_nonneg.mpr hab) (by norm_num))
        hpow (Real.rpow_nonneg ha₀.le _) (by positivity)
    _ ≤ _ := by
      rw [hr Y hY]
      nlinarith only [mul_nonneg (mul_nonneg hξ.le hY.le) (Real.rpow_nonneg hY.le (δ-1))]

/-- Apply the uniform shell error to one thin cap pair. Probability mass
and normalized twist length bound the angular coefficient by c. -/
private theorem bisector_thin_shell_le_of_error (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (x y : BisectorSphere) (r u : ℝ) (I : BisectorArc)
    (c θ B δ Y ξ a b : ℝ) (hc : 0 < c) (hθ : 0 < θ) (hθδ : θ < δ) (hB : 0 ≤ B)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2) (hY : 1 ≤ Y) (hξ : 0 < ξ) (hξ₄ : ξ ≤ 1/4)
    (ha : Y/2 ≤ a) (hab : a ≤ b) (hb : b ≤ 3*Y) (hgap : b-a ≤ ξ*Y)
    (herr : |((bisectorShell Γ A (bisectorCap x r) (bisectorCap y u) I a b).ncard : ℝ) -
        c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * I.length *
          (b^δ - a^δ)| ≤ B * (b^θ + a^θ)) :
    ((bisectorShell Γ A (bisectorCap x r) (bisectorCap y u) I a b).ncard : ℝ) ≤
      12*c*ξ*Y^δ + 18*B*Y^θ := by
  have hY₀ : 0 < Y := zero_lt_one.trans_le hY
  have ha₀ : 0 ≤ a := (by positivity : 0 ≤ Y/2).trans ha
  have hθ₂ : θ ≤ 2 := (hθδ.trans hδ₂).le
  have hr (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 3*Y) : t^θ ≤ 9*Y^θ := by
    calc
      _ ≤ (3*Y)^θ := Real.rpow_le_rpow ht ht' hθ.le
      _ = (3:ℝ)^θ*Y^θ := Real.mul_rpow (by norm_num) hY₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by
          calc
            _ ≤ (3:ℝ)^(2:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ₂
            _ = 9 := by rw [Real.rpow_ofNat]; norm_num)
        (Real.rpow_nonneg hY₀.le _)
  have h₁ : (ν (bisectorCap x r)).toReal ≤ 1 := measureReal_le_one
  have h₂ : (ν (bisectorCap y u)).toReal ≤ 1 := measureReal_le_one
  have hmass : c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * I.length ≤ c := by
    calc
      _ ≤ c * 1 * 1 * 1 := mul_le_mul
        (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hc.le) h₂ (ENNReal.toReal_nonneg) (by positivity))
        I.length_le_one I.length_nonneg (by positivity)
      _ = _ := by ring
  have hrad := thin_shell_rpow_le δ ξ Y a b hδ₁ hδ₂ hξ hξ₄ hY₀ ha hab hb hgap
  have hrad₀ : 0 ≤ b^δ - a^δ :=
    sub_nonneg.mpr (Real.rpow_le_rpow ha₀ hab (by linarith))
  have hs := (abs_le.mp herr).2
  calc
    _ ≤ c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal * I.length *
          (b^δ - a^δ) + B * (b^θ + a^θ) := by linarith only [hs]
    _ ≤ c * (12*ξ*Y^δ) + B * (9*Y^θ + 9*Y^θ) :=
      add_le_add (mul_le_mul hmass hrad hrad₀ hc.le)
        (mul_le_mul_of_nonneg_left (add_le_add (hr b (ha₀.trans hab) hb) (hr a ha₀ (hab.trans hb))) hB)
    _ = _ := by ring

theorem vinogradov_bisector_thin_shells (A : BisectorCartan)
    (δ D κ : ℝ) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ (bkAppendixH3Subgroup 1) ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2) (cap : CapRate A δ D κ ν) :
    ∃ c θ B T₀ : ℝ, 0 < c ∧ 0 < θ ∧ θ < δ ∧ 0 ≤ B ∧ 2 ≤ T₀ ∧ θ = cap.θ ∧
    ∀ (x y : BisectorSphere) (r u : ℝ),
      0 ≤ r → r ≤ 2 → 0 ≤ u → u ≤ 2 →
      bisectorCapBoundaryBound ν D κ x r → bisectorCapBoundaryBound ν D κ y u →
      ∀ Y ξ a b : ℝ, 1 ≤ Y → 0 < ξ → ξ ≤ 1/4 →
        Y/2 ≤ a → a ≤ b → b ≤ 3*Y → b-a ≤ ξ*Y → T₀ ≤ a →
        ((bisectorShell (bkAppendixH3Subgroup 1) A (bisectorCap x r) (bisectorCap y u) bisectorFullArc a b).ncard : ℝ) ≤
          12*c*ξ*Y^δ + 18*B*Y^θ := by
  have H := cap.shells hfinite
  rcases cap with ⟨c,θ,B,T₀,hc,hθ,hθδ,hB,hT₀,hball⟩
  refine ⟨c, θ, B, T₀, hc, hθ, hθδ, hB, hT₀, rfl, ?_⟩
  intro x y r u hr₀ hr₂ hu₀ hu₂ hbr hbu Y ξ a b hY hξ hξ₄ ha hab hb hgap haT
  exact bisector_thin_shell_le_of_error (bkAppendixH3Subgroup 1) A ν x y r u bisectorFullArc c θ B δ Y ξ a b hc hθ hθδ hB
    hδ₁ hδ₂ hY hξ hξ₄ ha hab hb hgap (H x y r u hr₀ hr₂ hu₀ hu₂ hbr hbu a b haT hab)

end Kontorovich.ApollonianLocalGlobal
