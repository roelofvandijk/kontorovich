module
public import Kontorovich.ApollonianLocalGlobal.SpinPhaseCost
public import Kontorovich.ApollonianLocalGlobal.SpinList
public import Kontorovich.ApollonianLocalGlobal.SpatialBox

/-! BK (5.22). Uniform phase variation on the finite spatial box. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Matrix.Norms.Frobenius

theorem spin_phase_box (s : Seed) {X Y₁ Y₂ : ℝ} (hX : 1 ≤ X)
    (_hY₁ : 0 < Y₁) (hY₂ : 0 < Y₂) (U Q : ℕ) (hu : 0 < U)
    (w : ℝ) (hw : 0 < w) {p : ℕ × ℕ} (hp : p ∈ (bkSpatialBox X U Q hu w hw).box)
    (L : SpinList Y₁) (i : ℕ) (hi : i ∈ L.indices) :
    spinPhaseCost p w * spinBendWidth s (L.lift i) Y₂ 1 ≤
      (19008 * Real.pi * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖) *
        (w * X^2 * Y₁ * Y₂) := by
  have hp' : p ∈ Icc 1 (⌈X⌉₊ : ℕ) ×ˢ Icc 1 (⌈2*X⌉₊ : ℕ) := hp
  obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp'
  have h₁ : (p.1 : ℝ) ≤ (⌈X⌉₊ : ℕ) := by
    exact_mod_cast (mem_Icc.mp hp₁).2
  have h₂ : (p.2 : ℝ) ≤ (⌈2*X⌉₊ : ℕ) := by
    exact_mod_cast (mem_Icc.mp hp₂).2
  have hc₁ := Nat.ceil_lt_add_one (show 0 ≤ X by linarith)
  have hc₂ := Nat.ceil_lt_add_one (show 0 ≤ 2*X by linarith)
  have hsum : 2*(p.1 : ℝ) + p.2 ≤ 7*X := by linarith
  have hsq := mul_self_le_mul_self (show 0 ≤ 2*(p.1 : ℝ) + p.2 by positivity) hsum
  have hXsq := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hX
  have hpoly :
      2*(2*(p.1 : ℝ))^2 + 4*(2*(p.1 : ℝ))*p.2 + 2*(p.2 : ℝ)^2 + 1 ≤ 99*X^2 := by
    nlinarith only [hsq, hXsq]
  have hphase : spinPhaseCost p w ≤ (2*Real.pi * w)*(99*X^2) := by
    unfold spinPhaseCost
    rw [abs_of_pos hw]
    exact mul_le_mul_of_nonneg_left hpoly (by positivity)
  have hwidth : spinBendWidth s (L.lift i) Y₂ 1 ≤
      (48 * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖ * (2*Y₁))*Y₂ := by
    unfold spinBendWidth
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right
      (L.height i hi (48 * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖) (by positivity)) hY₂.le
  have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed (L.lift i)) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  calc
    _ ≤ ((2*Real.pi * w)*(99*X^2)) *
        ((48 * ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖ * (2*Y₁))*Y₂) :=
      mul_le_mul hphase hwidth (by unfold spinBendWidth; positivity) (by positivity)
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
