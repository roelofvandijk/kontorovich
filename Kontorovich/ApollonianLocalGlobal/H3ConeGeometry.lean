module

public import Kontorovich.ApollonianLocalGlobal.H3NorthWalls
public import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The simple Descartes chamber in the upper-half-space chart. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Matrix

@[expose] def h3SimpleChamber : Set BKH3Coordinates :=
  {z | z ∈ bkH3 ∧ ∀ i, 0 ≤ realFace (decodeSpin (h3Chart z)) i}

theorem h3_simple_chamber_measurable : MeasurableSet h3SimpleChamber := by
  rw [h3SimpleChamber, Set.ofPred_and, Set.ofPred_forall]
  refine (measurableSet_lt measurable_const measurable_snd).inter (MeasurableSet.iInter ?_)
  intro i
  apply measurableSet_le measurable_const
  fin_cases i <;> simp [realFace, realHeight, decodeSpin, h3Chart] <;> fun_prop

theorem h3_simple_chamber_abs_re_le {z : BKH3Coordinates} (hz : z ∈ h3SimpleChamber) :
    |z.1.re| ≤ 2 := by
  apply h3_north_walls hz.1
  apply (chamberFaces_closed _ (h3Chart_point hz.1).1).mpr
  intro i _
  exact ⟨hz.2 i, add_nonneg (hz.2 i) (mul_nonneg (by norm_num) (hz.2 0))⟩

theorem h3_decodeSpin_tail_sum (z : BKH3Coordinates) :
    decodeSpin (h3Chart z) 2 + decodeSpin (h3Chart z) 3 = 1 / z.2 := by
  simp [decodeSpin, h3Chart]

private theorem h3_cone_scaled_realHeight {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    z.2 * realHeight (decodeSpin (h3Chart z)) =
      (z.1.re^2 + z.1.im^2 + z.2^2)/2 + 2 - z.1.re - z.1.im := by
  have hy : 0 < z.2 := hz
  have hre : (h3Chart z 0 1).re = z.1.re / z.2 := Complex.div_ofReal_re _ _
  have him : (h3Chart z 0 1).im = z.1.im / z.2 := Complex.div_ofReal_im _ _
  have h00 : (h3Chart z 0 0).re = (‖z.1‖^2 + z.2^2) / z.2 := rfl
  have h11 : (h3Chart z 1 1).re = 1 / z.2 := rfl
  simp [realHeight, decodeSpin, hre, him, h00, h11, Complex.sq_norm, Complex.normSq_apply]
  field_simp [hy.ne']
  ring

theorem h3_simple_chamber_box_height_le {z : BKH3Coordinates} (hz : z ∈ h3SimpleChamber)
    (him : |z.1.im| ≤ 3) (hy₁ : z.2 ≤ 1) :
    realHeight (decodeSpin (h3Chart z)) / 100 ≤
      decodeSpin (h3Chart z) 2 + decodeSpin (h3Chart z) 3 := by
  have hy : 0 < z.2 := hz.1
  obtain ⟨hre₀, hre₁⟩ := abs_le.mp (h3_simple_chamber_abs_re_le hz)
  obtain ⟨him₀, him₁⟩ := abs_le.mp him
  have hre₂ : z.1.re^2 ≤ 4 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hre₁ : 0 ≤ 2 - z.1.re)
      (by linarith only [hre₀] : 0 ≤ 2 + z.1.re)]
  have him₂ : z.1.im^2 ≤ 9 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr him₁ : 0 ≤ 3 - z.1.im)
      (by linarith only [him₀] : 0 ≤ 3 + z.1.im)]
  have hy₂ : z.2^2 ≤ 1 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hy₁) (by linarith only [hy] : 0 ≤ 1 + z.2)]
  rw [h3_decodeSpin_tail_sum]
  apply (mul_le_mul_iff_right₀ hy).mp
  rw [← mul_div_assoc, h3_cone_scaled_realHeight hz.1, one_div, mul_inv_cancel₀ hy.ne']
  linarith only [hre₀, him₀, hre₂, him₂, hy₂]

theorem h3_simple_chamber_realHeight_pos {z : BKH3Coordinates} (hz : z ∈ h3SimpleChamber) :
    0 < realHeight (decodeSpin (h3Chart z)) := by
  have hy : 0 < z.2 := hz.1
  have h : 0 < z.2 * realHeight (decodeSpin (h3Chart z)) := by
    rw [h3_cone_scaled_realHeight hz.1]
    nlinarith only [sq_nonneg (z.1.re-1), sq_nonneg (z.1.im-1), sq_nonneg z.2]
  exact (mul_pos_iff_of_pos_left hy).mp h

theorem h3_simple_chamber_height_le {z : BKH3Coordinates} (hz : z ∈ h3SimpleChamber) :
    h3Height z ≤ 10 * realHeight (decodeSpin (h3Chart z)) := by
  have hy : 0 < z.2 := hz.1
  have htrace : z.2 * h3Height z = z.1.re^2 + z.1.im^2 + z.2^2 + 1 := by
    rw [h3Height, Complex.sq_norm, Complex.normSq_apply]
    field_simp [hy.ne']
  apply (mul_le_mul_iff_right₀ hy).mp
  rw [htrace, ← mul_assoc, mul_comm z.2 10, mul_assoc, h3_cone_scaled_realHeight hz.1]
  nlinarith only [sq_nonneg (z.1.re-5/4), sq_nonneg (z.1.im-5/4), sq_nonneg z.2]

end Kontorovich.ApollonianLocalGlobal
