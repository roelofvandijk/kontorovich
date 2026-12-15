module

public import Kontorovich.ApollonianLocalGlobal.RealChamberAction
import Mathlib.Tactic.Linarith

/-! BK §4.1. Minimize height over both chambers of the even subgroup. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

def chamberScore (x : RealQuad) := min (realHeight x) (realHeight (realReflect 0 x))

theorem realHeight_reflect (x : RealQuad) (i : Fin 4) :
    realHeight (realReflect i x) = realHeight x + 2 * realFace x i := by
  fin_cases i <;> norm_num [realFace, realReflect, realHeight] <;> ring

theorem chamberScore_min (x : RealQuad)
    (h : ∀ i j, chamberScore x ≤ chamberScore (realReflect j (realReflect i x)))
    (i : Fin 4) (hi : i ≠ 0) :
    0 ≤ realFace x i ∧ 0 ≤ realFace x i + 2 * realFace x 0 := by
  rcases le_total (realHeight x) (realHeight (realReflect 0 x)) with ha | ha
  · have hb := (h i 0).trans (min_le_right _ _)
    rw [chamberScore, min_eq_left ha, realReflect_twice, realHeight_reflect] at hb
    rw [realHeight_reflect] at ha
    constructor <;> linarith
  · have hb := (h 0 i).trans (min_le_left _ _)
    rw [chamberScore, min_eq_right ha, realHeight_reflect (realReflect 0 x),
      realReflect_face_of_ne x hi] at hb
    rw [realHeight_reflect] at ha
    constructor <;> linarith

theorem chamberScore_scalar (u v r s : ℝ) (hu : 0 < u) (hv : 0 ≤ v)
    (hd : u*v - (r*r + s*s) = 1) :
    u+v ≤ 6*(u/2 + 2*v - s - r) := by
  have ha : (6*(s+r))^2 ≤ (2*u+9*v)^2 := by
    nlinarith only [sq_nonneg (2*u-9*v), sq_nonneg (s-r), hd]
  have hb : 6*(s+r) ≤ 2*u+9*v := by
    by_contra! h
    nlinarith only [ha, mul_pos (sub_pos.mpr h) (show 0 < 6*(s+r)+(2*u+9*v) by linarith)]
  linarith

end Kontorovich.ApollonianLocalGlobal
