module
public import Kontorovich.ApollonianLocalGlobal.H3NorthIntegral
public import Kontorovich.ApollonianLocalGlobal.ChamberFaces
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! BK §4. The two vertical walls of the doubled Descartes chamber
place every point above height one in the north cusp integral. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped Matrix

theorem h3_north_walls {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (hc : ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re ≤ 0) : |z.1.re| ≤ 2 := by
  have hh := ((chamberFaces_closed _ (h3Chart_point hz).1).mp hc) 1 (by decide)
  have hy : 0 < z.2 := hz
  have he : (h3Chart z 0 1).re = z.1.re / z.2 := by
    change (z.1 / (z.2 : ℂ)).re = _
    rw [Complex.div_ofReal_re]
  have hb : (h3Chart z 1 1).re = 1 / z.2 := by rfl
  simp [realFace, realHeight, decodeSpin, he, hb] at hh
  rw [abs_le]
  constructor
  · apply (div_le_div_iff_of_pos_right hy).mp
    rw [neg_div,show (2:ℝ) / z.2 = 2 * (1/z.2) by ring]
    simp
    nlinarith
  · apply (div_le_div_iff_of_pos_right hy).mp
    rw [show (2:ℝ) / z.2 = 2 * (1/z.2) by ring]
    simp
    nlinarith

theorem h3_north_region {z : BKH3Coordinates} (hy : 1 < z.2) (hx : |z.1.re| ≤ 2) :
    z ∈ h3CuspPoint 1 '' ({x : ℂ | |x.re| ≤ 2} ×ˢ Ioi (0 : ℝ)) := by
  have hp := zero_lt_one.trans hy
  let w : ℂ := ⟨z.1.re,z.1.im / z.2⟩
  refine ⟨(w,Real.log z.2),⟨hx,Real.log_pos hy⟩,?_⟩
  apply Prod.ext
  · apply Complex.ext
    · simp only [w,h3CuspPoint, Complex.add_re,Complex.smul_re, Complex.one_re,Complex.I_re, smul_eq_mul, mul_one, mul_zero, add_zero]
    · simp only [w,h3CuspPoint, Complex.add_im,Complex.smul_im, Complex.one_im,Complex.I_im, smul_eq_mul, mul_one, mul_zero, zero_add, show (2:ℝ)-1 = 1 by norm_num, one_mul, Real.exp_log hp]
      field_simp
  · exact Real.exp_log hp

theorem ps_l2_north_chamber (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      {z : BKH3Coordinates | 1 < z.2 ∧ ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re ≤ 0} := by
  apply (h3_north_full_section A hd hp ν hμ hk hcap).mono_set
  intro z hz
  exact h3_north_region hz.1 (h3_north_walls (zero_lt_one.trans hz.1) hz.2)

end Kontorovich.ApollonianLocalGlobal
