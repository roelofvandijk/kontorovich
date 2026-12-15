module

public import Kontorovich.ApollonianLocalGlobal.H3Chart
public import Kontorovich.ApollonianLocalGlobal.SpinCoercive
import Mathlib.Data.Set.Countable

/-! Finite orbit-height sublevels for the base spin group in upper
half-space coordinates. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

def h3Height (z : BKH3Coordinates) : ℝ :=
  (‖z.1‖^2 + z.2^2) / z.2 + 1 / z.2

theorem h3Height_eq_chart_trace (z : BKH3Coordinates) :
    h3Height z = ((h3Chart z) 0 0).re + ((h3Chart z) 1 1).re := by
  rfl

theorem h3Height_finite {z : BKH3Coordinates} (hz : z ∈ bkH3) (T : ℝ) :
    {g : bkAppendixH3Subgroup 1 | h3Height (bkH3Act g.val z) ≤ T}.Finite := by
  refine Set.Finite.of_finite_image ?_ Subtype.val_injective.injOn
  refine (spin_geometric_height_finite (h3Chart_point hz) T).subset ?_
  rintro _ ⟨g, hg, rfl⟩
  refine ⟨g.property, ?_⟩
  change h3Height (bkH3Act g.val z) ≤ T at hg
  rw [h3Height_eq_chart_trace, h3Chart_action g.val hz] at hg
  exact hg

theorem bkH3Act_one {z : BKH3Coordinates} (hz : z ∈ bkH3) : bkH3Act 1 z = z := by
  apply h3Chart_inj (bkH3Act_mem 1 hz) hz
  rw [h3Chart_action 1 hz]
  simp [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_one]

theorem bkH3Act_mul (g k : BKH3Spin) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Act (g*k) z = bkH3Act g (bkH3Act k z) := by
  apply h3Chart_inj (bkH3Act_mem (g*k) hz) (bkH3Act_mem g (bkH3Act_mem k hz))
  rw [h3Chart_action (g*k) hz, h3Chart_action g (bkH3Act_mem k hz), h3Chart_action k hz]
  simp only [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

instance bkAppendixH3Subgroup_one_countable : Countable (bkAppendixH3Subgroup 1) := by
  let key (g : BKGaussianSL2) (i j : Fin 2) : ℤ × ℤ := ((g i j).re, (g i j).im)
  have hkey : Function.Injective key := by
    intro g h e
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hij := congrFun (congrFun e i) j
    exact Zsqrtd.ext (congrArg Prod.fst hij) (congrArg Prod.snd hij)
  let _ : Countable BKGaussianSL2 := hkey.countable
  refine Set.Countable.to_subtype ?_
  show Set.Countable (bkAppendixH3Subgroup 1 : Set BKH3Spin)
  refine (Set.countable_range (fun g : BKGaussianSL2 => bkAppendixSpinEmbedding g)).mono ?_
  rw [spin_level_one]
  rintro _ ⟨g, _, rfl⟩
  exact Set.mem_range_self g

end Kontorovich.ApollonianLocalGlobal
