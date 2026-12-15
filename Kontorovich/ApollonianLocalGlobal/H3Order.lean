module

public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Mathlib.Order.Prod.Lex.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

/-! A measurable tie-breaker for minimizing a real function on an H³ orbit. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory

def h3Key (h : BKH3Coordinates → ℝ) (z : BKH3Coordinates) : ℝ ×ₗ (ℝ ×ₗ (ℝ ×ₗ ℝ)) :=
  toLex (h z, toLex (z.1.re, toLex (z.1.im, z.2)))

theorem h3Key_injective (h : BKH3Coordinates → ℝ) : Function.Injective (h3Key h) := by
  intro z w he
  simp only [h3Key, toLex_inj, Prod.mk.injEq] at he
  exact Prod.ext (Complex.ext he.2.1 he.2.2.1) he.2.2.2

theorem h3Key_le_of_lt {h : BKH3Coordinates → ℝ} {z w : BKH3Coordinates}
    (hl : h z < h w) : h3Key h z ≤ h3Key h w := by
  unfold h3Key
  exact Prod.Lex.toLex_le_toLex.mpr (Or.inl hl)

theorem measurable_bkH3Act (g : BKH3Spin) : Measurable (bkH3Act g) := by
  unfold bkH3Act
  dsimp only
  fun_prop

theorem measurableSet_h3Key_le {h : BKH3Coordinates → ℝ} (hh : Measurable h)
    (g : BKH3Spin) : MeasurableSet {z | h3Key h z ≤ h3Key h (bkH3Act g z)} := by
  have hg := measurable_bkH3Act g
  have hr : Measurable (fun z : BKH3Coordinates => z.1.re) :=
    Complex.continuous_re.measurable.comp measurable_fst
  have hi : Measurable (fun z : BKH3Coordinates => z.1.im) :=
    Complex.continuous_im.measurable.comp measurable_fst
  have ht : Measurable (Prod.snd : BKH3Coordinates → ℝ) := measurable_snd
  simp only [h3Key, Prod.Lex.toLex_le_toLex, Set.ofPred_or, Set.ofPred_and]
  exact (measurableSet_lt hh (hh.comp hg)).union
    ((measurableSet_eq_fun hh (hh.comp hg)).inter
      ((measurableSet_lt hr (hr.comp hg)).union
        ((measurableSet_eq_fun hr (hr.comp hg)).inter
          ((measurableSet_lt hi (hi.comp hg)).union
            ((measurableSet_eq_fun hi (hi.comp hg)).inter
              (measurableSet_le ht (ht.comp hg)))))))

end Kontorovich.ApollonianLocalGlobal
