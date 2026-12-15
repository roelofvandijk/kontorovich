module
public import Kontorovich.ApollonianLocalGlobal.SpinTranslation
public import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
import Mathlib.MeasureTheory.Group.Measure

/-! BK (4.5). Lift the scalar base eigenfunction to the regular action. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped Classical

variable (q : ℕ) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

omit [μ.IsHaarMeasure] [μ.IsMulRightInvariant] in
theorem spinFoot_mem (g : BKSpinGroup) : spinFoot g ∈ bkH3 := by
  exact bkH3Act_mem g (show ((0,1) : BKH3Coordinates) ∈ bkH3 from (show (0:ℝ) < 1 by norm_num))

theorem spinGround_rep (φ : BKH3Coordinates → ℝ)
    (hi : bkH3Invariant (bkAppendixH3Subgroup 1) φ)
    (hp : ∀ z ∈ bkH3, 0 < φ z)
    (hl : MemLp (fun g => (φ (spinFoot g) : ℂ)) 2 (μ.restrict (spinDomain q))) :
    ∃ v : SpinLp q μ, v ≠ 0 ∧ spinLpRep q μ v =ᵐ[μ] fun g => (φ (spinFoot g) : ℂ) := by
  let f := fun g => (φ (spinFoot g) : ℂ)
  have he (a : bkAppendixH3Subgroup q) (x : BKSpinGroup) : f (a.val*x) = f x := by
    unfold f
    rw [spinFoot_mul]
    exact congrArg Complex.ofReal (hi (Subgroup.inclusion (h3Level_le q) a) _ (spinFoot_mem x))
  have hh := spinLp_lift q μ f hl he
  refine ⟨hl.toLp f,?_,hh⟩
  intro hv
  have hz : (fun _ : BKSpinGroup => (0:ℂ)) =ᵐ[μ] f := by
    rw [hv] at hh
    have hz' := spinLp_lift q μ (0 : BKSpinGroup → ℂ) (MemLp.zero) (fun _ _ => rfl)
    rw [MemLp.toLp_zero] at hz'
    exact hz'.symm.trans hh
  obtain ⟨g,hg⟩ := hz.exists
  exact (ne_of_gt (hp _ (spinFoot_mem g))) (by exact_mod_cast (show (φ (spinFoot g) : ℂ) = 0 from hg.symm))

end Kontorovich.ApollonianLocalGlobal
