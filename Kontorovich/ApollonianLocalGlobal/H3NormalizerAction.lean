module

public import Kontorovich.ApollonianLocalGlobal.SpinChamber
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The two central lifts of the identity on the real Descartes model. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

theorem bisectorHyperbolicAction_mul (g k : BisectorSL2) (X : BisectorMatrix) :
    bisectorHyperbolicAction (g * k) X =
      bisectorHyperbolicAction g (bisectorHyperbolicAction k X) := by
  simp [bisectorHyperbolicAction, Matrix.mul_assoc]

theorem bisectorHyperbolicAction_one (X : BisectorMatrix) :
    bisectorHyperbolicAction 1 X = X := by
  simp [bisectorHyperbolicAction, Matrix.SpecialLinearGroup.coe_one]

theorem bisectorHyperbolicAction_kernel (g : BisectorSL2)
    (h : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin x) :
    g = 1 ∨ g = -1 := by
  have hintertwine (x : RealQuad) :
      g.val * encodeSpin x = encodeSpin x * (g⁻¹).valᴴ := by
    have hcancel : (g⁻¹).val * g.val = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel]
      rfl
    have he := congrArg (fun M => M * (g⁻¹).valᴴ) (h x)
    dsimp only [bisectorHyperbolicAction] at he
    rwa [Matrix.mul_assoc (g.val * encodeSpin x), ← Matrix.conjTranspose_mul, hcancel,
      Matrix.conjTranspose_one, Matrix.mul_one] at he
  have h₀ := hintertwine ![1,1,0,0]
  have h₁ := hintertwine ![1,0,1,0]
  have h₂ := hintertwine ![1,0,0,0]
  rw [show encodeSpin ![1,1,0,0] = !![4,0;0,0] by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [encodeSpin]] at h₀
  rw [show encodeSpin ![1,0,1,0] = !![0,0;0,1] by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [encodeSpin]] at h₁
  rw [show encodeSpin ![1,0,0,0] = !![0,-1;-1,0] by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;> norm_num [encodeSpin]] at h₂
  have hb := congrArg (fun M : BisectorMatrix => M 0 1) h₁
  have hc := congrArg (fun M : BisectorMatrix => M 1 0) h₀
  have ha := congrArg (fun M : BisectorMatrix => M 0 1) h₂
  have hd := congrArg (fun M : BisectorMatrix => M 1 1) h₁
  simp [Matrix.mul_apply, Fin.sum_univ_two] at ha hb hc hd
  have he : g.val 0 0 = g.val 1 1 := ha.trans hd.symm
  have hdet := g.property
  rw [Matrix.det_fin_two, he, hb, zero_mul, sub_zero, ← sq] at hdet
  rcases sq_eq_one_iff.mp hdet with h' | h'
  · left
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, he, h']
  · right
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hb, hc, he, h']

end Kontorovich.ApollonianLocalGlobal
