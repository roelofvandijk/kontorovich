module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

/-- BK §§5–9. Input g is a rational lower bound on each raw saving divided by 22.
The output uses only rational arithmetic. No rounding of a real witness is needed. -/
def effectiveSaving (g : ℚ) : ℚ :=
  let f := g / 64
  let a := f * g / 6
  let q := g / 240
  q * a ^ 2 / 100 / 10 / 100

theorem effectiveSaving_cast (g : ℚ) :
    (effectiveSaving g : ℝ) =
    ((g:ℝ)/240) * (((g:ℝ)/64) * g / 6)^2 / 100 / 10 / 100 := by
  simp [effectiveSaving]

/-- The factor, modular and denominator exponents used in the shell. -/
theorem effective_factors (δ α x : ℝ) (_hd : 1 < δ) (hd' : δ < 2)
    (hx : 0 < x) (hδ : 22*x ≤ δ-1) (hg : 2*x ≤ α) :
    let f := x / 64
    let a := f*x / 6
    let q := x / 240
    0 < f ∧ f < 1/2 ∧ 0 < a ∧ a ≤ 1/12 ∧ 0 < q ∧ q ≤ 1/100 ∧
    16*f < (1-f)*(α/2) ∧ 3*a < f*(α/2) ∧ 1 + δ*f + q ≤ δ ∧
    120*q ≤ (1-f)*(α/2) := by
  intro f a q
  have hx' : x ≤ 1 := by linarith
  have hf : 0 < f := by unfold f; positivity
  have hfl : f ≤ 1/64 := by unfold f; linarith
  have ht := mul_le_mul_of_nonneg_left hg hf.le
  have hu := mul_le_mul_of_nonneg_left hg (show 0 ≤ 1-f by linarith)
  have hv := mul_le_mul_of_nonneg_right hfl hx.le
  have hw := mul_le_mul_of_nonneg_right hd'.le hf.le
  refine ⟨hf, by linarith, by unfold a; positivity, ?_, by unfold q; positivity,
    ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp [a, q, f] at * <;> linarith [mul_pos (show 0 < x/64 by positivity) hx]

end Kontorovich.ApollonianLocalGlobal
