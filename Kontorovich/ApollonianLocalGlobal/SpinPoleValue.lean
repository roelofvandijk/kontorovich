module

public import Kontorovich.ApollonianLocalGlobal.SpinSeedPole
public import Kontorovich.ApollonianLocalGlobal.SpinFramePole
public import Kontorovich.ApollonianLocalGlobal.SpinDoubleApprox
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem spin_double_pole (s : Seed) (σ : Equiv.Perm (Fin 4)) :
    ∃ (z y : BisectorSphere) (C : ℝ),
      (∃ t : ℝ, 1 ≤ t ∧ t ≤ 9 ∧ (t : ℂ) • spinLine z = encodeSpin (spinFrameParabolicRay σ)) ∧
      (y = spinNorth ∨ y = spinSouth) ∧ 1 / 9 ≤ C ∧
      ∀ i : Fin 4, spinDoubleQuad s z spinNorth spinNorth y (σ i) = C * (![1, 0, 1, 0] : RealQuad) i := by
  obtain ⟨z, t, ht₁, ht₉, hz⟩ := exists_spin_frame_pole σ
  obtain ⟨y, c, hy, hc, htrace⟩ := exists_spin_seed_pole s
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  refine ⟨z, y, c / t, ⟨t, ht₁, ht₉, hz⟩, hy, ?_, ?_⟩
  · apply (le_div_iff₀ ht).2
    linarith
  · have hpole : (spinPole * ((c : ℂ) • spinPole)).trace = (c : ℂ) := by
      simp [Matrix.trace_fin_two, spinPole, smul_eq_mul]
    have hline : (c : ℂ) • spinLine z = (↑(c / t) : ℂ) • encodeSpin (spinFrameParabolicRay σ) := by
      rw [← hz, smul_smul, ← Complex.ofReal_mul, div_mul_cancel₀ _ ht.ne']
    have hdecode (r : ℝ) (X : BisectorMatrix) (j : Fin 4) :
        decodeSpin ((r : ℂ) • X) j = r * decodeSpin X j := by
      fin_cases j <;> simp [decodeSpin, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.mul_im] <;> ring
    intro i
    simp only [spinDoubleQuad, spinLeading, spinLine_spinNorth, htrace]
    rw [hpole, hline, hdecode, decodeSpin_encodeSpin, spinFrameParabolicRay_apply]

end Kontorovich.ApollonianLocalGlobal
