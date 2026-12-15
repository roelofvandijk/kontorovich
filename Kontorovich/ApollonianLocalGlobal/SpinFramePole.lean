module

public import Kontorovich.ApollonianLocalGlobal.SpinChamber
public import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Matrix

/-- The parabolic ray whose frame coordinates are `(1, 0, 1, 0)`. -/
def spinFrameParabolicRay (σ : Equiv.Perm (Fin 4)) : RealQuad :=
  ![1, 0, 1, 0] ∘ σ.symm

theorem spinFrameParabolicRay_apply (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    spinFrameParabolicRay σ (σ i) = (![1, 0, 1, 0] : RealQuad) i := by
  simp [spinFrameParabolicRay]

/-- The encoded parabolic ray is a sphere projector scaled by its trace. -/
theorem exists_spin_frame_pole (σ : Equiv.Perm (Fin 4)) :
    ∃ z : BisectorSphere, ∃ t : ℝ, 1 ≤ t ∧ t ≤ 9 ∧
      (t : ℂ) • spinLine z = encodeSpin (spinFrameParabolicRay σ) := by
  let v := spinFrameParabolicRay σ
  have hv (j : Fin 4) : v j ∈ Set.Icc (0 : ℝ) 1 := by
    change (![1, 0, 1, 0] : RealQuad) (σ.symm j) ∈ Set.Icc (0 : ℝ) 1
    generalize σ.symm j = i
    fin_cases i <;> norm_num
  have hsum : realHeight v = 2 := by
    calc
      _ = ∑ i : Fin 4, v i := by simp [realHeight, Fin.sum_univ_succ, add_assoc]
      _ = ∑ i : Fin 4, v (σ i) := (Equiv.sum_comp σ v).symm
      _ = 2 := by norm_num [v, spinFrameParabolicRay, Fin.sum_univ_succ]
  have hsquares : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = 2 := by
    calc
      _ = ∑ i : Fin 4, v i ^ 2 := by simp [Fin.sum_univ_succ, add_assoc]
      _ = ∑ i : Fin 4, v (σ i) ^ 2 := (Equiv.sum_comp σ (fun i => v i ^ 2)).symm
      _ = 2 := by norm_num [v, spinFrameParabolicRay, Fin.sum_univ_succ]
  let a := 4 * (v 1 + v 3)
  let b := -v 0 + v 1 + v 2 + v 3
  let c := 2 * v 3
  let d := v 2 + v 3
  let t := a + d
  have henc : encodeSpin v = !![⟨a, 0⟩, ⟨b, c⟩; ⟨b, -c⟩, ⟨d, 0⟩] := by
    simp [encodeSpin, a, b, c, d, neg_mul]
  have hdet : (encodeSpin v).det = 0 := by
    rw [encodeSpin_det, hsum, hsquares]
    norm_num
  have hprod : a * d = b ^ 2 + c ^ 2 := by
    rw [henc, Matrix.det_fin_two] at hdet
    have hre := congrArg Complex.re hdet
    norm_num [Complex.sub_re, Complex.mul_re] at hre
    nlinarith only [hre]
  have hsum' : v 0 + v 1 + v 2 + v 3 = 2 := hsum
  have ht₁ : 1 ≤ t := by
    dsimp [t, a, d]
    linarith only [hsum', (hv 0).2, (hv 1).1, (hv 3).1]
  have ht₉ : t ≤ 9 := by
    dsimp [t, a, d]
    linarith only [hsum', (hv 0).1, (hv 2).1, (hv 3).2]
  have ht : 0 < t := zero_lt_one.trans_le ht₁
  let w : Fin 3 → ℝ := ![2 * b / t, 2 * c / t, (a - d) / t]
  let e := EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)
  let x := e.symm w
  have hn : ‖x‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change (∑ i : Fin 3, w i ^ 2) = 1
    norm_num [Fin.sum_univ_three, w]
    field_simp [ht.ne']
    dsimp only [t]
    nlinarith only [hprod]
  have hx : dist x 0 = 1 := by
    rw [dist_zero_right]
    nlinarith only [hn, norm_nonneg x]
  let z : BisectorSphere := ⟨x, hx⟩
  have he : e z.val = w := e.apply_symm_apply w
  refine ⟨z, t, ht₁, ht₉, ?_⟩
  have hline : spinLine z =
      !![(1 + (w 2 : ℂ)) / 2, ((w 0 : ℂ) + Complex.I * (w 1 : ℂ)) / 2;
        ((w 0 : ℂ) - Complex.I * (w 1 : ℂ)) / 2, (1 - (w 2 : ℂ)) / 2] := by
    unfold spinLine
    rw [show EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3) z.val = w from he]
  change (t : ℂ) • spinLine z = encodeSpin v
  rw [hline, henc]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [w, Matrix.smul_apply, smul_eq_mul, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.div_re, Complex.div_im] <;> field_simp [ht.ne'] <;> dsimp only [t] <;> ring

end Kontorovich.ApollonianLocalGlobal
