module

public import Kontorovich.ApollonianLocalGlobal.SpinFramePole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

def spinFrameIntegralRay (i j : Fin 4) : Quad :=
  fun k => if k = i ∨ k = j then 1 else 0

/-- A signed product of two reflection spokes is unipotent and fixes the
corresponding rank-one Gaussian matrix under left multiplication. -/
private theorem exists_spin_frame_integral_cusp (i j : Fin 4) (hij : i ≠ j) :
    ∃ g : BKGaussianSL2, g ∈ bkAppendixGroup ∧ g.val ≠ 1 ∧
      (g.val - 1)^2 = 0 ∧ g.val * spinForm (spinFrameIntegralRay i j) =
        spinForm (spinFrameIntegralRay i j) := by
  let spoke (k : Fin 4) : BKGaussianSL2 := Fin.cases 1 bkAppendixGenerator k
  have hspoke (k : Fin 4) : spoke k ∈ bkAppendixGroup := by
    refine Fin.cases (Subgroup.one_mem _) (fun l => ?_) k
    exact Subgroup.subset_closure (Finset.mem_image.mpr
      ⟨(l, false, false), Finset.mem_univ _, rfl⟩)
  have hcenter : (-1 : BKGaussianSL2) ∈ bkAppendixGroup :=
    (spin_group_iff _).mpr ⟨[], Even.zero, fun v => (spinAct_neg _ _).trans (spinAct_one _)⟩
  let k := spoke j * (spoke i)⁻¹
  have hk : k ∈ bkAppendixGroup :=
    bkAppendixGroup.mul_mem (hspoke j) (bkAppendixGroup.inv_mem (hspoke i))
  refine ⟨if i = 0 ∨ j = 0 then k else -k, ?_, ?_⟩
  · split
    · exact hk
    · simpa only [neg_one_mul] using bkAppendixGroup.mul_mem hcenter hk
  · dsimp only [k, spoke]
    fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide +kernel

/-- Nontrivial unipotent element at the frame's parabolic pole. -/
theorem exists_spin_frame_cusp (σ : Equiv.Perm (Fin 4)) :
    ∃ g : BisectorSL2, g ∈ bkAppendixH3Subgroup 1 ∧ g.val ≠ 1 ∧
      (g.val - 1)^2 = 0 ∧ g.val * encodeSpin (spinFrameParabolicRay σ) =
        encodeSpin (spinFrameParabolicRay σ) := by
  have hij : σ 0 ≠ σ 2 := fun h => (by decide : (0 : Fin 4) ≠ 2) (σ.injective h)
  let v := spinFrameIntegralRay (σ 0) (σ 2)
  have hcast : spinFrameParabolicRay σ = fun k => (v k : ℝ) := by
    funext l
    obtain ⟨k, rfl⟩ := σ.surjective l
    rw [spinFrameParabolicRay_apply]
    fin_cases k <;> norm_num [v, spinFrameIntegralRay, σ.injective.eq_iff]
  obtain ⟨g, hg, hne, hnil, hfix⟩ := exists_spin_frame_integral_cusp (σ 0) (σ 2) hij
  let φ : SpinHermitianMatrix →+* BisectorMatrix := GaussianInt.toComplex.mapMatrix
  have hφ : Function.Injective φ := by
    intro X Y h
    apply Matrix.ext
    intro i j
    apply GaussianInt.toComplex_injective
    exact congrArg (fun M : BisectorMatrix => M i j) h
  refine ⟨bkAppendixSpinEmbedding g, ?_, ?_, ?_, ?_⟩
  · rw [spin_level_one]
    exact ⟨g, hg, rfl⟩
  · change φ g.val ≠ 1
    intro h
    exact hne (hφ (by simpa only [map_one] using h))
  · change (φ g.val - 1)^2 = 0
    simpa only [map_pow, map_sub, map_one, map_zero] using congrArg φ hnil
  · rw [hcast, encodeSpin_intCast]
    change φ g.val * φ (spinForm v) = φ (spinForm v)
    rw [← map_mul, hfix]

end Kontorovich.ApollonianLocalGlobal
