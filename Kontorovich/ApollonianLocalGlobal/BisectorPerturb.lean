module

public import Kontorovich.ApollonianLocalGlobal.BisectorCountBump
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import Kontorovich.ApollonianLocalGlobal.SpinVariation
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! BK (4.10). Uniform endpoint and Poisson weight estimates for the smoothing bump. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix Matrix.Norms.Frobenius

private theorem bisector_perturb_raw {ε : ℝ} (hε : 0 ≤ ε) (hε' : ε ≤ 1 / 2)
    {g : BKSpinGroup} (hg : g ∈ spinSmallBall ε) (ξ : BisectorSphere) :
    ‖bisectorHyperbolicAction g (spinLine ξ) - spinLine ξ‖ ≤ 40 * ε := by
  have hI : ‖(1 : BisectorMatrix)‖ ≤ 2 := by
    have h := Matrix.frobenius_nnNorm_one (n := Fin 2) (α := ℂ)
    have h' := congrArg (fun x : NNReal => (x : ℝ)) h
    norm_num [NNReal.coe_sub] at h'
    rw [h']
    exact (Real.sqrt_le_iff).mpr (by norm_num)
  have hg1 := spinSmallBall_frob hε hg
  have hg' : ‖g.val‖ ≤ 3 := by
    linarith [norm_le_norm_sub_add g.val (1 : BisectorMatrix)]
  have hab : ‖g.val‖ + ‖((1 : BKSpinGroup).val)‖ ≤ 5 := by
    change ‖g.val‖ + ‖(1 : BisectorMatrix)‖ ≤ 5
    linarith
  have hd := spin_action_diff g 1 (spinLine ξ)
  have he : bisectorHyperbolicAction (1 : BKSpinGroup) (spinLine ξ) = spinLine ξ := by
    simp [bisectorHyperbolicAction]
  rw [he] at hd
  refine hd.trans ?_
  calc
    _ ≤ (2 * ε) * 4 * 5 := by
      exact mul_le_mul (mul_le_mul hg1 (spinLine_norm_le ξ)
        (norm_nonneg _) (by positivity)) hab (by positivity) (by positivity)
    _ = _ := by ring

private theorem bisector_perturb_trace (A : BisectorMatrix) :
    ‖A.trace‖ ≤ 2 * ‖A‖ := by
  rw [Matrix.trace_fin_two, two_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (Matrix.norm_apply_le_frobenius_norm A 0 0)
    (Matrix.norm_apply_le_frobenius_norm A 1 1))

private theorem bisector_perturb_normalize (P X : BisectorMatrix) (hP : P.trace = 1)
    (hP' : ‖P‖ ≤ 4) (hx : ‖X.trace - 1‖ ≤ 1 / 2) :
    ‖X.trace⁻¹ • X - P‖ ≤ 18 * ‖X - P‖ := by
  let t := X.trace
  have htn : 1 ≤ ‖t‖ + ‖t - 1‖ := by
    simpa [t, norm_sub_rev, add_comm] using (norm_le_norm_sub_add (1 : ℂ) X.trace)
  have htl : 1 / 2 ≤ ‖t‖ := by change ‖t - 1‖ ≤ 1 / 2 at hx; linarith
  have ht0 : t ≠ 0 := by
    intro he
    rw [he, norm_zero] at htl
    norm_num at htl
  have hinv : ‖t⁻¹‖ ≤ 2 := by
    rw [norm_inv, inv_le_comm₀ (lt_of_lt_of_le (by norm_num) htl) (by norm_num)]
    simpa using htl
  have htr : ‖t - 1‖ ≤ 2 * ‖X - P‖ := by
    simpa [t, Matrix.trace_sub, hP] using bisector_perturb_trace (X - P)
  have hi : ‖t⁻¹ - 1‖ ≤ 4 * ‖X - P‖ := by
    have he : t⁻¹ - 1 = t⁻¹ * (1 - t) := by rw [mul_sub, mul_one, inv_mul_cancel₀ ht0]
    rw [he, norm_mul, norm_sub_rev]
    exact (mul_le_mul hinv htr (norm_nonneg _) (by positivity)).trans_eq (by ring)
  change ‖t⁻¹ • X - P‖ ≤ _
  rw [show t⁻¹ • X - P = t⁻¹ • (X - P) + (t⁻¹ - 1) • P by rw [smul_sub, sub_smul, one_smul]; abel]
  calc
    _ ≤ ‖t⁻¹‖ * ‖X - P‖ + ‖t⁻¹ - 1‖ * ‖P‖ := by
      simpa only [norm_smul] using (norm_add_le (t⁻¹ • (X - P)) ((t⁻¹ - 1) • P))
    _ ≤ 2 * ‖X - P‖ + (4 * ‖X - P‖) * 4 :=
      add_le_add (mul_le_mul_of_nonneg_right hinv (norm_nonneg _))
        (mul_le_mul hi hP' (norm_nonneg _) (by positivity))
    _ = _ := by ring

/-- Uniform displacement of boundary points and of the Poisson weight by the small bump. -/
theorem spinSmallBall_boundary_kernel_bounds (s : ℝ) :
    ∃ L > (0 : ℝ), ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo 0 ε₀, ∀ y ∈ spinSmallBall ε,
      ∀ ξ : BisectorSphere, dist (bkBoundaryAction y⁻¹ ξ) ξ ≤ L * ε ∧
        |psKernel s (spinFoot y) ξ.val - 1| ≤ L * ε := by
  have hc : ContDiffOn ℝ 1 (fun t : ℝ => t ^ (-s)) (Set.Icc (1 / 2) (3 / 2)) := by
    intro t ht
    exact (Real.contDiffAt_rpow_const_of_ne (by linarith [ht.1])).contDiffWithinAt
  obtain ⟨K, hK⟩ := hc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  have hK0 : 0 ≤ (K : ℝ) := K.coe_nonneg
  refine ⟨1440 + (K : ℝ) * 80, by positivity, 1 / 160, by norm_num, ?_⟩
  intro ε hε y hy ξ
  let P := spinLine ξ
  let X := bisectorHyperbolicAction y⁻¹ P
  have hP : P.trace = 1 := spinLine_trace ξ
  have hraw : ‖X - P‖ ≤ 40 * ε :=
    bisector_perturb_raw hε.1.le (by linarith [hε.2]) (spinSmallBall_inv hε.1.le hy) ξ
  have htr : ‖X.trace - 1‖ ≤ 80 * ε := by
    rw [← hP, ← Matrix.trace_sub, show 80 * ε = 2 * (40 * ε) by ring]
    exact (bisector_perturb_trace (X - P)).trans (mul_le_mul_of_nonneg_left hraw (by norm_num))
  have hhalf : ‖X.trace - 1‖ ≤ 1 / 2 := htr.trans (by linarith [hε.2])
  have hnorm := (bisector_perturb_normalize P X hP (spinLine_norm_le ξ) hhalf).trans
    (mul_le_mul_of_nonneg_left hraw (show (0 : ℝ) ≤ 18 by norm_num))
  have hline : spinLine (bkBoundaryAction y⁻¹ ξ) = X.trace⁻¹ • X := by
    rw [spinLine_bkBoundaryAction, boundaryProjectorAction]
  have hdist : dist (bkBoundaryAction y⁻¹ ξ) ξ ≤ 1440 * ε := by
    have hs := spinLine_sq_dist (bkBoundaryAction y⁻¹ ξ) ξ
    rw [hline] at hs
    change ‖X.trace⁻¹ • X - P‖ ^ 2 = _ at hs
    have hr : 0 ≤ 1440 * ε := by grind only [= Set.mem_Ioo]
    apply le_of_sq_le_sq _ hr
    have hh := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith
  have hre : |X.trace.re - 1| ≤ ‖X.trace - 1‖ := by
    simpa only [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (X.trace - 1)
  have ht : X.trace.re ∈ Set.Icc (1 / 2 : ℝ) (3 / 2) := by
    have h := abs_le.mp (hre.trans hhalf)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hEq : psKernel s (spinFoot y) ξ.val = X.trace.re ^ (-s) := by
    rw [← orbitalPair_ratio _ (spinFoot_mem y), orbitalPair_eq_trace_inv y ξ]
    change |X.trace.re| ^ (-s) = _
    rw [abs_of_pos (by linarith [ht.1])]
  have hKerr : |psKernel s (spinFoot y) ξ.val - 1| ≤ (K : ℝ) * (80 * ε) := by
    rw [hEq]
    have hL := hK.dist_le_mul X.trace.re ht 1 (by norm_num)
    simp only [Real.dist_eq, Real.one_rpow] at hL
    exact hL.trans (mul_le_mul_of_nonneg_left (hre.trans htr) hK0)
  constructor
  · exact hdist.trans (mul_le_mul_of_nonneg_right (by simp) hε.1.le)
  · refine hKerr.trans ?_
    grind only [= Set.mem_Ioo]

end Kontorovich.ApollonianLocalGlobal
