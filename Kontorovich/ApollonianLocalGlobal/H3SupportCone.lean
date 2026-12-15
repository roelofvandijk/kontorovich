module

public import Kontorovich.ApollonianLocalGlobal.H3NorthStrip
public import Kontorovich.ApollonianLocalGlobal.SpinChamber
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.OrbitalPair
import Kontorovich.ApollonianLocalGlobal.PSDivergence
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Mathlib.Topology.Ultrafilter
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! BK (4.3) and Appendix A. In the spin chart the angular limit set
lies in the nonnegative Descartes cone of the reflection orbit. -/
noncomputable section
public section
open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology

namespace Kontorovich.ApollonianLocalGlobal

theorem h3_spinLine_encode_decode (v : BisectorSphere) :
    encodeSpin (decodeSpin (spinLine v)) = spinLine v := by
  apply encodeSpin_decodeSpin
  rw [← bisectorEulerSection_projector v]
  have h : (!![1, 0; 0, 0] : BisectorMatrix)ᴴ = !![1, 0; 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    h, Matrix.mul_assoc]

private theorem h3_direction_nonneg (A : BisectorCartan) (g : bkAppendixH3Subgroup 1)
    (i : Fin 4) : 0 ≤ decodeSpin (orbitalDirection A g.val) i := by
  have hc : ∀ i, 0 ≤ decodeSpin (bisectorHyperbolicAction g.val 1) i := by
    obtain ⟨g,hg⟩ := g
    rw [spin_level_one] at hg
    obtain ⟨k,hk,rfl⟩ := hg
    let a : bkAppendixGroup := ⟨k,hk⟩
    rw [decodeSpin_action a _ (by simp)]
    apply h3_reflection_cone
    · intro i
      fin_cases i <;> norm_num [decodeSpin, Matrix.one_apply]
    · intro i
      fin_cases i <;> norm_num [realFace, realHeight, decodeSpin, Matrix.one_apply]
  have hs (c : ℝ) (X : BisectorMatrix) :
      decodeSpin ((c : ℂ) • X) i = c * decodeSpin X i := by
    fin_cases i <;>
      simp [decodeSpin, Matrix.smul_apply, smul_eq_mul, Complex.mul_re,
        Complex.mul_im] <;> ring
  rw [orbitalDirection, hs]
  exact mul_nonneg (Real.exp_pos _).le (hc i)

private theorem h3_limit_nonneg (A : BisectorCartan) (v : BisectorSphere)
    (hv : v ∈ boundaryAngularLimitSet (bkAppendixH3Subgroup 1) A) :
    ∀ i, 0 ≤ decodeSpin (spinLine v) i := by
  let G := bkAppendixH3Subgroup 1
  change MapClusterPt v (cofinite : Filter G) (fun g : G => A.left g.val) at hv
  obtain ⟨U,hU,h⟩ := mapClusterPt_iff_ultrafilter.mp hv
  let L := (U : Filter G)
  have ht := (orbitalDirection_limit G A (spin_height_finite 1)).mono_left hU
  have hc := (boundary_spinLine_continuous.tendsto v).comp h
  have H : Tendsto (fun g : G => orbitalDirection A g.val) L (𝓝 (spinLine v)) := by
    simpa only [Function.comp_def, sub_add_cancel, zero_add] using ht.add hc
  intro i
  have hf : Continuous (fun X : BisectorMatrix => decodeSpin X i) := by
    fin_cases i <;> simp only [decodeSpin] <;> fun_prop
  exact ge_of_tendsto ((hf.tendsto (spinLine v)).comp H)
    (Eventually.of_forall fun g => h3_direction_nonneg A g i)

private theorem h3_spinLine_cone (v : BisectorSphere)
    (hv : ∀ i, 0 ≤ decodeSpin (spinLine v) i) :
    let x := decodeSpin (spinLine v)
    (∀ i, 0 ≤ x i) ∧ (0 < realHeight x) ∧
      2 * (∑ i, x i ^ 2) = realHeight x ^ 2 ∧ (1/10 ≤ realHeight x) := by
  dsimp only
  let x := decodeSpin (spinLine v)
  have henc : encodeSpin x = spinLine v := h3_spinLine_encode_decode v
  have hdet : (spinLine v).det = 0 := by
    rw [← bisectorEulerSection_projector v, Matrix.det_mul, Matrix.det_mul]
    have h : (!![1, 0; 0, 0] : BisectorMatrix).det = 0 := by
      norm_num [Matrix.det_fin_two]
    simp [h]
  have hquad : 2 * (∑ i, x i ^ 2) = realHeight x ^ 2 := by
    rw [← henc, encodeSpin_det] at hdet
    have h := congrArg Complex.re hdet
    simp only [Complex.ofReal_re, Complex.zero_re] at h
    rw [Fin.sum_univ_four]
    linarith only [h]
  have htrace : (encodeSpin x 0 0).re + (encodeSpin x 1 1).re = 1 := by
    rw [henc]
    simp [spinLine]
    ring
  have hheight : 1/10 ≤ realHeight x := by
    norm_num [encodeSpin] at htrace
    unfold realHeight
    linarith only [htrace, hv 0, hv 1, hv 2, hv 3]
  exact ⟨hv, by linarith only [hheight], hquad, hheight⟩

theorem h3_support_cone (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 0 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    ∀ᵐ v ∂ν, let x := decodeSpin (spinLine v)
      (∀ i, 0 ≤ x i) ∧ (0 < realHeight x) ∧
        2 * (∑ i, x i ^ 2) = realHeight x ^ 2 ∧ (1/10 ≤ realHeight x) := by
  have hdiv := ps_divergence_of_cap _ A hd hp hμ hk hcap
  subst δ
  let G := bkAppendixH3Subgroup 1
  let d := bisectorCriticalExponent G A
  let _ := boundary_orbit_countable G A (spin_height_finite 1)
  let μ : ProbabilityMeasure BisectorSphere := ⟨ν, inferInstance⟩
  have ht := (boundary_angular_tendsto_iff G A hp μ (𝓝[>] d) le_rfl).mpr hμ
  have hs : ν.support ⊆ boundaryAngularLimitSet G A :=
    boundary_mapClusterPt_supported G A (spin_height_finite 1) hp hdiv μ ht.mapClusterPt
  filter_upwards [Measure.support_mem_ae] with v hv
  exact h3_spinLine_cone v (h3_limit_nonneg A v (hs hv))

end Kontorovich.ApollonianLocalGlobal
