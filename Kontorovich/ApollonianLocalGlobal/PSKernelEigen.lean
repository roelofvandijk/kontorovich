module

public import Kontorovich.ApollonianLocalGlobal.PSKernel
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Directional derivatives of the Poisson kernel. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ContDiff Topology
open Filter Set

private def psLine (z : BKH3Coordinates) (j : Fin 3) (t : ℝ) : BKH3Coordinates :=
  z + t • bkH3Basis j

private theorem ps_line_deriv (z : BKH3Coordinates) (j : Fin 3) :
    HasDerivAt (psLine z j) (bkH3Basis j) 0 := by
  unfold psLine
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (bkH3Basis j)).const_add z

private theorem ps_coord_line (z : BKH3Coordinates) (i j : Fin 3) :
    HasDerivAt (fun t => psCoord i (psLine z j t)) (if i = j then 1 else 0) 0 := by
  rw [← ps_coord_basis]
  exact (psCoord i).hasFDerivAt.comp_hasDerivAt 0 (ps_line_deriv z j)

private theorem ps_partial_of_line {f : BKH3Coordinates → ℝ} {a : ℝ} {z : BKH3Coordinates}
    {j : Fin 3} (hf : DifferentiableAt ℝ f z) (h : HasDerivAt (fun t => f (psLine z j t)) a 0) :
    bkH3Partial j f z = a := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (psLine z j 0) := by
    simpa [psLine] using hf.hasFDerivAt
  exact ((hf'.comp_hasDerivAt 0 (ps_line_deriv z j)).deriv.symm.trans h.deriv)

private theorem ps_q_line (v : PSBoundaryVector) (z : BKH3Coordinates) (j : Fin 3) :
    HasDerivAt (fun t => psQ (psLine z j t) v) (psDq v j z) 0 := by
  have hd := ps_coord_line z 0 j
  have he := ps_coord_line z 1 j
  have ht := ps_coord_line z 2 j
  simp only [ps_coord_height] at ht
  have h := ((((hd.pow 2).add (he.pow 2)).add (ht.pow 2)).const_mul ((1 - v 2) / 2)
    |>.sub (hd.const_mul (v 0)) |>.sub (he.const_mul (v 1))).add_const ((1 + v 2) / 2)
  convert h using 1
  · funext t
    simp only [psQ, Pi.pow_apply, Pi.add_apply, Pi.sub_apply]
  · fin_cases j <;> norm_num [psDq, psLine, ps_coord_height] <;> ring_nf <;> rfl

private def psLogD (v : PSBoundaryVector) (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  (if j = 2 then 1 else 0) / z.2 - psDq v j z / psQ z v

private def psLogDD (v : PSBoundaryVector) (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  -((if j = 2 then 1 else 0) / z.2)^2 - (1 - v 2) / psQ z v + (psDq v j z / psQ z v)^2

private theorem ps_log_line (v : BisectorSphere) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (j : Fin 3) :
    HasDerivAt (fun t => psLogKernel (psLine z j t) v.val) (psLogD v.val j z) 0 := by
  have ht : 0 < z.2 := hz
  have h := ps_coord_line z 2 j
  simp only [ps_coord_height, eq_comm (a := (2 : Fin 3))] at h
  have h₁ : (psLine z j 0).2 ≠ 0 := by simpa [psLine] using ht.ne'
  have h₂ : psQ (psLine z j 0) v.val ≠ 0 := by simpa [psLine] using (ps_q_pos v hz).ne'
  convert (h.log h₁).sub ((ps_q_line v.val z j).log h₂) using 1
  · funext t
    simp only [psLogKernel, Pi.sub_apply]
  · simp [psLogD, psLine]

private theorem ps_logD_line (v : BisectorSphere) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (j : Fin 3) :
    HasDerivAt (fun t => psLogD v.val j (psLine z j t)) (psLogDD v.val j z) 0 := by
  have ht : 0 < z.2 := hz
  have hq := ps_q_pos v hz
  have h := ps_coord_line z 2 j
  simp only [ps_coord_height, eq_comm (a := (2 : Fin 3))] at h
  have h₁ : (psLine z j 0).2 ≠ 0 := by simpa [psLine] using ht.ne'
  have h₂ : psQ (psLine z j 0) v.val ≠ 0 := by simpa [psLine] using hq.ne'
  have hd := ((ps_coord_line z j j).const_mul (1 - v.val 2)).sub_const
    (if j = 2 then 0 else v.val j)
  have he := ((hasDerivAt_const (0 : ℝ) (if j = 2 then (1 : ℝ) else 0)).div h h₁).sub
    (hd.div (ps_q_line v.val z j) h₂)
  convert he using 1
  · funext t
    simp only [psLogD, psDq, Pi.sub_apply, Pi.div_apply]
  · simp only [psLine, zero_smul, add_zero, psDq, psLogDD, ite_true, mul_one]
    field_simp [ht.ne', hq.ne']
    ring

private def psKernelD (δ : ℝ) (v : PSBoundaryVector) (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  δ * psLogD v j z * psKernel δ z v

private theorem ps_kernelD_smooth (δ : ℝ) (j : Fin 3) :
    ContDiffOn ℝ ∞
      (fun p : BKH3Coordinates × PSBoundaryVector => psKernelD δ p.2 j p.1) psKernelDomain := by
  have ht : ContDiff ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have hv (i : Fin 3) : ContDiff ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => p.2 i) :=
    (EuclideanSpace.proj i : PSBoundaryVector →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hx : ContDiff ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => psCoord j p.1) :=
    (psCoord j).contDiff.comp contDiff_fst
  have hdq : ContDiff ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => psDq p.2 j p.1) := by
    unfold psDq
    split <;> fun_prop
  have hD : ContDiffOn ℝ ∞ (fun p : BKH3Coordinates × PSBoundaryVector => psLogD p.2 j p.1)
      psKernelDomain := by
    unfold psLogD
    exact (contDiffOn_const.div ht.contDiffOn fun p (hp : p ∈ psKernelDomain) => hp.1.ne').sub
      (hdq.contDiffOn.div ps_q_smooth.contDiffOn fun p (hp : p ∈ psKernelDomain) => hp.2.ne')
  exact (contDiffOn_const.mul hD).mul (ps_kernel_smooth δ)

private theorem ps_kernel_line (δ : ℝ) (v : BisectorSphere) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (j : Fin 3) :
    HasDerivAt (fun t => psKernel δ (psLine z j t) v.val) (psKernelD δ v.val j z) 0 := by
  have h := ((ps_log_line v hz j).const_mul δ).exp
  convert h using 1
  · simp only [psKernel, psLine]
  · simp only [psKernelD, psKernel, psLine, zero_smul, add_zero]
    ring

private theorem ps_kernel_partial (δ : ℝ) (v : BisectorSphere) {z : BKH3Coordinates} (hz : z ∈ bkH3)
    (j : Fin 3) :
    bkH3Partial j (fun w => psKernel δ w v.val) z = psKernelD δ v.val j z := by
  have hsm : ContDiffOn ℝ ∞ (fun w : BKH3Coordinates => psKernel δ w v.val) bkH3 :=
    (ps_kernel_smooth δ).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun w (hw : w ∈ bkH3) => ⟨hw, ps_q_pos v hw⟩)
  have hd : DifferentiableAt ℝ (fun w => psKernel δ w v.val) z :=
    (hsm.contDiffAt (ps_open_h3.mem_nhds hz)).differentiableAt (by simp)
  exact ps_partial_of_line hd (ps_kernel_line δ v hz j)

private theorem ps_kernel_partial_two (δ : ℝ) (v : BisectorSphere) {z : BKH3Coordinates}
    (hz : z ∈ bkH3) (j : Fin 3) :
    bkH3Partial j (bkH3Partial j (fun w => psKernel δ w v.val)) z =
      δ * psKernel δ z v.val * (psLogDD v.val j z + δ * (psLogD v.val j z)^2) := by
  have he : bkH3Partial j (fun w => psKernel δ w v.val) =ᶠ[𝓝 z] psKernelD δ v.val j := by
    filter_upwards [ps_open_h3.mem_nhds hz] with w hw
    exact ps_kernel_partial δ v hw j
  change fderiv ℝ (bkH3Partial j (fun w => psKernel δ w v.val)) z (bkH3Basis j) = _
  rw [he.fderiv_eq]
  have hsm : ContDiffOn ℝ ∞ (psKernelD δ v.val j) bkH3 :=
    (ps_kernelD_smooth δ j).comp (contDiffOn_id.prodMk contDiffOn_const)
      (fun w (hw : w ∈ bkH3) => ⟨hw, ps_q_pos v hw⟩)
  have hd := (hsm.contDiffAt (ps_open_h3.mem_nhds hz)).differentiableAt (by simp)
  have hline := ((ps_logD_line v hz j).const_mul δ).mul (ps_kernel_line δ v hz j)
  apply ps_partial_of_line hd
  convert hline using 1
  · funext t
    simp only [psKernelD, Pi.mul_apply]
  · simp only [psLine, zero_smul, add_zero, psKernelD]
    ring

theorem ps_kernel_laplace (δ : ℝ) (v : BisectorSphere) {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Laplace (fun w => psKernel δ w v.val) z = δ * (2 - δ) * psKernel δ z v.val := by
  have ht : 0 < z.2 := hz
  have hq := ps_q_pos v hz
  have h2 : psDq v.val 2 z = (1 - v.val 2) * z.2 := by norm_num [psDq, ps_coord_height]
  have hg := ps_q_gradient_norm v z
  rw [h2] at hg
  set y := z.2
  set a := 1 - v.val 2
  set q := psQ z v.val
  set r := psDq v.val 0 z
  set s := psDq v.val 1 z
  rw [bkH3Laplace, Fin.sum_univ_three, ps_kernel_partial_two δ v hz,
    ps_kernel_partial_two δ v hz, ps_kernel_partial_two δ v hz, ps_kernel_partial δ v hz]
  have hsum : (r / q)^2 + (s / q)^2 + (a * y / q)^2 = 2 * a / q := by
    field_simp [hq.ne']
    linarith
  have hl₀ : psLogD v.val 0 z = -(r / q) := by norm_num [psLogD, r, q]
  have hl₁ : psLogD v.val 1 z = -(s / q) := by norm_num [psLogD, s, q]
  have hl₂ : psLogD v.val 2 z = 1 / y - a * y / q := by
    norm_num [psLogD, h2, y, q]
  have hd₀ : psLogDD v.val 0 z = -a/q + (r/q)^2 := by
    norm_num [psLogDD, a, r, q]
    ring
  have hd₁ : psLogDD v.val 1 z = -a/q + (s/q)^2 := by
    norm_num [psLogDD, a, s, q]
    ring
  have hd₂ : psLogDD v.val 2 z = -(1/y)^2 - a/q + (a*y/q)^2 := by
    norm_num [psLogDD, h2, a, y, q]
  simp only [psKernelD, hl₀, hl₁, hl₂, hd₀, hd₁, hd₂]
  set k := psKernel δ z v.val
  calc
    _ = -y^2 * (δ * k * (-3*a/q + (δ-1)*(1/y)^2 - 2*δ*(1/y)*(a*y/q) +
          (1+δ)*((r/q)^2+(s/q)^2+(a*y/q)^2))) + y*(δ*(1/y-a*y/q)*k) := by ring
    _ = _ := by
      rw [hsum]
      field_simp [ht.ne', hq.ne']
      ring

end Kontorovich.ApollonianLocalGlobal
