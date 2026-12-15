module
public import Kontorovich.ApollonianLocalGlobal.BisectorModelTransfer
import all Kontorovich.ApollonianLocalGlobal.BisectorJacobian
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.Analysis.Convex.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The translates of the spherical vector detect every continuous
boundary test. Normalize the parameter-s kernels before passing to the limit. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped Matrix Topology
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

theorem bcr_ray_frob (x : BisectorSphere) (t : ℝ) :
    bkFrobenius (boundaryRaySpin x t) ^ 2 = Real.exp t + Real.exp (-t) := by
  let g := boundaryRaySpin x t
  have he : bkFrobenius g ^ 2 = bisectorFrobeniusSq g := by
    rw [bkFrobenius_sq_eq]; simp [bisectorFrobeniusSq,Complex.normSq_eq_norm_sq]
  have ho : ((0:ℂ),(1:ℝ)) ∈ bkH3 := by change (0:ℝ) < 1; norm_num
  have h₀ : h3Chart (0,1) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [h3Chart,Matrix.one_apply]
  have h := h3Chart_boundaryRayPoint x t
  rw [boundaryRayPoint,h3Chart_action _ ho,h₀] at h
  change (g : BisectorMatrix) * 1 * (g : BisectorMatrix)ᴴ = _ at h
  rw [Matrix.mul_one] at h
  rw [he,bk_rayleigh_frobenius_trace,Matrix.trace_mul_comm,h,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,spinLine_trace,spinLine_trace]
  (simp; dsimp only [Real.exp]; simp)

theorem bcr_ray_normalizer {s : ℝ} (hs : 1 < s) (hs' : s < 2) {t : ℝ} (ht : 0 ≤ t) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ x : BisectorSphere,
      (∫ y : BisectorSphere, Real.exp ((2-s)*t) *
        psKernel s (boundaryRayPoint y t) x.val ∂bkSphereArea) = M := by
  let x₀ := bkNorthPole
  let P (x y : BisectorSphere) := psKernel s (boundaryRayPoint x t) y.val
  have hsym (x y) : P x y = P y x := by
    unfold P
    rw [← orbitalPair_ratio _ (boundaryRayPoint_mem _ _),← orbitalPair_ratio _ (boundaryRayPoint_mem _ _),
      orbitalPair_boundaryRayPoint,orbitalPair_boundaryRayPoint,dist_comm]
  refine ⟨Real.exp ((2-s)*t) * ∫ y, P x₀ y ∂bkSphereArea,?_,?_⟩
  · rw [← bjMass (boundaryRaySpin x₀ t),← integral_const_mul]
    have hi := (bcr_kernel_continuous s (boundaryRaySpin x₀ t)).integrable_of_hasCompactSupport
      (μ := bkSphereArea) (HasCompactSupport.of_compactSpace _)
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => (Real.exp_pos _).le) (hi.const_mul _)
    refine Eventually.of_forall fun y => ?_
    have h : Real.exp (-t) ≤ orbitalPair (boundaryRayPoint x₀ t) (spinLine y) := by
      rw [orbitalPair_boundaryRayPoint]
      nlinarith [mul_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith : -t ≤ t))) (sq_nonneg (dist x₀ y))]
    have h1 : psLogKernel (boundaryRayPoint x₀ t) y.val ≤ t := by
      have hh := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) h (show -(1:ℝ) ≤ 0 by norm_num)
      rw [← Real.exp_mul,show -t * -(1:ℝ) = t by ring] at hh
      have hp := orbitalPair_ratio _ (boundaryRayPoint_mem x₀ t) y 1
      rw [abs_of_pos ((Real.exp_pos _).trans_le h),psKernel,one_mul] at hp
      exact Real.exp_le_exp.mp (hp ▸ hh)
    change Real.exp (2*psLogKernel (boundaryRayPoint x₀ t) y.val) ≤
      Real.exp ((2-s)*t) * Real.exp (s*psLogKernel (boundaryRayPoint x₀ t) y.val)
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_nonneg (sub_nonneg.mpr hs'.le) (sub_nonneg.mpr h1)]
  · intro x
    change (∫ y, Real.exp ((2-s)*t) * P y x ∂bkSphereArea) = _
    simp_rw [hsym _ x]
    rw [integral_const_mul]
    congr 1
    apply Complex.ofReal_injective
    change (psPoissonIntegral s bkSphereArea (spinFoot (boundaryRaySpin x t)) : ℂ) = _
    rw [← bkSphericalCoefficient_eq_poisson hs.ne']
    change _ = (psPoissonIntegral s bkSphereArea (spinFoot (boundaryRaySpin x₀ t)) : ℂ)
    rw [← bkSphericalCoefficient_eq_poisson hs.ne']
    simp only [bkSphericalCoefficient,bcr_ray_frob]

theorem bcr_ray_far {s r ε : ℝ} (hs : 1 < s) (hr : 0 < r) (he : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ x y : BisectorSphere, r ≤ dist x y →
      Real.exp ((2-s)*t) * psKernel s (boundaryRayPoint x t) y.val ≤ ε := by
  have hn : 2-2*s < 0 := by linarith
  have hx := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hn)
  have he' := (hx.mul_const ((r^2/4)^(-s)))
  rw [zero_mul] at he'
  obtain ⟨t,ht,ht'⟩ := ((eventually_ge_atTop (0:ℝ)).and (he'.eventually (gt_mem_nhds he))).exists
  refine ⟨t,ht,fun x y hxy => ?_⟩
  have hd : dist x y ^ 2 / 4 ≤ 1 := by
    nlinarith [bisectorSphere_dist_le_two x y]
  have h : Real.exp t * (r^2/4) ≤ orbitalPair (boundaryRayPoint x t) (spinLine y) := by
    rw [orbitalPair_boundaryRayPoint]
    exact (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_pos t).le).trans
      (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le (by linarith)))
  have hp : 0 < Real.exp t * (r^2/4) := by positivity
  rw [← orbitalPair_ratio _ (boundaryRayPoint_mem _ _),abs_of_pos (hp.trans_le h)]
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp h (by linarith : -s ≤ 0)) (Real.exp_pos _).le).trans ?_
  rw [Real.mul_rpow (Real.exp_pos _).le (by positivity),← Real.exp_mul,← mul_assoc,← Real.exp_add,
    show (2-s)*t + t * -s = t*(2-2*s) by ring]
  exact le_of_lt ht'

theorem bcr_orbit_map_continuous (s t : ℝ) :
    Continuous (fun y => bcrOrbitFunction s (boundaryRaySpin y t)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply Complex.continuous_ofReal.comp
  change Continuous (fun p : BisectorSphere × BisectorSphere =>
    psKernel s (boundaryRayPoint p.1 t) p.2.val)
  simp_rw [← orbitalPair_ratio _ (boundaryRayPoint_mem _ _),orbitalPair_boundaryRayPoint]
  refine Continuous.rpow_const (by fun_prop) fun p => Or.inl (abs_ne_zero.mpr ?_)
  rw [← orbitalPair_boundaryRayPoint,orbitalPair_line _ (boundaryRayPoint_mem _ _)]
  exact (div_pos (ps_q_pos _ (boundaryRayPoint_mem _ _)) (boundaryRayPoint_mem _ _)).ne'

theorem bcr_orbit_approx {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    (F : C(BisectorSphere,ℂ)) {ε : ℝ} (he : 0 < ε) :
    ∃ t a : ℝ, ∀ x : BisectorSphere,
      ‖F x - ∫ y : BisectorSphere, F y * ((a * psKernel s (boundaryRayPoint y t) x.val : ℝ) : ℂ)
        ∂bkSphereArea‖ ≤ ε := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
  let L := 2 * |M| + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨r, hr, hc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous F.continuous) (ε / 2) (by positivity)
  obtain ⟨t, ht₀, ht⟩ := bcr_ray_far hs hr (show 0 < (ε / 2) / L by positivity)
  obtain ⟨N,hN,hiN⟩ := bcr_ray_normalizer hs hs' ht₀
  have hN0 : 0 < N := by linarith
  let a := Real.exp ((2-s)*t) / N
  refine ⟨t,a,fun x => ?_⟩
  let P (y : BisectorSphere) := a * psKernel s (boundaryRayPoint y t) x.val
  have hP : Continuous P := by
    have hh := Complex.continuous_re.comp ((continuous_eval_const x).comp (bcr_orbit_map_continuous s t))
    exact continuous_const.mul (show Continuous (fun y => psKernel s (boundaryRayPoint y t) x.val) from hh)
  have hp (y) : 0 < P y := mul_pos (div_pos (Real.exp_pos _) hN0) (Real.exp_pos _)
  have hI : (∫ y, P y ∂bkSphereArea) = 1 := by
    have h := hiN x
    rw [integral_const_mul] at h
    unfold P a
    rw [integral_const_mul,div_mul_eq_mul_div,h,div_self hN0.ne']
  have hF := F.continuous
  have hPc := Complex.continuous_ofReal.comp hP
  change Continuous (fun y => (P y : ℂ)) at hPc
  have hfar (y) (h : r ≤ dist y x) : P y ≤ (ε / 2) / L := by
    unfold P a
    rw [div_mul_eq_mul_div]
    exact (div_le_self (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hN).trans (ht y x h)
  change ‖F x - ∫ y, F y * (P y : ℂ) ∂bkSphereArea‖ ≤ ε
  clear_value P
  have hi := hP.integrable_of_hasCompactSupport (μ := bkSphereArea) (HasCompactSupport.of_compactSpace _)
  have h1 : (∫ y, F x * (P y : ℂ) ∂bkSphereArea) = F x := by
    rw [integral_const_mul, integral_complex_ofReal, hI, Complex.ofReal_one, mul_one]
  change ‖F x - ∫ y, F y * (P y : ℂ) ∂bkSphereArea‖ ≤ ε
  have hi1 : Integrable (fun y => F x * (P y : ℂ)) bkSphereArea :=
    ((continuous_const (y := F x)).mul hPc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi2 : Integrable (fun y => F y * (P y : ℂ)) bkSphereArea :=
    (hF.mul hPc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← h1, ← integral_sub hi1 hi2]
  apply le_trans (b := ∫ y, ε / 2 * P y + ε / 2 ∂bkSphereArea)
  · apply norm_integral_le_of_norm_le ((hi.const_mul (ε / 2)).add (integrable_const (ε / 2)))
    filter_upwards with y
    rw [← sub_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hp y)]
    by_cases h : dist x y < r
    · have hxy := hc h
      rw [dist_eq_norm] at hxy
      exact (mul_le_mul_of_nonneg_right hxy.le (hp y).le).trans (le_add_of_nonneg_right (by positivity))
    · have hb : ‖F x - F y‖ ≤ L :=
        (norm_sub_le _ _).trans (by unfold L; linarith [hM x (mem_univ _), hM y (mem_univ _), le_abs_self M])
      refine le_trans (mul_le_mul hb (hfar y (by rw [dist_comm]; exact le_of_not_gt h)) (hp y).le hL.le) ?_
      rw [mul_div_cancel₀ _ hL.ne']
      exact le_add_of_nonneg_left (mul_nonneg (by positivity) (hp y).le)
  · rw [integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, hI]
    simp

public theorem bcr_orbit_dense {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    (Submodule.span ℂ (Set.range (bcrOrbitFunction s))).topologicalClosure = ⊤ := by
  let S := Submodule.span ℂ (Set.range (bcrOrbitFunction s))
  refine eq_top_iff.mpr fun F _ => ?_
  change F ∈ closure (S : Set C(BisectorSphere,ℂ))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t,a,ha⟩ := bcr_orbit_approx hs hs' F (half_pos hε)
  let A (y : BisectorSphere) := (F y * (a:ℂ)) • bcrOrbitFunction s (boundaryRaySpin y t)
  have hi : Integrable A bkSphereArea :=
    ((F.continuous.mul continuous_const).smul (bcr_orbit_map_continuous s t)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hmem : (∫ y, A y ∂bkSphereArea) ∈ S.topologicalClosure :=
    (S.topologicalClosure.restrictScalars ℝ).convex.integral_mem
      (Submodule.isClosed_topologicalClosure _)
      (Eventually.of_forall fun y => S.le_topologicalClosure
        (S.smul_mem _ (Submodule.subset_span (mem_range_self (boundaryRaySpin y t))))) hi
  obtain ⟨B,hB,hB'⟩ := Metric.mem_closure_iff.mp
    (show (∫ y, A y ∂bkSphereArea) ∈ closure (S : Set C(BisectorSphere,ℂ)) from hmem)
    (ε/2) (half_pos hε)
  refine ⟨B,hB,lt_of_le_of_lt (dist_triangle F (∫ y, A y ∂bkSphereArea) B) ?_⟩
  have hdist : dist F (∫ y, A y ∂bkSphereArea) ≤ ε/2 := by
    rw [dist_eq_norm]
    refine (ContinuousMap.norm_le _ (half_pos hε).le).mpr fun x => ?_
    rw [ContinuousMap.sub_apply,ContinuousMap.integral_apply hi]
    simpa only [A,ContinuousMap.smul_apply,smul_eq_mul,bcrOrbitFunction,ContinuousMap.coe_mk,
      Complex.ofReal_mul,mul_assoc,boundaryRayPoint,spinFoot] using ha x
  linarith

end Kontorovich.ApollonianLocalGlobal
