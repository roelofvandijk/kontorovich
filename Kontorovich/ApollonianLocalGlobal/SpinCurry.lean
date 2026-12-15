module
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue

/-! Smooth dependence on the translating matrix, uniformly over a
compact patch. The supremum norm controls passage to quotient L². -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Topology ContDiff
variable {K E F : Type} [TopologicalSpace K] [CompactSpace K]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem spin_curry_linear :
    ∃ L : C(K,E →L[ℝ] F) →L[ℝ] E →L[ℝ] C(K,F), ∀ A v k, L A v k = A k v := by
  let T (A : C(K,E →L[ℝ] F)) : E →ₗ[ℝ] C(K,F) := {
    toFun := fun v => ⟨fun k => A k v, A.continuous.clm_apply continuous_const⟩
    map_add' := by intro x y; ext k; simp
    map_smul' := by intro c x; ext k; simp }
  have hb (A : C(K,E →L[ℝ] F)) (v : E) : ‖T A v‖ ≤ ‖A‖*‖v‖ := by
    apply (ContinuousMap.norm_le _ (by positivity)).mpr
    intro k
    exact (A k).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm k) (norm_nonneg _))
  let L : C(K,E →L[ℝ] F) →ₗ[ℝ] E →L[ℝ] C(K,F) := {
    toFun := fun A => (T A).mkContinuous _ (hb A)
    map_add' := by intro A B; ext x k; rfl
    map_smul' := by intro c A; ext x k; rfl }
  have hl (A) : ‖L A‖ ≤ 1*‖A‖ := by
    rw [one_mul]
    exact (L A).opNorm_le_bound (norm_nonneg A) (hb A)
  refine ⟨LinearMap.mkContinuous (E := C(K,E →L[ℝ] F)) (F := E →L[ℝ] C(K,F)) (σ := RingHom.id ℝ) L 1 hl,?_⟩
  intros; rfl

private theorem spin_curry_hasFDerivAt (f : E → C(K,F)) (D : E → C(K,E →L[ℝ] F))
    (hD : Continuous D) (hf : ∀ x k, HasFDerivAt (fun y => f y k) (D x k) x) (x : E) :
    HasFDerivAt f (spin_curry_linear.choose (D x)) x := by
  rw [hasFDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := (Metric.continuousAt_iff (f := D)).mp (hD.continuousAt (x := x)) ε hε
  filter_upwards [Metric.ball_mem_nhds x hδ] with y hy
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro k
  simp only [ContinuousMap.sub_apply,spin_curry_linear.choose_spec]
  refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f' := fun t => D t k) (fun t _ => (hf t k).hasFDerivWithinAt) ?_
    (convex_ball x δ) (Metric.mem_ball_self hδ) hy
  intro t ht
  exact ((D t - D x).norm_coe_le_norm k).trans (by rw [← dist_eq_norm]; exact (hd ht).le)

theorem spin_curry_smooth {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (p : K → A) (hp : Continuous p) (φ : E × A → F) (hφ : ContDiff ℝ ∞ φ)
    (f : E → C(K,F)) (he : ∀ x k, f x k = φ (x,p k)) :
    ContDiff ℝ ∞ f := by
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    rw [Nat.cast_zero,contDiff_zero]
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hh : Function.uncurry (fun x k => f x k) = fun z : E × K => φ (z.1,p z.2) :=
      funext fun _ => he _ _
    rw [hh]
    exact hφ.continuous.comp (continuous_fst.prodMk (hp.comp continuous_snd))
  | succ n ih =>
    let J := ContinuousLinearMap.inl ℝ E A
    let ψ (z : E × A) := (fderiv ℝ φ z).comp J
    have hψ : ContDiff ℝ ∞ ψ := (contDiff_infty_iff_fderiv.mp hφ).2.clm_comp contDiff_const
    let D (x : E) : C(K,E →L[ℝ] F) :=
      ⟨fun k => ψ (x,p k),hψ.continuous.comp (continuous_const.prodMk hp)⟩
    have hd := ih ψ hψ D (fun _ _ => rfl)
    rw [Nat.cast_succ,contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => spin_curry_linear.choose (D x),?_,?_⟩
    · exact spin_curry_linear.choose.contDiff.comp hd
    intro x
    apply spin_curry_hasFDerivAt f D hd.continuous
    intro y k
    simp only [he]
    have hj : HasFDerivAt (fun z : E => (z,p k)) J y := by
      exact (hasFDerivAt_id y).prodMk (hasFDerivAt_const (p k) y)
    exact ((hφ.differentiable (by simp)) (y,p k)).hasFDerivAt.comp y hj

end Kontorovich.ApollonianLocalGlobal
