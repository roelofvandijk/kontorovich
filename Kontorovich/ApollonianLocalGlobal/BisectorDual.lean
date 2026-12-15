module
public import Kontorovich.ApollonianLocalGlobal.BisectorConcentration
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.Tactic
/-! Identify the limiting angular functional without a pointwise assumption at the pole. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)


theorem bcr_dual_dom {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    let D := fun (t : ℝ) (x : BisectorSphere) =>
      Real.exp ((2-s)*t) * psKernel (2-s) (spinFoot (bkCartanRay t)⁻¹) x.val
    ∃ H : BisectorSphere → ℝ, Integrable H bkSphereArea ∧
      ∀ᵐ x ∂bkSphereArea, ∀ t : ℝ, D t x ≤ H x := by
  intro D
  have hc (r : ℝ) : Continuous (D r) := continuous_const.mul (bcr_kernel_continuous _ _)
  have hn (r : ℝ) (x : BisectorSphere) : 0 ≤ D r x :=
    mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
  let F (n : ℕ) (x : BisectorSphere) := ENNReal.ofReal (D (n+1) x)
  have hm (n : ℕ) : Measurable (F n) := (hc _).measurable.ennreal_ofReal
  have hmo : Monotone F := fun n m h x =>
    ENNReal.ofReal_le_ofReal (bcr_dual_mono hs' (by exact_mod_cast Nat.add_le_add_right h 1) x)
  let H := fun x => ⨆ n, F n x
  have hh : Measurable H := Measurable.iSup hm
  have hi : (∫⁻ x, H x ∂bkSphereArea) < ⊤ := by
    unfold H
    rw [lintegral_iSup hm hmo]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (show ENNReal.ofReal ((s-1)⁻¹) < ⊤ from ENNReal.ofReal_lt_top)
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal
      ((hc _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (Eventually.of_forall (hn _))]
    exact ENNReal.ofReal_le_ofReal (sub_nonneg.mp (bcr_dual_mass hs hs' (t := (n:ℝ)+1) (by simp)).1)
  refine ⟨fun x => (H x).toReal,integrable_toReal_of_lintegral_ne_top hh.aemeasurable hi.ne,?_⟩
  filter_upwards [ae_lt_top hh hi.ne] with x hx
  intro t
  obtain ⟨n,hn'⟩ := exists_nat_gt t
  have hle : ENNReal.ofReal (D t x) ≤ H x :=
    le_trans (ENNReal.ofReal_le_ofReal (bcr_dual_mono hs' (show t ≤ (n:ℝ)+1 by linarith) x))
      (le_iSup (fun m => F m x) n)
  simpa only [ENNReal.toReal_ofReal (hn t x)] using ENNReal.toReal_mono hx.ne hle

theorem bcr_dual_point {s M : ℝ} (hs : s < 2) (x : BisectorSphere)
    (hb : ∀ t : ℝ, Real.exp ((2-s)*t) * psKernel (2-s) (spinFoot (bkCartanRay t)⁻¹) x.val ≤ M) :
    Tendsto (fun t : ℝ => Real.exp ((2-s)*t) * psKernel (2-s) (spinFoot (bkCartanRay t)⁻¹) x.val)
      atTop (𝓝 ((1 - dist bkNorthPole x ^ 2 / 4) ^ (-(2-s)))) := by
  let d := dist bkNorthPole x ^ 2 / 4
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    unfold d
    nlinarith [bisectorSphere_dist_le_two bkNorthPole x,dist_nonneg (x := bkNorthPole) (y := x)]
  have he (r : ℝ) : (bkCartanRay r)⁻¹ = bkCartanRay (-r) := by
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    change ((bkCartanRay r)⁻¹ : BKSpinGroup).val i j = _
    rw [Matrix.SpecialLinearGroup.coe_inv,Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [bkCartanRay,bisectorCartanDiagonal]
  let D := fun r : ℝ => Real.exp (-2*r)*d + (1-d)
  have hp (r) : 0 < D r := by
    rcases hd.eq_or_lt with h|h
    · simp [D,← h]
    exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos _) h) (by linarith)
  have hx (r : ℝ) : Real.exp ((2-s)*r) * psKernel (2-s) (spinFoot (bkCartanRay r)⁻¹) x.val =
      D r ^ (-(2-s)) := by
    rw [he,psKernel_bkCartanRay,neg_neg]
    change Real.exp ((2-s)*r) * (Real.exp (-r)*d + Real.exp r * (1-d)) ^ (-(2-s)) = _
    rw [show Real.exp (-r)*d + Real.exp r * (1-d) = Real.exp r * D r by
      unfold D; rw [mul_add,← mul_assoc,← Real.exp_add,show r + -2*r = -r by ring],
      Real.mul_rpow (Real.exp_pos _).le (hp _).le,← Real.exp_mul,← mul_assoc,← Real.exp_add]
    rw [show (2-s)*r + r * -(2-s) = 0 by ring,Real.exp_zero,one_mul]
  have ht : Tendsto D atTop (𝓝 (1-d)) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (show (-2:ℝ) < 0 by norm_num))
    simpa [Function.comp_def,D,mul_comm] using ((h.mul_const d).add_const (1-d))
  have hd0 : 1-d ≠ 0 := by
    intro hz
    rw [hz] at ht
    have hh := (ht.rpow_const (Or.inr (show 0 ≤ 2-s by linarith))).mul_const M
    rw [Real.zero_rpow (by linarith : 2-s ≠ 0),zero_mul] at hh
    have : (1:ℝ) ≤ 0 := by
      apply ge_of_tendsto hh
      refine Eventually.of_forall fun r => ?_
      have h := hb r
      rw [hx,Real.rpow_neg (hp r).le] at h
      rw [mul_comm]
      exact (inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos (hp r) _)).mp h
    norm_num at this
  simp_rw [hx]
  exact ht.rpow_const (Or.inl hd0)

theorem bcr_dual_riesz_limit {s B : ℝ} (hs : 1 < s) (hs' : s < 2)
    (G : BisectorSphere → ℂ) (hg : Continuous G) (hb : ∀ x, ‖G x‖ ≤ B) :
    Tendsto (fun r : ℝ => ∫ x : BisectorSphere, G x *
      ((Real.exp ((2-s)*r) * psKernel (2-s) (spinFoot (bkCartanRay r)⁻¹) x.val : ℝ) : ℂ)
        ∂bkSphereArea) atTop (𝓝 (∫ x : BisectorSphere, G x * (((1 - dist bkNorthPole x ^ 2 / 4) ^ (-(2-s)) : ℝ) : ℂ) ∂bkSphereArea)) := by
  obtain ⟨H,hi,hh⟩ := bcr_dual_dom hs hs'
  refine tendsto_integral_filter_of_dominated_convergence (fun x => B * H x) ?_ ?_ (hi.const_mul B) ?_
  · exact Eventually.of_forall fun r =>
      (hg.mul (Complex.continuous_ofReal.comp
        (continuous_const.mul (bcr_kernel_continuous (2-s) (bkCartanRay r)⁻¹)))).aestronglyMeasurable
  · refine Eventually.of_forall fun r => ?_
    filter_upwards [hh] with x hx
    have hn : 0 ≤ Real.exp ((2-s)*r) * psKernel (2-s) (spinFoot (bkCartanRay r)⁻¹) x.val :=
      mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
    exact mul_le_mul (hb x) (hx r) hn ((norm_nonneg _).trans (hb x))
  · filter_upwards [hh] with x hx
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp
      (bcr_dual_point hs' x hx)).const_mul (G x)

theorem bcr_model_main_term {s q L B : ℝ} (hq : 0 < q) (hs : 1 < s-q) (hs' : s < 2)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (G : BisectorSphere → ℂ) (hg : Continuous G)
    (hb : ∀ x, ‖G x‖ ≤ B) :
    ∀ F : BisectorSphere → ℂ, Continuous F →
      (∀ x, ‖F x - F bkNorthPole‖ ≤ L * (dist bkNorthPole x ^ 2 / 4) ^ q) →
      ∀ t : ℝ, 1 ≤ t →
      let a := bkCartanRay t
      ‖(Real.exp ((2-s)*t) : ℂ) *
        (∫ x : BisectorSphere, F x * (G (bkBoundaryAction a⁻¹ x) *
          (psKernel s (spinFoot a) x.val : ℂ)) ∂bkSphereArea) - F bkNorthPole * (∫ x : BisectorSphere, G x * (((1 - dist bkNorthPole x ^ 2 / 4) ^ (-(2-s)) : ℝ) : ℂ) ∂bkSphereArea)‖ ≤
        (L * B * (s-q-1)⁻¹ + ‖F bkNorthPole‖ * B * (2 * (s-1)⁻¹)) * Real.exp (-2*q*t) := by
  have hs₁ : 1 < s := by linarith
  obtain ⟨z,hlim,hz⟩ := bcr_dual_limit hs₁ hs' hB G hg hb
  have heq := tendsto_nhds_unique hlim (bcr_dual_riesz_limit hs₁ hs' G hg hb)
  rw [← heq]
  intro F hf hl t ht a
  let H := ∫ y : BisectorSphere, G y * (psKernel (2-s) (spinFoot a⁻¹) y.val : ℂ) ∂bkSphereArea
  let D := Real.exp ((2-s)*t)
  have h := hz t ht
  have hi : (∫ x : BisectorSphere, G x * ((D * psKernel (2-s) (spinFoot a⁻¹) x.val : ℝ):ℂ)
      ∂bkSphereArea) = (D:ℂ) * H := by
    unfold H
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [Complex.ofReal_mul]; ring)
  dsimp only at h
  rw [hi] at h
  have h₁ := bcr_ray_localization hq hs hs' ht hL hB F G hf hg hl hb
  have he : Real.exp (-2*(s-1)*t) ≤ Real.exp (-2*q*t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  have h₂ := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he
    (by have := sub_pos.mpr hs₁; positivity)) hB)
  rw [← dist_eq_norm]
  refine (dist_triangle _ (F bkNorthPole * ((D:ℂ) * H)) _).trans ?_
  rw [dist_eq_norm,dist_eq_norm]
  have hleft (I : ℂ) : ‖(D:ℂ)*I - F bkNorthPole*((D:ℂ)*H)‖ =
      D * ‖I - F bkNorthPole * H‖ := by
    rw [mul_left_comm (F bkNorthPole) (D:ℂ),← mul_sub,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [hleft,← mul_sub,norm_mul]
  exact (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (norm_nonneg _))).trans_eq (by ring)


end Kontorovich.ApollonianLocalGlobal
