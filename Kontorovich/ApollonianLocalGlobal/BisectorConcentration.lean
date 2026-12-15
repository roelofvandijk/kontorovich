module

public import Kontorovich.ApollonianLocalGlobal.BisectorGround
public import Kontorovich.ApollonianLocalGlobal.BisectorJacobian
public import Kontorovich.ApollonianLocalGlobal.MixingRepSpherical
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.Tactic

/-! Quantitative concentration of the complementary-series kernel
along the positive diagonal. The squared Frobenius norm is 2 cosh t. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set Filter
open scoped InnerProductSpace Topology
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

theorem bcr_ray_mass {s t : ℝ} (hs : 1 < s) (ht : 0 < t) :
    (∫ x : BisectorSphere, psKernel s (spinFoot (bkCartanRay t)) x.val ∂bkSphereArea) =
      Real.sinh ((s-1)*t) / ((s-1)*Real.sinh t) := by
  have he : bkCartanRay t = bkCartanA t := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [bkCartanRay,bkCartanA,bisectorCartanDiagonal,neg_div]
  have h := bkSphericalCoefficient_eq_poisson hs.ne' (bkCartanRay t)
  have ht' : bkCartanT (bkCartanRay t) = t := he ▸ bkCartanT_bkCartanA ht.le
  unfold bkSphericalCoefficient at h
  dsimp only at h
  change (if bkCartanT (bkCartanRay t) = 0 then (1:ℂ) else
    ((Real.sinh ((s-1)*bkCartanT (bkCartanRay t)) / ((s-1)*Real.sinh (bkCartanT (bkCartanRay t))) : ℝ):ℂ)) = _ at h
  rw [ht',ite_eq_right ht.ne'] at h
  exact Complex.ofReal_injective h.symm

theorem bcr_ray_mass_scaled {s t : ℝ} (hs : 1 < s) (ht : 0 < t) :
    Real.exp ((2-s)*t) *
      (∫ x : BisectorSphere, psKernel s (spinFoot (bkCartanRay t)) x.val ∂bkSphereArea) =
      (1 - Real.exp (-2*(s-1)*t)) / ((s-1)*(1-Real.exp (-2*t))) := by
  rw [bcr_ray_mass hs ht,Real.sinh_eq,Real.sinh_eq]
  have hd : 0 < Real.exp t - Real.exp (-t) := sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hr : 0 < 1-Real.exp (-2*t) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hp := sub_pos.mpr hs
  have h1 : Real.exp ((2-s)*t) * (Real.exp ((s-1)*t) - Real.exp (-((s-1)*t))) =
      Real.exp t * (1 - Real.exp (-2*(s-1)*t)) := by
    rw [mul_sub,mul_sub,mul_one,← Real.exp_add,← Real.exp_add,← Real.exp_add]
    ring_nf
  have h2 : Real.exp t - Real.exp (-t) = Real.exp t * (1-Real.exp (-2*t)) := by
    rw [mul_sub,mul_one,← Real.exp_add,show t + -2*t = -t by ring]
  rw [← mul_div_assoc,← mul_div_assoc,h1,h2]
  field_simp

theorem bcr_ray_mass_error {s t : ℝ} (hs : 1 < s) (hs' : s < 2) (ht : 1 ≤ t) :
    let M := Real.exp ((2-s)*t) *
      (∫ x : BisectorSphere, psKernel s (spinFoot (bkCartanRay t)) x.val ∂bkSphereArea)
    0 ≤ (s-1)⁻¹ - M ∧ (s-1)⁻¹ - M ≤ 2 * (s-1)⁻¹ * Real.exp (-2*(s-1)*t) := by
  intro M
  have ht' : 0 < t := by linarith
  have hp : 0 < s-1 := by linarith
  have hl : Real.exp (-2*t) ≤ Real.exp (-2*(s-1)*t) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have hhalf : Real.exp (-2*t) ≤ 1/2 := by
    rw [show -2*t = -(2*t) by ring,Real.exp_neg,inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (2*t)])
  have hden : 0 < 1 - Real.exp (-2*t) := by linarith
  unfold M
  rw [bcr_ray_mass_scaled hs ht']
  have H (a b x : ℝ) (hx : 0 < x) (hb : b ≤ 1/2) (hb0 : 0 < b) (hba : b ≤ a) :
      0 ≤ x⁻¹ - (1-a)/(x*(1-b)) ∧ x⁻¹ - (1-a)/(x*(1-b)) ≤ 2*x⁻¹*a := by
    have h : 0 < 1-b := by linarith
    rw [show x⁻¹ - (1-a)/(x*(1-b)) = (a-b)/(x*(1-b)) by field_simp; ring]
    refine ⟨div_nonneg (by linarith) (by positivity), (div_le_iff₀ (by positivity)).mpr ?_⟩
    rw [show 2*x⁻¹*a*(x*(1-b)) = 2*a*(1-b) by field_simp]
    nlinarith
  exact H _ _ _ hp hhalf (Real.exp_pos _) hl

theorem bcr_ray_weight_shift {q : ℝ} (hq : 0 < q) (s t : ℝ) (x : BisectorSphere) :
    (dist bkNorthPole x ^ 2 / 4) ^ q * psKernel s (spinFoot (bkCartanRay t)) x.val ≤
      Real.exp (-q*t) * psKernel (s-q) (spinFoot (bkCartanRay t)) x.val := by
  let d := dist bkNorthPole x ^ 2 / 4
  let D := Real.exp t * d + Real.exp (-t) * (1-d)
  have hd : 0 ≤ d := by unfold d; positivity
  have hd' : d ≤ 1 := by
    unfold d
    nlinarith [bisectorSphere_dist_le_two bkNorthPole x,dist_nonneg (x := bkNorthPole) (y := x)]
  have he : Real.exp t * d ≤ D := le_add_of_nonneg_right
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hd'))
  have hD : 0 < D := by
    rcases hd.eq_or_lt with hz|hz
    · simp [D,← hz,Real.exp_pos]
    exact (mul_pos (Real.exp_pos _) hz).trans_le he
  rw [psKernel_bkCartanRay,psKernel_bkCartanRay]
  change d^q * D^(-s) ≤ Real.exp (-q*t) * D^(-(s-q))
  have h := Real.rpow_le_rpow (mul_nonneg (Real.exp_pos _).le hd) he hq.le
  rw [Real.mul_rpow (Real.exp_pos _).le hd,← Real.exp_mul] at h
  rw [show -(s-q) = q + -s by ring,Real.rpow_add hD,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hD.le _)
  rw [show -q*t = -(t*q) by ring,Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (Real.exp_pos _),mul_comm]
  exact h

theorem bcr_ray_moment {s t q : ℝ} (hq : 0 < q) (hs : 1 < s-q) (hs' : s < 2)
    (ht : 1 ≤ t) :
    Real.exp ((2-s)*t) * (∫ x : BisectorSphere,
      (dist bkNorthPole x ^ 2 / 4) ^ q * psKernel s (spinFoot (bkCartanRay t)) x.val ∂bkSphereArea)
      ≤ (s-q-1)⁻¹ * Real.exp (-2*q*t) := by
  have hct (a : ℝ) : Continuous (fun x : BisectorSphere => psKernel a (spinFoot (bkCartanRay t)) x.val) :=
    (ps_kernel_smooth a).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
      (fun x => ⟨spinFoot_mem _,ps_q_pos x (spinFoot_mem _)⟩)
  have hw : Continuous (fun x : BisectorSphere => (dist bkNorthPole x ^ 2 / 4) ^ q) :=
    (show Continuous (fun x : BisectorSphere => dist bkNorthPole x ^ 2 / 4) by fun_prop).rpow_const
      (fun _ => Or.inr hq.le)
  have hi := integral_mono (μ := bkSphereArea)
    ((hw.mul (hct s)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (((hct (s-q)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul
      (Real.exp (-q*t))) (bcr_ray_weight_shift hq s t)
  rw [integral_const_mul] at hi
  refine (mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le).trans ?_
  have h := sub_nonneg.mp (bcr_ray_mass_error hs (by linarith) ht).1
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le)
  rw [← mul_assoc,← Real.exp_add,mul_right_comm,← Real.exp_add]
  ring_nf

theorem bcr_kernel_continuous (s : ℝ) (g : BKSpinGroup) :
    Continuous (fun x : BisectorSphere => psKernel s (spinFoot g) x.val) := by
  exact (ps_kernel_smooth s).continuousOn.comp_continuous (continuous_const.prodMk continuous_subtype_val)
    (fun x => ⟨spinFoot_mem _,ps_q_pos x (spinFoot_mem _)⟩)

theorem bcr_dual_change (g : BKSpinGroup) (s : ℝ) (F : BisectorSphere → ℂ)
    (hf : Continuous F) :
    (∫ x : BisectorSphere, F (bkBoundaryAction g⁻¹ x) * (psKernel s (spinFoot g) x.val : ℂ)
      ∂bkSphereArea) =
    ∫ y : BisectorSphere, F y * (psKernel (2-s) (spinFoot g⁻¹) y.val : ℂ) ∂bkSphereArea := by
  have hc := hf.mul (Complex.continuous_ofReal.comp (bcr_kernel_continuous (2-s) g⁻¹))
  refine Eq.trans ?_ ((bcr_sph_change_of_variables_and_cocycle g).2 hc)
  apply integral_congr_ae
  filter_upwards with x
  have h := psKernel_cocycle (2-s) g g⁻¹ x
  rw [mul_inv_cancel] at h
  have h₀ : psKernel (2-s) (spinFoot 1) x.val = 1 := by
    rw [ps_kernel_rpow _ _ (spinFoot_mem 1),spinFoot,
      bkH3Act_one (show ((0:ℂ),(1:ℝ)) ∈ bkH3 by change (0:ℝ) < 1; norm_num)]
    have he : psQ (0,1) x.val = 1 := by simp [psQ,psCoord]; ring
    rw [he]; simp
  rw [h₀] at h
  change 1 = psKernel (2-s) (spinFoot g) x.val *
    psKernel (2-s) (spinFoot g⁻¹) (bkBoundaryAction g⁻¹ x).val at h
  have he : psKernel 2 (spinFoot g) x.val =
      psKernel s (spinFoot g) x.val * psKernel (2-s) (spinFoot g) x.val := by
    unfold psKernel
    rw [← Real.exp_add]; congr 1; ring
  rw [he,Complex.ofReal_mul]
  have hx : (1:ℂ) = (psKernel (2-s) (spinFoot g) x.val : ℂ) *
      (psKernel (2-s) (spinFoot g⁻¹) (bkBoundaryAction g⁻¹ x).val : ℂ) := by exact_mod_cast h
  simp only [mul_comm']
  linear_combination F (bkBoundaryAction g⁻¹ x) * (psKernel s (spinFoot g) x.val : ℂ) * hx

/-- Replacing the first factor by its value at the attracting pole leaves a
power-saving error. The second factor requires only a uniform bound. -/
theorem bcr_ray_localization {s t q L B : ℝ} (hq : 0 < q) (hs : 1 < s-q) (hs' : s < 2)
    (ht : 1 ≤ t) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (F G : BisectorSphere → ℂ) (hf : Continuous F) (hg : Continuous G)
    (hl : ∀ x, ‖F x - F bkNorthPole‖ ≤ L * (dist bkNorthPole x ^ 2 / 4) ^ q)
    (hb : ∀ x, ‖G x‖ ≤ B) :
    let a := bkCartanRay t
    Real.exp ((2-s)*t) *
      ‖(∫ x : BisectorSphere, F x * (G (bkBoundaryAction a⁻¹ x) *
          (psKernel s (spinFoot a) x.val : ℂ)) ∂bkSphereArea) -
        F bkNorthPole * (∫ y : BisectorSphere, G y *
          (psKernel (2-s) (spinFoot a⁻¹) y.val : ℂ) ∂bkSphereArea)‖ ≤
      L * B * ((s-q-1)⁻¹ * Real.exp (-2*q*t)) := by
  intro a
  let H := fun x => G (bkBoundaryAction a⁻¹ x) * (psKernel s (spinFoot a) x.val : ℂ)
  have hc : Continuous H := (hg.comp (bkBoundaryAction_continuous a⁻¹)).mul
    (Complex.continuous_ofReal.comp (bcr_kernel_continuous s a))
  have hi : Integrable H bkSphereArea := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let W := fun x : BisectorSphere => (dist bkNorthPole x ^ 2 / 4) ^ q * psKernel s (spinFoot a) x.val
  have hw : Continuous W := ((show Continuous (fun x : BisectorSphere => dist bkNorthPole x ^ 2 / 4)
      by fun_prop).rpow_const (fun _ => Or.inr hq.le)).mul (bcr_kernel_continuous s a)
  have hwi : Integrable W bkSphereArea := hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi' : Integrable (fun x => F x * H x) bkSphereArea :=
    (hf.mul hc).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← bcr_dual_change a s G hg,← integral_const_mul,← integral_sub hi' (hi.const_mul _)]
  have he (x : BisectorSphere) :
      ‖F x * H x - F bkNorthPole * H x‖ ≤ L * B * W x := by
    have hp : 0 ≤ psKernel s (spinFoot a) x.val := (Real.exp_pos _).le
    rw [← sub_mul,norm_mul]
    unfold H W
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hp]
    exact (mul_le_mul (hl x) (mul_le_mul_of_nonneg_right (hb _) hp)
      (by positivity) (by positivity)).trans_eq (by ring)
  have hm := norm_integral_le_of_norm_le (hwi.const_mul (L*B)) (Eventually.of_forall he)
  rw [integral_const_mul] at hm
  refine (mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (bcr_ray_moment hq hs hs' ht) (mul_nonneg hL hB)

/-- The rescaled inverse-ray density is increasing in the radial parameter. -/
theorem bcr_dual_mono {s t u : ℝ} (hs : s < 2) (htu : t ≤ u) (x : BisectorSphere) :
    Real.exp ((2-s)*t) * psKernel (2-s) (spinFoot (bkCartanRay t)⁻¹) x.val ≤
    Real.exp ((2-s)*u) * psKernel (2-s) (spinFoot (bkCartanRay u)⁻¹) x.val := by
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
  rw [hx,hx]
  exact Real.rpow_le_rpow_of_nonpos (hp u)
    (add_le_add (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hd) le_rfl)
    (by linarith)

theorem bcr_dual_mass {s t : ℝ} (hs : 1 < s) (hs' : s < 2) (ht : 1 ≤ t) :
    let M := ∫ x : BisectorSphere,
      Real.exp ((2-s)*t) * psKernel (2-s) (spinFoot (bkCartanRay t)⁻¹) x.val ∂bkSphereArea
    0 ≤ (s-1)⁻¹ - M ∧ (s-1)⁻¹ - M ≤ 2 * (s-1)⁻¹ * Real.exp (-2*(s-1)*t) := by
  intro M
  have he := bcr_dual_change (bkCartanRay t) s (fun _ => 1) continuous_const
  simp only [one_mul,integral_complex_ofReal,Complex.ofReal_inj] at he
  unfold M
  rw [integral_const_mul,← he]
  exact bcr_ray_mass_error hs hs' ht

theorem bcr_dual_increment {s t u B : ℝ} (hs : 1 < s) (hs' : s < 2) (ht : 1 ≤ t)
    (htu : t ≤ u) (hB : 0 ≤ B) (G : BisectorSphere → ℂ) (hg : Continuous G)
    (hb : ∀ x, ‖G x‖ ≤ B) :
    let J := fun r : ℝ => ∫ x : BisectorSphere, G x *
      ((Real.exp ((2-s)*r) * psKernel (2-s) (spinFoot (bkCartanRay r)⁻¹) x.val : ℝ) : ℂ)
        ∂bkSphereArea
    ‖J u - J t‖ ≤ B * (2 * (s-1)⁻¹ * Real.exp (-2*(s-1)*t)) := by
  intro J
  let D := fun (r : ℝ) (x : BisectorSphere) =>
    Real.exp ((2-s)*r) * psKernel (2-s) (spinFoot (bkCartanRay r)⁻¹) x.val
  have hc (r : ℝ) : Continuous (D r) := continuous_const.mul (bcr_kernel_continuous _ _)
  have hi (r : ℝ) : Integrable (D r) bkSphereArea :=
    (hc r).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg' (r : ℝ) : Integrable (fun x => G x * (D r x : ℂ)) bkSphereArea :=
    (hg.mul (Complex.continuous_ofReal.comp (hc r))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  unfold J
  rw [← integral_sub (hg' u) (hg' t)]
  have he (x : BisectorSphere) :
      ‖G x * (D u x : ℂ) - G x * (D t x : ℂ)‖ ≤ B * (D u x - D t x) := by
    have hn : D t x ≤ D u x := bcr_dual_mono hs' htu x
    rw [← mul_sub,← Complex.ofReal_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr hn)]
    exact mul_le_mul_of_nonneg_right (hb x) (sub_nonneg.mpr hn)
  have h := norm_integral_le_of_norm_le (((hi u).sub (hi t)).const_mul B)
    (Eventually.of_forall he)
  erw [integral_const_mul,integral_sub (hi u) (hi t)] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hB)
  exact (sub_le_sub (sub_nonneg.mp (bcr_dual_mass hs hs' (ht.trans htu)).1) le_rfl).trans
    (bcr_dual_mass hs hs' ht).2

/-- The limiting functional at the repelling pole, defined by continuous
regularizations of its integrable singular kernel. -/
theorem bcr_dual_limit {s B : ℝ} (hs : 1 < s) (hs' : s < 2)
    (hB : 0 ≤ B) (G : BisectorSphere → ℂ) (hg : Continuous G) (hb : ∀ x, ‖G x‖ ≤ B) :
    let J := fun r : ℝ => ∫ x : BisectorSphere, G x *
      ((Real.exp ((2-s)*r) * psKernel (2-s) (spinFoot (bkCartanRay r)⁻¹) x.val : ℝ) : ℂ)
        ∂bkSphereArea
    ∃ z : ℂ, Tendsto J atTop (𝓝 z) ∧ ∀ t : ℝ, 1 ≤ t →
      ‖J t - z‖ ≤ B * (2 * (s-1)⁻¹ * Real.exp (-2*(s-1)*t)) := by
  intro J
  let E := fun t : ℝ => B * (2 * (s-1)⁻¹ * Real.exp (-2*(s-1)*t))
  have he : Tendsto E atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (show -2*(s-1) < 0 by linarith))
    simpa [E,Function.comp_def,mul_comm] using ((h.const_mul (2*(s-1)⁻¹)).const_mul B)
  have hc : CauchySeq J := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨r,hr⟩ := eventually_atTop.1 ((he.eventually (gt_mem_nhds hε)).and (eventually_ge_atTop 1))
    refine ⟨r,?_⟩
    intro t ht u hu
    rcases le_total t u with h|h
    · rw [dist_comm,dist_eq_norm]
      exact lt_of_le_of_lt (bcr_dual_increment hs hs' (hr t ht).2 h hB G hg hb) (hr t ht).1
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (bcr_dual_increment hs hs' (hr u hu).2 h hB G hg hb) (hr u hu).1
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  change Tendsto J atTop (𝓝 z) at hz
  refine ⟨z,hz,fun t ht => ?_⟩
  rw [norm_sub_rev]
  exact le_of_tendsto ((hz.sub_const (J t)).norm)
    ((eventually_ge_atTop t).mono fun u hu => bcr_dual_increment hs hs' ht hu hB G hg hb)

theorem bcr_model_asymptotic {s q L B : ℝ} (hq : 0 < q) (hs : 1 < s-q) (hs' : s < 2)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (G : BisectorSphere → ℂ) (hg : Continuous G)
    (hb : ∀ x, ‖G x‖ ≤ B) :
    ∃ z : ℂ, ∀ F : BisectorSphere → ℂ, Continuous F →
      (∀ x, ‖F x - F bkNorthPole‖ ≤ L * (dist bkNorthPole x ^ 2 / 4) ^ q) →
      ∀ t : ℝ, 1 ≤ t →
      let a := bkCartanRay t
      ‖(Real.exp ((2-s)*t) : ℂ) *
        (∫ x : BisectorSphere, F x * (G (bkBoundaryAction a⁻¹ x) *
          (psKernel s (spinFoot a) x.val : ℂ)) ∂bkSphereArea) - F bkNorthPole * z‖ ≤
        (L * B * (s-q-1)⁻¹ + ‖F bkNorthPole‖ * B * (2 * (s-1)⁻¹)) * Real.exp (-2*q*t) := by
  have hs₁ : 1 < s := by linarith
  obtain ⟨z,_,hz⟩ := bcr_dual_limit hs₁ hs' hB G hg hb
  refine ⟨z,?_⟩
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
