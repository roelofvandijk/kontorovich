module

public import Kontorovich.ApollonianLocalGlobal.SelbergModeMass
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

/-! Compactly truncate the Poincaré seed in logarithmic height. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Set Filter
open scoped ContDiff Topology

def selbergCut (χ : ℝ → ℝ) (s a t y : ℝ) :=
  if 0 < y then Real.exp (s * Real.log y - a*y) * χ (Real.log y / t) else 0

theorem selbergCut_support {χ : ℝ → ℝ} (hz : ∀ x, 2 ≤ |x| → χ x = 0)
    (s a : ℝ) {t : ℝ} (ht : 0 < t) :
    tsupport (selbergCut χ s a t) ⊆ Icc (Real.exp (-2*t)) (Real.exp (2*t)) := by
  refine closure_minimal ?_ isClosed_Icc
  intro y hy
  have hn : selbergCut χ s a t y ≠ 0 := hy
  by_cases hp : 0 < y
  · have hb : |Real.log y / t| < 2 := by
      by_contra! h
      exact hn (by simp [selbergCut,hp,hz _ h])
    rw [abs_lt,lt_div_iff₀ ht,div_lt_iff₀ ht] at hb
    exact ⟨((Real.exp_lt_exp.mpr hb.1).trans_eq (Real.exp_log hp)).le,
      ((Real.exp_log hp).symm.trans_lt (Real.exp_lt_exp.mpr hb.2)).le⟩
  exact (hn (by simp [selbergCut,hp])).elim

theorem selbergCut_test {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hz : ∀ x, 2 ≤ |x| → χ x = 0) (s a : ℝ) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (selbergCut χ s a t) ∧ HasCompactSupport (selbergCut χ s a t) ∧
      tsupport (selbergCut χ s a t) ⊆ Ioi 0 := by
  have hs := selbergCut_support hz s a ht
  have hp : tsupport (selbergCut χ s a t) ⊆ Ioi 0 :=
    fun y hy => (Real.exp_pos _).trans_le (hs hy).1
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hs,hp⟩
  intro y
  by_cases hy : 0 < y
  · have he : selbergCut χ s a t =ᶠ[𝓝 y] fun x => Real.exp (s * Real.log x - a*x) * χ (Real.log x / t) := by
      filter_upwards [lt_mem_nhds hy] with x hx
      simp [selbergCut,hx]
    apply ContDiffAt.congr_of_eventuallyEq _ he
    have hl := (Real.contDiffAt_log (n := ∞)).mpr hy.ne'
    fun_prop
  have hn : y ∉ tsupport (selbergCut χ s a t) := fun h => hy (hp h)
  exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hn)

theorem selbergCut_first {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (s a t : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (selbergCut χ s a t)
      (Real.exp (s * Real.log y - a*y) * (s * y⁻¹ - a) * χ (Real.log y / t) +
       Real.exp (s * Real.log y - a*y) * (deriv χ (Real.log y / t) * (y⁻¹ / t))) y := by
  have hl := Real.hasDerivAt_log hy.ne'
  have he := ((hl.const_mul s).sub ((hasDerivAt_id' y).const_mul a)).exp
  have hd := ((hχ.differentiable (by simp) _).hasDerivAt.comp y (hl.div_const t))
  have h := he.mul hd
  simp only [Function.comp_def,mul_one] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hy] with x hx
  simp [selbergCut,hx]

theorem selbergCut_lap {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (s a : ℝ) {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    let u := Real.log y / t
    selbergModeLap a (selbergCut χ s a t) y =
      Real.exp (s * Real.log y - a*y) *
        ((s*(1-s) + 2*a*s*y) * χ u + (1 - 2*(s-a*y)) * deriv χ u / t -
          deriv (deriv χ) u / t^2) := by
  intro u
  have hl := Real.hasDerivAt_log hy.ne'
  have he := ((hl.const_mul s).sub ((hasDerivAt_id' y).const_mul a)).exp
  have hi := (hasDerivAt_id' y).inv hy.ne'
  have hd := ((hχ.differentiable (by simp) _).hasDerivAt.comp y (hl.div_const t))
  have hχ' := (contDiff_infty_iff_deriv.mp hχ).2
  have hdd := ((hχ'.differentiable (by simp) _).hasDerivAt.comp y (hl.div_const t))
  have h := ((he.mul ((hi.const_mul s).sub_const a)).mul hd).add
    (he.mul (hdd.mul (hi.div_const t)))
  simp only [Function.comp_def,mul_one] at h
  have hh : deriv (selbergCut χ s a t) =ᶠ[𝓝 y] fun x =>
      Real.exp (s * Real.log x - a*x) * (s * x⁻¹ - a) * χ (Real.log x / t) +
      Real.exp (s * Real.log x - a*x) * (deriv χ (Real.log x / t) * (x⁻¹ / t)) := by
    filter_upwards [lt_mem_nhds hy] with x hx
    exact (selbergCut_first hχ s a t hx).deriv
  unfold selbergModeLap u
  rw [hh.deriv_eq]; erw [h.deriv, selbergCut, ite_eq_left hy]
  ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); field_simp; ring)

def selbergWindow : ℝ → ℝ :=
  (⟨1,2,by norm_num,by norm_num⟩ : ContDiffBump (0:ℝ))

theorem selbergWindow_spec :
    ContDiff ℝ ∞ selbergWindow ∧ (∀ x, 2 ≤ |x| → selbergWindow x = 0) ∧
    (∀ x, |selbergWindow x| ≤ 1) ∧
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |deriv selbergWindow x| ≤ B ∧
      |deriv (deriv selbergWindow) x| ≤ B := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have hd : ContDiff ℝ ∞ selbergWindow := by unfold selbergWindow; exact β.contDiff (n := ⊤)
  refine ⟨hd,fun x hx => β.zero_of_le_dist (by simpa [Real.dist_eq,β] using hx),
    fun x => (abs_of_nonneg (β.nonneg (x := x))).le.trans β.le_one,?_⟩
  have hb (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |g x| ≤ B := by
    obtain ⟨B,hB⟩ := hc.exists_bound_of_continuousOn hg.continuous.continuousOn
    refine ⟨max B 0,le_max_right _ _,fun x => ?_⟩
    by_cases h : x ∈ tsupport g
    · exact (hB x h).trans (le_max_left _ _)
    simp [image_eq_zero_of_notMem_tsupport h]
  have hc : HasCompactSupport selbergWindow := β.hasCompactSupport
  have hd' := (contDiff_infty_iff_deriv.mp hd).2
  obtain ⟨A,hA,hA'⟩ := hb _ hd' hc.deriv
  obtain ⟨B,hB,hB'⟩ := hb _ (contDiff_infty_iff_deriv.mp hd').2 hc.deriv.deriv
  exact ⟨max A B,le_max_of_le_left hA,fun x => ⟨le_max_of_le_left (hA' x),le_max_of_le_right (hB' x)⟩⟩

theorem selbergWindow_eventually (y : ℝ) :
    ∀ᶠ n : ℕ in atTop, let u := Real.log y / ((n:ℝ)+1); 
      selbergWindow u = 1 ∧ deriv selbergWindow u = 0 ∧ deriv (deriv selbergWindow) u = 0 := by
  let β : ContDiffBump (0:ℝ) := ⟨1,2,by norm_num,by norm_num⟩
  have ht : Tendsto (fun n : ℕ => Real.log y / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun n : ℕ => le_add_of_nonneg_right (a := (n:ℝ)) zero_le_one) tendsto_natCast_atTop_atTop)
  filter_upwards [ht.eventually (Metric.ball_mem_nhds (0:ℝ) β.rIn_pos)] with n hn
  have he : selbergWindow =ᶠ[𝓝 (Real.log y / ((n:ℝ)+1))] fun _ => 1 :=
    by unfold selbergWindow; exact β.eventuallyEq_one_of_mem_ball hn
  exact ⟨he.eq_of_nhds,by simp [he.deriv_eq],by simp [he.deriv.deriv_eq]⟩

theorem selbergCut_coeff_bound (s a : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ t y u : ℝ, 1 ≤ t → 0 < y →
      |(s*(1-s) + 2*a*s*y) * selbergWindow u +
        (1 - 2*(s-a*y)) * deriv selbergWindow u / t -
          deriv (deriv selbergWindow) u / t^2| ≤ C * (1+y) := by
  obtain ⟨_,_,hχ,B,hB,hb⟩ := selbergWindow_spec
  let D := |s*(1-s)| + |2*a*s| + (|1-2*s| + |2*a|)*B + B
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨1+D,by linarith,?_⟩
  intro t y u ht hy
  have ht' : 0 < t := by linarith
  have h₁ : |s*(1-s) + 2*a*s*y| ≤ |s*(1-s)| + |2*a*s| * y := by
    simpa [abs_mul,abs_of_pos hy] using abs_add_le (s*(1-s)) (2*a*s*y)
  have h₂ : |1 - 2*(s-a*y)| ≤ |1-2*s| + |2*a| * y := by
    rw [show 1 - 2*(s-a*y) = 1-2*s+2*a*y by ring]
    simpa [abs_mul,abs_of_pos hy] using abs_add_le (1-2*s) (2*a*y)
  refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  rw [abs_mul,abs_div,abs_mul,abs_div,abs_of_pos ht',abs_of_pos (sq_pos_of_pos ht')]
  refine (add_le_add (add_le_add (mul_le_mul h₁ (hχ u) (abs_nonneg _) (by positivity))
    ((div_le_self (by positivity) ht).trans (mul_le_mul h₂ (hb u).1 (abs_nonneg _) (by positivity))))
    ((div_le_self (abs_nonneg _) (one_le_pow₀ ht)).trans (hb u).2)).trans ?_
  unfold D
  nlinarith [mul_nonneg (abs_nonneg (s*(1-s))) hy.le,
    mul_nonneg (mul_nonneg (abs_nonneg (1-2*s)) hB) hy.le,
    mul_nonneg (abs_nonneg (2*a)) hB, mul_nonneg hB hy.le, abs_nonneg (2*a*s)]

end Kontorovich.ApollonianLocalGlobal
