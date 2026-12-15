module

public import Kontorovich.ApollonianLocalGlobal.RellichTiles

import Kontorovich.ApollonianLocalGlobal.SelbergGapLubotzky
import Kontorovich.ApollonianLocalGlobal.SelbergGapPoincare
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical ContDiff InnerProductSpace MatrixGroups Pointwise Real Topology

noncomputable section

/-! ### 5. Real-Part Extraction via `starAmb N` -/

private lemma starAmb_embedTest {N : ℕ} [NeZero N] {v : ℝ × ℝ → ℂ} (hv : IsTestFn N v) :
    starAmb N (embedTest N v hv) = embedTest N (fun p => star (v p)) (isTestFn_star hv) := by
  have hfd_star : ∀ z : ℍ, fderiv ℝ (fun p => star (v p)) (ofUHP z) =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ v (ofUHP z)) := fun z => by
    have hdv := (hv.1.differentiableOn (by simp)).differentiableAt (isOpen_uhp_local.mem_nhds (ofUHP_mem_uhp z))
    simpa [Function.comp_def, RCLike.star_def] using (Complex.conjCLE.hasFDerivAt.comp (ofUHP z) hdv.hasFDerivAt).fderiv
  apply PiLp.ext; intro i; fin_cases i
  · apply Lp.ext_iff.mpr
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap ((isTestFn_memLp hv).1.toLp _),
      MemLp.coeFn_toLp (isTestFn_memLp hv).1, MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_star hv)).1] with z h1 h2 h3
    change (Complex.conjCLE.toContinuousLinearMap.compLp ((isTestFn_memLp hv).1.toLp _)) z =
      ((isTestFn_memLp (isTestFn_star hv)).1.toLp _) z
    rw [h1, h2, h3]; rfl
  · apply Lp.ext_iff.mpr
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap ((isTestFn_memLp hv).2.1.toLp _),
      MemLp.coeFn_toLp (isTestFn_memLp hv).2.1, MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_star hv)).2.1] with z h1 h2 h3
    change (Complex.conjCLE.toContinuousLinearMap.compLp ((isTestFn_memLp hv).2.1.toLp _)) z =
      ((isTestFn_memLp (isTestFn_star hv)).2.1.toLp _) z
    rw [h1, h2, h3]; unfold partialX; rw [hfd_star z]; simp [map_mul, Complex.conj_ofReal]
  · apply Lp.ext_iff.mpr
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap ((isTestFn_memLp hv).2.2.toLp _),
      MemLp.coeFn_toLp (isTestFn_memLp hv).2.2, MemLp.coeFn_toLp (isTestFn_memLp (isTestFn_star hv)).2.2] with z h1 h2 h3
    change (Complex.conjCLE.toContinuousLinearMap.compLp ((isTestFn_memLp hv).2.2.toLp _)) z =
      ((isTestFn_memLp (isTestFn_star hv)).2.2.toLp _) z
    rw [h1, h2, h3]; unfold partialY; rw [hfd_star z]; simp [map_mul, Complex.conj_ofReal]

private lemma starAmb_add {N : ℕ} [NeZero N] (x y : AmbH N) :
    starAmb N (x + y) = starAmb N x + starAmb N y := by
  have hcoord : ∀ f g : Lp ℂ 2 (hypMeas N),
      Complex.conjCLE.toContinuousLinearMap.compLp (f + g) =
        Complex.conjCLE.toContinuousLinearMap.compLp f + Complex.conjCLE.toContinuousLinearMap.compLp g := by
    intro f g; apply Lp.ext_iff.mpr
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap (f + g),
      Lp.coeFn_add f g,
      Lp.coeFn_add (Complex.conjCLE.toContinuousLinearMap.compLp f) (Complex.conjCLE.toContinuousLinearMap.compLp g),
      ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f,
      ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap g] with z h1 h2 h3 h4 h5
    rw [h1, h2, h3]; dsimp only [Pi.add_apply]; rw [h4, h5]; simp
  apply PiLp.ext; intro i; fin_cases i <;> exact hcoord _ _

private lemma starAmb_smul {N : ℕ} [NeZero N] (a : ℂ) (x : AmbH N) :
    starAmb N (a • x) = star a • starAmb N x := by
  have hcoord : ∀ f : Lp ℂ 2 (hypMeas N),
      Complex.conjCLE.toContinuousLinearMap.compLp (a • f) =
        star a • Complex.conjCLE.toContinuousLinearMap.compLp f := by
    intro f; apply Lp.ext_iff.mpr
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap (a • f),
      Lp.coeFn_smul a f,
      Lp.coeFn_smul (star a) (Complex.conjCLE.toContinuousLinearMap.compLp f),
      ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f] with z h1 h2 h3 h4
    rw [h1, h2, h3]; dsimp only [Pi.smul_apply]; rw [h4]; simp [RCLike.star_def]
  apply PiLp.ext; intro i; fin_cases i <;> exact hcoord _

private lemma starAmb_involutive {N : ℕ} [NeZero N] (x : AmbH N) :
    starAmb N (starAmb N x) = x := by
  have hcoord : ∀ f : Lp ℂ 2 (hypMeas N),
      Complex.conjCLE.toContinuousLinearMap.compLp (Complex.conjCLE.toContinuousLinearMap.compLp f) = f := by
    intro f; apply Lp.ext_iff.mpr
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap
        (Complex.conjCLE.toContinuousLinearMap.compLp f),
      ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f] with z h1 h2
    rw [h1, h2]; simp
  apply PiLp.ext; intro i; fin_cases i <;> exact hcoord _

private lemma norm_starAmb_coord {N : ℕ} [NeZero N] (x : AmbH N) (i : Fin 3) :
    ‖(starAmb N x) i‖ = ‖x i‖ := by
  have h1 : ∀ f : Lp ℂ 2 (hypMeas N), ‖Complex.conjCLE.toContinuousLinearMap.compLp f‖ ^ 2 = ‖f‖ ^ 2 := fun f => by
    rw [L2_norm_sq_eq_integral, L2_norm_sq_eq_integral]
    refine setIntegral_congr_ae (measurableSet_fundDom_local N) ?_
    rw [← ae_restrict_iff' (measurableSet_fundDom_local N)]
    filter_upwards [ContinuousLinearMap.coeFn_compLp Complex.conjCLE.toContinuousLinearMap f] with z hz
    rw [hz]; simp
  have he : (starAmb N x) i = Complex.conjCLE.toContinuousLinearMap.compLp (x i) := by
    fin_cases i <;> rfl
  rw [he]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h1 (x i))

private lemma starAmb_continuous {N : ℕ} [NeZero N] : Continuous (starAmb N) := by
  refine Isometry.continuous (isometry_iff_dist_eq.mpr fun x y => ?_)
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : starAmb N x - starAmb N y = starAmb N (x - y) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℂ y, starAmb_add, starAmb_smul]
    simp
  rw [hsub]
  have hsq : ‖starAmb N (x - y)‖ ^ 2 = ‖x - y‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three, Fin.sum_univ_three,
      norm_starAmb_coord, norm_starAmb_coord, norm_starAmb_coord]
  nlinarith [norm_nonneg (starAmb N (x - y)), norm_nonneg (x - y)]

private lemma starAmb_mem_SobH {N : ℕ} [NeZero N] {x : AmbH N} (hx : x ∈ SobH N) :
    starAmb N x ∈ SobH N := by
  have hmaps : MapsTo (starAmb N) (testSubmodule N : Set (AmbH N)) (SobH N : Set (AmbH N)) := by
    rintro _ ⟨v, hv, rfl⟩; rw [starAmb_embedTest hv]
    exact Submodule.le_topologicalClosure (testSubmodule N) ⟨fun p => star (v p), isTestFn_star hv, rfl⟩
  have hcl := hmaps.closure starAmb_continuous
  change MapsTo (starAmb N) (closure (testSubmodule N : Set (AmbH N)))
    (closure ((testSubmodule N).topologicalClosure : Set (AmbH N))) at hcl
  rw [(testSubmodule N).isClosed_topologicalClosure.closure_eq] at hcl; exact hcl hx

lemma exists_real_minimizer_of_minimizer {N : ℕ} [NeZero N]
    {lam : ℝ} (hray : ∀ x : SobH N, (1 + lam) * (⟪x, gramM N x⟫_ℂ).re ≤ ‖x‖ ^ 2)
    {u : SobH N} (hu : ‖u‖ ^ 2 ≤ (1 + lam) * (⟪u, gramM N u⟫_ℂ).re)
    (hu1 : (⟪u, gramM N u⟫_ℂ).re = 1) :
    ∃ u' : SobH N, ‖u'‖ ^ 2 ≤ (1 + lam) * (⟪u', gramM N u'⟫_ℂ).re ∧
      (⟪u', gramM N u'⟫_ℂ).re = 1 ∧ starAmb N u'.1 = u'.1 := by
  let su : SobH N := ⟨starAmb N u.1, starAmb_mem_SobH u.2⟩
  let r : SobH N := (1 / 2 : ℂ) • (u + su)
  let imPart : SobH N := (-Complex.I / 2 : ℂ) • (u - su)
  have hr_real : starAmb N r.1 = r.1 := by
    change starAmb N ((1 / 2 : ℂ) • (u.1 + starAmb N u.1)) = (1 / 2 : ℂ) • (u.1 + starAmb N u.1)
    rw [starAmb_smul, starAmb_add, starAmb_involutive, add_comm]; congr 1; simp
  have hi_real : starAmb N imPart.1 = imPart.1 := by
    change starAmb N ((-Complex.I / 2 : ℂ) • (u.1 - starAmb N u.1)) =
      (-Complex.I / 2 : ℂ) • (u.1 - starAmb N u.1)
    rw [sub_eq_add_neg, ← neg_one_smul ℂ (starAmb N u.1), starAmb_smul, starAmb_add,
      starAmb_smul, starAmb_involutive]
    simp only [star_div₀, star_neg, Complex.star_def, Complex.conj_I, neg_neg,
      map_ofNat, map_one]
    rw [smul_add, smul_add, smul_smul, smul_smul]
    rw [show (Complex.I / 2 : ℂ) * (-1) = -Complex.I / 2 by ring,
      show (-Complex.I / 2 : ℂ) * (-1) = Complex.I / 2 by ring, add_comm]
  have hpar : ∀ i : Fin 3, ‖r.1 i‖ ^ 2 + ‖imPart.1 i‖ ^ 2 = ‖u.1 i‖ ^ 2 := fun i => by
    change ‖(1 / 2 : ℂ) • (u.1 i + su.1 i)‖ ^ 2 + ‖(-Complex.I / 2 : ℂ) • (u.1 i - su.1 i)‖ ^ 2 = _
    rw [norm_smul, norm_smul, mul_pow, mul_pow,
      show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num,
      show ‖(-Complex.I / 2 : ℂ)‖ ^ 2 = 1 / 4 by rw [norm_div, norm_neg, Complex.norm_I]; norm_num]
    have hp := parallelogram_law_with_norm ℂ (u.1 i) (su.1 i)
    rw [norm_starAmb_coord u.1 i] at hp; linarith
  have hL2_sum : (⟪r, gramM N r⟫_ℂ).re + (⟪imPart, gramM N imPart⟫_ℂ).re = 1 := by
    rw [gramM_re_eq_norm_sq, gramM_re_eq_norm_sq, hpar 0, ← gramM_re_eq_norm_sq, hu1]
  have hH1_sum : ‖r‖ ^ 2 + ‖imPart‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [norm_sq_SobH, norm_sq_SobH, norm_sq_SobH]; linarith [hpar 0, hpar 1, hpar 2]
  have hrescale : ∀ w : SobH N, 0 < (⟪w, gramM N w⟫_ℂ).re →
      ‖w‖ ^ 2 ≤ (1 + lam) * (⟪w, gramM N w⟫_ℂ).re → starAmb N w.1 = w.1 →
      ∃ u' : SobH N, ‖u'‖ ^ 2 ≤ (1 + lam) * (⟪u', gramM N u'⟫_ℂ).re ∧
        (⟪u', gramM N u'⟫_ℂ).re = 1 ∧ starAmb N u'.1 = u'.1 := fun w hw_pos hw_le hw_real => by
    let a : ℝ := (Real.sqrt (⟪w, gramM N w⟫_ℂ).re)⁻¹
    have ha : 0 < a := inv_pos.mpr (Real.sqrt_pos.mpr hw_pos)
    refine ⟨(a : ℂ) • w, ?_, ?_, ?_⟩
    · rw [gramM_re_eq_norm_sq]; change ‖(a : ℂ) • w‖ ^ 2 ≤ (1 + lam) * ‖(a : ℂ) • w.1 0‖ ^ 2
      rw [norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_pow, mul_pow,
        ← gramM_re_eq_norm_sq]; nlinarith [sq_nonneg a]
    · rw [gramM_re_eq_norm_sq]; change ‖(a : ℂ) • w.1 0‖ ^ 2 = 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha.le, mul_pow, ← gramM_re_eq_norm_sq,
        inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne']
    · change starAmb N ((a : ℂ) • w.1) = (a : ℂ) • w.1
      rw [starAmb_smul, hw_real]; simp
  have hr_le : ‖r‖ ^ 2 ≤ (1 + lam) * (⟪r, gramM N r⟫_ℂ).re := by
    nlinarith [hray r, hray imPart, hu, hu1, hL2_sum, hH1_sum]
  have hi_le : ‖imPart‖ ^ 2 ≤ (1 + lam) * (⟪imPart, gramM N imPart⟫_ℂ).re := by
    nlinarith [hray r, hray imPart, hu, hu1, hL2_sum, hH1_sum]
  by_cases hr0 : 0 < (⟪r, gramM N r⟫_ℂ).re
  · exact hrescale r hr0 hr_le hr_real
  · exact hrescale imPart (by linarith [gramM_nn r]) hi_le hi_real

end

end Kontorovich.ApollonianLocalGlobal
