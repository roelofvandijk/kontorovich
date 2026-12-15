module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.LineDeriv.Basic
import TauCeti.Analysis.Distribution.DuBoisReymond
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive
import Mathlib.Tactic

/-! Regularity on the open half-line and normalization of the horizontal
Fourier coefficient in the proof of Selberg's spectral gap. -/

public section
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open Set Filter MeasureTheory
open scoped ContDiff Topology Interval

private theorem selberg_primitive_cont {W : ℝ → ℂ}
    (hW : LocallyIntegrableOn W (Ioi 0)) :
    ContinuousOn (fun t => ∫ y in (1 : ℝ)..t, W y) (Ioi 0) := by
  intro t ht
  let b := max t 1 + 1
  have ht' : t ∈ Ioo (0 : ℝ) b := ⟨ht, lt_add_of_le_of_pos (le_max_left _ _) zero_lt_one⟩
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) b :=
    ⟨zero_lt_one, lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one⟩
  have hc := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_locallyIntegrableOn
    (LocallyIntegrableOn.mono_set hW Ioo_subset_Ioi_self) h1
  exact (hc.continuousAt (isOpen_Ioo.mem_nhds ht')).continuousWithinAt

private theorem selberg_primitive_deriv {W : ℝ → ℂ}
    (hW : ContinuousOn W (Ioi 0)) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x => ∫ y in (1 : ℝ)..x, W y) (W t) t := by
  have hs : [[(1 : ℝ),t]] ⊆ Ioi 0 :=
    (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset zero_lt_one ht
  have hm : AEStronglyMeasurable W (volume.restrict (Ioi 0)) := hW.aestronglyMeasurable measurableSet_Ioi
  exact intervalIntegral.integral_hasDerivAt_right
    ((hW.mono hs).intervalIntegrable)
    ⟨Ioi 0, Ioi_mem_nhds ht, hm⟩ (hW.continuousAt (Ioi_mem_nhds ht))

private theorem selberg_weak_FTC {U W : ℝ → ℂ}
    (h : TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ U W 1) :
    ∃ c : ℂ, U =ᵐ[volume.restrict (Ioi 0)] fun t => c + ∫ y in (1 : ℝ)..t, W y := by
  let J (n : ℕ) := Ioo (0 : ℝ) (n + 2)
  have he (n : ℕ) := (h.mono (Ω' := ⟨J n, isOpen_Ioo⟩)
    (show J n ⊆ Ioi 0 from Ioo_subset_Ioi_self)).exists_ae_eq_add_intervalIntegral
      (t₀ := 1) ⟨zero_lt_one, by linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  choose c hc using he
  refine ⟨c 0, ?_⟩
  have hc0 (n : ℕ) : c n = c 0 := by
    have hs : J 0 ⊆ J n := Ioo_subset_Ioo le_rfl (by simp)
    have : (ae (volume.restrict (J 0))).NeBot := ae_restrict_neBot.2 (by simp [J])
    obtain ⟨y, hn, h0⟩ := ((ae_restrict_of_ae_restrict_of_subset hs (hc n)).and (hc 0)).exists
    exact add_right_cancel (hn.symm.trans h0)
  have hJ : (⋃ n, J n) = Ioi 0 := by
    ext x
    simp only [mem_iUnion, J, mem_Ioo, mem_Ioi]
    refine ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt x
    exact ⟨n, hx, by linarith⟩
  rw [← hJ]
  exact (ae_restrict_iUnion_iff J _).2 fun n => by (have h_simpa_ := (hc n); (simp only [hc0 n] at h_simpa_ ⊢; dsimp only [MeasureTheory.Measure.restrict]; assumption))

private theorem selberg_weak_first {U V : ℝ → ℂ}
    (hU : LocallyIntegrableOn U (Ioi 0)) (hV : LocallyIntegrableOn V (Ioi 0))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ y, deriv (deriv φ) y • U y) = ∫ y, φ y • V y) :
    ∃ c : ℂ, TauCeti.HasWeakLineDerivOn volume ⟨Ioi 0, isOpen_Ioi⟩ U
      (fun t => (∫ y in (1 : ℝ)..t, V y) - c) 1 := by
  let W (t : ℝ) := ∫ y in (1 : ℝ)..t, V y
  have hc : ContinuousOn W (Ioi 0) := selberg_primitive_cont hV
  let β : ContDiffBump (1 : ℝ) := ⟨1/4, 1/2, by norm_num, by norm_num⟩
  let ρ := β.normed volume
  have hρ : ContDiff ℝ ∞ ρ := β.contDiff_normed
  have hρc : HasCompactSupport ρ := β.hasCompactSupport_normed
  have hρs : tsupport ρ ⊆ Ioi 0 := by
    unfold ρ
    rw [β.tsupport_normed_eq, Real.closedBall_eq_Icc]
    exact fun x hx => lt_of_lt_of_le (by norm_num [β] : (0 : ℝ) < 1 - β.rOut) hx.1
  have hρint : ∫ t, ρ t = 1 := β.integral_normed
  have hint (g : ℝ → ℝ) (hg : ContDiff ℝ ∞ g) (hgc : HasCompactSupport g)
      (hgs : tsupport g ⊆ Ioi 0) :
      Integrable (fun y => deriv g y • U y) ∧ Integrable (fun y => g y • W y) := by
    have hg' := (contDiff_infty_iff_deriv.mp hg).2
    exact ⟨TestFunction.integrable_smul (Ω := ⟨Ioi 0, isOpen_Ioi⟩)
      ⟨deriv g, hg', hgc.deriv, tsupport_deriv_subset.trans hgs⟩ hU,
      TestFunction.integrable_smul (Ω := ⟨Ioi 0, isOpen_Ioi⟩)
        ⟨g, hg, hgc, hgs⟩ (hc.locallyIntegrableOn measurableSet_Ioi)⟩
  let c := (∫ y, deriv ρ y • U y) + ∫ y, ρ y • W y
  refine ⟨c, (TauCeti.hasWeakLineDerivOn_iff hU
    ((hc.sub (continuousOn_const (c := c))).locallyIntegrableOn measurableSet_Ioi)).mpr ?_⟩
  intro g hg hgc hgs
  have hgi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
  have hρi : Integrable ρ := hρ.continuous.integrable_of_hasCompactSupport hρc
  let m := ∫ y, g y
  let φ := fun y => g y - m * ρ y
  have hφ : ContDiff ℝ ∞ φ := hg.sub (contDiff_const.mul hρ)
  have hφc : HasCompactSupport φ := hgc.sub (show HasCompactSupport ((fun _ => m) * ρ) from hρc.mul_left)
  have hφs : tsupport φ ⊆ Ioi 0 :=
    (tsupport_sub _ _).trans (union_subset hgs (tsupport_mul_subset_right.trans hρs))
  have hφ0 : ∫ y, φ y = 0 := by
    unfold φ
    rw [integral_sub hgi (hρi.const_mul _), integral_const_mul, hρint, mul_one]
    exact sub_self _
  obtain ⟨B,hB⟩ := hφc.bddAbove
  let b := max B 1 + 1
  have h1 : (1 : ℝ) ∈ Ioo (0 : ℝ) b :=
    ⟨zero_lt_one, lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one⟩
  have hφb : tsupport φ ⊆ Ioo 0 b :=
    fun t ht => ⟨hφs ht, lt_add_of_le_of_pos ((hB ht).trans (le_max_left _ _)) zero_lt_one⟩
  obtain ⟨ψ,hψ,hψs,hψd⟩ := hφ.exists_contDiff_deriv_eq_of_integral_eq_zero hφb hφ0
  have hψc : HasCompactSupport ψ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport ψ)
    (hψs.trans Ioo_subset_Icc_self)
  have hW := TauCeti.hasWeakLineDerivOn_intervalIntegral (hV.mono_set Ioo_subset_Ioi_self) h1
  have hEq : (∫ y, deriv ψ y • W y) = -∫ y, ψ y • V y := by
    simpa [W] using hW.integral_lineDeriv_smul_eq_neg_integral_smul ⟨ψ,hψ,hψc,hψs⟩
  rw [← hweak ψ hψ hψc (hψs.trans Ioo_subset_Ioi_self), hψd] at hEq
  have hd : deriv φ = fun t => deriv g t - m * deriv ρ t := by
    funext t
    exact (((hg.differentiable (by simp) t).hasDerivAt).sub
      (((hρ.differentiable (by simp) t).hasDerivAt).const_mul m)).deriv
  rw [hd] at hEq
  obtain ⟨hgU,hgW⟩ := hint g hg hgc hgs
  obtain ⟨hρU,hρW⟩ := hint ρ hρ hρc hρs
  simp only [φ, sub_smul, mul_smul] at hEq
  have himW : Integrable (fun y => m • ρ y • W y) := hρW.smul m
  have himU : Integrable (fun y => m • deriv ρ y • U y) := hρU.smul m
  rw [integral_sub hgW himW, integral_sub hgU himU, integral_smul, integral_smul] at hEq
  change (∫ y, lineDeriv ℝ g y 1 • U y) = -∫ y, g y • (W y - c)
  simp only [TauCeti.lineDeriv_one, smul_sub]
  rw [integral_sub hgW (hgi.smul_const c), integral_smul_const]
  change _ = -(_ - m • c)
  unfold c
  rw [smul_add]
  have hx := congrArg (fun z => -z + m • (∫ y, deriv ρ y • U y)) hEq.symm
  rw [show (∫ y, deriv g y • U y) =
      -(-( (∫ y, deriv g y • U y) - m • (∫ y, deriv ρ y • U y))) + m • (∫ y, deriv ρ y • U y) by abel]
  rw [hx]
  abel

/-- Distributional second derivative with a continuous potential on the positive half-line.
The two representatives are chosen consistently on all compact subintervals. -/
theorem selberg_regular_mode {U Q : ℝ → ℂ}
    (hU : LocallyIntegrableOn U (Ioi 0)) (hQ : ContinuousOn Q (Ioi 0))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ y, deriv (deriv φ) y • U y) = ∫ y, φ y • (Q y * U y)) :
    ∃ G H : ℝ → ℂ, U =ᵐ[volume.restrict (Ioi 0)] G ∧
      ∀ y, 0 < y → HasDerivAt G (H y) y ∧ HasDerivAt H (Q y * G y) y := by
  let V := fun y => Q y * U y
  have hV : LocallyIntegrableOn V (Ioi 0) := hU.continuousOn_mul hQ isOpen_Ioi.isLocallyClosed
  obtain ⟨c,hc⟩ := selberg_weak_first hU hV hweak
  let H := fun t => (∫ y in (1 : ℝ)..t, V y) - c
  have hH : ContinuousOn H (Ioi 0) := (selberg_primitive_cont hV).sub continuousOn_const
  obtain ⟨d,hd⟩ := selberg_weak_FTC hc
  let G := fun t => d + ∫ y in (1 : ℝ)..t, H y
  have hG : ContinuousOn G (Ioi 0) :=
    continuousOn_const.add (selberg_primitive_cont (hH.locallyIntegrableOn measurableSet_Ioi))
  refine ⟨G, H, hd, fun y hy => ⟨(selberg_primitive_deriv hH hy).const_add d, ?_⟩⟩
  have heq : H =ᶠ[𝓝 y] fun x => (∫ z in (1 : ℝ)..x, Q z * G z) - c := by
    filter_upwards [Ioi_mem_nhds hy] with x hx
    have hs : [[(1 : ℝ),x]] ⊆ Ioi 0 :=
      (convex_Ioi (0 : ℝ)).ordConnected.uIcc_subset zero_lt_one hx
    apply congrArg (· - c)
    exact intervalIntegral.integral_congr_ae_restrict
      (ae_restrict_of_ae_restrict_of_subset (uIoc_subset_uIcc.trans hs)
        (hd.mono fun t ht => congrArg (Q t * ·) ht))
  exact ((selberg_primitive_deriv (hQ.mul hG) hy).sub_const c).congr_of_eventuallyEq heq

private theorem selberg_bessel_deriv {G H : ℝ → ℂ} {a lam : ℝ} (ha : 0 < a)
    (hlam : lam < 3 / 16) {N : ℕ} [NeZero N]
    (hG : ∀ y, 0 < y → HasDerivAt G (H y) y ∧
      HasDerivAt H (((a ^ 2 - lam / y ^ 2 : ℝ) : ℂ) * G y) y)
    (t : ℝ) (ht : 0 < t) :
    let f := fun t => G (t/a) / ((N : ℂ) * (Real.sqrt (t/a) : ℂ))
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧
      (t : ℂ) ^ 2 * deriv (deriv f) t + (t : ℂ) * deriv f t -
        ((t ^ 2 + (Real.sqrt (1 / 4 - lam)) ^ 2 : ℝ) : ℂ) * f t = 0 := by
  intro f
  let R (x : ℝ) : ℂ := N * (Real.sqrt (x/a) : ℂ)
  have hRne (x : ℝ) (hx : 0 < x) : R x ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (div_pos hx ha)).ne')
  have hR (x : ℝ) (hx : 0 < x) : HasDerivAt R (R x / (2*x)) x := by
    have hu : HasDerivAt (fun z : ℝ => z/a) (1/a) x := (hasDerivAt_id' x).div_const a
    have hr := hu.sqrt (div_pos hx ha).ne'
    have hsq : (Real.sqrt (x / a)) ^ 2 = x / a := Real.sq_sqrt (div_pos hx ha).le
    have hdx : HasDerivAt (fun z => Real.sqrt (z / a)) (Real.sqrt (x/a) / (2*x)) x := by
      convert hr using 1
      field_simp [Real.sqrt_pos.mpr (div_pos hx ha)]
      nlinarith [mul_div_cancel₀ x ha.ne']
    convert hdx.ofReal_comp.const_mul (N : ℂ) using 1
    unfold R
    push_cast
    ring
  have ha' := Complex.ofReal_ne_zero.mpr ha.ne'
  have ht' := Complex.ofReal_ne_zero.mpr ht.ne'
  let D (x : ℝ) := H (x/a) / ((a : ℂ) * R x) - f x / (2 * x)
  have hd (x : ℝ) (hx : 0 < x) : HasDerivAt f (D x) x := by
    have hu : HasDerivAt (fun z : ℝ => z/a) (1/a) x := (hasDerivAt_id' x).div_const a
    have h := ((hG (x/a) (div_pos hx ha)).1.scomp x hu).div (hR x hx) (hRne x hx)
    change HasDerivAt (fun z => G (z/a) / R z)
      (H (x/a) / ((a : ℂ)*R x) - G (x/a) / R x / (2*x)) x
    convert h using 1
    · rfl
    simp only [Function.comp_apply, Complex.real_smul]
    push_cast
    field_simp [hRne x hx, Complex.ofReal_ne_zero.mpr hx.ne']
  have hu : HasDerivAt (fun z : ℝ => z/a) (1/a) t := (hasDerivAt_id' t).div_const a
  have hH := (hG (t/a) (div_pos ht ha)).2.scomp t hu
  have hz : HasDerivAt (fun z : ℝ => 2 * (z : ℂ)) 2 t := by
    simpa using (hasDerivAt_id' t).ofReal_comp.const_mul (2 : ℂ)
  have hD := (hH.div ((hR t ht).const_mul (a : ℂ)) (mul_ne_zero ha' (hRne t ht))).sub
    ((hd t ht).div hz (mul_ne_zero two_ne_zero ht'))
  have he : deriv f =ᶠ[𝓝 t] D := by
    filter_upwards [Ioi_mem_nhds ht] with x hx using (hd x hx).deriv
  have hd' := hD.congr_of_eventuallyEq (show deriv f =ᶠ[𝓝 t] D from he)
  refine ⟨(hd t ht).differentiableAt, hd'.differentiableAt, ?_⟩
  rw [hd'.deriv, (hd t ht).deriv, Real.sq_sqrt (by linarith : 0 ≤ 1 / 4 - lam)]
  simp only [D, Complex.real_smul, Function.comp_apply]
  have hft : f t = G (t/a) / R t := rfl
  rw [hft]
  push_cast
  field_simp [hRne t ht]
  ring

/-- The modified Bessel factor obtained from a positive-frequency weak mode. -/
theorem selberg_bessel_of_weak_mode {U : ℝ → ℂ} {a lam : ℝ} (ha : 0 < a)
    (hlam : lam < 3 / 16) (N : ℕ) [NeZero N]
    (hU : LocallyIntegrableOn U (Ioi 0))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 →
      (∫ y, deriv (deriv φ) y • U y) =
        ∫ y, φ y • (((a ^ 2 - lam / y ^ 2 : ℝ) : ℂ) * U y))
    (htail : IntegrableOn (fun y => ‖U y‖ ^ 2 / y ^ 2) (Ioi a⁻¹))
    (hne : ¬ ∀ᵐ y ∂volume.restrict (Ioi 0), U y = 0) :
    ∃ f : ℝ → ℂ,
      (∀ t : ℝ, 0 < t → DifferentiableAt ℝ f t) ∧
      (∀ t : ℝ, 0 < t → DifferentiableAt ℝ (deriv f) t) ∧
      (∀ t : ℝ, 0 < t → (t : ℂ) ^ 2 * deriv (deriv f) t + (t : ℂ) * deriv f t -
        ((t ^ 2 + (Real.sqrt (1 / 4 - lam)) ^ 2 : ℝ) : ℂ) * f t = 0) ∧
      IntegrableOn (fun t : ℝ => ‖f t‖ ^ 2 / t) (Ioi 1) ∧
      (∃ t : ℝ, 0 < t ∧ f t ≠ 0) ∧
      (∀ᵐ y ∂volume.restrict (Ioi 0), (N : ℂ) * ((Real.sqrt y : ℝ) : ℂ) * f (a*y) = U y) := by
  let Q : ℝ → ℂ := fun y => ((a ^ 2 - lam / y ^ 2 : ℝ) : ℂ)
  have hQ : ContinuousOn Q (Ioi 0) :=
    Complex.continuous_ofReal.comp_continuousOn (continuousOn_const.sub
      (continuousOn_const.div (continuousOn_id.pow 2) fun y hy => pow_ne_zero 2 (ne_of_gt hy)))
  obtain ⟨G, H, he, hG⟩ := selberg_regular_mode hU hQ hweak
  let f := fun t => G (t/a) / ((N : ℂ) * (Real.sqrt (t/a) : ℂ))
  have hd := selberg_bessel_deriv (N := N) (lam := lam) ha hlam hG
  have heq : ∀ᵐ y ∂volume.restrict (Ioi 0), (N : ℂ) * (Real.sqrt y : ℂ) * f (a*y) = U y := by
    filter_upwards [he, ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have hpos : 0 < y := hy'
    unfold f
    rw [mul_div_cancel_left₀ _ ha.ne', hy]
    exact mul_div_cancel₀ _ (mul_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'))
  refine ⟨f, fun t ht => (hd t ht).1, fun t ht => (hd t ht).2.1, fun t ht => (hd t ht).2.2, ?_, ?_, heq⟩
  · rw [← mul_inv_cancel₀ ha.ne', ← integrableOn_Ioi_comp_mul_left_iff _ _ ha]
    have hn : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    refine (htail.const_mul ((a * (N : ℝ) ^ 2)⁻¹)).congr ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioi_subset_Ioi (inv_pos.mpr ha).le) heq, ae_restrict_mem measurableSet_Ioi] with y hy hy'
    have hpos : 0 < y := lt_trans (inv_pos.mpr ha) hy'
    rw [← hy, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_natCast, mul_pow, mul_pow, Real.sq_sqrt hpos.le]
    field_simp
  · by_contra! h
    apply hne
    filter_upwards [heq, ae_restrict_mem measurableSet_Ioi] with y hy hy'
    rw [← hy, h _ (mul_pos ha hy'), mul_zero]

end Kontorovich.ApollonianLocalGlobal
