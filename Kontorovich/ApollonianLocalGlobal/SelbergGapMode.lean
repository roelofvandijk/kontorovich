module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapSobolevBase
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.UpperHalfPlane.ProperAction
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic

/-! A real invariant vector with vanishing positive Fourier modes is constant.
Parseval reduces this to a function of height. The lower unipotent of level
N sends each horizontal line onto a set whose heights cover an interval
starting at zero. These intervals overlap for every pair of heights. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical ComplexConjugate InnerProductSpace MatrixGroups Pointwise Real Topology
noncomputable section

private theorem selbergMode_coeff_pos (N m : ℕ) [NeZero N] (f : ℝ → ℂ) :
    fourierCoeffOn (show (0:ℝ) < N by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)) f (m:ℤ) =
      (1 / (N:ℝ)) • ∫ x in Ioc (0:ℝ) N, f x *
        Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ)) := by
  rw [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le (by positivity), sub_zero]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [fourier_coe_apply, smul_eq_mul, mul_comm]
  push_cast
  congr 2
  ring

private theorem selbergMode_coeff_neg {N : ℝ} (hN : 0 < N) (f : ℝ → ℂ)
    (hf : ∀ᵐ x ∂volume.restrict (Ioc 0 N), conj (f x) = f x) (m : ℤ) :
    fourierCoeffOn hN f (-m) = conj (fourierCoeffOn hN f m) := by
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
    intervalIntegral.integral_of_le hN.le, intervalIntegral.integral_of_le hN.le,
    Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal, ← integral_conj]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hf] with x hx
  rw [smul_eq_mul, smul_eq_mul, map_mul, hx, neg_neg, fourier_neg, starRingEnd_self_apply]

private theorem selbergMode_flat {N : ℝ} (hN : 0 < N) (f : ℝ → ℂ)
    (hf : MemLp f 2 (volume.restrict (Ioc 0 N)))
    (hz : ∀ m : ℤ, m ≠ 0 → fourierCoeffOn hN f m = 0) :
    ∀ᵐ x ∂volume.restrict (Ioc 0 N), f x = fourierCoeffOn hN f 0 := by
  let c := fourierCoeffOn hN f 0
  have hc : MemLp (fun _ : ℝ => c) 2 (volume.restrict (Ioc 0 N)) := memLp_const _
  have hL := hf.sub hc
  have hzero (n : ℤ) : fourierCoeffOn hN (f - fun _ => c) n = 0 := by
    have hc' : fourierCoeffOn hN (fun _ => c) n = (Pi.single (0:ℤ) c : ℤ → ℂ) n := by
      let : Fact (0 < N - 0) := ⟨by linarith⟩
      rw [fourierCoeffOn]
      exact congrFun (fourierCoeff_const (T := N-0) c) n
    have hint (g : ℝ → ℂ) (hg : MemLp g 2 (volume.restrict (Ioc 0 N))) :
        IntegrableOn (fun x : ℝ => fourier (-n) (x : AddCircle (N - 0)) • g x) (Ioc 0 N) := by
      refine (hg.integrable (by norm_num)).norm.mono' ?_ ?_
      · exact (Continuous.aestronglyMeasurable (by fun_prop : Continuous
          (fun x : ℝ => fourier (-n) (x : AddCircle (N - 0))))).smul hg.aestronglyMeasurable
      · filter_upwards with x
        rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    have hsub : fourierCoeffOn hN (f - fun _ => c) n =
        fourierCoeffOn hN f n - fourierCoeffOn hN (fun _ => c) n := by
      simp only [fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hN.le,
        Pi.sub_apply, smul_sub, integral_sub (hint f hf) (hint _ hc)]
    rw [hsub, hc', Pi.single_apply]
    by_cases hn : n = 0
    · simp [hn, c]
    · simp [hn, hz n hn]
  have hparse := tsum_sq_fourierCoeffOn hN hL
  simp only [hzero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, tsum_zero, sub_zero, smul_eq_mul, intervalIntegral.integral_of_le hN.le] at hparse
  have hval := (mul_eq_zero.mp hparse.symm).resolve_left (inv_ne_zero hN.ne')
  have hvan := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) ((memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL)).mp hval
  filter_upwards [hvan] with x hx
  simpa [Pi.sub_apply, sub_eq_zero, c] using hx

private theorem selbergMode_flat_R {N : ℝ} (hN : 0 < N) (f : ℝ → ℂ) (c : ℂ)
    (hf : Function.Periodic f N)
    (h : ∀ᵐ x ∂volume.restrict (Ioc 0 N), f x = c) : ∀ᵐ x ∂volume, f x = c := by
  have hh (k : ℤ) : ∀ᵐ x ∂volume, x + k • N ∈ Ioc 0 N → f (x + k • N) = c :=
    (measurePreserving_add_right volume (k • N)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' measurableSet_Ioc).mp h)
  filter_upwards [ae_all_iff.mpr hh] with x hx
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc hN x 0
  rw [zero_add] at hk
  rw [← (hf.zsmul k) x]
  exact hx k hk

private theorem selbergMode_heights {N y : ℝ} (hN : 0 < N) (hy : 0 < y)
    (c : ℝ → ℂ)
    (h : ∀ᵐ x : ℝ, c y = c (y / ((N*x+1)^2 + (N*y)^2))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 (y / (N*y)^2)), c y = c t := by
  let F (x : ℝ) := y / ((N*x+1)^2 + (N*y)^2)
  have hdiff : Differentiable ℝ F := by
    intro x
    unfold F
    fun_prop (disch := positivity)
  have hzero : volume (F '' {x : ℝ | ¬ c y = c (F x)}) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      hdiff.differentiableOn (ae_iff.mp h)
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [compl_mem_ae_iff.mpr hzero] with t ht ht'
  have ht0 := ht'.1
  have hty := (lt_div_iff₀ (by positivity : 0 < (N*y)^2)).mp ht'.2
  have hr : 0 ≤ y / t - (N*y)^2 := sub_nonneg.mpr ((le_div_iff₀ ht0).mpr (by linarith))
  let x := (Real.sqrt (y/t-(N*y)^2)-1)/N
  have hx : F x = t := by
    have hnx : N*x+1 = Real.sqrt (y/t-(N*y)^2) := by
      unfold x
      field_simp
      ring
    unfold F
    rw [hnx, Real.sq_sqrt hr, sub_add_cancel]
    field_simp
  by_contra hn
  exact ht ⟨x, by simpa [hx] using hn, hx⟩

private theorem selbergMode_constant {N : ℝ} (hN : 0 < N) (c : ℝ → ℂ)
    (h : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ x : ℝ, c y = c (y / ((N*x+1)^2 + (N*y)^2))) :
    ∃ C : ℂ, ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), c y = C := by
  have hh := h.and (ae_restrict_mem (μ := volume) measurableSet_Ioi)
  have : NeZero (volume.restrict (Ioi (0 : ℝ))) :=
    ⟨(not_congr Measure.restrict_eq_zero).mpr (by simp)⟩
  obtain ⟨z,hz,hz'⟩ := hh.exists
  refine ⟨c z, ?_⟩
  filter_upwards [hh] with y hy
  have hy0 : 0 < y := hy.2
  have hz0 : 0 < z := hz'
  let a := min (y / (N*y)^2) (z / (N*z)^2)
  have ha : 0 < a := by unfold a; positivity
  have : NeZero (volume.restrict (Ioo 0 a)) := ⟨(not_congr Measure.restrict_eq_zero).mpr
    (by rw [Real.volume_Ioo]; exact (ENNReal.ofReal_pos.mpr (by linarith)).ne')⟩
  have h1 : ∀ᵐ t ∂volume.restrict (Ioo 0 a), c y = c t := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (min_le_left _ _)) le_rfl)
    (selbergMode_heights hN hy0 c hy.1)
  have h2 : ∀ᵐ t ∂volume.restrict (Ioo 0 a), c z = c t := ae_mono (Measure.restrict_mono (Ioo_subset_Ioo le_rfl (min_le_right _ _)) le_rfl)
    (selbergMode_heights hN hz0 c hz)
  obtain ⟨t, hty, htz⟩ := (show ∀ᵐ t ∂volume.restrict (Ioo 0 a), c y = c t ∧ c z = c t from h1.and h2).exists
  exact hty.trans htz.symm

private theorem selbergMode_chart (p : ℝ × ℝ → Prop) :
    (∀ᵐ z : ℍ, p (ofUHP z)) ↔ ∀ᵐ w ∂(volume : Measure (ℝ × ℝ)).restrict upperHalfPlaneSet, p w := by
  let ρ (z : ℍ) : ENNReal := ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2)
  have hρ : Measurable ρ := by
    have hmeas : Measurable (fun z : ℍ => ENNReal.ofReal ((1 / z.im) ^ 2)) :=
      (ENNReal.continuous_ofReal.comp
        ((continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero).pow 2)).measurable
    convert hmeas using 1
    ext z
    rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]
    congr 1
  have hpos : {z | ρ z ≠ 0} = univ := by
    ext z
    have hn : (NNReal.mk z.im z.im_pos.le) ≠ 0 := by
      intro h; exact z.im_ne_zero (congrArg NNReal.toReal h)
    exact iff_of_true (ENNReal.coe_ne_zero.mpr (pow_ne_zero _ (div_ne_zero one_ne_zero hn))) (mem_univ _)
  have hme : MeasurableEmbedding ofUHP :=
    Complex.measurableEquivRealProd.measurableEmbedding.comp UpperHalfPlane.measurableEmbedding_coe
  have hmp : (volume.comap UpperHalfPlane.coe).map ofUHP =
      (volume : Measure (ℝ × ℝ)).restrict upperHalfPlaneSet := by
    have he : ofUHP = Complex.measurableEquivRealProd ∘ UpperHalfPlane.coe := rfl
    rw [he, ← Measure.map_map Complex.measurableEquivRealProd.measurable UpperHalfPlane.measurable_coe,
      UpperHalfPlane.measurableEmbedding_coe.map_comap]
    have hr : range UpperHalfPlane.coe = Complex.measurableEquivRealProd ⁻¹' upperHalfPlaneSet := by
      ext z
      exact ⟨by rintro ⟨w,rfl⟩; exact w.im_pos, fun h => ⟨⟨z,h⟩,rfl⟩⟩
    rw [hr]
    exact (Complex.volume_preserving_equiv_real_prod.restrict_preimage
      (show MeasurableSet upperHalfPlaneSet by exact measurableSet_lt measurable_const measurable_snd)).map_eq
  rw [UpperHalfPlane.volume_def, ae_withDensity_iff_ae_restrict hρ, hpos,
    Measure.restrict_univ, ← hmp, hme.ae_map_iff]

private theorem selbergMode_chart_ae (p : ℝ × ℝ → Prop) (h : ∀ᵐ z : ℍ, p (ofUHP z)) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ x : ℝ, p (x,y) := by
  have hp := (selbergMode_chart p).mp h
  have he : upperHalfPlaneSet = univ ×ˢ Ioi (0 : ℝ) := by ext x; simp [upperHalfPlaneSet]
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] at hp
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hp)

private theorem selbergMode_chart_of_ae (p : ℝ × ℝ → Prop) (hm : MeasurableSet {w | p w})
    (h : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ᵐ x : ℝ, p (x,y)) :
    ∀ᵐ z : ℍ, p (ofUHP z) := by
  apply (selbergMode_chart p).mpr
  have he : upperHalfPlaneSet = univ ×ˢ Ioi (0 : ℝ) := by ext x; simp [upperHalfPlaneSet]
  rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have ha : ∀ᵐ w ∂(volume.restrict (Ioi (0 : ℝ))).prod (volume : Measure ℝ), p w.swap :=
    (Measure.ae_prod_iff_ae_ae (measurable_swap hm)).mpr h
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha

private theorem selbergMode_invariant_constant (N : ℕ) [NeZero N]
    (F : ℍ → ℂ) (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z)
    (c : ℝ → ℂ) (h : ∀ᵐ z : ℍ, F z = c z.im) :
    ∃ C : ℂ, ∀ᵐ z : ℍ, F z = C := by
  let g : SL(2, ℤ) := ⟨!![1, 0; (N:ℤ), 1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [g]
  let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
    Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
  have hg' : ∀ᵐ z : ℍ, F (g • z) = c (g • z).im :=
    (measurePreserving_smul gR (volume : Measure ℍ)).quasiMeasurePreserving.ae h
  have hline : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ x : ℝ, c y = c (y / (((N:ℝ)*x+1)^2 + (N*y)^2)) := by
    apply selbergMode_chart_ae (fun w => c w.2 = c (w.2 / (((N:ℝ)*w.1+1)^2 + (N*w.2)^2)))
    filter_upwards [h, hg'] with z hz hz'
    rw [hinv g hg z, hz] at hz'
    have hm := congrArg Prod.snd (mobiusAct_ofUHP g z)
    simp [ofUHP, mobiusAct, mobiusDenom, g] at hm
    exact hz'.trans (congrArg c hm.symm)
  obtain ⟨C,hC⟩ := selbergMode_constant (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N) : (0:ℝ) < N) c hline
  have hcz : ∀ᵐ z : ℍ, c z.im = C := by
    apply (selbergMode_chart (fun w => c w.2 = C)).mpr
    have he : upperHalfPlaneSet = univ ×ˢ Ioi (0 : ℝ) := by ext x; simp [upperHalfPlaneSet]
    rw [he, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact Measure.quasiMeasurePreserving_snd.ae hC
  exact ⟨C, (h.and hcz).mono fun _ hz => hz.1.trans hz.2⟩

private theorem selbergMode_periodic (N : ℕ) (F : ℍ → ℂ)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z)
    (y : ℝ) (hy : 0 < y) : Function.Periodic (fun x : ℝ => F ⟨⟨x,y⟩,hy⟩) (N:ℝ) := by
  let g : SL(2, ℤ) := ⟨!![1, (N:ℤ); 0, 1], by simp [Matrix.det_fin_two]⟩
  have hg : g ∈ CongruenceSubgroup.Gamma N := by
    rw [CongruenceSubgroup.Gamma_mem]
    simp [g]
  intro x
  have he : g • (⟨⟨x,y⟩,hy⟩ : ℍ) = ⟨⟨x+N,y⟩,hy⟩ := by
    have hm := mobiusAct_ofUHP g ⟨⟨x,y⟩,hy⟩
    apply UpperHalfPlane.ext
    apply Complex.ext
    · simpa [ofUHP, mobiusAct, mobiusDenom, g] using congrArg Prod.fst hm.symm
    · simpa [ofUHP, mobiusAct, mobiusDenom, g] using congrArg Prod.snd hm.symm
  exact (congrArg F he.symm).trans (hinv g hg ⟨⟨x,y⟩,hy⟩)

private theorem selbergMode_slice_measurable (F : ℍ → ℂ) (hF : Measurable F) :
    Measurable (fun p : ℝ × ℝ => if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0) := by
  let G (p : ℝ × ℝ) : ℍ := if hy : 0 < p.2 then ⟨⟨p.1,p.2⟩,hy⟩ else default
  have hG : Measurable G := by
    apply UpperHalfPlane.measurableEmbedding_coe.measurable_comp_iff.mp
    have he : UpperHalfPlane.coe ∘ G = fun p : ℝ × ℝ =>
        if 0 < p.2 then Complex.mk p.1 p.2 else (↑(default : ℍ) : ℂ) := by
      funext p; simp only [Function.comp_apply, G]; split <;> rfl
    rw [he]
    exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
      Complex.measurableEquivRealProd.symm.measurable measurable_const
  have he : (fun p : ℝ × ℝ => if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0) =
      fun p => if 0 < p.2 then F (G p) else 0 := by
    funext p; simp only [G]; split <;> simp_all
  rw [he]
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd) (hF.comp hG) measurable_const

/-- A nonconstant real vector invariant by Γ(N) has a positive frequency whose
horizontal coefficient does not vanish almost everywhere. -/
theorem selberg_exists_positive_mode (N : ℕ) [NeZero N] (F : ℍ → ℂ) (hF : Measurable F)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z)
    (hre : ∀ᵐ z : ℍ, conj (F z) = F z)
    (hL : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), MemLp
      (fun x : ℝ => if hy : 0 < y then F ⟨⟨x,y⟩,hy⟩ else 0) 2 (volume.restrict (Ioc 0 (N:ℝ))))
    (hnc : ¬ ∃ C : ℂ, ∀ᵐ z : ℍ, F z = C) :
    ∃ m : ℕ, 1 ≤ m ∧ ¬ ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x in Ioc (0 : ℝ) N,
        (if hy : 0 < y then F ⟨⟨x, y⟩, hy⟩ else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ))) = 0 := by
  by_contra hn
  let G (p : ℝ × ℝ) := if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0
  let f (y x : ℝ) := G (x,y)
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hz : ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), ∀ m : ℕ, 1 ≤ m →
      fourierCoeffOn hN (f y) (m:ℤ) = 0 := by
    refine ae_all_iff.mpr fun m => ae_all_iff.mpr fun hm => ?_
    have h := not_not.mp (fun h => hn ⟨m,hm,h⟩)
    filter_upwards [h] with y hy
    rw [selbergMode_coeff_pos]
    exact (congrArg (fun z : ℂ => (1 / (N:ℝ)) • z) hy).trans (smul_zero _)
  have hG : Measurable G := selbergMode_slice_measurable F hF
  let c (y : ℝ) := fourierCoeffOn hN (f y) 0
  have hc : Measurable c := by
    have hc' : c = fun y : ℝ => (1/(N:ℝ)) • ∫ x in Ioc (0:ℝ) N, G (x,y) := by
      funext y
      simp [c, fourierCoeffOn_eq_integral, intervalIntegral.integral_of_le hN.le, f]
    rw [hc']
    exact (measurable_const (a := 1/(N:ℝ))).smul (hG.stronglyMeasurable.integral_prod_left' (μ :=
      volume.restrict (Ioc (0:ℝ) N))).measurable
  have hGF (z : ℍ) : G (ofUHP z) = F z := by
    unfold G ofUHP
    rw [dite_eq_left z.im_pos]
    congr 1
  have hr := selbergMode_chart_ae (fun w => conj (G w) = G w) (by
    filter_upwards [hre] with z h
    simpa only [hGF] using h)
  apply hnc
  apply selbergMode_invariant_constant N F hinv c
  have h := selbergMode_chart_of_ae (fun p => G p = c p.2)
    (measurableSet_eq_fun hG (hc.comp measurable_snd)) (by
      filter_upwards [hz, hL, hr, ae_restrict_mem (μ := volume) measurableSet_Ioi] with y hzy hLy hry hy
      have hy' : 0 < y := hy
      have hp : Function.Periodic (f y) (N:ℝ) := by
        simpa [f, G, hy'] using selbergMode_periodic N F hinv y hy'
      refine selbergMode_flat_R hN (f y) (c y) hp (selbergMode_flat hN (f y) hLy ?_)
      intro m hm
      cases m with
      | ofNat n => exact hzy n (Nat.pos_of_ne_zero (fun hn => hm (by rw [hn]; rfl)))
      | negSucc n =>
        rw [show Int.negSucc n = -((n+1:ℕ):ℤ) by omega, selbergMode_coeff_neg hN (f y)
          (ae_restrict_of_ae hry), hzy (n+1) (by omega), map_zero])
  filter_upwards [h] with z hz'
  rw [hGF] at hz'
  exact hz'

private theorem selbergMode_nonconstant {N : ℕ} [NeZero N] (u : SobH N)
    (hu : (⟪u, gramM N u⟫_ℂ).re = 1) (F : ℍ → ℂ) (he : F =ᵐ[hypMeas N] u.1 0) :
    ¬ ∃ C : ℂ, ∀ᵐ z : ℍ, F z = C := by
  rintro ⟨C,hC⟩
  have ha : ∀ᵐ z ∂hypMeas N, (u.1 0) z = C :=
    (he.and (ae_restrict_of_ae hC)).mono fun _ hz => hz.1.symm.trans hz.2
  have hclosed : IsClosed {v : AmbH N | ⟪u.1 0, v 0⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner (PiLp.continuous_apply 2 _ 0)) continuous_const
  have hsub : (testSubmodule N : Set (AmbH N)) ⊆ {v : AmbH N | ⟪u.1 0, v 0⟫_ℂ = 0} := by
    rintro v ⟨w,hw,rfl⟩
    change ⟪u.1 0, (isTestFn_memLp hw).1.toLp _⟫_ℂ = 0
    rw [L2.inner_def]
    calc
      _ = ∫ z, w (ofUHP z) * conj C ∂hypMeas N := by
        refine integral_congr_ae ?_
        filter_upwards [ha, (isTestFn_memLp hw).1.coeFn_toLp] with z hz hz'
        rw [hz, hz', RCLike.inner_apply]
      _ = 0 := by rw [integral_mul_const, show (∫ z, w (ofUHP z) ∂hypMeas N) = 0 from hw.2.2.2, zero_mul]
  have h0 : ⟪u.1 0, u.1 0⟫_ℂ = 0 := closure_minimal hsub hclosed u.2
  rw [inner_gramM, h0] at hu
  norm_num at hu

private instance selbergMode_count : Countable SL(2, ℤ) :=
  Function.Injective.countable
    (f := fun g : SL(2, ℤ) => ((g 0 0, g 0 1), (g 1 0, g 1 1)))
    (fun g₁ g₂ h => by
      ext i j; fin_cases i <;> fin_cases j <;> simp_all [Prod.mk.injEq])

private instance selbergMode_cont : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact continuous_const_smul gR

private instance selbergMode_inv : SMulInvariantMeasure SL(2, ℤ) ℍ volume where
  measure_preimage_smul g _ hs := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact SMulInvariantMeasure.measure_preimage_smul gR hs

private instance selbergMode_sub_inv (H : Subgroup SL(2, ℤ)) : SMulInvariantMeasure H ℍ volume where
  measure_preimage_smul g _ hs :=
    SMulInvariantMeasure.measure_preimage_smul (g : SL(2, ℤ)) hs

private instance selbergMode_sub_meas (H : Subgroup SL(2, ℤ)) : MeasurableConstSMul H ℍ where
  measurable_const_smul g := (continuous_const_smul (g : SL(2, ℤ))).measurable

private theorem selbergMode_real {N : ℕ} [NeZero N] (h4 : 4 ∣ N) (u : SobH N)
    (hu : starAmb N u.1 = u.1)
    (F : ℍ → ℂ) (he : F =ᵐ[hypMeas N] u.1 0)
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z) :
    ∀ᵐ z : ℍ, conj (F z) = F z := by
  have h : Complex.conjCLE.toContinuousLinearMap.compLp (u.1 0) = u.1 0 :=
    congrArg (fun x : AmbH N => x 0) hu
  have hcoe := Complex.conjCLE.toContinuousLinearMap.coeFn_compLp (u.1 0)
  rw [h] at hcoe
  have hf : ∀ᵐ z ∂hypMeas N, conj (F z) = F z := by
    filter_upwards [he, hcoe] with z hz hz'
    rw [hz]
    exact hz'.symm
  have hγ (γ : CongruenceSubgroup.Gamma N) : ∀ᵐ z : ℍ,
      γ • z ∈ fundDom N → conj (F (γ • z)) = F (γ • z) :=
    (measurePreserving_smul γ (volume : Measure ℍ)).quasiMeasurePreserving.ae
      ((ae_restrict_iff' (measurableSet_fundDom N)).mp hf)
  filter_upwards [(isFundamentalDomain_fundDom N h4).ae_covers, ae_all_iff.mpr hγ] with z hz h
  obtain ⟨γ,hz⟩ := hz
  simpa only [show F (γ • z) = F z from hinv γ γ.property z] using h γ hz

private theorem selbergMode_overlap (N : ℕ) {K : Set ℍ} (hK : IsCompact K) :
    {g : CongruenceSubgroup.Gamma N | (g • K ∩ K).Nonempty}.Finite := by
  let φ : SL(2,ℤ) →* SL(2,ℝ) := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)
  let e (g : CongruenceSubgroup.Gamma N) : φ.range := ⟨φ g.val, g.val, rfl⟩
  have he : Function.Injective e := by
    intro g g' h
    apply Subtype.ext
    have hφ : Topology.IsClosedEmbedding φ := Real.isClosedEmbedding_intCast.specialLinearGroup_map
    apply hφ.injective
    exact congrArg Subtype.val h
  have hf : {g : φ.range | (g • K ∩ K).Nonempty}.Finite :=
    properlyDiscontinuousSMul_iff.mp (by unfold φ; infer_instance) hK hK
  exact hf.preimage he.injOn

/-- Finite overlap converts quotient integrability to local integrability upstairs. -/
theorem selberg_integrable_on_compact {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (F : ℍ → ℝ) (hF : Measurable F) (hint : Integrable F (hypMeas N))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z)
    {K : Set ℍ} (hK : IsCompact K) : IntegrableOn F K := by
  let D := (selbergMode_overlap N hK).toFinset
  let f (z : ℍ) := K.indicator (fun w => ‖F w‖ₑ) z
  have hf : Measurable f := hF.eNorm.indicator hK.measurableSet
  have hsum (z : ℍ) : (∑' g : CongruenceSubgroup.Gamma N, f (g • z)) ≤ (D.card:ENNReal) * ‖F z‖ₑ := by
    by_cases h : ∃ γ : CongruenceSubgroup.Gamma N, γ • z ∈ K
    · obtain ⟨γ,hγ⟩ := h
      rw [← (Equiv.mulRight γ).tsum_eq (fun g : CongruenceSubgroup.Gamma N => f (g • z))]
      have hout (g : CongruenceSubgroup.Gamma N) (hg : g ∉ D) : f ((g * γ) • z) = 0 := by
        apply indicator_of_notMem
        intro hmem
        apply hg
        exact (selbergMode_overlap N hK).mem_toFinset.mpr
          ⟨(g * γ) • z, ⟨γ • z, hγ, (mul_smul g γ z).symm⟩, hmem⟩
      change (∑' g : CongruenceSubgroup.Gamma N, f ((g * γ) • z)) ≤ _
      rw [tsum_eq_sum (s := D) hout]
      calc
        _ ≤ ∑ _g ∈ D, ‖F z‖ₑ := Finset.sum_le_sum fun g _ => by
          change f ((g * γ) • z) ≤ _
          unfold f
          rw [Set.indicator]
          split
          · exact le_of_eq (congrArg (fun w => ‖w‖ₑ) (hinv _ (g * γ).property z))
          · exact zero_le
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    · have hzero (g : CongruenceSubgroup.Gamma N) : f (g • z) = 0 :=
        indicator_of_notMem (fun hg => h ⟨g,hg⟩) _
      simp [hzero]
  refine ⟨hF.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← lintegral_indicator hK.measurableSet]
  change ∫⁻ z, f z < ⊤
  rw [(isFundamentalDomain_fundDom N h4).lintegral_eq_tsum'',
    ← lintegral_tsum (f := fun (g : CongruenceSubgroup.Gamma N) z => f (g • z)) (fun g : CongruenceSubgroup.Gamma N =>
      (hf.comp (measurable_const_smul g)).aemeasurable)]
  exact (lintegral_mono hsum).trans_lt (by
    rw [lintegral_const_mul _ hF.eNorm]
    exact ENNReal.mul_lt_top (by simp) hint.2)

private theorem selbergMode_L2 {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (F : ℍ → ℂ) (hF : Measurable F) (hint : MemLp F 2 (hypMeas N))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z) :
    ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)), MemLp
      (fun x : ℝ => if hy : 0 < y then F ⟨⟨x,y⟩,hy⟩ else 0) 2 (volume.restrict (Ioc 0 (N:ℝ))) := by
  let G (p : ℝ × ℝ) := if hy : 0 < p.2 then F ⟨⟨p.1,p.2⟩,hy⟩ else 0
  have hG : Measurable G := selbergMode_slice_measurable F hF
  have hs (n : ℕ) : ∀ᵐ y : ℝ, y ∈ Icc (((n:ℝ)+1)⁻¹) (n+1) →
      MemLp (fun x => G (x,y)) 2 (volume.restrict (Ioc 0 (N:ℝ))) := by
    let s := Icc (0:ℝ) N ×ˢ Icc (((n:ℝ)+1)⁻¹) (n+1)
    have hpos (p : ℝ × ℝ) (hp : p ∈ s) : 0 < p.2 := lt_of_lt_of_le (by positivity) hp.2.1
    let K := ofUHP ⁻¹' s
    have hc : IsCompact K := by
      let g (p : s) : ℍ := ⟨⟨p.val.1,p.val.2⟩, hpos _ p.property⟩
      have hgc : Continuous g := by
        apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
        exact Complex.equivRealProdCLM.symm.continuous.comp continuous_subtype_val
      have hK : K = range g := by
        ext z
        constructor
        · intro hz
          refine ⟨⟨ofUHP z,hz⟩, ?_⟩
          apply UpperHalfPlane.ext
          apply Complex.ext <;> rfl
        · rintro ⟨p,rfl⟩
          exact p.property
      rw [hK]
      have : CompactSpace s := isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
      exact isCompact_range hgc
    have hS : ofUHP '' K = s := by
      ext p
      refine ⟨by rintro ⟨z,hz,rfl⟩; exact hz, fun hp => ⟨⟨⟨p.1,p.2⟩,hpos p hp⟩,hp,rfl⟩⟩
    have hKint := selberg_integrable_on_compact h4 (fun z => ‖F z‖ ^ 2) (hF.norm.pow_const 2)
      ((memLp_two_iff_integrable_sq_norm hint.aestronglyMeasurable).mp hint)
      (fun γ hγ z => by rw [hinv γ hγ]) hc
    have hKvol : (volume : Measure ℍ).restrict K =
        ((volume.comap UpperHalfPlane.coe).restrict K).withDensity
          fun z => ↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) := by
      rw [UpperHalfPlane.volume_def, restrict_withDensity hc.measurableSet]
    rw [IntegrableOn, hKvol] at hKint
    have hdens_meas : Measurable (fun z : ℍ => (↑((1 / NNReal.mk z.im z.im_pos.le : NNReal) ^ 2) : ENNReal)) := by
      have hmeas : Measurable (fun z : ℍ => ENNReal.ofReal ((1 / z.im) ^ 2)) :=
        (ENNReal.continuous_ofReal.comp
          ((continuous_const.div UpperHalfPlane.continuous_im fun z => z.im_ne_zero).pow 2)).measurable
      convert hmeas using 1; ext z
      rw [ENNReal.ofReal_eq_coe_nnreal (sq_nonneg _)]; congr 1
    have h2 := (integrable_withDensity_iff_integrable_smul₀' hdens_meas.aemeasurable
      (Filter.Eventually.of_forall fun z => ENNReal.coe_lt_top)).mp hKint
    have hmp : MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
        (volume.restrict (Set.range UpperHalfPlane.coe)) :=
      ⟨UpperHalfPlane.measurable_coe, by rw [UpperHalfPlane.measurableEmbedding_coe.map_comap]⟩
    have h3 : IntegrableOn (fun z : ℂ => if hz : 0 < z.im then ((z.im ^ 2)⁻¹ : ℝ) • ‖F ⟨z,hz⟩‖ ^ 2 else 0)
        (UpperHalfPlane.coe '' K) volume := by
      rw [IntegrableOn, ← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
        ← (hmp.restrict_image_emb UpperHalfPlane.measurableEmbedding_coe K).integrable_comp_emb
          UpperHalfPlane.measurableEmbedding_coe]
      exact h2.congr (Filter.Eventually.of_forall fun z => by simp [z.im_pos, one_div])
    have h4' : Integrable (fun p : ℝ × ℝ => (p.2 ^ 2)⁻¹ • ‖G p‖ ^ 2)
        ((volume.restrict (Icc (0:ℝ) N)).prod (volume.restrict (Icc (((n:ℝ)+1)⁻¹) (n+1)))) := by
      rw [Measure.prod_restrict]
      change Integrable _ (volume.restrict s)
      rw [← hS]
      have heq : ofUHP '' K = Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' K) := by
        ext p; simp [ofUHP, Set.mem_image]
      change Integrable _ (volume.restrict (ofUHP '' K))
      rw [heq, ← (Complex.volume_preserving_equiv_real_prod.restrict_image_emb
        Complex.measurableEquivRealProd.measurableEmbedding _).integrable_comp_emb
        Complex.measurableEquivRealProd.measurableEmbedding]
      exact h3.congr (Filter.Eventually.of_forall fun z => by simp [G]; split <;> simp)
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [h4'.prod_left_ae, ae_restrict_mem (μ := volume) measurableSet_Icc] with y hy hy'
    have h0 : 0 < y := lt_of_lt_of_le (by positivity) hy'.1
    have hi := hy.smul (y ^ 2)
    apply (memLp_two_iff_integrable_sq_norm (hG.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable).mpr
    apply Integrable.mono_measure _ (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
    exact hi.congr (Filter.Eventually.of_forall fun x => by simp [Pi.smul_apply, h0.ne'])
  rw [ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [ae_all_iff.mpr hs] with y hy hy0
  have hy' : 0 < y := hy0
  obtain ⟨n,hn⟩ := exists_nat_gt (max y y⁻¹)
  exact hy n ⟨(inv_le_comm₀ (by positivity) hy').mpr (by linarith [le_max_right y y⁻¹]),
    by linarith [le_max_left y y⁻¹]⟩

/-- Positive horizontal frequency for the real Rayleigh minimizer.
The extension data are `extendGamma_ae`, `extendGamma_measurable` and
`extendGamma_invariant` for the chosen fundamental domain. -/
theorem selberg_positive_mode_of_minimizer {N : ℕ} [NeZero N] (h4 : 4 ∣ N)
    (u : SobH N) (hu : (⟪u, gramM N u⟫_ℂ).re = 1) (hreal : starAmb N u.1 = u.1)
    (he : extendGamma N (u.1 0) =ᵐ[hypMeas N] u.1 0)
    (hF : Measurable (extendGamma N (u.1 0)))
    (hinv : ∀ γ : CongruenceSubgroup.Gamma N, ∀ z : ℍ,
      extendGamma N (u.1 0) ((γ : SL(2,ℤ)) • z) = extendGamma N (u.1 0) z) :
    ∃ m : ℕ, 1 ≤ m ∧ ¬ ∀ᵐ y ∂volume.restrict (Ioi (0 : ℝ)),
      (∫ x in Ioc (0 : ℝ) N,
        (if hy : 0 < y then extendGamma N (u.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
          Complex.exp (-2 * Real.pi * Complex.I * (((m:ℝ) / N : ℝ) : ℂ) * (x:ℂ))) = 0 := by
  let F := extendGamma N (u.1 0)
  have hi : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ z : ℍ, F (γ • z) = F z :=
    fun γ hγ => hinv ⟨γ,hγ⟩
  exact selberg_exists_positive_mode N F hF hi (selbergMode_real h4 u hreal F he hi)
    (selbergMode_L2 h4 F hF ((Lp.memLp _).ae_eq he.symm) hi)
    (selbergMode_nonconstant u hu F he)
end
end Kontorovich.ApollonianLocalGlobal
