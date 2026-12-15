module

public import Kontorovich.ApollonianLocalGlobal.SelbergGapData
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-! Absolute majorants for the Selberg Poincaré family used in Appendix A.
On every standard tile, the imaginary part for a nonhorizontal bottom
row is bounded by a product of two one-dimensional weights. The two
horizontal rows are controlled by the seed's exponential factor. -/

@[expose] public section
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open Complex Filter MeasureTheory Set UpperHalfPlane
open scoped BigOperators Classical InnerProductSpace MatrixGroups Pointwise Real Topology

private instance : ContinuousConstSMul SL(2, ℤ) ℍ where
  continuous_const_smul g := by
    let gR : Matrix.GeneralLinearGroup (Fin 2) ℝ :=
      Matrix.SpecialLinearGroup.toGL (g.map (Int.castRingHom ℝ))
    exact continuous_const_smul gR

private def selbergWeight (b : ℝ) (n : ℤ) : ℝ := 1 / (|(n : ℝ)| + 1) ^ b

private lemma selbergWeight_sum {b : ℝ} (hb : 1 < b) :
    Summable (fun p : ℤ × ℤ => selbergWeight b p.1 * selbergWeight b p.2) := by
  have hw : Summable (selbergWeight b) := by
    have hs := (Real.summable_one_div_nat_add_rpow 1 b).mpr hb
    apply Summable.of_nat_of_neg
    · simpa only [selbergWeight, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)),
        abs_of_nonneg (add_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)) zero_le_one)] using hs
    · simpa only [selbergWeight, Int.cast_neg, abs_neg, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)),
        abs_of_nonneg (add_nonneg (Nat.cast_nonneg _ : 0 ≤ (_ : ℝ)) zero_le_one)] using hs
  have hpos : 0 ≤ selbergWeight b := by intro n; unfold selbergWeight; positivity
  exact hw.mul_of_nonneg hw hpos hpos

private lemma selbergSeed_bound {b a : ℝ} (hb : 1 < b) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ y : ℝ, 0 < y → y ^ b * Real.exp (-a*y) ≤ B := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b a ha).eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max 1 (|R| ^ b), zero_le_one.trans (le_max_left _ _), ?_⟩
  intro y hy
  by_cases h : R ≤ y
  · exact (hR y h).le.trans (le_max_left _ _)
  · have h' : y ≤ |R| := (lt_of_not_ge h).le.trans (le_abs_self _)
    exact le_trans (mul_le_of_le_one_right (Real.rpow_nonneg hy.le _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) hy.le)))
      ((Real.rpow_le_rpow hy.le h' (zero_le_one.trans hb.le)).trans (le_max_right _ _))

private lemma selbergRow_bound (z : ℍ) (hz : z ∈ ModularGroup.fdo)
    (c d : ℤ) (hc : c ≠ 0) :
    z.im * ((|(c : ℝ)| + 1) * (|(d : ℝ)| + 1)) ≤
      10 * ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ ^ 2 := by
  have hy : 1 / 2 ≤ z.im := by
    nlinarith [ModularGroup.three_lt_four_mul_im_sq_of_mem_fdo hz, z.im_pos]
  have hx : |z.re| ≤ 1 / 2 := hz.2.le
  have hc' : (1 : ℝ) ≤ |(c : ℝ)| := by
    have h : (1 : ℤ) ≤ |c| := Int.add_one_le_of_lt (abs_pos.mpr hc)
    exact_mod_cast h
  let u := |(c : ℝ)| * z.im
  let v := |(c : ℝ) * z.re + (d : ℝ)|
  have hu : 1 / 2 ≤ u := hy.trans (le_mul_of_one_le_left z.im_pos.le hc')
  have hd : |(d : ℝ)| ≤ v + u := by
    have h := abs_sub ((c : ℝ) * z.re + (d : ℝ)) ((c : ℝ) * z.re)
    rw [add_sub_cancel_left, abs_mul] at h
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hx.trans hy) (abs_nonneg _)))
  have he : ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ ^ 2 = v^2 + u^2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    dsimp [v,u]
    rw [sq_abs, mul_pow, sq_abs]
    simp [Complex.mul_re, Complex.mul_im, sq] ; ring
  rw [he]
  calc
    _ = ((|(c : ℝ)| + 1) * z.im) * (|(d : ℝ)| + 1) := by ring
    _ ≤ (2*u) * (v + 3*u) := by
      have hh : (|(c : ℝ)| + 1) * z.im ≤ 2*u := by
        dsimp [u]; nlinarith [z.im_pos]
      exact mul_le_mul hh (by linarith) (by positivity) (by linarith)
    _ ≤ _ := by nlinarith [sq_nonneg (u-v), sq_nonneg u, sq_nonneg v]

private lemma selbergRow_injective (N : ℕ) (g : SL(2, ℤ)) :
    Function.Injective (fun q : Quotient (gammaInfSetoid N) =>
      let M := (cosetRep N q : SL(2, ℤ)) * g
      (M 1 0, M 1 1)) := by
  intro q q' h
  let A := (cosetRep N q : SL(2, ℤ))
  let B := (cosetRep N q' : SL(2, ℤ))
  have hr (j : Fin 2) : (A*g) 1 j = (B*g) 1 j := by
    fin_cases j
    · exact congrArg Prod.fst h
    · exact congrArg Prod.snd h
  have he (j : Fin 2) : A 1 j = B 1 j := by
    calc
      _ = ((A*g)*g⁻¹) 1 j := by rw [mul_inv_cancel_right]
      _ = ((B*g)*g⁻¹) 1 j := by
        rw [Matrix.SpecialLinearGroup.coe_mul (A*g), Matrix.SpecialLinearGroup.coe_mul (B*g), Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun k _ => congrArg (· * g⁻¹ k j) (hr k)
      _ = _ := by rw [mul_inv_cancel_right]
  apply gammaInfSetoid_bottom_row_injective N
  rw [← Quotient.out_eq q, ← Quotient.out_eq q']
  ext j
  fin_cases j
  · exact he 0
  · exact he 1

private lemma selbergSeed_norm (N m : ℕ) (w : ℂ) (z : ℍ) :
    ‖selbergPoincareSeed N m w z‖ =
      z.im ^ w.re * Real.exp (-(2 * Real.pi * ((m : ℝ) / N)) * z.im) := by
  unfold selbergPoincareSeed
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos z.im_pos, Complex.norm_exp]
  have h : (2 * Real.pi * Complex.I * ((m : ℂ) / N) * (z : ℂ)).re =
      -2 * Real.pi * ((m : ℝ) / N) * z.im := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      UpperHalfPlane.coe_im]
  rw [h]; ring_nf

private lemma selbergRow_weight {N m : ℕ} [NeZero N] (w : ℂ) (hw : 1 < w.re)
    {B : ℝ} (hB : 0 ≤ B)
    (hseed : ∀ y : ℝ, 0 < y → y ^ w.re * Real.exp (-(2 * Real.pi * ((m : ℝ) / N))*y) ≤ B)
    (z : ℍ) (hz : z ∈ ModularGroup.fdo) (M : SL(2, ℤ)) :
    ‖selbergPoincareSeed N m w (M • z)‖ ≤
      (10 ^ w.re + B * 2 ^ w.re) * (selbergWeight w.re (M 1 0) * selbergWeight w.re (M 1 1)) := by
  rw [selbergSeed_norm]
  have hb : 0 ≤ w.re := zero_le_one.trans hw.le
  let c := M 1 0
  let d := M 1 1
  by_cases hc : c = 0
  · have hd : |(d : ℝ)| = 1 := by
      have hdet := M.property
      rw [Matrix.det_fin_two, show M 1 0 = 0 from hc, mul_zero, sub_zero] at hdet
      have hunit : IsUnit d := isUnit_of_mul_isUnit_right (x := M 0 0) (by rw [show M 0 0 * d = 1 from hdet]; exact isUnit_one)
      rcases Int.isUnit_iff.mp hunit with h|h <;> simp [h]
    refine (hseed _ (UpperHalfPlane.im_pos _)).trans ?_
    change B ≤ _ * (selbergWeight _ c * selbergWeight _ d)
    rw [selbergWeight, selbergWeight, hd, hc, Int.cast_zero, abs_zero, zero_add,
      Real.one_rpow, div_one, one_mul, show (1 : ℝ) + 1 = 2 by norm_num, ← mul_div_assoc, mul_one]
    rw [le_div_iff₀ (by positivity)]
    exact le_add_of_nonneg_left (by positivity)
  have he : (M • z).im = z.im / ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ ^ 2 := by
    have h := UpperHalfPlane.im_smul_eq_div_normSq (g := (M : Matrix.GeneralLinearGroup (Fin 2) ℝ)) z
    simpa [c, d, UpperHalfPlane.denom, Complex.normSq_eq_norm_sq, sq] using h
  have hm := selbergRow_bound z hz c d hc
  have hy : 0 < z.im := z.im_pos
  have hd : 0 < ‖(c : ℂ) * (z : ℂ) + (d : ℂ)‖ ^ 2 := by
    have : 0 < z.im * ((|(c : ℝ)| + 1) * (|(d : ℝ)| + 1)) := by positivity
    linarith
  have hsmall : (M • z).im ≤ 10 / ((|(c : ℝ)|+1) * (|(d : ℝ)|+1)) := by
    rw [he, div_le_div_iff₀ hd (by positivity)]
    exact hm
  have hneg : -(2 * Real.pi * ((m : ℝ) / N)) * (M • z).im ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (UpperHalfPlane.im_pos _).le
  refine (mul_le_of_le_one_right (Real.rpow_nonneg (UpperHalfPlane.im_pos _).le _)
    (Real.exp_le_one_iff.mpr hneg)).trans ?_
  refine (Real.rpow_le_rpow (UpperHalfPlane.im_pos _).le hsmall hb).trans ?_
  rw [Real.div_rpow (by norm_num) (by positivity), Real.mul_rpow (by positivity) (by positivity)]
  unfold selbergWeight
  rw [div_mul_div_comm, one_mul, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)

private instance selbergCountableQuotient (N : ℕ) : Countable (Quotient (gammaInfSetoid N)) :=
  (selbergRow_injective N 1).countable

private lemma selbergTerm_measurable (N m : ℕ) (w : ℂ) (q : Quotient (gammaInfSetoid N)) :
    Measurable (fun z => poincareCosetTerm N m w z q) := by
  simp only [← selbergPoincareSeed_coset]
  exact (selbergPoincareSeed_measurable N m w).comp
    (continuous_const_smul (cosetRep N q : SL(2, ℤ))).measurable

/-- Absolute periodization is square-integrable for every positive frequency
and every spectral parameter in the open half-plane of absolute convergence. -/
theorem selbergPoincare_absolute {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) :
    MemLp (fun z => ∑' q, ‖poincareCosetTerm N m w z q‖) 2 (hypMeas N) := by
  let _ : IsFiniteMeasure (hypMeas N) :=
    ⟨by rw [hypMeas, Measure.restrict_apply_univ]; exact volume_fundDom_lt_top N⟩
  have ha : 0 < 2 * Real.pi * ((m : ℝ) / N) := by
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    exact mul_pos (mul_pos two_pos Real.pi_pos) (div_pos hm' (Nat.cast_pos.mpr (NeZero.pos N)))
  obtain ⟨B,hB,hseed⟩ := selbergSeed_bound hw ha
  let A := 10 ^ w.re + B * 2 ^ w.re
  let major (p : ℤ × ℤ) := A * (selbergWeight w.re p.1 * selbergWeight w.re p.2)
  have hs : Summable major := (selbergWeight_sum hw).mul_left A
  have hmaj (p : ℤ × ℤ) : 0 ≤ major p := by unfold major A selbergWeight; positivity
  have hmeas : Measurable (fun z => ∑' q, ‖poincareCosetTerm N m w z q‖) :=
    Measurable.tsum (fun q => (selbergTerm_measurable N m w q).norm)
  refine MemLp.of_bound hmeas.aestronglyMeasurable (∑' p, major p) ?_
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℍ)) (measurableSet_fundDom N)] with z hz
  obtain ⟨t, ht⟩ := Set.mem_iUnion.mp hz
  obtain ⟨u,hu,rfl⟩ := ht
  rw [Real.norm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  refine (poincareSeries_summable (NeZero.pos N) m hw _).norm.tsum_le_tsum_of_inj _
    (selbergRow_injective N (tileLift N t)) (fun p _ => hmaj p) ?_ hs
  intro q
  rw [← selbergPoincareSeed_coset, ← mul_smul]
  exact selbergRow_weight w hw hB hseed u hu _

private lemma selbergPoincare_L2 {N m : ℕ} [NeZero N] (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) :
    MemLp (poincareSeries N m w) 2 (hypMeas N) := by
  have hmeas : Measurable (poincareSeries N m w) :=
    Measurable.tsum (selbergTerm_measurable N m w)
  refine (selbergPoincare_absolute hm hw).mono' hmeas.aestronglyMeasurable ?_
  exact Eventually.of_forall fun z => norm_tsum_le_tsum_norm
    (poincareSeries_summable (NeZero.pos N) m hw z).norm

/-- A single holomorphic family in quotient L² on the full open half-plane.
The two real exponents on either side of the parameter give a common
integrable square envelope for its local difference quotients. -/
theorem selbergPoincare_holomorphic {N m : ℕ} [NeZero N] (hm : 1 ≤ m) :
    ∃ U : ℂ → Lp ℂ 2 (hypMeas N),
      DifferentiableOn ℂ U {w : ℂ | 0 < w.re} ∧
      ∀ w : ℂ, 0 < w.re → ⇑(U w) =ᵐ[hypMeas N] poincareSeries N m (w+1) := by
  let U (w : ℂ) : Lp ℂ 2 (hypMeas N) :=
    if hw : 0 < w.re then
      (selbergPoincare_L2 (N := N) hm (w := w+1) (by simp [hw])).toLp _
    else 0
  have he (w : ℂ) (hw : 0 < w.re) : ⇑(U w) =ᵐ[hypMeas N] poincareSeries N m (w+1) := by
    rw [show U w = _ from dite_eq_left hw]
    exact MemLp.coeFn_toLp _
  refine ⟨U, ?_, he⟩
  intro w hw
  change 0 < w.re at hw
  let a := w.re / 2
  let b := w.re * 2
  let r := w.re / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have ha : 1 < ((a : ℂ)+1).re := by simp [a, hw]
  have hb : 1 < ((b : ℂ)+1).re := by simp [b, hw]
  have hball (u : ℂ) (hu : u ∈ Metric.ball w (2*r)) : a < u.re ∧ u.re < b := by
    have h := (Complex.abs_re_le_norm (u-w)).trans_lt (by
      rw [← dist_eq_norm]; exact Metric.mem_ball.mp hu)
    rw [Complex.sub_re, abs_lt] at h
    dsimp [a, b, r] at *
    constructor <;> linarith
  have hp (u : ℂ) (hu : u ∈ Metric.ball w (2*r)) : 0 < u.re :=
    lt_trans (half_pos hw) (hball u hu).1
  let M (t : ℝ) (z : ℍ) := ∑' q, ‖poincareCosetTerm N m ((t : ℂ)+1) z q‖
  have hM : MemLp (fun z => M a z + M b z) 2 (hypMeas N) :=
    (selbergPoincare_absolute hm ha).add (selbergPoincare_absolute hm hb)
  refine (selbergL2_hasDeriv (fun u z => poincareSeries N m (u+1) z) U w hr _ hM
    (fun u hu => he u (hp u hu)) (fun z => (poincareSeries_spectral_differentiable N m z).mono
      (fun u hu => hp u hu)) ?_).differentiableWithinAt
  intro u hu z
  have hs := (poincareSeries_summable (NeZero.pos N) m
    (show 1 < (u+1).re by simp [hp u hu]) z).norm
  have hs₁ := (poincareSeries_summable (NeZero.pos N) m ha z).norm
  have hs₂ := (poincareSeries_summable (NeZero.pos N) m hb z).norm
  refine (norm_tsum_le_tsum_norm hs).trans ?_
  unfold M
  rw [← hs₁.tsum_add hs₂]
  refine hs.tsum_le_tsum (fun q => ?_) (hs₁.add hs₂)
  let y := ((cosetRep N q : SL(2, ℤ)) • z).im
  have hy : 0 < y := UpperHalfPlane.im_pos _
  simp only [← selbergPoincareSeed_coset, selbergSeed_norm, Complex.add_re,
    Complex.ofReal_re, Complex.one_re]
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rcases le_total y 1 with h | h
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hy h
      (add_le_add_left (hball u hu).1.le _)) (Real.rpow_nonneg hy.le _)
  · exact le_add_of_nonneg_of_le (Real.rpow_nonneg hy.le _)
      (Real.rpow_le_rpow_of_exponent_le h (add_le_add_left (hball u hu).2.le _))

/-- Test the weak equation on the dense smooth core to obtain the
operator equation in the completed Sobolev space. -/
theorem selbergPoincare_variational {N m : ℕ} [NeZero N] (w : ℂ) (P : SobH N)
    (u : Lp ℂ 2 (hypMeas N)) (hu : ⇑u =ᵐ[hypMeas N] poincareSeries N m (w+1))
    (hweak : ∀ v : ℝ × ℝ → ℂ, ∀ hv : IsTestFn N v,
      ⟪(embedTest N v hv) 1, P.1 1⟫_ℂ + ⟪(embedTest N v hv) 2, P.1 2⟫_ℂ -
        w * (1 - w) * ⟪(embedTest N v hv) 0, P.1 0⟫_ℂ =
      (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) *
        ∫ z in fundDom N, star (v (ofUHP z)) * poincareSeries N m (w+1) z ∂volume) :
    (1 - (1 + w * (1 - w)) • gramM N) P =
      (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • selbergMassLift N u := by
  let c := (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w)
  let R : SobH N := (1 - (1 + w * (1 - w)) • gramM N) P - c • selbergMassLift N u
  have hc : IsClosed {v : AmbH N | ⟪v, R.1⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have ht : (testSubmodule N : Set (AmbH N)) ⊆ {v : AmbH N | ⟪v, R.1⟫_ℂ = 0} := by
    rintro _ ⟨v,hv,rfl⟩
    let x : SobH N := ⟨embedTest N v hv, Submodule.le_topologicalClosure (testSubmodule N)
      ⟨v,hv,rfl⟩⟩
    have hu' : ⟪x, selbergMassLift N u⟫_ℂ =
        ∫ z in fundDom N, star (v (ofUHP z)) * poincareSeries N m (w+1) z ∂volume := by
      rw [selbergMassLift, ContinuousLinearMap.adjoint_inner_right]
      change ⟪(isTestFn_memLp hv).1.toLp _, u⟫_ℂ = _
      rw [MeasureTheory.L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hu, MemLp.coeFn_toLp (isTestFn_memLp hv).1] with z hz hvz
      rw [hz, hvz]
      exact RCLike.inner_apply' _ _
    change ⟪x, (P - ((1 : ℂ) + w * (1 - w)) • gramM N P) - c • selbergMassLift N u⟫_ℂ = 0
    have hsmul (a : ℂ) (y : SobH N) : ⟪x, a • y⟫_ℂ = a * ⟪x, y⟫_ℂ :=
      _root_.inner_smul_right x y a
    rw [inner_sub_right, inner_sub_right, hsmul, hsmul, hu', inner_gramM]
    have hx : ⟪x, P⟫_ℂ = ⟪x.1 0, P.1 0⟫_ℂ + ⟪x.1 1, P.1 1⟫_ℂ + ⟪x.1 2, P.1 2⟫_ℂ := by
      change ⟪x.1, P.1⟫_ℂ = _
      rw [PiLp.inner_apply, Fin.sum_univ_three]
    rw [hx]
    dsimp only [x, c]
    rw [← hweak v hv]
    ring
  have hz : ⟪R.1, R.1⟫_ℂ = 0 := closure_minimal ht hc R.2
  exact sub_eq_zero.mp (show R = 0 from Subtype.ext (inner_self_eq_zero.mp hz))

/-- The absolutely convergent family and its dual give the required Poincaré
data once the smooth test identity and scalar pairing are established. -/
theorem selbergPoincare_data_of_tests (N m : ℕ) [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    (hpde : ∀ w : ℂ, 1 < w.re → ∃ P : SobH N,
      ⇑(P.1 0) =ᵐ[hypMeas N] poincareSeries N m w ∧
      (∀ v : ℝ × ℝ → ℂ, ∀ hv : IsTestFn N v,
      ⟪(embedTest N v hv) 1, P.1 1⟫_ℂ + ⟪(embedTest N v hv) 2, P.1 2⟫_ℂ -
        w * (1 - w) * ⟪(embedTest N v hv) 0, P.1 0⟫_ℂ =
      (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) *
        ∫ z in fundDom N, star (v (ofUHP z)) * poincareSeries N m (w+1) z ∂volume))
    (hpair : ∀ w : ℂ, 1 < w.re →
      (∫ z in fundDom N, star (poincareSeries N m (star w + 1) z) *
        poincareSeries N m w z ∂volume) = selbergPoincareZeta N m w) :
    ∃ (F : ℂ → SobH N) (L : ℂ → (SobH N →L[ℂ] ℂ)),
      DifferentiableOn ℂ F {w : ℂ | 0 < w.re} ∧
      DifferentiableOn ℂ L {w : ℂ | 0 < w.re} ∧
      (∀ s : ℝ, 0 < s → ∀ v : SobH N, L (s : ℂ) v = ⟪F (s : ℂ), v⟫_ℂ) ∧
      (∀ w : ℂ, 1 < w.re → ∃ P : SobH N,
        (1 - (1 + w * (1 - w)) • gramM N) P = (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • F w ∧
        L w P = selbergPoincareZeta N m w) ∧
      (∀ s : ℝ, 0 < s → ∀ v : SobH N,
        L (s : ℂ) v = ∫ y in Ioi (0 : ℝ),
          ((y ^ (s - 1) * Real.exp (-2 * Real.pi * ((m : ℝ) / N) * y) : ℝ) : ℂ) *
            ∫ x in Ioc (0 : ℝ) N,
              (if hy : 0 < y then extendGamma N (v.1 0) ⟨⟨x, y⟩, hy⟩ else 0) *
                Complex.exp (-2 * Real.pi * Complex.I * (((m : ℝ) / N : ℝ) : ℂ) * (x : ℂ))) := by
  obtain ⟨U,hU,hcoe⟩ := selbergPoincare_holomorphic (N := N) hm
  refine selbergPoincare_data_of_mass N m h4 U hU hcoe
    (fun s hs => selbergPoincare_absolute hm (by simp [hs])) ?_
  intro w hw
  obtain ⟨P,hP,hweak⟩ := hpde w hw
  refine ⟨P, selbergPoincare_variational w P (U w) (hcoe w (zero_lt_one.trans hw)) hweak,
    Eq.trans ?_ (hpair w hw)⟩
  apply integral_congr_ae
  filter_upwards [hP] with z hz
  rw [hz]

private lemma selbergPoincare_abs_invariant (N m : ℕ) (w : ℂ) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) (z : ℍ) :
    (∑' q, ‖poincareCosetTerm N m w (γ • z) q‖) = ∑' q, ‖poincareCosetTerm N m w z q‖ := by
  let δ : CongruenceSubgroup.Gamma N := ⟨γ, hγ⟩
  let mulRight : Quotient (gammaInfSetoid N) ≃ Quotient (gammaInfSetoid N) :=
    { toFun := Quotient.map (fun α => α * δ) (by
        rintro α₁ α₂ ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change (α₁ : SL(2, ℤ)) * γ = ModularGroup.T ^ ((N : ℤ) * k) * ((α₂ : SL(2, ℤ)) * γ)
        rw [hk, mul_assoc])
      invFun := Quotient.map (fun α => α * δ⁻¹) (by
        rintro α₁ α₂ ⟨k, hk⟩
        refine ⟨k, ?_⟩
        change (α₁ : SL(2, ℤ)) * γ⁻¹ = ModularGroup.T ^ ((N : ℤ) * k) * ((α₂ : SL(2, ℤ)) * γ⁻¹)
        rw [hk, mul_assoc])
      left_inv := fun q => by
        induction q using Quotient.inductionOn with | h α =>
        simp [Quotient.map_mk]
      right_inv := fun q => by
        induction q using Quotient.inductionOn with | h α =>
        simp [Quotient.map_mk] }
  trans ∑' q : Quotient (gammaInfSetoid N), ‖poincareCosetTerm N m w z (mulRight q)‖
  · refine tsum_congr fun q => ?_
    induction q using Quotient.inductionOn with | h α =>
    simp [mulRight, poincareCosetTerm, δ, mul_smul]
  · exact mulRight.tsum_eq (fun q => ‖poincareCosetTerm N m w z q‖)

/-- Absolute integrability on the strip for the unfolded pairing.
Both factors are majorized before unfolding the outer series. -/
theorem selbergPoincare_pair_integrable {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) :
    IntegrableOn (fun z => ‖selbergPoincareSeed N m (star w + 1) z‖ *
      ∑' q, ‖poincareCosetTerm N m w z q‖) (stripSet N) volume := by
  let ψ := fun z => ‖selbergPoincareSeed N m (star w + 1) z‖ * ∑' q, ‖poincareCosetTerm N m w z q‖
  have hw' : 1 < (star w + 1).re := by simp [RCLike.star_def]; linarith
  have hψ : Measurable ψ :=
    (selbergPoincareSeed_measurable N m _).norm.mul
      (Measurable.tsum (fun q => (selbergTerm_measurable N m w q).norm))
  have hinv (τ : gammaInfPlus N) (z : ℍ) : ψ ((τ : SL(2, ℤ)) • z) = ψ z := by
    unfold ψ
    rw [selbergPoincareSeed_periodic, selbergPoincare_abs_invariant N m w (gammaInfPlus_le_gamma N τ.2)]
  refine ⟨hψ.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in stripSet N, ‖ψ z‖ₑ ∂volume) < ⊤
  rw [← lintegral_fundDom_tsum_eq_strip h4 _ hψ.eNorm (fun τ z => by rw [hinv τ z])]
  have hi := (selbergPoincare_absolute (N := N) hm hw').integrable_mul
    (selbergPoincare_absolute (N := N) hm hw)
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) hi.2
  filter_upwards with z
  have hs := (poincareSeries_summable (NeZero.pos N) m hw' z).norm
  have hq (q) := selbergPoincare_abs_invariant N m w (cosetRep N q).2 z
  simp only [ψ, selbergPoincareSeed_coset, hq,
    Pi.mul_apply, eNorm_mul, ENNReal.tsum_mul_right]
  conv_rhs => rw [Real.eNorm_of_nonneg (tsum_nonneg (fun _ => norm_nonneg _))]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs]
  simp only [Real.eNorm_of_nonneg (norm_nonneg _)]

/-- Unfolding commutes with the inner series in the domain of absolute
convergence. The surviving cosets are ready for Bruhat partition. -/
theorem selbergPoincare_pair_unfold {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun q => ∫ z in stripSet N, star (selbergPoincareSeed N m (star w + 1) z) *
        poincareCosetTerm N m w z q ∂volume)
      (∫ z in fundDom N, star (poincareSeries N m (star w + 1) z) *
        poincareSeries N m w z ∂volume) := by
  let S := selbergPoincareSeed N m (star w + 1)
  let ψ := fun z => star (S z) * poincareSeries N m w z
  have hs : Measurable S := selbergPoincareSeed_measurable N m _
  have hψ : Measurable ψ := (continuous_star.measurable.comp hs).mul
    (Measurable.tsum (selbergTerm_measurable N m w))
  have hinv (τ : gammaInfPlus N) (z : ℍ) : ψ ((τ : SL(2, ℤ)) • z) = ψ z := by
    unfold ψ S
    rw [selbergPoincareSeed_periodic, poincareSeries_invariant N m w (gammaInfPlus_le_gamma N τ.2)]
  have hi := selbergPoincare_pair_integrable h4 hm hw
  have hiψ : IntegrableOn ψ (stripSet N) volume := by
    refine hi.mono' hψ.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    unfold ψ S
    rw [norm_mul, norm_star]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm
      (poincareSeries_summable (NeZero.pos N) m hw z).norm) (norm_nonneg _)
  have he : (∫ z in fundDom N, star (poincareSeries N m (star w + 1) z) *
        poincareSeries N m w z ∂volume) = ∫ z in stripSet N, ψ z ∂volume := by
    rw [← integral_fundDom_tsum_eq_strip h4 hψ hinv hiψ]
    apply integral_congr_ae
    filter_upwards with z
    have hq (q) := poincareSeries_invariant N m w (cosetRep N q).2 z
    simp only [ψ, S, selbergPoincareSeed_coset, hq, tsum_mul_right]
    rw [poincareSeries, tsum_star]
  rw [he]
  refine hasSum_integral_of_dominated_convergence
    (fun q z => ‖S z‖ * ‖poincareCosetTerm N m w z q‖)
    (fun q => ((continuous_star.measurable.comp hs).mul
      (selbergTerm_measurable N m w q)).aestronglyMeasurable) ?_ ?_ ?_ ?_
  · intro q
    filter_upwards with z
    rw [norm_mul, norm_star]
  · exact Eventually.of_forall fun z => (poincareSeries_summable (NeZero.pos N) m hw z).norm.mul_left _
  · simp_rw [tsum_mul_left]
    exact hi
  · exact Eventually.of_forall fun z => (poincareSeries_summable (NeZero.pos N) m hw z).hasSum.mul_left _

theorem selbergPoincare_pair_coset_integrable {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) (q : Quotient (gammaInfSetoid N)) :
    IntegrableOn (fun z => star (selbergPoincareSeed N m (star w + 1) z) *
        poincareCosetTerm N m w z q) (stripSet N) volume := by
  refine (selbergPoincare_pair_integrable h4 hm hw).mono'
    (((continuous_star.measurable.comp (selbergPoincareSeed_measurable N m _)).mul
      (selbergTerm_measurable N m w q)).aestronglyMeasurable) ?_
  filter_upwards with z
  rw [norm_mul, norm_star]
  exact mul_le_mul_of_nonneg_left ((poincareSeries_summable (NeZero.pos N) m hw z).norm.le_tsum q
    (fun _ _ => norm_nonneg _)) (norm_nonneg _)

theorem selbergPoincare_pair_summable_norm {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) :
    Summable (fun q => ∫ z in stripSet N, ‖star (selbergPoincareSeed N m (star w + 1) z) *
        poincareCosetTerm N m w z q‖ ∂volume) := by
  simp_rw [norm_mul, norm_star]
  let S := selbergPoincareSeed N m (star w + 1)
  let A (q : Quotient (gammaInfSetoid N)) (z : ℍ) := ‖S z‖ * ‖poincareCosetTerm N m w z q‖
  have ha (q) : Measurable (A q) :=
    (selbergPoincareSeed_measurable N m _).norm.mul (selbergTerm_measurable N m w q).norm
  have hs (z : ℍ) : Summable (fun q => A q z) :=
    (poincareSeries_summable (NeZero.pos N) m hw z).norm.mul_left _
  have hi : IntegrableOn (fun z => ∑' q, A q z) (stripSet N) volume := by
    simp only [A, tsum_mul_left]
    exact selbergPoincare_pair_integrable h4 hm hw
  exact (hasSum_integral_of_dominated_convergence (F := A) (f := fun z => ∑' q, A q z) A
    (fun q => (ha q).aestronglyMeasurable)
    (fun q => Eventually.of_forall fun z => le_of_eq (Real.norm_of_nonneg
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))))
    (Eventually.of_forall hs) hi (Eventually.of_forall fun z => (hs z).hasSum)).summable

/-- The diagonal Bruhat class contributes the single Gamma term. -/
theorem selbergPoincare_pair_diagonal {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {w : ℂ} (hw : 1 < w.re) :
    (∫ z in stripSet N, star (selbergPoincareSeed N m (star w + 1) z) *
        selbergPoincareSeed N m w z ∂volume) = selbergPoincareDiag N m w := by
  let q : Quotient (gammaInfSetoid N) := Quotient.mk _ 1
  have he (z : ℍ) : poincareCosetTerm N m w z q = selbergPoincareSeed N m w z := by
    change selbergPoincareSeed N m w ((1 : SL(2, ℤ)) • z) = _
    rw [one_smul]
  have hi := selbergPoincare_pair_coset_integrable h4 hm hw q
  simp_rw [he] at hi
  rw [integral_stripSet_eq_iterated _ hi, ← integral_poincareDiag_eq N m hm (zero_lt_one.trans hw)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro y hy
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  simp only [dite_eq_left (show 0 < y from hy)]
  have heq : (⟨⟨x, y⟩, hy⟩ : ℍ).coe = (x : ℂ) + y * Complex.I :=
    (Complex.re_add_im (⟨x, y⟩ : ℂ)).symm
  unfold selbergPoincareSeed poincareSeedXY
  rw [heq, mul_comm (star _)]
  push_cast
  rfl

end Kontorovich.ApollonianLocalGlobal
