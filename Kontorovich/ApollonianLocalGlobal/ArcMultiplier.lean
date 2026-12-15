module

public import Kontorovich.ApollonianLocalGlobal.Tent

/-! BK §6. The coefficient multiplier is one minus the sum of triangular arcs. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open AddCircle CircleMethod Complex MeasureTheory
open scoped ComplexConjugate

/-- The point `a/q` in the circle of period 1. -/
def arcCenter (q a : ℕ) : AddCircle (1 : ℝ) :=
  (((a : ℝ) / q : ℝ) : AddCircle (1 : ℝ))

/-- The tent with its peak shifted to `c`. -/
def translatedTent (W : Window) (c : AddCircle (1 : ℝ)) : Signal :=
  ⟨fun x => tentSignal W (x - c), by fun_prop⟩

@[simp] theorem translatedTent_apply (W : Window) (c x : AddCircle (1 : ℝ)) :
    translatedTent W c x = tentSignal W (x - c) := rfl

/-- All reduced arcs, each with multiplicity one in the given numerator sum. -/
def majorMultiplier (W : Window) : Signal :=
  ∑ q ∈ Finset.Ico 1 W.Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
    translatedTent W (arcCenter q a)

private theorem coe_signal_sum {ι : Type*} (A : Finset ι) (f : ι → Signal) :
    ⇑(∑ i ∈ A, f i) = ∑ i ∈ A, ⇑(f i) :=
  map_sum ContinuousMap.coeFnAddMonoidHom f A

theorem majorMultiplier_apply (W : Window) (x : AddCircle (1 : ℝ)) :
    majorMultiplier W x =
      ∑ q ∈ Finset.Ico 1 W.Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        translatedTent W (arcCenter q a) x := by
  simp only [majorMultiplier, coe_signal_sum, Finset.sum_apply]

private theorem fourier_point_add (k : ℤ) (x y : AddCircle (1 : ℝ)) :
    fourier k (x + y) = fourier k x * fourier k y := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

private theorem fourierCoeff_translatedTent (W : Window) (hw : W.width ≤ 1 / 2)
    (c : AddCircle (1 : ℝ)) (k : ℤ) :
    fourierCoeff (⇑(translatedTent W c)) k = fourier (-k) c * (realKernel W k : ℂ) := by
  let g (x : AddCircle (1 : ℝ)) := fourier (-k) x • tentSignal W x
  calc
    _ = ∫ x : AddCircle (1 : ℝ), fourier (-k) c * g (x - c) ∂haarAddCircle := by
      unfold fourierCoeff
      apply integral_congr_ae
      filter_upwards with x
      have h : fourier (-k) x = fourier (-k) (x - c) * fourier (-k) c := by
        rw [← fourier_point_add, sub_add_cancel]
      simp only [translatedTent_apply, h, g, smul_eq_mul]
      ring
    _ = fourier (-k) c * ∫ x : AddCircle (1 : ℝ), g (x - c) ∂haarAddCircle := by
      rw [integral_const_mul]
    _ = fourier (-k) c * (realKernel W k : ℂ) := by
      rw [integral_sub_right_eq_self g c]
      exact congrArg (fourier (-k) c * ·) (fourierCoeff_tentSignal W hw k)

private def reflectNumerator (q a : ℕ) : ℕ :=
  if a = 0 then 0 else q - a

private theorem reflectNumerator_mem {q a : ℕ}
    (ha : a ∈ (Finset.range q).filter (Nat.Coprime · q)) :
    reflectNumerator q a ∈ (Finset.range q).filter (Nat.Coprime · q) := by
  obtain ⟨haq, hc⟩ := Finset.mem_filter.mp ha
  have hl := Finset.mem_range.mp haq
  by_cases h : a = 0
  · simpa [reflectNumerator, h] using ha
  · simp only [reflectNumerator, ite_eq_right h, Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, (Nat.coprime_self_sub_left hl.le).2 hc⟩

private theorem reflectNumerator_involutive {q a : ℕ} (ha : a < q) :
    reflectNumerator q (reflectNumerator q a) = a := by
  by_cases h : a = 0
  · simp [reflectNumerator, h]
  · have hq : q - a ≠ 0 := by omega
    simp only [reflectNumerator, ite_eq_right h, ite_eq_right hq]
    omega

private theorem arcCenter_reflect {q a : ℕ} (ha : a < q) :
    arcCenter q (reflectNumerator q a) = -arcCenter q a := by
  by_cases h : a = 0
  · simp [arcCenter, reflectNumerator, h]
  · have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
    have hfrac : ((q - a : ℕ) : ℝ) / q = -((a : ℝ) / q) + 1 := by
      rw [Nat.cast_sub ha.le]
      field_simp [hq]
      ring
    rw [reflectNumerator, ite_eq_right h, arcCenter, arcCenter, hfrac,
      AddCircle.coe_add_period, AddCircle.coe_neg]

private theorem sum_reflect_centers {E : Type*} [AddCommMonoid E] (q : ℕ)
    (f : AddCircle (1 : ℝ) → E) :
    (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), f (-arcCenter q a)) =
      ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), f (arcCenter q a) := by
  have hinv (a : ℕ) (ha : a ∈ (Finset.range q).filter (Nat.Coprime · q)) :
      reflectNumerator q (reflectNumerator q a) = a :=
    reflectNumerator_involutive (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)
  refine Finset.sum_nbij' (reflectNumerator q) (reflectNumerator q)
    (fun _ => reflectNumerator_mem) (fun _ => reflectNumerator_mem) hinv hinv ?_
  intro a ha
  rw [arcCenter_reflect (Finset.mem_range.mp (Finset.mem_filter.mp ha).1)]

private theorem fourier_arcCenter (q a : ℕ) (k : ℤ) :
    fourier k (arcCenter q a) = stdExp ((a : ℝ) * (k : ℝ) / q) := by
  rw [arcCenter, fourier_coe_apply, stdExp_def]
  congr 1
  push_cast
  ring

private theorem fourier_point_neg (k : ℤ) (x : AddCircle (1 : ℝ)) :
    fourier k (-x) = conj (fourier k x) := by
  rw [fourier_apply, fourier_apply, smul_neg, toCircle_neg, Circle.coe_inv_eq_conj]

private theorem sum_fourier_centers (q : ℕ) (k : ℤ) :
    (∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), fourier k (arcCenter q a)) =
      ((∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        (stdExp ((a : ℝ) * (k : ℝ) / q)).re : ℝ) : ℂ) := by
  let A := (Finset.range q).filter (Nat.Coprime · q)
  let z : ℂ := ∑ a ∈ A, fourier k (arcCenter q a)
  have hconj : conj z = z := by
    rw [show conj z = ∑ a ∈ A, conj (fourier k (arcCenter q a)) from map_sum _ _ _]
    simp_rw [← fourier_point_neg]
    exact sum_reflect_centers q (fourier k)
  have hzi : z.im = 0 := by
    have hz := congrArg Complex.im hconj
    rw [Complex.conj_im] at hz
    linarith
  change z = _
  apply Complex.ext
  · rw [Complex.ofReal_re]
    change Complex.reCLM (∑ a ∈ A, fourier k (arcCenter q a)) = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun a _ => congrArg Complex.re (fourier_arcCenter q a k)
  · simpa only [Complex.ofReal_im] using hzi

private theorem realKernel_neg (W : Window) (k : ℤ) : realKernel W (-k) = realKernel W k := by
  by_cases hk : k = 0
  · simp [hk]
  · have hn : -k ≠ 0 := neg_ne_zero.mpr hk
    simp only [realKernel, ite_eq_right hk, ite_eq_right hn, Int.cast_neg,
      mul_neg, Real.sin_neg, neg_div_neg_eq]

private theorem integrable_signal (f : Signal) : Integrable f haarAddCircle :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem fourierCoeff_signal_sum {ι : Type*} (A : Finset ι) (f : ι → Signal) (k : ℤ) :
    fourierCoeff (⇑(∑ i ∈ A, f i)) k = ∑ i ∈ A, fourierCoeff (⇑(f i)) k := by
  simpa only [coe_signal_sum, Finset.sum_apply] using
    congrFun (fourierCoeff.sum A (fun i => ⇑(f i)) (fun i _ => integrable_signal (f i))) k

private theorem fourierCoeff_signal_sub (f g : Signal) (k : ℤ) :
    fourierCoeff (⇑(f - g)) k = fourierCoeff (⇑f) k - fourierCoeff (⇑g) k := by
  unfold fourierCoeff
  simp only [ContinuousMap.sub_apply, smul_sub]
  exact integral_sub ((integrable_signal f).fourier_smul _) ((integrable_signal g).fourier_smul _)

private theorem fourierCoeff_majorMultiplier (W : Window) (hw : W.width ≤ 1 / 2) (k : ℤ) :
    fourierCoeff (⇑(majorMultiplier W)) k = (majorKernel W (-k) : ℂ) := by
  simp only [majorMultiplier, fourierCoeff_signal_sum, fourierCoeff_translatedTent W hw]
  simp_rw [← Finset.sum_mul, sum_fourier_centers]
  rw [majorKernel_eq_realKernel_mul, Complex.ofReal_mul, realKernel_neg]
  rw [mul_comm (↑(realKernel W k) : ℂ)]
  congr 1
  exact (map_sum Complex.ofRealHom _ _).symm

/-- The Fourier-series definition of the minor multiplier equals subtraction
of the centered arc sum. This identity allows overlapping arcs. -/
theorem minorMultiplier_eq_one_sub_majorMultiplier (W : Window) (hw : W.width ≤ 1 / 2) :
    minorMultiplier W (hw.trans (by norm_num)) = 1 - majorMultiplier W := by
  let f : Signal := 1 - majorMultiplier W
  have hcoeff : fourierCoeff (⇑f) = minorCoeff W := by
    funext k
    change fourierCoeff (⇑((1 : Signal) - majorMultiplier W)) k = minorCoeff W k
    rw [fourierCoeff_signal_sub, fourierCoeff_majorMultiplier W hw]
    change fourierCoeff (fun _ : AddCircle (1 : ℝ) => (1 : ℂ)) k -
      (majorKernel W (-k) : ℂ) = minorCoeff W k
    rw [fourierCoeff_const]
    by_cases hk : k = 0 <;> simp [minorCoeff, hk]
  have hs : Summable (fourierCoeff (⇑f)) := by
    rw [hcoeff]
    exact (summable_minorCoeff W (hw.trans (by norm_num))).of_norm
  ext x
  change (∑' k : ℤ, fourier k x • minorCoeff W k) = f x
  have h := (has_pointwise_sum_fourier_series_of_summable (f := f) hs x).tsum_eq
  rw [hcoeff] at h
  exact (tsum_congr fun k => by rw [smul_eq_mul, smul_eq_mul, mul_comm]).trans h

end Kontorovich.ApollonianLocalGlobal
