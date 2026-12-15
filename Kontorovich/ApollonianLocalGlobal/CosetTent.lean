module
public import Kontorovich.ApollonianLocalGlobal.CosetMass
public import Kontorovich.ApollonianLocalGlobal.Tent

/-! BK (5.22) to (6.6). Use negative frequencies for the signed row sum
and take its coefficient at −n. The difference then has index value−n.
The row list retains the multiplicity of every word product. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open AddCircle MeasureTheory
open scoped Classical

def cosetWeightError (s : Seed) (W : Window) (p : ℕ × ℕ)
    (q : ℕ) [NeZero q] (v : Fin 4 → ZMod q) (r : Sample) : ℝ :=
  (if (r.x,r.y) = p ∧ frameMod s W r q = v then r.weight else 0) -
    (if (r.x,r.y) = p then r.weight else 0) / (localOrbit s W.labels q).card

def discrepancySignal (s : Seed) (W : Window) (w : Sample → ℝ) : Signal :=
  (W.rows.map fun r => (w r : ℂ) • fourier (-(value s W r))).sum

private theorem tent_discrepancy_coeff (s : Seed) (W : Window) (hw : W.width ≤ 1/2)
    (w : Sample → ℝ) (n : ℕ) :
    fourierCoeff (⇑(tentSignal W * discrepancySignal s W w)) (-(n:ℤ)) =
      ((W.rows.map fun r => w r * realKernel W (value s W r - n)).sum : ℝ) := by
  unfold discrepancySignal
  induction W.rows with
  | nil => simp [fourierCoeff]
  | cons r rs ih =>
    let g : Signal := (rs.map fun u => (w u : ℂ) • fourier (-(value s W u))).sum
    let f : Signal := (w r : ℂ) • fourier (-(value s W r))
    have hc : fourierCoeff (⇑(tentSignal W * f + tentSignal W * g)) =
        fourierCoeff (⇑(tentSignal W * f)) + fourierCoeff (⇑(tentSignal W * g)) :=
      fourierCoeff.add ((tentSignal W * f).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
        ((tentSignal W * g).continuous.integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
    simp only [List.map_cons, List.sum_cons, mul_add, Complex.ofReal_add]
    rw [hc, Pi.add_apply, ih, Complex.ofReal_mul, ← fourierCoeff_tentSignal W hw,
      ← fourierCoeff.const_mul]
    congr 1
    unfold fourierCoeff
    apply integral_congr_ae
    filter_upwards with t
    rw [show -(value s W r - n) = -(-(n:ℤ)) + -(value s W r) by abel, fourier_add]
    simp only [f, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
    ring

private theorem tent_coeff_bound (W : Window) (hw : W.width ≤ 1/2) (f : Signal)
    (k : ℤ) (D : ℝ) (h : ∀ t, ‖t‖ ≤ W.width → ‖f t‖ ≤ D) :
    ‖fourierCoeff (⇑(tentSignal W * f)) k‖ ≤ W.width * D := by
  have ht := fourierCoeff_tentSignal W hw 0
  simp only [fourierCoeff, neg_zero, fourier_zero, 
    one_smul, realKernel, ite_true, one_pow, mul_one] at ht
  have ha : (∫ t, (tentSignal W t).re ∂haarAddCircle) = W.width := by
    change (∫ t, RCLike.re (tentSignal W t) ∂haarAddCircle) = W.width
    rw [integral_re ((tentSignal W).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)), ht]
    exact Complex.ofReal_re _
  unfold fourierCoeff
  refine (norm_integral_le_integral_norm _).trans ?_
  conv_rhs => rw [← ha, ← integral_mul_const]
  refine integral_mono ?_ ?_ ?_
  · exact (((tentSignal W * f).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).fourier_smul _).norm
  · exact ((Complex.continuous_re.comp (tentSignal W).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const D
  intro t
  have hu : ‖fourier (-k) t‖ = 1 := Circle.norm_coe _
  simp only [norm_smul, hu, one_mul, ContinuousMap.mul_apply, norm_mul,
    tentSignal_apply, Complex.ofReal_re, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (le_max_left (0:ℝ) _)]
  by_cases ht' : ‖t‖ ≤ W.width
  · exact mul_le_mul_of_nonneg_left (h t ht') (le_max_left _ _)
  have he := (one_le_div W.width_pos).mpr (le_of_not_ge ht')
  rw [max_eq_left (sub_nonpos.mpr he), zero_mul, zero_mul]

theorem cosetMass_of_discrepancy (s : Seed) (W : Window) (hw : W.width ≤ 1/2)
    (p : ℕ × ℕ) (n q : ℕ) [NeZero q] (v : Fin 4 → ZMod q)
    (D : ℝ) (h : ∀ t, ‖t‖ ≤ W.width →
      ‖discrepancySignal s W (cosetWeightError s W p q v) t‖ ≤ D) :
    |cosetMass s W p n q v - realAtPair s W (realKernel W) p n /
      (localOrbit s W.labels q).card| ≤ W.width * D := by
  have hb := tent_coeff_bound W hw _ (-(n:ℤ)) D h
  rw [tent_discrepancy_coeff s W hw, Complex.norm_real, Real.norm_eq_abs] at hb
  refine le_trans (le_of_eq (congrArg abs ?_)) hb
  unfold cosetMass realAtPair
  induction W.rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, add_div, add_sub_add_comm, ih]
    congr 1
    unfold cosetWeightError
    split_ifs <;> ring

end Kontorovich.ApollonianLocalGlobal
