module

public import Kontorovich.ApollonianLocalGlobal.Ensemble
public import Mathlib.Analysis.Fourier.AddCircle

/-! BK §§6–9. A Fourier multiplier acts on the entire signed word list.
The coefficient convention uses n minus the represented value. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open AddCircle MeasureTheory

abbrev Signal := C(AddCircle (1 : ℝ), ℂ)

def rowSignal (s : Seed) (W : Window) (r : Sample) : Signal :=
  (truncatedWeight W r : ℂ) • fourier (value s W r)

def minorSignal (s : Seed) (W : Window) (D : Signal) : Signal :=
  (W.rows.map (fun r => D * rowSignal s W r)).sum

def signalEnergy (f : Signal) : ℝ :=
  ∫ t : AddCircle (1 : ℝ), ‖f t‖ ^ 2 ∂haarAddCircle

private theorem coeff_row (s : Seed) (W : Window) (D : Signal) (r : Sample) (n : ℤ) :
    fourierCoeff (⇑(D * rowSignal s W r)) n =
      (truncatedWeight W r : ℂ) * fourierCoeff (⇑D) (n - value s W r) := by
  rw [← fourierCoeff.const_mul]
  unfold fourierCoeff
  apply integral_congr_ae
  filter_upwards with t
  rw [show -(n - value s W r) = -n + value s W r by abel, fourier_add]
  simp only [rowSignal, ContinuousMap.mul_apply, ContinuousMap.smul_apply, smul_eq_mul]
  ring

/-- Only the real parts of the Fourier coefficients are needed. -/
private theorem minor_eq_coeff (s : Seed) (W : Window) (D : Signal)
    (hD : ∀ k : ℤ, (fourierCoeff (⇑D) k).re =
      (if k = 0 then 1 else 0) - majorKernel W (-k)) (n : ℕ) :
    minor s W n = (fourierCoeff (⇑(minorSignal s W D)) (n : ℤ)).re := by
  unfold minor count major minorSignal
  induction W.rows with
  | nil => simp [fourierCoeff]
  | cons r rs ih =>
    let g : Signal := (rs.map fun u => D * rowSignal s W u).sum
    have hc : fourierCoeff (⇑(D * rowSignal s W r + g)) =
        fourierCoeff (⇑(D * rowSignal s W r)) + fourierCoeff (⇑g) :=
      fourierCoeff.add ((D * rowSignal s W r).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    simp only [List.map_cons, List.sum_cons]
    rw [hc, Pi.add_apply, Complex.add_re, coeff_row, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hD,
      neg_sub, add_sub_add_comm, ih]
    simp only [sub_eq_zero]
    by_cases h : value s W r = (n : ℤ)
    · rw [ite_eq_left h, ite_eq_left h.symm]
      ring
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
      ring

private theorem signalEnergy_bound (f : Signal) (A : Finset ℕ) :
    (∑ n ∈ A, (fourierCoeff (⇑f) (n : ℤ)).re ^ 2) ≤ signalEnergy f := by
  let g := ContinuousMap.toLp (E := ℂ) 2 haarAddCircle ℂ f
  have he : (∫ t, ‖g t‖ ^ 2 ∂haarAddCircle) = signalEnergy f := by
    apply integral_congr_ae
    have hh : ⇑g =ᵐ[haarAddCircle] ⇑f := ContinuousMap.coeFn_toAEEqFun haarAddCircle f
    filter_upwards [hh] with t ht
    rw [ht]
  rw [← he, ← tsum_sq_fourierCoeff g]
  refine le_trans ?_ ((hasSum_sq_fourierCoeff g).summable.sum_le_tsum
    (A.image (fun n : ℕ => (n : ℤ))) (fun _ _ => sq_nonneg _))
  rw [Finset.sum_image (by exact Set.injOn_of_injective Int.ofNat_injective)]
  refine Finset.sum_le_sum fun n _ => ?_
  dsimp only [g]
  rw [fourierCoeff_toLp]
  exact sq_le_sq.mpr ((Complex.abs_re_le_norm _).trans (le_abs_self _))

theorem minor_square_le_energy (s : Seed) (W : Window) (D : Signal)
    (hD : ∀ k : ℤ, (fourierCoeff (⇑D) k).re =
      (if k = 0 then 1 else 0) - majorKernel W (-k)) (A : Finset ℕ) :
    (∑ n ∈ A, minor s W n ^ 2) ≤ signalEnergy (minorSignal s W D) := by
  simp_rw [minor_eq_coeff s W D hD]
  exact signalEnergy_bound _ _

end Kontorovich.ApollonianLocalGlobal
