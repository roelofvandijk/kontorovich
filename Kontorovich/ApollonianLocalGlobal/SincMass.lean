module

public import Kontorovich.ApollonianLocalGlobal.Ensemble
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The real factor in the triangular major-arc kernel has uniformly bounded mass. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open CircleMethod

/-- The real factor of `majorKernel`, including the value at zero. -/
def realKernel (W : Window) (m : ℤ) : ℝ :=
  let t := Real.pi * W.width * (m : ℝ)
  let sinc := if m = 0 then (1 : ℝ) else Real.sin t / t
  W.width * sinc ^ 2

theorem majorKernel_eq_realKernel_mul (W : Window) (m : ℤ) :
    majorKernel W m = realKernel W m *
      ∑ q ∈ Finset.Ico 1 W.Q, ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        (stdExp ((a : ℝ) * m / q)).re := rfl

theorem realKernel_nonneg (W : Window) (m : ℤ) : 0 ≤ realKernel W m := by
  unfold realKernel
  exact mul_nonneg W.width_pos.le (sq_nonneg _)

private theorem realKernel_le (W : Window) (m : ℤ) :
    realKernel W m ≤ 4 * W.width / (1 + |W.width * (m : ℝ)|) ^ 2 := by
  let u := W.width * (m : ℝ)
  let z := Real.pi * W.width * (m : ℝ)
  let sinc := if m = 0 then (1 : ℝ) else Real.sin z / z
  have hz : z = Real.pi * u := by simp only [z, u, mul_assoc]
  have hzabs : |z| = Real.pi * |u| := by rw [hz, abs_mul, abs_of_nonneg Real.pi_pos.le]
  have hz0 (hm : m ≠ 0) : z ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_pos.ne' W.width_pos.ne') (by exact_mod_cast hm)
  have hsinc : |sinc| ≤ 1 := by
    by_cases hm : m = 0
    · simp [sinc, hm]
    · simp only [sinc, ite_eq_right hm, abs_div]
      exact (div_le_one (abs_pos.mpr (hz0 hm))).2 Real.abs_sin_le_abs
  have hprod : |sinc| * (1 + |u|) ≤ 2 := by
    by_cases hu : |u| ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.mpr hsinc) (abs_nonneg u)]
    · have hzu : 1 + |u| ≤ |z| := by
        rw [hzabs]
        nlinarith [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (abs_nonneg u)]
      have hm : m ≠ 0 := by
        intro hm
        exact hu (by simp [u, hm])
      calc
        _ ≤ |sinc| * |z| := mul_le_mul_of_nonneg_left hzu (abs_nonneg _)
        _ = |Real.sin z| := by
          simp only [sinc, ite_eq_right hm, abs_div]
          exact div_mul_cancel₀ _ (abs_ne_zero.mpr (hz0 hm))
        _ ≤ 2 := (Real.abs_sin_le_one _).trans (by norm_num)
  have hb : |sinc| ≤ 2 / (1 + |u|) := (le_div_iff₀ (by positivity)).2 hprod
  change W.width * sinc ^ 2 ≤ 4 * W.width / (1 + |u|) ^ 2
  calc
    _ = W.width * |sinc| ^ 2 := by rw [sq_abs]
    _ ≤ W.width * (2 / (1 + |u|)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hb 2) W.width_pos.le
    _ = _ := by rw [div_pow]; ring

private def boundedPrimitive (t : ℝ) : ℝ := t / (1 + |t|)

private theorem abs_boundedPrimitive_le (t : ℝ) : |boundedPrimitive t| ≤ 1 := by
  rw [boundedPrimitive, abs_div, abs_of_nonneg (by positivity : 0 ≤ 1 + |t|)]
  exact (div_le_one (by positivity)).2 (by linarith)

private theorem boundedPrimitive_step (t w : ℝ) (hw₀ : 0 ≤ w) (hw₁ : w ≤ 1) :
    w / (2 * (1 + |t|) ^ 2) ≤ boundedPrimitive (t + w) - boundedPrimitive t := by
  have hden : 0 < (1 + |t|) * (1 + |t + w|) := by positivity
  have hcomp : (1 + |t|) * (1 + |t + w|) ≤ 2 * (1 + |t|) ^ 2 := by
    have ht : 1 + |t + w| ≤ 2 * (1 + |t|) := by
      linarith [abs_add_le t w, abs_of_nonneg hw₀, abs_nonneg t]
    calc
      _ ≤ (1 + |t|) * (2 * (1 + |t|)) := mul_le_mul_of_nonneg_left ht (by positivity)
      _ = _ := by ring
  refine (div_le_div_of_nonneg_left hw₀ hden hcomp).trans ((div_le_iff₀ hden).2 ?_)
  have hmul :
      (boundedPrimitive (t + w) - boundedPrimitive t) * ((1 + |t|) * (1 + |t + w|)) =
        w + ((t + w) * |t| - t * |t + w|) := by
    have ha : (1 + |t|) ≠ 0 := by positivity
    have hb : (1 + |t + w|) ≠ 0 := by positivity
    unfold boundedPrimitive
    field_simp
    ring
  rw [hmul]
  suffices 0 ≤ (t + w) * |t| - t * |t + w| by linarith
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht, abs_of_nonneg (add_nonneg ht hw₀)]
    ring_nf
    exact le_rfl
  · have ht' : t ≤ 0 := le_of_not_ge ht
    by_cases hr : 0 ≤ t + w
    · rw [abs_of_nonpos ht', abs_of_nonneg hr]
      nlinarith [mul_nonneg hr (neg_nonneg.mpr ht')]
    · rw [abs_of_nonpos ht', abs_of_nonpos (le_of_not_ge hr)]
      ring_nf
      exact le_rfl

/-- Uniform mass over any finite set of target integers. -/
theorem sum_realKernel_le (W : Window) (hw : W.width ≤ 1) (v : ℤ) (A : Finset ℕ) :
    (∑ n ∈ A, realKernel W (v - n)) ≤ 16 := by
  let N := A.sup id + 1
  let t (n : ℕ) := W.width * ((n : ℝ) - (v : ℝ))
  let f (n : ℕ) := boundedPrimitive (t n)
  have hA : A ⊆ Finset.range N := fun n hn =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have hstep (n : ℕ) : realKernel W (v - n) ≤ 8 * (f (n + 1) - f n) := by
    have ht : t (n + 1) = t n + W.width := by simp only [t, Nat.cast_add, Nat.cast_one]; ring
    have he : W.width * ((v - (n : ℤ) : ℤ) : ℝ) = -t n := by
      simp only [t, Int.cast_sub, Int.cast_natCast]
      ring
    change _ ≤ 8 * (boundedPrimitive (t (n + 1)) - boundedPrimitive (t n))
    refine (realKernel_le W _).trans ?_
    rw [he, abs_neg, ht]
    convert mul_le_mul_of_nonneg_left (boundedPrimitive_step (t n) W.width W.width_pos.le hw)
      (by norm_num : (0 : ℝ) ≤ 8) using 1
    have ha : (1 + |t n|) ≠ 0 := by positivity
    field_simp
    ring
  have htel (k : ℕ) :
      (∑ n ∈ Finset.range k, (f (n + 1) - f n)) = f k - f 0 := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  calc
    _ ≤ ∑ n ∈ Finset.range N, realKernel W (v - n) :=
      Finset.sum_le_sum_of_subset_of_nonneg hA fun n _ _ => realKernel_nonneg W (v - n)
    _ ≤ ∑ n ∈ Finset.range N, 8 * (f (n + 1) - f n) :=
      Finset.sum_le_sum fun n _ => hstep n
    _ = 8 * (f N - f 0) := by rw [← Finset.mul_sum, htel]
    _ ≤ 16 := by
      have hN := (abs_le.mp (abs_boundedPrimitive_le (t N))).2
      have h0 := (abs_le.mp (abs_boundedPrimitive_le (t 0))).1
      change f N ≤ 1 at hN
      change -1 ≤ f 0 at h0
      linarith

end Kontorovich.ApollonianLocalGlobal
