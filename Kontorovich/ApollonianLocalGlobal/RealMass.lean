module

public import Kontorovich.ApollonianLocalGlobal.MajorComparison
public import Kontorovich.ApollonianLocalGlobal.SincMass

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! BK §6. The triangular real factor controls the primitive row mass
in the inner interval of radius `1 / (2 * W.width)` around the target. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Classical

/-- Sine concavity gives a uniform lower bound throughout the inner interval. -/
theorem realKernel_gt_two_fifths (W : Window) (m : ℤ)
    (hm : |W.width * (m : ℝ)| ≤ 1 / 2) :
    2 / 5 * W.width < realKernel W m  := by
  by_cases hm0 : m = 0
  · simp [realKernel, hm0]
    linarith [W.width_pos]
  let z := Real.pi * W.width * (m : ℝ)
  have hz0 : z ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_pos.ne' W.width_pos.ne') (by exact_mod_cast hm0)
  have hz : |z| ≤ Real.pi / 2 := by
    calc
      |z| = Real.pi * |W.width * (m : ℝ)| := by
        simp only [z, mul_assoc, abs_mul, abs_of_nonneg Real.pi_pos.le]
      _ ≤ Real.pi * (1 / 2) := mul_le_mul_of_nonneg_left hm Real.pi_pos.le
      _ = Real.pi / 2 := by ring
  have hs : (7 / 11 : ℝ) ≤ |Real.sin z / z| := by
    rw [abs_div]
    refine (le_div_iff₀ (abs_pos.mpr hz0)).2 ?_
    have hπ : (7 / 11 : ℝ) ≤ 2 / Real.pi :=
      (le_div_iff₀ Real.pi_pos).2 (by linarith [Real.pi_lt_d4])
    exact (mul_le_mul_of_nonneg_right hπ (abs_nonneg z)).trans (Real.mul_abs_le_abs_sin hz)
  simp only [realKernel, ite_eq_right hm0]
  change 2 / 5 * W.width < W.width * (Real.sin z / z) ^ 2
  rw [← sq_abs (Real.sin z / z)]
  calc
    _ < W.width * (7 / 11 : ℝ) ^ 2 := by linarith [W.width_pos]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num) hs 2) W.width_pos.le

private theorem realKernel_ge_of_abs_le_half (W : Window) (m : ℤ)
    (hm : |W.width * (m : ℝ)| ≤ 1 / 2) :
    W.width / 4 ≤ realKernel W m := by
  linarith [realKernel_gt_two_fifths W m hm, W.width_pos]

/-- Collect the primitive pairs into a single list sum, retaining row multiplicity. -/
private theorem BoxEnsemble.sum_realAtPair_primitive (E : BoxEnsemble) (s : Seed)
    (K : ℤ → ℝ) (n : ℕ) :
    (∑ p ∈ E.primitive, realAtPair s E.window K p n) =
      (E.window.rows.map fun r => exactWeight r * K (value s E.window r - n)).sum := by
  let f (p : ℕ × ℕ) (r : Sample) : ℝ :=
    if (r.x, r.y) = p then r.weight * K (value s E.window r - n) else 0
  have interchange (rows : List Sample) :
      (∑ p ∈ E.primitive, (rows.map (f p)).sum) =
        (rows.map fun r => ∑ p ∈ E.primitive, f p r).sum := by
    induction rows with
    | nil => simp
    | cons r rs ih =>
      simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]
  change (∑ p ∈ E.primitive, (E.window.rows.map (f p)).sum) = _
  rw [interchange]
  refine congrArg List.sum (List.map_congr_left fun r hr => ?_)
  have hp : (r.x, r.y) ∈ E.box :=
    rectangularRows_mem_box E.words E.X E.Y E.spatial E.spatial_nonneg r hr
  simp only [f, Finset.sum_ite_eq, BoxEnsemble.primitive, Finset.mem_filter, hp, true_and,
    exactWeight, ite_mul, zero_mul]

/-- Primitive row mass in the inner interval supplies a pointwise lower bound
for the real factor in the shell's major term. -/
theorem BoxEnsemble.real_mass_lower (E : BoxEnsemble) (s : Seed) (n : ℕ) :
    E.window.width / 4 * (E.window.rows.map fun r =>
      if |E.window.width * ((value s E.window r - (n : ℤ) : ℤ) : ℝ)| ≤ 1 / 2
      then exactWeight r else 0).sum ≤
      ∑ p ∈ E.primitive, realAtPair s E.window (realKernel E.window) p n := by
  rw [E.sum_realAtPair_primitive]
  generalize E.window.rows = rows
  induction rows with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons, List.sum_cons, mul_add]
    refine add_le_add ?_ ih
    have hw : 0 ≤ exactWeight r := by
      unfold exactWeight
      split
      · exact r.nonneg
      · exact le_rfl
    split
    · rw [mul_comm (E.window.width / 4)]
      exact mul_le_mul_of_nonneg_left (realKernel_ge_of_abs_le_half _ _ ‹_›) hw
    · rw [mul_zero]
      exact mul_nonneg hw (realKernel_nonneg _ _)

end Kontorovich.ApollonianLocalGlobal
