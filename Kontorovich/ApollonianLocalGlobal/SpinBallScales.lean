module

public import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith

/-! Dyadic height bands for the upper half-space volume estimate. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset

theorem spin_ball_scales (Y : ℝ) (hy : 1 ≤ Y) :
    ∃ S : Finset ℝ, (∀ t ∈ S, 0 < t ∧ t ≤ 2*Y) ∧
      (∑ t ∈ S, 256*Y/t) ≤ 1024*Y^2 ∧
      ∀ z : BKH3Coordinates, z ∈ bkH3 → h3Height z < 2*Y →
        ∃ t ∈ S, t ≤ z.2 ∧ z.2 ≤ 2*t ∧ ‖z.1‖^2 ≤ 4*Y*t := by
  classical
  have hY : 0 < Y := zero_lt_one.trans_le hy
  have h2Y : 0 < 2*Y := by positivity
  have hbig : 1 ≤ (2*Y)*(2*Y) := by nlinarith only [hy, sq_nonneg (Y-1)]
  obtain ⟨N, hN, hN'⟩ := exists_nat_pow_near hbig (by norm_num : (1:ℝ) < 2)
  let f (k : ℕ) : ℝ := (2:ℝ)^k/(2*Y)
  let S := (range (N+1)).image f
  have hfi : Function.Injective f := by
    apply StrictMono.injective
    intro i j hij
    exact div_lt_div_of_pos_right (pow_lt_pow_right₀ (by norm_num) hij) h2Y
  refine ⟨S, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
    have hk' : k ≤ N := Nat.le_of_lt_succ (mem_range.mp hk)
    exact ⟨div_pos (by positivity) h2Y, (div_le_iff₀ h2Y).mpr
      ((pow_le_pow_right₀ (by norm_num) hk').trans hN)⟩
  · have hgeom (m : ℕ) :
        (∑ k ∈ range m, (1/2:ℝ)^k) = 2 - 2*(1/2:ℝ)^m := by
      induction m with
      | zero => norm_num
      | succ m hm =>
          rw [sum_range_succ, hm, pow_succ]
          ring
    have hf (k : ℕ) : 256*Y/f k = (512*Y^2)*(1/2:ℝ)^k := by
      dsimp only [f]
      rw [div_div_eq_mul_div, one_div_pow]
      ring
    dsimp only [S]
    rw [sum_image hfi.injOn]
    simp_rw [hf]
    rw [← mul_sum, hgeom]
    calc
      _ ≤ (512*Y^2)*2 := mul_le_mul_of_nonneg_left
        (sub_le_self _ (by positivity)) (by positivity)
      _ = _ := by ring
  · intro z hz hheight
    change 0 < z.2 at hz
    have hh : ‖z.1‖^2 + z.2^2 + 1 < (2*Y)*z.2 := by
      apply (div_lt_iff₀ hz).mp
      simpa only [add_div, h3Height] using hheight
    have hzup : z.2 < 2*Y := (mul_lt_mul_iff_left₀ hz).mp
      (by nlinarith only [hh, sq_nonneg ‖z.1‖])
    have hzlo : 1 ≤ (2*Y)*z.2 := by
      nlinarith only [hh, sq_nonneg ‖z.1‖, sq_nonneg z.2]
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near hzlo (by norm_num : (1:ℝ) < 2)
    have hkn : k < N+1 := by
      by_contra! h
      have hbad := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) h
      exact (not_lt_of_ge hbad) (hk.trans_lt ((mul_lt_mul_of_pos_left hzup h2Y).trans hN'))
    have hlow : f k ≤ z.2 := (div_le_iff₀ h2Y).mpr (by simpa only [mul_comm] using hk)
    have hupp : z.2 ≤ 2*f k := by
      apply le_of_lt
      calc
        _ < (2:ℝ)^(k+1)/(2*Y) :=
          (lt_div_iff₀ h2Y).mpr (by simpa only [mul_comm] using hk')
        _ = _ := by rw [pow_succ]; dsimp [f]; ring
    refine ⟨f k, mem_image_of_mem _ (mem_range.mpr hkn), hlow, hupp, ?_⟩
    calc
      _ ≤ (2*Y)*z.2 := by nlinarith only [hh, sq_nonneg z.2]
      _ ≤ (2*Y)*(2*f k) := mul_le_mul_of_nonneg_left hupp h2Y.le
      _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
