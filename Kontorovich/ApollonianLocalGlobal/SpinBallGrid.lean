module

public import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! A square mesh on the horizontal slice of a spin ball. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

theorem spin_ball_grid (Y t : ℝ) (hy : 1 ≤ Y) (ht : 0 < t) (ht' : t ≤ 2*Y) :
    ∃ S : Finset ℂ, (S.card:ℝ) ≤ 256*Y/t ∧
      ∀ z : ℂ, ‖z‖^2 ≤ 4*Y*t → ∃ w ∈ S, ‖z-w‖ ≤ 2*t := by
  let R := Real.sqrt (4*Y/t)
  let N := ⌈R⌉
  let I := Icc (-N) N
  let grid (a : ℤ × ℤ) : ℂ := ⟨(a.1:ℝ)*t, (a.2:ℝ)*t⟩
  have hY : 0 < Y := by linarith
  have hRsq : R^2 = 4*Y/t := Real.sq_sqrt (by positivity)
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hR₁ : 1 ≤ R := by
    have hh : (1:ℝ)^2 ≤ R^2 := by
      rw [hRsq, one_pow, le_div_iff₀ ht, one_mul]
      linarith
    exact (sq_le_sq₀ (by norm_num) hR).mp hh
  have hRN : R ≤ (N:ℝ) := Int.le_ceil _
  have hNR : (N:ℝ) ≤ R + 1 := (Int.ceil_lt_add_one R).le
  have hN : 0 ≤ N := by
    exact_mod_cast hR.trans hRN
  have hI : (I.card:ℝ) = 2*(N:ℝ)+1 := by
    have hcard : (I.card:ℤ) = N + 1 - (-N) := Int.card_Icc_of_le (-N) N (by omega)
    have hh : (I.card:ℝ) = (N:ℝ) + 1 - (-(N:ℝ)) := by exact_mod_cast hcard
    linarith
  refine ⟨(I ×ˢ I).image grid, ?_, ?_⟩
  · have hc : (((I ×ˢ I).image grid).card:ℝ) ≤ (I.card:ℝ)^2 := by
      rw [pow_two, ← Nat.cast_mul, ← card_product]
      exact_mod_cast card_image_le
    have hle : (I.card:ℝ) ≤ 5*R := by linarith
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) I.card) hle 2
    refine hc.trans (hsq.trans ?_)
    rw [mul_pow, hRsq]
    apply (le_div_iff₀ ht).2
    have he : (5:ℝ)^2 * (4*Y/t) * t = 100*Y := by field_simp; ring
    rw [he]
    linarith
  · intro z hz
    have hradius : ‖z‖ ≤ R*t := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hR ht.le)).mp
      have hh : (R*t)^2 = 4*Y*t := by
        rw [mul_pow, hRsq]
        field_simp
      exact hz.trans_eq hh.symm
    have coord (x : ℝ) (hx : |x| ≤ R*t) :
        ⌊x/t⌋ ∈ I ∧ |x - (⌊x/t⌋ : ℝ)*t| ≤ t := by
      obtain ⟨hlo, hhi⟩ := abs_le.mp hx
      have hlo' : -(N:ℝ) ≤ x/t := by
        apply (le_div_iff₀ ht).2
        linarith [mul_le_mul_of_nonneg_right hRN ht.le]
      have hhi' : x/t ≤ (N:ℝ) := (div_le_iff₀ ht).2
        (hhi.trans (mul_le_mul_of_nonneg_right hRN ht.le))
      refine ⟨mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩, ?_⟩
      · simpa only [Int.cast_neg] using hlo'
      · exact_mod_cast (Int.floor_le (x/t)).trans hhi'
      · have h₀ := (le_div_iff₀ ht).1 (Int.floor_le (x/t))
        have h₁ := (div_lt_iff₀ ht).1 (Int.lt_floor_add_one (x/t))
        exact abs_le.mpr ⟨by linarith, by linarith⟩
    obtain ⟨hre, hred⟩ := coord z.re ((Complex.abs_re_le_norm z).trans hradius)
    obtain ⟨him, himd⟩ := coord z.im ((Complex.abs_im_le_norm z).trans hradius)
    let w := grid (⌊z.re/t⌋, ⌊z.im/t⌋)
    refine ⟨w, mem_image_of_mem grid (mem_product.mpr ⟨hre, him⟩), ?_⟩
    have hre' : |(z-w).re| ≤ t := hred
    have him' : |(z-w).im| ≤ t := himd
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) hre' 2
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) him' 2
    rw [sq_abs] at h₁ h₂
    nlinarith only [h₁, h₂, sq_nonneg t]

end Kontorovich.ApollonianLocalGlobal
