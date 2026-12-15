module
public import Kontorovich.ApollonianLocalGlobal.WordSignal

/-! BK (3.5) and (7.1). Recover the positive lattice point from
the pulled-back grid on both parities of the Möbius divisor. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset

private theorem minorGrid_injective (u : ℕ) (hu : 0 < u) : Function.Injective (minorGrid u) := by
  intro n m h
  have he : minorFirstScale u ≠ 0 := by unfold minorFirstScale; split <;> decide
  have hp : (u:ℤ) ≠ 0 := by omega
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  funext i
  fin_cases i
  · exact mul_left_cancel₀ (mul_ne_zero hp he) h₁
  · exact mul_left_cancel₀ hp h₂

private theorem minorGrid_even (u : ℕ) (n : Fin 2 → ℤ) :
    (2:ℤ) ∣ (minorGrid u n).1 := by
  unfold minorGrid minorFirstScale
  split
  · rename_i h
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by exact_mod_cast h) _) _
  · exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

private theorem minorGrid_mem (D : BoxEnsemble) (u : ℕ) (hu : 0 < u) (n : Fin 2 → ℤ)
    (hx : 0 < (minorGrid u n).1) (hx' : (minorGrid u n).1 ≤ 2*(D.X:ℤ))
    (hy : 0 < (minorGrid u n).2) (hy' : (minorGrid u n).2 ≤ D.Y) :
    n ∈ (divisibleBox D u).image (minorParameter u) := by
  let p := ((minorGrid u n).1.toNat/2,(minorGrid u n).2.toNat)
  have he := minorGrid_even u n
  have ha : 2*(p.1:ℤ) = (minorGrid u n).1 := by unfold p; dsimp; omega
  have hb : (p.2:ℤ) = (minorGrid u n).2 := Int.toNat_of_nonneg hy.le
  have hp : p ∈ divisibleBox D u := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,
      mem_Icc.mpr ⟨by omega,by omega⟩⟩,?_,?_⟩
    · have h : (u:ℤ) ∣ 2*(p.1:ℤ) := by
        rw [ha]
        exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      exact_mod_cast h
    · have h : (u:ℤ) ∣ (p.2:ℤ) := by rw [hb]; exact dvd_mul_right _ _
      exact_mod_cast h
  refine mem_image.mpr ⟨p,hp,minorGrid_injective u hu ?_⟩
  rw [minor_grid_parameter D u p hp]
  exact Prod.ext ha hb

theorem minorGrid_support (D : BoxEnsemble) (u : ℕ) (hu : 0 < u) (n : Fin 2 → ℤ)
    (X : ℝ) (hx : 0 < X) (hA : X ≤ D.X) (hB : 2*X ≤ D.Y)
    (h₁ : ((minorGrid u n).1:ℝ)/X ∈ Set.Ioo (1:ℝ) 2)
    (h₂ : ((minorGrid u n).2:ℝ)/X ∈ Set.Ioo (1:ℝ) 2) :
    n ∈ (divisibleBox D u).image (minorParameter u) := by
  obtain ⟨hl,hr⟩ := h₁
  obtain ⟨hl',hr'⟩ := h₂
  rw [lt_div_iff₀ hx] at hl hl'
  rw [div_lt_iff₀ hx] at hr hr'
  apply minorGrid_mem D u hu n
  · exact_mod_cast (show (0:ℝ) < (minorGrid u n).1 by linarith)
  · exact_mod_cast (show ((minorGrid u n).1:ℝ) ≤ 2*D.X by linarith)
  · exact_mod_cast (show (0:ℝ) < (minorGrid u n).2 by linarith)
  · exact_mod_cast (show ((minorGrid u n).2:ℝ) ≤ D.Y by linarith)

end Kontorovich.ApollonianLocalGlobal
