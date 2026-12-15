module

public import Kontorovich.ApollonianLocalGlobal.CollisionClass
public import Kontorovich.ApollonianLocalGlobal.CollisionRoots
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open TauCeti
open scoped Matrix

abbrev CollisionSL2 := Matrix.SpecialLinearGroup (Fin 2) ℤ

/-- The proper change that normalizes a primitive representation also
records the original representation in its inverse first column. -/
theorem collisionAssembly_normalize (A B C a u v z : ℤ)
    (hdet : A*C-B^2 = a^2) (hz : A*u^2+2*B*u*v+C*v^2 = z) (hzpos : 0 < z) :
    ∃ (q b c : ℤ) (g : CollisionSL2), 0 < q ∧ 0 ≤ b ∧ b < q ∧ q*c-b^2 = a^2 ∧
      z = (Int.gcd u v : ℤ)^2*q ∧
      g • (⟨A, 2*B, C⟩ : BinaryQuadraticForm ℤ) = ⟨q, 2*b, c⟩ ∧
      u = (g⁻¹) 0 0 * (Int.gcd u v : ℤ) ∧ v = (g⁻¹) 1 0 * (Int.gcd u v : ℤ) := by
  let d := Int.gcd u v
  let u₁ := u / (d : ℤ)
  let v₁ := v / (d : ℤ)
  let q := A*u₁^2 + 2*B*u₁*v₁ + C*v₁^2
  obtain ⟨_, hprim, hq, hzq⟩ := collision_representation_div_gcd A B C u v z hz hzpos
  change Int.gcd u₁ v₁ = 1 at hprim
  change 0 < q at hq
  change z = (d : ℤ)^2*q at hzq
  obtain ⟨h, j, b, c, hj, hform, hb₀, hbq, hbdet, _⟩ :=
    collision_primitive_representation_normal_form A B C a u₁ v₁ q hdet hprim rfl hq
  let Q : CollisionSL2 := ⟨!![u₁, h; v₁, j], by simpa only [Matrix.det_fin_two_of] using hj⟩
  refine ⟨q, b, c, Q⁻¹, hq, hb₀, hbq, hbdet, hzq, ?_, ?_, ?_⟩
  · rw [← hform, Matrix.SpecialLinearGroup.SL2_inv_expl Q]
    ext <;> simp [Q, collisionPullback] <;> ring
  · rw [inv_inv]
    change u = u₁ * (d : ℤ)
    exact (Int.ediv_mul_cancel (Int.gcd_dvd_left u v)).symm
  · rw [inv_inv]
    change v = v₁ * (d : ℤ)
    exact (Int.ediv_mul_cancel (Int.gcd_dvd_right u v)).symm

private theorem collisionAssembly_first_coordinate_bound (A B C a u v : ℤ) (H K : ℕ)
    (hdet : A*C-B^2 = a^2) (ha : a ≠ 0) (hC : 0 ≤ C) (hCH : C ≤ H)
    (hscale : (H : ℤ)^2 ≤ a^2 * (K : ℤ)^2)
    (he : A*u^2+2*B*u*v+C*v^2 ≤ H) : |u| ≤ (K : ℤ) := by
  have hb : a^2*u^2 ≤ a^2*(K : ℤ)^2 := calc
    _ ≤ (C*v+B*u)^2 + a^2*u^2 := le_add_of_nonneg_left (sq_nonneg _)
    _ = C*(A*u^2+2*B*u*v+C*v^2) := (collision_complete_square A B C a u v hdet).symm
    _ ≤ C*(H : ℤ) := mul_le_mul_of_nonneg_left he hC
    _ ≤ (H : ℤ)^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hCH (by positivity)
    _ ≤ _ := hscale
  have hsq : u^2 ≤ (K : ℤ)^2 := le_of_mul_le_mul_left hb (sq_pos_of_ne_zero ha)
  simpa only [abs_of_nonneg (show 0 ≤ (K : ℤ) by positivity)] using sq_le_sq.mp hsq

theorem collisionAssembly_sl2_box (A B C a : ℤ) (g : CollisionSL2)
    (F : BinaryQuadraticForm ℤ) (H K : ℕ)
    (hdet : A*C-B^2 = a^2) (ha : a ≠ 0) (hA : 0 ≤ A) (hAH : A ≤ H)
    (hC : 0 ≤ C) (hCH : C ≤ H) (hscale : (H : ℤ)^2 ≤ a^2 * (K : ℤ)^2)
    (hF : g • (⟨A, 2*B, C⟩ : BinaryQuadraticForm ℤ) = F) (hFA : F.a ≤ H) (hFC : F.c ≤ H) :
    ∀ i j, |g i j| ≤ (K : ℤ) := by
  have bound (u v : ℤ) (he : A*u^2+2*B*u*v+C*v^2 ≤ H) : |u| ≤ (K : ℤ) ∧ |v| ≤ (K : ℤ) := by
    refine ⟨collisionAssembly_first_coordinate_bound A B C a u v H K hdet ha hC hCH hscale he, ?_⟩
    apply collisionAssembly_first_coordinate_bound C B A a v u H K
      (by simpa only [mul_comm C A] using hdet) ha hA hAH hscale
    convert he using 1
    ring
  have hz₀ : A*(g 1 1)^2 + 2*B*(g 1 1)*(-g 1 0) + C*(-g 1 0)^2 ≤ H := by
    rw [← hF, BinaryQuadraticForm.smul_a] at hFA
    convert hFA using 1
    ring
  have hz₁ : A*(-g 0 1)^2 + 2*B*(-g 0 1)*(g 0 0) + C*(g 0 0)^2 ≤ H := by
    rw [← hF, BinaryQuadraticForm.smul_c] at hFC
    convert hFC using 1
    ring
  obtain ⟨h₁₁, h₁₀⟩ := bound _ _ hz₀
  obtain ⟨h₀₁, h₀₀⟩ := bound _ _ hz₁
  intro i j
  fin_cases i <;> fin_cases j
  · exact h₀₀
  · rw [abs_neg] at h₀₁
    exact h₀₁
  · rw [abs_neg] at h₁₀
    exact h₁₀
  · exact h₁₁

end Kontorovich.ApollonianLocalGlobal
