module

public import Kontorovich.ApollonianLocalGlobal.VarjuUnipotent
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Varjú's upper and lower words and the normal form at a unit pivot. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix

def varjuUpperUnipotent {R : Type*} [CommRing R] (x : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1,x;0,1], by simp [Matrix.det_fin_two_of]⟩

/-- Add a real lower unipotent to the imaginary word in (A.6). -/
theorem varju_lower_word {R : Type*} [CommRing R] {p m : ℕ} [Fact p.Prime]
    (hp₅ : 5 ≤ p) (hm : 0 < m) (φ : ZMod (p^m) →+* R) (i : R) (hi : i^2 = -1)
    (H₁ H₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hreal : ∀ g, Matrix.SpecialLinearGroup.map φ g ∈ H₁)
    (hgamma : varjuThirdGenerator i hi ∈ H₂) (a b : ZMod (p^m)) :
    ∃ w : List (H₁ × H₂), w.length ≤ 10 ∧
      (w.map (fun g => (g.1 : Matrix.SpecialLinearGroup (Fin 2) R) * g.2)).prod =
        varjuLowerUnipotent (φ a + φ b * i) := by
  obtain ⟨w, hw, hprod⟩ := varju_imaginary_lower_word hp₅ hm φ i hi H₁ H₂ hreal hgamma b
  let L := Matrix.SpecialLinearGroup.map φ (varjuLowerUnipotent a)
  have hL : L = varjuLowerUnipotent (φ a) := by
    apply Subtype.ext
    change φ.mapMatrix !![1,0;a,1] = !![1,0;φ a,1]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  have hadd :
      varjuLowerUnipotent (φ a) * varjuLowerUnipotent (φ b*i) =
        varjuLowerUnipotent (φ a + φ b*i) := by
    apply Subtype.ext
    change !![1,0;φ a,1] * !![1,0;φ b*i,1] = !![1,0;φ a + φ b*i,1]
    rw [Matrix.mul_fin_two]
    simp
  refine ⟨(⟨L, hreal _⟩, 1) :: w, by simpa using Nat.succ_le_succ hw, ?_⟩
  simpa only [List.map_cons, List.prod_cons, Subgroup.coe_one, mul_one, hprod, hL] using hadd

/-- Conjugate the lower word by the real determinant-one Weyl matrix. -/
theorem varju_upper_word {R : Type*} [CommRing R] {p m : ℕ} [Fact p.Prime]
    (hp₅ : 5 ≤ p) (hm : 0 < m) (φ : ZMod (p^m) →+* R) (i : R) (hi : i^2 = -1)
    (H₁ H₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hreal : ∀ g, Matrix.SpecialLinearGroup.map φ g ∈ H₁)
    (hgamma : varjuThirdGenerator i hi ∈ H₂) (a b : ZMod (p^m)) :
    ∃ w : List (H₁ × H₂), w.length ≤ 12 ∧
      (w.map (fun g => (g.1 : Matrix.SpecialLinearGroup (Fin 2) R) * g.2)).prod =
        varjuUpperUnipotent (φ a + φ b * i) := by
  obtain ⟨w, hw, hprod⟩ := varju_lower_word hp₅ hm φ i hi H₁ H₂ hreal hgamma (-a) (-b)
  let J₀ : Matrix.SpecialLinearGroup (Fin 2) (ZMod (p^m)) :=
    ⟨!![0,-1;1,0], by simp [Matrix.det_fin_two_of]⟩
  let J := Matrix.SpecialLinearGroup.map φ J₀
  have hJ : (J : Matrix (Fin 2) (Fin 2) R) = !![0,-1;1,0] := by
    change φ.mapMatrix !![0,-1;1,0] = !![0,-1;1,0]
    ext x y
    fin_cases x <;> fin_cases y <;> simp [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  have hJi : (↑(J⁻¹) : Matrix (Fin 2) (Fin 2) R) = !![0,1;-1,0] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hJ, Matrix.adjugate_fin_two_of]
    simp
  have hc : J * varjuLowerUnipotent (φ (-a) + φ (-b)*i) * J⁻¹ =
      varjuUpperUnipotent (φ a + φ b*i) := by
    apply Subtype.ext
    change (J : Matrix (Fin 2) (Fin 2) R) * !![1,0;φ (-a) + φ (-b)*i,1] * ((J⁻¹ : Matrix.SpecialLinearGroup (Fin 2) R).val) =
      !![1,φ a + φ b*i;0,1]
    rw [hJ, hJi, Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp [map_neg, add_comm]
  let K : H₁ := ⟨J, hreal J₀⟩
  refine ⟨[(K,1)] ++ w ++ [(K⁻¹,1)], ?_, ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · simpa only [K, List.map_append, List.prod_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, Subgroup.coe_one, Subgroup.coe_inv, mul_one, hprod] using hc

/-- The upper–lower–upper factorization for a determinant-one matrix whose
lower-left entry is a unit. -/
theorem varju_unit_lower_left_normal_form {R : Type*} [CommRing R]
    (g : Matrix.SpecialLinearGroup (Fin 2) R) (hc : IsUnit (g.val 1 0)) :
    ∃ u v : R, varjuUpperUnipotent u * varjuLowerUnipotent (g.val 1 0) *
      varjuUpperUnipotent v = g := by
  induction g using Matrix.SpecialLinearGroup.fin_two_induction with
  | h a b c d hdet =>
    change IsUnit c at hc
    obtain ⟨t, ht⟩ := hc
    let u : R := (a-1) * (↑t⁻¹ : R)
    let v : R := (d-1) * (↑t⁻¹ : R)
    have hcinv : c * (↑t⁻¹ : R) = 1 := by rw [← ht, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hinvc : (↑t⁻¹ : R) * c = 1 := by rwa [mul_comm]
    have hu : u*c = a-1 := by dsimp [u]; rw [mul_assoc, hinvc, mul_one]
    have hv : c*v = d-1 := by
      dsimp [v]
      rw [mul_left_comm, hcinv, mul_one]
    have hua : 1+u*c = a := by rw [hu]; ring
    have hvd : c*v+1 = d := by rw [hv]; ring
    have hbc : ((1+u*c)*v+u)*c = b*c := by
      calc
        _ = (1+u*c)*(c*v+1)-1 := by ring
        _ = a*d-1 := by rw [hua, hvd]
        _ = _ := by linear_combination hdet
    have hb : (1+u*c)*v+u = b := by
      have hh := congrArg (fun z : R => z * (↑t⁻¹ : R)) hbc
      simpa only [mul_assoc, hcinv, mul_one] using hh
    refine ⟨u, v, Subtype.ext ?_⟩
    change !![1,u;0,1] * !![1,0;c,1] * !![1,v;0,1] = !![a,b;c,d]
    rw [Matrix.mul_fin_two, Matrix.mul_fin_two]
    simp only [one_mul, mul_one, mul_zero, add_zero, zero_add]
    conv_rhs => rw [← hua]
    rw [hb, hvd]

end Kontorovich.ApollonianLocalGlobal
