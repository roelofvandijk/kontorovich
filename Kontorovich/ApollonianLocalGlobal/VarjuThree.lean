module

public import Kontorovich.ApollonianLocalGlobal.VarjuAssembly
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The ternary congruence kernel in Varjú's Lemma A.4. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped Matrix Classical
open Matrix

local notation "MG" => Matrix (Fin 2) (Fin 2) GaussianInt
local notation "MR" => Matrix (Fin 2) (Fin 2) ℤ
abbrev threeGamma := bkAppendixGenerator 2
abbrev threeC := (bkAppendixGenerator 2).val
abbrev threeD := ((bkAppendixGenerator 2)⁻¹).val

def threeMatRed (q : ℕ) : MG →+* Matrix (Fin 2) (Fin 2) (BKGaussianResidue q) :=
  (Ideal.Quotient.mk (bkGaussianLevelIdeal q)).mapMatrix

def threeIntMat : MR →+* MG := (Int.castRingHom GaussianInt).mapMatrix

def threeTraceMat (a b c : ℤ) : MR := !![a,b;c,-a]

private theorem threeMatRed_eq_iff (q : ℕ) (A B : MG) :
    threeMatRed q A = threeMatRed q B ↔ ∃ V : MG, A = B + (q : GaussianInt) • V := by
  constructor
  · intro h
    have H (i j : Fin 2) : (q : GaussianInt) ∣ A i j - B i j := by
      have hh := congrArg (fun M : Matrix (Fin 2) (Fin 2) (BKGaussianResidue q) => M i j) h
      change Ideal.Quotient.mk (bkGaussianLevelIdeal q) (A i j) =
        Ideal.Quotient.mk (bkGaussianLevelIdeal q) (B i j) at hh
      rwa [Ideal.Quotient.mk_eq_mk_iff_sub_mem, bkGaussianLevelIdeal, Ideal.mem_span_singleton] at hh
    choose V hV using H
    refine ⟨V, Matrix.ext fun i j => ?_⟩
    change A i j = B i j + (q : GaussianInt) * V i j
    rw [← hV]
    ring
  · rintro ⟨V,hV⟩
    apply Matrix.ext
    intro i j
    change Ideal.Quotient.mk (bkGaussianLevelIdeal q) (A i j) =
      Ideal.Quotient.mk (bkGaussianLevelIdeal q) (B i j)
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, bkGaussianLevelIdeal, Ideal.mem_span_singleton]
    have he := congrArg (fun M : MG => M i j) hV
    change A i j = B i j + (q : GaussianInt) * V i j at he
    exact ⟨V i j, by rw [he]; ring⟩

private theorem threeMatRed_smul (q : ℕ) (a : GaussianInt) (A : MG) :
    threeMatRed q (a • A) =
      Ideal.Quotient.mk (bkGaussianLevelIdeal q) a • threeMatRed q A := by
  apply Matrix.ext
  intro i j
  change Ideal.Quotient.mk (bkGaussianLevelIdeal q) (a * A i j) =
    Ideal.Quotient.mk (bkGaussianLevelIdeal q) a * Ideal.Quotient.mk (bkGaussianLevelIdeal q) (A i j)
  exact map_mul _ _ _

private theorem three_scalar_zero (q : ℕ) :
    (q : BKGaussianResidue q) = 0 := by
  rw [← map_natCast (Ideal.Quotient.mk (bkGaussianLevelIdeal q))]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))

private theorem three_traces (q : ℕ) (hq : q ≠ 0) (g : BKGaussianSL2)
    (X : MG) (hX : g.val = 1 + (q : GaussianInt) • X) :
    X.trace = -(q : GaussianInt) * X.det := by
  have hex : ((1 : MG) + (q : GaussianInt) • X).det =
      1 + (q : GaussianInt) * (X.trace + (q : GaussianInt) * X.det) := by
    simp [Matrix.det_fin_two, Matrix.trace, Fin.sum_univ_two]
    ring
  rw [← hX, g.2, left_eq_add] at hex
  have hz : (q : GaussianInt) ≠ 0 := Nat.cast_ne_zero.mpr hq
  have he := (mul_eq_zero.mp (by solve_by_elim)).resolve_left hz
  linear_combination he

private theorem three_linear_span (X : MG) (hX : (3 : GaussianInt) ∣ X.trace) :
    ∃ (a b c d e f : ℤ),
      threeMatRed 3 X = threeMatRed 3
        (threeIntMat (threeTraceMat a b c) + threeC * threeIntMat (threeTraceMat 0 d e) * threeD +
          (threeC*threeC) * threeIntMat (threeTraceMat 0 f 0) * (threeD*threeD)) := by
  obtain ⟨t,ht⟩ := hX
  rw [Matrix.trace, Fin.sum_univ_two] at ht
  change X 0 0 + X 1 1 = 3*t at ht
  have h11 : X 1 1 = -(X 0 0) + 3*t := by linear_combination ht
  let d := 2*((X 0 0).im + (X 0 1).im + (X 1 0).im)
  let e := -(X 1 0).im
  let f := 2*((X 0 0).im - (X 0 1).im + (X 1 0).im)
  let a := (X 0 0).re + d - 4*e + 2*f
  let b := (X 0 1).re + 3*d + 16*e + 15*f
  let c := (X 1 0).re + d + 3*e + 4*f
  let u := 7*(X 0 0).im - 4*(X 0 1).im + 4*(X 1 0).im
  let v := -8*(X 0 0).im + 3*(X 0 1).im - 8*(X 1 0).im
  let w := -(X 1 0).im
  let E : MG := !![0,1;0,0]
  let F : MG := !![0,0;1,0]
  have hY₀ : threeIntMat (threeTraceMat 0 d e) =
      (d : GaussianInt) • E + (e : GaussianInt) • F := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [threeIntMat, threeTraceMat, E, F]
  have hZ₀ : threeIntMat (threeTraceMat 0 f 0) = (f : GaussianInt) • E := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [threeIntMat, threeTraceMat, E]
  have hE : threeC*E*threeD = !![⟨-1,-2⟩,⟨-3,4⟩; -1,⟨1,2⟩] := by decide
  have hF : threeC*F*threeD = !![⟨4,-8⟩,-16;⟨-3,-4⟩,⟨-4,8⟩] := by decide
  have hE₂ : (threeC*threeC)*E*(threeD*threeD) = !![⟨-2,-8⟩,⟨-15,8⟩;-4,⟨2,8⟩] := by decide
  refine ⟨a,b,c,d,e,f,(threeMatRed_eq_iff _ _ _).mpr ⟨
    !![⟨0,u⟩,⟨0,v⟩;⟨0,w⟩,t+⟨0,-u⟩],?_⟩⟩
  rw [hY₀,hZ₀,mul_add,add_mul,mul_smul_comm,mul_smul_comm,
    smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,hE,hF,hE₂]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> apply Zsqrtd.ext <;>
    simp [threeIntMat, threeTraceMat, a,b,c,d,e,f,u,v,w,h11,Zsqrtd.re_mul,Zsqrtd.im_mul] <;> ring

private theorem three_approx_mul {R : Type*} [CommRing R] {d : R} (hd : d*d = 0)
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (1 + d • A) * (1 + d • B) = 1 + d • (A+B) := by
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_smul, hd, zero_smul, add_zero, smul_add]
  (expose_names; exact add_assoc 1 (d • A) (d • B))

private theorem three_approx_conj {R : Type*} [CommRing R] (d : R)
    (A U V : Matrix (Fin 2) (Fin 2) R) (h : U*V = 1) :
    U * (1 + d • A) * V = 1 + d • (U*A*V) := by
  rw [mul_add, mul_one, mul_smul_comm, add_mul, smul_mul_assoc, h]

private theorem three_approx_commute {R : Type*} [CommRing R] {d : R}
    (h : (3 : R)*d = 0) (X Y : Matrix (Fin 2) (Fin 2) R) :
    (1 + d • X) * (1 + (3 : R) • Y) = (1 + (3 : R) • Y) * (1 + d • X) := by
  have hh : d * (3 : R) = 0 := (mul_comm _ _).trans h
  simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm,
    smul_add, smul_smul, h, hh, zero_smul, add_zero]
  abel

def threeRealCorrection (q : ℕ) (a b c : ℤ) : VarjuRealSL :=
  varjuLower ((q : ℤ)*(c-a)) * varjuUpper (4*q*(b+a)) *
    (varjuLower 1 * varjuUpper (- (4*q*a)) * (varjuLower 1)⁻¹)

private theorem threeRealCorrection_mem (q : ℕ) (a b c : ℤ) :
    threeRealCorrection q a b c ∈ varjuRealGenerated := by
  let H := varjuRealGenerated
  have hu (k : ℤ) := (varjuRealGenerated_elementary k).1
  have hl (k : ℤ) := (varjuRealGenerated_elementary k).2.1
  unfold threeRealCorrection
  rw [mul_assoc (4 : ℤ) (q : ℤ) (b+a), mul_assoc (4 : ℤ) (q : ℤ) a, ← mul_neg]
  exact H.mul_mem (H.mul_mem (hl _) (hu _))
    (H.mul_mem (H.mul_mem (hl _) (hu _)) (H.inv_mem (hl _)))

private theorem threeRealCorrection_approx (q : ℕ) (hq : 3 ∣ q) (a b c : ℤ) :
    threeMatRed (3*q) (varjuGaussianLift 0 (threeRealCorrection q a b c)).val =
      1 + (q : BKGaussianResidue (3*q)) • threeMatRed (3*q) (threeIntMat (threeTraceMat a b c)) := by
  let R := BKGaussianResidue (3*q)
  let r : R := q
  let ρ := (threeMatRed (3*q)).comp threeIntMat
  have hr : (3 : R)*r = 0 := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, r] using three_scalar_zero (3*q)
  have hrr : r*r = 0 := by
    obtain ⟨k,hk⟩ := hq
    have hh : r = (k : R)*3 := by
      change (q : R) = _
      have h := congrArg (fun n : ℕ => (n : R)) hk
      simpa only [Nat.cast_mul, Nat.cast_ofNat, mul_comm] using h
    calc
      _ = ((k : R)*3)*r := congrArg (· * r) hh
      _ = 0 := by rw [mul_assoc,hr,mul_zero]
  have h4 : (4 : R)*r = r := by linear_combination hr
  have hLift (g : VarjuRealSL) : (varjuGaussianLift 0 g).val = threeIntMat g.val := by
    simp [varjuGaussianLift,varjuConjugator,threeIntMat,SpecialLinearGroup.map]
  rw [hLift]
  change ρ (threeRealCorrection q a b c).val = 1 + r • ρ (threeTraceMat a b c)
  have hρ (a b c d : ℤ) : ρ !![a,b;c,d] =
      !![(a:R),(b:R);(c:R),(d:R)] := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [ρ,threeMatRed,threeIntMat, RingHom.mapMatrix_apply]
  have hL (s : ℤ) : ρ (varjuLower s).val = !![1,0;(s:R),1] := by
    rw [varjuLower_matrix,hρ]
    simp
  have hU (s : ℤ) : ρ (varjuUpper s).val = !![1,(s:R);0,1] := by
    rw [varjuUpper_matrix,hρ]
    simp
  have hLi : (varjuLower 1)⁻¹ = varjuLower (-1) := by
    unfold varjuLower
    rw [SpecialLinearGroup.transvection_inv]
  let L : Matrix (Fin 2) (Fin 2) R := !![1,0;1,1]
  let L' : Matrix (Fin 2) (Fin 2) R := !![1,0;-1,1]
  let X : Matrix (Fin 2) (Fin 2) R := !![0,0;(c:R)-(a:R),0]
  let Y : Matrix (Fin 2) (Fin 2) R := !![0,(b:R)+(a:R);0,0]
  let Z : Matrix (Fin 2) (Fin 2) R := !![0,-(a:R);0,0]
  have hX : ρ (varjuLower ((q:ℤ)*(c-a))).val = 1 + r • X := by
    rw [hL]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [X,r,Int.cast_mul,Int.cast_sub]
  have hY : ρ (varjuUpper (4*q*(b+a))).val = 1 + r • Y := by
    rw [hU]
    have hh : (Int.cast (4 * (q : ℤ) * (b+a)) : R) = r*((b:R)+(a:R)) := by
      simp only [Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Int.cast_add,show (q:R)=r from rfl,h4]
    rw [hh]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Y]
  have hZ : ρ (varjuUpper (-(4*q*a))).val = 1 + r • Z := by
    rw [hU]
    have hh : (Int.cast (-(4 * (q : ℤ) * a)) : R) = r*-(a:R) := by
      simp only [Int.cast_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,
        show (q:R)=r from rfl,h4,mul_neg]
    rw [hh]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp [Z]
  have hL₁ : ρ (varjuLower 1).val = L := by simp [hL,L]
  have hL₂ : ρ (varjuLower (-1)).val = L' := by simp [hL,L']
  have hLL' : L*L' = 1 := by
    dsimp [L,L']
    rw [Matrix.mul_fin_two]
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  unfold threeRealCorrection
  rw [hLi]
  change ρ ((varjuLower _).val * (varjuUpper _).val *
    ((varjuLower 1).val * (varjuUpper _).val * (varjuLower (-1)).val)) = _
  rw [map_mul,map_mul,map_mul,map_mul,hX,hY,hZ,hL₁,hL₂,
    three_approx_conj r Z L L' hLL',three_approx_mul hrr,three_approx_mul hrr]
  congr 2
  rw [threeTraceMat,hρ]
  dsimp [L,L',X,Y,Z]
  rw [Matrix.mul_fin_two,Matrix.mul_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

private theorem threeRealCorrection_near (q : ℕ) (hq : 3 ∣ q) (a b c : ℤ) :
    bkAppendixReduction 3 (varjuGaussianLift 0 (threeRealCorrection q a b c)) = 1 := by
  let A := (varjuGaussianLift 0 (threeRealCorrection q a b c)).val
  let X := threeIntMat (threeTraceMat a b c)
  have h : threeMatRed (3*q) (A - (q : GaussianInt) • X) = threeMatRed (3*q) 1 := by
    rw [map_sub,threeMatRed_smul,map_natCast,threeRealCorrection_approx q hq,map_one,add_sub_cancel_right]
  obtain ⟨W,hW⟩ := (threeMatRed_eq_iff _ _ _).mp h
  obtain ⟨k,hk⟩ := hq
  apply Subtype.ext
  change threeMatRed 3 A = 1
  rw [← map_one (threeMatRed 3)]
  apply (threeMatRed_eq_iff _ _ _).mpr
  refine ⟨(k : GaussianInt) • X + (q : GaussianInt) • W,?_⟩
  have he := (sub_eq_iff_eq_add).mp hW
  rw [he,smul_add,smul_smul,smul_smul,Nat.cast_mul]
  have hq' : (q : GaussianInt) = 3*(k : GaussianInt) := by rw [hk,Nat.cast_mul,Nat.cast_ofNat]
  rw [hq']
  simp [add_assoc]
  dsimp only [Nat.cast]
  noncomm_ring

def threeWord (a b c : BKGaussianSL2) : BKGaussianSL2 :=
  a * (threeGamma * b * threeGamma⁻¹) * ((threeGamma*threeGamma) * c * (threeGamma⁻¹*threeGamma⁻¹))

private theorem threeWord_near {a b c : BKGaussianSL2}
    (ha : bkAppendixReduction 3 a = 1)
    (hb : bkAppendixReduction 3 b = 1)
    (hc : bkAppendixReduction 3 c = 1) :
    bkAppendixReduction 3 (threeWord a b c) = 1 := by
  unfold threeWord
  simp only [map_mul,map_inv,ha,hb,hc,mul_one,mul_inv_cancel,one_mul]
  rw [show (bkAppendixReduction 3 threeGamma) * (bkAppendixReduction 3 threeGamma) *
    ((bkAppendixReduction 3 threeGamma)⁻¹ * (bkAppendixReduction 3 threeGamma)⁻¹) = 1 by
      simp [mul_assoc]]

private theorem threeWord_step (q : ℕ) (hq : 3 ∣ q) (hq₀ : q ≠ 0)
    (g a b c : BKGaussianSL2)
    (ha : bkAppendixReduction 3 a = 1) (hb : bkAppendixReduction 3 b = 1)
    (hc : bkAppendixReduction 3 c = 1)
    (he : bkAppendixReduction q (threeWord a b c) = bkAppendixReduction q g) :
    ∃ x y z : VarjuRealSL, x ∈ varjuRealGenerated ∧ y ∈ varjuRealGenerated ∧
      z ∈ varjuRealGenerated ∧
      bkAppendixReduction 3 (varjuGaussianLift 0 x) = 1 ∧
      bkAppendixReduction 3 (varjuGaussianLift 0 y) = 1 ∧
      bkAppendixReduction 3 (varjuGaussianLift 0 z) = 1 ∧
      bkAppendixReduction (3*q) (threeWord
        (a * varjuGaussianLift 0 x) (b * varjuGaussianLift 0 y) (c * varjuGaussianLift 0 z)) =
        bkAppendixReduction (3*q) g := by
  let R := BKGaussianResidue (3*q)
  let M := Matrix (Fin 2) (Fin 2) R
  let ρ := threeMatRed (3*q)
  let r : R := q
  let w := threeWord a b c
  let s := w⁻¹ * g
  have hs : bkAppendixReduction q s = 1 := by
    change bkAppendixReduction q (w⁻¹ * g) = 1
    rw [map_mul,map_inv,he,inv_mul_cancel]
  have hs' : threeMatRed q s.val = threeMatRed q 1 := by
    have hh := congrArg Subtype.val hs
    change threeMatRed q s.val = 1 at hh
    rwa [map_one]
  obtain ⟨X,hX⟩ := (threeMatRed_eq_iff _ _ _).mp hs'
  have ht := three_traces q hq₀ s X hX
  have ht' : (3 : GaussianInt) ∣ X.trace := by
    obtain ⟨k,hk⟩ := hq
    refine ⟨-(k : GaussianInt)*X.det,?_⟩
    rw [ht,hk,Nat.cast_mul]
    push_cast
    ring
  obtain ⟨a₁,b₁,c₁,d₁,e₁,f₁,hspan⟩ := three_linear_span X ht'
  let x := threeRealCorrection q a₁ b₁ c₁
  let y := threeRealCorrection q 0 d₁ e₁
  let z := threeRealCorrection q 0 f₁ 0
  let E := varjuGaussianLift 0
  refine ⟨x,y,z,threeRealCorrection_mem _ _ _ _,threeRealCorrection_mem _ _ _ _,
    threeRealCorrection_mem _ _ _ _,threeRealCorrection_near _ hq _ _ _,
    threeRealCorrection_near _ hq _ _ _,threeRealCorrection_near _ hq _ _ _,?_⟩
  let X₁ := threeIntMat (threeTraceMat a₁ b₁ c₁)
  let Y₁ := threeIntMat (threeTraceMat 0 d₁ e₁)
  let Z₁ := threeIntMat (threeTraceMat 0 f₁ 0)
  let G := threeGamma * threeGamma
  let U := threeGamma * b * threeGamma⁻¹
  let V := G * c * G⁻¹
  let Y₂ := threeC * Y₁ * threeD
  let Z₂ := G.val * Z₁ * (G⁻¹).val
  have hG : G⁻¹ = threeGamma⁻¹ * threeGamma⁻¹ := _root_.mul_inv_rev _ _
  have hE : w = a * U * V := by simp only [w,threeWord,U,V,G,hG]
  have hZ₂ : Z₂ = (threeC*threeC)*Z₁*(threeD*threeD) := by
    change G.val * Z₁ * (G⁻¹).val = _
    rw [hG]
    rfl
  change threeMatRed 3 X = threeMatRed 3
    (X₁+Y₂+(threeC*threeC)*Z₁*(threeD*threeD)) at hspan
  rw [← hZ₂] at hspan
  obtain ⟨T,hT⟩ := (threeMatRed_eq_iff _ _ _).mp hspan
  have hr : (3 : R)*r = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,r] using three_scalar_zero (3*q)
  have hr' : r*(3 : R) = 0 := (mul_comm _ _).trans hr
  have hrr : r*r = 0 := by
    obtain ⟨k,hk⟩ := hq
    have h := congrArg (fun n : ℕ => (n:R)) hk
    have hk' : r = (k:R)*3 := by simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_comm] using h
    calc
      _ = ((k:R)*3)*r := congrArg (· * r) hk'
      _ = 0 := by rw [mul_assoc,hr,mul_zero]
  have h3 (A : MG) : ρ ((3 : GaussianInt) • A) = (3 : R) • ρ A := by
    change threeMatRed (3*q) ((3 : GaussianInt) • A) = _
    rw [threeMatRed_smul]
    exact congrArg (· • ρ A) (map_natCast (Ideal.Quotient.mk (bkGaussianLevelIdeal (3*q))) 3)
  have hspan' : r • ρ X = r • (ρ X₁+ρ Y₂+ρ Z₂) := by
    rw [hT]
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); simp only [map_add,h3,smul_add,smul_smul,hr',zero_smul,add_zero])
  let near (A : M) := ∃ Y : M, A = 1 + (3 : R) • Y
  have hnear (f : BKGaussianSL2) (hf : bkAppendixReduction 3 f = 1) : near (ρ f.val) := by
    have hf' := congrArg Subtype.val hf
    change threeMatRed 3 f.val = 1 at hf'
    rw [← map_one (threeMatRed 3)] at hf'
    obtain ⟨Z,hZ⟩ := (threeMatRed_eq_iff _ _ _).mp hf'
    exact ⟨ρ Z, by rw [hZ,map_add,map_one]; erw [h3]⟩
  have hU : bkAppendixReduction 3 U = 1 := by
    change bkAppendixReduction 3 (threeGamma * b * threeGamma⁻¹) = 1
    rw [map_mul,map_mul,hb,mul_one,map_inv,mul_inv_cancel]
  have hV : bkAppendixReduction 3 V = 1 := by
    change bkAppendixReduction 3 (G * c * G⁻¹) = 1
    rw [map_mul,map_mul,hc,mul_one,map_inv,mul_inv_cancel]
  have hAU : near (ρ a.val * ρ U.val) := by
    rw [← map_mul]
    exact hnear (a*U) (by rw [map_mul,ha,hU,mul_one])
  have left (A Z : M) (hA : near A) : A * (r • Z) = r • Z := by
    obtain ⟨P,rfl⟩ := hA
    rw [add_mul,one_mul,smul_mul_assoc,mul_smul_comm,smul_smul,hr,zero_smul,add_zero]
  have right (A Z : M) (hA : near A) : (r • Z) * A = r • Z := by
    obtain ⟨P,rfl⟩ := hA
    rw [mul_add,mul_one,mul_smul_comm,smul_mul_assoc,smul_smul,hr,zero_smul,add_zero]
  have pair (A B X Y : M) (hA : near A) (hB : near B) :
      (A+r•X)*(B+r•Y) = A*B+r•(X+Y) := by
    rw [add_mul,mul_add,mul_add,left A Y hA,right B X hB,
      smul_mul_assoc,mul_smul_comm,smul_smul,hrr,zero_smul,add_zero,smul_add]
    abel
  have upd (A X : M) (hA : near A) : A * (1+r•X) = A+r•X := by
    rw [mul_add,mul_one,left A X hA]
  have hconj (f v : BKGaussianSL2) (Y : MG) (h : ρ v.val = 1+r•ρ Y) :
      ρ (f*v*f⁻¹).val = 1+r•ρ (f.val*Y*(f⁻¹).val) := by
    have hff : ρ f.val * ρ (f⁻¹).val = 1 := by
      rw [← map_mul]
      change ρ (f*f⁻¹).val = _
      rw [mul_inv_cancel]
      exact map_one ρ
    change ρ (f.val*v.val*(f⁻¹).val) = _
    rw [map_mul,map_mul,h,three_approx_conj r _ _ _ hff,map_mul,map_mul]
  have hx : ρ (E x).val = 1+r•ρ X₁ := threeRealCorrection_approx q hq _ _ _
  have hy : ρ (threeGamma * E y * threeGamma⁻¹).val = 1+r•ρ Y₂ :=
    hconj threeGamma (E y) Y₁ (threeRealCorrection_approx q hq _ _ _)
  have hz : ρ (G * E z * G⁻¹).val = 1+r•ρ Z₂ :=
    hconj G (E z) Z₁ (threeRealCorrection_approx q hq _ _ _)
  have hword : threeWord (a*E x) (b*E y) (c*E z) =
      (a*E x) * (U*(threeGamma*E y*threeGamma⁻¹)) * (V*(G*E z*G⁻¹)) := by
    have hc (f v v' : BKGaussianSL2) : f*(v*v')*f⁻¹ = (f*v*f⁻¹)*(f*v'*f⁻¹) :=
      (MulAut.conj f).map_mul v v'
    simp only [threeWord,← hG,U,V,G,hc]
  apply Subtype.ext
  change ρ (threeWord (a*E x) (b*E y) (c*E z)).val = ρ g.val
  rw [hword]
  change ρ (a.val*(E x).val *
    (U.val*(threeGamma*E y*threeGamma⁻¹).val) * (V.val*(G*E z*G⁻¹).val)) = _
  simp only [map_mul,hx,hy,hz]
  rw [upd _ _ (hnear a ha),upd _ _ (hnear U hU),upd _ _ (hnear V hV),
    pair _ _ _ _ (hnear a ha) (hnear U hU),pair _ _ _ _ hAU (hnear V hV),← hspan']
  have hg : g = w*s := by
    change g = w*(w⁻¹*g)
    simp
  have hs'' : ρ s.val = 1+r•ρ X := by
    rw [hX,map_add,map_one,threeMatRed_smul,map_natCast]
  rw [hg]
  change _ = ρ (w.val*s.val)
  rw [map_mul,hs'',upd _ _ (hnear w (threeWord_near ha hb hc)),hE]
  simp only [SpecialLinearGroup.coe_mul,map_mul]

private theorem threeWord_lift (m : ℕ) (hm : 0 < m)
    (g : BKGaussianSL2) (hg : bkAppendixReduction 3 g = 1) :
    ∃ a b c : BKGaussianSL2, a ∈ varjuSignedSubgroup 0 ∧ b ∈ varjuSignedSubgroup 0 ∧
      c ∈ varjuSignedSubgroup 0 ∧ bkAppendixReduction 3 a = 1 ∧
      bkAppendixReduction 3 b = 1 ∧ bkAppendixReduction 3 c = 1 ∧
      bkAppendixReduction (3^m) (threeWord a b c) = bkAppendixReduction (3^m) g := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases h : m = 0
    · subst m
      refine ⟨1,1,1,Subgroup.one_mem _,Subgroup.one_mem _,Subgroup.one_mem _,
        map_one _,map_one _,map_one _,?_⟩
      change bkAppendixReduction 3 (threeWord 1 1 1) = bkAppendixReduction 3 g
      rw [hg]
      exact threeWord_near (map_one _) (map_one _) (map_one _)
    · have hpos : 0 < m := Nat.pos_of_ne_zero h
      obtain ⟨a,b,c,ha,hb,hc,ha',hb',hc',he⟩ := ih hpos
      have h₃ : 3 ∣ 3^m := dvd_pow_self 3 h
      obtain ⟨x,y,z,hx,hy,hz,hx',hy',hz',hh⟩ := threeWord_step (3^m) h₃ (by positivity)
        g a b c ha' hb' hc' he
      let S := varjuSignedSubgroup 0
      let E := varjuGaussianLift 0
      refine ⟨a*E x,b*E y,c*E z,
        S.mul_mem ha ⟨x,hx,rfl⟩,S.mul_mem hb ⟨y,hy,rfl⟩,S.mul_mem hc ⟨z,hz,rfl⟩,
        by rw [map_mul,ha',hx',mul_one],by rw [map_mul,hb',hy',mul_one],
        by rw [map_mul,hc',hz',mul_one],?_⟩
      let P (n : ℕ) := bkAppendixReduction n (threeWord (a*E x) (b*E y) (c*E z)) =
        bkAppendixReduction n g
      exact (congrArg P (pow_succ' (3 : ℕ) m)).mpr hh

/-- At every positive ternary level the first congruence kernel is covered
by three ordered pairs of the two signed generating subgroups. -/
theorem varju_three_kernel_word (m : ℕ) (hm : 0 < m)
    (g : BKGaussianSL2) (hg : bkAppendixReduction 3 g = 1) :
    ∃ w : List (varjuLocalImage (3^m) 0 × varjuLocalImage (3^m) 1), w.length ≤ 3 ∧
      (w.map (fun x => x.1.val * x.2.val)).prod = bkAppendixReduction (3^m) g := by
  obtain ⟨a,b,c,ha,hb,hc,_,_,_,he⟩ := threeWord_lift m hm g hg
  let q := 3^m
  let ρ := bkAppendixReduction q
  have hg₁ : threeGamma ∈ varjuSignedSubgroup 1 := by
    rw [varjuSignedSubgroup_eq_closure]
    apply Subgroup.subset_closure
    change threeGamma ∈ ({bkAppendixGenerator 0, -bkAppendixGenerator 0,
      threeGamma, -threeGamma} : Set BKGaussianSL2)
    simp
  let a' : varjuLocalImage q 0 := ⟨ρ a,⟨a,ha,rfl⟩⟩
  let b' : varjuLocalImage q 0 := ⟨ρ b,⟨b,hb,rfl⟩⟩
  let c' : varjuLocalImage q 0 := ⟨ρ c,⟨c,hc,rfl⟩⟩
  let d : varjuLocalImage q 1 := ⟨ρ threeGamma,⟨threeGamma,hg₁,rfl⟩⟩
  refine ⟨[(a',d),(b',d),(c', (d*d)⁻¹)],by exact Nat.le_refl 3,?_⟩
  rw [← he]
  change (ρ a * ρ threeGamma) * ((ρ b * ρ threeGamma) *
    ((ρ c * (ρ threeGamma * ρ threeGamma)⁻¹) * 1)) = ρ (threeWord a b c)
  simp only [threeWord,map_mul,map_inv,mul_one,_root_.mul_inv_rev]
  simp [mul_assoc]

end Kontorovich.ApollonianLocalGlobal
