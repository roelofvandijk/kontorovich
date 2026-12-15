module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! BK Appendix A, Lemma A.4 at large odd primes. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped BigOperators Matrix

/-- Lift a square root which is a unit modulo the odd prime. -/
private theorem odd_prime_square_root_lift {p : ℕ} (hp : p.Prime) (hp₂ : 2 < p)
    (a z : ℤ) (ha : ¬ (p : ℤ) ∣ a) (hz : (p : ℤ) ∣ z - a^2) (m : ℕ) :
    ∃ b : ℤ, (p : ℤ) ∣ b - a ∧ (p : ℤ)^m ∣ z - b^2 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := fun h => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using h)
    exact hp₂.not_ge (Nat.le_of_dvd (by decide) hd)
  induction m with
  | zero => exact ⟨a, by simp, by simp⟩
  | succ m ih =>
    by_cases hm : m = 0
    · subst m
      exact ⟨a, by simp, by simpa using hz⟩
    obtain ⟨b, hb, d, hd⟩ := ih
    have hba : (b : ZMod p) = (a : ZMod p) := by
      exact sub_eq_zero.mp (by simpa only [Int.cast_sub] using
        (ZMod.intCast_zmod_eq_zero_iff_dvd (b-a) p).mpr hb)
    let u : ZMod p := 2 * (b : ZMod p)
    have hu : u ≠ 0 := mul_ne_zero h20 (hba.symm ▸ ha0)
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective ((d : ZMod p) / u)
    have ht' : (p : ℤ) ∣ d - 2*b*t := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      push_cast
      rw [ht]
      change (d : ZMod p) - u * ((d : ZMod p) / u) = 0
      rw [mul_comm u, div_mul_cancel₀ _ hu, sub_self]
    have hpm : (p : ℤ) ∣ (p : ℤ)^m := dvd_pow_self _ hm
    refine ⟨b + (p : ℤ)^m*t, ?_, ?_⟩
    · convert dvd_add hb (dvd_mul_of_dvd_left hpm t) using 1
      ring
    · have he : z - (b + (p : ℤ)^m*t)^2 =
          (p : ℤ)^m * (d - 2*b*t - (p : ℤ)^m*t^2) := by
        calc
          _ = (z - b^2) - (p : ℤ)^m * (2*b*t + (p : ℤ)^m*t^2) := by ring
          _ = _ := by rw [hd]; ring
      rw [he, pow_succ]
      exact mul_dvd_mul_left _ (dvd_sub ht' (dvd_mul_of_dvd_left hpm _))

/-- Every residue modulo a positive odd prime power is a sum of at most
four squares of units. A zero entry records an omitted square. -/
private theorem sum_four_zero_or_unit_squares {p m : ℕ} [Fact p.Prime] (hp₂ : 2 < p)
    (_hm : 0 < m) (x : ZMod (p^m)) :
    ∃ b : Fin 4 → ZMod (p^m), (∀ j, b j = 0 ∨ IsUnit (b j)) ∧ ∑ j, (b j)^2 = x := by
  classical
  have hp : p.Prime := Fact.out
  let r := if x.val % p = 0 then p else x.val % p
  have hr0 : 0 < r := by
    dsimp [r]
    split <;> omega
  have hrp : r ≤ p := by
    have hm' := Nat.mod_lt x.val hp.pos
    dsimp [r]
    split <;> omega
  have hcast : (r : ZMod p) = (x.val : ZMod p) := by
    by_cases h : x.val % p = 0
    · have hzero := (ZMod.natCast_eq_zero_iff x.val p).mpr (Nat.dvd_of_mod_eq_zero h)
      simpa only [r, ite_eq_left h, ZMod.natCast_self] using hzero.symm
    · simpa only [r, ite_eq_right h] using ZMod.natCast_mod x.val p
  obtain ⟨a, b, c, d, hs⟩ := Nat.sum_four_squares r
  let v : Fin 4 → ℕ := ![a,b,c,d]
  have hsum : ∑ i, (v i)^2 = r := by simpa [v, Fin.sum_univ_four] using hs
  have hbounds (i : Fin 4) : v i < p := by
    have hi : (v i)^2 ≤ r := by
      rw [← hsum]
      exact Finset.single_le_sum (f := fun j => (v j)^2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    by_contra! h
    have hpp : p < p^2 := by nlinarith
    exact hpp.not_ge ((Nat.pow_le_pow_left h 2).trans (hi.trans hrp))
  have hndvd (i : Fin 4) (hi : v i ≠ 0) : ¬ (p : ℤ) ∣ (v i : ℤ) := by
    intro hd
    exact (hbounds i).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hi) (Int.natCast_dvd_natCast.mp hd))
  obtain ⟨j, hj⟩ : ∃ j, v j ≠ 0 := by
    by_contra! h
    simp [h] at hsum
    omega
  let T := (Finset.univ : Finset (Fin 4)).erase j
  let z : ℤ := (x.val : ℤ) - ∑ i ∈ T, (v i : ℤ)^2
  have hsum' : ∑ i, (v i : ℤ)^2 = (r : ℤ) := by exact_mod_cast hsum
  have hform : z - (v j : ℤ)^2 = (x.val : ℤ) - r := by
    dsimp [z]
    rw [← hsum', ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    change (x.val : ℤ) - (∑ i ∈ T, (v i : ℤ)^2) - (v j : ℤ)^2 =
      (x.val : ℤ) - ((∑ i ∈ T, (v i : ℤ)^2) + (v j : ℤ)^2)
    ring
  have hz : (p : ℤ) ∣ z - (v j : ℤ)^2 := by
    rw [hform, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, Int.cast_natCast, hcast, sub_self]
  obtain ⟨u, hu, huz⟩ := odd_prime_square_root_lift hp hp₂ _ z (hndvd j hj) hz m
  have hunit (w : ℤ) (hw : ¬ (p : ℤ) ∣ w) : IsUnit (w : ZMod (p^m)) := by
    have hn : ¬ p ∣ w.natAbs := by
      intro hd
      exact hw (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using hd))
    have hu' := (ZMod.isUnit_iff_coprime w.natAbs (p^m)).mpr (hp.coprime_pow_of_not_dvd hn)
    obtain h | h := Int.natAbs_eq w
    · have h' : (w : ZMod (p^m)) = (w.natAbs : ZMod (p^m)) := by
        simpa using congrArg (fun t : ℤ => (t : ZMod (p^m))) h
      rwa [h']
    · have h' : (w : ZMod (p^m)) = -(w.natAbs : ZMod (p^m)) := by
        simpa using congrArg (fun t : ℤ => (t : ZMod (p^m))) h
      rw [h']
      exact hu'.neg
  have hundvd : ¬ (p : ℤ) ∣ u := by
    intro hd
    apply hndvd j hj
    convert dvd_sub hd hu using 1
    ring
  let f (i : Fin 4) := (Function.update (fun j => (v j : ℤ)) j u i : ZMod (p^m))
  have hf (i : Fin 4) (hi : i ≠ j) : f i = (v i : ZMod (p^m)) := by
    simp [f, Function.update_of_ne hi]
  have hfj : f j = (u : ZMod (p^m)) := by simp [f]
  refine ⟨f, ?_, ?_⟩
  · intro i
    by_cases hi : i = j
    · subst i
      exact Or.inr (hfj.symm ▸ hunit u hundvd)
    · rw [hf i hi]
      by_cases hz' : v i = 0
      · exact Or.inl (by simp [hz'])
      · exact Or.inr (by simpa only [Int.cast_natCast] using hunit (v i) (hndvd i hz'))
  · have hsq : (z : ZMod (p^m)) = (u : ZMod (p^m))^2 := by
      apply sub_eq_zero.mp
      rw [← Int.cast_pow, ← Int.cast_sub]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd (z-u^2) (p^m)).mpr
        (by simpa only [Nat.cast_pow] using huz)
    have hsumT : (∑ i ∈ T, (f i)^2) = ((∑ i ∈ T, (v i : ℤ)^2 : ℤ) : ZMod (p^m)) := by
      push_cast
      exact Finset.sum_congr rfl fun i hi => congrArg (fun w : ZMod (p^m) => w^2)
        (hf i (Finset.mem_erase.mp hi).1)
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    change (∑ i ∈ T, (f i)^2) + (f j)^2 = x
    rw [hsumT, hfj, ← hsq]
    simp only [z, Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val]
    ring

/-- The matrix identity in Varjú's proof of (A.6). Here `i² = -1` and
`h` is the inverse of `2`. The right-hand side has zero real parameter. -/
private theorem varju_lower_conjugation {R : Type*} [CommRing R]
    (i h : R) (hi : i^2 = -1) (hh : 2*h = 1) (a : Rˣ) :
    !![(↑a⁻¹ : R), 0; 0, (a : R)] * !![h, 0; -h^3, 2] *
      (!![1+2*i, 4; 1, 1-2*i] ^ 2) * !![1, 0; h^3, 1] *
      !![1-2*i, -4; -1, 1+2*i] * !![(a : R), 0; 0, (↑a⁻¹ : R)] =
      !![1, 0; -3*i*(a : R)^2*h, 1] := by
  have mat_eq {u v w z u' v' w' z' : R}
      (hu : u = u') (hv : v = v') (hw : w = w') (hz : z = z') :
      !![u,v;w,z] = !![u',v';w',z'] := by
    subst_vars
    rfl
  have h4 : 4*h^3 = h := by
    calc
      _ = h*(2*h)^2 := by ring
      _ = _ := by rw [hh]; simp
  have h8 : 8*h^3 = 1 := by linear_combination 2*h4 + hh
  have h16 : 16*h^3 = 2 := by linear_combination 2*h8
  let g : Matrix (Fin 2) (Fin 2) R := !![1+2*i,4;1,1-2*i]
  let ginv : Matrix (Fin 2) (Fin 2) R := !![1-2*i,-4;-1,1+2*i]
  let L : Matrix (Fin 2) (Fin 2) R := !![1,0;h^3,1]
  let B : Matrix (Fin 2) (Fin 2) R := !![h,0;-h^3,2]
  let A : Matrix (Fin 2) (Fin 2) R := !![(a : R),0;0,(↑a⁻¹ : R)]
  let Ainv : Matrix (Fin 2) (Fin 2) R := !![(↑a⁻¹ : R),0;0,(a : R)]
  have hg : g^2 = !![1+4*i,8;2,1-4*i] := by
    rw [pow_two, show g = _ from rfl, Matrix.mul_fin_two]
    apply mat_eq
    all_goals first | (ring; done) | linear_combination 4*hi
  have hgL : g^2 * L = !![2+4*i,8;2+(1-4*i)*h^3,1-4*i] := by
    rw [hg, show L = _ from rfl, Matrix.mul_fin_two]
    apply mat_eq
    all_goals first | (ring; done) | linear_combination h8
  have hglg : g^2 * L * ginv = !![2,0;h^3-6*i*h^3,h] := by
    rw [hgL, show ginv = _ from rfl, Matrix.mul_fin_two]
    apply mat_eq
    · linear_combination -8*hi
    · ring
    · linear_combination 8*h^3*hi - h8
    · linear_combination -h4 - hh + i*h16 - 8*hi
  have hcore : B * (g^2 * L * ginv) = !![1,0;-3*i*h,1] := by
    rw [hglg, show B = _ from rfl, Matrix.mul_fin_two]
    apply mat_eq
    · linear_combination hh
    · ring
    · linear_combination -3*i*h4
    · linear_combination hh
  change Ainv * B * g^2 * L * ginv * A = _
  calc
    _ = Ainv * (B * (g^2 * L * ginv)) * A := by simp only [mul_assoc]
    _ = _ := by
      rw [hcore, show Ainv = _ from rfl, show A = _ from rfl, Matrix.mul_fin_two, Matrix.mul_fin_two]
      apply mat_eq <;> simp [← Units.val_mul]
      ring

/-- The lower unipotent of parameter `x` over an arbitrary coefficient ring. -/
def varjuLowerUnipotent {R : Type*} [CommRing R] (x : R) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1, 0; x, 1], by simp [Matrix.det_fin_two_of]⟩

/-- The third generator in BK (A.2), written over the target ring. -/
def varjuThirdGenerator {R : Type*} [CommRing R] (i : R) (hi : i^2 = -1) :
    Matrix.SpecialLinearGroup (Fin 2) R :=
  ⟨!![1+2*i, 4; 1, 1-2*i], by
    rw [Matrix.det_fin_two_of]
    linear_combination -4*hi⟩

/-- BK (A.6). Every imaginary lower unipotent has at most nine pairs
of factors in the two subgroups. The first subgroup contains the image
of the real determinant-one matrices and the second contains `γ₃`. -/
theorem varju_imaginary_lower_word {R : Type*} [CommRing R] {p m : ℕ} [Fact p.Prime]
    (hp₅ : 5 ≤ p) (hm : 0 < m) (φ : ZMod (p^m) →+* R) (i : R) (hi : i^2 = -1)
    (H₁ H₂ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) R))
    (hreal : ∀ g, Matrix.SpecialLinearGroup.map φ g ∈ H₁)
    (hgamma : varjuThirdGenerator i hi ∈ H₂) (x : ZMod (p^m)) :
    ∃ w : List (H₁ × H₂), w.length ≤ 9 ∧
      (w.map (fun g => (g.1 : Matrix.SpecialLinearGroup (Fin 2) R) * g.2)).prod =
        varjuLowerUnipotent (φ x * i) := by
  let A := ZMod (p^m)
  let SLbase := Matrix.SpecialLinearGroup (Fin 2) A
  let SLtarget := Matrix.SpecialLinearGroup (Fin 2) R
  have hp : p.Prime := Fact.out
  have hunit (c : ℕ) (hc : 0 < c) (hcp : c < p) : IsUnit (c : A) :=
    (ZMod.isUnit_iff_coprime c (p^m)).mpr
      (hp.coprime_pow_of_not_dvd (fun hd => hcp.not_ge (Nat.le_of_dvd hc hd)))
  have htwo : IsUnit (2 : A) := by simpa only [Nat.cast_ofNat] using hunit 2 (by decide) (by omega)
  have hthree : IsUnit (3 : A) := by simpa only [Nat.cast_ofNat] using hunit 3 (by decide) (by omega)
  obtain ⟨v, hv⟩ := htwo
  let h : A := (↑v⁻¹ : A)
  have hhalf : 2*h = 1 := by
    change (2 : A) * (↑v⁻¹ : A) = 1
    rw [← hv, ← Units.val_mul, mul_inv_cancel]
    rfl
  obtain ⟨s, hs⟩ := hthree.neg.mul ((v⁻¹).isUnit : IsUnit h)
  let D (t : Aˣ) : SLbase :=
    ⟨!![(t : A),0;0,(↑t⁻¹ : A)], by rw [Matrix.det_fin_two_of]; simp [← Units.val_mul]⟩
  let B : SLbase := ⟨!![h,0;-h^3,2], by rw [Matrix.det_fin_two_of]; linear_combination hhalf⟩
  let g : SLtarget := varjuThirdGenerator i hi
  let F : SLbase →* SLtarget := Matrix.SpecialLinearGroup.map φ
  let E (z : H₁ × H₂) : SLtarget := (z.1 : SLtarget) * z.2
  have hmat (a b c d : A) :
      φ.mapMatrix !![a,b;c,d] = !![φ a,φ b;φ c,φ d] := by
    ext x y
    fin_cases x <;> fin_cases y <;> rfl
  have hD (t : Aˣ) : ((F (D t) : SLtarget) : Matrix (Fin 2) (Fin 2) R) =
      !![φ t,0;0,φ (↑t⁻¹ : A)] := by
    change φ.mapMatrix !![(t : A),0;0,(↑t⁻¹ : A)] = _
    rw [hmat, map_zero]
  have hB : ((F B : SLtarget) : Matrix (Fin 2) (Fin 2) R) = !![φ h,0;-(φ h)^3,2] := by
    change φ.mapMatrix !![h,0;-h^3,2] = _
    rw [hmat, map_zero, map_neg, map_pow, map_ofNat]
  have hL : ((F (varjuLowerUnipotent (h^3)) : SLtarget) : Matrix (Fin 2) (Fin 2) R) =
      !![1,0;(φ h)^3,1] := by
    change φ.mapMatrix !![1,0;h^3,1] = _
    rw [hmat, map_one, map_zero, map_pow]
  have hG : (g : Matrix (Fin 2) (Fin 2) R) = !![1+2*i,4;1,1-2*i] := rfl
  have hGi : ((g⁻¹ : SLtarget) : Matrix (Fin 2) (Fin 2) R) = !![1-2*i,-4;-1,1+2*i] := by
    rw [Matrix.SpecialLinearGroup.coe_inv, hG, Matrix.adjugate_fin_two_of]
  have hφhalf : 2 * φ h = 1 := by simpa only [map_mul, map_ofNat, map_one] using congrArg φ hhalf
  have hadd (u v : R) : varjuLowerUnipotent (u+v) = varjuLowerUnipotent u * varjuLowerUnipotent v := by
    apply Subtype.ext
    change !![1,0;u+v,1] = !![1,0;u,1] * !![1,0;v,1]
    rw [Matrix.mul_fin_two]
    simp
  have hzero : varjuLowerUnipotent (0 : R) = 1 := by
    apply Subtype.ext
    change !![1,0;0,1] = (1 : Matrix (Fin 2) (Fin 2) R)
    ext x y
    fin_cases x <;> fin_cases y <;> simp [Matrix.of_apply]
  -- Each square ends in H₁. Leave that factor unpaired until the next square.
  let block (a c e : H₁) (b d : H₂) : SLtarget :=
    (a : SLtarget) * b * c * d * e
  have hsingle (a : A) (ha : a = 0 ∨ IsUnit a) :
      ∃ (l c r : H₁) (b d : H₂),
        block l c r b d = varjuLowerUnipotent (φ ((s : A)*a^2) * i) := by
    rcases ha with rfl | ⟨t, rfl⟩
    · exact ⟨1,1,1,1,1,by simp [block,hzero]⟩
    refine ⟨⟨F (D t⁻¹ * B), hreal _⟩, ⟨F (varjuLowerUnipotent (h^3)), hreal _⟩,
      ⟨F (D t), hreal _⟩, ⟨g^2, H₂.pow_mem hgamma 2⟩, ⟨g⁻¹, H₂.inv_mem hgamma⟩, ?_⟩
    have hc : -3*i*(φ (t : A))^2*φ h = φ ((s : A)*(t : A)^2)*i := by
      rw [hs, map_mul, map_pow, map_mul, map_neg, map_ofNat]
      ring
    have hword :
        F (D t⁻¹) * F B * g^2 * F (varjuLowerUnipotent (h^3)) * g⁻¹ * F (D t) =
          varjuLowerUnipotent (φ ((s : A)*(t : A)^2)*i) := by
      apply Subtype.ext
      change ((F (D t⁻¹) : SLtarget) : Matrix (Fin 2) (Fin 2) R) *
          (F B : Matrix (Fin 2) (Fin 2) R) * ((g : Matrix (Fin 2) (Fin 2) R)^2) *
          (F (varjuLowerUnipotent (h^3)) : Matrix (Fin 2) (Fin 2) R) *
          (g⁻¹ : SLtarget).val * (F (D t) : Matrix (Fin 2) (Fin 2) R) =
        !![1,0;φ ((s : A)*(t : A)^2)*i,1]
      rw [hD, hB, hG, hL, hGi, hD, inv_inv, ← hc]
      have hφfun : (⇑φ.toMonoidHom : A → R) = (⇑φ : A → R) := rfl
      simpa only [Units.coe_map, Units.coe_map_inv, hφfun] using
        varju_lower_conjugation i (φ h) hi hφhalf (Units.map φ.toMonoidHom t)
    simpa only [block,map_mul, mul_assoc] using hword
  obtain ⟨a, ha, hsum⟩ := sum_four_zero_or_unit_squares (p := p) (m := m) (by omega) hm
    ((↑s⁻¹ : A) * x)
  choose l c r b d hwprod using fun j => hsingle (a j) (ha j)
  have hparam : ∑ j, φ ((s : A)*(a j)^2)*i = φ x*i := by
    rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum, hsum, ← mul_assoc,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  let w : List (H₁ × H₂) :=
    [(l 0,b 0),(c 0,d 0),(r 0*l 1,b 1),(c 1,d 1),(r 1*l 2,b 2),
     (c 2,d 2),(r 2*l 3,b 3),(c 3,d 3),(r 3,1)]
  refine ⟨w, by simp [w], ?_⟩
  let P (j : Fin 4) := block (l j) (c j) (r j) (b j) (d j)
  change (w.map E).prod = _
  calc
    _ = P 0 * P 1 * P 2 * P 3 := by
      simp only [w, P, E, block, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, Subgroup.coe_mul, Subgroup.coe_one, mul_one, mul_assoc]
    _ = _ := by
      simp only [P, hwprod]
      rw [← hadd, ← hadd, ← hadd]
      exact congrArg varjuLowerUnipotent (by simpa only [Fin.sum_univ_four] using hparam)

end Kontorovich.ApollonianLocalGlobal
