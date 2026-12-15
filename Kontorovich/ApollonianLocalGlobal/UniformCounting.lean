module

public import Kontorovich.ApollonianLocalGlobal.ConeSlices
public import Kontorovich.ApollonianLocalGlobal.AffineLift
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! BK Lemma 5.2. The two ranges have different ambient quadrics.
The input to the large-modulus return is a distribution of dual rows,
including their multiplicities. -/
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix
open scoped Classical

def dualReflect (i : Fin 4) (x : Quad) : Quad :=
  fun j => if i = j then -x i else x j + 2*x i

private theorem dualReflect_pair (i : Fin 4) (x y : Quad) :
    dualReflect i x ⬝ᵥ y = x ⬝ᵥ reflect i y := by
  fin_cases i <;> norm_num [dualReflect, reflect, dotProduct, Fin.sum_univ_four, total] <;> ring

private theorem dualReflect_level (i : Fin 4) (x : Quad) :
    descartes (dualReflect i x) = descartes x := by
  fin_cases i <;> norm_num [dualReflect, descartes, total] <;> ring

def dualWord (x : Quad) (w : List (Fin 4)) : Quad :=
  w.foldr dualReflect x

private theorem dualWord_pair (x y : Quad) (w : List (Fin 4)) :
    dualWord x w ⬝ᵥ y = x ⬝ᵥ orbit y w := by
  induction w generalizing y with
  | nil => rfl
  | cons i w ih =>
    change dualReflect i (dualWord x w) ⬝ᵥ y = x ⬝ᵥ orbit (reflect i y) w
    rw [dualReflect_pair, ih]

def outputRow (j : Fin 4) (w : List (Fin 4)) := dualWord (Pi.single j 1) w

theorem outputRow_pair (j : Fin 4) (w : List (Fin 4)) (v : Quad) :
    outputRow j w ⬝ᵥ v = orbit v w j := by
  rw [outputRow, dualWord_pair, single_dotProduct, one_mul]

private theorem outputRow_level (j : Fin 4) (w : List (Fin 4)) : descartes (outputRow j w) = 1 := by
  induction w with
  | nil =>
    change descartes (Pi.single j 1) = 1
    fin_cases j <;> norm_num [descartes,total,Pi.single_apply]
  | cons i w ih =>
    change descartes (dualReflect i (outputRow j w)) = 1
    rw [dualReflect_level, ih]

def reduceQuad (p : ℕ) (v : Quad) : Fin 4 → ZMod p := fun i => v i

theorem reduce_dot (p : ℕ) (x y : Quad) :
    reduceQuad p x ⬝ᵥ reduceQuad p y = ((x ⬝ᵥ y : ℤ) : ZMod p) := by
  simp [reduceQuad, dotProduct]

theorem reduce_level (p : ℕ) (x : Quad) :
    coneForm (reduceQuad p x) = (descartes x : ZMod p) := by
  simp [coneForm, reduceQuad, descartes, total]

/-- If each vector has mass at most M, a full affine slice has mass
at most 2p² M, regardless of the choice of nonzero normal. -/
private theorem weighted_quadric_slice {ι : Type*} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (I : Finset ι) (V : ι → Fin 4 → ZMod p) (weight : ι → ℝ)
    (a : Fin 4 → ZMod p) (ha : a ≠ 0) (t level : ZMod p)
    (hl : ∀ i ∈ I, coneForm (V i) = level) (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ x, (∑ i ∈ I with V i = x, weight i) ≤ M) :
    (∑ i ∈ I with a ⬝ᵥ V i = t, weight i) ≤ 2 * (p:ℝ)^2 * M := by
  let S := Finset.univ.filter (fun v => coneForm v = level ∧ a ⬝ᵥ v = t)
  have hc : S.card ≤ 2 * p^2 := by
    simpa only [Fintype.card_subtype, S] using card_quadric_slice_le hp a ha t level
  have maps : ∀ i ∈ I.filter (fun i => a ⬝ᵥ V i = t), V i ∈ S := by
    intro i hi
    obtain ⟨hi,ht⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hl i hi,ht⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  refine (Finset.sum_le_sum (g := fun _ => M) ?_).trans ?_
  · intro x hx
    have ht := (Finset.mem_filter.mp hx).2.2
    have he : (I.filter fun i => a ⬝ᵥ V i = t).filter (fun i => V i = x) =
        I.filter (fun i => V i = x) := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,by rw [h.2,ht]⟩,h.2⟩⟩
    rw [he]
    exact hm x
  · rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hM

/-- BK (5.18) back to (5.12). Fix the right word, lift the congruent
left rows together, then reduce the exact hyperplane modulo an auxiliary
odd prime. That prime need not divide the original modulus. -/
private theorem large_modulus_return {ι : Type*} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (I : Finset ι) (w : ι → List (Fin 4)) (j : Fin 4) (weight : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (H q : ℕ) (v b : Quad) (a : ℤ)
    (height : ∀ i ∈ I, ∀ k, |outputRow j (w i) k| ≤ (H : ℤ))
    (prim : b ⬝ᵥ v = 1) (large : 24 * (2 * H)^4 < q)
    (M : ℝ) (hM : 0 ≤ M)
    (hm : ∀ x, (∑ i ∈ I with reduceQuad p (outputRow j (w i)) = x, weight i) ≤ M) :
    (∑ i ∈ I with (q:ℤ) ∣ orbit v (w i) j - a, weight i) ≤ 2 * (p:ℝ)^2 * M := by
  let J := I.filter fun i => (q:ℤ) ∣ orbit v (w i) j - a
  let R (i : ι) := outputRow j (w i)
  obtain ⟨u,e,A,hu,he⟩ := common_primitive_normal (fun i : ↥J => R i.val) H q v b a
    (fun i => height i.val (Finset.mem_filter.mp i.property).1) prim
    (fun i => by rw [show R i.val = outputRow j (w i.val) from rfl, outputRow_pair]
                 exact (Finset.mem_filter.mp i.property).2) large
  have hn : reduceQuad p u ≠ 0 := by
    intro hz
    have h := reduce_dot p e u
    rw [hz, dotProduct_zero, hu, Int.cast_one] at h
    exact zero_ne_one h
  have sub : J ⊆ I.filter (fun i => reduceQuad p u ⬝ᵥ reduceQuad p (R i) = (A:ZMod p)) := by
    intro i hi
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, ?_⟩
    rw [reduce_dot, dotProduct_comm, he ⟨i,hi⟩]
  refine (Finset.sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => hw i (Finset.mem_filter.mp hi).1)).trans ?_
  exact weighted_quadric_slice hp I (fun i => reduceQuad p (R i)) weight
    (reduceQuad p u) hn A 1 (fun i _ => by rw [reduce_level, outputRow_level, Int.cast_one])
    M hM hm

/-- Cubic rather than quadratic threshold for the accumulated error. -/
private theorem cubic_balance (P T E : ℝ) (hp : 0 < P) (h : P^3 * E ≤ T) :
    2 * P^2 * (T / P^3 + E) ≤ 4 * T / P := by
  field_simp
  nlinarith only [h]

/-- Small-prime case of (5.12) for a fixed first factor. The second-factor
sample may repeat words. All dependence on the counting theorem is explicit. -/
private theorem small_prime_count {ι : Type*} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (s : Seed) (j : Fin 4) (left : List (Fin 4))
    (I : Finset ι) (right : ι → List (Fin 4)) (weight : ι → ℝ)
    (t : ZMod p) (T E : ℝ) (ht : 0 ≤ T) (he : 0 ≤ E)
    (hbal : (p:ℝ)^3 * E ≤ T)
    (hm : ∀ x, (∑ i ∈ I with reduceQuad p (orbit s.bend (right i)) = x, weight i) ≤
      T / (p:ℝ)^3 + E) :
    (∑ i ∈ I with (orbit s.bend (right i ++ left) j : ZMod p) = t, weight i) ≤
      4 * T / (p:ℝ) := by
  let V := fun i => reduceQuad p (orbit s.bend (right i))
  let a := reduceQuad p (outputRow j left)
  have hn : a ≠ 0 := by
    intro hz
    have hh : coneForm a = 1 := by rw [reduce_level,outputRow_level,Int.cast_one]
    rw [hz] at hh
    simp [coneForm] at hh
  have hv (i : ι) (_ : i ∈ I) : coneForm (V i) = 0 := by
    unfold V
    rw [reduce_level,orbit_cone,s.cone,Int.cast_zero]
  have hpair (i : ι) : (orbit s.bend (right i ++ left) j : ZMod p) = a ⬝ᵥ V i := by
    unfold a V
    rw [reduce_dot, outputRow_pair]
    simp only [orbit,List.foldl_append]
  simp_rw [hpair]
  exact (weighted_quadric_slice hp I V weight a hn t 0 hv _ (by positivity) hm).trans
    (cubic_balance p T E (by exact_mod_cast (Fact.out : p.Prime).pos) hbal)

/-- Small composite moduli. D can absorb the divisor losses of the
prime-power slice estimate. The two hypotheses on S separate the orbit
proportion from the absolute number of errors incurred. -/
private theorem small_modulus_count {Ω : Type*} [Fintype Ω] (S : Finset Ω)
    (mass : Ω → ℝ) (q T E D : ℝ) (hq : 0 < q)
    (ht : 0 ≤ T) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hbal : q^3 * E ≤ T)
    (hsize : (S.card : ℝ) ≤ D*q^2)
    (hfrac : (S.card : ℝ) / Fintype.card Ω ≤ D/q)
    (hm : ∀ x ∈ S, mass x ≤ T / Fintype.card Ω + E) :
    ∑ x ∈ S, mass x ≤ 2 * D * T / q := by
  refine (fibre_count_le S mass T E hm).trans ?_
  have h₁ := mul_le_mul_of_nonneg_right hfrac ht
  have h₂ := mul_le_mul_of_nonneg_right hsize he
  have h₃ : D*q^2*E ≤ D/q*T := by
    field_simp
    linear_combination D * hbal
  rw [show (S.card:ℝ) * (T / Fintype.card Ω) =
    (S.card:ℝ) / Fintype.card Ω * T by ring]
  exact (add_le_add h₁ (h₂.trans h₃)).trans_eq (by ring)

/-- Return from a large modulus to a small prime using the
dual-vector count. The prime is independent of the right-hand word. -/
private theorem large_modulus_count {ι : Type*} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (I : Finset ι) (w : ι → List (Fin 4)) (j : Fin 4) (weight : ι → ℝ)
    (hw : ∀ i ∈ I, 0 ≤ weight i) (H q : ℕ) (v b : Quad) (a : ℤ)
    (height : ∀ i ∈ I, ∀ k, |outputRow j (w i) k| ≤ (H : ℤ))
    (prim : b ⬝ᵥ v = 1) (large : 24 * (2 * H)^4 < q)
    (T E : ℝ) (ht : 0 ≤ T) (he : 0 ≤ E) (hbal : (p:ℝ)^3 * E ≤ T)
    (hm : ∀ x, (∑ i ∈ I with reduceQuad p (outputRow j (w i)) = x, weight i) ≤
      T / (p:ℝ)^3 + E) :
    (∑ i ∈ I with (q:ℤ) ∣ orbit v (w i) j - a, weight i) ≤ 4 * T / (p:ℝ) := by
  exact (large_modulus_return hp I w j weight hw H q v b a height prim large
    _ (by positivity) hm).trans (cubic_balance p T E (by exact_mod_cast (Fact.out : p.Prime).pos) hbal)

/-- BK (5.12), large range, with all word-pair multiplicities before
the archimedean cut. Right words require no distribution hypothesis here. -/
private theorem large_modulus_product {ι κ : Type*} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (I : Finset ι) (J : Finset κ) (w : ι → List (Fin 4)) (j : Fin 4)
    (weight : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ weight i)
    (V : κ → Quad) (b : κ → Quad) (prim : ∀ z ∈ J, b z ⬝ᵥ V z = 1)
    (H q : ℕ) (a : ℤ) (height : ∀ i ∈ I, ∀ k, |outputRow j (w i) k| ≤ (H : ℤ))
    (large : 24 * (2 * H)^4 < q)
    (T E : ℝ) (ht : 0 ≤ T) (he : 0 ≤ E) (hbal : (p:ℝ)^3 * E ≤ T)
    (hm : ∀ x, (∑ i ∈ I with reduceQuad p (outputRow j (w i)) = x, weight i) ≤
      T / (p:ℝ)^3 + E) :
    (∑ i ∈ I, ∑ z ∈ J with (q:ℤ) ∣ orbit (V z) (w i) j - a, weight i) ≤
      J.card * (4 * T / (p:ℝ)) := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ => 4*T/(p:ℝ)) ?_).trans_eq ?_
  · intro z hz
    rw [← Finset.sum_filter]
    exact large_modulus_count hp I w j weight hw H q (V z) (b z) a height
      (prim z hz) large T E ht he hbal hm
  · rw [Finset.sum_const, nsmul_eq_mul]

private theorem seed_bezout (s : Seed) : ∃ b : Quad, b ⬝ᵥ s.bend = 1 := by
  let v := s.bend
  let a := (Int.gcd (v 0) (v 1) : ℤ)
  let c := (Int.gcd (v 2) (v 3) : ℤ)
  have hg : Int.gcd a c = 1 := by
    apply s.primitive
    intro i
    fin_cases i
    · exact (Int.gcd_dvd_left a c).trans (Int.gcd_dvd_left _ _)
    · exact (Int.gcd_dvd_left a c).trans (Int.gcd_dvd_right _ _)
    · exact (Int.gcd_dvd_right a c).trans (Int.gcd_dvd_left _ _)
    · exact (Int.gcd_dvd_right a c).trans (Int.gcd_dvd_right _ _)
  refine ⟨![Int.gcdA a c * Int.gcdA (v 0) (v 1), Int.gcdA a c * Int.gcdB (v 0) (v 1),
    Int.gcdB a c * Int.gcdA (v 2) (v 3), Int.gcdB a c * Int.gcdB (v 2) (v 3)], ?_⟩
  have hh : (1:ℤ) = a * Int.gcdA a c + c * Int.gcdB a c := by
    simpa only [hg,Nat.cast_one] using Int.gcd_eq_gcd_ab a c
  have ha : a = _ := Int.gcd_eq_gcd_ab (v 0) (v 1)
  have hc : c = _ := Int.gcd_eq_gcd_ab (v 2) (v 3)
  simp only [dotProduct,Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  change _ * v 0 + _ * v 1 + _ * v 2 + _ * v 3 = 1
  (simp [mul_comm']; linear_combination -hh - Int.gcdA a c * ha - Int.gcdB a c * hc)

theorem orbit_bezout (s : Seed) (w : List (Fin 4)) : ∃ b : Quad, b ⬝ᵥ orbit s.bend w = 1 := by
  obtain ⟨b,hb⟩ := seed_bezout s
  refine ⟨dualWord b w.reverse, ?_⟩
  rw [dualWord_pair]
  have rev (v : Quad) : orbit (orbit v w) w.reverse = v := by
    induction w generalizing v with
    | nil => rfl
    | cons i w ih =>
      rw [List.reverse_cons]
      change orbit (orbit (reflect i v) w) (w.reverse ++ [i]) = v
      have hh (x : Quad) : orbit x (w.reverse ++ [i]) = reflect i (orbit x w.reverse) := by
        simp [orbit,List.foldl_append]
      rw [hh, ih, reflect_twice]
  rw [rev,hb]

/-- BK (5.12) for the two word lists at a prime in the small range. -/
private theorem two_factor_prime_count {ι κ : Type*} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (s : Seed) (j : Fin 4) (I : Finset ι) (J : Finset κ)
    (left : ι → List (Fin 4)) (right : κ → List (Fin 4))
    (t : ZMod p) (T E : ℝ) (ht : 0 ≤ T) (he : 0 ≤ E)
    (hbal : (p:ℝ)^3 * E ≤ T)
    (hm : ∀ x, ((J.filter (fun z => reduceQuad p (orbit s.bend (right z)) = x)).card:ℝ)
      ≤ T / (p:ℝ)^3 + E) :
    (∑ i ∈ I, ((J.filter fun z =>
      (orbit s.bend (right z ++ left i) j : ZMod p) = t).card:ℝ)) ≤
      I.card * (4 * T / (p:ℝ)) := by
  refine (Finset.sum_le_sum (g := fun _ => 4*T/(p:ℝ)) ?_).trans_eq ?_
  · intro i _
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      small_prime_count hp s j (left i) J right (fun _ => 1) t T E ht he hbal
        (fun x => by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hm x)
  · rw [Finset.sum_const, nsmul_eq_mul]

/-- BK (5.12) for every large modulus, including composite q.
No primitivity or coprimality hypotheses on the two word lists. -/
theorem two_factor_large_count {ι κ : Type*} {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (s : Seed) (j : Fin 4) (I : Finset ι) (J : Finset κ)
    (left : ι → List (Fin 4)) (right : κ → List (Fin 4))
    (H q : ℕ) (a : ℤ)
    (height : ∀ i ∈ I, ∀ k, |outputRow j (left i) k| ≤ (H : ℤ))
    (large : 24 * (2 * H)^4 < q)
    (T E : ℝ) (ht : 0 ≤ T) (he : 0 ≤ E) (hbal : (p:ℝ)^3 * E ≤ T)
    (hm : ∀ x, ((I.filter (fun i => reduceQuad p (outputRow j (left i)) = x)).card:ℝ)
      ≤ T / (p:ℝ)^3 + E) :
    (∑ i ∈ I, ((J.filter fun z =>
      (q:ℤ) ∣ orbit s.bend (right z ++ left i) j - a).card:ℝ)) ≤
      J.card * (4 * T / (p:ℝ)) := by
  choose b hb using fun z => orbit_bezout s (right z)
  have hc := large_modulus_product hp I J left j (fun _ => 1) (fun _ _ => zero_le_one)
    (fun z => orbit s.bend (right z)) b (fun z _ => hb z) H q a height large T E ht he hbal
    (fun x => by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hm x)
  (have h_simpa_ := (hc); (simp only [Finset.sum_const, nsmul_eq_mul, mul_one, orbit, List.foldl_append] at h_simpa_ ⊢; dsimp only [Nat.cast]; assumption))

end Kontorovich.ApollonianLocalGlobal
