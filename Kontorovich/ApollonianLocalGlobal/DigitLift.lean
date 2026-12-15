module
public import Kontorovich.ApollonianLocalGlobal.OrbitSlices
public import Kontorovich.ApollonianLocalGlobal.Ellipticity

/-! BK §6, prime-power coefficients. Slice the orbit by the vector d·x
at the current modulus. Within a fibre one pair of reflections translates
the last digit of the chosen coordinate through every possible value. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical
variable {q : ℕ}

theorem pair_step_eq (i j : Fin 4) (h : i ≠ j) (x : Fin 4 → ZMod q)
    (d m : ℕ) (hd : 4*(d:ZMod q)^2 = 0)
    (b : ZMod q) (hb : pairSlope i j x * d = b) (hb' : (d:ZMod q)*b = 0) :
    let y := ringOrbit x (pairWord i j (d*m))
    (fun k => (d:ZMod q)*y k) = (fun k => (d:ZMod q)*x k) ∧ y j = x j + b*m := by
  obtain ⟨_,hi,hj,hk⟩ := pairWord_action i j h x (d*m)
  dsimp only
  rw [Nat.cast_mul] at hi hj
  unfold pairSlope at hb
  have he : ringOrbit x (pairWord i j (d*m)) j = x j + b*m := by
    rw [hj]
    linear_combination (m:ZMod q) * hb + (m:ZMod q)^2 * otherSum i j x * hd
  refine ⟨?_,he⟩
  funext k
  by_cases hkj : k = j
  · subst k
    rw [he,mul_add,← mul_assoc _ b,hb',zero_mul,add_zero]
  by_cases hki : k = i
  · subst k
    rw [hi]
    linear_combination (d:ZMod q) * (m:ZMod q) * hb + (m:ZMod q)*hb' +
      ((d:ZMod q)*(m:ZMod q)^2 - m) * otherSum i j x * hd
  rw [hk _ hki hkj]

theorem pair_slope_scaled (i j : Fin 4) (x y : Fin 4 → ZMod q) (d : ℕ)
    (h : (fun k => (d:ZMod q)*x k) = (fun k => (d:ZMod q)*y k)) :
    pairSlope i j x * d = pairSlope i j y * d := by
  unfold pairSlope otherSum
  linear_combination 2 * congrFun h 0 + 2 * congrFun h 1 +
    2 * congrFun h 2 + 2 * congrFun h 3 - 4 * congrFun h i

variable [NeZero q]

theorem orbit_fibre_cancel (v : Fin 4 → ZMod q) (L : (Fin 4 → ZMod q) → ZMod q)
    (F : ZMod q → ℝ) (p d : ℕ) (hp : 0 < p)
    (step : ∀ y ∈ evenRingOrbit v, ∃ i j : Fin 4, ∃ b : ZMod q,
      (∀ x : Fin 4 → ZMod q, (fun k => (d:ZMod q)*x k) = (fun k => (d:ZMod q)*y k) →
        ∀ m : ℕ, let w := ringOrbit x (pairWord i j (d*m))
        (fun k => (d:ZMod q)*w k) = (fun k => (d:ZMod q)*x k) ∧ L w = L x + b*m) ∧
      ∀ t : ZMod q, (∑ m ∈ range p, F (t + b*m)) = 0) :
    (∑ x ∈ evenRingOrbit v, F (L x)) = 0 := by
  let V (x : Fin 4 → ZMod q) := fun k => (d:ZMod q)*x k
  let O := evenRingOrbit v
  have maps : ∀ x ∈ O, V x ∈ O.image V := fun x hx => mem_image_of_mem V hx
  change (∑ x ∈ O, F (L x)) = 0
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_eq_zero
  intro z hz
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
  obtain ⟨i,j,b,hb,hF⟩ := step y hy
  let S := O.filter fun x => V x = V y
  let g (m : ℕ) (x : Fin 4 → ZMod q) := ringOrbit x (pairWord i j (d*m))
  have hg (m : ℕ) (x) (hx : x ∈ S) : g m x ∈ S ∧ L (g m x) = L x + b*m := by
    obtain ⟨hx,hxy⟩ := mem_filter.mp hx
    obtain ⟨hv,he⟩ := hb x hxy m
    refine ⟨mem_filter.mpr ⟨?_,hv.trans hxy⟩,he⟩
    simp only [O,evenRingOrbit,mem_filter,mem_univ,true_and] at hx ⊢
    obtain ⟨w,hw,rfl⟩ := hx
    exact ⟨w++pairWord i j (d*m),by rw [List.length_append]; exact hw.add (pairWord_even ..),
      List.foldl_append⟩
  have hinj (w : List (Fin 4)) : Function.Injective
      (fun x : Fin 4 → ZMod q => ringOrbit x w) := by
    induction w with
    | nil => exact fun _ _ he => he
    | cons i w ih =>
      intro x y he
      have hh : ringReflect i x = ringReflect i y := ih he
      exact (ringReflect_twice i x).symm.trans ((congrArg (ringReflect i) hh).trans (ringReflect_twice i y))
  have hsum (m : ℕ) : (∑ x ∈ S, F (L x + b*m)) = ∑ x ∈ S, F (L x) := by
    have hi : Function.Injective (g m) := hinj _
    have him : S.image (g m) = S := eq_of_subset_of_card_le
      (image_subset_iff.mpr (fun x hx => (hg m x hx).1)) (card_image_of_injective _ hi).ge
    calc
      _ = ∑ x ∈ S, F (L (g m x)) := sum_congr rfl fun x hx => by rw [(hg m x hx).2]
      _ = ∑ x ∈ S.image (g m), F (L x) := by rw [sum_image hi.injOn]
      _ = _ := by rw [him]
  have hzero : (∑ m ∈ range p, ∑ x ∈ S, F (L x + b*m)) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun x _ => hF _
  simp_rw [hsum] at hzero
  rw [sum_const,card_range,nsmul_eq_mul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left (by positivity)

theorem even_orbit_fibre_cancel (v : Fin 4 → ZMod q) (j : Fin 4)
    (F : ZMod q → ℝ) (p d : ℕ) (hp : 0 < p) (hd : 4*(d:ZMod q)^2 = 0)
    (step : ∀ x ∈ evenRingOrbit v, ∃ i : Fin 4, i ≠ j ∧
      ∃ b : ZMod q, pairSlope i j x * d = b ∧ (d:ZMod q)*b = 0 ∧
        ∀ t : ZMod q, (∑ m ∈ range p, F (t + b*m)) = 0) :
    (∑ x ∈ evenRingOrbit v, F (x j)) = 0 := by
  apply orbit_fibre_cancel v (fun x => x j) F p d hp
  intro y hy
  obtain ⟨i,hij,b,hb,hb',hF⟩ := step y hy
  refine ⟨i,j,b,?_,hF⟩
  intro x hxy m
  exact pair_step_eq i j hij x d m hd b ((pair_slope_scaled i j x y d hxy).trans hb) hb'

theorem permuted_seed (s : Seed) (σ : Equiv.Perm (Fin 4)) :
    ∃ t : Seed, t.bend = s.bend ∘ σ := by
  refine ⟨⟨s.bend ∘ σ, frame_cone s [] σ, frame_total_pos s [] σ, ?_⟩,rfl⟩
  intro d hd
  apply s.primitive
  intro i
  simpa using hd (σ.symm i)

theorem pairSlope_cast (q : ℕ) (v : Quad) (i j : Fin 4) :
    pairSlope i j (reduceQuad q v) =
      ((2 * (total v - 2 * v i) : ℤ) : ZMod q) := by
  simp only [pairSlope,otherSum,reduceQuad,total]
  push_cast
  ring

theorem prime_step_zero (p k d : ℕ) (hd : p ∣ d) (h : p^k ∣ 4*d) :
    4 * (d : ZMod (p^(k+1)))^2 = 0 ∧
    (d : ZMod (p^(k+1))) * (p : ZMod (p^(k+1)))^k = 0 := by
  constructor
  · have hh : p^(k+1) ∣ 4*d^2 := by
      rw [pow_succ,pow_two,← mul_assoc]
      exact Nat.mul_dvd_mul h hd
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hh
  · have hh : p^(k+1) ∣ d*p^k := by
      rw [pow_succ']
      exact Nat.mul_dvd_mul hd dvd_rfl
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hh

end Kontorovich.ApollonianLocalGlobal
