module
public import Kontorovich.ApollonianLocalGlobal.OrbitCRT
public import Kontorovich.ApollonianLocalGlobal.UniformCounting
public import Kontorovich.ApollonianLocalGlobal.QuadraticFibres
import Mathlib.Tactic.LinearCombination

/-! BK (5.12), small composite moduli. Work on the finite
orbit. Short segments of the unipotents in (2.5) give a slice fraction
without a projective stabilizer count. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset Matrix
open scoped Classical
variable {q : ℕ}

def pairLead (i j : Fin 4) (v : Fin 4 → ZMod q) := 4 * otherSum i j v
def pairSlope (i j : Fin 4) (v : Fin 4 → ZMod q) := 2 * (v j - v i + otherSum i j v)

private theorem pair_coefficients (i j : Fin 4) (h : i ≠ j) (v : Fin 4 → ZMod q) (n : ℕ) :
    let w := ringOrbit v (pairWord i j n)
    w j = pairLead i j v * (n : ZMod q)^2 + pairSlope i j v * n + v j ∧
    pairLead i j w = pairLead i j v ∧
    pairSlope i j w = pairSlope i j v + 2 * n * pairLead i j v := by
  obtain ⟨ht,hi,hj,_⟩ := pairWord_action i j h v n
  dsimp only [pairLead,pairSlope]
  rw [ht,hi,hj]
  refine ⟨by ring, rfl, by ring⟩

private theorem pair_common_annihilator (j : Fin 4) (v : Fin 4 → ZMod q) (Z : ZMod q)
    (h : ∀ i, i ≠ j → pairLead i j v * Z = 0 ∧ pairSlope i j v * Z = 0) :
    ∀ k, 8 * Z * v k = 0 := by
  have he (i : Fin 4) : 4 * Z * v i = 4 * Z * v j := by
    by_cases hij : i = j
    · rw [hij]
    obtain ⟨ha,hb⟩ := h i hij
    unfold pairLead at ha
    unfold pairSlope at hb
    linear_combination ha - 2*hb
  obtain ⟨i,hi⟩ := exists_ne j
  have hz := (h i hi).1
  unfold pairLead otherSum at hz
  intro k
  linear_combination hz - he 0 - he 1 - he 2 - he 3 + he i + 2*he k

variable [NeZero q]

omit [NeZero q] in
private theorem short_direction (j : Fin 4) (v b : Fin 4 → ZMod q) (hb : b ⬝ᵥ v = 1)
    (L : ℕ) (hl : 0 < L) (hq : 8 * L^12 < q) :
    ∃ i : Fin 4, i ≠ j ∧ ∀ z : ℕ, 0 < z → z ≤ L^3 →
      pairLead i j v * z = 0 → pairSlope i j v * z = 0 → False := by
  by_contra hn
  push Not at hn
  have hx (i : Fin 4) : ∃ z : ℕ, 0 < z ∧ z ≤ L^3 ∧
      (i ≠ j → pairLead i j v * z = 0 ∧ pairSlope i j v * z = 0) := by
    by_cases hij : i = j
    · exact ⟨1,one_pos,one_le_pow₀ hl,fun h => (h hij).elim⟩
    obtain ⟨z,hz,hz',ha,hb'⟩ := hn i hij
    bound
  choose z hz hz' hkill using hx
  let Z := ∏ i, z i
  have hZ : 0 < Z := prod_pos fun i _ => hz i
  have hle : Z ≤ L^12 := by
    refine (Finset.prod_le_prod (s := univ) (fun i _ => hz' i)).trans ?_
    simp [← pow_mul]
  have hk := pair_common_annihilator j v Z (by
    intro i hi
    obtain ⟨a,ha⟩ := show z i ∣ Z from dvd_prod_of_mem z (mem_univ i)
    obtain ⟨h₁,h₂⟩ := hkill i hi
    rw [ha,Nat.cast_mul,← mul_assoc,← mul_assoc,h₁,h₂,zero_mul]
    exact ⟨rfl,rfl⟩)
  have he : ((8*Z:ℕ) : ZMod q) = 0 := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ← mul_one (8 * (Z : ZMod q)), ← hb]
    unfold dotProduct
    rw [Finset.mul_sum]
    exact sum_eq_zero fun i _ => by rw [mul_left_comm,hk,mul_zero]
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp he
  exact (not_le_of_gt hq) ((Nat.le_of_dvd (by positivity) hd).trans
    (Nat.mul_le_mul_left 8 hle))

private theorem orbit_sum_even (v : Fin 4 → ZMod q) (w : List (Fin 4))
    (hw : Even w.length) (F : (Fin 4 → ZMod q) → ℕ) :
    ∑ x ∈ evenRingOrbit v, F (ringOrbit x w) = ∑ x ∈ evenRingOrbit v, F x := by
  have act (u : List (Fin 4)) (hu : Even u.length) (x : Fin 4 → ZMod q)
      (hx : x ∈ evenRingOrbit v) : ringOrbit x u ∈ evenRingOrbit v := by
    simp only [evenRingOrbit, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨t,ht,rfl⟩ := hx
    exact ⟨t++u,by rw [List.length_append]; exact ht.add hu, List.foldl_append⟩
  have rev (u : List (Fin 4)) (x : Fin 4 → ZMod q) :
      ringOrbit (ringOrbit x u) u.reverse = x := by
    induction u generalizing x with
    | nil => rfl
    | cons i u ih =>
      rw [List.reverse_cons, show ∀ y, ringOrbit y (u.reverse ++ [i]) =
        ringReflect i (ringOrbit y u.reverse) from fun y => List.foldl_append]
      change ringReflect i (ringOrbit (ringOrbit (ringReflect i x) u) u.reverse) = x
      rw [ih,ringReflect_twice]
  refine sum_bij' (fun x _ => ringOrbit x w) (fun x _ => ringOrbit x w.reverse)
    (act w hw) (act _ (by simpa using hw)) (fun x _ => rev w x) ?_ (fun _ _ => rfl)
  intro x _
  simpa only [List.reverse_reverse] using rev w.reverse x

private theorem orbit_segment_count (v : Fin 4 → ZMod q) (i j : Fin 4)
    (F : (Fin 4 → ZMod q) → ℕ) (L : ℕ)
    (hseg : ∀ x ∈ evenRingOrbit v, (∑ n ∈ range L, F (ringOrbit x (pairWord i j n))) ≤ 2) :
    L * ∑ x ∈ evenRingOrbit v, F x ≤ (evenRingOrbit v).card * 2 := by
  have h := sum_le_sum hseg
  rw [sum_comm] at h
  simp_rw [fun n => orbit_sum_even v _ (pairWord_even i j n) F] at h
  simpa only [sum_const,card_range,smul_eq_mul] using h

theorem seed_orbit_primitive (s : Seed) (x : Fin 4 → ZMod q)
    (hx : x ∈ evenRingOrbit (reduceQuad q s.bend)) :
    ∃ b, b ⬝ᵥ x = 1 := by
  simp only [evenRingOrbit, mem_filter, mem_univ, true_and] at hx
  obtain ⟨w,_,rfl⟩ := hx
  obtain ⟨b,hb⟩ := orbit_bezout s w
  refine ⟨reduceQuad q b,?_⟩
  have he : ringOrbit (reduceQuad q s.bend) w = reduceQuad q (orbit s.bend w) :=
    ringOrbit_intCast _ _
  rw [he,reduce_dot,hb,Int.cast_one]

private theorem direction_mass (v : Fin 4 → ZMod q) (i j : Fin 4) (t : ZMod q) (L : ℕ) :
    L * (∑ x ∈ evenRingOrbit v, if i ≠ j ∧ x j = t ∧
      ∀ z : ℕ, 0 < z → z ≤ L^3 → pairLead i j x * z = 0 →
        pairSlope i j x * z = 0 → False then 1 else 0) ≤ (evenRingOrbit v).card * 2 := by
  apply orbit_segment_count v i j
  intro x _
  by_cases hij : i = j
  · simp [hij]
  by_cases hs : ∀ z : ℕ, 0 < z → z ≤ L^3 → pairLead i j x * z = 0 →
      pairSlope i j x * z = 0 → False
  · have hc := quadratic_short_fibre_card_le_two q L (pairLead i j x)
      (pairSlope i j x) (x j - t) hs
    rw [Finset.card_eq_sum_ones, Finset.sum_filter] at hc
    refine le_trans (sum_le_sum ?_) hc
    intro n _
    split
    · rename_i h
      have he := (pair_coefficients i j hij x n).1.symm.trans h.2.1
      rw [show pairLead i j x * (n:ZMod q)^2 + pairSlope i j x * n + (x j - t) = 0
        by rw [← add_sub_assoc, he, sub_self], ite_eq_left rfl]
    · exact Nat.zero_le _
  · push Not at hs
    obtain ⟨z,hz,hz',ha,hb⟩ := hs
    refine le_trans (le_of_eq (sum_eq_zero ?_)) (by decide : (0:ℕ) ≤ 2)
    intro n _
    apply ite_eq_right
    intro hh
    obtain ⟨_,ha',hb'⟩ := pair_coefficients i j hij x n
    apply hh.2.2 z hz hz'
    · rw [ha',ha]
    · grind only

/-- A power saving at every modulus including powers of 2 and 3. -/
private theorem orbit_slice_fraction (s : Seed) (j : Fin 4) (t : ZMod q)
    (L : ℕ) (hl : 0 < L) (hq : 8 * L^12 < q) :
    let O := evenRingOrbit (reduceQuad q s.bend)
    L * (O.filter fun x => x j = t).card ≤ 8 * O.card := by
  intro O
  let F (i : Fin 4) (x : Fin 4 → ZMod q) : ℕ :=
    if i ≠ j ∧ x j = t ∧ ∀ z : ℕ, 0 < z → z ≤ L^3 → pairLead i j x * z = 0 →
      pairSlope i j x * z = 0 → False then 1 else 0
  have hc : (O.filter fun x => x j = t).card ≤ ∑ x ∈ O, ∑ i, F i x := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    apply sum_le_sum
    intro x hx
    split
    · rename_i h
      obtain ⟨b,hb⟩ := seed_orbit_primitive s x hx
      obtain ⟨i,hi,hs⟩ := short_direction j x b hb L hl hq
      exact le_trans (le_of_eq (show 1 = F i x from (ite_eq_left ⟨hi,h,hs⟩).symm))
        (single_le_sum (f := fun k => F k x) (fun _ _ => Nat.zero_le _) (mem_univ i))
    · exact Nat.zero_le _
  refine (Nat.mul_le_mul_left L hc).trans ?_
  rw [sum_comm, Finset.mul_sum]
  refine (sum_le_sum (g := fun _ => O.card * 2)
    (fun i _ => direction_mass (reduceQuad q s.bend) i j t L)).trans ?_
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
  exact le_of_eq (by ring)

private theorem orbit_slice_power (s : Seed) (j : Fin 4) (t : ZMod q) (η : ℝ)
    (hη : η ≤ 1/12) :
    let O := evenRingOrbit (reduceQuad q s.bend)
    (q:ℝ)^η * ((O.filter fun x => x j = t).card:ℝ) ≤ 32 * O.card := by
  intro O
  let R := (q:ℝ)^(1/12:ℝ)
  let L := ⌊R/2⌋₊
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hR : 0 < R := by unfold R; positivity
  have hq : (q:ℝ)^η ≤ R := Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast NeZero.pos q) hη
  have hL : R/2 < (L:ℝ)+1 := Nat.lt_floor_add_one _
  refine (mul_le_mul_of_nonneg_right hq (by positivity)).trans ?_
  by_cases hl : L = 0
  · rw [hl,Nat.cast_zero] at hL
    exact mul_le_mul (by linarith) (Nat.cast_le.mpr (card_filter_le _ _)) (by positivity) (by norm_num)
  have he : R^12 = q := by
    unfold R
    rw [← Real.rpow_mul_natCast hp.le]
    norm_num
  have hb : 8 * L^12 < q := by
    have h' : (L:ℝ) ≤ R/2 := Nat.floor_le (by positivity)
    have h'' := pow_le_pow_left₀ (by positivity : 0 ≤ (L:ℝ)) h' 12
    rw [div_pow,he] at h''
    exact_mod_cast (show 8*(L:ℝ)^12 < q by linarith)
  have hc : (L:ℝ) * ((O.filter fun x => x j = t).card:ℝ) ≤ 8 * O.card :=
    by exact_mod_cast orbit_slice_fraction s j t L (Nat.pos_of_ne_zero hl) hb
  have h1 : (1:ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero hl
  refine (mul_le_mul_of_nonneg_right (show R ≤ 4*L by linarith) (by positivity)).trans ?_
  linarith only [hc]

private theorem orbit_slice_after_word (s : Seed) (j : Fin 4) (t : ZMod q)
    (left : List (Fin 4)) (he : Even left.length) :
    let O := evenRingOrbit (reduceQuad q s.bend)
    (O.filter fun x => ringOrbit x left j = t).card =
      (O.filter fun x => x j = t).card := by
  intro O
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  exact orbit_sum_even (reduceQuad q s.bend) left he (fun x => if x j = t then 1 else 0)

private theorem orbit_size_trivial (s : Seed) (q : ℕ) [NeZero q] :
    (evenRingOrbit (reduceQuad q s.bend)).card ≤ q^4 := by
  refine (card_le_univ _).trans_eq ?_
  simp [ZMod.card]

/-- The main term uses the orbit index. There are at most q⁴ residue vectors,
so an error E per vector contributes at most q⁴ E. -/
theorem small_orbit_count {κ : Type*} (s : Seed) (j : Fin 4) (J : Finset κ)
    (left : List (Fin 4)) (he : Even left.length) (right : κ → List (Fin 4))
    (hr : ∀ z ∈ J, Even (right z).length) (a : ℤ)
    (η T E : ℝ) (hη : η ≤ 1/12) (ht : 0 ≤ T) (he₀ : 0 ≤ E)
    (hbal : (q:ℝ)^4 * E ≤ T)
    (hm : ∀ x ∈ evenRingOrbit (reduceQuad q s.bend),
      ((J.filter (fun z => reduceQuad q (orbit s.bend (right z)) = x)).card:ℝ)
        ≤ T / (evenRingOrbit (reduceQuad q s.bend)).card + E) :
    ((J.filter fun z => (q:ℤ) ∣ orbit s.bend (right z ++ left) j - a).card:ℝ)
      ≤ 64 * T / (q:ℝ)^η := by
  let O := evenRingOrbit (reduceQuad q s.bend)
  let S := O.filter fun x => ringOrbit x left j = (a:ZMod q)
  let V := fun z => reduceQuad q (orbit s.bend (right z))
  let J' := J.filter fun z => (q:ℤ) ∣ orbit s.bend (right z ++ left) j - a
  have hmap (z) (hz : z ∈ J') : V z ∈ S := by
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    refine mem_filter.mpr ⟨?_,?_⟩
    · simp only [O,evenRingOrbit,mem_filter,mem_univ,true_and]
      exact ⟨right z,hr z hz,ringOrbit_intCast _ _⟩
    · have hcast := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      rw [Int.cast_sub,sub_eq_zero] at hcast
      change ringOrbit (fun i => (orbit s.bend (right z) i : ZMod q)) left j = _
      rw [ringOrbit_intCast]
      simpa only [orbit,List.foldl_append] using hcast
  have hc : (J'.card:ℝ) ≤ S.card * (T / (O.card:ℝ) + E) := by
    rw [card_eq_sum_card_fiberwise hmap,Nat.cast_sum]
    refine (sum_le_sum (g := fun _ => T / (O.card:ℝ) + E) ?_).trans_eq ?_
    · intro x hx
      refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) (hm x (mem_filter.mp hx).1)
      intro z hz
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hz).1).1,(mem_filter.mp hz).2⟩
    · rw [sum_const,nsmul_eq_mul]
  have hS : (q:ℝ)^η * S.card ≤ 32 * (O.card:ℝ) := by
    unfold S
    rw [orbit_slice_after_word s j _ left he]
    exact orbit_slice_power s j _ η hη
  have hO : (0:ℝ) < O.card := by
    apply Nat.cast_pos.mpr
    apply card_pos.mpr
    refine ⟨reduceQuad q s.bend, ?_⟩
    simp only [O,evenRingOrbit,mem_filter,mem_univ,true_and]
    exact ⟨[],by simp,rfl⟩
  have hE : (O.card:ℝ) * E ≤ T :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast orbit_size_trivial s q :
      (O.card:ℝ) ≤ (q:ℝ)^4) he₀).trans hbal
  have hp : (0:ℝ) < (q:ℝ)^η := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  refine hc.trans ((le_div_iff₀ hp).mpr ?_)
  rw [mul_comm _ ((q:ℝ)^η),← mul_assoc]
  refine (mul_le_mul_of_nonneg_right hS (by positivity)).trans ?_
  rw [mul_assoc,mul_add,mul_div_cancel₀ _ hO.ne']
  linarith

end Kontorovich.ApollonianLocalGlobal
