module
public import Kontorovich.ApollonianLocalGlobal.Stabilization
public import Kontorovich.ApollonianLocalGlobal.PairSlope
public import Kontorovich.ApollonianLocalGlobal.PairEuler

/-! BK (6.6) and Theorem 6.2. The imprimitive spatial pairs in the
Möbius tail require their own local estimates. Translate the output linear
functional, which has dual level one, in place of a single coordinate. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix Finset
variable {q : ℕ}

private theorem linearValue_row (xy : ℕ × ℕ) (x : Fin 4 → ZMod q) :
    linearValue (2 * (xy.1 : ZMod q)) xy.2 x =
      reduceQuad q (shiftedValueRow (2 * (xy.1:ℤ)) xy.2) ⬝ᵥ x := by
  simp [linearValue,reduceQuad,shiftedValueRow,dotProduct,Fin.sum_univ_four]
  ring

private theorem pair_step_dot (i j : Fin 4) (h : i ≠ j) (x a : Fin 4 → ZMod q)
    (d m : ℕ) (hd : 4*(d:ZMod q)^2 = 0) :
    a ⬝ᵥ ringOrbit x (pairWord i j (d*m)) =
      a ⬝ᵥ x + (a j * (pairSlope i j x * d) - a i * (pairSlope j i x * d)) * m := by
  obtain ⟨_,hi,hj,hk⟩ := pairWord_action i j h x (d*m)
  rw [Nat.cast_mul] at hi hj
  have he : ringOrbit x (pairWord i j (d*m)) =
      x + Pi.single j (pairSlope i j x * d * m) - Pi.single i (pairSlope j i x * d * m) := by
    funext k
    simp only [Pi.sub_apply,Pi.add_apply,Pi.single_apply]
    by_cases hj' : k = j
    · subst k
      rw [hj,ite_eq_left rfl,ite_eq_right h.symm]
      unfold pairSlope
      linear_combination (m:ZMod q)^2 * otherSum i j x * hd
    by_cases hi' : k = i
    · subst k
      rw [hi,ite_eq_left rfl,ite_eq_right h]
      unfold pairSlope otherSum
      linear_combination (m:ZMod q)^2 * (x 0+x 1+x 2+x 3-x i-x j) * hd
    rw [hk _ hi' hj',ite_eq_right hi',ite_eq_right hj',add_zero,sub_zero]
  rw [he,dotProduct_sub,dotProduct_add,dotProduct_single,dotProduct_single]
  ring

private theorem pair_minor_cast (a v : Quad) (i j : Fin 4) (d : ℕ) :
    reduceQuad q a j * (pairSlope i j (reduceQuad q v) * d) -
      reduceQuad q a i * (pairSlope j i (reduceQuad q v) * d) =
      ((2 * pairedSlopeMinor a v i j * d : ℤ) : ZMod q) := by
  rw [pairSlope_cast,pairSlope_cast]
  simp only [pairedSlopeMinor,reduceQuad]
  push_cast
  ring

private theorem slope_square_zero (v : Quad) (hv : descartes v = 0)
    (i j : Fin 4) (d : ℕ) (hd : 4*(d:ZMod q)^2 = 0) :
    (d:ZMod q) * (pairSlope i j (reduceQuad q v) * d) = 0 := by
  have he := descartes_total_even_mod v hv
  obtain ⟨r,hr⟩ : ∃ r : ℤ, 2 * (total v - 2 * v i) = 4*r :=
    ⟨total v / 2 - v i, by omega⟩
  rw [pairSlope_cast,hr]
  push_cast
  linear_combination (r : ZMod q)*hd

private theorem pairTerm_zero_of_slope (s : Seed) (σ : Equiv.Perm (Fin 4))
    (xy : ℕ × ℕ) (n p k d : ℕ) (hp : p.Prime) (hd : p ∣ d) (hd' : p^k ∣ 4*d)
    (hs : ∀ t : Seed, ∀ w : List (Fin 4),
      let a := shiftedValueRow (2 * (xy.1:ℤ)) xy.2
      ∃ i j : Fin 4, i ≠ j ∧ ∃ u : ℤ, (u : ZMod p) ≠ 0 ∧
        2*pairedSlopeMinor a (orbit t.bend w) i j * d = (p:ℤ)^k * u) :
    pairTerm s σ xy n (p^(k+1)) = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q := p^(k+1)
  let a := shiftedValueRow (2 * (xy.1:ℤ)) xy.2
  obtain ⟨t,ht⟩ := permuted_seed s σ
  have he : localOrbit s σ Q = evenRingOrbit (reduceQuad Q t.bend) := by
    rw [ht]
    rfl
  simp only [pairTerm, dite_eq_right (NeZero.ne (p^(k+1))),linearValue_row]
  apply div_eq_zero_iff.mpr
  left
  rw [he]
  obtain ⟨h₁,_⟩ := prime_step_zero p k d hd hd'
  apply orbit_fibre_cancel (reduceQuad Q t.bend) (fun x => reduceQuad Q a ⬝ᵥ x)
    (localRamanujan Q n) p d hp.pos
  intro y hy
  simp only [evenRingOrbit,mem_filter,mem_univ,true_and] at hy
  obtain ⟨w,_,rfl⟩ := hy
  obtain ⟨i,j,hij,u,hu,hu'⟩ := hs t w
  let v := orbit t.bend w
  rw [show ringOrbit (reduceQuad Q t.bend) w = reduceQuad Q v from ringOrbit_intCast _ _]
  refine ⟨i,j,(p:ZMod Q)^k * (u:ZMod Q),?_,fun b =>
    localRamanujan_prime_pow_shift_sum hp k n b u hu⟩
  intro x hxy m
  have hi := pair_slope_scaled i j x (reduceQuad Q v) d hxy
  have hj := pair_slope_scaled j i x (reduceQuad Q v) d hxy
  refine ⟨(pair_step_eq i j hij x d m h₁ _ hi
    (slope_square_zero v ((orbit_cone ..).trans t.cone) i j d h₁)).1,?_⟩
  rw [pair_step_dot i j hij x _ d m h₁,hi,hj,pair_minor_cast]
  change 2 * pairedSlopeMinor a v i j * d = (p:ℤ)^k * u at hu'
  rw [hu']
  push_cast
  rfl

theorem pairTerm_odd_high (s : Seed) (σ : Equiv.Perm (Fin 4))
    (xy : ℕ × ℕ) (n p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (e : ℕ) (he : 1 < e) :
    pairTerm s σ xy n (p^e) = 0 := by
  obtain _|k := e
  · omega
  apply pairTerm_zero_of_slope s σ xy n p k (p^k) hp
    (dvd_pow_self _ (by omega)) (dvd_mul_left _ _)
  intro t w a
  obtain ⟨i,j,hij,h⟩ := orbit_exists_odd_prime_pairedSlopeMinor hp h₂ t w xy.1 xy.2
  let : Fact p.Prime := ⟨hp⟩
  have hn : (2 : ZMod p) ≠ 0 := by
    intro hz
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
    have := hp.two_le
    omega
  refine ⟨i,j,hij,2*pairedSlopeMinor a (orbit t.bend w) i j,?_,by rw [Nat.cast_pow,mul_comm]⟩
  rw [Int.cast_mul,Int.cast_ofNat]
  exact mul_ne_zero hn h

theorem pairTerm_dyadic_high (s : Seed) (σ : Equiv.Perm (Fin 4))
    (xy : ℕ × ℕ) (n e : ℕ) (he : 3 < e) :
    pairTerm s σ xy n (2^e) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, e = (l+1+2)+1 := ⟨e-4,by omega⟩
  apply pairTerm_zero_of_slope s σ xy n 2 (l+1+2) (2^(l+1)) Nat.prime_two
    (dvd_pow_self _ (by omega)) (by rw [pow_add,mul_comm]; exact dvd_rfl)
  intro t w a
  obtain ⟨i,j,hij,u,hu,h⟩ := orbit_exists_dyadic_pairedSlopeMinor t w xy.1 xy.2
  refine ⟨i,j,hij,u,?_,?_⟩
  · obtain ⟨b,hb⟩ := hu
    rw [hb]
    norm_num
    grind only
  · change pairedSlopeMinor a (orbit t.bend w) i j = 2*u at h
    rw [h]
    push_cast
    ring

theorem pairTerm_le_modulus (s : Seed) (σ : Equiv.Perm (Fin 4))
    (xy : ℕ × ℕ) (n d : ℕ) : |pairTerm s σ xy n d| ≤ (d : ℝ) := by
  by_cases hd : d = 0
  · simp [hd,pairTerm]
  let : NeZero d := ⟨hd⟩
  rw [pairTerm, dite_eq_right (NeZero.ne d), abs_div,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (localOrbit s σ d).card)]
  by_cases hc : (localOrbit s σ d).card = 0
  · simp [hc]
  · have hc' : (0 : ℝ) < (localOrbit s σ d).card :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hc)
    apply (div_le_iff₀ hc').mpr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _v ∈ localOrbit s σ d, (d : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        exact (abs_localRamanujan_le_totient d n (linearValue (2 * (xy.1 : ZMod d)) xy.2 v)).trans
          (by exact_mod_cast Nat.totient_le d)
      _ = _ := by simp [mul_comm]

end Kontorovich.ApollonianLocalGlobal
