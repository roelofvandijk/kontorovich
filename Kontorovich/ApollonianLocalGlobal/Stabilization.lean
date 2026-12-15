module
public import Kontorovich.ApollonianLocalGlobal.DigitLift
public import Kontorovich.ApollonianLocalGlobal.RamanujanShift
public import Kontorovich.ApollonianLocalGlobal.OddSlope
public import Kontorovich.ApollonianLocalGlobal.DyadicSlope

/-! BK §6, (6.8). For the coordinate marginal it suffices to lift one
digit along a unipotent orbit in each fibre. This avoids identifying
an orthogonal quotient at a ramified prime. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem orbitTerm_zero_of_slope (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p k d : ℕ) (hp : p.Prime) (hd : p ∣ d) (hd' : p^k ∣ 4*d)
    (hs : ∀ t : Seed, ∀ w : List (Fin 4),
      let v := orbit t.bend w
      ∃ i : Fin 4, i ≠ 3 ∧ ∃ u : ℤ, (u : ZMod p) ≠ 0 ∧
        2*(total v - 2*v i)*d = (p:ℤ)^k * u) :
    orbitTerm s σ n (p^(k+1)) = 0 := by
  let : NeZero p := ⟨hp.ne_zero⟩
  let Q := p^(k+1)
  obtain ⟨t,ht⟩ := permuted_seed s σ
  have he : localOrbit s σ Q = evenRingOrbit (reduceQuad Q t.bend) := by
    rw [ht]
    rfl
  simp only [orbitTerm, dite_eq_right (NeZero.ne (p^(k+1)))]
  apply div_eq_zero_iff.mpr
  left
  rw [he]
  obtain ⟨h₁,h₂⟩ := prime_step_zero p k d hd hd'
  apply even_orbit_fibre_cancel (reduceQuad Q t.bend) 3 (localRamanujan Q n) p d hp.pos h₁
  intro x hx
  simp only [evenRingOrbit,Finset.mem_filter,Finset.mem_univ,true_and] at hx
  obtain ⟨w,_,rfl⟩ := hx
  obtain ⟨i,hi,u,hu,hu'⟩ := hs t w
  refine ⟨i,hi,(p:ZMod Q)^k * (u:ZMod Q),?_,?_,fun b =>
    localRamanujan_prime_pow_shift_sum hp k n b u hu⟩
  · rw [show ringOrbit (reduceQuad Q t.bend) w = reduceQuad Q (orbit t.bend w)
        from ringOrbit_intCast _ _, pairSlope_cast]
    simpa only [Int.cast_mul,Int.cast_pow,Int.cast_natCast] using
      congrArg (fun z : ℤ => (z:ZMod Q)) hu'
  · rw [← mul_assoc,h₂,zero_mul]

theorem orbitTerm_odd_high (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n p : ℕ) (hp : p.Prime) (h₂ : p ≠ 2) (e : ℕ) (he : 1 < e) :
    orbitTerm s σ n (p^e) = 0 := by
  obtain _|k := e
  · omega
  apply orbitTerm_zero_of_slope s σ n p k (p^k) hp
    (dvd_pow_self _ (by omega)) (dvd_mul_left _ _)
  intro t w v
  obtain ⟨i,hi,h⟩ := orbit_exists_odd_prime_slope hp h₂ t w 3
  exact ⟨i,hi,2*(total v - 2*v i),h,by rw [Nat.cast_pow,mul_comm]⟩

theorem orbitTerm_dyadic_high (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n e : ℕ) (he : 3 < e) : orbitTerm s σ n (2^e) = 0 := by
  obtain ⟨l,rfl⟩ : ∃ l, e = (l+1+2)+1 := ⟨e-4,by omega⟩
  apply orbitTerm_zero_of_slope s σ n 2 (l+1+2) (2^(l+1)) Nat.prime_two
    (dvd_pow_self _ (by omega)) (by rw [pow_add,mul_comm]; exact dvd_rfl)
  intro t w v
  obtain ⟨i,hi,u,hu,h⟩ := orbit_odd_dyadic_slope t w 3
  refine ⟨i,hi,u,?_,?_⟩
  · obtain ⟨b,hb⟩ := hu
    rw [hb]
    norm_num
    grind only
  · change 2*(total v - 2*v i) = 4*u at h
    rw [h]
    push_cast
    ring

end Kontorovich.ApollonianLocalGlobal
