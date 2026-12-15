module

public import Kontorovich.ApollonianLocalGlobal.OrbitProjection
public import Kontorovich.ApollonianLocalGlobal.Ramanujan
public import PaperLib.NumberTheory.DirichletCharacter.RamanujanSum

/-! BK §6. Complete the truncated singular series inside one finite orbit.
The divisor sum is exact, without independence at distinct primes. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

def orbitTerm (s : Seed) (σ : Equiv.Perm (Fin 4)) (n d : ℕ) : ℝ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    (∑ v ∈ localOrbit s σ d, localRamanujan d n (v 3)) / (localOrbit s σ d).card

def orbitDensity (s : Seed) (σ : Equiv.Perm (Fin 4)) (n N : ℕ) [NeZero N] : ℝ :=
  (N : ℝ) * ((localOrbit s σ N).filter (fun v => v 3 = (n : ZMod N))).card /
    (localOrbit s σ N).card

private theorem orbitTerm_lift (s : Seed) (σ : Equiv.Perm (Fin 4)) (n N d : ℕ)
    [NeZero N] (hd : d ∣ N) :
    orbitTerm s σ n d =
      (∑ v ∈ localOrbit s σ N,
        (ZMod.intRamanujanSum d ((v 3).val - (n : ℤ)) : ℝ)) /
        (localOrbit s σ N).card := by
  have hn : d ≠ 0 := ne_zero_of_dvd_ne_zero (NeZero.ne N) hd
  let : NeZero d := ⟨hn⟩
  rw [orbitTerm, dite_eq_right hn]
  refine (orbit_average_project s σ N d hd (fun v => localRamanujan d n (v 3))).symm.trans ?_
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  have he : ZMod.castHom hd (ZMod d) (v 3) = ((v 3).val : ZMod d) := by
    simpa only [ZMod.natCast_zmod_val] using
      map_natCast (ZMod.castHom hd (ZMod d)) (v 3).val
  simpa only [he, Int.cast_natCast] using
    localRamanujan_eq_intRamanujanSum d n ((v 3).val : ℤ)

theorem sum_orbitTerm_divisors (s : Seed) (σ : Equiv.Perm (Fin 4)) (n N : ℕ)
    [NeZero N] :
    (∑ d ∈ N.divisors, orbitTerm s σ n d) = orbitDensity s σ n N := by
  calc
    _ = ∑ d ∈ N.divisors, (∑ v ∈ localOrbit s σ N,
        (ZMod.intRamanujanSum d ((v 3).val - (n : ℤ)) : ℝ)) /
        (localOrbit s σ N).card := Finset.sum_congr rfl fun d hd =>
      orbitTerm_lift s σ n N d (Nat.mem_divisors.mp hd).1
    _ = _ := by
      rw [← Finset.sum_div, Finset.sum_comm, orbitDensity]
      have eval (v : Fin 4 → ZMod N) :
          (∑ d ∈ N.divisors, (ZMod.intRamanujanSum d ((v 3).val - (n : ℤ)) : ℝ)) =
            if v 3 = (n : ZMod N) then (N : ℝ) else 0 := by
        have h : (N : ℤ) ∣ ((v 3).val : ℤ) - n ↔ v 3 = (n : ZMod N) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          simp only [Int.cast_sub, Int.cast_natCast, ZMod.natCast_zmod_val, sub_eq_zero]
        rw [← Int.cast_sum, ZMod.sum_divisors_intRamanujanSum]
        simp only [h, apply_ite (Int.cast (R := ℝ)), Int.cast_natCast, Int.cast_zero]
      simp_rw [eval]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem orbitDensity_pos (s : Seed) (σ : Equiv.Perm (Fin 4)) (n N : ℕ)
    [NeZero N] (hn : n ∈ admissible (labelBends s (σ 3))) :
    0 < orbitDensity s σ n N := by
  have h : 0 < ((localOrbit s σ N).filter (fun v => v 3 = (n : ZMod N))).card :=
    label_coordinate_slice_pos s σ rfl N hn
  have hc : 0 < (localOrbit s σ N).card := h.trans_le (Finset.card_filter_le _ _)
  unfold orbitDensity
  exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
    (Nat.cast_pos.mpr h)) (Nat.cast_pos.mpr hc)

private theorem coordinateSeries_eq_sum (s : Seed) (W : Window) (n : ℕ) :
    coordinateSeries s W n = ∑ d ∈ Finset.Ico 1 W.Q, orbitTerm s W.labels n d := by
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 1 i, orbitTerm, dite_eq_right (Nat.succ_ne_zero i)]

/-- Every d below the cutoff divides N, e.g. N=(Q-1)!. Control of the
omitted divisors turns a finite density into a major-arc lower bound. -/
theorem coordinateSeries_approx (s : Seed) (W : Window) (n N : ℕ) [NeZero N]
    (hd : ∀ d ∈ Finset.Ico 1 W.Q, d ∣ N) :
    |orbitDensity s W.labels n N - coordinateSeries s W n| ≤
      ∑ d ∈ N.divisors \ Finset.Ico 1 W.Q, |orbitTerm s W.labels n d| := by
  have sub : Finset.Ico 1 W.Q ⊆ N.divisors :=
    fun d h => Nat.mem_divisors.mpr ⟨hd d h, NeZero.ne N⟩
  rw [← sum_orbitTerm_divisors, coordinateSeries_eq_sum, ← Finset.sum_sdiff_eq_sub sub]
  exact Finset.abs_sum_le_sum_abs _ _

/-- BK §6, partial Euler factor through p^k. This is the orbit
density and is positive for every admissible label. -/
theorem partialEulerFactor (s : Seed) (σ : Equiv.Perm (Fin 4)) (n : ℕ)
    (hn : n ∈ admissible (labelBends s (σ 3))) {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (∑ i ∈ Finset.range (k+1), orbitTerm s σ n (p^i)) = orbitDensity s σ n (p^k) ∧
    0 < orbitDensity s σ n (p^k) := by
  refine ⟨?_, orbitDensity_pos s σ n _ hn⟩
  rw [← sum_orbitTerm_divisors, Nat.sum_divisors_prime_pow (Fact.out : p.Prime)]

/-- The Ramanujan coefficient at p^(k+1) is the difference of the densities
at p^(k+1) and p^k. It vanishes when these densities agree. -/
theorem orbitTerm_prime_power (s : Seed) (σ : Equiv.Perm (Fin 4)) (n : ℕ)
    {p : ℕ} [Fact p.Prime] (k : ℕ) :
    orbitTerm s σ n (p^(k+1)) =
      orbitDensity s σ n (p^(k+1)) - orbitDensity s σ n (p^k) := by
  rw [← sum_orbitTerm_divisors, ← sum_orbitTerm_divisors,
    Nat.sum_divisors_prime_pow (Fact.out : p.Prime),
    Nat.sum_divisors_prime_pow (Fact.out : p.Prime), Finset.sum_range_succ]
  ring

theorem localRamanujan_crt {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (n : ℕ) (z : ZMod (a*b)) :
    localRamanujan (a*b) n z = localRamanujan a n (ZMod.chineseRemainder h z).1 *
      localRamanujan b n (ZMod.chineseRemainder h z).2 := by
  obtain ⟨x,rfl⟩ : ∃ x : ℤ, (x : ZMod (a*b)) = z :=
    ⟨z.val, by simp⟩
  rw [map_intCast, Prod.fst_intCast, Prod.snd_intCast,
    localRamanujan_eq_intRamanujanSum, localRamanujan_eq_intRamanujanSum,
    localRamanujan_eq_intRamanujanSum, ZMod.intRamanujanSum_mul_of_coprime h, Int.cast_mul]

/-- BK (2.19) is used only for the image of the vector orbit at
coprime levels. No identification of the whole orthogonal group is needed. -/
theorem orbitTerm_mul_of_crt (s : Seed) (σ : Equiv.Perm (Fin 4))
    (n : ℕ) {a b : ℕ} [NeZero a] [NeZero b] (h : a.Coprime b)
    (hc : (localOrbit s σ (a*b)).image (fun v =>
      (fun i => (ZMod.chineseRemainder h (v i)).1,
       fun i => (ZMod.chineseRemainder h (v i)).2)) =
       (localOrbit s σ a) ×ˢ (localOrbit s σ b)) :
    orbitTerm s σ n (a*b) = orbitTerm s σ n a * orbitTerm s σ n b := by
  let F (v : Fin 4 → ZMod (a*b)) := (fun i => (ZMod.chineseRemainder h (v i)).1,
      fun i => (ZMod.chineseRemainder h (v i)).2)
  have hi : Function.Injective F := by
    intro x y he
    funext i
    exact (ZMod.chineseRemainder h).injective (Prod.ext
      (congrFun (congrArg Prod.fst he) i) (congrFun (congrArg Prod.snd he) i))
  have card : (localOrbit s σ (a*b)).card =
      (localOrbit s σ a).card * (localOrbit s σ b).card := by
    rw [← Finset.card_product, ← hc]
    exact (Finset.card_image_of_injective _ hi).symm
  have sm : (∑ v ∈ localOrbit s σ (a*b), localRamanujan (a*b) n (v 3)) =
      (∑ v ∈ localOrbit s σ a, localRamanujan a n (v 3)) *
      (∑ v ∈ localOrbit s σ b, localRamanujan b n (v 3)) := by
    let G (x : (Fin 4 → ZMod a) × (Fin 4 → ZMod b)) :=
      localRamanujan a n (x.1 3) * localRamanujan b n (x.2 3)
    calc
      _ = ∑ x ∈ (localOrbit s σ (a*b)).image F, G x := by
        rw [Finset.sum_image hi.injOn]
        exact Finset.sum_congr rfl fun v _ => localRamanujan_crt h n (v 3)
      _ = _ := by
        rw [show (localOrbit s σ (a*b)).image F = _ from hc, Finset.sum_product]
        (simp only [G, Finset.sum_mul, Finset.mul_sum]; dsimp only [Kontorovich.ApollonianLocalGlobal.localOrbit]; exact (by
  exact Finset.sum_comm))
  simp only [orbitTerm, dite_eq_right (NeZero.ne (a*b)), dite_eq_right (NeZero.ne a),
    dite_eq_right (NeZero.ne b), sm, card, Nat.cast_mul, div_mul_div_comm]

end Kontorovich.ApollonianLocalGlobal
