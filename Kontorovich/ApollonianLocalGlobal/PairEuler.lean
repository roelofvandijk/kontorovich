module

public import Kontorovich.ApollonianLocalGlobal.OrbitCRT

/-! BK §6. The orbit average for a fixed pair is multiplicative at
coprime moduli, even for an imprimitive pair. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators

/-- The summand of the pair singular series at denominator `d`. -/
def pairTerm (s : Seed) (σ : Equiv.Perm (Fin 4)) (xy : ℕ × ℕ) (n d : ℕ) : ℝ :=
  if h : d = 0 then 0 else
    letI : NeZero d := ⟨h⟩
    (∑ v ∈ localOrbit s σ d,
      localRamanujan d n (linearValue (2 * (xy.1 : ZMod d)) xy.2 v)) /
        (localOrbit s σ d).card

theorem pairSeries_eq_sum (s : Seed) (W : Window) (xy : ℕ × ℕ) (n : ℕ) :
    pairSeries s W xy n = ∑ d ∈ Finset.Ico 1 W.Q, pairTerm s W.labels xy n d := by
  rw [Finset.sum_Ico_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_comm 1 i, pairTerm, dite_eq_right (Nat.succ_ne_zero i)]

theorem pairTerm_one (s : Seed) (σ : Equiv.Perm (Fin 4)) (xy : ℕ × ℕ) (n : ℕ) :
    pairTerm s σ xy n 1 = 1 := by
  let O := localOrbit s σ 1
  have hpos : 0 < O.card := by
    classical
    apply Finset.card_pos.mpr
    refine ⟨fun i => (s.bend (σ i) : ZMod 1), ?_⟩
    simp only [O, localOrbit, evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨[], by simp, rfl⟩
  have hv (z : ZMod 1) : localRamanujan 1 n z = 1 := by
    simp [localRamanujan, Finset.range_one]
  rw [pairTerm, dite_eq_right one_ne_zero]
  change (∑ v ∈ O, localRamanujan 1 n _) / O.card = 1
  simp only [hv, Finset.sum_const, nsmul_eq_mul, mul_one]
  exact div_self (by exact_mod_cast hpos.ne')

theorem pairTerm_mul (s : Seed) (σ : Equiv.Perm (Fin 4)) (xy : ℕ × ℕ)
    (n a b : ℕ) (h : a.Coprime b) :
    pairTerm s σ xy n (a*b) = pairTerm s σ xy n a * pairTerm s σ xy n b := by
  classical
  by_cases ha : a = 0
  · simp [ha, pairTerm]
  by_cases hb : b = 0
  · simp [hb, pairTerm]
  let _ : NeZero a := ⟨ha⟩
  let _ : NeZero b := ⟨hb⟩
  let e := ZMod.chineseRemainder h
  let F (v : Fin 4 → ZMod (a*b)) := (fun i => (e (v i)).1, fun i => (e (v i)).2)
  have hc : (localOrbit s σ (a*b)).image F = (localOrbit s σ a) ×ˢ (localOrbit s σ b) :=
    localOrbit_crt s σ h
  have hi : Function.Injective F := by
    intro x y he
    funext i
    exact e.injective (Prod.ext (congrFun (congrArg Prod.fst he) i)
      (congrFun (congrArg Prod.snd he) i))
  have card : (localOrbit s σ (a*b)).card =
      (localOrbit s σ a).card * (localOrbit s σ b).card := by
    rw [← Finset.card_product, ← hc]
    exact (Finset.card_image_of_injective _ hi).symm
  let G (x : (Fin 4 → ZMod a) × (Fin 4 → ZMod b)) :=
    localRamanujan a n (linearValue (2 * (xy.1 : ZMod a)) xy.2 x.1) *
      localRamanujan b n (linearValue (2 * (xy.1 : ZMod b)) xy.2 x.2)
  have he (v : Fin 4 → ZMod (a*b)) :
      e (linearValue (2 * (xy.1 : ZMod (a*b))) xy.2 v) =
        (linearValue (2 * (xy.1 : ZMod a)) xy.2 (F v).1,
          linearValue (2 * (xy.1 : ZMod b)) xy.2 (F v).2) := by
    have h2 : e (2 : ZMod (a*b)) = 2 := map_natCast e 2
    apply Prod.ext <;> simp [linearValue, F, h2]
  have sm : (∑ v ∈ localOrbit s σ (a*b),
      localRamanujan (a*b) n (linearValue (2 * (xy.1 : ZMod (a*b))) xy.2 v)) =
      (∑ v ∈ localOrbit s σ a, localRamanujan a n (linearValue (2 * (xy.1 : ZMod a)) xy.2 v)) *
      (∑ v ∈ localOrbit s σ b, localRamanujan b n (linearValue (2 * (xy.1 : ZMod b)) xy.2 v)) := by
    calc
      _ = ∑ x ∈ (localOrbit s σ (a*b)).image F, G x := by
        rw [Finset.sum_image hi.injOn]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [localRamanujan_crt h]
        change localRamanujan a n (e _).1 * localRamanujan b n (e _).2 = G (F v)
        rw [he]
      _ = _ := by
        rw [hc, Finset.sum_product]
        simp only [G, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
  simp only [pairTerm, dite_eq_right (NeZero.ne (a*b)), dite_eq_right ha,
    dite_eq_right hb, sm, card, Nat.cast_mul, div_mul_div_comm]

/-- On the full primitive cone the orbit average of every shifted form,
including an imprimitive pair, is the coordinate orbit average. -/
theorem pairTerm_eq_orbitTerm_of_primitiveCone (s : Seed) (σ : Equiv.Perm (Fin 4))
    (xy : ℕ × ℕ) (n d : ℕ) [NeZero d]
    (hcone : localOrbit s σ d = primitiveCone (ZMod d)) :
    pairTerm s σ xy n d = orbitTerm s σ n d := by
  rw [pairTerm, orbitTerm, dite_eq_right (NeZero.ne d), dite_eq_right (NeZero.ne d)]
  congr 1
  let φ := localRamanujan d n
  have hcoord := sum_evenRingOrbit_primitive (fun i => (s.bend (σ i) : ZMod d)) φ 0 1 (by
    exact ⟨0, 1, by norm_num⟩)
  simp only [Int.cast_zero, Int.cast_one, mul_zero] at hcoord
  change (∑ v ∈ localOrbit s σ d, φ (linearValue 0 1 v)) =
    ∑ v ∈ localOrbit s σ d, φ (v 3) at hcoord
  change (∑ v ∈ localOrbit s σ d, φ (linearValue (2 * (xy.1 : ZMod d)) xy.2 v)) =
    ∑ v ∈ localOrbit s σ d, φ (v 3)
  rw [← hcoord, hcone]
  exact (sum_primitiveCone (2 * (xy.1 : ZMod d)) (xy.2 : ZMod d) φ).trans
    (sum_primitiveCone (0 : ZMod d) 1 φ).symm

end Kontorovich.ApollonianLocalGlobal
