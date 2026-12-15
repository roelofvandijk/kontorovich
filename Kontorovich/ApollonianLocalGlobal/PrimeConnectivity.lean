module

public import Kontorovich.ApollonianLocalGlobal.PrimitiveAverage
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Connecting the nonzero Descartes cone from connectivity on its
nonzero coordinate slices. -/

public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators

theorem evenRingOrbit_trans {R : Type*} [CommRing R] [Fintype R]
    {x y z : Fin 4 → R} (hy : y ∈ evenRingOrbit x) (hz : z ∈ evenRingOrbit y) :
    z ∈ evenRingOrbit x := by
  classical
  simp only [evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and] at hy hz ⊢
  obtain ⟨u, hu, rfl⟩ := hy
  obtain ⟨v, hv, rfl⟩ := hz
  exact ⟨u ++ v, by simpa only [List.length_append] using hu.add hv, List.foldl_append⟩

/-- Two prescribed entries with nonzero sum extend to a cone vector in
characteristic different from two. The other entries can be equal. -/
private theorem cone_two_coordinates {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {i j : Fin 4} (hij : i ≠ j) (a b : K) (hab : a+b ≠ 0) :
    ∃ z : Fin 4 → K, coneForm z = 0 ∧ z i = a ∧ z j = b := by
  let e := Equiv.swap i 0
  have hi : e i = 0 := Equiv.swap_apply_left i 0
  have hj : e j ≠ 0 := fun h => hij (e.injective (hi.trans h.symm))
  let σ := e.trans (Equiv.swap (e j) 1)
  have hσi : σ i = 0 := by
    change Equiv.swap (e j) 1 (e i) = 0
    rw [hi, Equiv.swap_apply_of_ne_of_ne hj.symm (by decide : (0 : Fin 4) ≠ 1)]
  have hσj : σ j = 1 := Equiv.swap_apply_left (e j) 1
  let d := (a-b)^2 / (4*(a+b))
  let v : Fin 4 → K := ![a,b,d,d]
  have hcone : coneForm v = 0 := by
    change 2 * (a^2 + b^2 + d^2 + d^2) - (a+b+d+d)^2 = 0
    have h4 : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2*2 by norm_num]
      exact mul_ne_zero h2 h2
    dsimp [d]
    field_simp [h4, hab]
    ring
  let z := v ∘ σ
  have hsum : z 0 + z 1 + z 2 + z 3 = v 0 + v 1 + v 2 + v 3 := by
    convert (by simpa only [Fin.sum_univ_four] using Equiv.sum_comp σ v) using 1; ac_rfl
  have hsq : z 0^2 + z 1^2 + z 2^2 + z 3^2 = v 0^2 + v 1^2 + v 2^2 + v 3^2 := by
    convert (by simpa only [Fin.sum_univ_four] using Equiv.sum_comp σ (fun l => v l^2)) using 1; ac_rfl
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [coneForm, hsum, hsq]
    exact hcone
  · change v (σ i) = a
    rw [hσi]
    rfl
  · change v (σ j) = b
    rw [hσj]
    rfl

/-- Given even-word connectivity inside each nonzero coordinate slice,
the whole nonzero prime-field cone forms one even-word orbit. -/
theorem prime_evenRingOrbit_of_coordinate_connectivity {p : ℕ} [NeZero p] (hp : p.Prime) (h5 : 5 ≤ p)
    (hsame : ∀ (v w : Fin 4 → ZMod p) (i : Fin 4),
      coneForm v = 0 → coneForm w = 0 → v i ≠ 0 → v i = w i → w ∈ evenRingOrbit v)
    {x y : Fin 4 → ZMod p} (hx : coneForm x = 0) (hy : coneForm y = 0)
    (hx₀ : x ≠ 0) (hy₀ : y ≠ 0) : y ∈ evenRingOrbit x := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    apply hx₀
    exact funext h
  obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
    by_contra! h
    apply hy₀
    exact funext h
  have hsize : ({i,j} : Finset (Fin 4)).card < (Finset.univ : Finset (Fin 4)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt Finset.card_le_two (by decide)
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hsize
  have hk' : k ≠ i ∧ k ≠ j := by simpa using hk
  let S : Finset (ZMod p) := {0, -(x i), -(y j)}
  have hcard : S.card ≤ 3 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right Finset.card_le_two 1)
  have hS : S.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨c, _, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card hS
  have hc' : c ≠ 0 ∧ c ≠ -(x i) ∧ c ≠ -(y j) := by simpa [S] using hc
  have hxc : x i + c ≠ 0 := by
    intro h
    exact hc'.2.1 (eq_neg_of_add_eq_zero_right h)
  have hcy : c + y j ≠ 0 := by
    intro h
    exact hc'.2.2 (eq_neg_of_add_eq_zero_left h)
  obtain ⟨v, hv, hvi, hvk⟩ := cone_two_coordinates h2 hk'.1.symm (x i) c hxc
  obtain ⟨w, hw, hwk, hwj⟩ := cone_two_coordinates h2 hk'.2 c (y j) hcy
  refine evenRingOrbit_trans (hsame x v i hx hv hi hvi.symm) ?_
  refine evenRingOrbit_trans (hsame v w k hv hw (hvk ▸ hc'.1) (hvk.trans hwk.symm)) ?_
  exact hsame w y j hw hy (hwj ▸ hj) hwj

end Kontorovich.ApollonianLocalGlobal
