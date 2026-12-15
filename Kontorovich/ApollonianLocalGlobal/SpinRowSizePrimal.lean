module

public import Kontorovich.ApollonianLocalGlobal.PrimeAction
import Mathlib.Tactic.LinearCombination

/-! BK Lemma 5.2. The even orbit of a vector with one coordinate 1 and
the others −1 has cubic size. Count successive fibres of the shear action. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

private theorem spinRow_quadratic_image {K : Type*} [Field K] [DecidableEq K] (S : Finset K)
    (A B C : K) (hA : A ≠ 0) :
    S.card ≤ 2 * (S.image (fun t => A*t^2+B*t+C)).card := by
  let f (t : K) := A*t^2+B*t+C
  have hf (y : K) (hy : y ∈ S.image f) : (S.filter (fun t => f t = y)).card ≤ 2 := by
    obtain ⟨x, _, rfl⟩ := mem_image.mp hy
    refine (card_le_card (t := {x, -B/A-x}) ?_).trans card_le_two
    intro z hz
    have he := (mem_filter.mp hz).2
    have hprod : (z-x) * (A*(z+x)+B) = 0 := by
      dsimp [f] at he
      linear_combination he
    rw [mem_insert, mem_singleton]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl (sub_eq_zero.mp h)
    · right
      apply mul_left_cancel₀ hA
      have hh : A*(-B/A) = -B := by
        rw [mul_comm, div_mul_cancel₀ _ hA]
      rw [mul_sub, hh]
      linear_combination h
  change S.card ≤ 2 * (S.image f).card
  calc
    S.card = ∑ y ∈ S.image f, (S.filter (fun t => f t = y)).card := card_eq_sum_card_image f S
    _ ≤ ∑ _y ∈ S.image f, 2 := sum_le_sum hf
    _ = _ := by simp [Nat.mul_comm]

private theorem spinRow_prime_fibre_size {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p)
    (x v : Fin 4 → ZMod p) (hv : v ∈ evenRingOrbit x) (hA : primeFormA v ≠ 0) :
    p^2 ≤ 4 * ((evenRingOrbit x).filter (fun w => w 0 = v 0)).card := by
  let F (t : ZMod p) := primeFormA v*t^2 + (2*primeFormB v)*t + primeFormC v
  let H := univ.image F
  let D := H.erase 0
  let S := (evenRingOrbit x).filter (fun w => w 0 = v 0)
  have hH : p ≤ 2 * H.card := by
    simpa [H, F, ZMod.card] using
      spinRow_quadratic_image (univ : Finset (ZMod p)) (primeFormA v) (2*primeFormB v) (primeFormC v) hA
  have hHD : H.card ≤ D.card + 1 := by
    by_cases hz : 0 ∈ H
    · dsimp [D]
      rw [card_erase_of_mem hz]
      have hpos := card_pos.mpr ⟨0, hz⟩
      omega
    · simp [D, erase_eq_of_notMem hz]
  have hD : p ≤ 4 * D.card := by omega
  let data (w : Fin 4 → ZMod p) := (primeFormC w, primeFormB w)
  have hsub : D ×ˢ (univ : Finset (ZMod p)) ⊆ S.image data := by
    intro z hz
    obtain ⟨c, b⟩ := z
    obtain ⟨hc, _⟩ := mem_product.mp hz
    obtain ⟨hc₀, hc⟩ := mem_erase.mp hc
    obtain ⟨t, _, ht⟩ := mem_image.mp hc
    obtain ⟨w, hw, hw₀, _, _, hwC⟩ := prime_evenOrbit_shearC p (by omega) v t
    change F t = c at ht
    have hc' : primeFormC w = c := by
      rw [hwC, ← ht]
      unfold F
      ring
    obtain ⟨y, hy, hy₀, _, hyB, hyC⟩ :=
      prime_evenOrbit_shearA p (by omega) w ((b-primeFormB w)/c)
    refine mem_image.mpr ⟨y, mem_filter.mpr ⟨evenRingOrbit_trans hv (evenRingOrbit_trans hw hy),
      hy₀.trans hw₀⟩, ?_⟩
    change (primeFormC y, primeFormB y) = (c, b)
    rw [hyC, hyB, hc', mul_comm c, div_mul_cancel₀ _ hc₀, add_sub_cancel]
  have hcard := (card_le_card hsub).trans card_image_le
  rw [card_product, card_univ, ZMod.card] at hcard
  change p^2 ≤ 4 * S.card
  calc
    p^2 = p*p := pow_two p
    _ ≤ (4*D.card)*p := Nat.mul_le_mul_right _ hD
    _ = 4*(D.card*p) := Nat.mul_assoc _ _ _
    _ ≤ _ := Nat.mul_le_mul_left _ hcard

private theorem spinRow_primal_slice {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (t : ZMod p) (ht : t ≠ 0) :
    ∃ v ∈ evenRingOrbit (![1,-1,-1,-1] : Fin 4 → ZMod p),
      v 0 = 1 - 2*t^2 ∧ primeFormA v ≠ 0 := by
  let x : Fin 4 → ZMod p := ![1,-1,-1,-1]
  let e : Equiv.Perm (Fin 4) := Equiv.swap 0 1
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  obtain ⟨w, hw, hw₀, ha, _, _⟩ :=
    prime_evenOrbit_shearA p (by omega) (x ∘ e) t
  have h₀ : w 0 = -1 := by simpa [x, e, Function.comp_apply] using hw₀
  have he₂ : e 2 = 2 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have he₃ : e 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have h₁ : primeFormA w = -2*t^2 := by
    simp only [primeFormA, primeFormB, primeFormC, Function.comp_apply, he₂, he₃] at ha
    norm_num [x, e] at ha
    · simp; assumption
  let v := w ∘ e
  have hv : v ∈ evenRingOrbit x := by
    apply orbit_perm x v e
    have he : v ∘ e = w := by
      funext i
      change w (Equiv.swap 0 1 (Equiv.swap 0 1 i)) = w i
      rw [Equiv.swap_apply_self]
    rwa [he]
  have hv₀ : v 0 = w 1 := by simp [v, e]
  have hv₁ : v 1 = w 0 := by simp [v, e]
  have ha' : v 0 = 1 - 2*t^2 := by
    rw [hv₀]
    rw [primeFormA, h₀] at h₁
    linear_combination h₁
  refine ⟨v, hv, ha', ?_⟩
  rw [primeFormA, ha', hv₁, h₀, show 1 - 2*t^2 + -1 = -(2*t^2) by ring]
  exact neg_ne_zero.mpr (mul_ne_zero h₂ (pow_ne_zero _ ht))

theorem spinRow_primal_card_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    p^3 ≤ 16 * (evenRingOrbit (![1,-1,-1,-1] : Fin 4 → ZMod p)).card := by
  let x : Fin 4 → ZMod p := ![1,-1,-1,-1]
  let S := evenRingOrbit x
  let T := (univ.erase (0 : ZMod p)).image (fun t => 1-2*t^2)
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hle := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 p).mp h)
    omega
  have hT : p ≤ 4 * T.card := by
    have hh := spinRow_quadratic_image (univ.erase (0 : ZMod p)) (-2) 0 1 (neg_ne_zero.mpr h₂)
    have hfun : (fun t : ZMod p => -2*t^2+0*t+1) = fun t => 1-2*t^2 := by
      funext t
      ring
    rw [hfun, card_erase_of_mem (mem_univ _), card_univ, ZMod.card] at hh
    change p ≤ 4 * ((univ.erase (0 : ZMod p)).image (fun t => 1-2*t^2)).card
    omega
  have hf (a : ZMod p) (ha : a ∈ T) : p^2 ≤ 4*(S.filter (fun v => v 0 = a)).card := by
    obtain ⟨t, ht, rfl⟩ := mem_image.mp ha
    obtain ⟨v, hv, he, hA⟩ := spinRow_primal_slice hp t (mem_erase.mp ht).1
    rw [← he]
    exact spinRow_prime_fibre_size hp x v hv hA
  have hs : (∑ a ∈ T, (S.filter (fun v => v 0 = a)).card) ≤ S.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    exact card_filter_le _ _
  have htotal : T.card * p^2 ≤ 4 * S.card := by
    calc
      _ = ∑ _a ∈ T, p^2 := by simp
      _ ≤ ∑ a ∈ T, 4*(S.filter (fun v => v 0 = a)).card := sum_le_sum hf
      _ = 4*(∑ a ∈ T, (S.filter (fun v => v 0 = a)).card) := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hs
  change p^3 ≤ 16 * S.card
  calc
    p^3 = p*p^2 := by ring
    _ ≤ (4*T.card)*p^2 := Nat.mul_le_mul_right _ hT
    _ = 4*(T.card*p^2) := Nat.mul_assoc _ _ _
    _ ≤ 4*(4*S.card) := Nat.mul_le_mul_left _ htotal
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
