module

public import Kontorovich.ApollonianLocalGlobal.SingularSeries
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp

public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem ringOrbit_append {R : Type*} [CommRing R] (v : Fin 4 → R)
    (u w : List (Fin 4)) : ringOrbit v (u ++ w) = ringOrbit (ringOrbit v u) w :=
  List.foldl_append

private theorem ringOrbit_reverse {R : Type*} [CommRing R] (v : Fin 4 → R)
    (w : List (Fin 4)) : ringOrbit (ringOrbit v w) w.reverse = v := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    rw [List.reverse_cons, ringOrbit_append]
    change ringReflect i (ringOrbit (ringOrbit (ringReflect i v) w) w.reverse) = v
    rw [ih, ringReflect_twice]

private theorem ringHom_ringOrbit {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (v : Fin 4 → R) (w : List (Fin 4)) :
    (fun i => φ (ringOrbit v w i)) = ringOrbit (fun i => φ (v i)) w := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    change (fun j => φ (ringOrbit (ringReflect i v) w j)) =
      ringOrbit (ringReflect i (fun j => φ (v j))) w
    rw [ih]
    congr 1
    funext j
    have h2 : φ (2 : R) = 2 := map_natCast φ 2
    have h3 : φ (3 : R) = 3 := map_natCast φ 3
    by_cases hj : j = i <;> simp [ringReflect, hj, h2, h3]

private theorem mem_evenRingOrbit_iff {R : Type*} [CommRing R] [Fintype R]
    (v u : Fin 4 → R) :
    u ∈ evenRingOrbit v ↔ ∃ w : List (Fin 4), Even w.length ∧ ringOrbit v w = u := by
  classical
  simp only [evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem average_evenRingOrbit_ringHom {R S : Type*} [CommRing R] [CommRing S]
    [Fintype R] [Fintype S] (φ : R →+* S) (v : Fin 4 → R) (f : (Fin 4 → S) → ℝ) :
    (∑ z ∈ evenRingOrbit v, f (fun i => φ (z i))) / (evenRingOrbit v).card =
      (∑ u ∈ evenRingOrbit (fun i => φ (v i)), f u) /
        (evenRingOrbit (fun i => φ (v i))).card := by
  classical
  let P : (Fin 4 → R) → (Fin 4 → S) := fun z i => φ (z i)
  let X := evenRingOrbit v
  let Y := evenRingOrbit (P v)
  change (∑ z ∈ X, f (P z)) / X.card = (∑ u ∈ Y, f u) / Y.card
  have hP (z : Fin 4 → R) (w : List (Fin 4)) :
      P (ringOrbit z w) = ringOrbit (P z) w := ringHom_ringOrbit φ z w
  have hmap (z) (hz : z ∈ X) : P z ∈ Y := by
    obtain ⟨w, hw, rfl⟩ := (mem_evenRingOrbit_iff v z).mp hz
    exact (mem_evenRingOrbit_iff _ _).mpr ⟨w, hw, (hP v w).symm⟩
  have hact (w : List (Fin 4)) (hw : Even w.length) (z) (hz : z ∈ X) :
      ringOrbit z w ∈ X := by
    obtain ⟨u, hu, rfl⟩ := (mem_evenRingOrbit_iff v z).mp hz
    exact (mem_evenRingOrbit_iff _ _).mpr
      ⟨u ++ w, by simpa only [List.length_append] using hu.add hw, ringOrbit_append v u w⟩
  let fibre : (Fin 4 → S) → Finset (Fin 4 → R) := fun u => X.filter fun z => P z = u
  let c := (fibre (P v)).card
  have hc (u) (hu : u ∈ Y) : (fibre u).card = c := by
    obtain ⟨w, hw, hwu⟩ := (mem_evenRingOrbit_iff _ _).mp hu
    have hback : ringOrbit u w.reverse = P v := by rw [← hwu, ringOrbit_reverse]
    have hrev : Even w.reverse.length := by simpa only [List.length_reverse] using hw
    symm
    refine Finset.card_bij' (fun z _ => ringOrbit z w) (fun z _ => ringOrbit z w.reverse)
      ?_ ?_ (fun z _ => ringOrbit_reverse z w) (fun z _ => ?_)
    · intro z hz
      obtain ⟨hzX, hzP⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hact w hw z hzX, ?_⟩
      rw [hP, hzP, hwu]
    · intro z hz
      obtain ⟨hzX, hzP⟩ := Finset.mem_filter.mp hz
      refine Finset.mem_filter.mpr ⟨hact w.reverse hrev z hzX, ?_⟩
      rw [hP, hzP, hback]
    · simpa only [List.reverse_reverse] using ringOrbit_reverse z w.reverse
  have hX : X.card = Y.card * c := by
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    exact Finset.sum_const_nat hc
  have hnum : (∑ z ∈ X, f (P z)) = (c : ℝ) * ∑ u ∈ Y, f u := by
    rw [← Finset.sum_fiberwise_of_maps_to' hmap f, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u hu
    rw [Finset.sum_const, nsmul_eq_mul]
    change ((fibre u).card : ℝ) * f u = (c : ℝ) * f u
    rw [hc u hu]
  have hv : v ∈ X := (mem_evenRingOrbit_iff _ _).mpr ⟨[], by simp, rfl⟩
  have hy : (Y.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr ⟨P v, hmap v hv⟩).ne'
  have hc₀ : (c : ℝ) ≠ 0 := by
    have hpos : 0 < c := Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨hv, rfl⟩⟩
    exact_mod_cast hpos.ne'
  rw [hnum, hX, Nat.cast_mul]
  field_simp [hy, hc₀]

/-- Reduction between divisible positive moduli preserves the normalized
average of any test on the even-word orbit at the smaller modulus. -/
theorem orbit_average_project (s : Seed) (σ : Equiv.Perm (Fin 4)) (Q q : ℕ)
    [NeZero Q] [NeZero q] (h : q ∣ Q) (f : (Fin 4 → ZMod q) → ℝ) :
    (∑ v ∈ localOrbit s σ Q, f (fun i => ZMod.castHom h (ZMod q) (v i))) /
        (localOrbit s σ Q).card =
      (∑ v ∈ localOrbit s σ q, f v) / (localOrbit s σ q).card := by
  let φ := ZMod.castHom h (ZMod q)
  have hseed : (fun i => φ (s.bend (σ i) : ZMod Q)) =
      (fun i => (s.bend (σ i) : ZMod q)) := funext fun _ => map_intCast φ _
  have havg := average_evenRingOrbit_ringHom φ (fun i => (s.bend (σ i) : ZMod Q)) f
  rw [hseed] at havg
  exact havg

end Kontorovich.ApollonianLocalGlobal
