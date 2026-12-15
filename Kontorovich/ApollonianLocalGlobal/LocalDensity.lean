module

public import Kontorovich.ApollonianLocalGlobal.PrimitiveAverage
public import Kontorovich.ApollonianLocalGlobal.LabelTransfer
public import Mathlib.Data.ZMod.Basic

/-! Primitive-pair slice counts and their positivity at an admissible label. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem reflect_relabel (v : Quad) (σ : Equiv.Perm (Fin 4)) (i : Fin 4) :
    reflect (σ.symm i) (v ∘ σ) = reflect i v ∘ σ := by
  have ht : total (v ∘ σ) = total v := by
    simpa only [Fin.sum_univ_four, total, Function.comp_apply] using Equiv.sum_comp σ v
  funext j
  have hj : j = σ.symm i ↔ σ j = i := by
    constructor
    · intro h
      rw [h, Equiv.apply_symm_apply]
    · intro h
      exact σ.injective (by simpa only [Equiv.apply_symm_apply] using h)
  simp only [reflect, Function.comp_apply, ht, hj, Equiv.apply_symm_apply]

/-- Relabelling a configuration relabels each reflection in its word. -/
theorem orbit_relabel (v : Quad) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4)) :
    orbit (v ∘ σ) (w.map σ.symm) = orbit v w ∘ σ := by
  induction w generalizing v with
  | nil => rfl
  | cons i w ih =>
    change orbit (reflect (σ.symm i) (v ∘ σ)) (w.map σ.symm) =
      orbit (reflect i v) w ∘ σ
    rw [reflect_relabel, ih]

/-- Admissibility at label j gives a nonempty coordinate slice at every
positive modulus after relabelling that moves j to coordinate 3. -/
theorem label_coordinate_slice_pos (s : Seed) (σ : Equiv.Perm (Fin 4)) {j : Fin 4}
    (hj : σ 3 = j) (q : ℕ) [NeZero q] {n : ℕ} (hn : n ∈ admissible (labelBends s j)) :
    let v : Fin 4 → ZMod q := fun i => (s.bend (σ i) : ZMod q)
    0 < ((evenRingOrbit v).filter fun u => u 3 = (n : ZMod q)).card := by
  classical
  intro v
  obtain ⟨b, ⟨w, hw, rfl⟩, hmod⟩ := hn q (Nat.pos_of_ne_zero (NeZero.ne q))
  let u := ringOrbit v (w.map σ.symm)
  have hu : u ∈ evenRingOrbit v := by
    simp only [evenRingOrbit, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨w.map σ.symm, by simpa only [List.length_map] using hw, rfl⟩
  have hz : u 3 = (n : ZMod q) := by
    have hr : u = fun i => (orbit s.bend w (σ i) : ZMod q) := by
      change ringOrbit (fun i => ((s.bend ∘ σ) i : ZMod q)) (w.map σ.symm) = _
      rw [ringOrbit_intCast, orbit_relabel]
      rfl
    rw [hr]
    change (orbit s.bend w (σ 3) : ZMod q) = _
    rw [hj, ← Int.cast_natCast]
    exact (ZMod.intCast_eq_intCast_iff _ _ q).mpr hmod
  exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨hu, hz⟩⟩

/-- BK (6.6). For every primitive pair, the shifted-value slice has the
same positive cardinality as the coordinate slice at the admissible label. -/
private theorem shifted_slice_card_eq_pos (s : Seed) (σ : Equiv.Perm (Fin 4)) {j : Fin 4}
    (hj : σ 3 = j) (q : ℕ) [NeZero q] {n : ℕ} (hn : n ∈ admissible (labelBends s j))
    (x y : ℤ) (hxy : IsCoprime (2*x) y) :
    let v : Fin 4 → ZMod q := fun i => (s.bend (σ i) : ZMod q)
    let shiftedSlice := (evenRingOrbit v).filter fun u =>
      linearValue (2 * (x : ZMod q)) (y : ZMod q) u = (n : ZMod q)
    let coordinateSlice := (evenRingOrbit v).filter fun u => u 3 = (n : ZMod q)
    shiftedSlice.card = coordinateSlice.card ∧ 0 < shiftedSlice.card := by
  intro v shiftedSlice coordinateSlice
  have heq : shiftedSlice.card = coordinateSlice.card := by
    simpa only [shiftedSlice, coordinateSlice, Finset.card_eq_sum_ones,
      Finset.sum_filter] using
      sum_evenRingOrbit_primitive v (fun z => if z = (n : ZMod q) then (1 : ℕ) else 0) x y hxy
  refine ⟨heq, ?_⟩
  rw [heq]
  exact label_coordinate_slice_pos s σ hj q hn

end Kontorovich.ApollonianLocalGlobal
