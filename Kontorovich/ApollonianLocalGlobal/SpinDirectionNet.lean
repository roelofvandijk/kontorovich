module

public import Kontorovich.ApollonianLocalGlobal.SpinCapInterval
import Kontorovich.ApollonianLocalGlobal.SpinCapNet
import Kontorovich.ApollonianLocalGlobal.SpinCapOverlap
import Kontorovich.ApollonianLocalGlobal.SpinBandCount
import Mathlib.Data.Fintype.EquivFin

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped BigOperators

/-- Product of two separated angular nets with a full twist interval.
The bound on the total angular mass is uniform in the net scale. -/
theorem exists_spin_direction_net (A : BisectorCartan) (ν : Measure BisectorSphere)
    [IsProbabilityMeasure ν] (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ S : Finset ℕ, ∃ V : ℕ → InnerCell ℕ,
      (∀ g : BisectorSL2, ∃ i ∈ S, (V i).directions A g) ∧
      (∀ i ∈ S, (V i).r = r ∧ (V i).u = r) ∧
      (∑ i ∈ S, (V i).angular ν) ≤ (125 : ℝ) ^ 2 ∧
      (S.card : ℝ) ≤ (512 * r ^ (-3 : ℝ)) ^ 2 := by
  classical
  obtain ⟨N, hN, hsep, hcard⟩ := exists_spin_cap_net r hr hr₁
  let P := N ×ˢ N
  let e := P.equivFin
  let center (i : ℕ) : BisectorSphere × BisectorSphere :=
    if hi : i < P.card then (e.symm ⟨i, hi⟩).val else (A.left 1, A.right 1)
  have hcenter (i : Fin P.card) : center i = (e.symm i).val := by
    simp [center, i.isLt]
  let V (i : ℕ) : InnerCell ℕ :=
    ⟨i, (center i).1, (center i).2, r, r, 0, 0⟩
  let m (x : BisectorSphere) := (ν (bisectorCap x r)).toReal
  have hm := bisectorCap_sum_measure_le ν N hr hsep
  have hm₀ : 0 ≤ ∑ x ∈ N, m x := Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  refine ⟨Finset.range P.card, V, ?_, fun _ _ => ⟨rfl, rfl⟩, ?_, ?_⟩
  · intro g
    obtain ⟨x, hx, hgx⟩ := hN (A.left g)
    obtain ⟨y, hy, hgy⟩ := hN (sphereNeg (A.right g))
    let p : P := ⟨(x, y), Finset.mem_product.mpr ⟨hx, hy⟩⟩
    refine ⟨e p, Finset.mem_range.mpr (e p).isLt, ?_⟩
    have hc : center (e p) = (x, y) := by
      rw [hcenter, Equiv.symm_apply_apply]
    have ht : A.twist g ∈ bisectorArc bisectorFullArc :=
      ⟨0, by simpa [bisectorFullArc] using A.twist_range g⟩
    simpa [InnerCell.directions, V, hc] using
      (show A.left g ∈ bisectorCap x r ∧ sphereNeg (A.right g) ∈ bisectorCap y r ∧
        A.twist g ∈ bisectorArc bisectorFullArc from ⟨hgx, hgy, ht⟩)
  · calc
      (∑ i ∈ Finset.range P.card, (V i).angular ν) = ∑ i : Fin P.card, (V i).angular ν :=
        (Fin.sum_univ_eq_sum_range (fun i => (V i).angular ν) P.card).symm
      _ = ∑ p : P, m p.val.1 * m p.val.2 := by
        apply Fintype.sum_equiv e.symm
        intro i
        simp [V, InnerCell.angular, InnerCell.arc, hcenter, m, bisectorFullArc]
      _ = ∑ p ∈ P, m p.1 * m p.2 := Finset.sum_coe_sort P (fun p => m p.1 * m p.2)
      _ = (∑ x ∈ N, m x) ^ 2 := by
        dsimp only [P]
        rw [Finset.sum_product, pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
      _ ≤ (125 : ℝ) ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_le_mul hm hm hm₀ (by norm_num)
  · simp only [Finset.card_range, P, Finset.card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul hcard hcard (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hcard)

end Kontorovich.ApollonianLocalGlobal
