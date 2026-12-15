module

public import Kontorovich.ApollonianLocalGlobal.SpinCapInterval
import Kontorovich.ApollonianLocalGlobal.SpinBandCount
import Kontorovich.ApollonianLocalGlobal.SpinCapNet
import Mathlib.Data.Fintype.EquivFin
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped BigOperators

private theorem bisectorVariableCap_multiplicity (S : Finset BisectorSphere) (y : BisectorSphere)
    (ρ : BisectorSphere → ℝ) {r : ℝ} (hr : 0 < r) (hρ : ∀ x, ρ x ≤ 2 * r)
    (hsep : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → r / 2 ≤ dist x z) :
    ((S.filter fun x => dist y x < ρ x).card : ℝ) ≤ 729 := by
  classical
  let T := S.filter fun x => dist y x < ρ x
  let B (x : BisectorSphere) := Metric.ball (x : EuclideanSpace ℝ (Fin 3)) (r / 4)
  have hdisj : Set.PairwiseDisjoint (↑T : Set BisectorSphere) B := by
    intro x hx z hz hxz
    apply Metric.ball_disjoint_ball
    change r / 4 + r / 4 ≤ dist x z
    rw [show r / 4 + r / 4 = r / 2 by ring]
    exact hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hxz
  have hsub : (⋃ x ∈ T, B x) ⊆ Metric.ball (y : EuclideanSpace ℝ (Fin 3)) (9 * (r / 4)) := by
    intro w hw
    simp only [Set.mem_iUnion] at hw
    obtain ⟨x, hx, hw⟩ := hw
    have hxy := (Finset.mem_filter.mp hx).2
    rw [dist_comm] at hxy
    change dist (x : EuclideanSpace ℝ (Fin 3)) y < ρ x at hxy
    have hxy' := hxy.trans_le (hρ x)
    change dist w (x : EuclideanSpace ℝ (Fin 3)) < r / 4 at hw
    change dist w (y : EuclideanSpace ℝ (Fin 3)) < 9 * (r / 4)
    have htri := dist_triangle w (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))
    linarith
  have hsum : (∑ x ∈ T, volume.real (B x)) ≤
      volume.real (Metric.ball (y : EuclideanSpace ℝ (Fin 3)) (9 * (r / 4))) := by
    rw [← measureReal_biUnion_finset (μ := volume) hdisj
      (fun _ _ => Metric.isOpen_ball.measurableSet) (fun _ _ => measure_ball_ne_top)]
    exact measureReal_mono hsub measure_ball_ne_top
  have hp : 0 < (r / 4) ^ 3 * (Real.pi * 4 / 3) := by positivity
  simp only [B, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 4),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 9 * (r / 4)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3),
    Finset.sum_const, nsmul_eq_mul] at hsum
  rw [show (9 * (r / 4)) ^ 3 * (Real.pi * 4 / 3) =
    729 * ((r / 4) ^ 3 * (Real.pi * 4 / 3)) by ring] at hsum
  exact le_of_mul_le_mul_right hsum hp

private theorem bisectorVariableCap_sum_measure_le (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (S : Finset BisectorSphere) (ρ : BisectorSphere → ℝ)
    {r : ℝ} (hr : 0 < r) (hρ : ∀ x, ρ x ≤ 2 * r)
    (hsep : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → r / 2 ≤ dist x z) :
    (∑ x ∈ S, (ν (bisectorCap x (ρ x))).toReal) ≤ 729 := by
  classical
  let f (x : BisectorSphere) : BisectorSphere → ℝ := (bisectorCap x (ρ x)).indicator 1
  have hm (x : BisectorSphere) : MeasurableSet (bisectorCap x (ρ x)) :=
    Metric.isOpen_ball.measurableSet
  have hi (x : BisectorSphere) : Integrable (f x) ν :=
    (integrable_const (1 : ℝ)).indicator (hm x)
  calc
    (∑ x ∈ S, (ν (bisectorCap x (ρ x))).toReal) = ∫ y, ∑ x ∈ S, f x y ∂ν := by
      rw [integral_finsetSum S (fun x _ => hi x)]
      exact Finset.sum_congr rfl fun x _ => (integral_indicator_one (hm x)).symm
    _ ≤ ∫ _ : BisectorSphere, (729 : ℝ) ∂ν := by
      apply integral_mono (integrable_finsetSum S (fun x _ => hi x)) (integrable_const _)
      intro y
      calc
        (∑ x ∈ S, f x y) = ((S.filter fun x => dist y x < ρ x).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro x hx
          by_cases h : dist y x < ρ x <;> simp [f, bisectorCap, h]
        _ ≤ 729 := bisectorVariableCap_multiplicity S y ρ hr hρ hsep
    _ = 729 := by simp

/-- Enlarging the radius at each centre of the product net preserves the cover.
When each enlarged radius is at most twice the net scale, the total angular
mass is bounded by the square of the packing constant for the enlarged caps. -/
theorem exists_spin_variable_net (A : BisectorCartan) (ν : Measure BisectorSphere)
    [IsProbabilityMeasure ν] (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1)
    (ρ : BisectorSphere → ℝ) (hρ : ∀ x, r ≤ ρ x ∧ ρ x ≤ 2 * r) :
    ∃ S : Finset ℕ, ∃ V : ℕ → InnerCell ℕ,
      (∀ g : BisectorSL2, ∃ i ∈ S, (V i).directions A g) ∧
      (∀ i ∈ S, (V i).r = ρ (V i).left ∧ (V i).u = ρ (V i).right) ∧
      (∑ i ∈ S, (V i).angular ν) ≤ (729 : ℝ) ^ 2 ∧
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
    ⟨i, (center i).1, (center i).2, ρ (center i).1, ρ (center i).2, 0, 0⟩
  let m (x : BisectorSphere) := (ν (bisectorCap x (ρ x))).toReal
  have hm := bisectorVariableCap_sum_measure_le ν N ρ hr (fun x => (hρ x).2) hsep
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
      (show A.left g ∈ bisectorCap x (ρ x) ∧ sphereNeg (A.right g) ∈ bisectorCap y (ρ y) ∧
        A.twist g ∈ bisectorArc bisectorFullArc from ⟨hgx.trans_le (hρ x).1, hgy.trans_le (hρ y).1, ht⟩)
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
      _ ≤ (729 : ℝ) ^ 2 := by
        rw [pow_two, pow_two]
        exact mul_le_mul hm hm hm₀ (by norm_num)
  · simp only [Finset.card_range, P, Finset.card_product, Nat.cast_mul, pow_two]
    exact mul_le_mul hcard hcard (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hcard)

end Kontorovich.ApollonianLocalGlobal
