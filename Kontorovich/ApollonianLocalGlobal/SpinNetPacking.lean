module

public import Kontorovich.ApollonianLocalGlobal.SpinCapNet
import Kontorovich.ApollonianLocalGlobal.SpinNetSelect
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped BigOperators

/-- Separated centers within distance four times the net scale pack disjoint
ambient balls of quarter scale into an ambient ball of radius `17 * (r/4)`. -/
private theorem bisector_four_radius_neighborhood_card (S : Finset BisectorSphere) (y : BisectorSphere)
    {r : ℝ} (hr : 0 < r)
    (hsep : ∀ x ∈ S, ∀ z ∈ S, x ≠ z → r / 2 ≤ dist x z) :
    (S.filter fun x => dist y x ≤ 4 * r).card ≤ 4913 := by
  classical
  let T := S.filter fun x => dist y x ≤ 4 * r
  let B (x : BisectorSphere) := Metric.ball (x : EuclideanSpace ℝ (Fin 3)) (r / 4)
  have hdisj : Set.PairwiseDisjoint (T : Set BisectorSphere) B := by
    intro x hx z hz hxz
    apply Metric.ball_disjoint_ball
    change r / 4 + r / 4 ≤ dist x z
    calc
      _ = r / 2 := by ring
      _ ≤ dist x z := hsep x (Finset.mem_filter.mp hx).1 z (Finset.mem_filter.mp hz).1 hxz
  have hsub : (⋃ x ∈ T, B x) ⊆ Metric.ball (y : EuclideanSpace ℝ (Fin 3)) (17 * (r / 4)) := by
    refine Set.iUnion₂_subset fun x hx => ?_
    apply Metric.ball_subset_ball'
    have hxy := (Finset.mem_filter.mp hx).2
    rw [dist_comm] at hxy
    change dist (x : EuclideanSpace ℝ (Fin 3)) y ≤ 4 * r at hxy
    linarith
  have hsum : (∑ x ∈ T, volume.real (B x)) ≤
      volume.real (Metric.ball (y : EuclideanSpace ℝ (Fin 3)) (17 * (r / 4))) := by
    rw [← measureReal_biUnion_finset (μ := volume) hdisj
      (fun _ _ => Metric.isOpen_ball.measurableSet) (fun _ _ => measure_ball_ne_top)]
    exact measureReal_mono hsub measure_ball_ne_top
  have hp : 0 < (r / 4) ^ 3 * (Real.pi * 4 / 3) := by positivity
  simp only [B, Measure.real, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity : 0 ≤ r / 4),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 17 * (r / 4)),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3),
    Finset.sum_const, nsmul_eq_mul] at hsum
  rw [show (17 * (r / 4)) ^ 3 * (Real.pi * 4 / 3) =
    4913 * ((r / 4) ^ 3 * (Real.pi * 4 / 3)) by ring] at hsum
  have hreal : (T.card : ℝ) ≤ 4913 := le_of_mul_le_mul_right hsum hp
  exact_mod_cast hreal

/-- A disjoint packing of variable-radius caps inside the designated cap
retains a fixed fraction of the mass of its concentric half-radius cap. -/
theorem exists_spin_net_packing (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    (z : BisectorSphere) (r R : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) (hR : 10 * r ≤ R)
    (ρ : BisectorSphere → ℝ) (hρ : ∀ x, r ≤ ρ x ∧ ρ x ≤ 2 * r) :
    ∃ S : Finset BisectorSphere,
      (∀ x ∈ S, bisectorCap x (ρ x) ⊆ bisectorCap z R) ∧
      Set.PairwiseDisjoint (S : Set BisectorSphere) (fun x => bisectorCap x (ρ x)) ∧
      (ν (bisectorCap z (R / 2))).toReal / 4913 ≤
        (∑ x ∈ S, (ν (bisectorCap x (ρ x))).toReal) ∧
      (S.card : ℝ) ≤ 512 * r ^ (-3 : ℝ) := by
  classical
  obtain ⟨N, hN, hsep, hcard⟩ := exists_spin_cap_net r hr hr₁
  let T := N.filter fun x => dist x z < R / 2 + r
  let cap (x : BisectorSphere) := bisectorCap x (ρ x)
  let m (x : BisectorSphere) := (ν (cap x)).toReal
  let adj (x y : BisectorSphere) := dist x y ≤ 4 * r
  have hTN : T ⊆ N := Finset.filter_subset _ _
  have hsepT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → r / 2 ≤ dist x y :=
    fun x hx y hy => hsep x (hTN hx) y (hTN hy)
  have hrefl : ∀ i, adj i i := by
    intro x
    change dist x x ≤ 4 * r
    rw [dist_self]
    positivity
  have hsymm : ∀ ⦃i j⦄, adj i j → adj j i := by
    intro x y hxy
    change dist y x ≤ 4 * r
    rw [dist_comm]
    exact hxy
  have hdegree (x : BisectorSphere) : (T.filter (adj x)).card ≤ 4913 :=
    bisector_four_radius_neighborhood_card T x hr hsepT
  obtain ⟨S, hST, hfar, hweight⟩ := exists_weighted_separated_finset T m adj 4913
    (fun _ _ => ENNReal.toReal_nonneg) hrefl hsymm (fun x _ => hdegree x)
  have hcover : bisectorCap z (R / 2) ⊆ ⋃ x ∈ T, cap x := by
    intro u hu
    obtain ⟨x, hx, hux⟩ := hN u
    change dist u z < R / 2 at hu
    change dist u x < r at hux
    have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hx, by
      have ht := dist_triangle x u z
      rw [dist_comm x u] at ht
      linarith⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxT, hux.trans_le (hρ x).1⟩
  have hmass : (ν (bisectorCap z (R / 2))).toReal ≤ ∑ x ∈ T, m x :=
    (measureReal_mono hcover (measure_ne_top ν _)).trans
      (measureReal_biUnion_finset_le (μ := ν) T cap)
  refine ⟨S, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy
    have hxz := (Finset.mem_filter.mp (hST hx)).2
    change dist y x < ρ x at hy
    change dist y z < R
    linarith only [dist_triangle y x z, hxz, hy, (hρ x).2, hR, hr]
  · intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    have hdist : 4 * r < dist x y := lt_of_not_ge (hfar x hx y hy hxy)
    linarith only [hdist, (hρ x).2, (hρ y).2]
  · apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 4913)).2
    simpa only [Nat.cast_ofNat, mul_comm] using hmass.trans hweight
  · exact (Nat.cast_le.mpr (Finset.card_le_card (hST.trans hTN))).trans hcard

end Kontorovich.ApollonianLocalGlobal
