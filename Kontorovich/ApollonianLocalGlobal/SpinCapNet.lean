module

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.MetricSpace.CoveringNumbers

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ENNReal NNReal Function
open MeasureTheory

private theorem spin_cap_packing_bound (S : Finset BisectorSphere) (r : ℝ)
    (hr : 0 < r) (hr₁ : r ≤ 1)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r / 2 ≤ dist x y) :
    (S.card : ℝ) ≤ 512 * r ^ (-3 : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin 3)
  borelize E
  let μ : Measure E := Measure.addHaar
  let d := r / 4
  have hd : 0 < d := by dsimp [d]; positivity
  have hnorm (x : BisectorSphere) : ‖(x.val : E)‖ = 1 :=
    by
      have hx : dist (x.val : E) 0 = 1 := x.property
      rwa [dist_zero_right] at hx
  have hdis : Set.Pairwise (S : Set BisectorSphere)
      (Disjoint on fun x : BisectorSphere => Metric.ball (x.val : E) d) := by
    intro x hx y hy hxy
    apply Metric.ball_disjoint_ball
    change d + d ≤ dist x y
    have h := hsep x hx y hy hxy
    dsimp [d]
    linarith
  have hsub : (⋃ x ∈ S, Metric.ball (x.val : E) d) ⊆ Metric.ball (0 : E) 2 := by
    refine Set.iUnion₂_subset fun x _ => ?_
    apply Metric.ball_subset_ball'
    rw [dist_zero_right, hnorm]
    dsimp [d]
    linarith
  have hfinrank : Module.finrank ℝ E = 3 := finrank_euclideanSpace_fin
  have hvol :
      (S.card : ℝ≥0∞) * ENNReal.ofReal (d ^ 3) * μ (Metric.ball 0 1) ≤
        ENNReal.ofReal (2 ^ 3) * μ (Metric.ball 0 1) := by
    calc
      _ = μ (⋃ x ∈ S, Metric.ball (x.val : E) d) := by
        rw [measure_biUnion_finset hdis fun _ _ => measurableSet_ball]
        simp only [μ.addHaar_ball_of_pos _ hd, hfinrank, Finset.sum_const,
          nsmul_eq_mul, mul_assoc]
      _ ≤ μ (Metric.ball (0 : E) 2) := measure_mono hsub
      _ = _ := by
        rw [μ.addHaar_ball_of_pos _ (by norm_num : (0 : ℝ) < 2), hfinrank]
  have hvol' := (ENNReal.mul_le_mul_iff_left
    (Metric.measure_ball_pos μ (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne).mp hvol
  have hreal : (S.card : ℝ) * d ^ 3 ≤ 2 ^ 3 := by
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hd.le 3)] using
      ENNReal.toReal_le_of_le_ofReal (by norm_num : (0 : ℝ) ≤ 2 ^ 3) hvol'
  calc
    (S.card : ℝ) ≤ 2 ^ 3 / d ^ 3 := (le_div_iff₀ (pow_pos hd 3)).2 hreal
    _ = 512 * r ^ (-3 : ℝ) := by
      rw [Real.rpow_neg hr.le, Real.rpow_ofNat]
      dsimp [d]
      field_simp
      ring

/-- A net on the spin sphere obtained from a maximal separated set, with the
cardinality bounded by packing disjoint balls in the ambient space. -/
theorem exists_spin_cap_net (r : ℝ) (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ S : Finset BisectorSphere,
      (∀ x : BisectorSphere, ∃ y ∈ S, x ∈ bisectorCap y r) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → r / 2 ≤ dist x y) ∧
      (S.card : ℝ) ≤ 512 * r ^ (-3 : ℝ) := by
  classical
  let ε : ℝ≥0 := ⟨r / 4, by positivity⟩
  let δ : ℝ≥0 := 2 * ε
  have hε : ε ≠ 0 := by
    intro h
    have hz : (ε : ℝ) = 0 := by exact_mod_cast h
    change r / 4 = 0 at hz
    linarith
  have hδ : (δ : ℝ) = r / 2 := by
    change (2 : ℝ) * (r / 4) = r / 2
    ring
  obtain ⟨N, _, hN, hcover⟩ := Metric.exists_finite_isCover_of_isCompact hε
    (isCompact_univ (X := BisectorSphere))
  have hpack : Metric.packingNumber δ (Set.univ : Set BisectorSphere) ≠ ⊤ :=
    ((Metric.packingNumber_two_mul_le_externalCoveringNumber ε Set.univ).trans
      hcover.externalCoveringNumber_le_encard).trans_lt
        (Set.encard_lt_top_iff.mpr hN) |>.ne
  let C := Metric.maximalSeparatedSet δ (Set.univ : Set BisectorSphere)
  have hC : C.Finite := Set.encard_ne_top_iff.mp
    ((Metric.encard_maximalSeparatedSet hpack).trans_ne hpack)
  let S := hC.toFinset
  have hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → r / 2 ≤ dist x y := by
    intro x hx y hy hxy
    have h := Metric.isSeparated_maximalSeparatedSet (ε := δ)
      (A := (Set.univ : Set BisectorSphere)) (hC.mem_toFinset.mp hx)
      (hC.mem_toFinset.mp hy) hxy
    change (δ : ℝ≥0∞) < edist x y at h
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_lt_ofReal_iff (dist_pos.mpr hxy), hδ] at h
    exact h.le
  refine ⟨S, ?_, hsep, spin_cap_packing_bound S r hr hr₁ hsep⟩
  intro x
  obtain ⟨y, hy, hxy⟩ := Metric.isCover_maximalSeparatedSet hpack (Set.mem_univ x)
  refine ⟨y, hC.mem_toFinset.mpr hy, ?_⟩
  change dist x y < r
  change edist x y ≤ (δ : ℝ≥0∞) at hxy
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_le_ofReal_iff δ.coe_nonneg, hδ] at hxy
  linarith

end Kontorovich.ApollonianLocalGlobal
