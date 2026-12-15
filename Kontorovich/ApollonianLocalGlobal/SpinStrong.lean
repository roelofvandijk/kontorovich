module

public import Kontorovich.ApollonianLocalGlobal.SpinTransversal
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Tactic.Linarith

/-! Strong continuity at each vector from measurability of its spin orbit. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Filter
open scoped Pointwise Topology

/-- A measurable orbit of linear isometries of a second-countable normed
space is continuous. The inverse-orbit fibers let left Haar Steinhaus
control the original orbit at the identity. -/
theorem spin_orbit_continuous {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
    (ρ : BKSpinGroup → E ≃ₗᵢ[ℂ] E)
    (hmul : ∀ g h v, ρ (g*h) v = ρ g (ρ h v)) (v : E)
    (hm : Measurable (fun g => ρ g v)) : Continuous (fun g => ρ g v) := by
  classical
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℂ))
  let _ : LocallyCompactSpace BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  let _ : SecondCountableTopology BKSpinGroup :=
    (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
  let μ : Measure BKSpinGroup := Measure.haar
  have h₁ (w : E) : ρ 1 w = w := by
    apply (ρ 1).injective
    simpa only [one_mul] using (hmul 1 1 w).symm
  have hAt : ContinuousAt (fun g => ρ g v) (1 : BKSpinGroup) := by
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨D, hDc, hD⟩ := TopologicalSpace.exists_countable_dense E
    let _ := hDc.to_subtype
    let F (d : D) : Set BKSpinGroup := (fun g => ρ g⁻¹ v) ⁻¹' Metric.ball d.val (ε/2)
    have hm' : Measurable (fun g : BKSpinGroup => ρ g⁻¹ v) := hm.comp continuous_inv.measurable
    have hu : (⋃ d : D, F d) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro g
      obtain ⟨x, hx, hs⟩ := (Metric.dense_iff.mp hD) (ρ g⁻¹ v) (ε/2) (half_pos hε)
      refine Set.mem_iUnion.mpr ⟨⟨x, hs⟩, ?_⟩
      change dist (ρ g⁻¹ v) x < ε/2
      rw [dist_comm]
      exact hx
    obtain ⟨d, hd⟩ : ∃ d : D, 0 < μ (F d) := by
      by_contra! h
      have hz := measure_iUnion_null (μ := μ) fun d => nonpos_iff_eq_zero.mp (h d)
      rw [hu] at hz
      exact (isOpen_univ.measure_ne_zero μ Set.univ_nonempty) hz
    have hF : MeasurableSet (F d) := hm' Metric.isOpen_ball.measurableSet
    have hnear := Measure.div_mem_nhds_one_of_haar_pos μ (F d) hF hd
    filter_upwards [hnear] with g hg
    obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_div.mp hg
    change dist (ρ x⁻¹ v) d.val < ε/2 at hx
    change dist (ρ y⁻¹ v) d.val < ε/2 at hy
    have hinv : ρ x (ρ x⁻¹ v) = v := by rw [← hmul, mul_inv_cancel, h₁]
    calc
      _ = dist (ρ x (ρ y⁻¹ v)) (ρ x (ρ x⁻¹ v)) := by
        rw [div_eq_mul_inv, hmul, h₁, hinv]
      _ = dist (ρ y⁻¹ v) (ρ x⁻¹ v) := (ρ x).dist_map _ _
      _ < ε := by
        have htri := dist_triangle (ρ y⁻¹ v) d.val (ρ x⁻¹ v)
        rw [dist_comm d.val] at htri
        linarith only [htri, hx, hy]
  apply continuous_iff_continuousAt.mpr
  intro g
  have ha : ContinuousAt (fun h => ρ (g⁻¹*h) v) g :=
    hAt.comp_of_eq (continuous_const.mul continuous_id).continuousAt (inv_mul_cancel g)
  have hc := (ρ g).continuous.continuousAt.comp' ha
  have he : (fun h => ρ g (ρ (g⁻¹*h) v)) = (fun h => ρ h v) := by
    funext h
    rw [← hmul, ← mul_assoc, mul_inv_cancel, one_mul]
  exact he ▸ hc

end Kontorovich.ApollonianLocalGlobal
