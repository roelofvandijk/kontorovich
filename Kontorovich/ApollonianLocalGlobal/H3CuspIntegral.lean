module
public import Kontorovich.ApollonianLocalGlobal.H3CuspMass
public import Kontorovich.ApollonianLocalGlobal.H3CuspFinite
public import Kontorovich.ApollonianLocalGlobal.PSL2CuspSlice
public import Kontorovich.ApollonianLocalGlobal.BoundaryConformal
public import Kontorovich.ApollonianLocalGlobal.PSDivergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith

/-! Sullivan §5 for normalized rank-one and rank-two parabolic periods. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped ENNReal Topology Matrix.Norms.Frobenius

theorem ps_conformal_of_cap (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    {δ C κ : ℝ} (hd : δ = bisectorCriticalExponent Γ A) (hp : 0 < δ)
    {ν : Measure BisectorSphere} [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan Γ A δ ν) (hk : 0 < κ)
    (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    boundaryAngularConformal Γ δ ν ∧ ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1 := by
  subst δ
  have hd := ps_divergence_of_cap Γ A rfl hp hμ hk hcap
  exact ⟨boundary_cluster_conformal_integral Γ A hfin hp hd
    (L := 𝓝[>] (bisectorCriticalExponent Γ A)) le_rfl ν hμ,
    ps_ae_finite_boundary (ps_singleton_null_of_cap hk hcap spinNorth)⟩

theorem ps_l2_strip {δ : ℝ} (hd : 1 < δ) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    {B : ℝ} (hb : ∀ᵐ x ∂psL2CuspMeasure δ ν, |x.2| ≤ B)
    (ht : ∀ n : ℤ, Measure.map (fun x => x + ((n : ℝ),0)) (psL2CuspMeasure δ ν) =
      psL2CuspMeasure δ ν)
    {S : Set ℂ} (hs : MeasurableSet S) (hS : volume S ≠ ∞) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (h3CuspPoint 1 '' (S ×ˢ Ioi (0 : ℝ))) := by
  let _ := ps_cusp_strip_finite (zero_lt_one.trans hd).le ν hn hb
  obtain ⟨C,hC,hg⟩ := ps_l2_rank_one_from_translation_slice
    (δ := δ) (by linarith) ν hn _ (ps_cusp_strip _ ht)
  exact h3_cusp_of_height_growth hd (by norm_num : (1 : ℝ) ≤ 2) ν hs hS hg

theorem ps_l2_square {δ : ℝ} (hd : 1 < δ) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hn : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (ht : ∀ n : ℤ × ℤ, Measure.map (fun x => x + ((n.1 : ℝ),(n.2 : ℝ))) (psL2CuspMeasure δ ν) =
      psL2CuspMeasure δ ν)
    {S : Set ℂ} (hs : MeasurableSet S) (hS : volume S ≠ ∞) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (h3CuspPoint 2 '' (S ×ˢ Ioi (0 : ℝ))) := by
  let _ := ps_cusp_square_finite (zero_lt_one.trans hd).le ν hn
  obtain ⟨C,hC,hg⟩ := ps_l2_rank_two_from_translation_slice hd ν hn _ (ps_cusp_square _ ht)
  exact h3_cusp_of_height_growth hd (le_refl 2) ν hs hS hg

end Kontorovich.ApollonianLocalGlobal
