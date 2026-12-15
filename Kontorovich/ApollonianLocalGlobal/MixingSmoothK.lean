module

public import Kontorovich.ApollonianLocalGlobal.MixingSmoothKGarding
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! A finite-dimensional compact type lies in the smooth-vector space. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set Filter
open scoped ContDiff Topology

local instance (priority := low) {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] : NormedSpace ℝ W :=
  NormedSpace.restrictScalars ℝ ℂ W

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩

private theorem bk_smooth_bump_approx {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V)
    (v : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ‖(∫ y, φ (bkSpinEntries y) • ρ.operator y v ∂bkCHHHaar) - v‖ ≤ ε := by
  let U := {y : BKSpinGroup | ‖ρ.operator y v - v‖ < ε}
  have hU : IsOpen U := isOpen_lt ((ρ.strong_continuous v).sub continuous_const).norm continuous_const
  have h1 : (1 : BKSpinGroup) ∈ U := by
    change ‖ρ.operator 1 v - v‖ < ε
    simpa [ρ.map_one] using hε
  obtain ⟨φ, hφ, hc, h0, hsup, hmass, -⟩ :=
    spin_unit_bump bkCHHHaar U (hU.mem_nhds h1)
  let G (y : BKSpinGroup) := φ (bkSpinEntries y)
  have hGc : Continuous G := hφ.continuous.comp spinEntries_closed.continuous
  have hGs : HasCompactSupport G := hc.comp_isClosedEmbedding spinEntries_closed
  have hi : Integrable G bkCHHHaar := hGc.integrable_of_hasCompactSupport hGs
  have hi₁ : Integrable (fun y => G y • ρ.operator y v) bkCHHHaar :=
    (hGc.smul (ρ.strong_continuous v)).integrable_of_hasCompactSupport
      (hGs.smul_right)
  have hi₂ : Integrable (fun y => G y • v) bkCHHHaar :=
    (hGc.smul continuous_const).integrable_of_hasCompactSupport hGs.smul_right
  refine ⟨φ, hφ, hc, ?_⟩
  change ‖(∫ y, G y • ρ.operator y v ∂bkCHHHaar) - v‖ ≤ ε
  have he : (∫ y, G y • (ρ.operator y v - v) ∂bkCHHHaar) =
      (∫ y, G y • ρ.operator y v ∂bkCHHHaar) - v := by
    simp_rw [smul_sub]
    rw [integral_sub hi₁ hi₂, integral_smul_const, hmass, one_smul]
  rw [← he]
  calc
    _ ≤ ∫ y, G y * ε ∂bkCHHHaar := by
      refine norm_integral_le_of_norm_le (hi.mul_const ε) (Eventually.of_forall fun y => ?_)
      rw [norm_smul, Real.norm_of_nonneg (h0 _)]
      by_cases hy : G y = 0
      · change G y * ‖ρ.operator y v - v‖ ≤ G y * ε
        simp [hy]
      exact mul_le_mul_of_nonneg_left (le_of_lt (hsup y hy)) (h0 _)
    _ = ε := by rw [integral_mul_const, hmass, one_mul]

private theorem bk_smooth_add {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ρ : BKUnitaryAction V} {v w : V}
    (hv : bkSmoothVector ρ v) (hw : bkSmoothVector ρ w) : bkSmoothVector ρ (v + w) := by
  intro g
  obtain ⟨U, F, hU, hgU, hF, hFv⟩ := hv g
  obtain ⟨W, G, hW, hgW, hG, hGw⟩ := hw g
  refine ⟨U ∩ W, fun x => F x + G x, hU.inter hW, ⟨hgU, hgW⟩,
    (hF.mono inter_subset_left).add (hG.mono inter_subset_right), ?_⟩
  intro x hx
  change F (bkSpinEntries x) + G (bkSpinEntries x) = ρ.operator x (v+w)
  rw [hFv x hx.1, hGw x hx.2, map_add]

private theorem bk_smooth_smul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] {ρ : BKUnitaryAction V} {v : V}
    (a : ℂ) (hv : bkSmoothVector ρ v) : bkSmoothVector ρ (a • v) := by
  intro g
  obtain ⟨U, F, hU, hgU, hF, hFv⟩ := hv g
  refine ⟨U, fun x => a • F x, hU, hgU, contDiffOn_const.smul hF, ?_⟩
  intro x hx
  change a • F (bkSpinEntries x) = ρ.operator x (a • v)
  rw [hFv x hx, map_smul]

public theorem bkSmoothVector_of_mem_kTypeProj_range {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [CompleteSpace V] (ρ : BKUnitaryAction V) (n : ℕ)
    [Module.Finite ℂ (LinearMap.range (bkKTypeProj ρ n).toLinearMap)]
    {v : V} (hv : v ∈ LinearMap.range (bkKTypeProj ρ n).toLinearMap) :
    bkSmoothVector ρ v := by
  let P := bkKTypeProj ρ n
  let R := LinearMap.range P.toLinearMap
  let S : Submodule ℂ R := {
    carrier := {u | bkSmoothVector ρ (u : V)}
    zero_mem' := fun g => ⟨Set.univ, fun _ => 0, isOpen_univ, mem_univ _, contDiffOn_const,
      fun h _ => (map_zero (ρ.operator h)).symm⟩
    add_mem' := fun hu hw => bk_smooth_add hu hw
    smul_mem' := fun a _ hu => bk_smooth_smul a hu }
  let v' : R := ⟨v, hv⟩
  apply (show v' ∈ S from ?_)
  change v' ∈ (S : Set R)
  rw [← S.isClosed_of_finiteDimensional.closure_eq]
  apply Metric.mem_closure_iff.2
  intro ε hε
  obtain ⟨w, hw⟩ := hv
  obtain ⟨φ, hφ, hc, hclose⟩ := bk_smooth_bump_approx ρ w (show 0 < ε/2 by positivity)
  let u := ∫ y, φ (bkSpinEntries y) • ρ.operator y w ∂bkCHHHaar
  refine ⟨⟨P u, ⟨u,rfl⟩⟩, bkSmoothVector_kType_garding ρ n φ hφ hc w, ?_⟩
  rw [dist_comm]
  change dist (P u) v < ε
  rw [dist_eq_norm]
  change P w = v at hw
  rw [← hw, ← map_sub]
  exact ((bkKTypeProj_norm_le ρ n (u-w)).trans hclose).trans_lt (by linarith)

end Kontorovich.ApollonianLocalGlobal
