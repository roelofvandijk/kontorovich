module
public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates
public import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Mathlib.Analysis.Matrix.Normed
import Kontorovich.ApollonianLocalGlobal.SpinGrowthBridge
import Kontorovich.ApollonianLocalGlobal.SpinDirectionForm
import Mathlib.Topology.Algebra.InfiniteSum.Real

noncomputable section
@[expose] public section
open Filter MeasureTheory
open scoped Matrix Matrix.Norms.Frobenius Topology
namespace Kontorovich.ApollonianLocalGlobal

/-- Above the positive real critical exponent the unmodified orbital series
converges. This uses only monotonicity and the definition by infimum. -/
theorem boundary_series_summable
    (Γ : Subgroup BisectorSL2)
    (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A)
    {s : ℝ} (hs : bisectorCriticalExponent Γ A < s) :
    Summable (fun g : Γ => Real.exp (-s * A.radial g.val)) := by
  let S := {u : ℝ | Summable (fun g : Γ => Real.exp (-u * A.radial g.val))}
  have hS : S.Nonempty := by
    by_contra hn
    have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    change 0 < sInf S at hδ
    rw [he, Real.sInf_empty] at hδ
    exact (lt_irrefl 0 hδ)
  obtain ⟨u, hu, hus⟩ := exists_lt_of_csInf_lt hS hs
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun g => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
      (neg_le_neg hus.le) (A.radial_nonneg _))) hu

/-- Frobenius finiteness also bounds the number of orbit terms in any bounded
radial interval. -/
theorem boundary_radial_finite
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (R : ℝ) :
    {g : Γ | A.radial g.val ≤ R}.Finite := by
  refine ((hfin (2 * Real.exp R + 1)).preimage Subtype.val_injective.injOn).subset ?_
  intro g hg
  refine ⟨g.property, ?_⟩
  exact ((Growth.radial_frobenius A g.val).2.trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hg) (by norm_num))).trans_lt (by linarith)

/-- Divergence at the critical exponent forces the total orbital weight
to tend to infinity as the exponent decreases to the critical value. -/
theorem boundary_series_tendsto_atTop
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hδ : 0 < bisectorCriticalExponent Γ A)
    (hdiv : ¬ Summable (fun g : Γ => Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val))) :
    Tendsto (fun s : ℝ => ∑' g : Γ, Real.exp (-s * A.radial g.val))
      (nhdsWithin (bisectorCriticalExponent Γ A) (Set.Ioi (bisectorCriticalExponent Γ A)))
      atTop := by
  classical
  let δ := bisectorCriticalExponent Γ A
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨S, hS⟩ : ∃ S : Finset Γ, b < ∑ g ∈ S, Real.exp (-δ * A.radial g.val) := by
    by_contra! h
    exact hdiv (summable_of_sum_le (fun _ => (Real.exp_pos _).le) h)
  have hc : Continuous (fun s : ℝ => ∑ g ∈ S, Real.exp (-s * A.radial g.val)) := by
    fun_prop
  have hh : ∀ᶠ s in nhdsWithin δ (Set.Ioi δ),
      b < ∑ g ∈ S, Real.exp (-s * A.radial g.val) :=
    hc.continuousAt.continuousWithinAt.tendsto.eventually (eventually_gt_nhds hS)
  filter_upwards [hh, self_mem_nhdsWithin] with s hbs hs
  have hs' := boundary_series_summable Γ A hδ hs
  exact hbs.le.trans (hs'.sum_le_tsum S (fun _ _ => (Real.exp_pos _).le))

/-- The normalized positive matrix representing an interior orbit point
approaches the rank-one projector for its Cartan left direction. -/
theorem boundary_orbit_projector_error
    (A : BisectorCartan) (g : BisectorSL2) (hg : 2 < bisectorFrobeniusSq g) :
    ‖((bisectorFrobeniusSq g : ℂ)⁻¹) • bisectorHyperbolicAction g 1 -
      spinLine (A.left g)‖ ≤ 32 * ‖(1 : BisectorMatrix)‖ / bisectorFrobeniusSq g := by
  have ht (x : BisectorSphere) : (spinLine x).trace = 1 := by
    simp [spinLine, Matrix.trace_fin_two]
    ring
  have hp : spinDirectionForm A 1 g = spinLine (A.left g) := by
    simp [spinDirectionForm, spinLeading, ht]
  have h := spin_direction_error A 1 g hg
  rw [hp] at h
  have hpos : 0 < bisectorFrobeniusSq g := by linarith
  have hn : (bisectorFrobeniusSq g : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  calc
    _ = ‖((bisectorFrobeniusSq g : ℂ)⁻¹) •
        (bisectorHyperbolicAction g 1 - (bisectorFrobeniusSq g : ℂ) • spinLine (A.left g))‖ := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
    _ ≤ _ := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
        div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hpos.le)

/-- The subgroup is countable because it is a union of finite radial balls. -/
theorem boundary_orbit_countable
    (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite) :
    Countable Γ := by
  let S (n : ℕ) := {g : Γ | A.radial g.val ≤ (n : ℝ)}
  have hu : (⋃ n : ℕ, S n) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨n, hn⟩ := exists_nat_gt (A.radial g.val)
    exact Set.mem_iUnion.mpr ⟨n, hn.le⟩
  have hc : (Set.univ : Set Γ).Countable := hu ▸
    Set.countable_iUnion (fun n => (boundary_radial_finite Γ A hfin (n : ℝ)).countable)
  exact Set.countable_univ_iff.mp hc

/-- Left multiplication increases the Cartan radius by at most a constant
depending on the multiplying element. -/
theorem boundary_radial_mul_le
    (A : BisectorCartan) (u g : BisectorSL2) :
    A.radial (u * g) ≤ A.radial g + Real.log (2 * bisectorFrobeniusSq u) := by
  have hpos : 0 < bisectorFrobeniusSq u :=
    (Real.exp_pos _).trans_le (Growth.radial_frobenius A u).1
  apply Real.exp_le_exp.mp
  rw [Real.exp_add, Real.exp_log (by positivity)]
  calc
    Real.exp (A.radial (u * g)) ≤ bisectorFrobeniusSq (u * g) :=
      (Growth.radial_frobenius A _).1
    _ ≤ bisectorFrobeniusSq u * bisectorFrobeniusSq g :=
      by
        have hnorm (m : BisectorSL2) : ‖(m : BisectorMatrix)‖^2 = bisectorFrobeniusSq m := by
          rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
          simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]
        rw [← hnorm, ← hnorm, ← hnorm, ← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul (u : BisectorMatrix) (g : BisectorMatrix)) 2
    _ ≤ bisectorFrobeniusSq u * (2 * Real.exp (A.radial g)) :=
      mul_le_mul_of_nonneg_left (Growth.radial_frobenius A g).2 hpos.le
    _ = _ := by ring

end Kontorovich.ApollonianLocalGlobal
