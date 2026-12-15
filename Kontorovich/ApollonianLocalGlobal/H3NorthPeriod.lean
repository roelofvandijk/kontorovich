module
public import Kontorovich.ApollonianLocalGlobal.H3NorthSupport
public import Kontorovich.ApollonianLocalGlobal.PSL2CuspPeriod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The first Appendix A generator has period four in BK's coordinates.
Only the existence of this period, not its minimality, enters Sullivan §5. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory
open scoped ENNReal Matrix

theorem h3_north_generator : ∃ u : bkAppendixH3Subgroup 1,
    (u.val : BisectorMatrix) = !![1, 4; 0, 1] := by
  have hmem : bkAppendixSpinEmbedding (bkAppendixGenerator 0) ∈ bkAppendixH3Subgroup 1 := by
    rw [spin_level_one]
    exact ⟨bkAppendixGenerator 0,
      Subgroup.subset_closure (Finset.mem_image.mpr ⟨(0, false, false), Finset.mem_univ _, rfl⟩), rfl⟩
  refine ⟨⟨_,hmem⟩,?_⟩
  change (bkAppendixSpinEmbedding (bkAppendixGenerator 0)).val = _
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [bkAppendixSpinEmbedding,
    Matrix.SpecialLinearGroup.map, bkAppendixGenerator, bkAppendixMatrix, RingHom.mapMatrix_apply]
  exact map_natCast GaussianInt.toComplex 4

theorem h3_north_period (μ : Measure (ℝ × ℝ))
    (ht : Measure.map (fun x => x + (4,0)) μ = μ) (n : ℤ) :
    Measure.map (fun x => x + ((n : ℝ)*4,0)) μ = μ := by
  let T (a : ℝ) (x : ℝ × ℝ) := x + (a,0)
  have hm (a) : Measurable (T a) := measurable_id.add_const _
  have step (a b : ℝ) (ha : Measure.map (T a) μ = μ) (hb : Measure.map (T b) μ = μ) :
      Measure.map (T (a+b)) μ = μ := by
    have e : T (a+b) = T b ∘ T a := by
      funext x
      simp [T, add_assoc, Prod.mk_add_mk]
    rw [e, ← Measure.map_map (hm b) (hm a), ha, hb]
  have hneg : Measure.map (T (-4)) μ = μ := by
    have e : T (-4) ∘ T 4 = id := by
      funext x
      simp [T, add_assoc, Prod.mk_add_mk]
    change Measure.map (T 4) μ = μ at ht
    calc
      _ = Measure.map (T (-4)) (Measure.map (T 4) μ) := congrArg (Measure.map (T (-4))) ht.symm
      _ = μ := by rw [Measure.map_map (hm _) (hm _), e, Measure.map_id]
  change Measure.map (T ((n : ℝ)*4)) μ = μ
  induction n using Int.induction_on with
  | zero =>
    rw [Int.cast_zero, zero_mul, show T 0 = id from funext fun x => add_zero x, Measure.map_id]
  | succ n ih =>
    rw [Int.cast_add, Int.cast_one, add_mul, one_mul]
    exact step _ _ ih ht
  | pred n ih =>
    rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg]
    exact step _ _ ih hneg

theorem h3_north_cusp_l2 (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ)
    (ht : Measure.map (fun x => x + (4,0)) (psL2CuspMeasure δ ν) = psL2CuspMeasure δ ν)
    {S : Set ℂ} (hs : MeasurableSet S) (hS : volume S ≠ ∞) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      (h3CuspPoint 1 '' (S ×ˢ Ioi (0 : ℝ))) := by
  have hpos := zero_lt_one.trans hp
  have hn := ps_ae_finite_boundary (ps_singleton_null_of_cap hk hcap spinNorth)
  have hdiv := ps_divergence_of_cap _ A hd hpos hμ hk hcap
  have hb := h3_north_support A hd hpos ν hμ hdiv hn
  let _ := h3_north_finite hpos.le ν hn hb
  obtain ⟨B,hB,hg⟩ := ps_l2_rank_one_from_period_slice (δ := δ) (by linarith) 4
    (by norm_num) ν hn _ (h3_north_split _ (h3_north_period _ ht))
  exact h3_cusp_of_height_growth hp (by norm_num : (1:ℝ) ≤ 2) ν hs hS hg

end Kontorovich.ApollonianLocalGlobal
