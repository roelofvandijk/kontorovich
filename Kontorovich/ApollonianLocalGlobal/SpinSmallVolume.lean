module
public import Kontorovich.ApollonianLocalGlobal.SpinChartGrid
public import Kontorovich.ApollonianLocalGlobal.SpinKernel

/-! Lower bound for the mass used to normalize the six-dimensional
bump in BK (5.10). No coordinate normalization of Haar is needed. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal
local instance spinSmallBorel : BorelSpace BKSpinGroup := ⟨rfl⟩

def spinSmallBall (r : ℝ) : Set BKSpinGroup :=
  {g | ‖bkSpinEntries g - bkSpinEntries 1‖ ≤ r}

theorem spinSmallBall_compact (r : ℝ) : IsCompact (spinSmallBall r) := by
  change IsCompact (bkSpinEntries ⁻¹' {x | ‖x - bkSpinEntries 1‖ ≤ r})
  simp only [← dist_eq_norm]
  exact spinEntries_closed.isCompact_preimage (isCompact_closedBall _ _)

private theorem spinChartPatch_open : IsOpen spinChartPatch ∧ (1 : BKSpinGroup) ∈ spinChartPatch := by
  constructor
  · unfold spinChartPatch
    rw [Set.ofPred_and,Set.ofPred_forall]
    refine IsOpen.inter (isOpen_lt continuous_const (by fun_prop)) ?_
    apply isOpen_iInter_of_finite
    intro i
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt (by fun_prop) continuous_const
  · constructor
    · norm_num
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

theorem spin_small_volume (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → c*r^6 ≤ μ.real (spinSmallBall r) := by
  have hp := spinChartPatch_open
  have hfin : μ spinChartPatch < ⊤ := by
    refine (measure_mono ?_).trans_lt (isCompact_spin_radial_le 16).measure_lt_top
    intro g hg
    change bisectorFrobeniusSq g ≤ 16
    have hh (i j) : Complex.normSq (g i j) ≤ 4 := by
      rw [← Complex.sq_norm]
      nlinarith [hg.2 i j,norm_nonneg (g i j)]
    simp only [bisectorFrobeniusSq,Fin.sum_univ_two]
    linarith [hh 0 0,hh 0 1,hh 1 0,hh 1 1]
  have hpos : 0 < μ.real spinChartPatch :=
    ENNReal.toReal_pos (hp.1.measure_pos μ ⟨1,hp.2⟩).ne' hfin.ne
  refine ⟨μ.real spinChartPatch / (256^3 * 192^6),by positivity,?_⟩
  intro r hr hr'
  obtain ⟨S,hs,h⟩ := spin_chart_cover (r/192) (by positivity) (by linarith)
  let f (k : BKSpinGroup) := (fun g => k⁻¹*g) ⁻¹' spinSmallBall r
  have he (k) : μ (f k) = μ (spinSmallBall r) := measure_preimage_mul μ _ _
  have hn : μ (⋃ k ∈ S, f k) < ⊤ := by
    refine (measure_biUnion_finset_le S f).trans_lt ?_
    exact ENNReal.sum_lt_top.mpr fun k _ => (he k).trans_lt (spinSmallBall_compact r).measure_lt_top
  have sub : spinChartPatch ⊆ ⋃ k ∈ S, f k := by
    intro g hg
    obtain ⟨k,hk,hg'⟩ := h g hg
    exact Set.mem_iUnion.mpr ⟨k,Set.mem_iUnion.mpr ⟨hk,hg'.trans_eq (by ring)⟩⟩
  have hh := (measureReal_mono sub hn.ne).trans (measureReal_biUnion_finset_le S f)
  have he' (k) : μ.real (f k) = μ.real (spinSmallBall r) := congrArg ENNReal.toReal (he k)
  simp only [he',Finset.sum_const,nsmul_eq_mul] at hh
  have h1 := hh.trans (mul_le_mul_of_nonneg_right hs measureReal_nonneg)
  field_simp at h1 ⊢
  linarith

end Kontorovich.ApollonianLocalGlobal
