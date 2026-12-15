module

public import Kontorovich.ApollonianLocalGlobal.SpinBumpMass
public import Kontorovich.ApollonianLocalGlobal.SpinPerturb
public import Kontorovich.ApollonianLocalGlobal.BoundaryConformal
public import Kontorovich.ApollonianLocalGlobal.PSAutomorphy
public import Kontorovich.ApollonianLocalGlobal.SpinGround
public import Kontorovich.ApollonianLocalGlobal.SpinComplement
import Kontorovich.ApollonianLocalGlobal.RayleighBumpRadial
import Kontorovich.ApollonianLocalGlobal.SpinCartan
import Kontorovich.ApollonianLocalGlobal.SpinCartanHeight
import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
import Kontorovich.ApollonianLocalGlobal.SpinGrowthBridge
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Thickening the bisector count following Mohammadi–Oh and Oh–Shah.

A smooth bump of Haar integral one and radius ε has L² norm O(ε⁻³) and Sobolev
norm of order two O(ε⁻⁵). Thickening on the left and right perturbs both endpoints.
The Poisson kernel separates the ground-state contribution from the mixing error. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal InnerProductSpace Matrix
open scoped Matrix.Norms.Frobenius Topology

local instance bisectorCountBumpBorel : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance bisectorCountBumpCompactSphere : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

/-! ### Section 1: Smooth `ε`-bump family with `L²` (`O(ε⁻³)`) and `bkSobolevTwo` (`O(ε⁻⁵)`) bounds -/

private lemma bisectorFrobeniusSq_eq_norm_sq (g : BKSpinGroup) :
    bisectorFrobeniusSq g = ‖(g : BisectorMatrix)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [bisectorFrobeniusSq, Complex.normSq_eq_norm_sq]

private lemma spin_frob_norm_sq (A : BisectorMatrix) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]
  simp [Complex.normSq_eq_norm_sq]

private lemma complex_normSq_one_add (z : ℂ) :
    Complex.normSq (1 + z) = 1 + 2 * z.re + Complex.normSq z := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
  ring

/-- Because `det (1 + E) = 1` forces `tr(E) = -det(E)`, the Frobenius norm squared of
any element in `spinSmallBall ε` deviates from `2` by at most `8 * ε^2`. -/
theorem bisectorFrobeniusSq_le_of_spinSmallBall {ε : ℝ} (hε : 0 ≤ ε)
    {g : BKSpinGroup} (hg : g ∈ spinSmallBall ε) :
    bisectorFrobeniusSq g ≤ 2 + 8 * ε ^ 2 := by
  change ‖bkSpinEntries g - bkSpinEntries 1‖ ≤ ε at hg
  have hent (i j : Fin 2) : ‖g i j - (1 : BisectorMatrix) i j‖ ≤ ε :=
    (pi_norm_le_iff_of_nonneg hε).mp ((pi_norm_le_iff_of_nonneg hε).mp hg i) j
  let e00 : ℂ := g 0 0 - 1
  let e01 : ℂ := g 0 1
  let e10 : ℂ := g 1 0
  let e11 : ℂ := g 1 1 - 1
  have h00 : ‖e00‖ ≤ ε := by simpa [e00, Matrix.one_apply] using hent 0 0
  have h01 : ‖e01‖ ≤ ε := by simpa [e01, Matrix.one_apply] using hent 0 1
  have h10 : ‖e10‖ ≤ ε := by simpa [e10, Matrix.one_apply] using hent 1 0
  have h11 : ‖e11‖ ≤ ε := by simpa [e11, Matrix.one_apply] using hent 1 1
  have hdet : (1 + e00) * (1 + e11) - e01 * e10 = 1 := by
    have hd := g.det_coe
    rw [Matrix.det_fin_two] at hd
    simpa [e00, e01, e10, e11] using hd
  have htr : e00 + e11 = -(e00 * e11 - e01 * e10) := by linear_combination hdet
  have htr_re : (e00 + e11).re ≤ 2 * ε ^ 2 := by
    rw [htr]
    calc (-(e00 * e11 - e01 * e10)).re
        ≤ ‖-(e00 * e11 - e01 * e10)‖ := Complex.re_le_norm _
      _ = ‖e00 * e11 - e01 * e10‖ := norm_neg _
      _ ≤ ‖e00 * e11‖ + ‖e01 * e10‖ := norm_sub_le _ _
      _ = ‖e00‖ * ‖e11‖ + ‖e01‖ * ‖e10‖ := by rw [norm_mul, norm_mul]
      _ ≤ ε * ε + ε * ε := add_le_add
          (mul_le_mul h00 h11 (norm_nonneg _) hε) (mul_le_mul h01 h10 (norm_nonneg _) hε)
      _ = 2 * ε ^ 2 := by ring
  have hns (z : ℂ) (hz : ‖z‖ ≤ ε) : Complex.normSq z ≤ ε ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hz 2
  have hg00 : g 0 0 = 1 + e00 := by simp [e00]
  have hg11 : g 1 1 = 1 + e11 := by simp [e11]
  simp only [bisectorFrobeniusSq, Fin.sum_univ_two, hg00, hg11,
    complex_normSq_one_add]
  have hre : (e00 + e11).re = e00.re + e11.re := Complex.add_re e00 e11
  linarith [htr_re, hre, hns e00 h00, hns e01 h01, hns e10 h10, hns e11 h11]

/-- Smooth ambient bump function on matrix entries scaled to radius `ε` and normalized by
its Haar mass `spinBumpMass μ ε`. -/
def bkSmallBumpAmbient (μ : Measure BKSpinGroup) (ε : ℝ) (x : SpinEntries) : ℝ :=
  (spinBumpMass μ ε)⁻¹ * spinProfile spinBumpShape ε x

/-- Smooth compactly supported unit-mass `ε`-bump on `BKSpinGroup`. -/
def bkSmallBump (μ : Measure BKSpinGroup) (ε : ℝ) (g : BKSpinGroup) : ℝ :=
  bkSmallBumpAmbient μ ε (bkSpinEntries g)

private lemma bkSmallBump_shape_bound :
    (∀ z : SpinEntries, ‖spinBumpShape z‖ ≤ 1) ∧
      ∀ z : SpinEntries, spinBumpShape z ≠ 0 → ‖z‖ ≤ 1 := by
  constructor
  · intro z
    rw [Real.norm_eq_abs, abs_of_nonneg spinBumpShape.nonneg]
    exact spinBumpShape.le_one
  · intro z hz
    have hmem : z ∈ Function.support spinBumpShape := hz
    rw [spinBumpShape.support_eq, Metric.mem_ball, dist_zero_right] at hmem
    exact hmem.le

private lemma bkSmallBump_profile_support {ε : ℝ} (hε : 0 < ε) (g : BKSpinGroup)
    (hg : spinProfile spinBumpShape ε (bkSpinEntries g) ≠ 0) :
    g ∈ spinSmallBall ε := by
  have hne : spinBumpShape (spinZoom ε (bkSpinEntries g)) ≠ 0 := by
    intro h0
    apply hg
    simp [spinProfile, h0]
  have hb := bkSmallBump_shape_bound.2 _ hne
  rw [spinZoom, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le),
    inv_mul_le_iff₀ hε, mul_one] at hb
  exact hb

private lemma bkSmallBump_profile_le_one (ε : ℝ) (x : SpinEntries) :
    spinProfile spinBumpShape ε x ≤ 1 := by
  unfold spinProfile
  have h0 : 0 ≤ spinBumpShape (spinZoom ε x) := spinBumpShape.nonneg
  have h1 : spinBumpShape (spinZoom ε x) ≤ 1 := spinBumpShape.le_one
  exact pow_le_one₀ h0 h1

private lemma bkSmallBump_mass_lower (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → c * ε ^ 6 ≤ spinBumpMass μ ε := by
  obtain ⟨c, hc, hvol⟩ := spin_small_volume μ
  refine ⟨c / 64, by positivity, fun ε hε hε1 => ?_⟩
  let G : BKSpinGroup → ℝ := fun g => spinProfile spinBumpShape ε (bkSpinEntries g)
  have hcont : Continuous G := by
    have hz : Continuous (spinZoom ε) := by unfold spinZoom; fun_prop
    exact (spinBumpShape.continuous.comp (hz.comp spinEntries_closed.continuous)).pow 4
  have hsupp : HasCompactSupport G :=
    HasCompactSupport.of_support_subset_isCompact (spinSmallBall_compact ε)
      (bkSmallBump_profile_support hε)
  have hint : Integrable G μ := hcont.integrable_of_hasCompactSupport hsupp
  have hone : Set.EqOn G (fun _ => 1) (spinSmallBall (ε / 2)) := by
    intro g hg
    have hmem : spinZoom ε (bkSpinEntries g) ∈ Metric.closedBall 0 spinBumpShape.rIn := by
      rw [Metric.mem_closedBall, dist_zero_right, spinZoom, norm_smul,
        Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hε]
      change ‖bkSpinEntries g - bkSpinEntries 1‖ ≤ ε * (1 / 2)
      linarith [show ‖bkSpinEntries g - bkSpinEntries 1‖ ≤ ε / 2 from hg]
    simp [G, spinProfile, spinBumpShape.one_of_mem_closedBall hmem]
  calc c / 64 * ε ^ 6 = c * (ε / 2) ^ 6 := by ring
    _ ≤ μ.real (spinSmallBall (ε / 2)) := hvol (ε / 2) (by positivity) (by linarith)
    _ = ∫ g in spinSmallBall (ε / 2), G g ∂μ := by
        rw [setIntegral_congr_fun (spinSmallBall_compact _).measurableSet hone]
        simp
    _ ≤ spinBumpMass μ ε :=
        setIntegral_le_integral hint (.of_forall fun g => by unfold G spinProfile; positivity)

theorem bkSmallBump_mass_pos (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) : 0 < spinBumpMass μ ε := by
  obtain ⟨c, hc, h⟩ := bkSmallBump_mass_lower μ
  exact lt_of_lt_of_le (by positivity) (h ε hε hε1)

theorem bkSmallBump_smooth (μ : Measure BKSpinGroup) (ε : ℝ) :
    ContDiff ℝ ∞ (bkSmallBumpAmbient μ ε) := by
  unfold bkSmallBumpAmbient spinProfile
  have hz : ContDiff ℝ ∞ (spinZoom ε) := by unfold spinZoom; fun_prop
  exact contDiff_const.mul ((spinBumpShape.contDiff.comp hz).pow 4)

theorem bkSmallBump_continuous (μ : Measure BKSpinGroup) (ε : ℝ) :
    Continuous (bkSmallBump μ ε) :=
  (bkSmallBump_smooth μ ε).continuous.comp spinEntries_closed.continuous

theorem bkSmallBump_nonneg (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (g : BKSpinGroup) :
    0 ≤ bkSmallBump μ ε g := by
  have hm := bkSmallBump_mass_pos μ hε hε1
  unfold bkSmallBump bkSmallBumpAmbient spinProfile
  positivity

theorem bkSmallBump_support_smallBall (μ : Measure BKSpinGroup)
    {ε : ℝ} (hε : 0 < ε) {g : BKSpinGroup} (hg : bkSmallBump μ ε g ≠ 0) :
    g ∈ spinSmallBall ε :=
  bkSmallBump_profile_support hε g (right_ne_zero_of_mul hg)

theorem bkSmallBump_support_frob (μ : Measure BKSpinGroup)
    {ε : ℝ} (hε : 0 < ε) {g : BKSpinGroup} (hg : bkSmallBump μ ε g ≠ 0) :
    bisectorFrobeniusSq g ≤ 2 + 8 * ε ^ 2 :=
  bisectorFrobeniusSq_le_of_spinSmallBall hε.le (bkSmallBump_support_smallBall μ hε hg)

theorem bkSmallBump_compact (μ : Measure BKSpinGroup) {ε : ℝ} (hε : 0 < ε) :
    HasCompactSupport (bkSmallBump μ ε) :=
  HasCompactSupport.of_support_subset_isCompact (spinSmallBall_compact ε)
    fun _ hx => bkSmallBump_support_smallBall μ hε hx

theorem bkSmallBump_integrable (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) : Integrable (bkSmallBump μ ε) μ :=
  (bkSmallBump_continuous μ ε).integrable_of_hasCompactSupport (bkSmallBump_compact μ hε)

theorem bkSmallBump_integral_eq_one (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∫ g, bkSmallBump μ ε g ∂μ = 1 := by
  have hm := bkSmallBump_mass_pos μ hε hε1
  unfold bkSmallBump bkSmallBumpAmbient
  rw [integral_const_mul]
  exact inv_mul_cancel₀ hm.ne'

theorem bkSmallBump_memLp (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {ε : ℝ} (hε : 0 < ε) :
    MemLp (fun g => (bkSmallBump μ ε g : ℂ)) 2 μ := by
  have hc : Continuous (fun g => (bkSmallBump μ ε g : ℂ)) :=
    Complex.continuous_ofReal.comp (bkSmallBump_continuous μ ε)
  have hk : HasCompactSupport (fun g => (bkSmallBump μ ε g : ℂ)) :=
    (bkSmallBump_compact μ hε).comp_left (g := Complex.ofReal) (by simp)
  exact hc.memLp_of_hasCompactSupport hk

/-- `L²(μ)` squared norm bound `∫ (bkSmallBump μ ε)^2 dμ ≤ C * ε⁻⁶` for `0 < ε ≤ 1`. -/
theorem bkSmallBump_sq_integral_le (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∫ g, (bkSmallBump μ ε g) ^ 2 ∂μ ≤ C * ε ^ (-(6 : ℝ)) := by
  obtain ⟨c, hc, hmass⟩ := bkSmallBump_mass_lower μ
  refine ⟨c⁻¹, by positivity, fun ε hε hε1 => ?_⟩
  have hm : c * ε ^ 6 ≤ spinBumpMass μ ε := hmass ε hε hε1
  have hmpos : 0 < spinBumpMass μ ε := lt_of_lt_of_le (by positivity) hm
  have hint_sq : Integrable (fun g => (bkSmallBump μ ε g) ^ 2) μ :=
    ((continuous_pow 2).comp (bkSmallBump_continuous μ ε)).integrable_of_hasCompactSupport
      ((bkSmallBump_compact μ hε).comp_left (g := fun x : ℝ => x ^ 2) (by simp))
  have hle : ∀ g, (bkSmallBump μ ε g) ^ 2 ≤ (spinBumpMass μ ε)⁻¹ * bkSmallBump μ ε g := by
    intro g
    have hnn := bkSmallBump_nonneg μ hε hε1 g
    have h1 := bkSmallBump_profile_le_one ε (bkSpinEntries g)
    have h2 : bkSmallBump μ ε g ≤ (spinBumpMass μ ε)⁻¹ := by
      unfold bkSmallBump bkSmallBumpAmbient
      exact mul_le_of_le_one_right (inv_nonneg.mpr hmpos.le) h1
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right h2 hnn
  have hstep : ∫ g, (bkSmallBump μ ε g) ^ 2 ∂μ ≤ (spinBumpMass μ ε)⁻¹ := by
    calc ∫ g, (bkSmallBump μ ε g) ^ 2 ∂μ
        ≤ ∫ g, (spinBumpMass μ ε)⁻¹ * bkSmallBump μ ε g ∂μ :=
          integral_mono hint_sq ((bkSmallBump_integrable μ hε).const_mul _) hle
      _ = (spinBumpMass μ ε)⁻¹ * ∫ g, bkSmallBump μ ε g ∂μ := integral_const_mul _ _
      _ = (spinBumpMass μ ε)⁻¹ := by rw [bkSmallBump_integral_eq_one μ hε hε1, mul_one]
  refine hstep.trans ?_
  calc (spinBumpMass μ ε)⁻¹ ≤ (c * ε ^ 6)⁻¹ := inv_anti₀ (by positivity) hm
    _ = c⁻¹ * ε ^ (-(6 : ℝ)) := by
        rw [mul_inv, Real.rpow_neg hε.le, show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast]

/-- `L²(μ)` norm bound `‖bkSmallBump μ ε‖₂ ≤ C * ε⁻³` for `0 < ε ≤ 1`. -/
theorem bkSmallBump_l2_norm_le (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, (hε : 0 < ε) → ε ≤ 1 →
      ‖(bkSmallBump_memLp μ hε).toLp (fun g => (bkSmallBump μ ε g : ℂ))‖ ≤
        C * ε ^ (-(3 : ℝ)) := by
  obtain ⟨C, hC, hsq⟩ := bkSmallBump_sq_integral_le μ
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, fun ε hε hε1 => ?_⟩
  let f : BKSpinGroup → ℂ := fun g => (bkSmallBump μ ε g : ℂ)
  have hl := bkSmallBump_memLp μ hε
  have hnorm_sq : ‖hl.toLp f‖ ^ 2 = ∫ g, (bkSmallBump μ ε g) ^ 2 ∂μ := by
    have hh := MeasureTheory.L2.inner_def (𝕜 := ℂ) (hl.toLp f) (hl.toLp f)
    rw [inner_self_eq_norm_sq_to_K] at hh
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]; erw [hh, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hl.coeFn_toLp] with g hg
    rw [hg, inner_self_eq_norm_sq_to_K]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    change ((|bkSmallBump μ ε g| : ℝ) : ℂ) ^ 2 = ((bkSmallBump μ ε g ^ 2 : ℝ) : ℂ)
    rw [← Complex.ofReal_pow, sq_abs]
  have hrhs : (Real.sqrt C * ε ^ (-(3 : ℝ))) ^ 2 = C * ε ^ (-(6 : ℝ)) := by
    rw [mul_pow, Real.sq_sqrt hC.le, ← Real.rpow_natCast (ε ^ (-(3 : ℝ))) 2,
      ← Real.rpow_mul hε.le]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  rw [hnorm_sq, hrhs]
  exact hsq ε hε hε1

private lemma bkSmallBump_injective_radius :
    ∃ (U : Set BKSpinGroup) (r₀ : ℝ), IsOpen U ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      (∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
        k.val * g ∈ U → l.val * g ∈ U → k = l) ∧
      ∀ ε : ℝ, ε ≤ r₀ → spinSmallBall ε ⊆ U := by
  obtain ⟨U, hu, h1, hi⟩ := spin_injective_patch
  obtain ⟨W, hw, he⟩ := spinEntries_closed.isEmbedding.isOpen_iff.mp hu
  have hn : W ∈ 𝓝 (bkSpinEntries 1) :=
    hw.mem_nhds (show (1 : BKSpinGroup) ∈ bkSpinEntries ⁻¹' W by rwa [he])
  obtain ⟨δ, hδ, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
  refine ⟨U, min δ 1, hu, by positivity, min_le_right _ _, hi, fun ε hε g hg => ?_⟩
  rw [← he]
  exact hd (show bkSpinEntries g ∈ Metric.closedBall (bkSpinEntries 1) δ by
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact le_trans hg (hε.trans (min_le_left _ _)))

/-- Second-order `SU(2)` Sobolev bound `bkSobolevTwo (spinRegular 1 μ) v_ε ≤ A * ε⁻⁵` for
the periodized lift of `bkSmallBump μ ε`, matching `bk_bump_coefficient_envelope`. -/
theorem bkSmallBump_sobolevTwo_bound (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    ∃ A r₀ : ℝ, 0 < A ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ r₀ →
        ∃ K : SpinKernel μ,
          K.B = spinSmallBall ε ∧
          (∀ g, K.F (bkSpinEntries g) = bkSmallBump μ ε g) ∧
          bkSmoothVector (spinRegular 1 μ) K.base.x.v ∧
          bkSobolevTwo (spinRegular 1 μ) K.base.x.v ≤ A * ε ^ (-(5 : ℝ)) := by
  obtain ⟨U, r₀, ho, hr₀, hr1, hi, hsub⟩ := bkSmallBump_injective_radius
  obtain ⟨c, hc, hmass⟩ := bkSmallBump_mass_lower μ
  obtain ⟨C, hC, hsize⟩ := spin_profile_size spinBumpShape spinBumpShape.contDiff
    bkSmallBump_shape_bound.1 bkSmallBump_shape_bound.2 μ
  have hCpos : 0 < C := by linarith
  refine ⟨13 * 16 * C ^ 2 / Real.sqrt c, r₀, by positivity, hr₀, hr1, fun ε hε hεr => ?_⟩
  have hε1 : ε ≤ 1 := hεr.trans hr1
  have hm : c * ε ^ 6 ≤ spinBumpMass μ ε := hmass ε hε hε1
  have hmpos : 0 < spinBumpMass μ ε := lt_of_lt_of_le (by positivity) hm
  let K : SpinKernel μ := {
    F := bkSmallBumpAmbient μ ε
    smooth := bkSmallBump_smooth μ ε
    nonneg := fun x => by unfold bkSmallBumpAmbient spinProfile; positivity
    mass := bkSmallBump_integral_eq_one μ hε hε1
    U := U
    B := spinSmallBall ε
    isOpen := ho
    compact := spinSmallBall_compact ε
    sub := hsub ε hεr
    support := fun g hg => bkSmallBump_support_smallBall μ hε hg
    patch := hi }
  have hsqrt : Real.sqrt c * ε ^ 3 ≤ Real.sqrt (spinBumpMass μ ε) := by
    apply (Real.le_sqrt (by positivity) hmpos.le).mpr
    rw [mul_pow, Real.sq_sqrt hc.le, ← pow_mul]
    exact hm
  have hbound : K.base.size ≤ (13 * 16 * C ^ 2 / Real.sqrt c) * ε ^ (-(5 : ℝ)) := by
    refine (hsize ε hε hε1 (spinBumpMass μ ε) hmpos K rfl).trans ?_
    calc 13 * (16 * (ε⁻¹ * C) ^ 2 / Real.sqrt (spinBumpMass μ ε))
        ≤ 13 * (16 * (ε⁻¹ * C) ^ 2 / (Real.sqrt c * ε ^ 3)) := by gcongr
      _ = (13 * 16 * C ^ 2 / Real.sqrt c) * ε ^ (-(5 : ℝ)) := by
          rw [Real.rpow_neg hε.le, show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
  refine ⟨K, rfl, fun _ => rfl, K.base.x.smooth, (le_max_left _ _).trans hbound⟩

/-- Pointwise `ε⁻¹⁰` matrix-coefficient envelope obtained by feeding `bkSmallBump_sobolevTwo_bound`
into `bk_bump_coefficient_envelope`. -/
theorem bkSmallBump_mixing_envelope (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {Θ C : ℝ} (hC : 0 ≤ C)
    (hcoeff : ∀ v w : SpinLp 1 μ, bkSmoothVector (spinRegular 1 μ) v →
      bkSmoothVector (spinRegular 1 μ) w → ∀ g : BKSpinGroup,
        ‖⟪(spinRegular 1 μ).operator g v, w⟫_ℂ‖ ≤
          C * bkSobolevTwo (spinRegular 1 μ) v * bkSobolevTwo (spinRegular 1 μ) w *
            bkMixingDecay Θ g) :
    ∃ A r₀ : ℝ, 0 < A ∧ 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ r₀ →
        ∃ K : SpinKernel μ, K.B = spinSmallBall ε ∧
          (∀ g, K.F (bkSpinEntries g) = bkSmallBump μ ε g) ∧
          ∀ g : BKSpinGroup,
            ‖⟪(spinRegular 1 μ).operator g K.base.x.v, K.base.x.v⟫_ℂ‖ ≤
              (C * A * A) * ε ^ (-(10 : ℝ)) * bkMixingDecay Θ g := by
  obtain ⟨A, r₀, hA, hr₀, hr1, hK⟩ := bkSmallBump_sobolevTwo_bound μ
  refine ⟨A, r₀, hA, hr₀, hr1, fun ε hε hεr => ?_⟩
  obtain ⟨K, hB, hF, hsm, hsob⟩ := hK ε hε hεr
  refine ⟨K, hB, hF, bk_bump_coefficient_envelope (spinRegular 1 μ) K.base.x.v K.base.x.v
    Θ ε C A A hε hC hsob hsob (hcoeff _ _ hsm hsm)⟩

/-! ### Section 2: Lipschitz perturbation of `BisectorCartan` coordinates and Margulis sandwich -/

private lemma bisector_radial_pos_of_two_lt_frob (A : BisectorCartan) {g : BKSpinGroup}
    (hg : 2 < bisectorFrobeniusSq g) : 0 < A.radial g := by
  by_contra hle
  have hr : A.radial g = 0 := le_antisymm (le_of_not_gt hle) (A.radial_nonneg g)
  have h2 := (Growth.radial_frobenius A g).2
  rw [hr, Real.exp_zero, mul_one] at h2
  linarith

private lemma bisector_unitary_mul_frob_sq {U : BisectorMatrix} (hU : Uᴴ * U = 1)
    (M : BisectorMatrix) : ‖U * M‖ ^ 2 = ‖M‖ ^ 2 := by
  have htr (X : BisectorMatrix) : ((Xᴴ * X).trace).re = ‖X‖ ^ 2 := by
    rw [spin_frob_norm_sq, Finset.sum_comm]
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Complex.mul_re, Complex.normSq_apply]
  rw [← htr (U * M), ← htr M]
  have h : (U * M)ᴴ * (U * M) = Mᴴ * M := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U M, hU, Matrix.one_mul]
  rw [h]

private lemma bisector_diag_mul_frob_sq (t : ℝ) (ht : 0 ≤ t) (M : BisectorMatrix) :
    ‖bisectorCartanDiagonal t * M‖ ^ 2 ≤ Real.exp t * ‖M‖ ^ 2 := by
  have he1 : Complex.normSq (Complex.exp ((t : ℂ) / 2)) = Real.exp t := by
    rw [show (t : ℂ) / 2 = ((t / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      pow_two, ← Real.exp_add, add_halves]
  have he2 : Complex.normSq (Complex.exp (-(t : ℂ) / 2)) = Real.exp (-t) := by
    rw [show -(t : ℂ) / 2 = ((-t / 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      Complex.normSq_eq_norm_sq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      pow_two, ← Real.exp_add, show -t / 2 + -t / 2 = -t by ring]
  have hle : Real.exp (-t) ≤ Real.exp t := Real.exp_monotone (by linarith)
  rw [spin_frob_norm_sq, spin_frob_norm_sq]
  simp [Fin.sum_univ_two, bisectorCartanDiagonal, Matrix.mul_apply, Complex.normSq_mul, he1, he2]
  nlinarith [Complex.normSq_nonneg (M 0 0), Complex.normSq_nonneg (M 0 1),
    Complex.normSq_nonneg (M 1 0), Complex.normSq_nonneg (M 1 1)]

private lemma bisector_twist_unitary (u : ℝ) :
    bisectorTwistDiagonal u * (bisectorTwistDiagonal u)ᴴ = 1 ∧
      (bisectorTwistDiagonal u)ᴴ * bisectorTwistDiagonal u = 1 := by
  have hz : Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) *
      (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)) = 1 := by
    have h : (2 * (Real.pi : ℂ) * (u : ℂ)) = ((2 * Real.pi * u : ℝ) : ℂ) := by push_cast; ring
    rw [h, Complex.mul_conj', Complex.norm_exp_ofReal_mul_I]; simp
  have hz' : (starRingEnd ℂ) (Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I)) *
      Complex.exp (2 * (Real.pi : ℂ) * (u : ℂ) * Complex.I) = 1 := by rw [mul_comm, hz]
  constructor <;> apply Matrix.ext <;> intro i j <;> fin_cases i <;> fin_cases j <;>
    simp [bisectorTwistDiagonal, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, hz, hz']

private lemma bisector_left_mul_frob_le (A : BisectorCartan) (u : BKSpinGroup)
    (M : BisectorMatrix) :
    ‖(u : BisectorMatrix) * M‖ ^ 2 ≤ Real.exp (A.radial u) * ‖M‖ ^ 2 := by
  by_cases hp : 0 < A.radial u
  · let L := bisectorEulerSection (A.left u)
    let R := bisectorEulerSection (A.right u)
    let D := bisectorCartanDiagonal (A.radial u)
    let T := bisectorTwistDiagonal (A.twist u)
    have hL := (bisectorEulerSection_unitary (A.left u)).2
    have hR := (bisectorEulerSection_unitary (A.right u)).1
    have hT := (bisector_twist_unitary (A.twist u)).2
    have hu : (u : BisectorMatrix) * M = L * (D * (T * (Rᴴ * M))) := by
      rw [A.decomposition u hp]; simp only [L, R, D, T, Matrix.mul_assoc]
    rw [hu, bisector_unitary_mul_frob_sq hL]
    refine (bisector_diag_mul_frob_sq (A.radial u) hp.le _).trans ?_
    rw [bisector_unitary_mul_frob_sq hT,
      bisector_unitary_mul_frob_sq (by simpa using hR)]
  · have hr : A.radial u = 0 := le_antisymm (le_of_not_gt hp) (A.radial_nonneg u)
    have hunit : (u : BisectorMatrix)ᴴ * (u : BisectorMatrix) = 1 := by
      by_contra hn; exact hp ((A.radial_pos u).2 hn)
    rw [hr, Real.exp_zero, one_mul, bisector_unitary_mul_frob_sq hunit]

private lemma bisector_exp_radial_le_of_frob {A : BisectorCartan} {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {u : BKSpinGroup} (hu : bisectorFrobeniusSq u ≤ 2 + ε ^ 2) :
    Real.exp (A.radial u) ≤ 1 + 2 * ε := by
  by_cases hp : 0 < A.radial u
  · have hcart := spin_cartan_height A u hp
      (bisectorEulerSection_unitary _).2 (bisectorEulerSection_unitary _).2
    have he1 : Real.exp (A.radial u / 2) ^ 2 = Real.exp (A.radial u) := by
      rw [pow_two, ← Real.exp_add, add_halves]
    have he2 : Real.exp (-A.radial u / 2) ^ 2 = Real.exp (-A.radial u) := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    rw [he1, he2] at hcart
    let x := Real.exp (A.radial u)
    have hx1 : 1 ≤ x := Real.one_le_exp (A.radial_nonneg u)
    have hxpos : 0 < x := by positivity
    have hinv : Real.exp (-A.radial u) = x⁻¹ := Real.exp_neg _
    have hsum : x + x⁻¹ ≤ 2 + ε ^ 2 := by linarith
    have hx4 : x ≤ 4 := by
      have : 0 < x⁻¹ := inv_pos.mpr hxpos
      nlinarith
    have hsq : (x - 1) ^ 2 ≤ (2 * ε) ^ 2 := by
      have hident : (x - 1) ^ 2 = x * (x + x⁻¹ - 2) := by
        field_simp [hxpos.ne']; ring
      rw [hident]
      nlinarith
    nlinarith
  · have hr : A.radial u = 0 := le_antisymm (le_of_not_gt hp) (A.radial_nonneg u)
    rw [hr, Real.exp_zero]; linarith

private lemma bisector_frob_conjTranspose (M : BisectorMatrix) : ‖Mᴴ‖ = ‖M‖ := by
  apply le_antisymm <;> refine le_of_sq_le_sq ?_ (norm_nonneg _)
  all_goals
    rw [spin_frob_norm_sq, spin_frob_norm_sq, Finset.sum_comm]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp [Matrix.conjTranspose_apply])

private lemma bisector_right_mul_frob_le (A : BisectorCartan) (v : BKSpinGroup)
    (M : BisectorMatrix) :
    ‖M * (v : BisectorMatrix)‖ ^ 2 ≤ Real.exp (A.radial v) * ‖M‖ ^ 2 := by
  have hconj : ‖M * (v : BisectorMatrix)‖ = ‖(v : BisectorMatrix)ᴴ * Mᴴ‖ := by
    rw [← bisector_frob_conjTranspose, Matrix.conjTranspose_mul]
  rw [hconj]
  by_cases hp : 0 < A.radial v
  · let L := bisectorEulerSection (A.left v)
    let R := bisectorEulerSection (A.right v)
    let D := bisectorCartanDiagonal (A.radial v)
    let T := bisectorTwistDiagonal (A.twist v)
    have hL := (bisectorEulerSection_unitary (A.left v)).1
    have hR := (bisectorEulerSection_unitary (A.right v)).2
    have hT := (bisector_twist_unitary (A.twist v)).1
    have hD : Dᴴ = D := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [D, bisectorCartanDiagonal, Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]
    have hvh : (v : BisectorMatrix)ᴴ * Mᴴ = R * (Tᴴ * (D * (Lᴴ * Mᴴ))) := by
      rw [A.decomposition v hp]
      simp only [L, R, D, T, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        hD, Matrix.mul_assoc]
    rw [hvh, bisector_unitary_mul_frob_sq hR, bisector_unitary_mul_frob_sq (by simpa using hT)]
    refine (bisector_diag_mul_frob_sq (A.radial v) hp.le _).trans ?_
    rw [bisector_unitary_mul_frob_sq (by simpa using hL), bisector_frob_conjTranspose]
  · have hr : A.radial v = 0 := le_antisymm (le_of_not_gt hp) (A.radial_nonneg v)
    have hunit : (v : BisectorMatrix)ᴴ * (v : BisectorMatrix) = 1 := by
      by_contra hn; exact hp ((A.radial_pos v).2 hn)
    have hunit2 : (v : BisectorMatrix) * (v : BisectorMatrix)ᴴ = 1 := by
      have h1 : (v : BisectorMatrix)ᴴ = ((v⁻¹ : BKSpinGroup) : BisectorMatrix) := by
        have h := congrArg (fun X => X * ((v⁻¹ : BKSpinGroup) : BisectorMatrix)) hunit
        have hmul : (v : BisectorMatrix) * ((v⁻¹ : BKSpinGroup) : BisectorMatrix) = 1 := by
          change ((v * v⁻¹ : BKSpinGroup) : BisectorMatrix) = 1; simp
        rwa [Matrix.mul_assoc, hmul, Matrix.mul_one, Matrix.one_mul] at h
      rw [h1]; change ((v * v⁻¹ : BKSpinGroup) : BisectorMatrix) = 1; simp
    rw [hr, Real.exp_zero, one_mul, bisector_unitary_mul_frob_sq (by simpa using hunit2),
      bisector_frob_conjTranspose]

/-- Multiplicative Frobenius stability under two-sided perturbations satisfying
`bisectorFrobeniusSq u ≤ 2 + ε^2` and `bisectorFrobeniusSq v ≤ 2 + ε^2`. -/
theorem bisectorFrobeniusSq_mul_stable {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u v : BKSpinGroup} (hu : bisectorFrobeniusSq u ≤ 2 + ε ^ 2)
    (hv : bisectorFrobeniusSq v ≤ 2 + ε ^ 2) (g : BKSpinGroup) :
    (1 - 8 * ε) * bisectorFrobeniusSq g ≤ bisectorFrobeniusSq (u * g * v) ∧
      bisectorFrobeniusSq (u * g * v) ≤ (1 + 8 * ε) * bisectorFrobeniusSq g := by
  obtain ⟨A⟩ := spin_cartan_exists
  have hupper : ∀ u' v' g' : BKSpinGroup,
      bisectorFrobeniusSq u' ≤ 2 + ε ^ 2 → bisectorFrobeniusSq v' ≤ 2 + ε ^ 2 →
      bisectorFrobeniusSq (u' * g' * v') ≤ (1 + 8 * ε) * bisectorFrobeniusSq g' := by
    intro u' v' g' hu' hv'
    have hru := bisector_exp_radial_le_of_frob (A := A) hε0 hε1 hu'
    have hrv := bisector_exp_radial_le_of_frob (A := A) hε0 hε1 hv'
    rw [bisectorFrobeniusSq_eq_norm_sq, bisectorFrobeniusSq_eq_norm_sq]
    have h1 : ‖((u' * g' * v' : BKSpinGroup) : BisectorMatrix)‖ ^ 2 ≤
        Real.exp (A.radial v') * ‖((u' * g' : BKSpinGroup) : BisectorMatrix)‖ ^ 2 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using
        bisector_right_mul_frob_le A v' ((u' * g' : BKSpinGroup) : BisectorMatrix)
    have h2 : ‖((u' * g' : BKSpinGroup) : BisectorMatrix)‖ ^ 2 ≤
        Real.exp (A.radial u') * ‖(g' : BisectorMatrix)‖ ^ 2 := by
      simpa only [Matrix.SpecialLinearGroup.coe_mul] using
        bisector_left_mul_frob_le A u' (g' : BisectorMatrix)
    have hprod : Real.exp (A.radial v') * Real.exp (A.radial u') ≤ 1 + 8 * ε := by
      have : Real.exp (A.radial v') * Real.exp (A.radial u') ≤ (1 + 2 * ε) * (1 + 2 * ε) :=
        mul_le_mul hrv hru (Real.exp_pos _).le (by linarith)
      nlinarith
    calc ‖((u' * g' * v' : BKSpinGroup) : BisectorMatrix)‖ ^ 2
        ≤ Real.exp (A.radial v') * (Real.exp (A.radial u') * ‖(g' : BisectorMatrix)‖ ^ 2) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      _ = (Real.exp (A.radial v') * Real.exp (A.radial u')) * ‖(g' : BisectorMatrix)‖ ^ 2 := by ring
      _ ≤ (1 + 8 * ε) * ‖(g' : BisectorMatrix)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hprod (sq_nonneg _)
  refine ⟨?_, hupper u v g hu hv⟩
  have hback := hupper u⁻¹ v⁻¹ (u * g * v)
    (by rwa [bisectorFrobeniusSq_inv]) (by rwa [bisectorFrobeniusSq_inv])
  rw [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right] at hback
  have hpos : 0 ≤ bisectorFrobeniusSq (u * g * v) := by
    rw [bisectorFrobeniusSq_eq_norm_sq]; positivity
  have hpos_g : 0 ≤ bisectorFrobeniusSq g := by
    rw [bisectorFrobeniusSq_eq_norm_sq]; positivity
  by_cases h1 : 0 ≤ 1 - 8 * ε
  · calc (1 - 8 * ε) * bisectorFrobeniusSq g
        ≤ (1 - 8 * ε) * ((1 + 8 * ε) * bisectorFrobeniusSq (u * g * v)) :=
          mul_le_mul_of_nonneg_left hback h1
      _ = (1 - 64 * ε ^ 2) * bisectorFrobeniusSq (u * g * v) := by ring
      _ ≤ 1 * bisectorFrobeniusSq (u * g * v) :=
          mul_le_mul_of_nonneg_right (by nlinarith) hpos
      _ = bisectorFrobeniusSq (u * g * v) := one_mul _
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h1) hpos_g).trans hpos

/-- Multiplicative Frobenius stability on `spinSmallBall ε`. -/
theorem bisectorFrobeniusSq_smallBall_stable {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    {u v : BKSpinGroup} (hu : u ∈ spinSmallBall ε) (hv : v ∈ spinSmallBall ε)
    (g : BKSpinGroup) :
    (1 - 80 * ε) * bisectorFrobeniusSq g ≤ bisectorFrobeniusSq (u * g * v) ∧
      bisectorFrobeniusSq (u * g * v) ≤ (1 + 80 * ε) * bisectorFrobeniusSq g := by
  have hpow : (1 + 2 * ε) ^ 4 ≤ 1 + 80 * ε := by
    have h2 : ε ^ 2 ≤ ε := (pow_le_pow_of_le_one hε0 hε1 (by decide : 1 ≤ 2)).trans_eq (pow_one _)
    have h3 : ε ^ 3 ≤ ε := (pow_le_pow_of_le_one hε0 hε1 (by decide : 1 ≤ 3)).trans_eq (pow_one _)
    have h4 : ε ^ 4 ≤ ε := (pow_le_pow_of_le_one hε0 hε1 (by decide : 1 ≤ 4)).trans_eq (pow_one _)
    linarith
  have hnn (m : BKSpinGroup) : 0 ≤ bisectorFrobeniusSq m := by
    rw [bisectorFrobeniusSq_eq_norm_sq]; positivity
  have hup : bisectorFrobeniusSq (u * g * v) ≤ (1 + 80 * ε) * bisectorFrobeniusSq g :=
    (spin_translate_sq_le hε0 hu hv g).trans (mul_le_mul_of_nonneg_right hpow (hnn g))
  have hback : bisectorFrobeniusSq g ≤ (1 + 80 * ε) * bisectorFrobeniusSq (u * g * v) := by
    have hh := spin_translate_sq_le hε0 (spinSmallBall_inv hε0 hu) (spinSmallBall_inv hε0 hv)
      (u * g * v)
    rw [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right hpow (hnn _))
  refine ⟨?_, hup⟩
  nlinarith [hnn (u * g * v)]

private lemma bisectorCartan_diag_sq (t : ℝ) :
    bisectorCartanDiagonal t * bisectorCartanDiagonal t =
      (Real.exp t : ℂ) • (!![1, 0; 0, 0] : BisectorMatrix) +
        (Real.exp (-t) : ℂ) • (1 - !![1, 0; 0, 0] : BisectorMatrix) := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bisectorCartanDiagonal, Matrix.mul_apply, Fin.sum_univ_two]
  · rw [← Complex.exp_add]; congr 1; ring
  · rw [← Complex.exp_add]; congr 1; ring

private lemma bisectorCartan_diag_herm (t : ℝ) :
    (bisectorCartanDiagonal t)ᴴ = bisectorCartanDiagonal t := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bisectorCartanDiagonal, Matrix.conjTranspose_apply, ← Complex.exp_conj, map_ofNat]

private lemma bisectorCartan_left_gram (A : BisectorCartan) {g : BKSpinGroup}
    (hp : 0 < A.radial g) :
    (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ =
      (Real.exp (A.radial g) : ℂ) • spinLine (A.left g) +
        (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.left g)) := by
  let L := bisectorEulerSection (A.left g)
  let R := bisectorEulerSection (A.right g)
  let D := bisectorCartanDiagonal (A.radial g)
  let T := bisectorTwistDiagonal (A.twist g)
  have hL := bisectorEulerSection_unitary (A.left g)
  have hR := bisectorEulerSection_unitary (A.right g)
  have hT := bisector_twist_unitary (A.twist g)
  have h1 : (g : BisectorMatrix) * (g : BisectorMatrix)ᴴ = L * (D * D) * Lᴴ := by
    rw [A.decomposition g hp]
    calc (L * D * T * Rᴴ) * (L * D * T * Rᴴ)ᴴ
        = L * D * T * (Rᴴ * R) * Tᴴ * Dᴴ * Lᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = L * D * (T * Tᴴ) * Dᴴ * Lᴴ := by
          rw [hR.2, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = L * (D * D) * Lᴴ := by
          rw [hT.1, Matrix.mul_one, bisectorCartan_diag_herm]; simp only [Matrix.mul_assoc]; rfl
  rw [h1, bisectorCartan_diag_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hL.1, bisectorEulerSection_projector]

private lemma bisectorCartan_right_gram (A : BisectorCartan) {g : BKSpinGroup}
    (hp : 0 < A.radial g) :
    (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) =
      (Real.exp (A.radial g) : ℂ) • spinLine (A.right g) +
        (Real.exp (-A.radial g) : ℂ) • (1 - spinLine (A.right g)) := by
  let L := bisectorEulerSection (A.left g)
  let R := bisectorEulerSection (A.right g)
  let D := bisectorCartanDiagonal (A.radial g)
  let T := bisectorTwistDiagonal (A.twist g)
  have hL := bisectorEulerSection_unitary (A.left g)
  have hR := bisectorEulerSection_unitary (A.right g)
  have hT := bisector_twist_unitary (A.twist g)
  have hTD : Tᴴ * (D * D) * T = D * D := by
    have hcomm : Tᴴ * (D * D) = (D * D) * Tᴴ := by
      apply Matrix.ext; intro i j
      fin_cases i <;> fin_cases j <;>
        simp [T, D, bisectorTwistDiagonal, bisectorCartanDiagonal, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, mul_comm]
    rw [hcomm, Matrix.mul_assoc, hT.2, Matrix.mul_one]
  have h1 : (g : BisectorMatrix)ᴴ * (g : BisectorMatrix) = R * (D * D) * Rᴴ := by
    rw [A.decomposition g hp]
    calc (L * D * T * Rᴴ)ᴴ * (L * D * T * Rᴴ)
        = R * Tᴴ * Dᴴ * (Lᴴ * L) * D * T * Rᴴ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = R * (Tᴴ * (D * D) * T) * Rᴴ := by
          rw [hL.2, Matrix.mul_one, bisectorCartan_diag_herm]; simp only [Matrix.mul_assoc]; rfl
      _ = R * (D * D) * Rᴴ := by rw [hTD]
  rw [h1, bisectorCartan_diag_sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.smul_mul, bisectorEulerSection_projector,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hR.1, bisectorEulerSection_projector]

private lemma spinLine_dist_le_two_mul_norm (x y : BisectorSphere) :
    dist x y ≤ 2 * ‖spinLine x - spinLine y‖ := by
  have hsq : ‖spinLine x - spinLine y‖ ^ 2 = dist x y ^ 2 / 2 := by
    change ‖spinLine x - spinLine y‖ ^ 2 = dist x.val y.val ^ 2 / 2
    rw [spin_frob_norm_sq, PiLp.dist_sq_eq_of_L2]
    norm_num [spinLine, Fin.sum_univ_two, Fin.sum_univ_three, Matrix.sub_apply,
      Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
      dist_eq_norm, Real.norm_eq_abs, sq_abs]
    ring
  apply le_of_sq_le_sq _ (by positivity)
  nlinarith [sq_nonneg (dist x y)]

private lemma bisector_gram_approx_bound (t : ℝ) (ht : 0 ≤ t) (N : ℝ)
    (hN : N = Real.exp t + Real.exp (-t)) (x : BisectorSphere) (M : BisectorMatrix)
    (hM : M = (Real.exp t : ℂ) • spinLine x + (Real.exp (-t) : ℂ) • (1 - spinLine x)) :
    ‖(N : ℂ)⁻¹ • M - spinLine x‖ ≤ 10 / N := by
  have hNpos : 0 < N := by rw [hN]; positivity
  have hNne : (N : ℂ) ≠ 0 := by exact_mod_cast hNpos.ne'
  have hdiff : M - (N : ℂ) • spinLine x = (Real.exp (-t) : ℂ) • (1 - (2 : ℂ) • spinLine x) := by
    rw [hM, hN, Complex.ofReal_add]
    ext i j
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply]
    ring
  have h1 : ‖(1 : BisectorMatrix)‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [spin_frob_norm_sq]
    norm_num [Fin.sum_univ_two, Matrix.one_apply]
  have hnorm_rhs : ‖(1 : BisectorMatrix) - (2 : ℂ) • spinLine x‖ ≤ 10 := by
    calc ‖(1 : BisectorMatrix) - (2 : ℂ) • spinLine x‖
        ≤ ‖(1 : BisectorMatrix)‖ + ‖(2 : ℂ) • spinLine x‖ := norm_sub_le _ _
      _ = ‖(1 : BisectorMatrix)‖ + 2 * ‖spinLine x‖ := by rw [norm_smul]; norm_num
      _ ≤ 2 + 2 * 4 := add_le_add h1 (mul_le_mul_of_nonneg_left (spinLine_norm_le x) (by norm_num))
      _ = 10 := by norm_num
  have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hnum : ‖M - (N : ℂ) • spinLine x‖ ≤ 10 := by
    rw [hdiff, norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul hexp hnorm_rhs (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc ‖(N : ℂ)⁻¹ • M - spinLine x‖
      = ‖(N : ℂ)⁻¹ • (M - (N : ℂ) • spinLine x)‖ := by
        rw [smul_sub, smul_smul, inv_mul_cancel₀ hNne, one_smul]
    _ = N⁻¹ * ‖M - (N : ℂ) • spinLine x‖ := by
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hNpos.le]
    _ ≤ N⁻¹ * 10 := mul_le_mul_of_nonneg_left hnum (inv_nonneg.mpr hNpos.le)
    _ = 10 / N := by ring

private lemma bisector_left_gram_approx (A : BisectorCartan) {g : BKSpinGroup}
    (hg : 2 < bisectorFrobeniusSq g) :
    ‖(bisectorFrobeniusSq g : ℂ)⁻¹ • ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ) -
      spinLine (A.left g)‖ ≤ 10 / bisectorFrobeniusSq g := by
  have hp := bisector_radial_pos_of_two_lt_frob A hg
  have hN : bisectorFrobeniusSq g = Real.exp (A.radial g) + Real.exp (-A.radial g) := by
    rw [spin_cartan_height A g hp (bisectorEulerSection_unitary _).2
      (bisectorEulerSection_unitary _).2, pow_two, pow_two, ← Real.exp_add, ← Real.exp_add,
      add_halves, show -(A.radial g) / 2 + -(A.radial g) / 2 = -A.radial g by ring]
  exact bisector_gram_approx_bound (A.radial g) hp.le (bisectorFrobeniusSq g) hN (A.left g) _
    (bisectorCartan_left_gram A hp)

private lemma bisector_right_gram_approx (A : BisectorCartan) {g : BKSpinGroup}
    (hg : 2 < bisectorFrobeniusSq g) :
    ‖(bisectorFrobeniusSq g : ℂ)⁻¹ • ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix)) -
      spinLine (A.right g)‖ ≤ 10 / bisectorFrobeniusSq g := by
  have hp := bisector_radial_pos_of_two_lt_frob A hg
  have hN : bisectorFrobeniusSq g = Real.exp (A.radial g) + Real.exp (-A.radial g) := by
    rw [spin_cartan_height A g hp (bisectorEulerSection_unitary _).2
      (bisectorEulerSection_unitary _).2, pow_two, pow_two, ← Real.exp_add, ← Real.exp_add,
      add_halves, show -(A.radial g) / 2 + -(A.radial g) / 2 = -A.radial g by ring]
  exact bisector_gram_approx_bound (A.radial g) hp.le (bisectorFrobeniusSq g) hN (A.right g) _
    (bisectorCartan_right_gram A hp)

private lemma bisector_gram_diff_bound {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 160)
    (U G V : BisectorMatrix) (hU : ‖U - 1‖ ≤ 2 * ε) (hV : ‖V - 1‖ ≤ 2 * ε)
    (hG : 0 < ‖G‖)
    (hNlow : (1 - 80 * ε) * ‖G‖ ^ 2 ≤ ‖U * G * V‖ ^ 2)
    (hNup : ‖U * G * V‖ ^ 2 ≤ (1 + 80 * ε) * ‖G‖ ^ 2) :
    ‖((‖U * G * V‖ ^ 2 : ℝ) : ℂ)⁻¹ • ((U * G * V) * (U * G * V)ᴴ) -
      ((‖G‖ ^ 2 : ℝ) : ℂ)⁻¹ • (G * Gᴴ)‖ ≤ 260 * ε := by
  have hN1pos : 0 < ‖G‖ ^ 2 := sq_pos_of_pos hG
  have hN2ge : ‖G‖ ^ 2 / 2 ≤ ‖U * G * V‖ ^ 2 := by nlinarith
  have hN2pos : 0 < ‖U * G * V‖ ^ 2 := by linarith
  have h1 : ‖(1 : BisectorMatrix)‖ ≤ 2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [spin_frob_norm_sq]; norm_num [Fin.sum_univ_two, Matrix.one_apply]
  have hUnorm : ‖U‖ ≤ 3 := by
    have := norm_le_norm_sub_add U (1 : BisectorMatrix); linarith
  have hEv : ‖V * Vᴴ - 1‖ ≤ 8 * ε := by
    have hEq : V * Vᴴ - 1 = (V - 1) + (V - 1)ᴴ + (V - 1) * (V - 1)ᴴ := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]; abel
    rw [hEq]
    have hmul : ‖(V - 1) * (V - 1)ᴴ‖ ≤ 4 * ε ^ 2 := by
      refine (Matrix.frobenius_norm_mul _ _).trans ?_
      rw [bisector_frob_conjTranspose]
      exact (mul_le_mul hV hV (norm_nonneg _) (by linarith)).trans_eq (by ring)
    have hch : ‖(V - 1)ᴴ‖ ≤ 2 * ε := by rwa [bisector_frob_conjTranspose]
    have h12 : ‖(V - 1) + (V - 1)ᴴ + (V - 1) * (V - 1)ᴴ‖ ≤
        ‖V - 1‖ + ‖(V - 1)ᴴ‖ + 4 * ε ^ 2 :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) hmul)
    nlinarith
  let M : BisectorMatrix := G * (V * Vᴴ) * Gᴴ
  have hMG : ‖M - G * Gᴴ‖ ≤ 8 * ε * ‖G‖ ^ 2 := by
    have hEq : M - G * Gᴴ = G * (V * Vᴴ - 1) * Gᴴ := by
      simp [M, Matrix.mul_sub, Matrix.sub_mul]
    rw [hEq]
    calc ‖G * (V * Vᴴ - 1) * Gᴴ‖
        ≤ ‖G * (V * Vᴴ - 1)‖ * ‖Gᴴ‖ := Matrix.frobenius_norm_mul _ _
      _ ≤ (‖G‖ * ‖V * Vᴴ - 1‖) * ‖G‖ := by
          rw [bisector_frob_conjTranspose]
          exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
      _ ≤ (‖G‖ * (8 * ε)) * ‖G‖ := by
          gcongr
      _ = 8 * ε * ‖G‖ ^ 2 := by ring
  have hMnorm : ‖M‖ ≤ 2 * ‖G‖ ^ 2 := by
    have hGG : ‖G * Gᴴ‖ ≤ ‖G‖ ^ 2 := by
      refine (Matrix.frobenius_norm_mul _ _).trans_eq ?_
      rw [bisector_frob_conjTranspose, pow_two]
    have htri := norm_le_norm_sub_add M (G * Gᴴ)
    nlinarith
  have hUM : ‖U * M * Uᴴ - M‖ ≤ 16 * ε * ‖G‖ ^ 2 := by
    have hEq : U * M * Uᴴ - M = (U - 1) * M * Uᴴ + M * (U - 1)ᴴ := by
      simp [Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub]
    rw [hEq]
    have ht1 : ‖(U - 1) * M * Uᴴ‖ ≤ 12 * ε * ‖G‖ ^ 2 := by
      calc ‖(U - 1) * M * Uᴴ‖
          ≤ ‖(U - 1) * M‖ * ‖Uᴴ‖ := Matrix.frobenius_norm_mul _ _
        _ ≤ (‖U - 1‖ * ‖M‖) * ‖U‖ := by
            rw [bisector_frob_conjTranspose]
            exact mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul _ _) (norm_nonneg _)
        _ ≤ (2 * ε * (2 * ‖G‖ ^ 2)) * 3 := by gcongr
        _ = 12 * ε * ‖G‖ ^ 2 := by ring
    have ht2 : ‖M * (U - 1)ᴴ‖ ≤ 4 * ε * ‖G‖ ^ 2 := by
      calc ‖M * (U - 1)ᴴ‖
          ≤ ‖M‖ * ‖(U - 1)ᴴ‖ := Matrix.frobenius_norm_mul _ _
        _ = ‖M‖ * ‖U - 1‖ := by rw [bisector_frob_conjTranspose]
        _ ≤ (2 * ‖G‖ ^ 2) * (2 * ε) := by gcongr
        _ = 4 * ε * ‖G‖ ^ 2 := by ring
    exact (norm_add_le _ _).trans (by linarith)
  have hgram : ‖(U * G * V) * (U * G * V)ᴴ - G * Gᴴ‖ ≤ 24 * ε * ‖G‖ ^ 2 := by
    have hEq : (U * G * V) * (U * G * V)ᴴ = U * M * Uᴴ := by
      simp [M, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    calc ‖U * M * Uᴴ - G * Gᴴ‖
        = ‖(U * M * Uᴴ - M) + (M - G * Gᴴ)‖ := by abel_nf
      _ ≤ ‖U * M * Uᴴ - M‖ + ‖M - G * Gᴴ‖ := norm_add_le _ _
      _ ≤ 24 * ε * ‖G‖ ^ 2 := by linarith
  have hsplit : ((‖U * G * V‖ ^ 2 : ℝ) : ℂ)⁻¹ • ((U * G * V) * (U * G * V)ᴴ) -
      ((‖G‖ ^ 2 : ℝ) : ℂ)⁻¹ • (G * Gᴴ) =
      ((‖U * G * V‖ ^ 2 : ℝ) : ℂ)⁻¹ • ((U * G * V) * (U * G * V)ᴴ - G * Gᴴ) +
        (((‖U * G * V‖ ^ 2 : ℝ)⁻¹ - (‖G‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (G * Gᴴ) := by
    push_cast; rw [smul_sub, sub_smul]; abel
  rw [hsplit]
  have hterm1 : ‖((‖U * G * V‖ ^ 2 : ℝ) : ℂ)⁻¹ • ((U * G * V) * (U * G * V)ᴴ - G * Gᴴ)‖ ≤
      48 * ε := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hN2pos.le]
    have hinv : (‖U * G * V‖ ^ 2)⁻¹ ≤ (‖G‖ ^ 2 / 2)⁻¹ := inv_anti₀ (by positivity) hN2ge
    calc (‖U * G * V‖ ^ 2)⁻¹ * ‖(U * G * V) * (U * G * V)ᴴ - G * Gᴴ‖
        ≤ (‖G‖ ^ 2 / 2)⁻¹ * (24 * ε * ‖G‖ ^ 2) :=
          mul_le_mul hinv hgram (norm_nonneg _) (by positivity)
      _ = 48 * ε := by field_simp [hN1pos.ne']; ring
  have hterm2 : ‖(((‖U * G * V‖ ^ 2 : ℝ)⁻¹ - (‖G‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) • (G * Gᴴ)‖ ≤
      160 * ε := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have habs : |(‖U * G * V‖ ^ 2)⁻¹ - (‖G‖ ^ 2)⁻¹| ≤ 160 * ε / ‖G‖ ^ 2 := by
      have hdiff : (‖U * G * V‖ ^ 2)⁻¹ - (‖G‖ ^ 2)⁻¹ =
          (‖G‖ ^ 2 - ‖U * G * V‖ ^ 2) / (‖U * G * V‖ ^ 2 * ‖G‖ ^ 2) := by
        rw [eq_div_iff (mul_ne_zero hN2pos.ne' hN1pos.ne'), sub_mul, ← mul_assoc,
          inv_mul_cancel₀ hN2pos.ne', one_mul, mul_left_comm, inv_mul_cancel₀ hN1pos.ne', mul_one]
      rw [hdiff, abs_div, abs_of_pos (mul_pos hN2pos hN1pos)]
      have hnum : |‖G‖ ^ 2 - ‖U * G * V‖ ^ 2| ≤ 80 * ε * ‖G‖ ^ 2 :=
        abs_le.mpr ⟨by nlinarith, by nlinarith⟩
      calc |‖G‖ ^ 2 - ‖U * G * V‖ ^ 2| / (‖U * G * V‖ ^ 2 * ‖G‖ ^ 2)
          ≤ (80 * ε * ‖G‖ ^ 2) / ((‖G‖ ^ 2 / 2) * ‖G‖ ^ 2) := by
            gcongr
        _ = 160 * ε / ‖G‖ ^ 2 := by field_simp [hN1pos.ne']; ring
    have hGG : ‖G * Gᴴ‖ ≤ ‖G‖ ^ 2 := by
      refine (Matrix.frobenius_norm_mul _ _).trans_eq ?_
      rw [bisector_frob_conjTranspose, pow_two]
    calc |(‖U * G * V‖ ^ 2)⁻¹ - (‖G‖ ^ 2)⁻¹| * ‖G * Gᴴ‖
        ≤ (160 * ε / ‖G‖ ^ 2) * ‖G‖ ^ 2 :=
          mul_le_mul habs hGG (norm_nonneg _) (by positivity)
      _ = 160 * ε := by field_simp [hN1pos.ne']
  exact (norm_add_le _ _).trans (by linarith)

private lemma bisector_frob_gt_two_of_smallBall {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 160)
    {u v g : BKSpinGroup} (hu : u ∈ spinSmallBall ε) (hv : v ∈ spinSmallBall ε)
    (hg : 4 ≤ bisectorFrobeniusSq g) :
    2 < bisectorFrobeniusSq (u * g * v) := by
  have hback := spin_translate_sq_le hε0 (spinSmallBall_inv hε0 hu) (spinSmallBall_inv hε0 hv)
    (u * g * v)
  rw [← mul_assoc, inv_mul_cancel_left, mul_inv_cancel_right] at hback
  have hpow : (1 + 2 * ε) ^ 4 ≤ (3 / 2 : ℝ) := by
    have h1 : 1 + 2 * ε ≤ 81 / 80 := by linarith
    have h2 : (1 + 2 * ε) ^ 4 ≤ (81 / 80 : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by linarith) h1 4
    linarith [show (81 / 80 : ℝ) ^ 4 ≤ 3 / 2 by norm_num]
  have hnn : 0 ≤ bisectorFrobeniusSq (u * g * v) := by
    rw [bisectorFrobeniusSq_eq_norm_sq]; positivity
  have h3 : bisectorFrobeniusSq g ≤ (3 / 2) * bisectorFrobeniusSq (u * g * v) :=
    hback.trans (mul_le_mul_of_nonneg_right hpow hnn)
  linarith

/-- Angular Lipschitz stability for `A.left` under two-sided `spinSmallBall ε` perturbations. -/
theorem bisectorCartan_left_lipschitz (A : BisectorCartan) {ε : ℝ} (hε : 0 ≤ ε)
    {u v g : BKSpinGroup} (hu : u ∈ spinSmallBall ε) (hv : v ∈ spinSmallBall ε)
    (hg : 4 ≤ bisectorFrobeniusSq g) :
    dist (A.left (u * g * v)) (A.left g) ≤ 600 * (ε + (bisectorFrobeniusSq g)⁻¹) := by
  have hgpos : 0 < bisectorFrobeniusSq g := by linarith
  by_cases hsmall : ε ≤ 1 / 160
  · have hstab := bisectorFrobeniusSq_smallBall_stable hε (by linarith) hu hv g
    have hg' : 2 < bisectorFrobeniusSq (u * g * v) :=
      bisector_frob_gt_two_of_smallBall hε hsmall hu hv hg
    have ha1 := bisector_left_gram_approx A (by linarith : 2 < bisectorFrobeniusSq g)
    have ha2 := bisector_left_gram_approx A hg'
    have hGpos : 0 < ‖(g : BisectorMatrix)‖ := by
      have : 0 < ‖(g : BisectorMatrix)‖ ^ 2 := by rwa [← bisectorFrobeniusSq_eq_norm_sq]
      nlinarith [norm_nonneg (g : BisectorMatrix)]
    have hN1 : (‖((u * g * v : BKSpinGroup) : BisectorMatrix)‖ ^ 2) =
        bisectorFrobeniusSq (u * g * v) := (bisectorFrobeniusSq_eq_norm_sq _).symm
    have hN2 : (‖(g : BisectorMatrix)‖ ^ 2) = bisectorFrobeniusSq g :=
      (bisectorFrobeniusSq_eq_norm_sq _).symm
    have hgp := bisector_gram_diff_bound hε hsmall (u : BisectorMatrix) (g : BisectorMatrix)
      (v : BisectorMatrix) (spinSmallBall_frob hε hu) (spinSmallBall_frob hε hv) hGpos
      (by simpa only [← Matrix.SpecialLinearGroup.coe_mul, hN1, hN2] using hstab.1)
      (by simpa only [← Matrix.SpecialLinearGroup.coe_mul, hN1, hN2] using hstab.2)
    have hgp' : ‖(bisectorFrobeniusSq (u * g * v) : ℂ)⁻¹ •
        (((u * g * v : BKSpinGroup) : BisectorMatrix) *
          ((u * g * v : BKSpinGroup) : BisectorMatrix)ᴴ) -
        (bisectorFrobeniusSq g : ℂ)⁻¹ • ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ)‖ ≤
        260 * ε := by
      simpa only [← Matrix.SpecialLinearGroup.coe_mul, hN1, hN2] using hgp
    have hline : ‖spinLine (A.left (u * g * v)) - spinLine (A.left g)‖ ≤
        260 * ε + 10 / bisectorFrobeniusSq (u * g * v) + 10 / bisectorFrobeniusSq g := by
      let P1 := (bisectorFrobeniusSq (u * g * v) : ℂ)⁻¹ •
        (((u * g * v : BKSpinGroup) : BisectorMatrix) *
          ((u * g * v : BKSpinGroup) : BisectorMatrix)ᴴ)
      let P2 := (bisectorFrobeniusSq g : ℂ)⁻¹ • ((g : BisectorMatrix) * (g : BisectorMatrix)ᴴ)
      have heq : spinLine (A.left (u * g * v)) - spinLine (A.left g) =
          -(P1 - spinLine (A.left (u * g * v))) + (P1 - P2) + (P2 - spinLine (A.left g)) := by
        abel
      rw [heq]
      calc ‖-(P1 - spinLine (A.left (u * g * v))) + (P1 - P2) + (P2 - spinLine (A.left g))‖
          ≤ ‖-(P1 - spinLine (A.left (u * g * v))) + (P1 - P2)‖ + ‖P2 - spinLine (A.left g)‖ :=
            norm_add_le _ _
        _ ≤ ‖-(P1 - spinLine (A.left (u * g * v)))‖ + ‖P1 - P2‖ + ‖P2 - spinLine (A.left g)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖P1 - spinLine (A.left (u * g * v))‖ + ‖P1 - P2‖ + ‖P2 - spinLine (A.left g)‖ := by
            rw [norm_neg]
        _ ≤ _ := by linarith [ha1, ha2, hgp']
    have hinv2 : 10 / bisectorFrobeniusSq (u * g * v) ≤ 20 * (bisectorFrobeniusSq g)⁻¹ := by
      have hhalf : bisectorFrobeniusSq g / 2 ≤ bisectorFrobeniusSq (u * g * v) := by nlinarith
      calc 10 / bisectorFrobeniusSq (u * g * v)
          ≤ 10 / (bisectorFrobeniusSq g / 2) := by gcongr
        _ = 20 * (bisectorFrobeniusSq g)⁻¹ := by ring
    have hd := spinLine_dist_le_two_mul_norm (A.left (u * g * v)) (A.left g)
    have h10 : 10 / bisectorFrobeniusSq g = 10 * (bisectorFrobeniusSq g)⁻¹ := by ring
    have hinv_nn : 0 ≤ (bisectorFrobeniusSq g)⁻¹ := inv_nonneg.mpr hgpos.le
    linarith
  · have hbig : 1 / 160 < ε := lt_of_not_ge hsmall
    have hdist2 : dist (A.left (u * g * v)) (A.left g) ≤ 2 := by
      have h1 : dist (A.left (u * g * v)).val 0 = 1 := (A.left (u * g * v)).property
      have h2 : dist (A.left g).val 0 = 1 := (A.left g).property
      change dist (A.left (u * g * v)).val (A.left g).val ≤ 2
      linarith [dist_triangle_right (A.left (u * g * v)).val (A.left g).val 0]
    have hinv_nn : 0 ≤ (bisectorFrobeniusSq g)⁻¹ := inv_nonneg.mpr hgpos.le
    linarith

/-- Angular Lipschitz stability for `A.right` under two-sided `spinSmallBall ε` perturbations. -/
theorem bisectorCartan_right_lipschitz (A : BisectorCartan) {ε : ℝ} (hε : 0 ≤ ε)
    {u v g : BKSpinGroup} (hu : u ∈ spinSmallBall ε) (hv : v ∈ spinSmallBall ε)
    (hg : 4 ≤ bisectorFrobeniusSq g) :
    dist (A.right (u * g * v)) (A.right g) ≤ 600 * (ε + (bisectorFrobeniusSq g)⁻¹) := by
  have hgpos : 0 < bisectorFrobeniusSq g := by linarith
  by_cases hsmall : ε ≤ 1 / 160
  · have hstab := bisectorFrobeniusSq_smallBall_stable hε (by linarith) hu hv g
    have hg' : 2 < bisectorFrobeniusSq (u * g * v) :=
      bisector_frob_gt_two_of_smallBall hε hsmall hu hv hg
    have ha1 := bisector_right_gram_approx A (by linarith : 2 < bisectorFrobeniusSq g)
    have ha2 := bisector_right_gram_approx A hg'
    have hGpos : 0 < ‖(g : BisectorMatrix)ᴴ‖ := by
      rw [bisector_frob_conjTranspose]
      have : 0 < ‖(g : BisectorMatrix)‖ ^ 2 := by rwa [← bisectorFrobeniusSq_eq_norm_sq]
      nlinarith [norm_nonneg (g : BisectorMatrix)]
    have hU' : ‖(v : BisectorMatrix)ᴴ - 1‖ ≤ 2 * ε := by
      rw [show (v : BisectorMatrix)ᴴ - 1 = ((v : BisectorMatrix) - 1)ᴴ by simp,
        bisector_frob_conjTranspose]
      exact spinSmallBall_frob hε hv
    have hV' : ‖(u : BisectorMatrix)ᴴ - 1‖ ≤ 2 * ε := by
      rw [show (u : BisectorMatrix)ᴴ - 1 = ((u : BisectorMatrix) - 1)ᴴ by simp,
        bisector_frob_conjTranspose]
      exact spinSmallBall_frob hε hu
    have hprod : (v : BisectorMatrix)ᴴ * (g : BisectorMatrix)ᴴ * (u : BisectorMatrix)ᴴ =
        ((u * g * v : BKSpinGroup) : BisectorMatrix)ᴴ := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hN1 : ‖(v : BisectorMatrix)ᴴ * (g : BisectorMatrix)ᴴ * (u : BisectorMatrix)ᴴ‖ ^ 2 =
        bisectorFrobeniusSq (u * g * v) := by
      rw [hprod, bisector_frob_conjTranspose, ← bisectorFrobeniusSq_eq_norm_sq]
    have hN2 : ‖(g : BisectorMatrix)ᴴ‖ ^ 2 = bisectorFrobeniusSq g := by
      rw [bisector_frob_conjTranspose, ← bisectorFrobeniusSq_eq_norm_sq]
    have hgp := bisector_gram_diff_bound hε hsmall (v : BisectorMatrix)ᴴ (g : BisectorMatrix)ᴴ
      (u : BisectorMatrix)ᴴ hU' hV' hGpos
      (by rw [hN1, hN2]; exact hstab.1) (by rw [hN1, hN2]; exact hstab.2)
    have hgp' : ‖(bisectorFrobeniusSq (u * g * v) : ℂ)⁻¹ •
        (((u * g * v : BKSpinGroup) : BisectorMatrix)ᴴ *
          ((u * g * v : BKSpinGroup) : BisectorMatrix)) -
        (bisectorFrobeniusSq g : ℂ)⁻¹ • ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix))‖ ≤
        260 * ε := by
      rw [hN1, hN2, hprod] at hgp
      simp only [Matrix.conjTranspose_conjTranspose] at hgp
      exact hgp
    have hline : ‖spinLine (A.right (u * g * v)) - spinLine (A.right g)‖ ≤
        260 * ε + 10 / bisectorFrobeniusSq (u * g * v) + 10 / bisectorFrobeniusSq g := by
      let P1 := (bisectorFrobeniusSq (u * g * v) : ℂ)⁻¹ •
        (((u * g * v : BKSpinGroup) : BisectorMatrix)ᴴ *
          ((u * g * v : BKSpinGroup) : BisectorMatrix))
      let P2 := (bisectorFrobeniusSq g : ℂ)⁻¹ • ((g : BisectorMatrix)ᴴ * (g : BisectorMatrix))
      have heq : spinLine (A.right (u * g * v)) - spinLine (A.right g) =
          -(P1 - spinLine (A.right (u * g * v))) + (P1 - P2) + (P2 - spinLine (A.right g)) := by
        abel
      rw [heq]
      calc ‖-(P1 - spinLine (A.right (u * g * v))) + (P1 - P2) + (P2 - spinLine (A.right g))‖
          ≤ ‖-(P1 - spinLine (A.right (u * g * v))) + (P1 - P2)‖ + ‖P2 - spinLine (A.right g)‖ :=
            norm_add_le _ _
        _ ≤ ‖-(P1 - spinLine (A.right (u * g * v)))‖ + ‖P1 - P2‖ + ‖P2 - spinLine (A.right g)‖ :=
            add_le_add (norm_add_le _ _) le_rfl
        _ = ‖P1 - spinLine (A.right (u * g * v))‖ + ‖P1 - P2‖ + ‖P2 - spinLine (A.right g)‖ := by
            rw [norm_neg]
        _ ≤ _ := by linarith [ha1, ha2, hgp']
    have hinv2 : 10 / bisectorFrobeniusSq (u * g * v) ≤ 20 * (bisectorFrobeniusSq g)⁻¹ := by
      have hhalf : bisectorFrobeniusSq g / 2 ≤ bisectorFrobeniusSq (u * g * v) := by nlinarith
      calc 10 / bisectorFrobeniusSq (u * g * v)
          ≤ 10 / (bisectorFrobeniusSq g / 2) := by gcongr
        _ = 20 * (bisectorFrobeniusSq g)⁻¹ := by ring
    have hd := spinLine_dist_le_two_mul_norm (A.right (u * g * v)) (A.right g)
    have h10 : 10 / bisectorFrobeniusSq g = 10 * (bisectorFrobeniusSq g)⁻¹ := by ring
    have hinv_nn : 0 ≤ (bisectorFrobeniusSq g)⁻¹ := inv_nonneg.mpr hgpos.le
    linarith
  · have hbig : 1 / 160 < ε := lt_of_not_ge hsmall
    have hdist2 : dist (A.right (u * g * v)) (A.right g) ≤ 2 := by
      have h1 : dist (A.right (u * g * v)).val 0 = 1 := (A.right (u * g * v)).property
      have h2 : dist (A.right g).val 0 = 1 := (A.right g).property
      change dist (A.right (u * g * v)).val (A.right g).val ≤ 2
      linarith [dist_triangle_right (A.right (u * g * v)).val (A.right g).val 0]
    have hinv_nn : 0 ≤ (bisectorFrobeniusSq g)⁻¹ := inv_nonneg.mpr hgpos.le
    linarith

/-- Ambient ball in raw Euler coordinates. Pull the inverse endpoint set back
along the antipodal map when comparing to the discrete count. -/
def bisectorAmbientBall (A : BisectorCartan) (Φ Ψ : Set BisectorSphere) (T : ℝ) :
    Set BKSpinGroup :=
  {g | 0 < A.radial g ∧ A.left g ∈ Φ ∧ A.right g ∈ Ψ ∧ bisectorFrobeniusSq g < T}

theorem bisectorBall_fullArc_iff (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (Φ Ψ : Set BisectorSphere) (T : ℝ) (g : BKSpinGroup) :
    g ∈ bisectorBall Γ A Φ Ψ bisectorFullArc T ↔
      g ∈ Γ ∧ g ∈ bisectorAmbientBall A Φ (sphereNeg ⁻¹' Ψ) T := by
  constructor
  · rintro ⟨hg, hrad, hl, hr, _, hT⟩
    exact ⟨hg, hrad, hl, hr, hT⟩
  · rintro ⟨hg, hrad, hl, hr, hT⟩
    refine ⟨hg, hrad, hl, hr, ?_, hT⟩
    refine ⟨0, ?_⟩
    simpa [bisectorFullArc] using A.twist_range g

/-- Upper Margulis-thickening inclusion for `bisectorAmbientBall` on the large-radius region. -/
theorem bisectorAmbientBall_thick_upper (A : BisectorCartan)
    {ε R₀ T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 160) (hR₀ : 4 ≤ R₀)
    {x y : BisectorSphere} {r u : ℝ} {h₁ h₂ g : BKSpinGroup}
    (hh₁ : h₁ ∈ spinSmallBall ε) (hh₂ : h₂ ∈ spinSmallBall ε)
    (hgR : R₀ ≤ bisectorFrobeniusSq g)
    (hg : g ∈ bisectorAmbientBall A (bisectorCap x r) (bisectorCap y u) T) :
    h₁ * g * h₂ ∈ bisectorAmbientBall A
      (bisectorCap x (r + 600 * (ε + R₀⁻¹)))
      (bisectorCap y (u + 600 * (ε + R₀⁻¹)))
      ((1 + 80 * ε) * T) := by
  have hg4 : 4 ≤ bisectorFrobeniusSq g := hR₀.trans hgR
  have hstab := bisectorFrobeniusSq_smallBall_stable hε0 (by linarith) hh₁ hh₂ g
  have hfrob : 2 < bisectorFrobeniusSq (h₁ * g * h₂) :=
    bisector_frob_gt_two_of_smallBall hε0 hε1 hh₁ hh₂ hg4
  have hinv : (bisectorFrobeniusSq g)⁻¹ ≤ R₀⁻¹ := inv_anti₀ (by linarith) hgR
  have hL := bisectorCartan_left_lipschitz A hε0 hh₁ hh₂ hg4
  have hR := bisectorCartan_right_lipschitz A hε0 hh₁ hh₂ hg4
  refine ⟨bisector_radial_pos_of_two_lt_frob A hfrob, ?_, ?_, ?_⟩
  · change dist (A.left (h₁ * g * h₂)) x < r + 600 * (ε + R₀⁻¹)
    have hx : dist (A.left g) x < r := hg.2.1
    have htri := dist_triangle (A.left (h₁ * g * h₂)) (A.left g) x
    linarith
  · change dist (A.right (h₁ * g * h₂)) y < u + 600 * (ε + R₀⁻¹)
    have hy : dist (A.right g) y < u := hg.2.2.1
    have htri := dist_triangle (A.right (h₁ * g * h₂)) (A.right g) y
    linarith
  · have hT : bisectorFrobeniusSq g < T := hg.2.2.2
    have hpos : 0 < 1 + 80 * ε := by linarith
    nlinarith

/-- Lower Margulis-thickening inclusion for `bisectorAmbientBall` on the large-radius region. -/
theorem bisectorAmbientBall_thick_lower (A : BisectorCartan)
    {ε R₀ T : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 160) (hR₀ : 4 ≤ R₀)
    {x y : BisectorSphere} {r u : ℝ} {h₁ h₂ g : BKSpinGroup}
    (hh₁ : h₁ ∈ spinSmallBall ε) (hh₂ : h₂ ∈ spinSmallBall ε)
    (hgR : R₀ ≤ bisectorFrobeniusSq g)
    (hg : h₁ * g * h₂ ∈ bisectorAmbientBall A
      (bisectorCap x (r - 600 * (ε + R₀⁻¹)))
      (bisectorCap y (u - 600 * (ε + R₀⁻¹)))
      ((1 - 80 * ε) * T)) :
    g ∈ bisectorAmbientBall A (bisectorCap x r) (bisectorCap y u) T := by
  have hg4 : 4 ≤ bisectorFrobeniusSq g := hR₀.trans hgR
  have hstab := bisectorFrobeniusSq_smallBall_stable hε0 (by linarith) hh₁ hh₂ g
  have hinv : (bisectorFrobeniusSq g)⁻¹ ≤ R₀⁻¹ := inv_anti₀ (by linarith) hgR
  have hL := bisectorCartan_left_lipschitz A hε0 hh₁ hh₂ hg4
  have hR := bisectorCartan_right_lipschitz A hε0 hh₁ hh₂ hg4
  refine ⟨bisector_radial_pos_of_two_lt_frob A (by linarith), ?_, ?_, ?_⟩
  · change dist (A.left g) x < r
    have hx : dist (A.left (h₁ * g * h₂)) x < r - 600 * (ε + R₀⁻¹) := hg.2.1
    have htri := dist_triangle (A.left g) (A.left (h₁ * g * h₂)) x
    rw [dist_comm (A.left g) (A.left (h₁ * g * h₂))] at htri
    linarith
  · change dist (A.right g) y < u
    have hy : dist (A.right (h₁ * g * h₂)) y < u - 600 * (ε + R₀⁻¹) := hg.2.2.1
    have htri := dist_triangle (A.right g) (A.right (h₁ * g * h₂)) y
    rw [dist_comm (A.right g) (A.right (h₁ * g * h₂))] at htri
    linarith
  · have hT : bisectorFrobeniusSq (h₁ * g * h₂) < (1 - 80 * ε) * T := hg.2.2.2
    have hpos : 0 < 1 - 80 * ε := by linarith
    nlinarith

/-- Two-sided smoothed indicator obtained by convolving a set indicator with `bkSmallBump μ ε`. -/
def bisectorSmoothedIndicator (μ : Measure BKSpinGroup) (ε : ℝ)
    (S : Set BKSpinGroup) (g : BKSpinGroup) : ℝ :=
  ∫ h₁, ∫ h₂, bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ *
    S.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) ∂μ ∂μ

private lemma integral_le_of_nonneg_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hg : Integrable g μ) (hf0 : ∀ x, 0 ≤ f x) (hle : ∀ x, f x ≤ g x) :
    (∫ x, f x ∂μ) ≤ ∫ x, g x ∂μ := by
  by_cases hf : Integrable f μ
  · exact integral_mono hf hg hle
  · rw [integral_undef hf]
    exact integral_nonneg fun x => (hf0 x).trans (hle x)

/-- Exact Margulis-thickening sandwich: on `{g | R₀ ≤ bisectorFrobeniusSq g}`, the sharp
indicator of `bisectorAmbientBall` (and hence `bisectorBall ... bisectorFullArc`) is
sandwiched between the `±O(ε + R₀⁻¹)`-thickened smoothed indicators. -/
theorem bisectorBall_margulis_sandwich (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (A : BisectorCartan) {ε R₀ T : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 160) (hR₀ : 4 ≤ R₀)
    (x y : BisectorSphere) (r u : ℝ) {g : BKSpinGroup} (hgR : R₀ ≤ bisectorFrobeniusSq g) :
    let δA := 600 * (ε + R₀⁻¹)
    let δR := 80 * ε
    let S := bisectorAmbientBall A (bisectorCap x r) (bisectorCap y u) T
    let Sminus := bisectorAmbientBall A (bisectorCap x (r - δA)) (bisectorCap y (u - δA))
      ((1 - δR) * T)
    let Splus := bisectorAmbientBall A (bisectorCap x (r + δA)) (bisectorCap y (u + δA))
      ((1 + δR) * T)
    bisectorSmoothedIndicator μ ε Sminus g ≤ S.indicator (fun _ => (1 : ℝ)) g ∧
      S.indicator (fun _ => (1 : ℝ)) g ≤ bisectorSmoothedIndicator μ ε Splus g := by
  intro δA δR S Sminus Splus
  have hεle1 : ε ≤ 1 := by linarith
  have hbnn (h : BKSpinGroup) : 0 ≤ bkSmallBump μ ε h := bkSmallBump_nonneg μ hε0 hεle1 h
  have hbint : Integrable (bkSmallBump μ ε) μ := bkSmallBump_integrable μ hε0
  have hbone : ∫ h, bkSmallBump μ ε h ∂μ = 1 := bkSmallBump_integral_eq_one μ hε0 hεle1
  have hbound_one (Q : Set BKSpinGroup) : bisectorSmoothedIndicator μ ε Q g ≤ 1 := by
    have hinner (h₁ : BKSpinGroup) :
        (∫ h₂, bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ *
          Q.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) ∂μ) ≤ bkSmallBump μ ε h₁ := by
      have hle (h₂ : BKSpinGroup) :
          bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ *
            Q.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) ≤
            bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ := by
        have hind : Q.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) ≤ 1 := by
          by_cases hq : h₁ * g * h₂ ∈ Q <;> simp [hq]
        exact mul_le_of_le_one_right (mul_nonneg (hbnn h₁) (hbnn h₂)) hind
      have h0 (h₂ : BKSpinGroup) :
          0 ≤ bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ *
            Q.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) := by
        have hind : 0 ≤ Q.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) _
        exact mul_nonneg (mul_nonneg (hbnn h₁) (hbnn h₂)) hind
      calc _ ≤ ∫ h₂, bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ ∂μ :=
              integral_le_of_nonneg_le (hbint.const_mul _) h0 hle
        _ = bkSmallBump μ ε h₁ * ∫ h₂, bkSmallBump μ ε h₂ ∂μ := integral_const_mul _ _
        _ = bkSmallBump μ ε h₁ := by rw [hbone, mul_one]
    have houter0 (h₁ : BKSpinGroup) :
        0 ≤ ∫ h₂, bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ *
          Q.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) ∂μ :=
      integral_nonneg fun h₂ => mul_nonneg (mul_nonneg (hbnn h₁) (hbnn h₂))
        (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    calc bisectorSmoothedIndicator μ ε Q g
        ≤ ∫ h₁, bkSmallBump μ ε h₁ ∂μ := integral_le_of_nonneg_le hbint houter0 hinner
      _ = 1 := hbone
  by_cases hgS : g ∈ S
  · rw [Set.indicator_of_mem hgS]
    refine ⟨hbound_one Sminus, ?_⟩
    have heq : bisectorSmoothedIndicator μ ε Splus g = 1 := by
      have hpt (h₁ h₂ : BKSpinGroup) :
          bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ *
            Splus.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) =
            bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ := by
        by_cases h1 : bkSmallBump μ ε h₁ = 0
        · simp [h1]
        · by_cases h2 : bkSmallBump μ ε h₂ = 0
          · simp [h2]
          · have hm : h₁ * g * h₂ ∈ Splus :=
              bisectorAmbientBall_thick_upper A hε0.le hε1 hR₀
                (bkSmallBump_support_smallBall μ hε0 h1)
                (bkSmallBump_support_smallBall μ hε0 h2) hgR hgS
            simp [Set.indicator_of_mem hm]
      simp_rw [bisectorSmoothedIndicator, hpt, integral_const_mul, hbone, mul_one]
      exact hbone
    linarith
  · rw [Set.indicator_of_notMem hgS]
    refine ⟨?_, ?_⟩
    · have hpt (h₁ h₂ : BKSpinGroup) :
          bkSmallBump μ ε h₁ * bkSmallBump μ ε h₂ *
            Sminus.indicator (fun _ => (1 : ℝ)) (h₁ * g * h₂) = 0 := by
        by_cases h1 : bkSmallBump μ ε h₁ = 0
        · simp [h1]
        · by_cases h2 : bkSmallBump μ ε h₂ = 0
          · simp [h2]
          · have hnm : h₁ * g * h₂ ∉ Sminus := fun hm =>
              hgS (bisectorAmbientBall_thick_lower A hε0.le hε1 hR₀
                (bkSmallBump_support_smallBall μ hε0 h1)
                (bkSmallBump_support_smallBall μ hε0 h2) hgR hm)
            simp [Set.indicator_of_notMem hnm]
      simp [bisectorSmoothedIndicator, hpt]
    · exact integral_nonneg fun h₁ => integral_nonneg fun h₂ =>
        mul_nonneg (mul_nonneg (hbnn h₁) (hbnn h₂))
          (Set.indicator_nonneg (fun _ _ => zero_le_one) _)

/-- Cap boundary thickening bound controlled by `bisectorCapBoundaryBound ν D κ`. -/
theorem bisectorCap_thickening_bound (ν : Measure BisectorSphere) [IsFiniteMeasure ν]
    {D κ : ℝ} {x : BisectorSphere} {r h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hb : bisectorCapBoundaryBound ν D κ x r) :
    (ν (bisectorCap x (r + h))).toReal - (ν (bisectorCap x (r - h))).toReal ≤ D * h ^ κ ∧
      |(ν (bisectorCap x (r + h))).toReal - (ν (bisectorCap x r)).toReal| ≤ D * h ^ κ ∧
      |(ν (bisectorCap x (r - h))).toReal - (ν (bisectorCap x r)).toReal| ≤ D * h ^ κ := by
  have hsub1 : bisectorCap x (r - h) ⊆ bisectorCap x r := fun y hy => by
    change dist y x < r; change dist y x < r - h at hy; linarith
  have hsub2 : bisectorCap x r ⊆ bisectorCap x (r + h) := fun y hy => by
    change dist y x < r + h; change dist y x < r at hy; linarith
  have hsub12 : bisectorCap x (r - h) ⊆ bisectorCap x (r + h) := hsub1.trans hsub2
  have hm1 : (ν (bisectorCap x (r - h))).toReal ≤ (ν (bisectorCap x r)).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub1)
  have hm2 : (ν (bisectorCap x r)).toReal ≤ (ν (bisectorCap x (r + h))).toReal :=
    ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub2)
  have hdiff_sub : bisectorCap x (r + h) \ bisectorCap x (r - h) ⊆ {y | |dist y x - r| ≤ h} := by
    intro y ⟨hy1, hy2⟩
    change dist y x < r + h at hy1
    have hy2' : r - h ≤ dist y x := le_of_not_gt hy2
    change |dist y x - r| ≤ h
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hmeas_minus : MeasurableSet (bisectorCap x (r - h)) := Metric.isOpen_ball.measurableSet
  have hdiff_le : (ν (bisectorCap x (r + h))).toReal - (ν (bisectorCap x (r - h))).toReal ≤
      D * h ^ κ := by
    have hsplit : ν (bisectorCap x (r + h)) =
        ν (bisectorCap x (r + h) \ bisectorCap x (r - h)) + ν (bisectorCap x (r - h)) :=
      (measure_inter_add_sdiff (bisectorCap x (r + h)) hmeas_minus).symm.trans
        (by rw [Set.inter_eq_right.mpr hsub12, add_comm])
    have htr : (ν (bisectorCap x (r + h))).toReal =
        (ν (bisectorCap x (r + h) \ bisectorCap x (r - h))).toReal +
          (ν (bisectorCap x (r - h))).toReal := by
      rw [hsplit, ENNReal.toReal_add (measure_ne_top ν _) (measure_ne_top ν _)]
    have hmon := ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hdiff_sub)
    linarith [hb h hh0 hh1]
  refine ⟨hdiff_le, ?_, ?_⟩
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith

/-- Product cap-mass thickening error for pairs of caps under `bisectorCapBoundaryBound`. -/
theorem bisectorCap_prod_thickening_bound (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    {D κ : ℝ} {x y : BisectorSphere} {r u h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hbx : bisectorCapBoundaryBound ν D κ x r) (hby : bisectorCapBoundaryBound ν D κ y u) :
    |(ν (bisectorCap x (r + h))).toReal * (ν (bisectorCap y (u + h))).toReal -
      (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal| ≤ 2 * D * h ^ κ ∧
    |(ν (bisectorCap x (r - h))).toReal * (ν (bisectorCap y (u - h))).toReal -
      (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal| ≤ 2 * D * h ^ κ := by
  have hprob (S : Set BisectorSphere) : 0 ≤ (ν S).toReal ∧ (ν S).toReal ≤ 1 :=
    ⟨ENNReal.toReal_nonneg, by
      simpa [measure_univ] using ENNReal.toReal_mono (measure_ne_top ν _)
        (measure_mono (Set.subset_univ S))⟩
  have hprod (a₁ a₂ b₁ b₂ : ℝ) (ha : |a₁ - a₂| ≤ D * h ^ κ) (hb : |b₁ - b₂| ≤ D * h ^ κ)
      (ha1 : 0 ≤ a₁ ∧ a₁ ≤ 1) (hb2 : 0 ≤ b₂ ∧ b₂ ≤ 1) :
      |a₁ * b₁ - a₂ * b₂| ≤ 2 * D * h ^ κ := by
    have heq : a₁ * b₁ - a₂ * b₂ = a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂ := by ring
    rw [heq]
    calc |a₁ * (b₁ - b₂) + (a₁ - a₂) * b₂|
        ≤ |a₁ * (b₁ - b₂)| + |(a₁ - a₂) * b₂| := abs_add_le _ _
      _ = a₁ * |b₁ - b₂| + |a₁ - a₂| * b₂ := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha1.1, abs_of_nonneg hb2.1]
      _ ≤ 1 * (D * h ^ κ) + (D * h ^ κ) * 1 := by
          have hnn : 0 ≤ D * h ^ κ := (abs_nonneg _).trans ha
          exact add_le_add (mul_le_mul ha1.2 hb (abs_nonneg _) zero_le_one)
            (mul_le_mul ha hb2.2 hb2.1 hnn)
      _ = 2 * D * h ^ κ := by ring
  have hx := bisectorCap_thickening_bound ν hh0 hh1 hbx
  have hy := bisectorCap_thickening_bound ν hh0 hh1 hby
  exact ⟨hprod _ _ _ _ hx.2.1 hy.2.1 (hprob _) (hprob _),
    hprod _ _ _ _ hx.2.2 hy.2.2 (hprob _) (hprob _)⟩

/-! ### Section 3: Explicit `𝒞_δ` Poisson intertwiner, invariance, asymptotics, and ground projection -/

def bkProjVec (P : BisectorMatrix) : EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
    ![2 * (P 0 1).re, 2 * (P 0 1).im, (P 0 0).re - (P 1 1).re]

private lemma bkProjVec_continuous : Continuous bkProjVec := by
  unfold bkProjVec
  refine (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.comp ?_
  rw [continuous_pi_iff]
  intro i
  fin_cases i <;> fun_prop

private lemma bkProjVec_spinLine (v : BisectorSphere) : bkProjVec (spinLine v) = v.val := by
  ext i
  fin_cases i <;> simp [bkProjVec, spinLine, EuclideanSpace.equiv] <;> ring

private lemma bk_spinLine_herm (v : BisectorSphere) : (spinLine v)ᴴ = spinLine v := by
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    norm_num [spinLine, Matrix.conjTranspose_apply]

private lemma bk_spinLine_trace (v : BisectorSphere) : (spinLine v).trace = 1 := by
  simp [spinLine, Matrix.trace_fin_two]; ring

private lemma bk_sphere_coord_sq (v : BisectorSphere) :
    v.val 0 ^ 2 + v.val 1 ^ 2 + v.val 2 ^ 2 = 1 := by
  have hn : ‖v.val‖ = 1 := (dist_zero_right _).symm.trans v.property
  have h := PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) v.val
  rw [hn, Fin.sum_univ_three] at h
  simpa only [one_pow, Real.norm_eq_abs, sq_abs] using h.symm

private lemma bk_spinLine_det (v : BisectorSphere) : (spinLine v).det = 0 := by
  have hv := bk_sphere_coord_sq v
  rw [Matrix.det_fin_two]
  apply Complex.ext <;>
    norm_num [spinLine, Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im] <;>
    nlinarith [hv]

private lemma bk_projector_trace_pos (g : BKSpinGroup) (v : BisectorSphere) :
    0 < ((bisectorHyperbolicAction g (spinLine v)).trace).re ∧
      (bisectorHyperbolicAction g (spinLine v)).trace ≠ 0 := by
  let E := bisectorEulerSection v
  let B := (g : BisectorMatrix) * E
  let J : BisectorMatrix := !![1, 0; 0, 0]
  have hB : bisectorHyperbolicAction g (spinLine v) = B * J * Bᴴ := by
    rw [← bisectorEulerSection_projector v]
    simp [bisectorHyperbolicAction, B, E, J, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have htr : (B * J * Bᴴ).trace =
      ((Complex.normSq (B 0 0) + Complex.normSq (B 1 0) : ℝ) : ℂ) := by
    have hz (x : ℂ) : x * (starRingEnd ℂ) x = (Complex.normSq x : ℂ) := by
      simpa [Complex.star_def] using Complex.mul_conj x
    simp [Matrix.trace_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, J, hz]
  have hne : (bisectorHyperbolicAction g (spinLine v)).trace ≠ 0 := by
    rw [hB, htr]; intro ht
    have he : Complex.normSq (B 0 0) + Complex.normSq (B 1 0) = 0 := by exact_mod_cast ht
    have h0 : B 0 0 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (B 0 0), Complex.normSq_nonneg (B 1 0)])
    have h1 : B 1 0 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (B 0 0), Complex.normSq_nonneg (B 1 0)])
    have hinv : ((g⁻¹ : BKSpinGroup) : BisectorMatrix) * (g : BisectorMatrix) = 1 := by
      change ((g⁻¹ * g : BKSpinGroup) : BisectorMatrix) = 1; simp
    have hzero (i : Fin 2) : E i 0 = 0 := by
      calc E i 0 = (((g⁻¹ : BKSpinGroup) : BisectorMatrix) * B) i 0 := by
            dsimp only [B]; rw [← Matrix.mul_assoc, hinv, one_mul]
        _ = 0 := by simp [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
    have hcontr := congrArg (fun M : BisectorMatrix => M 0 0) (bisectorEulerSection_unitary v).2
    dsimp only [E] at hzero
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, hzero 0, hzero 1] at hcontr
  refine ⟨?_, hne⟩
  rw [hB, htr, Complex.ofReal_re]
  have hnz : Complex.normSq (B 0 0) + Complex.normSq (B 1 0) ≠ 0 := fun h0 =>
    hne (by rw [hB, htr, h0, Complex.ofReal_zero])
  exact lt_of_le_of_ne (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)) hnz.symm

lemma bk_projector_props (g : BKSpinGroup) (v : BisectorSphere) :
    let P := boundaryProjectorAction g (spinLine v)
    Pᴴ = P ∧ P.trace = 1 ∧ P.det = 0 := by
  intro P
  have hX : (bisectorHyperbolicAction g (spinLine v))ᴴ =
      bisectorHyperbolicAction g (spinLine v) := by
    simp [bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, bk_spinLine_herm]
  have htr := bk_projector_trace_pos g v
  have hIm : (bisectorHyperbolicAction g (spinLine v)).trace.im = 0 := by
    have h0 : (bisectorHyperbolicAction g (spinLine v) 0 0).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hX; simp at h; linarith
    have h1 : (bisectorHyperbolicAction g (spinLine v) 1 1).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hX; simp at h; linarith
    simp [Matrix.trace_fin_two, h0, h1]
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [P, boundaryProjectorAction]
    rw [Matrix.conjTranspose_smul, hX]
    congr 1
    exact (star_inv₀ _).trans (congrArg Inv.inv (Complex.conj_eq_iff_im.mpr hIm))
  · dsimp only [P, boundaryProjectorAction]
    rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ htr.2]
  · dsimp only [P, boundaryProjectorAction]
    rw [Matrix.det_smul, Fintype.card_fin]
    have hXd : (bisectorHyperbolicAction g (spinLine v)).det = 0 := by
      simp [bisectorHyperbolicAction, Matrix.det_mul, bk_spinLine_det]
    simp [hXd]

lemma bkProjVec_mem_sphere {P : BisectorMatrix} (hH : Pᴴ = P) (hT : P.trace = 1)
    (hD : P.det = 0) : bkProjVec P ∈ BisectorSphere := by
  have he (i j : Fin 2) : star (P j i) = P i j := congrArg (fun M : BisectorMatrix => M i j) hH
  have h00im : (P 0 0).im = 0 := by
    have h := congrArg Complex.im (he 0 0); simp at h; linarith
  have h11im : (P 1 1).im = 0 := by
    have h := congrArg Complex.im (he 1 1); simp at h; linarith
  have h10 : P 1 0 = star (P 0 1) := (he 1 0).symm
  have htr : (P 0 0).re + (P 1 1).re = 1 := by
    simpa [Matrix.trace_fin_two] using congrArg Complex.re hT
  have hdetre : (P 0 0).re * (P 1 1).re - ((P 0 1).re ^ 2 + (P 0 1).im ^ 2) = 0 := by
    have h := congrArg Complex.re hD
    rw [Matrix.det_fin_two, h10] at h
    simp [Complex.sub_re, Complex.mul_re, h00im, h11im] at h; linarith
  have hsq : ‖bkProjVec P‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (2 * (P 0 1).re) ^ 2 + (2 * (P 0 1).im) ^ 2 + ((P 0 0).re - (P 1 1).re) ^ 2 = 1
    nlinarith [htr, hdetre]
  have hnorm : ‖bkProjVec P‖ = 1 := by nlinarith [norm_nonneg (bkProjVec P)]
  simpa [Metric.mem_sphere, dist_zero_right] using hnorm

/-- Action of `BKSpinGroup = SL₂(ℂ)` on the boundary sphere `BisectorSphere` induced by
`boundaryProjectorAction`. -/
def bkBoundaryAction (g : BKSpinGroup) (ξ : BisectorSphere) : BisectorSphere :=
  ⟨bkProjVec (boundaryProjectorAction g (spinLine ξ)),
    let hp := bk_projector_props g ξ
    bkProjVec_mem_sphere hp.1 hp.2.1 hp.2.2⟩

theorem spinLine_bkBoundaryAction (g : BKSpinGroup) (ξ : BisectorSphere) :
    spinLine (bkBoundaryAction g ξ) = boundaryProjectorAction g (spinLine ξ) := by
  let P := boundaryProjectorAction g (spinLine ξ)
  have hp := bk_projector_props g ξ
  have he (i j : Fin 2) : star (P j i) = P i j := congrArg (fun M : BisectorMatrix => M i j) hp.1
  have h00im : (P 0 0).im = 0 := by
    have h := congrArg Complex.im (he 0 0); simp at h; linarith
  have h11im : (P 1 1).im = 0 := by
    have h := congrArg Complex.im (he 1 1); simp at h; linarith
  have h10 : P 1 0 = star (P 0 1) := (he 1 0).symm
  have htr : (P 0 0).re + (P 1 1).re = 1 := by
    simpa [Matrix.trace_fin_two] using congrArg Complex.re hp.2.1
  change spinLine ⟨bkProjVec P, _⟩ = P
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [spinLine, bkProjVec, h00im, h11im, h10] <;> linarith

private lemma bk_spinLine_injective : Function.Injective spinLine := by
  intro x y h
  have hd := spinLine_dist_le_two_mul_norm x y
  rw [h, sub_self, norm_zero, mul_zero] at hd
  exact dist_eq_zero.mp (le_antisymm hd dist_nonneg)

theorem bkBoundaryAction_one (ξ : BisectorSphere) : bkBoundaryAction 1 ξ = ξ := by
  apply bk_spinLine_injective
  rw [spinLine_bkBoundaryAction, boundaryProjectorAction]
  simp [bisectorHyperbolicAction, bk_spinLine_trace]

theorem bkBoundaryAction_mul (g h : BKSpinGroup) (ξ : BisectorSphere) :
    bkBoundaryAction (g * h) ξ = bkBoundaryAction g (bkBoundaryAction h ξ) := by
  apply bk_spinLine_injective
  rw [spinLine_bkBoundaryAction, spinLine_bkBoundaryAction, spinLine_bkBoundaryAction]
  let X := bisectorHyperbolicAction h (spinLine ξ)
  have hc : X.trace ≠ 0 := (bk_projector_trace_pos h ξ).2
  have hT : (bisectorHyperbolicAction (g * h) (spinLine ξ)).trace ≠ 0 :=
    (bk_projector_trace_pos (g * h) ξ).2
  have hY : bisectorHyperbolicAction g (X.trace⁻¹ • X) =
      X.trace⁻¹ • bisectorHyperbolicAction (g * h) (spinLine ξ) := by
    simp [X, bisectorHyperbolicAction, Matrix.mul_assoc, Matrix.conjTranspose_mul]
  change (bisectorHyperbolicAction (g * h) (spinLine ξ)).trace⁻¹ •
      bisectorHyperbolicAction (g * h) (spinLine ξ) =
    (bisectorHyperbolicAction g (X.trace⁻¹ • X)).trace⁻¹ •
      bisectorHyperbolicAction g (X.trace⁻¹ • X)
  rw [hY, Matrix.trace_smul, smul_eq_mul, mul_inv, smul_smul]
  congr 1; field_simp [hc, hT]

theorem bkBoundaryAction_continuous (g : BKSpinGroup) : Continuous (bkBoundaryAction g) := by
  apply Continuous.subtype_mk
  refine bkProjVec_continuous.comp ?_
  apply continuous_iff_continuousAt.mpr
  intro ξ
  exact (boundary_projector_action_continuousAt_line g ξ).comp
    boundary_spinLine_continuous.continuousAt

theorem bkBoundaryAction_bijective (g : BKSpinGroup) :
    Function.Bijective (bkBoundaryAction g) :=
  Function.bijective_iff_has_inverse.mpr ⟨bkBoundaryAction g⁻¹,
    fun ξ => by rw [← bkBoundaryAction_mul, inv_mul_cancel, bkBoundaryAction_one],
    fun ξ => by rw [← bkBoundaryAction_mul, mul_inv_cancel, bkBoundaryAction_one]⟩

private lemma bk_orbitalPair_covariant (z : BKH3Coordinates) (hz : z ∈ bkH3)
    (g : BKSpinGroup) (X : BisectorMatrix) :
    orbitalPair (bkH3Act g z) (bisectorHyperbolicAction g X) = orbitalPair z X := by
  have hd (Y : BisectorMatrix) : (bisectorHyperbolicAction g Y).det = Y.det := by
    simp [bisectorHyperbolicAction, Matrix.det_mul, Matrix.det_conjTranspose, g.det_coe]
  have add : bisectorHyperbolicAction g (h3Chart z) + bisectorHyperbolicAction g X =
      bisectorHyperbolicAction g (h3Chart z + X) := by
    simp [bisectorHyperbolicAction, Matrix.mul_add, Matrix.add_mul]
  rw [orbitalPair, h3Chart_action g hz, add, hd, hd, hd, orbitalPair]

private lemma bk_orbitalPair_origin (Y : BisectorMatrix) :
    orbitalPair (0, 1) Y = Y.trace.re := by
  have h0 : h3Chart (0, 1) = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [h3Chart, Matrix.one_apply]
  rw [orbitalPair, h0]
  simp [Matrix.det_fin_two, Matrix.trace_fin_two]; ring

private lemma bk_orbitalPair_cocycle (γ g : BKSpinGroup) (ξ : BisectorSphere) :
    orbitalPair (spinFoot (γ * g)) (spinLine ξ) =
      orbitalPair (boundaryShiftPoint γ) (spinLine ξ) *
        orbitalPair (spinFoot g) (spinLine (bkBoundaryAction γ⁻¹ ξ)) := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have hg : spinFoot g ∈ bkH3 := spinFoot_mem g
  let X := bisectorHyperbolicAction γ⁻¹ (spinLine ξ)
  let c := X.trace.re
  have htr := bk_projector_trace_pos γ⁻¹ ξ
  have hX_herm : Xᴴ = X := by
    simp [X, bisectorHyperbolicAction, Matrix.conjTranspose_mul, Matrix.mul_assoc, bk_spinLine_herm]
  have hIm : X.trace.im = 0 := by
    have h0 : (X 0 0).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 0 0).im) hX_herm; simp at h; linarith
    have h1 : (X 1 1).im = 0 := by
      have h := congrArg (fun M : BisectorMatrix => (M 1 1).im) hX_herm; simp at h; linarith
    simp [Matrix.trace_fin_two, h0, h1]
  have hc : c = orbitalPair (boundaryShiftPoint γ) (spinLine ξ) := by
    have hcov := bk_orbitalPair_covariant (boundaryShiftPoint γ) (bkH3Act_mem γ ho) γ⁻¹ (spinLine ξ)
    rw [boundaryShiftPoint, ← bkH3Act_mul _ _ ho, inv_mul_cancel, bkH3Act_one ho,
      bk_orbitalPair_origin] at hcov
    exact hcov
  have hXc : X.trace = (c : ℂ) := Complex.ext rfl hIm
  have hline : spinLine (bkBoundaryAction γ⁻¹ ξ) = ((c⁻¹ : ℝ) : ℂ) • X := by
    rw [spinLine_bkBoundaryAction, boundaryProjectorAction, hXc]; push_cast; rfl
  rw [hline, orbitalPair_scale]
  have hcov2 := bk_orbitalPair_covariant (spinFoot (γ * g)) (spinFoot_mem _) γ⁻¹ (spinLine ξ)
  have hfoot : bkH3Act γ⁻¹ (spinFoot (γ * g)) = spinFoot g := by
    change bkH3Act γ⁻¹ (bkH3Act (γ * g) (0, 1)) = bkH3Act g (0, 1)
    rw [← bkH3Act_mul _ _ ho, inv_mul_cancel_left]
  rw [hfoot] at hcov2
  change _ = orbitalPair (boundaryShiftPoint γ) (spinLine ξ) * (c⁻¹ * orbitalPair (spinFoot g) X)
  rw [hcov2, ← hc, mul_inv_cancel_left₀ htr.1.ne']

/-- Exact multiplicative cocycle identity for `psKernel` under the `SL₂(ℂ)` action. -/
theorem psKernel_cocycle (δ : ℝ) (γ g : BKSpinGroup) (ξ : BisectorSphere) :
    psKernel δ (spinFoot (γ * g)) ξ.val =
      psKernel δ (boundaryShiftPoint γ) ξ.val *
        psKernel δ (spinFoot g) (bkBoundaryAction γ⁻¹ ξ).val := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have h1 : 0 < orbitalPair (boundaryShiftPoint γ) (spinLine ξ) := by
    rw [boundaryShiftPoint, orbitalPair_line _ (bkH3Act_mem γ ho)]
    exact div_pos (ps_q_pos ξ (bkH3Act_mem γ ho)) (bkH3Act_mem γ ho)
  have h2 : 0 < orbitalPair (spinFoot g) (spinLine (bkBoundaryAction γ⁻¹ ξ)) := by
    rw [orbitalPair_line _ (spinFoot_mem g)]
    exact div_pos (ps_q_pos _ (spinFoot_mem g)) (spinFoot_mem g)
  rw [boundaryShiftPoint, ← orbitalPair_ratio _ (spinFoot_mem (γ * g)),
    ← orbitalPair_ratio _ (bkH3Act_mem γ ho),
    ← orbitalPair_ratio _ (spinFoot_mem g)]
  rw [← boundaryShiftPoint, bk_orbitalPair_cocycle, abs_mul,
    Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]

/-- Explicit `𝒞_δ` Poisson intertwiner mapping boundary functions to functions on `SL₂(ℂ)`. -/
def bkPoissonIntertwiner (δ : ℝ) (ν : Measure BisectorSphere)
    (F : BisectorSphere → ℝ) (g : BKSpinGroup) : ℝ :=
  ∫ ξ : BisectorSphere, F (bkBoundaryAction g⁻¹ ξ) * psKernel δ (spinFoot g) ξ.val ∂ν

/-- Principal-series right action on boundary functions intertwined by `bkPoissonIntertwiner`. -/
def bkPrincipalAction (δ : ℝ) (h : BKSpinGroup) (F : BisectorSphere → ℝ)
    (ξ : BisectorSphere) : ℝ :=
  F (bkBoundaryAction h⁻¹ ξ) * psKernel δ (spinFoot h) ξ.val

/-- Evaluating `bkPoissonIntertwiner` at `F = 1` recovers the upper half-space Poisson integral. -/
theorem bkPoissonIntertwiner_one (δ : ℝ) (ν : Measure BisectorSphere) (g : BKSpinGroup) :
    bkPoissonIntertwiner δ ν (fun _ => 1) g = psPoissonIntegral δ ν (spinFoot g) := by
  simp [bkPoissonIntertwiner, psPoissonIntegral]

/-- Right `SL₂(ℂ)`-equivariance: `bkPoissonIntertwiner` intertwines right translation with
the principal-series action `bkPrincipalAction δ`. -/
theorem bkPoissonIntertwiner_right_equivariant (δ : ℝ) (ν : Measure BisectorSphere)
    (F : BisectorSphere → ℝ) (g h : BKSpinGroup) :
    bkPoissonIntertwiner δ ν F (g * h) =
      bkPoissonIntertwiner δ ν (bkPrincipalAction δ h F) g := by
  unfold bkPoissonIntertwiner bkPrincipalAction
  congr 1; funext ξ
  rw [mul_inv_rev, bkBoundaryAction_mul, psKernel_cocycle]
  change F (bkBoundaryAction h⁻¹ (bkBoundaryAction g⁻¹ ξ)) *
    (psKernel δ (spinFoot g) ξ.val * psKernel δ (spinFoot h) (bkBoundaryAction g⁻¹ ξ).val) = _
  ring

private lemma bk_extend_sphere_test (h : C(BisectorSphere, ℝ)) :
    ∃ Φ : BoundedContinuousFunction BisectorMatrix ℝ,
      ∀ z : BisectorSphere, Φ (spinLine z) = h z := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuous.continuousOn
  have hMnn : 0 ≤ M := (norm_nonneg (h ⟨(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
    ![0, 0, 1], by
      have hsq : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, 1]‖ ^ 2 = 1 := by
        rw [EuclideanSpace.real_norm_sq_eq]; norm_num [Fin.sum_univ_three]
      have h1 : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, 1]‖ = 1 := by
        nlinarith [norm_nonneg ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, 1])]
      simpa [Metric.mem_sphere, dist_zero_right] using h1⟩)).trans (hM _ (Set.mem_univ _))
  let f : BisectorMatrix → ℝ := fun P =>
    let v := bkProjVec P
    if hr : 1 / 2 ≤ ‖v‖ then
      min 1 (2 * ‖v‖ - 1) * h ⟨‖v‖⁻¹ • v, by
        have hpos : 0 < ‖v‖ := by linarith
        simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩
    else 0
  have hf_cont : Continuous f := by
    have hnorm : Continuous (fun P : BisectorMatrix => ‖bkProjVec P‖) :=
      continuous_norm.comp bkProjVec_continuous
    have hclosed1 : IsClosed {P : BisectorMatrix | (1 / 2 : ℝ) ≤ ‖bkProjVec P‖} :=
      isClosed_le continuous_const hnorm
    have hclosed2 : IsClosed {P : BisectorMatrix | ‖bkProjVec P‖ ≤ (1 / 2 : ℝ)} :=
      isClosed_le hnorm continuous_const
    have hcont1 : ContinuousOn f {P | (1 / 2 : ℝ) ≤ ‖bkProjVec P‖} := by
      rw [continuousOn_iff_continuous_domRestrict]
      let S1 := {P : BisectorMatrix | (1 / 2 : ℝ) ≤ ‖bkProjVec P‖}
      have hunit : Continuous (fun P : S1 =>
          (‖bkProjVec P.val‖⁻¹ • bkProjVec P.val : EuclideanSpace ℝ (Fin 3))) :=
        ((hnorm.comp continuous_subtype_val).inv₀ fun P h0 => by
          have hP : (1 / 2 : ℝ) ≤ ‖bkProjVec P.val‖ := P.property
          change ‖bkProjVec P.val‖ = 0 at h0
          linarith).smul
          (bkProjVec_continuous.comp continuous_subtype_val)
      have hunit_s : Continuous (fun P : S1 => (⟨‖bkProjVec P.val‖⁻¹ • bkProjVec P.val, by
          have hP : (1 / 2 : ℝ) ≤ ‖bkProjVec P.val‖ := P.property
          have hpos : 0 < ‖bkProjVec P.val‖ := by linarith
          simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩ : BisectorSphere)) :=
        hunit.subtype_mk _
      have hcut : Continuous (fun P : S1 => min (1 : ℝ) (2 * ‖bkProjVec P.val‖ - 1)) :=
        continuous_const.min ((continuous_const.mul (hnorm.comp continuous_subtype_val)).sub
          continuous_const)
      refine (hcut.mul (h.continuous.comp hunit_s)).congr fun P => ?_
      change min 1 (2 * ‖bkProjVec P.val‖ - 1) * _ = f P.val
      have hP : (1 / 2 : ℝ) ≤ ‖bkProjVec P.val‖ := P.property
      dsimp only [f]
      rw [dite_eq_left hP]
      rfl
    have hcont2 : ContinuousOn f {P | ‖bkProjVec P‖ ≤ (1 / 2 : ℝ)} := by
      refine (continuousOn_const (c := (0 : ℝ))).congr fun P hP => ?_
      by_cases hge : (1 / 2 : ℝ) ≤ ‖bkProjVec P‖
      · have heq : ‖bkProjVec P‖ = 1 / 2 := le_antisymm hP hge
        dsimp only [f]
        rw [dite_eq_left hge]
        have hzero : min (1 : ℝ) (2 * ‖bkProjVec P‖ - 1) = 0 := by rw [heq]; norm_num
        rw [hzero, zero_mul]
      · dsimp only [f]
        rw [dite_eq_right hge]
    have hunion : {P : BisectorMatrix | (1 / 2 : ℝ) ≤ ‖bkProjVec P‖} ∪
        {P : BisectorMatrix | ‖bkProjVec P‖ ≤ (1 / 2 : ℝ)} = Set.univ := by
      ext P; exact ⟨fun _ => Set.mem_univ _, fun _ => le_total (1 / 2 : ℝ) ‖bkProjVec P‖⟩
    exact continuousOn_univ.mp (hunion ▸ hcont1.union_of_isClosed hcont2 hclosed1 hclosed2)
  have hf_bdd : ∀ P₁ P₂ : BisectorMatrix, dist (f P₁) (f P₂) ≤ 2 * M := by
    have hle (P : BisectorMatrix) : ‖f P‖ ≤ M := by
      by_cases hr : (1 / 2 : ℝ) ≤ ‖bkProjVec P‖
      · have hfP : f P = min 1 (2 * ‖bkProjVec P‖ - 1) * h ⟨‖bkProjVec P‖⁻¹ • bkProjVec P, by
            have hpos : 0 < ‖bkProjVec P‖ := by linarith
            simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩ := by
          dsimp only [f]; exact dite_eq_left hr
        rw [hfP, norm_mul, Real.norm_eq_abs]
        have h0 : 0 ≤ min (1 : ℝ) (2 * ‖bkProjVec P‖ - 1) := le_min zero_le_one (by linarith)
        have h1 : min (1 : ℝ) (2 * ‖bkProjVec P‖ - 1) ≤ 1 := min_le_left _ _
        rw [abs_of_nonneg h0]
        exact (mul_le_mul h1 (by simpa [Real.norm_eq_abs] using hM _ (Set.mem_univ _))
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · have hfP : f P = 0 := by
          dsimp only [f]; exact dite_eq_right hr
        rw [hfP, norm_zero]; exact hMnn
    intro P₁ P₂
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (by linarith [hle P₁, hle P₂])
  refine ⟨BoundedContinuousFunction.mkOfBound ⟨f, hf_cont⟩ (2 * M) hf_bdd, fun z => ?_⟩
  have hnorm : ‖bkProjVec (spinLine z)‖ = 1 := by
    rw [bkProjVec_spinLine]; exact (dist_zero_right _).symm.trans z.property
  have hr : (1 / 2 : ℝ) ≤ ‖bkProjVec (spinLine z)‖ := by linarith
  change f (spinLine z) = h z
  have hfP : f (spinLine z) = min 1 (2 * ‖bkProjVec (spinLine z)‖ - 1) *
      h ⟨‖bkProjVec (spinLine z)‖⁻¹ • bkProjVec (spinLine z), by
        have hpos : 0 < ‖bkProjVec (spinLine z)‖ := by linarith
        simp [norm_smul, inv_mul_cancel₀ hpos.ne']⟩ := by
    dsimp only [f]; exact dite_eq_left hr
  rw [hfP]
  simp only [hnorm]
  norm_num
  congr 1
  ext i
  simp [bkProjVec_spinLine]

/-- Left `Γ`-invariance of `bkPoissonIntertwiner` whenever `ν` is `δ`-conformal under `Γ`. -/
theorem bkPoissonIntertwiner_left_invariant {Γ : Subgroup BKSpinGroup} {δ : ℝ}
    {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hν : boundaryAngularConformal Γ δ ν) (F : C(BisectorSphere, ℝ))
    (γ : Γ) (g : BKSpinGroup) :
    bkPoissonIntertwiner δ ν F (γ.val * g) = bkPoissonIntertwiner δ ν F g := by
  let k : C(BisectorSphere, ℝ) :=
    ⟨fun w => F (bkBoundaryAction g⁻¹ w) * psKernel δ (spinFoot g) w.val,
      (F.continuous.comp (bkBoundaryAction_continuous g⁻¹)).mul
        (boundary_poisson_continuous δ _ (spinFoot_mem g))⟩
  let kγ : C(BisectorSphere, ℝ) :=
    ⟨fun ξ => k (bkBoundaryAction γ.val⁻¹ ξ),
      k.continuous.comp (bkBoundaryAction_continuous γ.val⁻¹)⟩
  obtain ⟨Φ, hΦ⟩ := bk_extend_sphere_test kγ
  have hconf := hν γ Φ
  have hlhs : (∫ ξ, Φ (boundaryProjectorAction γ.val (spinLine ξ)) ∂ν) =
      bkPoissonIntertwiner δ ν F g := by
    unfold bkPoissonIntertwiner
    congr 1; funext ξ
    rw [← spinLine_bkBoundaryAction, hΦ]
    simp [kγ, k, ← bkBoundaryAction_mul, bkBoundaryAction_one]
  have hrhs : (∫ ξ, psKernel δ (boundaryShiftPoint γ.val) ξ.val * Φ (spinLine ξ) ∂ν) =
      bkPoissonIntertwiner δ ν F (γ.val * g) := by
    unfold bkPoissonIntertwiner
    congr 1; funext ξ
    rw [hΦ]
    simp only [kγ, k, ContinuousMap.coe_mk, mul_inv_rev, bkBoundaryAction_mul, psKernel_cocycle]
    ring
  rw [← hrhs, ← hconf, hlhs]

/-- Specialization of left invariance to `bkAppendixH3Subgroup 1`. -/
theorem bkPoissonIntertwiner_appendix_invariant {δ : ℝ} {ν : Measure BisectorSphere}
    [IsFiniteMeasure ν] (hν : boundaryAngularConformal (bkAppendixH3Subgroup 1) δ ν)
    (F : C(BisectorSphere, ℝ)) (γ : bkAppendixH3Subgroup 1) (g : BKSpinGroup) :
    bkPoissonIntertwiner δ ν F (γ.val * g) = bkPoissonIntertwiner δ ν F g :=
  bkPoissonIntertwiner_left_invariant hν F γ g

/-- North pole `(0, 0, 1)` on `BisectorSphere`. -/
def bkNorthPole : BisectorSphere :=
  ⟨(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, 1], by
    have hsq : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin 3, (![0, 0, 1] : Fin 3 → ℝ) i ^ 2 = 1
      norm_num [Fin.sum_univ_three]
    have h1 : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, 1]‖ = 1 := by
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, 1])]
    simpa [Metric.mem_sphere, dist_zero_right] using h1⟩

/-- South pole `(0, 0, -1)` on `BisectorSphere`. -/
def bkSouthPole : BisectorSphere :=
  ⟨(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, -1], by
    have hsq : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, -1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      change ∑ i : Fin 3, (![0, 0, -1] : Fin 3 → ℝ) i ^ 2 = 1
      norm_num [Fin.sum_univ_three]
    have h1 : ‖(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, -1]‖ = 1 := by
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm ![0, 0, -1])]
    simpa [Metric.mem_sphere, dist_zero_right] using h1⟩

/-- Diagonal Cartan geodesic flow `a_t = diag(e^{t/2}, e^{-t/2}) ∈ SL₂(ℂ)`. -/
def bkCartanRay (t : ℝ) : BKSpinGroup :=
  Matrix.SpecialLinearGroup.mk (bisectorCartanDiagonal t) (by
    rw [Matrix.det_fin_two]
    simp [bisectorCartanDiagonal]
    rw [← Complex.exp_add, show (t : ℂ) / 2 + -(t : ℂ) / 2 = 0 by ring, Complex.exp_zero])

theorem spinFoot_bkCartanRay (t : ℝ) : spinFoot (bkCartanRay t) = (0, Real.exp t) := by
  have ho : ((0 : ℂ), (1 : ℝ)) ∈ bkH3 := by change (0 : ℝ) < 1; norm_num
  have ht : ((0 : ℂ), Real.exp t) ∈ bkH3 := Real.exp_pos t
  apply h3Chart_inj (spinFoot_mem (bkCartanRay t)) ht
  change h3Chart (bkH3Act (bkCartanRay t) (0, 1)) = h3Chart (0, Real.exp t)
  rw [h3Chart_action (bkCartanRay t) ho]
  have h0 : h3Chart (0, 1) = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;> norm_num [h3Chart, Matrix.one_apply]
  rw [h0]
  apply Matrix.ext; intro i j
  fin_cases i <;> fin_cases j <;>
    simp [bisectorHyperbolicAction, bkCartanRay, bisectorCartanDiagonal, h3Chart,
      Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ← Complex.exp_conj,
      map_ofNat]
  · rw [← Complex.exp_add, add_halves, sq, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]
  · rw [← Complex.exp_add, show -(t : ℂ) / 2 + -(t : ℂ) / 2 = -(t : ℂ) by ring, Complex.exp_neg]

private lemma dist_bkNorthPole_sq (ξ : BisectorSphere) :
    dist bkNorthPole ξ ^ 2 = 2 * (1 - ξ.val 2) := by
  have hs := bk_sphere_coord_sq ξ
  change dist bkNorthPole.val ξ.val ^ 2 = _
  rw [PiLp.dist_sq_eq_of_L2, Fin.sum_univ_three]
  simp only [bkNorthPole, Real.dist_eq, sq_abs]
  change (0 - ξ.val 0) ^ 2 + (0 - ξ.val 1) ^ 2 + (1 - ξ.val 2) ^ 2 = 2 * (1 - ξ.val 2)
  linarith

/-- Exact Poisson kernel formula along the diagonal Cartan ray `bkCartanRay t`. -/
theorem psKernel_bkCartanRay (δ t : ℝ) (ξ : BisectorSphere) :
    psKernel δ (spinFoot (bkCartanRay t)) ξ.val =
      (Real.exp t * (dist bkNorthPole ξ ^ 2 / 4) +
        Real.exp (-t) * (1 - dist bkNorthPole ξ ^ 2 / 4)) ^ (-δ) := by
  have ht : ((0 : ℂ), Real.exp t) ∈ bkH3 := Real.exp_pos t
  rw [spinFoot_bkCartanRay, ← orbitalPair_ratio _ ht, orbitalPair_line _ ht]
  have hq : psQ (0, Real.exp t) ξ.val / Real.exp t =
      Real.exp t * (dist bkNorthPole ξ ^ 2 / 4) +
        Real.exp (-t) * (1 - dist bkNorthPole ξ ^ 2 / 4) := by
    rw [dist_bkNorthPole_sq, psQ]
    simp [psCoord]
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos t).ne']
    ring
  rw [hq, abs_of_pos]
  have hd : dist bkNorthPole ξ ^ 2 / 4 ≤ 1 := by
    rw [dist_bkNorthPole_sq]
    have h2 : ξ.val 2 ^ 2 ≤ 1 := by nlinarith [bk_sphere_coord_sq ξ]
    nlinarith
  have hd0 : 0 ≤ dist bkNorthPole ξ ^ 2 / 4 := by positivity
  by_cases h0 : dist bkNorthPole ξ ^ 2 / 4 = 0
  · rw [h0]; simp [Real.exp_pos]
  · exact add_pos_of_pos_of_nonneg (mul_pos (Real.exp_pos t) (lt_of_le_of_ne hd0 (Ne.symm h0)))
      (mul_nonneg (Real.exp_pos (-t)).le (by linarith))

/-- Along the inverse Cartan ray `a_t⁻¹`, every point `ξ ≠ bkNorthPole` contracts to `bkSouthPole`. -/
theorem bkBoundaryAction_cartanRay_inv_tendsto {ξ : BisectorSphere} (hξ : ξ ≠ bkNorthPole) :
    Tendsto (fun t : ℝ => bkBoundaryAction (bkCartanRay t)⁻¹ ξ) atTop (𝓝 bkSouthPole) := by
  have h1m : 0 < 1 - ξ.val 2 := by
    have hd : 0 < dist bkNorthPole ξ := dist_pos.mpr (Ne.symm hξ)
    have hsq := dist_bkNorthPole_sq ξ
    nlinarith
  have hinv (t : ℝ) : ((bkCartanRay t)⁻¹ : BKSpinGroup) = bkCartanRay (-t) := by
    apply Matrix.SpecialLinearGroup.ext; intro i j
    rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j <;> simp [bkCartanRay, bisectorCartanDiagonal]
  have hcoord (t : ℝ) :
      let denom := Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)
      (bkBoundaryAction (bkCartanRay t)⁻¹ ξ).val =
        (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
          ![ξ.val 0 / denom, ξ.val 1 / denom,
            (Real.exp (-t) * ((1 + ξ.val 2) / 2) - Real.exp t * ((1 - ξ.val 2) / 2)) / denom] := by
    intro denom
    have hinv_t := hinv t
    have hdenom : 0 < denom := by
      have h1p : 0 ≤ 1 + ξ.val 2 := by nlinarith [bk_sphere_coord_sq ξ]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (by linarith))
        (mul_pos (Real.exp_pos _) (by linarith))
    have h01 : (bisectorHyperbolicAction (bkCartanRay (-t)) (spinLine ξ)) 0 1 =
        ((ξ.val 0 : ℂ) + Complex.I * (ξ.val 1 : ℂ)) / 2 := by
      simp [bisectorHyperbolicAction, bkCartanRay, bisectorCartanDiagonal, spinLine,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ← Complex.exp_conj,
        map_ofNat]
      have hprod : Complex.exp (-(t : ℂ) / 2) * Complex.exp ((t : ℂ) / 2) = 1 := by
        rw [← Complex.exp_add, show -(t : ℂ) / 2 + (t : ℂ) / 2 = 0 by ring, Complex.exp_zero]
      linear_combination (((ξ.val 0 : ℂ) + Complex.I * (ξ.val 1 : ℂ)) / 2) * hprod
    have h00 : (bisectorHyperbolicAction (bkCartanRay (-t)) (spinLine ξ)) 0 0 =
        ((Real.exp (-t) * ((1 + ξ.val 2) / 2) : ℝ) : ℂ) := by
      simp [bisectorHyperbolicAction, bkCartanRay, bisectorCartanDiagonal, spinLine,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ← Complex.exp_conj,
        map_ofNat]
      have he1 : Complex.exp (-(t : ℂ) / 2) * Complex.exp (-(t : ℂ) / 2) = Complex.exp (-(t : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      linear_combination ((1 + (ξ.val 2 : ℂ)) / 2) * he1
    have h11 : (bisectorHyperbolicAction (bkCartanRay (-t)) (spinLine ξ)) 1 1 =
        ((Real.exp t * ((1 - ξ.val 2) / 2) : ℝ) : ℂ) := by
      simp [bisectorHyperbolicAction, bkCartanRay, bisectorCartanDiagonal, spinLine,
        Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, ← Complex.exp_conj,
        map_ofNat]
      have he2 : Complex.exp ((t : ℂ) / 2) * Complex.exp ((t : ℂ) / 2) = Complex.exp (t : ℂ) := by
        rw [← Complex.exp_add, add_halves]
      linear_combination ((1 - (ξ.val 2 : ℂ)) / 2) * he2
    have htr : (bisectorHyperbolicAction (bkCartanRay (-t)) (spinLine ξ)).trace = (denom : ℂ) := by
      rw [Matrix.trace_fin_two, h00, h11]
      simp [denom]
    ext i
    simp only [bkBoundaryAction, hinv_t, bkProjVec, boundaryProjectorAction, htr]
    fin_cases i
    · simp [Matrix.smul_apply, h01, Complex.mul_re, div_eq_mul_inv]
      field_simp [hdenom.ne']
    · simp [Matrix.smul_apply, h01, Complex.mul_im, div_eq_mul_inv]
      field_simp [hdenom.ne']
    · simp [Matrix.smul_apply, h00, h11, Complex.mul_re, div_eq_mul_inv]
      rw [show (Complex.exp (-(t : ℂ))).re = Real.exp (-t) by
            rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re],
          show (Complex.exp (t : ℂ)).re = Real.exp t by
            rw [← Complex.ofReal_exp, Complex.ofReal_re]]
      field_simp [hdenom.ne']
  rw [tendsto_subtype_rng]
  have hfn : (fun t : ℝ => (bkBoundaryAction (bkCartanRay t)⁻¹ ξ).val) =
      fun t => (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm
        ![ξ.val 0 / (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)),
          ξ.val 1 / (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)),
          (Real.exp (-t) * ((1 + ξ.val 2) / 2) - Real.exp t * ((1 - ξ.val 2) / 2)) /
            (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2))] :=
    funext hcoord
  rw [hfn]
  refine (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 3)).symm.continuous.continuousAt.tendsto.comp ?_
  rw [tendsto_pi_nhds]
  have hneg2 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
  have hneg1 : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hd_lim : Tendsto (fun t : ℝ =>
      Real.exp (-2 * t) * ((1 + ξ.val 2) / 2) + (1 - ξ.val 2) / 2) atTop
      (𝓝 ((1 - ξ.val 2) / 2)) := by
    simpa using (hneg2.mul_const _).add tendsto_const_nhds
  have hpos_lim : (1 - ξ.val 2) / 2 ≠ 0 := by linarith
  have hd1 (t : ℝ) : Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2) ≠ 0 := by
    have h1p : 0 ≤ 1 + ξ.val 2 := by nlinarith [bk_sphere_coord_sq ξ]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (by linarith))
      (mul_pos (Real.exp_pos _) (by linarith))).ne'
  have hd2 (t : ℝ) : Real.exp (-2 * t) * ((1 + ξ.val 2) / 2) + (1 - ξ.val 2) / 2 ≠ 0 := by
    have h1p : 0 ≤ 1 + ξ.val 2 := by nlinarith [bk_sphere_coord_sq ξ]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (Real.exp_pos _).le (by linarith))
      (by linarith)).ne'
  intro i
  fin_cases i
  · have hrew (t : ℝ) :
        ξ.val 0 / (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)) =
          (ξ.val 0 * Real.exp (-t)) /
            (Real.exp (-2 * t) * ((1 + ξ.val 2) / 2) + (1 - ξ.val 2) / 2) := by
      have he : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he' : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [div_eq_div_iff (hd1 t) (hd2 t), he]
      linear_combination -(ξ.val 0 * ((1 - ξ.val 2) / 2)) * he'
    change Tendsto (fun t => ξ.val 0 /
        (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)))
      atTop (𝓝 0)
    simp_rw [hrew]
    have hdiv := (hneg1.const_mul (ξ.val 0)).div hd_lim hpos_lim
    rw [mul_zero, zero_div] at hdiv
    exact hdiv
  · have hrew (t : ℝ) :
        ξ.val 1 / (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)) =
          (ξ.val 1 * Real.exp (-t)) /
            (Real.exp (-2 * t) * ((1 + ξ.val 2) / 2) + (1 - ξ.val 2) / 2) := by
      have he : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he' : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [div_eq_div_iff (hd1 t) (hd2 t), he]
      linear_combination -(ξ.val 1 * ((1 - ξ.val 2) / 2)) * he'
    change Tendsto (fun t => ξ.val 1 /
        (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)))
      atTop (𝓝 0)
    simp_rw [hrew]
    have hdiv := (hneg1.const_mul (ξ.val 1)).div hd_lim hpos_lim
    rw [mul_zero, zero_div] at hdiv
    exact hdiv
  · have hrew (t : ℝ) :
        (Real.exp (-t) * ((1 + ξ.val 2) / 2) - Real.exp t * ((1 - ξ.val 2) / 2)) /
          (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)) =
          (Real.exp (-2 * t) * ((1 + ξ.val 2) / 2) - (1 - ξ.val 2) / 2) /
            (Real.exp (-2 * t) * ((1 + ξ.val 2) / 2) + (1 - ξ.val 2) / 2) := by
      have he : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have he' : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      rw [div_eq_div_iff (hd1 t) (hd2 t), he]
      have hfactor : Real.exp (-t) * Real.exp (-t) * ((1 + ξ.val 2) / 2) + (1 - ξ.val 2) / 2 =
          Real.exp (-t) * (Real.exp (-t) * ((1 + ξ.val 2) / 2) +
            Real.exp t * ((1 - ξ.val 2) / 2)) := by
        linear_combination -((1 - ξ.val 2) / 2) * he'
      have hfactor2 : Real.exp (-t) * Real.exp (-t) * ((1 + ξ.val 2) / 2) - (1 - ξ.val 2) / 2 =
          Real.exp (-t) * (Real.exp (-t) * ((1 + ξ.val 2) / 2) -
            Real.exp t * ((1 - ξ.val 2) / 2)) := by
        linear_combination ((1 - ξ.val 2) / 2) * he'
      rw [hfactor, hfactor2]; ring
    have hnum_lim : Tendsto (fun t : ℝ =>
        Real.exp (-2 * t) * ((1 + ξ.val 2) / 2) - (1 - ξ.val 2) / 2) atTop
        (𝓝 (-((1 - ξ.val 2) / 2))) := by
      simpa using (hneg2.mul_const _).sub tendsto_const_nhds
    change Tendsto (fun t => (Real.exp (-t) * ((1 + ξ.val 2) / 2) -
        Real.exp t * ((1 - ξ.val 2) / 2)) /
        (Real.exp (-t) * ((1 + ξ.val 2) / 2) + Real.exp t * ((1 - ξ.val 2) / 2)))
      atTop (𝓝 (-1))
    simp_rw [hrew]
    have hdiv := hnum_lim.div hd_lim hpos_lim
    rw [neg_div, div_self hpos_lim] at hdiv
    exact hdiv

/-- Radial asymptotics along `bkCartanRay t` on the complement of a cap around `bkNorthPole`. -/
theorem bkPoissonIntertwiner_ray_tendsto_compl {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (ν : Measure BisectorSphere) [IsFiniteMeasure ν] (F : C(BisectorSphere, ℝ)) :
    let E := {ξ : BisectorSphere | r ≤ dist bkNorthPole ξ}
    Tendsto (fun t : ℝ => Real.exp (δ * t) *
        ∫ ξ in E, F (bkBoundaryAction (bkCartanRay t)⁻¹ ξ) *
          psKernel δ (spinFoot (bkCartanRay t)) ξ.val ∂ν)
      atTop (𝓝 (F bkSouthPole * ∫ ξ in E, (dist bkNorthPole ξ ^ 2 / 4) ^ (-δ) ∂ν)) := by
  intro E
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn F.continuous.continuousOn
  have hMnn : 0 ≤ M := (norm_nonneg (F bkSouthPole)).trans (hM bkSouthPole (Set.mem_univ _))
  let B : ℝ := M * (r ^ 2 / 4) ^ (-δ)
  have hscale (t : ℝ) (ξ : BisectorSphere) :
      Real.exp (δ * t) * psKernel δ (spinFoot (bkCartanRay t)) ξ.val =
        (dist bkNorthPole ξ ^ 2 / 4 +
          Real.exp (-2 * t) * (1 - dist bkNorthPole ξ ^ 2 / 4)) ^ (-δ) := by
    rw [psKernel_bkCartanRay]
    have hexp : Real.exp (δ * t) = (Real.exp (-t)) ^ (-δ) := by
      rw [Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; ring_nf
    rw [hexp, ← Real.mul_rpow (Real.exp_pos _).le]
    · congr 1
      have h1 : Real.exp (-t) * Real.exp t = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have h2 : Real.exp (-t) * Real.exp (-t) = Real.exp (-2 * t) := by
        rw [← Real.exp_add]; congr 1; ring
      linear_combination (dist bkNorthPole ξ ^ 2 / 4) * h1 +
        (1 - dist bkNorthPole ξ ^ 2 / 4) * h2
    · have hd : dist bkNorthPole ξ ^ 2 / 4 ≤ 1 := by
        rw [dist_bkNorthPole_sq]; nlinarith [bk_sphere_coord_sq ξ]
      exact add_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity))
        (mul_nonneg (Real.exp_pos _).le (by linarith))
  have hlim_int : Tendsto (fun t : ℝ => ∫ ξ in E,
      F (bkBoundaryAction (bkCartanRay t)⁻¹ ξ) *
        (Real.exp (δ * t) * psKernel δ (spinFoot (bkCartanRay t)) ξ.val) ∂ν)
      atTop (𝓝 (∫ ξ in E, F bkSouthPole * (dist bkNorthPole ξ ^ 2 / 4) ^ (-δ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => B) ?_ ?_ (integrable_const B) ?_
    · refine Eventually.of_forall fun t => ?_
      exact ((F.continuous.comp (bkBoundaryAction_continuous _)).mul
        (continuous_const.mul (boundary_poisson_continuous δ _ (spinFoot_mem _)))).aestronglyMeasurable
    · refine Eventually.of_forall fun t => ?_
      filter_upwards [ae_restrict_mem (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet]
        with ξ hξ
      have hdist_pos : 0 < dist bkNorthPole ξ ^ 2 / 4 := by
        have h1 : r ^ 2 ≤ dist bkNorthPole ξ ^ 2 := pow_le_pow_left₀ hr.le hξ 2
        have h2 : 0 < r ^ 2 := sq_pos_of_pos hr
        linarith
      have hbase_ge : r ^ 2 / 4 ≤ dist bkNorthPole ξ ^ 2 / 4 +
          Real.exp (-2 * t) * (1 - dist bkNorthPole ξ ^ 2 / 4) := by
        have h1 : r ^ 2 ≤ dist bkNorthPole ξ ^ 2 := pow_le_pow_left₀ hr.le hξ 2
        have hd : dist bkNorthPole ξ ^ 2 / 4 ≤ 1 := by
          rw [dist_bkNorthPole_sq]; nlinarith [bk_sphere_coord_sq ξ]
        have h2 : 0 ≤ Real.exp (-2 * t) * (1 - dist bkNorthPole ξ ^ 2 / 4) :=
          mul_nonneg (Real.exp_pos _).le (by linarith)
        linarith
      rw [hscale, norm_mul]
      have hrpow_nn : 0 ≤ (dist bkNorthPole ξ ^ 2 / 4 +
          Real.exp (-2 * t) * (1 - dist bkNorthPole ξ ^ 2 / 4)) ^ (-δ) :=
        Real.rpow_nonneg (by linarith [show 0 < r ^ 2 / 4 by positivity]) _
      rw [Real.norm_of_nonneg hrpow_nn]
      exact mul_le_mul (hM _ (Set.mem_univ _))
        (Real.rpow_le_rpow_of_nonpos (by positivity) hbase_ge (by linarith)) hrpow_nn hMnn
    · filter_upwards [ae_restrict_mem (isClosed_le continuous_const (continuous_const.dist continuous_id)).measurableSet]
        with ξ hξ
      have hne : ξ ≠ bkNorthPole := fun h0 => by
        have hξ' : r ≤ dist bkNorthPole ξ := hξ
        rw [h0, dist_self] at hξ'; linarith
      have h1 := F.continuous.continuousAt.tendsto.comp (bkBoundaryAction_cartanRay_inv_tendsto hne)
      have hneg2 : Tendsto (fun t : ℝ => Real.exp (-2 * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0))
      have hdist_pos : 0 < dist bkNorthPole ξ ^ 2 / 4 := by
        have h1' : r ^ 2 ≤ dist bkNorthPole ξ ^ 2 := pow_le_pow_left₀ hr.le hξ 2
        have h2' : 0 < r ^ 2 := sq_pos_of_pos hr
        linarith
      have h2 : Tendsto (fun t : ℝ => (dist bkNorthPole ξ ^ 2 / 4 +
          Real.exp (-2 * t) * (1 - dist bkNorthPole ξ ^ 2 / 4)) ^ (-δ))
          atTop (𝓝 ((dist bkNorthPole ξ ^ 2 / 4) ^ (-δ))) := by
        have hb : Tendsto (fun t : ℝ => dist bkNorthPole ξ ^ 2 / 4 +
            Real.exp (-2 * t) * (1 - dist bkNorthPole ξ ^ 2 / 4))
            atTop (𝓝 (dist bkNorthPole ξ ^ 2 / 4)) := by
          simpa using tendsto_const_nhds.add (hneg2.mul_const _)
        exact hb.rpow_const (Or.inl hdist_pos.ne')
      simp_rw [hscale]
      exact h1.mul h2
  rw [← integral_const_mul]
  refine hlim_int.congr fun t => ?_
  rw [← integral_const_mul]
  congr 1; funext ξ; ring

/-- Full radial asymptotics of `bkPoissonIntertwiner` along `bkCartanRay t` when the north
pole has a null neighborhood under `ν`. -/
theorem bkPoissonIntertwiner_ray_tendsto {δ r : ℝ} (hδ : 0 < δ) (hr : 0 < r)
    (ν : Measure BisectorSphere) [IsFiniteMeasure ν] (hnull : ν (bisectorCap bkNorthPole r) = 0)
    (F : C(BisectorSphere, ℝ)) :
    Tendsto (fun t : ℝ => Real.exp (δ * t) * bkPoissonIntertwiner δ ν F (bkCartanRay t))
      atTop (𝓝 (F bkSouthPole * ∫ ξ, (dist bkNorthPole ξ ^ 2 / 4) ^ (-δ) ∂ν)) := by
  let E : Set BisectorSphere := {ξ | r ≤ dist bkNorthPole ξ}
  have hcompl : Eᶜ = bisectorCap bkNorthPole r := by
    ext ξ; simp [E, bisectorCap, dist_comm]
  have hae : ν.restrict E = ν := by
    rw [Measure.restrict_eq_self_of_ae_mem]
    rw [ae_iff]
    change ν Eᶜ = 0
    rw [hcompl]; exact hnull
  have h := bkPoissonIntertwiner_ray_tendsto_compl hδ hr ν F
  dsimp only at h
  rw [show ν.restrict {ξ | r ≤ dist bkNorthPole ξ} = ν from hae] at h
  exact h

/-- Rank-one orthogonal projection onto a unit vector `v₀` in a complex Hilbert space. -/
def bkGroundRankOneProj {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (v₀ x : V) : V :=
  ⟪v₀, x⟫_ℂ • v₀

/-- Exact rank-one ground-state matrix coefficient formula. -/
theorem bkGroundRankOneProj_coeff {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (v₀ x y : V) (g : BKSpinGroup) :
    ⟪ρ.operator g (bkGroundRankOneProj v₀ x), bkGroundRankOneProj v₀ y⟫_ℂ =
      star ⟪v₀, x⟫_ℂ * ⟪v₀, y⟫_ℂ * ⟪ρ.operator g v₀, v₀⟫_ℂ := by
  simp only [bkGroundRankOneProj, map_smul, inner_smul_left, inner_smul_right,
    Complex.star_def]
  ring

/-- Orthogonal decomposition of any matrix coefficient along the closed cyclic ground
subspace `S = cl(span {ρ(h) v₀})` and its `G`-invariant orthogonal complement `W = Sᗮ`. -/
theorem bkCyclic_matrix_coeff_split {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (v₀ x y : V) (g : BKSpinGroup) :
    let S : Submodule ℂ V := (⨆ h : BKSpinGroup, ℂ ∙ ρ.operator h v₀).topologicalClosure
    let W : Submodule ℂ V := Sᗮ
    ⟪ρ.operator g x, y⟫_ℂ =
      ⟪ρ.operator g (S.orthogonalProjectionOnto x : V), (S.orthogonalProjectionOnto y : V)⟫_ℂ +
        ⟪ρ.operator g (W.orthogonalProjectionOnto x : V), (W.orthogonalProjectionOnto y : V)⟫_ℂ := by
  intro S W
  have hS_closed : IsClosed (S : Set V) := Submodule.isClosed_topologicalClosure _
  have : CompleteSpace S := hS_closed.completeSpace_coe
  have hS_inv : ∀ w ∈ S, ρ.operator g w ∈ S := by
    intro w hw
    have hpre : (⨆ h : BKSpinGroup, ℂ ∙ ρ.operator h v₀) ≤
        S.comap (ρ.operator g).toLinearMap := by
      refine iSup_le fun h => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
      change ρ.operator g (ρ.operator h v₀) ∈ S
      rw [← ρ.map_mul]
      exact Submodule.le_topologicalClosure _
        (le_iSup (fun k : BKSpinGroup => ℂ ∙ ρ.operator k v₀) (g * h)
          (Submodule.mem_span_singleton_self _))
    have hcl : S ≤ S.comap (ρ.operator g).toLinearMap :=
      Submodule.topologicalClosure_minimal _ hpre (hS_closed.preimage (ρ.operator g).continuous)
    exact hcl hw
  have hW_inv : ∀ w ∈ W, ρ.operator g w ∈ W := by
    intro w hw u hu
    have hginv : ρ.operator g⁻¹ u ∈ S := by
      have hpre : (⨆ h : BKSpinGroup, ℂ ∙ ρ.operator h v₀) ≤
          S.comap (ρ.operator g⁻¹).toLinearMap := by
        refine iSup_le fun h => Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
        change ρ.operator g⁻¹ (ρ.operator h v₀) ∈ S
        rw [← ρ.map_mul]
        exact Submodule.le_topologicalClosure _
          (le_iSup (fun k : BKSpinGroup => ℂ ∙ ρ.operator k v₀) (g⁻¹ * h)
            (Submodule.mem_span_singleton_self _))
      exact Submodule.topologicalClosure_minimal _ hpre
        (hS_closed.preimage (ρ.operator g⁻¹).continuous) hu
    have hi := (ρ.operator g).inner_map_map (ρ.operator g⁻¹ u) w
    rw [← ρ.map_mul, mul_inv_cancel, ρ.map_one] at hi
    rw [hi]
    exact hw _ hginv
  have hdecomp (z : V) : z = (S.orthogonalProjectionOnto z : V) + (W.orthogonalProjectionOnto z : V) := by
    have hW : (W.orthogonalProjectionOnto z : V) = z - (S.orthogonalProjectionOnto z : V) :=
      S.starProjection_orthogonal_val z
    rw [hW]; abel
  have hx := hdecomp x
  have hy := hdecomp y
  have hcross1 : ⟪ρ.operator g (S.orthogonalProjectionOnto x : V),
      (W.orthogonalProjectionOnto y : V)⟫_ℂ = 0 :=
    (W.orthogonalProjectionOnto y).property _ (hS_inv _ (S.orthogonalProjectionOnto x).property)
  have hcross2 : ⟪ρ.operator g (W.orthogonalProjectionOnto x : V),
      (S.orthogonalProjectionOnto y : V)⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp ((hW_inv _ (W.orthogonalProjectionOnto x).property) _
      (S.orthogonalProjectionOnto y).property)
  conv_lhs => rw [hx, hy]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right, hcross1, hcross2,
    add_zero, zero_add]

/-- Lifting the `F = 1` Poisson intertwiner `bkPoissonIntertwiner δ ν 1` to the ground state
vector in `SpinLp 1 μ`. -/
theorem bkSpinGround_intertwiner_lift (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] {δ : ℝ} {ν : Measure BisectorSphere} [IsFiniteMeasure ν]
    (hν : ν ≠ 0) (hinv : bkH3Invariant (bkAppendixH3Subgroup 1) (psPoissonIntegral δ ν))
    (hL2 : MemLp (fun g => (bkPoissonIntertwiner δ ν (fun _ => 1) g : ℂ)) 2
      (μ.restrict (spinDomain 1))) :
    ∃ v₀ : SpinLp 1 μ, v₀ ≠ 0 ∧
      spinLpRep 1 μ v₀ =ᵐ[μ] fun g => (bkPoissonIntertwiner δ ν (fun _ => 1) g : ℂ) := by
  have heq : (fun g => (bkPoissonIntertwiner δ ν (fun _ => 1) g : ℂ)) =
      fun g => (psPoissonIntegral δ ν (spinFoot g) : ℂ) := by
    funext g; rw [bkPoissonIntertwiner_one]
  rw [heq] at hL2 ⊢
  exact spinGround_rep 1 μ (psPoissonIntegral δ ν) hinv
    (fun z hz => ps_poisson_integral_pos δ ν hν hz) hL2

end Kontorovich.ApollonianLocalGlobal
