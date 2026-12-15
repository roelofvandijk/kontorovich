module

public import Kontorovich.ApollonianLocalGlobal.GapTubeTransfer
public import Kontorovich.ApollonianLocalGlobal.GapTubeWeights
public import Kontorovich.ApollonianLocalGlobal.GapTubeSpeed
public import Kontorovich.ApollonianLocalGlobal.GapTubeProper
public import Kontorovich.ApollonianLocalGlobal.H3Jacobian
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Uniform tube and path estimates for the Appendix A generators on any fixed compact core. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped BigOperators Classical ContDiff Matrix

private def bkGenNilpotent (a : BKGaussianSL2) : Matrix (Fin 2) (Fin 2) ℂ :=
  let M := (bkAppendixSpinEmbedding a).val
  if M.trace = 2 then M - 1 else -M - 1

private theorem bkGen_base_trace (i : Fin 3) :
    (bkAppendixSpinEmbedding (bkAppendixGenerator i)).val.trace = 2 := by
  fin_cases i <;> apply Complex.ext <;>
    norm_num [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map, bkAppendixGenerator,
      bkAppendixMatrix, Matrix.trace_fin_two, GaussianInt.toComplex_def₂]

private theorem bkGen_inv_trace (g : BKH3Spin) (h : g.val.trace = 2) :
    (g⁻¹).val.trace = 2 := by
  rw [Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  rw [Matrix.trace_fin_two] at h ⊢
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [add_comm]
  exact h

private theorem bkGen_trace_eq (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators) :
    (bkAppendixSpinEmbedding a).val.trace = 2 ∨ (bkAppendixSpinEmbedding a).val.trace = -2 := by
  obtain ⟨⟨i, inv, sgn⟩, _, rfl⟩ := Finset.mem_image.mp ha
  have hbase : (bkAppendixSpinEmbedding (bkAppendixGenerator i)).val.trace = 2 :=
    bkGen_base_trace i
  have hinv : (bkAppendixSpinEmbedding (if inv then (bkAppendixGenerator i)⁻¹
      else bkAppendixGenerator i)).val.trace = 2 := by
    cases inv
    · exact hbase
    · simp only [ite_true, map_inv]
      exact bkGen_inv_trace _ hbase
  cases sgn
  · exact Or.inl hinv
  · right
    have hneg : (bkAppendixSpinEmbedding (-if inv then (bkAppendixGenerator i)⁻¹
        else bkAppendixGenerator i)).val =
        -(bkAppendixSpinEmbedding (if inv then (bkAppendixGenerator i)⁻¹
          else bkAppendixGenerator i)).val := by
      ext r c
      simp [bkAppendixSpinEmbedding, Matrix.SpecialLinearGroup.map]
    simp only [ite_true]
    rw [hneg, Matrix.trace_neg, hinv]

/-- Smooth 1-parameter parabolic path in SL₂(ℂ) from `1` to `± a`. -/
def bkGeneratorMatrixPath (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators) (s : ℝ) :
    BKH3Spin :=
  let M := (bkAppendixSpinEmbedding a).val
  let N := if M.trace = 2 then M - 1 else -M - 1
  Matrix.SpecialLinearGroup.mk (1 + (s : ℂ) • N) (by
    have hdet : M.det = 1 := (bkAppendixSpinEmbedding a).det_coe
    rcases bkGen_trace_eq a ha with htr | htr
    · have htrM : M.trace = 2 := htr
      have hN : N = M - 1 := ite_eq_left htrM
      rw [hN, Matrix.det_fin_two]
      rw [Matrix.trace_fin_two] at htrM
      rw [Matrix.det_fin_two] at hdet
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, Fin.isValue]
      linear_combination (s : ℂ) ^ 2 * hdet + (s : ℂ) * (1 - (s : ℂ)) * htrM
    · have htrM : M.trace = -2 := htr
      have hne : M.trace ≠ 2 := by rw [htrM]; norm_num
      have hN : N = -M - 1 := ite_eq_right hne
      rw [hN, Matrix.det_fin_two]
      rw [Matrix.trace_fin_two] at htrM
      rw [Matrix.det_fin_two] at hdet
      simp only [Matrix.add_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
        Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Matrix.smul_apply, Matrix.sub_apply, Matrix.neg_apply, smul_eq_mul, Fin.isValue]
      linear_combination (s : ℂ) ^ 2 * hdet - (s : ℂ) * (1 - (s : ℂ)) * htrM)

private theorem bkH3Act_neg_spin (g : BKH3Spin) (z : BKH3Coordinates) :
    bkH3Act (-g) z = bkH3Act g z := by
  simp only [bkH3Act, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, neg_mul]
  have h1 : -(g 1 0 * z.1) + -g 1 1 = -(g 1 0 * z.1 + g 1 1) := by ring
  have h2 : ‖-(g 1 0 * z.1) + -g 1 1‖ ^ 2 + ‖-g 1 0‖ ^ 2 * z.2 ^ 2 =
      ‖g 1 0 * z.1 + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * z.2 ^ 2 := by
    rw [h1, norm_neg, norm_neg]
  rw [h2, h1]
  simp only [star_neg, neg_mul, mul_neg]
  apply Prod.ext
  · ring
  · ring

theorem bkGeneratorMatrixPath_zero (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators) :
    bkGeneratorMatrixPath a ha 0 = 1 := by
  apply Matrix.SpecialLinearGroup.ext
  intro i j
  simp [bkGeneratorMatrixPath]

theorem bkGeneratorMatrixPath_one_act (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators)
    (z : BKH3Coordinates) :
    bkH3Act (bkGeneratorMatrixPath a ha 1) z = bkH3Act (bkAppendixSpinEmbedding a) z := by
  let M := (bkAppendixSpinEmbedding a).val
  rcases bkGen_trace_eq a ha with htr | htr
  · have h1 : bkGeneratorMatrixPath a ha 1 = bkAppendixSpinEmbedding a := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      simp [bkGeneratorMatrixPath, htr]
    rw [h1]
  · have h1 : bkGeneratorMatrixPath a ha 1 = -bkAppendixSpinEmbedding a := by
      apply Matrix.SpecialLinearGroup.ext
      intro i j
      simp [bkGeneratorMatrixPath, htr]
      (ring_nf; dsimp only [Kontorovich.ApollonianLocalGlobal.bkAppendixSpinEmbedding]; norm_num)
    rw [h1, bkH3Act_neg_spin]

theorem bkGeneratorPath_contDiffOn (a : BKGaussianSL2) (ha : a ∈ bkAppendixGenerators) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × BKH3Coordinates => bkH3Act (bkGeneratorMatrixPath a ha p.1) p.2)
      (univ ×ˢ bkH3) := by
  let M := (bkAppendixSpinEmbedding a).val
  let N := if M.trace = 2 then M - 1 else -M - 1
  let A (s : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := 1 + (s : ℂ) • N
  have hA (i j : Fin 2) : ContDiff ℝ ∞ (fun p : ℝ × BKH3Coordinates => A p.1 i j) := by
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact contDiff_const.add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const)
  have hz1 : ContDiff ℝ ∞ (fun p : ℝ × BKH3Coordinates => p.2.1) := contDiff_fst.comp contDiff_snd
  have hz2 : ContDiff ℝ ∞ (fun p : ℝ × BKH3Coordinates => p.2.2) := contDiff_snd.comp contDiff_snd
  have hb : ContDiff ℝ ∞ (fun p : ℝ × BKH3Coordinates => A p.1 1 0 * p.2.1 + A p.1 1 1) :=
    ((hA 1 0).mul hz1).add (hA 1 1)
  have hnsq (f : ℝ × BKH3Coordinates → ℂ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun p => ‖f p‖ ^ 2) := by
    have h := ((Complex.reCLM.contDiff.comp hf).pow 2).add
      ((Complex.imCLM.contDiff.comp hf).pow 2)
    have heq : (fun p => ‖f p‖ ^ 2) = fun p => (Complex.reCLM (f p)) ^ 2 + (Complex.imCLM (f p)) ^ 2 := by
      funext p
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
      rfl
    rw [heq]
    exact h
  let den : ℝ × BKH3Coordinates → ℝ :=
    fun p => ‖A p.1 1 0 * p.2.1 + A p.1 1 1‖ ^ 2 + ‖A p.1 1 0‖ ^ 2 * p.2.2 ^ 2
  let num : ℝ × BKH3Coordinates → ℂ := fun p =>
    (A p.1 0 0 * p.2.1 + A p.1 0 1) * star (A p.1 1 0 * p.2.1 + A p.1 1 1) +
      A p.1 0 0 * star (A p.1 1 0) * ((p.2.2 : ℂ) ^ 2)
  have hd : ContDiff ℝ ∞ den := (hnsq _ hb).add ((hnsq _ (hA 1 0)).mul (hz2.pow 2))
  have hnum : ContDiff ℝ ∞ num :=
    (((hA 0 0).mul hz1).add (hA 0 1)).mul (Complex.conjCLE.contDiff.comp hb) |>.add
      (((hA 0 0).mul (Complex.conjCLE.contDiff.comp (hA 1 0))).mul
        ((Complex.ofRealCLM.contDiff.comp hz2).pow 2))
  have hpos : ∀ p ∈ (univ ×ˢ bkH3 : Set (ℝ × BKH3Coordinates)), den p ≠ 0 :=
    fun p hp => (bkH3_denom_pos (bkGeneratorMatrixPath a ha p.1) hp.2).ne'
  have hinv : ContDiffOn ℝ ∞ (fun p => (den p)⁻¹) (univ ×ˢ bkH3) :=
    hd.contDiffOn.inv hpos
  refine ((hinv.smul hnum.contDiffOn).prodMk (hz2.contDiffOn.div hd.contDiffOn hpos)).congr
    fun p _ => ?_
  simp only [bkH3Act, bkGeneratorMatrixPath]
  apply Prod.ext
  · change _ = (den p)⁻¹ • num p
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
    rfl
  · rfl

private theorem bkH3Act_contDiffOn_local (g : BKH3Spin) : ContDiffOn ℝ ∞ (bkH3Act g) bkH3 := by
  have hz1 : ContDiff ℝ ∞ (fun z : BKH3Coordinates => z.1) := contDiff_fst
  have hz2 : ContDiff ℝ ∞ (fun z : BKH3Coordinates => z.2) := contDiff_snd
  have hb : ContDiff ℝ ∞ (fun z : BKH3Coordinates => g.val 1 0 * z.1 + g.val 1 1) :=
    (contDiff_const.mul hz1).add contDiff_const
  have hnsq (f : BKH3Coordinates → ℂ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ (fun z => ‖f z‖ ^ 2) := by
    have h := ((Complex.reCLM.contDiff.comp hf).pow 2).add
      ((Complex.imCLM.contDiff.comp hf).pow 2)
    have heq : (fun z => ‖f z‖ ^ 2) = fun z => (Complex.reCLM (f z)) ^ 2 + (Complex.imCLM (f z)) ^ 2 := by
      funext z
      rw [Complex.sq_norm, Complex.normSq_apply, pow_two, pow_two]
      rfl
    rw [heq]
    exact h
  let den : BKH3Coordinates → ℝ :=
    fun z => ‖g.val 1 0 * z.1 + g.val 1 1‖ ^ 2 + ‖g.val 1 0‖ ^ 2 * z.2 ^ 2
  let num : BKH3Coordinates → ℂ := fun z =>
    (g.val 0 0 * z.1 + g.val 0 1) * star (g.val 1 0 * z.1 + g.val 1 1) +
      g.val 0 0 * star (g.val 1 0) * ((z.2 : ℂ) ^ 2)
  have hd : ContDiff ℝ ∞ den := (hnsq _ hb).add (contDiff_const.mul (hz2.pow 2))
  have hnum : ContDiff ℝ ∞ num :=
    (((contDiff_const.mul hz1).add contDiff_const).mul (Complex.conjCLE.contDiff.comp hb)).add
      (contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp hz2).pow 2))
  have hpos : ∀ z ∈ bkH3, den z ≠ 0 := fun z hz => (bkH3_denom_pos g hz).ne'
  have hinv : ContDiffOn ℝ ∞ (fun z => (den z)⁻¹) bkH3 := hd.contDiffOn.inv hpos
  refine ((hinv.smul hnum.contDiffOn).prodMk (hz2.contDiffOn.div hd.contDiffOn hpos)).congr
    fun z _ => ?_
  simp only [bkH3Act]
  apply Prod.ext
  · change _ = (den z)⁻¹ • num z
    rw [Complex.real_smul, Complex.ofReal_inv, inv_mul_eq_div]
  · rfl

/-- Compact tube enclosing all generator paths starting in `K`. -/
def bkGeneratorTube (K : Set BKH3Coordinates) : Set BKH3Coordinates :=
  ⋃ a : bkAppendixGenerators,
    (fun p : ℝ × BKH3Coordinates => bkH3Act (bkGeneratorMatrixPath a.1 a.2 p.1) p.2) ''
      (Icc 0 1 ×ˢ K)

theorem bkGeneratorTube_isCompact {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) :
    IsCompact (bkGeneratorTube K) := by
  refine isCompact_iUnion fun a => (isCompact_Icc.prod hK).image_of_continuousOn ?_
  exact (bkGeneratorPath_contDiffOn a.1 a.2).continuousOn.mono fun p hp => ⟨trivial, hKH hp.2⟩

theorem bkGeneratorTube_subset {K : Set BKH3Coordinates} (hKH : K ⊆ bkH3) :
    bkGeneratorTube K ⊆ bkH3 := by
  simp only [bkGeneratorTube, iUnion_subset_iff]
  rintro a _ ⟨⟨s, z⟩, ⟨_, hz⟩, rfl⟩
  exact bkH3Act_mem _ (hKH hz)

theorem bkGeneratorPath_speed_bound {K : Set BKH3Coordinates} (hK : IsCompact K)
    (hKH : K ⊆ bkH3) (hKne : K.Nonempty) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
      (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) (z : BKH3Coordinates) (_hz : z ∈ K),
      let w := deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) s
      (∑ j, bkH3VelocityCoord w j ^ 2) ≤ L ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.val ha s) z).2 ^ 2 := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ bkH3) :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_snd)
  have hpiece (a : bkAppendixGenerators) :
      ∃ La : ℝ, 1 ≤ La ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K,
        let w := deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.1 a.2 v) z) s
        (∑ j, bkH3VelocityCoord w j ^ 2) ≤
          La ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.1 a.2 s) z).2 ^ 2 := by
    let F : ℝ × BKH3Coordinates → BKH3Coordinates :=
      fun p => bkH3Act (bkGeneratorMatrixPath a.1 a.2 p.1) p.2
    have hF := bkGeneratorPath_contDiffOn a.1 a.2
    let W : ℝ × BKH3Coordinates → BKH3Coordinates := fun p => fderiv ℝ F p (1, 0)
    have hW : ContinuousOn W (univ ×ˢ bkH3) :=
      (hF.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
    have hVc (j : Fin 3) : Continuous (fun v : BKH3Coordinates => bkH3VelocityCoord v j) := by
      fin_cases j <;> simp [bkH3VelocityCoord] <;> fun_prop
    let Q (p : ℝ × BKH3Coordinates) : ℝ := (∑ j, bkH3VelocityCoord (W p) j ^ 2) / (F p).2 ^ 2
    have hQ : ContinuousOn Q (Icc 0 1 ×ˢ K) := by
      refine ContinuousOn.div ?_ ?_ fun p hp => pow_ne_zero 2 (bkH3Act_mem _ (hKH hp.2)).ne'
      · exact continuousOn_finsetSum _ fun j _ =>
          ((hVc j).comp_continuousOn (hW.mono (prod_mono (subset_univ _) hKH))).pow 2
      · exact (continuous_snd.comp_continuousOn
          (hF.continuousOn.mono (prod_mono (subset_univ _) hKH))).pow 2
    obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
      ⟨(0, hKne.some), left_mem_Icc.mpr zero_le_one, hKne.some_mem⟩ hQ
    let La := max 1 (Real.sqrt (max 0 (Q p₀)))
    refine ⟨La, le_max_left _ _, fun s hs z hz => ?_⟩
    have hdiff : DifferentiableAt ℝ F (s, z) :=
      (hF.differentiableOn (by simp) (s, z) ⟨trivial, hKH hz⟩).differentiableAt
        (hopen.mem_nhds ⟨trivial, hKH hz⟩)
    have hp_d : HasDerivAt (fun v : ℝ => (v, z)) (1, 0) s :=
      HasDerivAt.prodMk (hasDerivAt_id' s) (hasDerivAt_const s z)
    have hWeq : deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.1 a.2 v) z) s = W (s, z) :=
      (HasFDerivAt.comp_hasDerivAt_of_eq s hdiff.hasFDerivAt hp_d rfl).deriv
    rw [hWeq]
    refine (div_le_iff₀ (sq_pos_of_pos (bkH3Act_mem _ (hKH hz)))).mp ?_
    calc Q (s, z) ≤ Q p₀ := hp₀ ⟨hs, hz⟩
      _ ≤ max 0 (Q p₀) := le_max_right _ _
      _ = (Real.sqrt (max 0 (Q p₀))) ^ 2 := (Real.sq_sqrt (le_max_left _ _)).symm
      _ ≤ La ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2
  choose La hLa1 hLa using hpiece
  have hneG : (Finset.univ : Finset bkAppendixGenerators).Nonempty := by
    refine ⟨⟨_, Finset.mem_image.mpr ⟨(0, false, false), Finset.mem_univ _, rfl⟩⟩, Finset.mem_univ _⟩
  let L := Finset.univ.sup' hneG (fun a : bkAppendixGenerators => La a)
  have hL1 : 1 ≤ L := by
    obtain ⟨a, ha⟩ := hneG
    exact (hLa1 a).trans (Finset.le_sup' La ha)
  refine ⟨L, hL1, fun a ha s hs z hz => ?_⟩
  have hle : La ⟨a.val, ha⟩ ≤ L := Finset.le_sup' La (Finset.mem_univ _)
  exact (hLa ⟨a.val, ha⟩ s hs z hz).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith [hLa1 ⟨a.val, ha⟩]) hle 2) (sq_nonneg _))

private theorem bkFibre_contDiffOn {q : ℕ} (u : BKH3Coordinates → ℝ) (hu : ContDiffOn ℝ ∞ u bkH3)
    (x : BKAppendixQuotient q) : ContDiffOn ℝ ∞ (fun w => bkAppendixFibre q u w x) bkH3 := by
  let g := bkAppendixSpinEmbedding
    (Classical.choose ((bkAppendixReduction q).subgroupMap_surjective bkAppendixGroup x)).val
  exact hu.comp (bkH3Act_contDiffOn_local g) (fun w hw => bkH3Act_mem g hw)

private theorem bkH3_withDensity_finite {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) :
    IsFiniteMeasure ((volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))) := by
  have hc : ContinuousOn (fun z : BKH3Coordinates => 1 / z.2 ^ 3) K :=
    continuousOn_const.div (continuous_snd.continuousOn.pow 3)
      (fun z hz => pow_ne_zero 3 (show 0 < z.2 from hKH hz).ne')
  have hi : IntegrableOn (fun z : BKH3Coordinates => 1 / z.2 ^ 3) K :=
    hc.integrableOn_compact hK
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (∫⁻ z in K, ENNReal.ofReal (1 / z.2 ^ 3)) = ENNReal.ofReal (∫ z in K, 1 / z.2 ^ 3) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi]
    filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
    exact div_nonneg zero_le_one (pow_nonneg (show 0 < z.2 from hKH hz).le 3)
  rw [heq]
  exact ENNReal.ofReal_lt_top

private theorem bkTube_slice_le {q : ℕ} [NeZero q] {K : Set BKH3Coordinates}
    (hK : IsCompact K) (hKH : K ⊆ bkH3) {φ u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ ∞ u bkH3)
    (hφ_cont : ContinuousOn φ (bkGeneratorTube K))
    {m_tube M_ov E : ℝ} (hm_tube : 0 < m_tube)
    (hm_le : ∀ p ∈ bkGeneratorTube K, m_tube ≤ φ p ^ 2)
    (hoverlap : ∫ p in bkGeneratorTube K,
      (∑ x : BKAppendixQuotient q, φ p ^ 2 *
        bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤ M_ov * E)
    (hint_tube : ∀ x : BKAppendixQuotient q,
      IntegrableOn (bkH3EnergyDensity (fun w => bkAppendixFibre q u w x)) (bkGeneratorTube K))
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
    (L t : ℝ) (hLpos : 0 < L) (ht : t ∈ Icc 0 L)
    (d : BKAppendixQuotient q → BKH3Coordinates → ℝ)
    (hd_cont : ∀ x, ContinuousOn (d x) K)
    (hpt : ∀ z ∈ K, ∀ x, d x z ^ 2 ≤
      (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z).2 ^ 3 *
        bkH3EnergyDensity (fun w => bkAppendixFibre q u w x)
          (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z)) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    (∑ x : BKAppendixQuotient q, ∫ z, d x z ^ 2 ∂μ) ≤ (M_ov / m_tube) * E := by
  intro μ
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  let _ : IsFiniteMeasure μ := bkH3_withDensity_finite hK hKH
  have hμK : ∀ᵐ z ∂μ, z ∈ K := by
    rw [ae_iff]
    change ((volume.restrict K).withDensity fun z => ENNReal.ofReal (1 / z.2 ^ 3)) Kᶜ = 0
    rw [withDensity_apply _ hK.measurableSet.compl,
      Measure.restrict_restrict hK.measurableSet.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hcont_int {f : BKH3Coordinates → ℝ} (hf : ContinuousOn f K) : Integrable f μ := by
    by_cases hne : K.Nonempty
    · obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hne hf.norm
      refine Integrable.mono' (integrable_const ‖f z₀‖) ?_ ?_
      · exact (hf.aestronglyMeasurable hK.measurableSet).mono_ac
          (withDensity_absolutelyContinuous _ _)
      · filter_upwards [hμK] with z hz; exact hz₀ hz
    · have hμ0 : μ = 0 := by simp [μ, Set.not_nonempty_iff_eq_empty.mp hne]
      rw [hμ0]; exact integrable_zero_measure
  have hE_cont (x : BKAppendixQuotient q) :
      ContinuousOn (bkH3EnergyDensity (fun w => bkAppendixFibre q u w x)) bkH3 := by
    unfold bkH3EnergyDensity
    refine (continuousOn_finsetSum _ fun j _ =>
      ((bkH3_contDiffOn_partial j (bkFibre_contDiffOn u hu x)).continuousOn).pow 2).div
      continuous_snd.continuousOn fun z hz => (show 0 < z.2 from hz).ne'
  let g := bkGeneratorMatrixPath a.val ha (t / L)
  have h1 (x : BKAppendixQuotient q) : (∫ z, d x z ^ 2 ∂μ) ≤
      ∫ p in bkGeneratorTube K, bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p := by
    let ux := fun w => bkAppendixFibre q u w x
    let Fg (z : BKH3Coordinates) : ℝ := (bkH3Act g z).2 ^ 3 * bkH3EnergyDensity ux (bkH3Act g z)
    have hFg_c : ContinuousOn Fg K :=
      ((continuous_snd.comp_continuousOn (bkH3Act_contDiffOn_local g).continuousOn).pow 3 |>.mul
        ((hE_cont x).comp (bkH3Act_contDiffOn_local g).continuousOn
          fun z hz => bkH3Act_mem g hz)).mono hKH
    have hle1 : (∫ z, d x z ^ 2 ∂μ) ≤ ∫ z, Fg z ∂μ := by
      refine integral_mono_ae (hcont_int ((hd_cont x).pow 2)) (hcont_int hFg_c) ?_
      filter_upwards [hμK] with z hz; exact hpt z hz x
    have hm_w : Measurable (fun z : BKH3Coordinates => ENNReal.ofReal (1 / z.2 ^ 3)) :=
      (measurable_const.div (measurable_snd.pow_const 3)).ennreal_ofReal
    have hdens : (∫ z, Fg z ∂μ) =
        ∫ z in K, |(fderiv ℝ (bkH3Act g) z).det| • bkH3EnergyDensity ux (bkH3Act g z) := by
      rw [show μ = (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3)) from rfl,
        integral_withDensity_eq_integral_toReal_smul hm_w (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun hK.measurableSet fun z hz => ?_
      have hyz : 0 < z.2 := hKH hz
      have hygz : 0 < (bkH3Act g z).2 := bkH3Act_mem g hyz
      rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul, bkH3Act_abs_det g hyz]
      dsimp only [Fg]; field_simp [hyz.ne', hygz.ne']
    have himg : (∫ z in K, |(fderiv ℝ (bkH3Act g) z).det| • bkH3EnergyDensity ux (bkH3Act g z)) =
        ∫ p in bkH3Act g '' K, bkH3EnergyDensity ux p := by
      refine (integral_image_eq_integral_abs_det_fderiv_smul volume hK.measurableSet
        (fun z hz => (bkH3Act_differentiable g (hKH hz)).hasFDerivAt.hasFDerivWithinAt) ?_
        (bkH3EnergyDensity ux)).symm
      intro z₁ hz₁ z₂ hz₂ hzeq
      have e := congrArg (bkH3Act g⁻¹) hzeq
      rwa [← bkH3Act_mul _ _ (hKH hz₁), ← bkH3Act_mul _ _ (hKH hz₂),
        inv_mul_cancel, bkH3Act_one (hKH hz₁), bkH3Act_one (hKH hz₂)] at e
    have hsub : bkH3Act g '' K ⊆ bkGeneratorTube K := by
      rintro p ⟨z, hz, rfl⟩
      exact mem_iUnion.mpr ⟨⟨a.val, ha⟩, (t / L, z),
        ⟨⟨div_nonneg ht.1 hLpos.le, (div_le_one hLpos).mpr ht.2⟩, hz⟩, rfl⟩
    have hmono : (∫ p in bkH3Act g '' K, bkH3EnergyDensity ux p) ≤
        ∫ p in bkGeneratorTube K, bkH3EnergyDensity ux p := by
      refine setIntegral_mono_set (hint_tube x) ?_ (Filter.Eventually.of_forall fun _ h => hsub h)
      filter_upwards [ae_restrict_mem (bkGeneratorTube_isCompact hK hKH).measurableSet] with p hp
      exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (show 0 < p.2 from bkGeneratorTube_subset hKH hp).le
    exact hle1.trans (hdens.symm ▸ (himg ▸ hmono))
  have hint_phi : IntegrableOn (fun p => ∑ x : BKAppendixQuotient q,
      φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) (bkGeneratorTube K) := by
    refine (ContinuousOn.integrableOn_compact (bkGeneratorTube_isCompact hK hKH) ?_)
    exact continuousOn_finsetSum _ fun x _ =>
      (hφ_cont.pow 2).mul ((hE_cont x).mono (bkGeneratorTube_subset hKH))
  calc (∑ x, ∫ z, d x z ^ 2 ∂μ)
      ≤ ∑ x, ∫ p in bkGeneratorTube K,
          bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p := Finset.sum_le_sum fun x _ => h1 x
    _ = ∫ p in bkGeneratorTube K,
          ∑ x, bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p :=
        (integral_finsetSum _ fun x _ => hint_tube x).symm
    _ ≤ (1 / m_tube) * ∫ p in bkGeneratorTube K,
          ∑ x, φ p ^ 2 * bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p := by
        rw [← integral_const_mul]
        refine setIntegral_mono_on (integrable_finsetSum Finset.univ fun x _ => hint_tube x)
          (hint_phi.const_mul _) (bkGeneratorTube_isCompact hK hKH).measurableSet fun p hp => ?_
        rw [one_div, le_inv_mul_iff₀ hm_tube, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hm_le p hp) ?_
        exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)
          (show 0 < p.2 from bkGeneratorTube_subset hKH hp).le
    _ ≤ (1 / m_tube) * (M_ov * E) := mul_le_mul_of_nonneg_left hoverlap (by positivity)
    _ = (M_ov / m_tube) * E := by ring

private theorem bkTube_prod_integrable {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {L : ℝ} (hLpos : 0 < L)
    (d : BKH3Coordinates → BKAppendixQuotient q → ℝ → ℝ)
    (hd_cont : ∀ x, ContinuousOn (fun p : ℝ × BKH3Coordinates => d p.2 x p.1) (univ ×ˢ bkH3)) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    ∀ x, Integrable (fun p : ℝ × BKH3Coordinates => d p.2 x p.1 ^ 2)
      ((volume.restrict (uIoc 0 L)).prod μ) := by
  intro μ x
  let _ : IsFiniteMeasure μ := bkH3_withDensity_finite hK hKH
  have hμK : ∀ᵐ z ∂μ, z ∈ K := by
    rw [ae_iff]
    change ((volume.restrict K).withDensity fun z => ENNReal.ofReal (1 / z.2 ^ 3)) Kᶜ = 0
    rw [withDensity_apply _ hK.measurableSet.compl,
      Measure.restrict_restrict hK.measurableSet.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hcont_p : ContinuousOn (fun p : ℝ × BKH3Coordinates => d p.2 x p.1 ^ 2) (Icc 0 L ×ˢ K) :=
    ((hd_cont x).pow 2).mono fun p hp => ⟨trivial, hKH hp.2⟩
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_Icc.prod hK).exists_isMaxOn
    ⟨(0, hKne.some), left_mem_Icc.mpr hLpos.le, hKne.some_mem⟩ hcont_p
  have hsub : uIoc 0 L ⊆ Icc 0 L := by rw [uIoc_of_le hLpos.le]; exact Ioc_subset_Icc_self
  let _ : IsFiniteMeasure (volume.restrict (uIoc 0 L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_uIoc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.mono' (integrable_const (d p₀.2 x p₀.1 ^ 2)) ?_ ?_
  · have hm : AEStronglyMeasurable (fun p : ℝ × BKH3Coordinates => d p.2 x p.1 ^ 2)
        ((volume.restrict (uIoc 0 L)).prod (volume.restrict K)) := by
      rw [Measure.prod_restrict]
      exact (hcont_p.mono (prod_mono hsub Subset.rfl)).aestronglyMeasurable
        (measurableSet_uIoc.prod hK.measurableSet)
    exact hm.mono_ac (Measure.AbsolutelyContinuous.rfl.prod (withDensity_absolutelyContinuous _ _))
  · have hae : ∀ᵐ p ∂(volume.restrict (uIoc 0 L)).prod μ, p ∈ uIoc 0 L ×ˢ K := by
      rw [Measure.ae_prod_mem_iff_ae_ae_mem (measurableSet_uIoc.prod hK.measurableSet)]
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      filter_upwards [hμK] with z hz
      exact ⟨ht, hz⟩
    filter_upwards [hae] with p hp
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hp₀ ⟨hsub hp.1, hp.2⟩

private theorem bkTube_pointwise_deriv_sq_le {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hKH : K ⊆ bkH3)
    {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3)
    {L : ℝ} (hLpos : 0 < L)
    (hspeed : ∀ (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
      (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) (z : BKH3Coordinates) (_hz : z ∈ K),
      (∑ j, bkH3VelocityCoord (deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) s) j ^ 2) ≤
        L ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.val ha s) z).2 ^ 2)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
    {t : ℝ} (ht : t ∈ Icc 0 L) {z : BKH3Coordinates} (hz : z ∈ K) (x : BKAppendixQuotient q) :
    deriv (fun v => bkAppendixFibre q u (bkH3Act (bkGeneratorMatrixPath a.val ha (v / L)) z) x) t ^ 2 ≤
      (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z).2 ^ 3 *
        bkH3EnergyDensity (fun w => bkAppendixFibre q u w x)
          (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z) := by
  let F : ℝ × BKH3Coordinates → BKH3Coordinates :=
    fun p => bkH3Act (bkGeneratorMatrixPath a.val ha p.1) p.2
  have hF := bkGeneratorPath_contDiffOn a.val ha
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ bkH3) :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_snd)
  have hdiff : DifferentiableAt ℝ F (t / L, z) :=
    (hF.differentiableOn (by simp) (t / L, z) ⟨trivial, hKH hz⟩).differentiableAt
      (hopen.mem_nhds ⟨trivial, hKH hz⟩)
  have hWeq : deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) (t / L) =
      fderiv ℝ F (t / L, z) (1, 0) :=
    (HasFDerivAt.comp_hasDerivAt_of_eq (t / L) hdiff.hasFDerivAt
      (HasDerivAt.prodMk (hasDerivAt_id' (t / L)) (hasDerivAt_const (t / L) z)) rfl).deriv
  have hd_L : HasDerivAt (fun v : ℝ => v / L) (1 / L) t := by
    simpa using (hasDerivAt_id' t).div_const L
  have hp_L : HasDerivAt (fun v : ℝ => (v / L, z)) (1 / L, 0) t :=
    HasDerivAt.prodMk hd_L (hasDerivAt_const t z)
  have hγ_deriv : HasDerivAt (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha (v / L)) z)
      ((1 / L) • fderiv ℝ F (t / L, z) (1, 0)) t := by
    have hsm : ((1 / L) • (1, (0 : BKH3Coordinates)) : ℝ × BKH3Coordinates) = (1 / L, 0) := by
      apply Prod.ext <;> simp [smul_eq_mul]
    have hres := HasFDerivAt.comp_hasDerivAt_of_eq t hdiff.hasFDerivAt hp_L rfl
    rwa [← hsm, map_smul] at hres
  have hvc (j : Fin 3) : bkH3VelocityCoord ((1 / L) • fderiv ℝ F (t / L, z) (1, 0)) j =
      (1 / L) * bkH3VelocityCoord (fderiv ℝ F (t / L, z) (1, 0)) j := by
    fin_cases j <;> simp [bkH3VelocityCoord, Complex.mul_re, Complex.mul_im, smul_eq_mul]
  have hspeed_t : (∑ j, bkH3VelocityCoord ((1 / L) • fderiv ℝ F (t / L, z) (1, 0)) j ^ 2) ≤
      (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z).2 ^ 2 := by
    simp_rw [hvc, mul_pow, ← Finset.mul_sum, ← hWeq]
    have hs := hspeed a ha (t / L) ⟨div_nonneg ht.1 hLpos.le, (div_le_one hLpos).mpr ht.2⟩ z hz
    calc (1 / L) ^ 2 * (∑ j, bkH3VelocityCoord
          (deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) (t / L)) j ^ 2)
        ≤ (1 / L) ^ 2 * (L ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z).2 ^ 2) :=
          mul_le_mul_of_nonneg_left hs (sq_nonneg _)
      _ = (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z).2 ^ 2 := by field_simp [hLpos.ne']
  have hdiff_ux : DifferentiableAt ℝ (fun w => bkAppendixFibre q u w x)
      (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z) :=
    ((bkFibre_contDiffOn u hu x).differentiableOn (by simp)
      (bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z)
      (bkH3Act_mem _ (hKH hz))).differentiableAt
      ((isOpen_lt continuous_const continuous_snd).mem_nhds (bkH3Act_mem _ (hKH hz)))
  exact @bkH3_path_deriv_sq_le (fun w => bkAppendixFibre q u w x)
    (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha (v / L)) z) t
    ((1 / L) • fderiv ℝ F (t / L, z) (1, 0))
    (bkH3Act_mem _ (hKH hz)) hdiff_ux hγ_deriv hspeed_t

private theorem bkTube_energy_le {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {φ u : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hu : ContDiffOn ℝ ∞ u bkH3)
    {m_tube E M_ov L : ℝ} (hm_tube : 0 < m_tube) (hLpos : 0 < L)
    (hm_le : ∀ z ∈ bkGeneratorTube K, m_tube ≤ φ z ^ 2)
    (hoverlap : ∫ p in bkGeneratorTube K,
      (∑ x : BKAppendixQuotient q, φ p ^ 2 *
        bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤ M_ov * E)
    (hint_tube : ∀ x : BKAppendixQuotient q,
      IntegrableOn (bkH3EnergyDensity (fun w => bkAppendixFibre q u w x))
        (bkGeneratorTube K))
    (hspeed : ∀ (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
      (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) (z : BKH3Coordinates) (_hz : z ∈ K),
      (∑ j, bkH3VelocityCoord (deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) s) j ^ 2) ≤
        L ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.val ha s) z).2 ^ 2)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
    (d : BKH3Coordinates → BKAppendixQuotient q → ℝ → ℝ)
    (hd_cont : ∀ x, ContinuousOn (fun p : ℝ × BKH3Coordinates => d p.2 x p.1) (univ ×ˢ bkH3))
    (hd_eq : ∀ z ∈ bkH3, ∀ x t, d z x t =
      deriv (fun v => bkAppendixFibre q u (bkH3Act (bkGeneratorMatrixPath a.val ha (v / L)) z) x) t) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    Integrable (fun z => ∑ x, (∫ t in 0..L, d z x t ^ 2)) μ ∧
      (∫ z, ∑ x, (∫ t in 0..L, d z x t ^ 2) ∂μ) ≤ (L * (M_ov / m_tube)) * E := by
  intro μ
  let _ : (volume : Measure BKH3Coordinates).IsAddHaarMeasure :=
    inferInstanceAs ((volume : Measure ℂ).prod (volume : Measure ℝ)).IsAddHaarMeasure
  let _ : IsFiniteMeasure μ := bkH3_withDensity_finite hK hKH
  have hprod_int := bkTube_prod_integrable hK hKH hKne hLpos d hd_cont
  have hint_t (x : BKAppendixQuotient q) :
      IntervalIntegrable (fun t => ∫ z, d z x t ^ 2 ∂μ) volume 0 L := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hLpos.le, IntegrableOn, ← uIoc_of_le hLpos.le]
    exact (hprod_int x).integral_prod_left
  refine ⟨integrable_finsetSum Finset.univ fun x _ => by
    simpa only [intervalIntegral.integral_of_le hLpos.le, uIoc_of_le hLpos.le] using
      (hprod_int x).integral_prod_right, ?_⟩
  calc (∫ z, ∑ x, (∫ t in 0..L, d z x t ^ 2) ∂μ)
      = ∑ x, ∫ z, (∫ t in 0..L, d z x t ^ 2) ∂μ :=
        integral_finsetSum Finset.univ fun x _ => by
          simpa only [intervalIntegral.integral_of_le hLpos.le, uIoc_of_le hLpos.le] using
            (hprod_int x).integral_prod_right
    _ = ∑ x, ∫ t in 0..L, (∫ z, d z x t ^ 2 ∂μ) :=
        Finset.sum_congr rfl fun x _ => (intervalIntegral_integral_swap (hprod_int x)).symm
    _ = ∫ t in 0..L, (∑ x, ∫ z, d z x t ^ 2 ∂μ) :=
        (intervalIntegral.integral_finsetSum fun x _ => hint_t x).symm
    _ ≤ ∫ t in 0..L, (M_ov / m_tube) * E := by
        have hsum_int : IntervalIntegrable (fun t => ∑ x, ∫ z, d z x t ^ 2 ∂μ) volume 0 L := by
          have heq : (fun t => ∑ x, ∫ z, d z x t ^ 2 ∂μ) =
              ∑ x : BKAppendixQuotient q, fun t => ∫ z, d z x t ^ 2 ∂μ := by
            ext t; simp [Finset.sum_apply]
          rw [heq]
          exact IntervalIntegrable.sum Finset.univ fun x _ => hint_t x
        refine intervalIntegral.integral_mono_on hLpos.le hsum_int intervalIntegrable_const
          fun t ht => bkTube_slice_le hK hKH hu (hφ.continuousOn.mono (bkGeneratorTube_subset hKH))
            hm_tube hm_le hoverlap hint_tube a ha L t hLpos ht (fun x z => d z x t)
            (fun x => ((hd_cont x).comp (continuous_const.prodMk continuous_id).continuousOn
              fun z hz => ⟨trivial, hKH hz⟩))
            fun z hz x => by
              rw [hd_eq z (hKH hz) x t]
              exact bkTube_pointwise_deriv_sq_le hKH hu hLpos hspeed a ha ht hz x
    _ = (L * (M_ov / m_tube)) * E := by
        rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring

private def bkGenTubePath (L : ℝ) (a : bkAppendixGroup) (z : BKH3Coordinates) (t : ℝ) :
    BKH3Coordinates :=
  @dite _ (a.val ∈ bkAppendixGenerators) (Classical.propDecidable _)
    (fun ha => bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z)
    (fun _ => z)

private def bkGenTubeDisp (q : ℕ) [NeZero q] (L : ℝ) (u : BKH3Coordinates → ℝ)
    (a : bkAppendixGroup) (z : BKH3Coordinates) (x : BKAppendixQuotient q) (t : ℝ) : ℝ :=
  deriv (fun v => bkAppendixFibre q u (bkGenTubePath L a z v) x) t

private theorem bkGenTubePath_eq {L : ℝ} {a : bkAppendixGroup} (ha : a.val ∈ bkAppendixGenerators)
    (z : BKH3Coordinates) (t : ℝ) :
    bkGenTubePath L a z t = bkH3Act (bkGeneratorMatrixPath a.val ha (t / L)) z :=
  dite_eq_left ha

private theorem bkContDiffOn_scale_fst {L : ℝ} {F : ℝ × BKH3Coordinates → BKH3Coordinates}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ bkH3)) :
    ContDiffOn ℝ ∞ (fun p : ℝ × BKH3Coordinates => F (p.1 / L, p.2)) (univ ×ˢ bkH3) := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × BKH3Coordinates => (p.1 / L, p.2)) :=
    (contDiff_fst.div_const L).prodMk contDiff_snd
  exact hF.comp h1.contDiffOn fun _ hp => ⟨trivial, hp.2⟩

private theorem bkDeriv_slice_continuousOn {F : ℝ × BKH3Coordinates → ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ bkH3)) :
    ContinuousOn (fun p : ℝ × BKH3Coordinates => deriv (fun v : ℝ => F (v, p.2)) p.1)
      (univ ×ˢ bkH3) := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ bkH3) :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_snd)
  have hc : ContinuousOn (fun p : ℝ × BKH3Coordinates => fderiv ℝ F p (1, 0)) (univ ×ˢ bkH3) :=
    (hF.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_apply continuousOn_const
  refine hc.congr fun p hp => ?_
  have hdiff : DifferentiableAt ℝ F p :=
    (hF.differentiableOn (by simp) p hp).differentiableAt (hopen.mem_nhds hp)
  have hp_d : HasDerivAt (fun v : ℝ => (v, p.2)) (1, 0) p.1 :=
    HasDerivAt.prodMk (hasDerivAt_id' p.1) (hasDerivAt_const p.1 p.2)
  exact (HasFDerivAt.comp_hasDerivAt_of_eq p.1 hdiff.hasFDerivAt hp_d rfl).deriv

private theorem bkContinuousOn_slice {F : ℝ × BKH3Coordinates → ℝ}
    (hF : ContinuousOn F (univ ×ˢ bkH3)) {L : ℝ} {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    ContinuousOn (fun t : ℝ => F (t, z)) (Icc 0 L) :=
  hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ _ => ⟨trivial, hz⟩

private theorem bkHasDerivAt_slice {F : ℝ × BKH3Coordinates → ℝ}
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ bkH3)) {z : BKH3Coordinates} (hz : z ∈ bkH3) (t : ℝ) :
    HasDerivAt (fun v : ℝ => F (v, z)) (deriv (fun v : ℝ => F (v, z)) t) t := by
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ bkH3) :=
    isOpen_univ.prod (isOpen_lt continuous_const continuous_snd)
  have hdiff : DifferentiableAt ℝ F (t, z) :=
    (hF.differentiableOn (by simp) (t, z) ⟨trivial, hz⟩).differentiableAt
      (hopen.mem_nhds ⟨trivial, hz⟩)
  have hp_d : HasDerivAt (fun v : ℝ => (v, z)) (1, 0) t :=
    HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t z)
  exact (HasFDerivAt.comp_hasDerivAt_of_eq t hdiff.hasFDerivAt hp_d rfl).differentiableAt.hasDerivAt

private theorem bkGenTubePath_smooth {q : ℕ} [NeZero q] {L : ℝ} {u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ ∞ u bkH3) (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
    (x : BKAppendixQuotient q) :
    ContDiffOn ℝ ∞ (fun p : ℝ × BKH3Coordinates =>
      bkAppendixFibre q u (bkGenTubePath L a p.2 p.1) x) (univ ×ˢ bkH3) := by
  have hcomp : (fun p : ℝ × BKH3Coordinates => bkAppendixFibre q u (bkGenTubePath L a p.2 p.1) x) =
      fun p => bkAppendixFibre q u (bkH3Act (bkGeneratorMatrixPath a.val ha (p.1 / L)) p.2) x := by
    funext p; rw [bkGenTubePath_eq ha]
  rw [hcomp]
  have h2 := bkContDiffOn_scale_fst (L := L) (bkGeneratorPath_contDiffOn a.val ha)
  exact (bkFibre_contDiffOn u hu x).comp h2 fun _ hp => bkH3Act_mem _ hp.2

private theorem bkGenTubeDisp_cont {q : ℕ} [NeZero q] {L : ℝ} {u : BKH3Coordinates → ℝ}
    (hu : ContDiffOn ℝ ∞ u bkH3) (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
    (x : BKAppendixQuotient q) :
    ContinuousOn (fun p : ℝ × BKH3Coordinates => bkGenTubeDisp q L u a p.2 x p.1) (univ ×ˢ bkH3) :=
  bkDeriv_slice_continuousOn (bkGenTubePath_smooth (L := L) hu a ha x)

private theorem bkGenTubeDisp_eq {q : ℕ} [NeZero q] {L : ℝ} {u : BKH3Coordinates → ℝ}
    {a : bkAppendixGroup} (ha : a.val ∈ bkAppendixGenerators) (z : BKH3Coordinates)
    (x : BKAppendixQuotient q) (t : ℝ) :
    bkGenTubeDisp q L u a z x t =
      deriv (fun v => bkAppendixFibre q u (bkH3Act (bkGeneratorMatrixPath a.val ha (v / L)) z) x) t := by
  dsimp only [bkGenTubeDisp]
  simp_rw [bkGenTubePath_eq ha]

private theorem bkGenTube_hends {L : ℝ} (hLpos : 0 < L) (μ : Measure BKH3Coordinates)
    (hμH3 : ∀ᵐ z ∂μ, z ∈ bkH3) (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) :
    ∀ᵐ z ∂μ, bkGenTubePath L a z 0 = z ∧
      bkGenTubePath L a z L = bkH3Act (bkAppendixSpinEmbedding a.val) z := by
  filter_upwards [hμH3] with z hz
  refine ⟨?_, ?_⟩
  · rw [bkGenTubePath_eq ha, zero_div, bkGeneratorMatrixPath_zero, bkH3Act_one hz]
  · rw [bkGenTubePath_eq ha, div_self hLpos.ne', bkGeneratorMatrixPath_one_act]

private theorem bkGenTube_hpath {q : ℕ} [NeZero q] {L : ℝ} (hLpos : 0 < L)
    {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3)
    (μ : Measure BKH3Coordinates) (hμH3 : ∀ᵐ z ∂μ, z ∈ bkH3)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) :
    ∀ᵐ z ∂μ, 0 ≤ L ∧ L ≤ L ∧ ∀ x : BKAppendixQuotient q,
      ContinuousOn (fun t => bkAppendixFibre q u (bkGenTubePath L a z t) x) (Icc 0 L) ∧
      (∀ t ∈ Ioo 0 L, HasDerivAt (fun v => bkAppendixFibre q u (bkGenTubePath L a z v) x)
        (bkGenTubeDisp q L u a z x t) t) ∧
      IntervalIntegrable (bkGenTubeDisp q L u a z x) volume 0 L ∧
      IntervalIntegrable (fun t => bkGenTubeDisp q L u a z x t ^ 2) volume 0 L := by
  filter_upwards [hμH3] with z hz
  refine ⟨hLpos.le, le_rfl, fun x => ?_⟩
  have hps := bkGenTubePath_smooth (L := L) hu a ha x
  have hs := bkContinuousOn_slice (L := L) hps.continuousOn hz
  have hdc := bkContinuousOn_slice (L := L) (bkGenTubeDisp_cont (L := L) hu a ha x) hz
  exact ⟨hs, fun t _ => bkHasDerivAt_slice hps hz t,
    hdc.intervalIntegrable_of_Icc hLpos.le, (hdc.pow 2).intervalIntegrable_of_Icc hLpos.le⟩

private theorem bkGenTube_henergy {q : ℕ} [NeZero q]
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {φ u : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3) (hu : ContDiffOn ℝ ∞ u bkH3)
    {m_tube E M_ov L : ℝ} (hm_tube : 0 < m_tube) (hLpos : 0 < L)
    (hm_le : ∀ z ∈ bkGeneratorTube K, m_tube ≤ φ z ^ 2)
    (hoverlap : ∫ p in bkGeneratorTube K,
      (∑ x : BKAppendixQuotient q, φ p ^ 2 *
        bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤ M_ov * E)
    (hint_tube : ∀ x : BKAppendixQuotient q,
      IntegrableOn (bkH3EnergyDensity (fun w => bkAppendixFibre q u w x))
        (bkGeneratorTube K))
    (hspeed : ∀ (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators)
      (s : ℝ) (_hs : s ∈ Icc (0 : ℝ) 1) (z : BKH3Coordinates) (_hz : z ∈ K),
      (∑ j, bkH3VelocityCoord (deriv (fun v => bkH3Act (bkGeneratorMatrixPath a.val ha v) z) s) j ^ 2) ≤
        L ^ 2 * (bkH3Act (bkGeneratorMatrixPath a.val ha s) z).2 ^ 2)
    (a : bkAppendixGroup) (ha : a.val ∈ bkAppendixGenerators) :
    let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
    Integrable (fun z => ∑ x, (∫ t in 0..L, bkGenTubeDisp q L u a z x t ^ 2)) μ ∧
      (∫ z, ∑ x, (∫ t in 0..L, bkGenTubeDisp q L u a z x t ^ 2) ∂μ) ≤ (L * M_ov / m_tube) * E := by
  have hbd := bkTube_energy_le hK hKH hKne hφ hu hm_tube hLpos hm_le hoverlap hint_tube
    hspeed a ha (bkGenTubeDisp q L u a) (bkGenTubeDisp_cont (L := L) hu a ha)
    fun z _ x t => bkGenTubeDisp_eq ha z x t
  refine ⟨hbd.1, hbd.2.trans_eq (by ring)⟩

/-- Uniform fibre variance bound on a compact core `K` via generator paths and
`bkAppendixFibre_variance_le_of_tubes`. -/
theorem bkGeneratorTube_variance_bound {q : ℕ} [NeZero q]
    {ε : ℝ} (hε : 0 < ε) (hgap : HasDirichletGap (bkAppendixGeneratorsAt q) ε)
    {K : Set BKH3Coordinates} (hK : IsCompact K) (hKH : K ⊆ bkH3) (hKne : K.Nonempty)
    {φ : BKH3Coordinates → ℝ} (hφ : ContDiffOn ℝ ∞ φ bkH3)
    (hφPos : ∀ z ∈ bkH3, 0 < φ z)
    {u : BKH3Coordinates → ℝ} (hu : ContDiffOn ℝ ∞ u bkH3) (huInv : bkH3Invariant (bkAppendixH3Subgroup q) u)
    {E M_ov : ℝ} (_hE : 0 ≤ E) (_hMov : 0 ≤ M_ov)
    (hoverlap : ∫ p in bkGeneratorTube K,
        (∑ x : BKAppendixQuotient q, φ p ^ 2 *
          bkH3EnergyDensity (fun w => bkAppendixFibre q u w x) p) ≤ M_ov * E)
    (hint_tube : ∀ x : BKAppendixQuotient q,
      IntegrableOn (bkH3EnergyDensity (fun w => bkAppendixFibre q u w x))
        (bkGeneratorTube K)) :
    ∃ L C : ℝ, 0 < L ∧ 0 ≤ C ∧
      (∀ (μ_base : Measure BKH3Coordinates),
        μ_base = (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3)) →
        ε * (∫ z, bkAppendixFibreVariance q u z ∂μ_base) ≤ ((L * C) * E) / 2) := by
  have _ := hε
  obtain ⟨L, hL1, hspeed⟩ := bkGeneratorPath_speed_bound hK hKH hKne
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  obtain ⟨m_tube, hm_tube, hm_le⟩ := bkH3_compact_ground_weight_min
    (bkGeneratorTube_isCompact hK hKH)
    (by
      obtain ⟨z, hz⟩ := hKne
      obtain ⟨a, ha'⟩ := (Finset.univ_nonempty.image _ : bkAppendixGenerators.Nonempty)
      exact ⟨bkH3Act (bkGeneratorMatrixPath a ha' 0) z,
        mem_iUnion.mpr ⟨⟨a, ha'⟩, (0, z), ⟨left_mem_Icc.mpr zero_le_one, hz⟩, rfl⟩⟩)
    (hφ.continuousOn.mono (bkGeneratorTube_subset hKH))
    (fun z hz => hφPos z (bkGeneratorTube_subset hKH hz))
  let C := L * M_ov / m_tube
  refine ⟨L, C, hLpos, by positivity, fun μ_base hμ => ?_⟩
  rw [hμ]
  let μ := (volume.restrict K).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3))
  let _ : IsFiniteMeasure μ := bkH3_withDensity_finite hK hKH
  have hμK : ∀ᵐ z ∂μ, z ∈ K := by
    rw [ae_iff]
    change ((volume.restrict K).withDensity fun z => ENNReal.ofReal (1 / z.2 ^ 3)) Kᶜ = 0
    rw [withDensity_apply _ hK.measurableSet.compl,
      Measure.restrict_restrict hK.measurableSet.compl, compl_inter_self,
      Measure.restrict_empty, lintegral_zero_measure]
  have hμH3 : ∀ᵐ z ∂μ, z ∈ bkH3 := hμK.mono fun _ hz => hKH hz
  have hcont_int {f : BKH3Coordinates → ℝ} (hf : ContinuousOn f K) : Integrable f μ := by
    obtain ⟨z₀, _, hz₀⟩ := hK.exists_isMaxOn hKne hf.norm
    refine Integrable.mono' (integrable_const ‖f z₀‖)
      ((hf.aestronglyMeasurable hK.measurableSet).mono_ac (withDensity_absolutelyContinuous _ _))
      (hμK.mono fun _ hz => hz₀ hz)
  have hvar_int : Integrable (bkAppendixFibreVariance q u) μ := by
    refine hcont_int (continuousOn_finsetSum _ fun x _ => (ContinuousOn.sub ?_ ?_).pow 2)
    · exact (bkFibre_contDiffOn u hu x).continuousOn.mono hKH
    · exact (continuousOn_finsetSum _ fun y _ =>
        (bkFibre_contDiffOn u hu y).continuousOn.mono hKH).div_const _
  have hdisp_int (a : bkAppendixGroup) (_ha : a.val ∈ bkAppendixGenerators) :
      Integrable (bkAppendixFibreDisplacement q u a) μ := by
    refine hcont_int (continuousOn_finsetSum _ fun x _ => (ContinuousOn.sub ?_ ?_).pow 2)
    · exact ((bkFibre_contDiffOn u hu x).continuousOn.comp
        (bkH3Act_contDiffOn_local _).continuousOn fun z hz => bkH3Act_mem _ hz).mono hKH
    · exact (bkFibre_contDiffOn u hu x).continuousOn.mono hKH
  exact bkAppendixFibre_variance_le_of_tubes (C := C) (E := E) hLpos.le hgap u huInv μ hμH3 hvar_int
    (bkGenTubePath L) (fun _ _ => L) (bkGenTubeDisp q L u)
    (bkGenTube_hends hLpos μ hμH3) (bkGenTube_hpath (q := q) hLpos hu μ hμH3) hdisp_int
    (bkGenTube_henergy hK hKH hKne hφ hu hm_tube hLpos hm_le hoverlap hint_tube hspeed)

end Kontorovich.ApollonianLocalGlobal
