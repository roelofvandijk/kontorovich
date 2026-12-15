module

public import Kontorovich.ApollonianLocalGlobal.SpinDomain
public import Kontorovich.ApollonianLocalGlobal.SpinBallChart
public import Kontorovich.ApollonianLocalGlobal.RayleighCompact
public import Kontorovich.ApollonianLocalGlobal.CoverGapDefinitions
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial bump function on `BKSpinGroup`, its lift from upper half-space,
and its radial Laplacian formula. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ContDiff Matrix Topology
open Filter Set

private theorem h3_open : IsOpen bkH3 :=
  isOpen_lt continuous_const continuous_snd

/-- Witness package for a smooth nonnegative bump supported in `(-1, 1)` and equal to `1` at `0`. -/
def bkBumpWitness :
    {f : ℝ → ℝ // tsupport f ⊆ Metric.ball (0 : ℝ) 1 ∧ HasCompactSupport f ∧
      ContDiff ℝ ∞ f ∧ range f ⊆ Icc 0 1 ∧ f 0 = 1} :=
  Classical.indefiniteDescription _
    (exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (x := (0 : ℝ))
      (Metric.ball_mem_nhds 0 zero_lt_one))

abbrev bkBumpEta : ℝ → ℝ := bkBumpWitness.1

theorem bkBumpEta_smooth : ContDiff ℝ ∞ bkBumpEta :=
  bkBumpWitness.2.2.2.1

theorem bkBumpEta_compact : HasCompactSupport bkBumpEta :=
  bkBumpWitness.2.2.1

theorem bkBumpEta_tsupport : tsupport bkBumpEta ⊆ Metric.ball (0 : ℝ) 1 :=
  bkBumpWitness.2.1

theorem bkBumpEta_nonneg (r : ℝ) : 0 ≤ bkBumpEta r :=
  (bkBumpWitness.2.2.2.2.1 ⟨r, rfl⟩).1

theorem bkBumpEta_zero : bkBumpEta 0 = 1 :=
  bkBumpWitness.2.2.2.2.2

theorem bkBumpEta_zero_pos : 0 < bkBumpEta 0 := by
  rw [bkBumpEta_zero]
  exact zero_lt_one

theorem bkBumpEta_eq_zero_of_abs_ge {r : ℝ} (hr : 1 ≤ |r|) : bkBumpEta r = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hmem
  have hb := bkBumpEta_tsupport hmem
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
  linarith

theorem bkBumpEta_deriv_eq_zero_of_abs_ge {r : ℝ} (hr : 1 ≤ |r|) :
    deriv bkBumpEta r = 0 := by
  have ho : IsOpen (tsupport bkBumpEta)ᶜ := (isClosed_tsupport bkBumpEta).isOpen_compl
  have hmem : r ∈ (tsupport bkBumpEta)ᶜ := by
    intro h
    have hb := bkBumpEta_tsupport h
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
    linarith
  have hev : bkBumpEta =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hmem] with x hx
    exact image_eq_zero_of_notMem_tsupport hx
  exact hev.deriv_eq.trans (deriv_const r 0)

theorem bkBumpEta_deriv2_eq_zero_of_abs_ge {r : ℝ} (hr : 1 ≤ |r|) :
    deriv (deriv bkBumpEta) r = 0 := by
  have ho : IsOpen (tsupport bkBumpEta)ᶜ := (isClosed_tsupport bkBumpEta).isOpen_compl
  have hmem : r ∈ (tsupport bkBumpEta)ᶜ := by
    intro h
    have hb := bkBumpEta_tsupport h
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hb
    linarith
  have hev : deriv bkBumpEta =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [ho.mem_nhds hmem] with x hx
    have hev0 : bkBumpEta =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [ho.mem_nhds hx] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hev0.deriv_eq.trans (deriv_const x 0)
  exact hev.deriv_eq.trans (deriv_const r 0)

theorem h3Height_ge_two {z : BKH3Coordinates} (hz : z ∈ bkH3) : 2 ≤ h3Height z := by
  have hy : 0 < z.2 := hz
  unfold h3Height
  rw [← add_div, le_div_iff₀ hy]
  nlinarith [sq_nonneg (z.2 - 1), norm_nonneg z.1]

theorem h3Height_smooth : ContDiffOn ℝ ∞ h3Height bkH3 := by
  unfold h3Height
  have h1 : ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => ‖z.1‖^2 + z.2^2) bkH3 := by
    have hre : ContDiff ℝ ∞ (fun z : BKH3Coordinates => z.1.re) :=
      Complex.reCLM.contDiff.comp contDiff_fst
    have him : ContDiff ℝ ∞ (fun z : BKH3Coordinates => z.1.im) :=
      Complex.imCLM.contDiff.comp contDiff_fst
    have hsq : ContDiff ℝ ∞ (fun z : BKH3Coordinates => ‖z.1‖^2) := by
      have heq : (fun z : BKH3Coordinates => ‖z.1‖^2) =
          fun z => z.1.re ^ 2 + z.1.im ^ 2 := by
        funext z
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      rw [heq]
      exact (hre.pow 2).add (him.pow 2)
    exact (hsq.add (contDiff_snd.pow 2)).contDiffOn
  have h2 : ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => z.2) bkH3 := contDiff_snd.contDiffOn
  exact (h1.div h2 (fun z (hz : z ∈ bkH3) => hz.ne')).add
    (contDiffOn_const.div h2 (fun z (hz : z ∈ bkH3) => hz.ne'))

private def radLine (z : BKH3Coordinates) (j : Fin 3) (t : ℝ) : BKH3Coordinates :=
  z + t • bkH3Basis j

private theorem rad_line_deriv (z : BKH3Coordinates) (j : Fin 3) :
    HasDerivAt (radLine z j) (bkH3Basis j) 0 := by
  unfold radLine
  simpa only [id_eq, one_smul] using
    ((hasDerivAt_id (0 : ℝ)).smul_const (bkH3Basis j)).const_add z

private theorem rad_partial_of_line {f : BKH3Coordinates → ℝ} {a : ℝ} {z : BKH3Coordinates}
    {j : Fin 3} (hf : DifferentiableAt ℝ f z) (h : HasDerivAt (fun t => f (radLine z j t)) a 0) :
    bkH3Partial j f z = a := by
  have hf' : HasFDerivAt f (fderiv ℝ f z) (radLine z j 0) := by
    simpa [radLine] using hf.hasFDerivAt
  exact (hf'.comp_hasDerivAt 0 (rad_line_deriv z j)).deriv.symm.trans h.deriv

private theorem rad_h3Height_line_formula (z : BKH3Coordinates) (j : Fin 3) (t : ℝ) :
    h3Height (radLine z j t) =
      if j = 0 then ((z.1.re + t)^2 + z.1.im^2 + z.2^2 + 1) / z.2
      else if j = 1 then (z.1.re^2 + (z.1.im + t)^2 + z.2^2 + 1) / z.2
      else (z.1.re^2 + z.1.im^2 + (z.2 + t)^2 + 1) / (z.2 + t) := by
  have hnorm (w : ℂ) : ‖w‖^2 = w.re^2 + w.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  fin_cases j <;> simp [radLine, bkH3Basis, h3Height, hnorm] <;> ring

private def radHeightD (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  if j = 0 then 2 * z.1.re / z.2
  else if j = 1 then 2 * z.1.im / z.2
  else 1 - (z.1.re^2 + z.1.im^2 + 1) / z.2^2

private def radHeightDD (j : Fin 3) (z : BKH3Coordinates) : ℝ :=
  if j = 0 then 2 / z.2
  else if j = 1 then 2 / z.2
  else 2 * (z.1.re^2 + z.1.im^2 + 1) / z.2^3

private theorem rad_heightD_smooth (j : Fin 3) :
    ContDiffOn ℝ ∞ (radHeightD j) bkH3 := by
  have hre : ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => z.1.re) bkH3 :=
    (Complex.reCLM.contDiff.comp contDiff_fst).contDiffOn
  have him : ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => z.1.im) bkH3 :=
    (Complex.imCLM.contDiff.comp contDiff_fst).contDiffOn
  have hy : ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => z.2) bkH3 := contDiff_snd.contDiffOn
  have hne : ∀ z ∈ bkH3, z.2 ≠ 0 := fun z hz => (show 0 < z.2 from hz).ne'
  fin_cases j
  · change ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => 2 * z.1.re / z.2) bkH3
    exact (contDiffOn_const.mul hre).div hy hne
  · change ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => 2 * z.1.im / z.2) bkH3
    exact (contDiffOn_const.mul him).div hy hne
  · change ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => 1 - (z.1.re^2 + z.1.im^2 + 1) / z.2^2) bkH3
    exact contDiffOn_const.sub (((hre.pow 2).add (him.pow 2)).add contDiffOn_const |>.div
      (hy.pow 2) (fun z hz => pow_ne_zero 2 (hne z hz)))

private theorem rad_height_hasDerivAt {z : BKH3Coordinates} (hz : z ∈ bkH3) (j : Fin 3) :
    HasDerivAt (fun t => h3Height (radLine z j t)) (radHeightD j z) 0 := by
  have hy : z.2 ≠ 0 := (show 0 < z.2 from hz).ne'
  fin_cases j
  · change HasDerivAt (fun t => h3Height (radLine z 0 t)) (radHeightD 0 z) 0
    have hx : HasDerivAt (fun t : ℝ => z.1.re + t) 1 0 := by
      simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add z.1.re
    have hd := (((hx.mul hx).add_const (z.1.im^2 + z.2^2 + 1)).div_const z.2)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [rad_h3Height_line_formula]; simp; ring
    · simp [radHeightD]; ring
  · change HasDerivAt (fun t => h3Height (radLine z 1 t)) (radHeightD 1 z) 0
    have hx : HasDerivAt (fun t : ℝ => z.1.im + t) 1 0 := by
      simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add z.1.im
    have hd := ((((hx.mul hx).const_add (z.1.re^2)).add_const (z.2^2 + 1)).div_const z.2)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [rad_h3Height_line_formula]; simp; ring
    · simp [radHeightD]; ring
  · change HasDerivAt (fun t => h3Height (radLine z 2 t)) (radHeightD 2 z) 0
    have hlin : HasDerivAt (fun t : ℝ => z.2 + t) 1 0 := by
      simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add z.2
    have hnum := (((hlin.mul hlin).const_add (z.1.re^2 + z.1.im^2)).add_const 1)
    have hd := hnum.div hlin (by simpa using hy)
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · rw [rad_h3Height_line_formula]; simp; ring
    · simp [radHeightD]; field_simp [hy]; ring

private theorem rad_heightD_hasDerivAt {z : BKH3Coordinates} (hz : z ∈ bkH3) (j : Fin 3) :
    HasDerivAt (fun t => radHeightD j (radLine z j t)) (radHeightDD j z) 0 := by
  have hy : z.2 ≠ 0 := (show 0 < z.2 from hz).ne'
  fin_cases j
  · change HasDerivAt (fun t => radHeightD 0 (radLine z 0 t)) (radHeightDD 0 z) 0
    have hx : HasDerivAt (fun t : ℝ => z.1.re + t) 1 0 := by
      simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add z.1.re
    have hd := (hx.const_mul 2).div_const z.2
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [radHeightD, radLine, bkH3Basis]
    · simp [radHeightDD]
  · change HasDerivAt (fun t => radHeightD 1 (radLine z 1 t)) (radHeightDD 1 z) 0
    have hx : HasDerivAt (fun t : ℝ => z.1.im + t) 1 0 := by
      simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add z.1.im
    have hd := (hx.const_mul 2).div_const z.2
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [radHeightD, radLine, bkH3Basis]
    · simp [radHeightDD]
  · change HasDerivAt (fun t => radHeightD 2 (radLine z 2 t)) (radHeightDD 2 z) 0
    have hlin : HasDerivAt (fun t : ℝ => z.2 + t) 1 0 := by
      simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add z.2
    have hd := (hasDerivAt_const (0 : ℝ) 1).sub
      ((hasDerivAt_const (0 : ℝ) (z.1.re^2 + z.1.im^2 + 1)).div (hlin.mul hlin)
        (by simpa using mul_ne_zero hy hy))
    refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)).congr_deriv ?_
    · simp [radHeightD, radLine, bkH3Basis]; ring
    · simp [radHeightDD]; field_simp [hy]; ring

/-- Radial Laplacian formula in upper half-space coordinates for any smooth function of `h3Height`. -/
theorem bk_radial_laplace (u : ℝ → ℝ) (hu : ContDiff ℝ ∞ u)
    {z : BKH3Coordinates} (hz : z ∈ bkH3) :
    bkH3Laplace (fun w => u (h3Height w)) z =
      -((h3Height z)^2 - 4) * deriv (deriv u) (h3Height z) -
        3 * h3Height z * deriv u (h3Height z) := by
  let f : BKH3Coordinates → ℝ := fun w => u (h3Height w)
  have hf : ContDiffOn ℝ ∞ f bkH3 := hu.comp_contDiffOn h3Height_smooth
  have hderiv1 (w : BKH3Coordinates) (hw : w ∈ bkH3) (j : Fin 3) :
      bkH3Partial j f w = deriv u (h3Height w) * radHeightD j w := by
    have hfw : DifferentiableAt ℝ f w :=
      (hf.contDiffAt (h3_open.mem_nhds hw)).differentiableAt (by simp)
    have huw : HasDerivAt u (deriv u (h3Height (radLine w j 0))) (h3Height (radLine w j 0)) := by
      simpa [radLine] using (hu.differentiable (by simp) (h3Height w)).hasDerivAt
    simpa [radLine] using rad_partial_of_line hfw (huw.comp 0 (rad_height_hasDerivAt hw j))
  have hderiv2 (j : Fin 3) :
      bkH3Partial j (bkH3Partial j f) z =
        deriv (deriv u) (h3Height z) * (radHeightD j z)^2 +
          deriv u (h3Height z) * radHeightDD j z := by
    let g : BKH3Coordinates → ℝ := fun w => deriv u (h3Height w) * radHeightD j w
    have hg_eq : bkH3Partial j f =ᶠ[𝓝 z] g := by
      filter_upwards [h3_open.mem_nhds hz] with w hw
      exact hderiv1 w hw j
    have hdu : ContDiff ℝ ∞ (deriv u) := (contDiff_infty_iff_deriv.mp hu).2
    have hg_smooth : ContDiffOn ℝ ∞ g bkH3 :=
      (hdu.comp_contDiffOn h3Height_smooth).mul (rad_heightD_smooth j)
    have hg_diff : DifferentiableAt ℝ g z :=
      (hg_smooth.contDiffAt (h3_open.mem_nhds hz)).differentiableAt (by simp)
    have hu' : HasDerivAt (deriv u) (deriv (deriv u) (h3Height (radLine z j 0)))
        (h3Height (radLine z j 0)) := by
      simpa [radLine] using (hdu.differentiable (by simp) (h3Height z)).hasDerivAt
    have hline : HasDerivAt (fun t => g (radLine z j t))
        (deriv (deriv u) (h3Height z) * (radHeightD j z)^2 +
          deriv u (h3Height z) * radHeightDD j z) 0 := by
      have h1 := hu'.comp 0 (rad_height_hasDerivAt hz j)
      have h2 := rad_heightD_hasDerivAt hz j
      convert h1.mul h2 using 1
      · funext t; rfl
      · simp [radLine, sq, mul_assoc]
    change fderiv ℝ (bkH3Partial j f) z (bkH3Basis j) = _
    rw [hg_eq.fderiv_eq]
    exact rad_partial_of_line hg_diff hline
  have hy : z.2 ≠ 0 := (show 0 < z.2 from hz).ne'
  have hnorm : ‖z.1‖^2 = z.1.re^2 + z.1.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [bkH3Laplace, Fin.sum_univ_three, hderiv1 z hz 2, hderiv2 0, hderiv2 1, hderiv2 2]
  norm_num [radHeightD, radHeightDD, h3Height, hnorm]
  field_simp [hy]
  ring

/-- Upper half-space radial bump `z ↦ bkBumpEta (h3Height z - 2)`. -/
def bkBumpPsiH3 (z : BKH3Coordinates) : ℝ :=
  bkBumpEta (h3Height z - 2)

/-- Group radial bump `g ↦ bkBumpEta (bisectorFrobeniusSq g - 2)`. -/
def bkBumpPsi (g : BKSpinGroup) : ℝ :=
  bkBumpEta (bisectorFrobeniusSq g - 2)

theorem bkBumpPsi_eq_foot (g : BKSpinGroup) :
    bkBumpPsi g = bkBumpPsiH3 (spinFoot g) := by
  rw [bkBumpPsi, bkBumpPsiH3, spin_origin_height]
  rfl

theorem bkBumpPsiH3_smooth : ContDiffOn ℝ ∞ bkBumpPsiH3 bkH3 :=
  bkBumpEta_smooth.comp_contDiffOn (h3Height_smooth.sub contDiffOn_const)

theorem bkBumpPsiH3_support {z : BKH3Coordinates} (hz : z ∈ bkH3) (h : bkBumpPsiH3 z ≠ 0) :
    ‖z.1‖ ≤ 3 ∧ 1/3 ≤ z.2 ∧ z.2 ≤ 3 := by
  have hy : 0 < z.2 := hz
  have hlt : h3Height z < 3 := by
    by_contra! hge
    apply h
    apply bkBumpEta_eq_zero_of_abs_ge
    rw [abs_of_nonneg (sub_nonneg.mpr (h3Height_ge_two hz))]
    linarith
  have h1 : 1 / z.2 < 3 := by
    have hnn : 0 ≤ (‖z.1‖^2 + z.2^2) / z.2 := by positivity
    have he := show (‖z.1‖^2 + z.2^2) / z.2 + 1 / z.2 < 3 from hlt
    linarith
  have h2 : z.2 < 3 := by
    have hnn : 0 ≤ ‖z.1‖^2 / z.2 + 1 / z.2 := by positivity
    have he : z.2 + (‖z.1‖^2 / z.2 + 1 / z.2) < 3 := by
      calc
        z.2 + (‖z.1‖^2 / z.2 + 1 / z.2) = (‖z.1‖^2 + z.2^2) / z.2 + 1 / z.2 := by
          field_simp [hy.ne']; ring
        _ < 3 := hlt
    linarith
  have h3 : ‖z.1‖^2 / z.2 < 3 := by
    have hnn : 0 ≤ z.2 + 1 / z.2 := by positivity
    have he : ‖z.1‖^2 / z.2 + (z.2 + 1 / z.2) < 3 := by
      calc
        ‖z.1‖^2 / z.2 + (z.2 + 1 / z.2) = (‖z.1‖^2 + z.2^2) / z.2 + 1 / z.2 := by
          field_simp [hy.ne']; ring
        _ < 3 := hlt
    linarith
  refine ⟨?_, ?_, h2.le⟩
  · have hsq : ‖z.1‖^2 ≤ 3^2 := by
      have : ‖z.1‖^2 < 3 * z.2 := (div_lt_iff₀ hy).mp h3
      nlinarith
    nlinarith [norm_nonneg z.1]
  · rw [one_div_le (by norm_num) hy]
    linarith

theorem bkBumpPsi_nonneg (g : BKSpinGroup) : 0 ≤ bkBumpPsi g :=
  bkBumpEta_nonneg _

theorem bkBumpPsi_one : bkBumpPsi 1 = 1 := by
  have hf : bisectorFrobeniusSq 1 = 2 := by
    norm_num [bisectorFrobeniusSq, Fin.sum_univ_two, Matrix.SpecialLinearGroup.coe_one,
      Matrix.one_apply]
  rw [bkBumpPsi, hf, sub_self, bkBumpEta_zero]

theorem bkBumpPsi_one_pos : 0 < bkBumpPsi 1 := by
  rw [bkBumpPsi_one]
  exact zero_lt_one

theorem bkBumpPsi_support_ball {g : BKSpinGroup} (hg : bkBumpPsi g ≠ 0) :
    bisectorFrobeniusSq g ≤ 3 := by
  have hz : 2 ≤ bisectorFrobeniusSq g := by
    rw [spin_origin_height]
    exact h3Height_ge_two (bkH3Act_mem g (show (0 : ℝ) < 1 from zero_lt_one))
  by_contra! hgt
  apply hg
  apply bkBumpEta_eq_zero_of_abs_ge
  rw [abs_of_nonneg (sub_nonneg.mpr hz)]
  linarith

theorem bkBumpPsi_compact : HasCompactSupport bkBumpPsi :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_spin_radial_le 3)
    fun _ hx => bkBumpPsi_support_ball hx

theorem bkBumpPsi_entries :
    ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ F ∧
      ∀ g : BKSpinGroup, F (bkSpinEntries g) = bkBumpPsi g := by
  let F (X : Fin 2 → Fin 2 → ℂ) : ℝ :=
    bkBumpEta ((∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (X i j)) - 2)
  have hns : ContDiff ℝ ∞ Complex.normSq := by
    have heq : Complex.normSq = fun z : ℂ => z.re * z.re + z.im * z.im := by
      funext z; exact Complex.normSq_apply z
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hsum : ContDiff ℝ ∞ (fun X : Fin 2 → Fin 2 → ℂ =>
      ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (X i j)) := by
    refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => hns.comp ?_))
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).contDiff
  refine ⟨F, bkBumpEta_smooth.comp (hsum.sub contDiff_const), fun g => rfl⟩

theorem bkBumpPsi_continuous : Continuous bkBumpPsi := by
  obtain ⟨F, hF, heq⟩ := bkBumpPsi_entries
  have he : bkBumpPsi = F ∘ bkSpinEntries := funext (fun g => (heq g).symm)
  rw [he]
  exact hF.continuous.comp continuous_subtype_val

theorem bisectorFrobeniusSq_biinvariant (k l : bkRayleighCompactSubgroup) (g : BKSpinGroup) :
    bisectorFrobeniusSq (k.val * g * l.val) = bisectorFrobeniusSq g := by
  rw [bk_rayleigh_frobenius_trace, bk_rayleigh_frobenius_trace]
  let M : BisectorMatrix := k.val
  let A : BisectorMatrix := g
  let B : BisectorMatrix := l.val
  have hM : Mᴴ * M = 1 := k.property
  have hB : B * Bᴴ = 1 := bk_rayleigh_compact_mul_adjoint l
  have hr : ((k.val * g * l.val : BKSpinGroup) : BisectorMatrix) = M * A * B := by
    simp only [M, A, B, Matrix.SpecialLinearGroup.coe_mul]
  rw [hr]
  have h : ((M * A * B)ᴴ * (M * A * B)).trace = (Aᴴ * A).trace := by
    calc
      _ = (Bᴴ * (Aᴴ * ((Mᴴ * M) * A)) * B).trace := by
        simp only [Matrix.conjTranspose_mul, mul_assoc]
      _ = _ := by rw [hM, one_mul, Matrix.trace_mul_cycle, hB, one_mul]
  rw [h]

theorem bisectorFrobeniusSq_inv (g : BKSpinGroup) :
    bisectorFrobeniusSq g⁻¹ = bisectorFrobeniusSq g := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  let M : BisectorMatrix := !![g 1 1, -g 0 1; -g 1 0, g 0 0]
  have hmul : M * (g : BisectorMatrix) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hinv : ((g⁻¹ : BKSpinGroup) : BisectorMatrix) = M := by
    calc
      ((g⁻¹ : BKSpinGroup) : BisectorMatrix) = (M * (g : BisectorMatrix)) * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) := by
        rw [hmul, one_mul]
      _ = M * ((g : BisectorMatrix) * ((g⁻¹ : BKSpinGroup) : BisectorMatrix)) := mul_assoc _ _ _
      _ = M := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, mul_one]
  simp only [bisectorFrobeniusSq, Fin.sum_univ_two]
  change Complex.normSq (((g⁻¹ : BKSpinGroup) : BisectorMatrix) 0 0) +
      Complex.normSq (((g⁻¹ : BKSpinGroup) : BisectorMatrix) 0 1) +
      (Complex.normSq (((g⁻¹ : BKSpinGroup) : BisectorMatrix) 1 0) +
      Complex.normSq (((g⁻¹ : BKSpinGroup) : BisectorMatrix) 1 1)) = _
  rw [hinv]
  simp only [M, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_fin_one]
  · simp; nlinarith

theorem bkBumpPsi_biinvariant (k l : bkRayleighCompactSubgroup) (g : BKSpinGroup) :
    bkBumpPsi (k.val * g * l.val) = bkBumpPsi g := by
  simp only [bkBumpPsi, bisectorFrobeniusSq_biinvariant]

theorem bkBumpPsi_inv (g : BKSpinGroup) :
    bkBumpPsi g⁻¹ = bkBumpPsi g := by
  simp only [bkBumpPsi, bisectorFrobeniusSq_inv]

/-- The radial Laplacian of `bkBumpEta` evaluated in the shifted variable `r = R - 2`. -/
def bkBumpLapEta (r : ℝ) : ℝ :=
  -((r + 2)^2 - 4) * deriv (deriv bkBumpEta) r - 3 * (r + 2) * deriv bkBumpEta r

/-- Lift of `bkH3Laplace bkBumpPsiH3` to `BKSpinGroup`. -/
def bkBumpLapPsi (g : BKSpinGroup) : ℝ :=
  bkBumpLapEta (bisectorFrobeniusSq g - 2)

theorem bkBumpLapEta_smooth : ContDiff ℝ ∞ bkBumpLapEta := by
  have hd1 : ContDiff ℝ ∞ (deriv bkBumpEta) :=
    (contDiff_infty_iff_deriv.mp bkBumpEta_smooth).2
  have hd2 : ContDiff ℝ ∞ (deriv (deriv bkBumpEta)) :=
    (contDiff_infty_iff_deriv.mp hd1).2
  have hpoly1 : ContDiff ℝ ∞ (fun r : ℝ => -((r + 2)^2 - 4)) :=
    (((contDiff_id.add contDiff_const).pow 2).sub contDiff_const).neg
  have hpoly2 : ContDiff ℝ ∞ (fun r : ℝ => 3 * (r + 2)) :=
    contDiff_const.mul (contDiff_id.add contDiff_const)
  unfold bkBumpLapEta
  exact (hpoly1.mul hd2).sub (hpoly2.mul hd1)

theorem bkBumpLapPsi_eq_laplace (g : BKSpinGroup) :
    bkBumpLapPsi g = bkH3Laplace bkBumpPsiH3 (spinFoot g) := by
  let u : ℝ → ℝ := fun R => bkBumpEta (R - 2)
  have hu : ContDiff ℝ ∞ u := bkBumpEta_smooth.comp (contDiff_id.sub contDiff_const)
  have h1 : deriv u = fun r => deriv bkBumpEta (r - 2) := by
    ext R
    have hd := (bkBumpEta_smooth.differentiable (by simp) (R - 2)).hasDerivAt.comp R
      ((hasDerivAt_id R).sub_const 2)
    simpa [u, Function.comp_def, id] using hd.deriv
  have h2 (R : ℝ) : deriv (deriv u) R = deriv (deriv bkBumpEta) (R - 2) := by
    rw [h1]
    have hd1 : ContDiff ℝ ∞ (deriv bkBumpEta) :=
      (contDiff_infty_iff_deriv.mp bkBumpEta_smooth).2
    have hd := (hd1.differentiable (by simp) (R - 2)).hasDerivAt.comp R
      ((hasDerivAt_id R).sub_const 2)
    simpa [Function.comp_def, id] using hd.deriv
  have hfoot : spinFoot g ∈ bkH3 := by
    change bkH3Act g (0, 1) ∈ bkH3
    exact bkH3Act_mem g (show (0 : ℝ) < 1 from zero_lt_one)
  have hlap := bk_radial_laplace u hu hfoot
  have h1_val : deriv u (h3Height (spinFoot g)) = deriv bkBumpEta (h3Height (spinFoot g) - 2) := by
    rw [h1]
  change bkBumpLapEta (bisectorFrobeniusSq g - 2) = bkH3Laplace (fun w => u (h3Height w)) (spinFoot g)
  rw [hlap, h1_val, h2, spin_origin_height]
  change bkBumpLapEta (h3Height (spinFoot g) - 2) = _
  unfold bkBumpLapEta
  ring

theorem bkBumpLapPsi_support_ball {g : BKSpinGroup} (hg : bkBumpLapPsi g ≠ 0) :
    bisectorFrobeniusSq g ≤ 3 := by
  have hz : 2 ≤ bisectorFrobeniusSq g := by
    rw [spin_origin_height]
    exact h3Height_ge_two (bkH3Act_mem g (show (0 : ℝ) < 1 from zero_lt_one))
  by_contra! hgt
  apply hg
  have habs : 1 ≤ |bisectorFrobeniusSq g - 2| := by
    rw [abs_of_nonneg (sub_nonneg.mpr hz)]
    linarith
  simp [bkBumpLapPsi, bkBumpLapEta, bkBumpEta_deriv_eq_zero_of_abs_ge habs,
    bkBumpEta_deriv2_eq_zero_of_abs_ge habs]

theorem bkBumpLapPsi_compact : HasCompactSupport bkBumpLapPsi :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_spin_radial_le 3)
    fun _ hx => bkBumpLapPsi_support_ball hx

theorem bkBumpLapPsi_entries :
    ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ F ∧
      ∀ g : BKSpinGroup, F (bkSpinEntries g) = bkBumpLapPsi g := by
  let F (X : Fin 2 → Fin 2 → ℂ) : ℝ :=
    bkBumpLapEta ((∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (X i j)) - 2)
  have hns : ContDiff ℝ ∞ Complex.normSq := by
    have heq : Complex.normSq = fun z : ℂ => z.re * z.re + z.im * z.im := by
      funext z; exact Complex.normSq_apply z
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hsum : ContDiff ℝ ∞ (fun X : Fin 2 → Fin 2 → ℂ =>
      ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (X i j)) := by
    refine ContDiff.sum (fun i _ => ContDiff.sum (fun j _ => hns.comp ?_))
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).contDiff
  refine ⟨F, bkBumpLapEta_smooth.comp (hsum.sub contDiff_const), fun g => rfl⟩

theorem bkBumpLapPsi_continuous : Continuous bkBumpLapPsi := by
  obtain ⟨F, hF, heq⟩ := bkBumpLapPsi_entries
  have he : bkBumpLapPsi = F ∘ bkSpinEntries := funext (fun g => (heq g).symm)
  rw [he]
  exact hF.continuous.comp continuous_subtype_val

theorem bkBumpLapPsi_biinvariant (k l : bkRayleighCompactSubgroup) (g : BKSpinGroup) :
    bkBumpLapPsi (k.val * g * l.val) = bkBumpLapPsi g := by
  simp only [bkBumpLapPsi, bisectorFrobeniusSq_biinvariant]

theorem bkBumpLapPsi_inv (g : BKSpinGroup) :
    bkBumpLapPsi g⁻¹ = bkBumpLapPsi g := by
  simp only [bkBumpLapPsi, bisectorFrobeniusSq_inv]

end Kontorovich.ApollonianLocalGlobal
