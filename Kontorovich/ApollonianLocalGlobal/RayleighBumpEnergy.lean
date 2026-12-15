module

public import Kontorovich.ApollonianLocalGlobal.DualityModel
public import Kontorovich.ApollonianLocalGlobal.RayleighBumpCartan
public import Kontorovich.ApollonianLocalGlobal.RayleighBumpRadial
public import Kontorovich.ApollonianLocalGlobal.RayleighScalarLift
public import Kontorovich.ApollonianLocalGlobal.RayleighSupport
public import Kontorovich.ApollonianLocalGlobal.RayleighTransfer
import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Smoothed frame vectors `T_ψ v` and `T_{Δψ} v`, their smooth scalar
descents on `H³`, the exact Cartan-derivative energy identity for the
bi-`K`-invariant bump convolution kernel `Φ_μ`, and the resulting
Rayleigh-witness reduction for `bk_spherical_rayleigh_witness`. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace Matrix Topology
open Filter MeasureTheory Set

local instance bumpEnergyRealNormedSpace {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] : NormedSpace ℝ V :=
  NormedSpace.restrictScalars ℝ ℂ V

private abbrev SpinMat := Fin 2 → Fin 2 → ℂ

/-! ### Section 1: Topology, adjugate, and Frobenius bounds on `BKSpinGroup` -/

private theorem spin_locallyCompact : LocallyCompactSpace BKSpinGroup := by
  let _ : LocallyCompactSpace BisectorMatrix :=
    inferInstanceAs (LocallyCompactSpace SpinMat)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).locallyCompactSpace

private theorem spin_secondCountable : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology SpinMat)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology

private theorem spin_sigmaFinite (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] :
    SigmaFinite μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  infer_instance

private theorem bkSpinEntries_continuous : Continuous bkSpinEntries :=
  continuous_subtype_val

private def spinMatFrobSq (X : SpinMat) : ℝ :=
  ∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (X i j)

private def spinMatMul (X Y : SpinMat) : SpinMat :=
  fun a b => ∑ c : Fin 2, X a c * Y c b

private def spinMatAdj (X : SpinMat) : SpinMat :=
  fun i j =>
    if i = 0 then (if j = 0 then X 1 1 else -X 0 1)
    else (if j = 0 then -X 1 0 else X 0 0)

private theorem spinMatAdj_eq_inv (g : BKSpinGroup) :
    spinMatAdj (bkSpinEntries g) = bkSpinEntries g⁻¹ := by
  have hdet := g.det_coe
  rw [Matrix.det_fin_two] at hdet
  let M : BisectorMatrix := Matrix.of (spinMatAdj (bkSpinEntries g))
  have hmul : M * (g : BisectorMatrix) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M, spinMatAdj, bkSpinEntries, Matrix.mul_apply, Fin.sum_univ_two]
    · linear_combination hdet
    · ring
    · ring
    · linear_combination hdet
  have hinv : ((g⁻¹ : BKSpinGroup) : BisectorMatrix) = M := by
    calc
      ((g⁻¹ : BKSpinGroup) : BisectorMatrix)
        = (M * (g : BisectorMatrix)) * ((g⁻¹ : BKSpinGroup) : BisectorMatrix) := by
          rw [hmul, one_mul]
      _ = M * ((g : BisectorMatrix) * ((g⁻¹ : BKSpinGroup) : BisectorMatrix)) := mul_assoc _ _ _
      _ = M := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
            Matrix.SpecialLinearGroup.coe_one, mul_one]
  exact hinv.symm

private theorem spinMatAdj_contDiff : ContDiff ℝ ∞ spinMatAdj := by
  let L₀ : SpinMat →ₗ[ℝ] SpinMat :=
    { toFun := spinMatAdj
      map_add' := fun X Y => by
        ext i j
        change spinMatAdj (fun a b => X a b + Y a b) i j = spinMatAdj X i j + spinMatAdj Y i j
        fin_cases i <;> fin_cases j <;> simp [spinMatAdj] <;> ring
      map_smul' := fun r X => by
        ext i j
        change spinMatAdj (fun a b => (r : ℂ) * X a b) i j = (r : ℂ) * spinMatAdj X i j
        fin_cases i <;> fin_cases j <;> simp [spinMatAdj] }
  exact L₀.toContinuousLinearMap.contDiff

private theorem spinMat_mul_adj (X : SpinMat) :
    Matrix.of X * Matrix.of (spinMatAdj X) = (Matrix.of X).det • (1 : BisectorMatrix) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spinMatAdj, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_two] <;>
    ring

private theorem spinMatFrobSq_mul_le (X Y : BisectorMatrix) :
    spinMatFrobSq (X * Y) ≤ spinMatFrobSq X * spinMatFrobSq Y := by
  have hcs (a b c d : ℂ) :
      Complex.normSq (a * b + c * d) ≤
        (Complex.normSq a + Complex.normSq c) * (Complex.normSq b + Complex.normSq d) := by
    have h1 : Complex.normSq (a * b + c * d) + Complex.normSq (a * star d - c * star b) =
        (Complex.normSq a + Complex.normSq c) * (Complex.normSq b + Complex.normSq d) := by
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
        Complex.conj_re, Complex.conj_im]
      ring
    linarith [Complex.normSq_nonneg (a * star d - c * star b)]
  simp only [spinMatFrobSq, Fin.sum_univ_two, Matrix.mul_apply]
  have h00 := hcs (X 0 0) (Y 0 0) (X 0 1) (Y 1 0)
  have h01 := hcs (X 0 0) (Y 0 1) (X 0 1) (Y 1 1)
  have h10 := hcs (X 1 0) (Y 0 0) (X 1 1) (Y 1 0)
  have h11 := hcs (X 1 0) (Y 0 1) (X 1 1) (Y 1 1)
  nlinarith

private theorem spinMatFrobSq_continuous : Continuous spinMatFrobSq := by
  have heq : spinMatFrobSq = fun X : SpinMat =>
      Complex.normSq (X 0 0) + Complex.normSq (X 0 1) +
        (Complex.normSq (X 1 0) + Complex.normSq (X 1 1)) := by
    ext X; simp [spinMatFrobSq, Fin.sum_univ_two]
  rw [heq]
  have h (i j : Fin 2) : Continuous (fun X : SpinMat => Complex.normSq (X i j)) :=
    Complex.continuous_normSq.comp ((continuous_apply j).comp (continuous_apply i))
  exact ((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))

private theorem spinMat_support_compact (g₀ : BKSpinGroup) :
    ∃ (U : Set SpinMat) (K : Set BKSpinGroup),
      IsOpen U ∧ bkSpinEntries g₀ ∈ U ∧ IsCompact (closure U) ∧ IsCompact K ∧
      ∀ X ∈ U, ∀ h : BKSpinGroup,
        spinMatFrobSq (spinMatMul (spinMatAdj X) (bkSpinEntries h)) < 3 →
        h ∈ K := by
  let R₀ : ℝ := bisectorFrobeniusSq g₀ + 1
  let U : Set SpinMat := {X | (1 / 2 : ℝ) < ‖Matrix.det (Matrix.of X)‖ ∧ spinMatFrobSq X < R₀}
  let K : Set BKSpinGroup := {h | bisectorFrobeniusSq h ≤ 12 * R₀}
  have hdet_cont : Continuous (fun X : SpinMat => ‖Matrix.det (Matrix.of X)‖) := by
    have h1 : (fun X : SpinMat => ‖Matrix.det (Matrix.of X)‖) =
        fun X => ‖X 0 0 * X 1 1 - X 0 1 * X 1 0‖ := by
      ext X; rw [Matrix.det_fin_two]; rfl
    rw [h1]; fun_prop
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const hdet_cont).inter (isOpen_lt spinMatFrobSq_continuous continuous_const)
  have hg₀ : bkSpinEntries g₀ ∈ U := by
    refine ⟨?_, by change bisectorFrobeniusSq g₀ < bisectorFrobeniusSq g₀ + 1; linarith⟩
    have hd : Matrix.det (Matrix.of (bkSpinEntries g₀)) = 1 := g₀.det_coe
    rw [hd, norm_one]; norm_num
  have hcl_compact : IsCompact (closure U) := by
    let B : Set SpinMat := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Metric.closedBall (0 : ℂ) (Real.sqrt R₀)
    have hB : IsCompact B :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall 0 _
    have hsub : U ⊆ B := by
      intro X hX i _ j _
      rw [Metric.mem_closedBall, dist_zero_right]
      have hle : Complex.normSq (X i j) ≤ R₀ := by
        have h1 : Complex.normSq (X i j) ≤ ∑ j' : Fin 2, Complex.normSq (X i j') :=
          Finset.single_le_sum (fun j' _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
        have h2 : (∑ j' : Fin 2, Complex.normSq (X i j')) ≤ spinMatFrobSq X :=
          Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => Complex.normSq_nonneg _)
            (Finset.mem_univ i)
        linarith [hX.2]
      rw [← Real.sqrt_sq (norm_nonneg (X i j)), ← Complex.normSq_eq_norm_sq]
      exact Real.sqrt_le_sqrt hle
    exact hB.of_isClosed_subset isClosed_closure (closure_minimal hsub hB.isClosed)
  refine ⟨U, K, hU_open, hg₀, hcl_compact, isCompact_spin_radial_le (12 * R₀), ?_⟩
  intro X hX h hlt
  let H : BisectorMatrix := Matrix.of (bkSpinEntries h)
  let Y : BisectorMatrix := Matrix.of (spinMatAdj X) * H
  have hYeq : (Y : SpinMat) = spinMatMul (spinMatAdj X) (bkSpinEntries h) := rfl
  have hprod : Matrix.of X * Y = (Matrix.det (Matrix.of X)) • H := by
    dsimp only [Y]
    rw [← Matrix.mul_assoc, spinMat_mul_adj X, Matrix.smul_mul, Matrix.one_mul]
  have hleft : spinMatFrobSq (Matrix.of X * Y) =
      Complex.normSq (Matrix.det (Matrix.of X)) * bisectorFrobeniusSq h := by
    rw [hprod]
    simp only [spinMatFrobSq, bisectorFrobeniusSq, H, bkSpinEntries, Matrix.smul_apply,
      Matrix.of_apply, smul_eq_mul, map_mul, ← Finset.mul_sum]
  have hle := spinMatFrobSq_mul_le (Matrix.of X) Y
  have hXf : spinMatFrobSq (Matrix.of X) = spinMatFrobSq X := rfl
  rw [hleft, hXf] at hle
  have hdet_sq : (1 / 4 : ℝ) < Complex.normSq (Matrix.det (Matrix.of X)) := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [hX.1]
  have hfrob_nn : 0 ≤ bisectorFrobeniusSq h :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have hR₀_pos : 0 ≤ R₀ := by
    have : 0 ≤ bisectorFrobeniusSq g₀ :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
    linarith
  have hY_nn : 0 ≤ spinMatFrobSq Y :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  rw [← hYeq] at hlt
  change bisectorFrobeniusSq h ≤ 12 * R₀
  nlinarith [hX.2]

/-! ### Section 2: Compact support, smoothness, and integration by parts for `bkLeftDeriv` -/

private theorem bkPCurve_continuous (j : Fin 3) : Continuous (bkPCurve j) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun a => continuous_pi fun b => ?_
  fin_cases j <;> fin_cases a <;> fin_cases b <;> simp [bkPMatrix] <;> fun_prop

private theorem bkLeftDeriv_tsupport_subset (j : Fin 3) (φ : BKSpinGroup → ℝ) :
    tsupport (bkLeftDeriv j φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport φ)
  intro h hh
  by_contra hnot
  have ho : IsOpen (tsupport φ)ᶜ := (isClosed_tsupport φ).isOpen_compl
  have hcont : Continuous (fun t : ℝ => bkPCurve j (-t) * h) :=
    ((bkPCurve_continuous j).comp continuous_neg).mul continuous_const
  have h0 : bkPCurve j (-0) * h ∈ (tsupport φ)ᶜ := by
    simpa [bkPCurve_zero] using hnot
  have hev : (fun t : ℝ => φ (bkPCurve j (-t) * h)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (ho.mem_nhds h0)] with t ht
    exact image_eq_zero_of_notMem_tsupport ht
  exact hh (by rw [bkLeftDeriv, hev.deriv_eq, deriv_const])

private theorem bkLeftDeriv_hasCompactSupport (j : Fin 3) {φ : BKSpinGroup → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (bkLeftDeriv j φ) :=
  HasCompactSupport.of_support_subset_isCompact hφ
    (subset_tsupport (bkLeftDeriv j φ) |>.trans (bkLeftDeriv_tsupport_subset j φ))

private theorem bkLeftDeriv_continuous (j : Fin 3) {φ : BKSpinGroup → ℝ}
    (hφ : ∃ F : SpinMat → ℝ, ContDiff ℝ ∞ F ∧ ∀ g, F (bkSpinEntries g) = φ g) :
    Continuous (bkLeftDeriv j φ) := by
  obtain ⟨F', hF', heq⟩ := bkLeftDeriv_entries j φ hφ
  have he : bkLeftDeriv j φ = F' ∘ bkSpinEntries := funext fun g => (heq g).symm
  rw [he]
  exact hF'.continuous.comp bkSpinEntries_continuous

private theorem bkPMatrix_neg_diffAt_zero (j : Fin 3) :
    DifferentiableAt ℝ (fun τ : ℝ => (fun a b => bkPMatrix j (-τ) a b : SpinMat)) 0 := by
  have hc : DifferentiableAt ℝ (fun τ : ℝ => ((Real.cosh (-τ / 2) : ℝ) : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0
      ((Real.hasDerivAt_cosh _).differentiableAt.comp 0 (by fun_prop))
  have hs : DifferentiableAt ℝ (fun τ : ℝ => ((Real.sinh (-τ / 2) : ℝ) : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0
      ((Real.hasDerivAt_sinh _).differentiableAt.comp 0 (by fun_prop))
  have he1 : DifferentiableAt ℝ (fun τ : ℝ => ((Real.exp (-τ / 2) : ℝ) : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0
      ((Real.hasDerivAt_exp _).differentiableAt.comp 0 (by fun_prop))
  have he2 : DifferentiableAt ℝ (fun τ : ℝ => ((Real.exp (-(-τ / 2)) : ℝ) : ℂ)) 0 :=
    Complex.ofRealCLM.differentiableAt.comp 0
      ((Real.hasDerivAt_exp _).differentiableAt.comp 0 (by fun_prop))
  rw [differentiableAt_pi]; intro a; rw [differentiableAt_pi]; intro b
  fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp only [bkPMatrix, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val']
  all_goals first | exact hc | exact hs | exact he1 | exact he2 | exact differentiableAt_const (0 : ℂ) | exact hs.const_mul _

private theorem bkLeftDeriv_hasDerivAt (j : Fin 3) {φ : BKSpinGroup → ℝ}
    (hφ : ∃ F : SpinMat → ℝ, ContDiff ℝ ∞ F ∧ ∀ g, F (bkSpinEntries g) = φ g)
    (h : BKSpinGroup) (t₀ : ℝ) :
    HasDerivAt (fun t => φ (bkPCurve j (-t) * h))
      (bkLeftDeriv j φ (bkPCurve j (-t₀) * h)) t₀ := by
  obtain ⟨F, hF, heq⟩ := hφ
  have hdiff_mat : Differentiable ℝ (fun t : ℝ => (fun a b => bkPMatrix j (-t) a b : SpinMat)) := by
    intro t
    let R₀ : SpinMat →ₗ[ℝ] SpinMat :=
      { toFun := fun M a b => ∑ c : Fin 2, M a c * bkPMatrix j (-t) c b
        map_add' := fun M N => by ext a b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r M => by
          ext a b
          simp only [Pi.smul_apply, Complex.real_smul, Finset.mul_sum, RingHom.id_apply]
          exact Finset.sum_congr rfl fun c _ => by ring }
    have hcomp : (fun τ : ℝ => (fun a b => bkPMatrix j (-(t + τ)) a b : SpinMat)) =
        fun τ => R₀.toContinuousLinearMap (fun a b => bkPMatrix j (-τ) a b) := by
      ext τ a b
      have hmul := congrArg (fun g : BKSpinGroup => (g : BisectorMatrix) a b)
        (bkPCurve_add j (-τ) (-t))
      have hneg : -(t + τ) = -τ + -t := by ring
      rw [hneg]
      change bkPMatrix j (-τ + -t) a b = (bkPMatrix j (-τ) * bkPMatrix j (-t)) a b at hmul
      simpa [R₀, Matrix.mul_apply] using hmul
    have hd_tau : DifferentiableAt ℝ (fun τ : ℝ => (fun a b => bkPMatrix j (-τ) a b : SpinMat)) 0 :=
      bkPMatrix_neg_diffAt_zero j
    have hshift : DifferentiableAt ℝ (fun τ : ℝ => (fun a b => bkPMatrix j (-(t + τ)) a b : SpinMat)) 0 := by
      rw [hcomp]
      exact R₀.toContinuousLinearMap.differentiableAt.comp 0 hd_tau
    have hsub : DifferentiableAt ℝ (fun s : ℝ => s - t) t := differentiableAt_id.sub_const t
    have hcomp2 := DifferentiableAt.comp
      (g := fun τ : ℝ => (fun a b => bkPMatrix j (-(t + τ)) a b : SpinMat))
      (f := fun s : ℝ => s - t) t
      (by simpa [sub_self] using hshift) hsub
    convert hcomp2 using 1
    ext s a b
    dsimp only [Function.comp_apply]
    congr 2; ring
  let h₁ := bkPCurve j (-t₀) * h
  have hshift_eq (τ : ℝ) :
      φ (bkPCurve j (-(t₀ + τ)) * h) = φ (bkPCurve j (-τ) * h₁) := by
    have hmul : bkPCurve j (-(t₀ + τ)) * h = bkPCurve j (-τ) * h₁ := by
      dsimp only [h₁]
      rw [← mul_assoc, ← bkPCurve_add]
      congr 2; ring
    rw [hmul]
  have hdiff_at : DifferentiableAt ℝ (fun t => φ (bkPCurve j (-t) * h)) t₀ := by
    let R₁ : SpinMat →ₗ[ℝ] SpinMat :=
      { toFun := fun M a b => ∑ c : Fin 2, M a c * bkSpinEntries h c b
        map_add' := fun M N => by ext a b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r M => by
          ext a b
          simp only [Pi.smul_apply, Complex.real_smul, Finset.mul_sum, RingHom.id_apply]
          exact Finset.sum_congr rfl fun c _ => by ring }
    have hfn : (fun t => φ (bkPCurve j (-t) * h)) =
        fun t => F (R₁.toContinuousLinearMap (fun a b => bkPMatrix j (-t) a b)) := by
      ext t; rw [← heq]; rfl
    rw [hfn]
    exact (hF.differentiable (by simp) _).comp t₀
      (R₁.toContinuousLinearMap.differentiableAt.comp t₀ (hdiff_mat t₀))
  have hd := hdiff_at.hasDerivAt
  have hd0 : HasDerivAt (fun t => φ (bkPCurve j (-t) * h))
      (deriv (fun t => φ (bkPCurve j (-t) * h)) t₀) (t₀ + 0) := by
    simpa using hd
  have hcomp := hd0.comp (0 : ℝ) (by simpa only [id] using (hasDerivAt_id (0 : ℝ)).const_add t₀)
  have hderiv_eq : deriv (fun t => φ (bkPCurve j (-t) * h)) t₀ = bkLeftDeriv j φ h₁ := by
    have h1 : deriv (fun τ => φ (bkPCurve j (-(t₀ + τ)) * h)) 0 =
        deriv (fun t => φ (bkPCurve j (-t) * h)) t₀ := by
      simpa only [Function.comp_def, mul_one] using hcomp.deriv
    rw [← h1, bkLeftDeriv]
    congr 1; ext τ; exact hshift_eq τ
  rw [← hderiv_eq]
  exact hd

private theorem bkLeftDeriv_pos_hasDerivAt (j : Fin 3) {φ : BKSpinGroup → ℝ}
    (hφ : ∃ F : SpinMat → ℝ, ContDiff ℝ ∞ F ∧ ∀ g, F (bkSpinEntries g) = φ g)
    (h : BKSpinGroup) (t₀ : ℝ) :
    HasDerivAt (fun t => φ (bkPCurve j t * h))
      (-bkLeftDeriv j φ (bkPCurve j t₀ * h)) t₀ := by
  have hd := (bkLeftDeriv_hasDerivAt j hφ h (-t₀)).comp t₀ (hasDerivAt_neg t₀)
  convert hd using 1
  · ext t; simp
  · simp

private theorem bkLeftDeriv_right_mul (j : Fin 3) (φ : BKSpinGroup → ℝ) (u h : BKSpinGroup) :
    bkLeftDeriv j (fun x => φ (x * u)) h = bkLeftDeriv j φ (h * u) := by
  simp only [bkLeftDeriv, mul_assoc]

private theorem spin_continuous_compact_bdd {φ : BKSpinGroup → ℝ}
    (hc : Continuous φ) (hk : HasCompactSupport φ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g : BKSpinGroup, ‖φ g‖ ≤ M := by
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous hc
  exact ⟨max M 0, le_max_right _ _, fun g => (hM g).trans (le_max_left _ _)⟩

/-- Integration by parts on `BKSpinGroup` for left-invariant Cartan derivatives. -/
theorem bk_left_deriv_ibp (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (j : Fin 3) (α β : BKSpinGroup → ℝ)
    (hαc : HasCompactSupport α) (hβc : HasCompactSupport β)
    (hαe : ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ F ∧ ∀ g, F (bkSpinEntries g) = α g)
    (hβe : ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ F ∧ ∀ g, F (bkSpinEntries g) = β g) :
    (∫ h, bkLeftDeriv j α h * β h ∂μ) = - ∫ h, α h * bkLeftDeriv j β h ∂μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  have hα_cont : Continuous α := by
    obtain ⟨F, hF, heq⟩ := hαe
    simpa [show α = F ∘ bkSpinEntries from funext fun g => (heq g).symm] using
      hF.continuous.comp bkSpinEntries_continuous
  have hβ_cont : Continuous β := by
    obtain ⟨F, hF, heq⟩ := hβe
    simpa [show β = F ∘ bkSpinEntries from funext fun g => (heq g).symm] using
      hF.continuous.comp bkSpinEntries_continuous
  have hdα_cont : Continuous (bkLeftDeriv j α) := bkLeftDeriv_continuous j hαe
  have hdβ_cont : Continuous (bkLeftDeriv j β) := bkLeftDeriv_continuous j hβe
  obtain ⟨Mα, hMα0, hMα⟩ := spin_continuous_compact_bdd hdα_cont (bkLeftDeriv_hasCompactSupport j hαc)
  obtain ⟨Mβ, hMβ0, hMβ⟩ := spin_continuous_compact_bdd hdβ_cont (bkLeftDeriv_hasCompactSupport j hβc)
  let I (t : ℝ) : ℝ := ∫ h, α (bkPCurve j (-t) * h) * β h ∂μ
  have hI_eq (t : ℝ) : I t = ∫ h, α h * β (bkPCurve j t * h) ∂μ := by
    dsimp only [I]
    rw [← integral_mul_left_eq_self (μ := μ)
      (fun h => α (bkPCurve j (-t) * h) * β h) (bkPCurve j t)]
    congr 1; ext h
    rw [← mul_assoc, ← bkPCurve_add, neg_add_cancel, bkPCurve_zero, one_mul]
  have hd1 : HasDerivAt I (∫ h, bkLeftDeriv j α h * β h ∂μ) 0 := by
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t h => α (bkPCurve j (-t) * h) * β h)
      (F' := fun t h => bkLeftDeriv j α (bkPCurve j (-t) * h) * β h)
      (bound := fun h => Mα * ‖β h‖)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun t =>
        ((hα_cont.comp (continuous_const.mul continuous_id)).mul hβ_cont).aestronglyMeasurable)
      (((hα_cont.comp (continuous_const.mul continuous_id)).mul hβ_cont).integrable_of_hasCompactSupport
        (hβc.mul_left))
      (((hdα_cont.comp (continuous_const.mul continuous_id)).mul hβ_cont).aestronglyMeasurable)
      (Eventually.of_forall fun h t _ => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hMα _) (norm_nonneg _))
      (hβ_cont.norm.integrable_of_hasCompactSupport hβc.norm |>.const_mul Mα)
      (Eventually.of_forall fun h t _ => (bkLeftDeriv_hasDerivAt j hαe h t).mul_const (β h))
    simpa [I, bkPCurve_zero] using hres.2
  have hd2 : HasDerivAt I (∫ h, α h * (-bkLeftDeriv j β h) ∂μ) 0 := by
    have hfn : I = fun t => ∫ h, α h * β (bkPCurve j t * h) ∂μ := funext hI_eq
    rw [hfn]
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := fun t h => α h * β (bkPCurve j t * h))
      (F' := fun t h => α h * (-bkLeftDeriv j β (bkPCurve j t * h)))
      (bound := fun h => ‖α h‖ * Mβ)
      (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Eventually.of_forall fun t =>
        (hα_cont.mul (hβ_cont.comp (continuous_const.mul continuous_id))).aestronglyMeasurable)
      ((hα_cont.mul (hβ_cont.comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
        (hαc.mul_right))
      ((hα_cont.mul (hdβ_cont.comp (continuous_const.mul continuous_id)).neg).aestronglyMeasurable)
      (Eventually.of_forall fun h t _ => by
        rw [norm_mul, norm_neg]; exact mul_le_mul_of_nonneg_left (hMβ _) (norm_nonneg _))
      (hα_cont.norm.integrable_of_hasCompactSupport hαc.norm |>.mul_const Mβ)
      (Eventually.of_forall fun h t _ => (bkLeftDeriv_pos_hasDerivAt j hβe h t).const_mul (α h))
    simpa [bkPCurve_zero] using hres.2
  have heq := hd1.unique hd2
  simpa only [mul_neg, integral_neg] using heq

/-! ### Section 3: Smoothed operators `bkBumpOp`, `bkBumpSmooth`, `bkBumpLapSmooth` -/

/-- General smoothing operator `v ↦ ∫ g, (χ g : ℂ) • ρ.operator g v ∂μ`. -/
def bkBumpOp {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) (χ : BKSpinGroup → ℝ) (v : V) : V :=
  ∫ g, (χ g : ℂ) • ρ.operator g v ∂μ

/-- Bump-smoothed vector `T_ψ v = ∫ g, (bkBumpPsi g : ℂ) • ρ.operator g v ∂μ`. -/
def bkBumpSmooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) (v : V) : V :=
  bkBumpOp ρ μ bkBumpPsi v

/-- Laplacian-bump-smoothed vector `T_{Δψ} v = ∫ g, (bkBumpLapPsi g : ℂ) • ρ.operator g v ∂μ`. -/
def bkBumpLapSmooth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) (v : V) : V :=
  bkBumpOp ρ μ bkBumpLapPsi v

private theorem bkBumpOp_integrable {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {χ : BKSpinGroup → ℝ} (hχc : Continuous χ) (hχk : HasCompactSupport χ) (v : V) :
    Integrable (fun g => (χ g : ℂ) • ρ.operator g v) μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  have hcont : Continuous (fun g => (χ g : ℂ) • ρ.operator g v) :=
    (Complex.continuous_ofReal.comp hχc).smul (ρ.strong_continuous v)
  have hsupp : HasCompactSupport (fun g => (χ g : ℂ) • ρ.operator g v) := by
    refine HasCompactSupport.of_support_subset_isCompact hχk ?_
    intro g hg
    by_contra hnot
    have h0 : χ g = 0 := image_eq_zero_of_notMem_tsupport hnot
    exact hg (by simp [h0])
  exact hcont.integrable_of_hasCompactSupport hsupp

theorem bkBumpOp_fixed_of_left_invariant {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {χ : BKSpinGroup → ℝ} (hχc : Continuous χ) (hχk : HasCompactSupport χ)
    (hleft : ∀ (k : bkRayleighCompactSubgroup) (g : BKSpinGroup), χ (k.val * g) = χ g)
    (v : V) (k : bkRayleighCompactSubgroup) :
    ρ.operator k.val (bkBumpOp ρ μ χ v) = bkBumpOp ρ μ χ v := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  have hi := bkBumpOp_integrable ρ μ hχc hχk v
  let T := (ρ.operator k.val).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  change T (∫ g, (χ g : ℂ) • ρ.operator g v ∂μ) = ∫ g, (χ g : ℂ) • ρ.operator g v ∂μ
  rw [← T.integral_comp_comm hi]
  have hstep : (fun g => T ((χ g : ℂ) • ρ.operator g v)) =
      fun g => (χ g : ℂ) • ρ.operator (k.val * g) v := by
    ext g
    change ρ.operator k.val ((χ g : ℂ) • ρ.operator g v) = _
    rw [map_smul, ρ.map_mul]
  rw [hstep, ← integral_mul_left_eq_self (μ := μ)
    (fun g => (χ g : ℂ) • ρ.operator (k.val * g) v) k.val⁻¹]
  congr 1; ext g
  have hk : χ (k.val⁻¹ * g) = χ g := hleft k⁻¹ g
  rw [hk, ← mul_assoc, mul_inv_cancel, one_mul]

/-- `bkBumpSmooth ρ μ v` is `bkRayleighCompactSubgroup`-invariant for any `v : V`. -/
theorem bkBumpSmooth_fixed {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (v : V) (k : bkRayleighCompactSubgroup) :
    ρ.operator k.val (bkBumpSmooth ρ μ v) = bkBumpSmooth ρ μ v :=
  bkBumpOp_fixed_of_left_invariant ρ μ bkBumpPsi_continuous bkBumpPsi_compact
    (fun k g => by simpa using bkBumpPsi_biinvariant k 1 g) v k

/-- `bkBumpLapSmooth ρ μ v` is `bkRayleighCompactSubgroup`-invariant for any `v : V`. -/
theorem bkBumpLapSmooth_fixed {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (v : V) (k : bkRayleighCompactSubgroup) :
    ρ.operator k.val (bkBumpLapSmooth ρ μ v) = bkBumpLapSmooth ρ μ v :=
  bkBumpOp_fixed_of_left_invariant ρ μ bkBumpLapPsi_continuous bkBumpLapPsi_compact
    (fun k g => by simpa using bkBumpLapPsi_biinvariant k 1 g) v k

private theorem bkBumpOp_inner_single {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    {χ : BKSpinGroup → ℝ} (hχc : Continuous χ) (hχk : HasCompactSupport χ)
    (v : V) (h : BKSpinGroup) :
    ⟪bkBumpOp ρ μ χ v, ρ.operator h v⟫_ℂ =
      ∫ u, (χ (h * u) : ℂ) * ⟪ρ.operator u v, v⟫_ℂ ∂μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  have hi := bkBumpOp_integrable ρ μ hχc hχk v
  have h1 : ⟪bkBumpOp ρ μ χ v, ρ.operator h v⟫_ℂ =
      ∫ g, (χ g : ℂ) * ⟪ρ.operator g v, ρ.operator h v⟫_ℂ ∂μ := by
    calc
      ⟪bkBumpOp ρ μ χ v, ρ.operator h v⟫_ℂ
        = star ⟪ρ.operator h v, ∫ g, (χ g : ℂ) • ρ.operator g v ∂μ⟫_ℂ :=
          (inner_conj_symm _ _).symm
      _ = star (∫ g, ⟪ρ.operator h v, (χ g : ℂ) • ρ.operator g v⟫_ℂ ∂μ) := by
          rw [integral_inner hi]
      _ = ∫ g, star ⟪ρ.operator h v, (χ g : ℂ) • ρ.operator g v⟫_ℂ ∂μ :=
          integral_conj.symm
      _ = ∫ g, (χ g : ℂ) * ⟪ρ.operator g v, ρ.operator h v⟫_ℂ ∂μ := by
          congr 1; ext g
          rw [inner_smul_right, star_mul', Complex.star_def, Complex.conj_ofReal,
            inner_conj_symm]
  rw [h1]
  have hunit (g : BKSpinGroup) :
      ⟪ρ.operator g v, ρ.operator h v⟫_ℂ = ⟪ρ.operator (h⁻¹ * g) v, v⟫_ℂ := by
    have hcancel : ρ.operator h⁻¹ (ρ.operator h v) = v := by
      rw [← ρ.map_mul, inv_mul_cancel, ρ.map_one]
    calc
      ⟪ρ.operator g v, ρ.operator h v⟫_ℂ
        = ⟪ρ.operator h⁻¹ (ρ.operator g v), ρ.operator h⁻¹ (ρ.operator h v)⟫_ℂ :=
          ((ρ.operator h⁻¹).inner_map_map _ _).symm
      _ = ⟪ρ.operator (h⁻¹ * g) v, v⟫_ℂ := by rw [← ρ.map_mul, hcancel]
  simp_rw [hunit]
  rw [← integral_mul_left_eq_self (μ := μ)
    (fun g => (χ g : ℂ) * ⟪ρ.operator (h⁻¹ * g) v, v⟫_ℂ) h]
  congr 1; ext u
  rw [← mul_assoc, inv_mul_cancel, one_mul]

/-- Convolution formula for the inner product `⟪T_χ v, T_η v⟫`. -/
theorem bkBumpOp_inner_eq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (χ η : BKSpinGroup → ℝ)
    (hχc : Continuous χ) (hχk : HasCompactSupport χ)
    (hηc : Continuous η) (hηk : HasCompactSupport η) (v : V) :
    ⟪bkBumpOp ρ μ χ v, bkBumpOp ρ μ η v⟫_ℂ =
      ∫ u, ((∫ h, χ (h * u) * η h ∂μ : ℝ) : ℂ) * ⟪ρ.operator u v, v⟫_ℂ ∂μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  let _ : SigmaFinite μ := spin_sigmaFinite μ
  have hηi := bkBumpOp_integrable ρ μ hηc hηk v
  have hstep1 : ⟪bkBumpOp ρ μ χ v, bkBumpOp ρ μ η v⟫_ℂ =
      ∫ h, ∫ u, (η h : ℂ) * ((χ (h * u) : ℂ) * ⟪ρ.operator u v, v⟫_ℂ) ∂μ ∂μ := by
    change ⟪bkBumpOp ρ μ χ v, ∫ h, (η h : ℂ) • ρ.operator h v ∂μ⟫_ℂ = _
    rw [← integral_inner hηi]
    congr 1; ext h
    rw [inner_smul_right, bkBumpOp_inner_single ρ μ hχc hχk v h]
    exact (integral_const_mul _ _).symm
  rw [hstep1]
  let G : BKSpinGroup × BKSpinGroup → ℂ :=
    fun p => (η p.1 : ℂ) * ((χ (p.1 * p.2) : ℂ) * ⟪ρ.operator p.2 v, v⟫_ℂ)
  have hG_cont : Continuous G := by
    refine (Complex.continuous_ofReal.comp (hηc.comp continuous_fst)).mul ?_
    exact (Complex.continuous_ofReal.comp (hχc.comp (continuous_fst.mul continuous_snd))).mul
      (((ρ.strong_continuous v).comp continuous_snd).inner continuous_const)
  let K₂ : Set BKSpinGroup :=
    (fun p : BKSpinGroup × BKSpinGroup => p.1⁻¹ * p.2) '' (tsupport η ×ˢ tsupport χ)
  have hK₂ : IsCompact K₂ :=
    (hηk.prod hχk).image ((continuous_fst.inv).mul continuous_snd)
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact (hηk.prod hK₂) ?_
    rintro ⟨h, u⟩ hp
    have hηne : η h ≠ 0 := by
      intro h0; apply hp; simp [G, h0]
    have hχne : χ (h * u) ≠ 0 := by
      intro h0; apply hp; simp [G, h0]
    refine ⟨subset_tsupport η hηne, ?_⟩
    exact ⟨(h, h * u), ⟨subset_tsupport η hηne, subset_tsupport χ hχne⟩,
      by simp [← mul_assoc]⟩
  have hG_int : Integrable G (μ.prod μ) :=
    hG_cont.integrable_of_hasCompactSupport hG_supp
  rw [integral_integral_swap hG_int]
  congr 1; ext u
  have hmul_eq : (fun h => (η h : ℂ) * ((χ (h * u) : ℂ) * ⟪ρ.operator u v, v⟫_ℂ)) =
      fun h => ((χ (h * u) * η h : ℝ) : ℂ) * ⟪ρ.operator u v, v⟫_ℂ := by
    ext h; push_cast; ring
  rw [hmul_eq, integral_mul_const]
  congr 1
  have hreal_int : Integrable (fun h => χ (h * u) * η h) μ :=
    ((hχc.comp (continuous_id.mul continuous_const)).mul hηc).integrable_of_hasCompactSupport
      hηk.mul_left
  exact Complex.ofRealCLM.integral_comp_comm hreal_int

/-- Exact Cartan integration-by-parts identity in `V`:
`⟪T_{Δψ} v, T_ψ v⟫ = ∑ j : Fin 3, ‖T_{X_j ψ} v‖²`. -/
theorem bkBumpLapSmooth_inner_eq_sum_leftDeriv_sq {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (v : V) :
    ⟪bkBumpLapSmooth ρ μ v, bkBumpSmooth ρ μ v⟫_ℂ =
      ((∑ j : Fin 3, ‖bkBumpOp ρ μ (bkLeftDeriv j bkBumpPsi) v‖ ^ 2 : ℝ) : ℂ) := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  have hd_cont (j : Fin 3) : Continuous (bkLeftDeriv j bkBumpPsi) :=
    bkLeftDeriv_continuous j bkBumpPsi_entries
  have hd_supp (j : Fin 3) : HasCompactSupport (bkLeftDeriv j bkBumpPsi) :=
    bkLeftDeriv_hasCompactSupport j bkBumpPsi_compact
  have hd2_cont (j : Fin 3) : Continuous (bkLeftDeriv j (bkLeftDeriv j bkBumpPsi)) :=
    bkLeftDeriv_continuous j (bkLeftDeriv_entries j bkBumpPsi bkBumpPsi_entries)
  have hterm (j : Fin 3) :
      ((‖bkBumpOp ρ μ (bkLeftDeriv j bkBumpPsi) v‖ ^ 2 : ℝ) : ℂ) =
        ∫ u, ((∫ h, -(bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (h * u) * bkBumpPsi h) ∂μ : ℝ) : ℂ) *
          ⟪ρ.operator u v, v⟫_ℂ ∂μ := by
    have hnorm : ((‖bkBumpOp ρ μ (bkLeftDeriv j bkBumpPsi) v‖ ^ 2 : ℝ) : ℂ) =
        ⟪bkBumpOp ρ μ (bkLeftDeriv j bkBumpPsi) v, bkBumpOp ρ μ (bkLeftDeriv j bkBumpPsi) v⟫_ℂ := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (bkBumpOp ρ μ (bkLeftDeriv j bkBumpPsi) v)).symm
    rw [hnorm, bkBumpOp_inner_eq ρ μ _ _ (hd_cont j) (hd_supp j) (hd_cont j) (hd_supp j) v]
    congr 1; ext u; congr 2
    obtain ⟨F', hF', heq'⟩ := bkLeftDeriv_entries j bkBumpPsi bkBumpPsi_entries
    let R₀ : SpinMat →ₗ[ℝ] SpinMat :=
      { toFun := fun X a b => ∑ c : Fin 2, X a c * bkSpinEntries u c b
        map_add' := fun X Y => by ext a b; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun r X => by
          ext a b
          simp only [Pi.smul_apply, Complex.real_smul, Finset.mul_sum, RingHom.id_apply]
          exact Finset.sum_congr rfl fun c _ => by ring }
    have hαe : ∃ F : SpinMat → ℝ, ContDiff ℝ ∞ F ∧
        ∀ g, F (bkSpinEntries g) = bkLeftDeriv j bkBumpPsi (g * u) :=
      ⟨fun X => F' (R₀.toContinuousLinearMap X), hF'.comp R₀.toContinuousLinearMap.contDiff,
        fun g => heq' (g * u)⟩
    have hαc : HasCompactSupport (fun h => bkLeftDeriv j bkBumpPsi (h * u)) :=
      (hd_supp j).comp_homeomorph (Homeomorph.mulRight u)
    have hibp := bk_left_deriv_ibp μ j (fun h => bkLeftDeriv j bkBumpPsi (h * u))
      bkBumpPsi hαc bkBumpPsi_compact hαe bkBumpPsi_entries
    simp_rw [bkLeftDeriv_right_mul] at hibp
    rw [integral_neg, ← neg_eq_iff_eq_neg.mp hibp.symm]
  have hint_term (j : Fin 3) :
      Integrable (fun u =>
        ((∫ h, -(bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (h * u) * bkBumpPsi h) ∂μ : ℝ) : ℂ) *
          ⟪ρ.operator u v, v⟫_ℂ) μ := by
    let f_j : BKSpinGroup → ℝ :=
      fun u => ∫ h, -(bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (h * u) * bkBumpPsi h) ∂μ
    have hcont_f : Continuous f_j := by
      obtain ⟨M, _, hM⟩ := spin_continuous_compact_bdd (hd2_cont j)
        (bkLeftDeriv_hasCompactSupport j (hd_supp j))
      refine continuous_of_dominated (bound := fun h => M * ‖bkBumpPsi h‖) ?_ ?_ ?_ ?_
      · intro u
        exact (((hd2_cont j).comp (continuous_id.mul continuous_const)).mul
          bkBumpPsi_continuous).neg.aestronglyMeasurable
      · intro u
        refine Eventually.of_forall fun h => ?_
        rw [norm_neg, norm_mul]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      · exact (bkBumpPsi_continuous.norm.integrable_of_hasCompactSupport bkBumpPsi_compact.norm).const_mul M
      · refine Eventually.of_forall fun h => ?_
        exact (((hd2_cont j).comp (continuous_const.mul continuous_id)).mul continuous_const).neg
    let K₃ : Set BKSpinGroup := {g | bisectorFrobeniusSq g ≤ 3}
    let K₂ : Set BKSpinGroup := (fun p : BKSpinGroup × BKSpinGroup => p.1⁻¹ * p.2) '' (K₃ ×ˢ K₃)
    have hK₂ : IsCompact K₂ :=
      ((isCompact_spin_radial_le 3).prod (isCompact_spin_radial_le 3)).image
        ((continuous_fst.inv).mul continuous_snd)
    have hsupp_f : HasCompactSupport (fun u => (f_j u : ℂ) * ⟪ρ.operator u v, v⟫_ℂ) := by
      refine HasCompactSupport.of_support_subset_isCompact hK₂ ?_
      intro u hu
      by_contra hnot
      have hz : f_j u = 0 := by
        apply integral_eq_zero_of_ae
        refine Eventually.of_forall fun h => ?_
        by_cases hh : bkBumpPsi h = 0
        · simp [hh]
        · have h1 : h ∈ K₃ := bkBumpPsi_support_ball hh
          have h2 : bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (h * u) = 0 := by
            by_contra hne
            have hmem1 : h * u ∈ tsupport bkBumpPsi :=
              bkLeftDeriv_tsupport_subset j bkBumpPsi
                (bkLeftDeriv_tsupport_subset j _ (subset_tsupport _ hne))
            have hK3_closed : IsClosed K₃ := (isCompact_spin_radial_le 3).isClosed
            have hmem3 : h * u ∈ K₃ :=
              (closure_minimal (fun _ hx => bkBumpPsi_support_ball hx) hK3_closed) hmem1
            exact hnot ⟨(h, h * u), ⟨h1, hmem3⟩, by simp [← mul_assoc]⟩
          simp [h2]
      exact hu (by simp [hz])
    exact ((Complex.continuous_ofReal.comp hcont_f).mul
      ((ρ.strong_continuous v).inner continuous_const)).integrable_of_hasCompactSupport hsupp_f
  rw [Complex.ofReal_sum]
  simp_rw [hterm]
  rw [← integral_finsetSum Finset.univ (fun j _ => hint_term j)]
  rw [bkBumpLapSmooth, bkBumpSmooth,
    bkBumpOp_inner_eq ρ μ bkBumpLapPsi bkBumpPsi
      bkBumpLapPsi_continuous bkBumpLapPsi_compact bkBumpPsi_continuous bkBumpPsi_compact v]
  congr 1; ext u
  rw [← Finset.sum_mul]
  congr 1
  have hinner_int (j : Fin 3) :
      Integrable (fun h => -(bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (h * u) * bkBumpPsi h)) μ :=
    (((hd2_cont j).comp (continuous_id.mul continuous_const)).mul
      bkBumpPsi_continuous).neg.integrable_of_hasCompactSupport bkBumpPsi_compact.mul_left.neg
  norm_cast
  rw [← integral_finsetSum Finset.univ (fun j _ => hinner_int j)]
  congr 1; ext h
  have hsum := bk_left_deriv_second_sum bkBumpPsiH3_smooth bkBumpPsi_eq_foot bkBumpPsi_inv (h * u)
  have hlap : bkH3Laplace bkBumpPsiH3 (spinFoot (h * u)⁻¹) = bkBumpLapPsi (h * u) := by
    rw [← bkBumpLapPsi_eq_laplace (h * u)⁻¹, bkBumpLapPsi_inv]
  rw [hlap] at hsum
  calc
    bkBumpLapPsi (h * u) * bkBumpPsi h
      = (-(∑ j : Fin 3, bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (h * u))) * bkBumpPsi h := by
        rw [hsum, neg_neg]
    _ = ∑ j : Fin 3, -(bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (h * u) * bkBumpPsi h) := by
        rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]

/-! ### Section 4: Local integrability of quotient representatives on compact sets -/

private theorem bkModelRep_aestronglyMeasurable
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (u : BKSpinQuotientL2 model.μ model.F) :
    AEStronglyMeasurable (model.rep u) model.μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ := h3Level_countable q
  let A (γ : bkAppendixH3Subgroup q) : Set BKSpinGroup := (fun h => γ.val * h) ⁻¹' model.F
  have hA_meas (γ : bkAppendixH3Subgroup q) : MeasurableSet (A γ) :=
    model.measurable_F.preimage (continuous_const.mul continuous_id).measurable
  have hA_ae (γ : bkAppendixH3Subgroup q) :
      AEStronglyMeasurable (model.rep u) (model.μ.restrict (A γ)) := by
    have hmp := measurePreserving_mul_left model.μ γ.val
    have hF_aesm : AEStronglyMeasurable (model.rep u) (model.μ.restrict model.F) :=
      (Lp.aestronglyMeasurable u).congr (model.rep_ae u).symm
    have hmap : (model.μ.restrict (A γ)).map (fun h => γ.val * h) = model.μ.restrict model.F :=
      (hmp.restrict_preimage model.measurable_F).map_eq
    have hcomp : AEStronglyMeasurable (fun h => model.rep u (γ.val * h)) (model.μ.restrict (A γ)) := by
      have hqmp : QuasiMeasurePreserving (fun h : BKSpinGroup => γ.val * h)
          (model.μ.restrict (A γ)) (model.μ.restrict model.F) := by
        refine ⟨hmp.measurable.aemeasurable, ?_⟩
        rw [hmap]
      exact hF_aesm.comp_quasiMeasurePreserving hqmp
    exact hcomp.congr (Eventually.of_forall fun h => model.rep_invariant u γ h)
  have hcover : ∀ᵐ h ∂model.μ, h ∈ ⋃ γ : bkAppendixH3Subgroup q, A γ := by
    filter_upwards [model.fundamental] with h ⟨y, ⟨hyF, γ, hγ⟩, _⟩
    exact mem_iUnion.mpr ⟨γ, by simpa [A, hγ] using hyF⟩
  have hres : model.μ.restrict (⋃ γ : bkAppendixH3Subgroup q, A γ) = model.μ :=
    Measure.restrict_eq_self_of_ae_mem hcover
  rw [← hres]
  exact (aestronglyMeasurable_iUnion_iff (f := model.rep u) (s := A)).mpr hA_ae

private theorem bkAppendixH3Subgroup_compact_finite (q : ℕ) {K : Set BKSpinGroup} (hK : IsCompact K) :
    {γ : bkAppendixH3Subgroup q | ∃ x ∈ K, ∃ y ∈ K, γ.val * x = y}.Finite := by
  let S : Set BKSpinGroup := (fun p : BKSpinGroup × BKSpinGroup => p.2 * p.1⁻¹) '' (K ×ˢ K)
  have hS : IsCompact S := (hK.prod hK).image (continuous_snd.mul continuous_fst.inv)
  have hfrob_cont : Continuous bisectorFrobeniusSq :=
    spinMatFrobSq_continuous.comp bkSpinEntries_continuous
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn hfrob_cont.continuousOn
  have hfin := h3Level_finite q (show ((0, 1) : BKH3Coordinates) ∈ bkH3 from by simp [bkH3]) T
  refine hfin.subset ?_
  rintro γ ⟨x, hx, y, hy, hxy⟩
  have hmem : γ.val ∈ S := ⟨(x, y), ⟨hx, hy⟩, by dsimp only; rw [← hxy, mul_inv_cancel_right]⟩
  change h3Height (bkH3Act γ.val (0, 1)) ≤ T
  rw [← spin_origin_height]
  exact (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hT γ.val hmem)

private theorem bkSpinL2_lintegral_sq_lt_top
    {μ : Measure BKSpinGroup} {F : Set BKSpinGroup}
    (u : BKSpinQuotientL2 μ F) :
    (∫⁻ y in F, ‖u y‖ₑ ^ 2 ∂μ) < ⊤ := by
  have hlt := (Lp.memLp u).eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.aestronglyMeasurable u)] at hlt
  simp only [ENNReal.toReal_ofNat] at hlt
  have hsq : (∫⁻ y in F, ‖u y‖ₑ ^ (2 : ℝ) ∂μ) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    rw [htop] at hlt
    simp at hlt
  simpa [ENNReal.rpow_two] using hsq

private theorem bkAppendixH3Subgroup_overlap_bound (q : ℕ) {K : Set BKSpinGroup} (hK : IsCompact K) :
    ∃ M : ℕ, ∀ y : BKSpinGroup,
      (∑' γ : bkAppendixH3Subgroup q, K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y)) ≤ M := by
  let S := bkAppendixH3Subgroup_compact_finite q hK
  refine ⟨S.toFinset.card, fun y => ?_⟩
  by_cases hex : ∃ γ₀ : bkAppendixH3Subgroup q, γ₀.val⁻¹ * y ∈ K
  · obtain ⟨γ₀, hγ₀⟩ := hex
    let T : Finset (bkAppendixH3Subgroup q) := S.toFinset.image (fun σ => γ₀ * σ)
    have hsupp : ∀ γ : bkAppendixH3Subgroup q, γ ∉ T →
        K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y) = 0 := by
      intro γ hγ
      apply Set.indicator_of_notMem
      intro hmem
      apply hγ
      refine Finset.mem_image.mpr ⟨γ₀⁻¹ * γ, ?_, by simp⟩
      rw [Set.Finite.mem_toFinset]
      refine ⟨γ.val⁻¹ * y, hmem, γ₀.val⁻¹ * y, hγ₀, ?_⟩
      simp [mul_assoc]
    rw [tsum_eq_sum hsupp]
    calc
      ∑ γ ∈ T, K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y)
        ≤ ∑ _γ ∈ T, (1 : ℝ≥0∞) := Finset.sum_le_sum fun γ _ => by
          by_cases h : γ.val⁻¹ * y ∈ K <;> simp [h]
      _ = (T.card : ℝ≥0∞) := by simp
      _ ≤ (S.toFinset.card : ℝ≥0∞) := by exact_mod_cast Finset.card_image_le
  · push Not at hex
    simp [Set.indicator_of_notMem (hex _)]

private theorem bkModelRep_lintegral_sq_slice_eq
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (u : BKSpinQuotientL2 model.μ model.F) {K : Set BKSpinGroup} (hK : IsCompact K)
    (γ : bkAppendixH3Subgroup q) :
    (∫⁻ h in K ∩ (fun h => γ.val * h) ⁻¹' model.F, ‖model.rep u h‖ₑ ^ 2 ∂model.μ) =
      ∫⁻ y in model.F, K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y) * ‖model.rep u y‖ₑ ^ 2 ∂model.μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : model.μ.IsHaarMeasure := model.haar
  have hA_meas : MeasurableSet ((fun h : BKSpinGroup => γ.val * h) ⁻¹' model.F) :=
    model.measurable_F.preimage (continuous_const.mul continuous_id).measurable
  have hmp := measurePreserving_mul_left model.μ γ.val
  rw [← lintegral_indicator (hK.measurableSet.inter hA_meas)]
  conv_rhs =>
    rw [← lintegral_indicator model.measurable_F,
      ← hmp.lintegral_comp_emb (Homeomorph.mulLeft γ.val).measurableEmbedding]
  congr 1; ext h
  change (K ∩ (fun h => γ.val * h) ⁻¹' model.F).indicator (fun h => ‖model.rep u h‖ₑ ^ 2) h =
    model.F.indicator (fun y => K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y) *
      ‖model.rep u y‖ₑ ^ 2) (γ.val * h)
  by_cases hF : γ.val * h ∈ model.F
  · by_cases hKh : h ∈ K
    · have hinv : γ.val⁻¹ * (γ.val * h) = h := by simp [← mul_assoc]
      simp [hF, hKh, hinv, model.rep_invariant u γ h]
    · have hinv : γ.val⁻¹ * (γ.val * h) = h := by simp [← mul_assoc]
      simp [hF, hKh, hinv]
  · simp [hF]

private theorem bkModelRep_lintegral_sq_compact_lt_top
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (u : BKSpinQuotientL2 model.μ model.F) {K : Set BKSpinGroup} (hK : IsCompact K) :
    (∫⁻ h in K, ‖model.rep u h‖ₑ ^ 2 ∂model.μ) < ⊤ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ := h3Level_countable q
  obtain ⟨M, hcount⟩ := bkAppendixH3Subgroup_overlap_bound q hK
  let A (γ : bkAppendixH3Subgroup q) : Set BKSpinGroup := (fun h => γ.val * h) ⁻¹' model.F
  have hA_meas (γ : bkAppendixH3Subgroup q) : MeasurableSet (A γ) :=
    model.measurable_F.preimage (continuous_const.mul continuous_id).measurable
  have hcover : ∀ᵐ h ∂model.μ.restrict K, h ∈ ⋃ γ : bkAppendixH3Subgroup q, A γ := by
    filter_upwards [ae_restrict_of_ae model.fundamental] with h ⟨y, ⟨hyF, γ, hγ⟩, _⟩
    exact mem_iUnion.mpr ⟨γ, by simpa [A, hγ] using hyF⟩
  have hl2_fin : (∫⁻ y in model.F, ‖model.rep u y‖ₑ ^ 2 ∂model.μ) < ⊤ := by
    have heq : (∫⁻ y in model.F, ‖model.rep u y‖ₑ ^ 2 ∂model.μ) =
        ∫⁻ y in model.F, ‖u y‖ₑ ^ 2 ∂model.μ :=
      lintegral_congr_ae ((model.rep_ae u).mono fun y hy => by simp [hy])
    rw [heq]
    exact bkSpinL2_lintegral_sq_lt_top u
  have hres : (model.μ.restrict K).restrict (⋃ γ : bkAppendixH3Subgroup q, A γ) = model.μ.restrict K :=
    Measure.restrict_eq_self_of_ae_mem hcover
  have hstep1 : (∫⁻ h in K, ‖model.rep u h‖ₑ ^ 2 ∂model.μ) ≤
      ∑' γ : bkAppendixH3Subgroup q, ∫⁻ h in K ∩ A γ, ‖model.rep u h‖ₑ ^ 2 ∂model.μ := by
    conv_lhs => rw [← hres]
    have hle := lintegral_iUnion_le (μ := model.μ.restrict K) A (fun h => ‖model.rep u h‖ₑ ^ 2)
    refine hle.trans_eq (tsum_congr fun γ => ?_)
    rw [Measure.restrict_restrict (hA_meas γ), Set.inter_comm]
  have hmeas_g : AEMeasurable (fun y => ‖model.rep u y‖ₑ ^ 2) (model.μ.restrict model.F) :=
    ((bkModelRep_aestronglyMeasurable model u).restrict.eNorm).pow_const 2
  have hmeas_term (γ : bkAppendixH3Subgroup q) :
      AEMeasurable (fun y => K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y) * ‖model.rep u y‖ₑ ^ 2)
        (model.μ.restrict model.F) := by
    have hind : Measurable (fun y : BKSpinGroup => K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y)) :=
      (measurable_const.indicator hK.measurableSet).comp (continuous_const.mul continuous_id).measurable
    exact hind.aemeasurable.mul hmeas_g
  have htsum_eq :
      (∑' γ : bkAppendixH3Subgroup q,
        ∫⁻ y in model.F, K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y) * ‖model.rep u y‖ₑ ^ 2 ∂model.μ) =
        ∫⁻ y in model.F, (∑' γ : bkAppendixH3Subgroup q,
          K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y)) * ‖model.rep u y‖ₑ ^ 2 ∂model.μ := by
    rw [← lintegral_tsum hmeas_term]
    congr 1; ext y; rw [ENNReal.tsum_mul_right]
  calc
    (∫⁻ h in K, ‖model.rep u h‖ₑ ^ 2 ∂model.μ)
      ≤ ∑' γ : bkAppendixH3Subgroup q,
          ∫⁻ y in model.F, K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y) *
            ‖model.rep u y‖ₑ ^ 2 ∂model.μ := by
        simpa only [A, bkModelRep_lintegral_sq_slice_eq model u hK] using hstep1
    _ = ∫⁻ y in model.F, (∑' γ : bkAppendixH3Subgroup q,
          K.indicator (fun _ => (1 : ℝ≥0∞)) (γ.val⁻¹ * y)) * ‖model.rep u y‖ₑ ^ 2 ∂model.μ := htsum_eq
    _ ≤ ∫⁻ y in model.F, (M : ℝ≥0∞) * ‖model.rep u y‖ₑ ^ 2 ∂model.μ :=
        lintegral_mono fun y => mul_le_mul_left (hcount y) _
    _ = (M : ℝ≥0∞) * ∫⁻ y in model.F, ‖model.rep u y‖ₑ ^ 2 ∂model.μ := lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top M) hl2_fin

private theorem bkModelRep_integrableOn_compact
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (u : BKSpinQuotientL2 model.μ model.F) {K : Set BKSpinGroup} (hK : IsCompact K) :
    IntegrableOn (model.rep u) K model.μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : model.μ.IsHaarMeasure := model.haar
  have hmeas : AEStronglyMeasurable (model.rep u) (model.μ.restrict K) :=
    (bkModelRep_aestronglyMeasurable model u).restrict
  refine ⟨hmeas, ?_⟩
  have hl2_K := bkModelRep_lintegral_sq_compact_lt_top model u hK
  have hle_one_sq (x : ℝ≥0∞) : x ≤ 1 + x ^ 2 := by
    rcases le_total x 1 with hx | hx
    · exact hx.trans le_self_add
    · calc x = x * 1 := (mul_one x).symm
        _ ≤ x * x := mul_le_mul_right hx x
        _ = x ^ 2 := (pow_two x).symm
        _ ≤ 1 + x ^ 2 := le_add_self
  change (∫⁻ h in K, ‖model.rep u h‖ₑ ∂model.μ) < ⊤
  calc
    (∫⁻ h in K, ‖model.rep u h‖ₑ ∂model.μ)
      ≤ ∫⁻ h in K, (1 + ‖model.rep u h‖ₑ ^ 2) ∂model.μ :=
        lintegral_mono fun h => hle_one_sq _
    _ = model.μ K + ∫⁻ h in K, ‖model.rep u h‖ₑ ^ 2 ∂model.μ := by
        rw [lintegral_add_left measurable_const, lintegral_const, one_mul, Measure.restrict_apply_univ]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hK.measure_lt_top, hl2_K⟩

/-! ### Section 5: Pointwise frame convolution `bkBumpConv`, `=ᵐ` identity, and smoothness -/

/-- Pointwise frame convolution `a ↦ ∫ g, (χ g : ℂ) * model.rep (model.embed v) (a * g) ∂model.μ`. -/
def bkBumpConv {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (χ : BKSpinGroup → ℝ) (v : V) (a : BKSpinGroup) : ℂ :=
  ∫ g, (χ g : ℂ) * model.rep (model.embed v) (a * g) ∂model.μ

theorem bkBumpConv_eq_left_shift {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (χ : BKSpinGroup → ℝ) (v : V) (a : BKSpinGroup) :
    bkBumpConv model χ v a =
      ∫ h, (χ (a⁻¹ * h) : ℂ) * model.rep (model.embed v) h ∂model.μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : model.μ.IsHaarMeasure := model.haar
  unfold bkBumpConv
  rw [← integral_mul_left_eq_self (μ := model.μ)
    (fun h => (χ (a⁻¹ * h) : ℂ) * model.rep (model.embed v) h) a]
  congr 1; ext g
  rw [← mul_assoc, inv_mul_cancel, one_mul]

private theorem bkBumpConv_left_invariant {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (χ : BKSpinGroup → ℝ) (v : V) (γ : bkAppendixH3Subgroup q) (a : BKSpinGroup) :
    bkBumpConv model χ v (γ.val * a) = bkBumpConv model χ v a := by
  unfold bkBumpConv
  congr 1; ext g
  rw [mul_assoc, model.rep_invariant]

private theorem bkBumpConv_continuous {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    {χ : BKSpinGroup → ℝ} (hχc : Continuous χ) (hχk : HasCompactSupport χ) (v : V) :
    Continuous (bkBumpConv model χ v) := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  let _ : model.μ.IsHaarMeasure := model.haar
  rw [continuous_iff_continuousAt]
  intro a₀
  obtain ⟨N, hN_comp, hN_mem⟩ := exists_compact_mem_nhds a₀
  let K : Set BKSpinGroup := (fun p : BKSpinGroup × BKSpinGroup => p.1 * p.2) '' (N ×ˢ tsupport χ)
  have hK : IsCompact K := (hN_comp.prod hχk).image (continuous_fst.mul continuous_snd)
  obtain ⟨M, hM0, hM⟩ := spin_continuous_compact_bdd hχc hχk
  have hU_int : Integrable (K.indicator (fun h => M * ‖model.rep (model.embed v) h‖)) model.μ := by
    rw [integrable_indicator_iff hK.measurableSet]
    exact (bkModelRep_integrableOn_compact model (model.embed v) hK).norm.const_mul M
  have heq : bkBumpConv model χ v =
      fun a => ∫ h, (χ (a⁻¹ * h) : ℂ) * model.rep (model.embed v) h ∂model.μ :=
    funext (bkBumpConv_eq_left_shift model χ v)
  rw [heq]
  refine continuousAt_of_dominated (bound := K.indicator (fun h => M * ‖model.rep (model.embed v) h‖))
    ?_ ?_ hU_int ?_
  · refine Eventually.of_forall fun a => ?_
    exact (Complex.continuous_ofReal.comp
      (hχc.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
      (bkModelRep_aestronglyMeasurable model (model.embed v))
  · filter_upwards [hN_mem] with a ha
    refine Eventually.of_forall fun h => ?_
    by_cases hχ0 : χ (a⁻¹ * h) = 0
    · simp only [hχ0, Complex.ofReal_zero, zero_mul, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM0 (norm_nonneg _)) h
    · have hmemK : h ∈ K :=
        ⟨(a, a⁻¹ * h), ⟨ha, subset_tsupport χ hχ0⟩, by simp [← mul_assoc]⟩
      rw [Set.indicator_of_mem hmemK, norm_mul, Complex.norm_real]
      exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · refine Eventually.of_forall fun h => ?_
    exact ((Complex.continuous_ofReal.comp
      (hχc.comp (continuous_inv.mul continuous_const))).mul continuous_const).continuousAt

private theorem bk_ae_eq_of_restrict_F
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    {f₁ f₂ : BKSpinGroup → ℂ}
    (hinv₁ : ∀ (γ : bkAppendixH3Subgroup q) g, f₁ (γ.val * g) = f₁ g)
    (hinv₂ : ∀ (γ : bkAppendixH3Subgroup q) g, f₂ (γ.val * g) = f₂ g)
    (hF : f₁ =ᵐ[model.μ.restrict model.F] f₂) :
    f₁ =ᵐ[model.μ] f₂ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ := h3Level_countable q
  let A (γ : bkAppendixH3Subgroup q) : Set BKSpinGroup := (fun h => γ.val * h) ⁻¹' model.F
  have hγ_ae (γ : bkAppendixH3Subgroup q) : f₁ =ᵐ[model.μ.restrict (A γ)] f₂ := by
    have hmp := measurePreserving_mul_left model.μ γ.val
    have hmap : (model.μ.restrict (A γ)).map (fun h => γ.val * h) = model.μ.restrict model.F :=
      (hmp.restrict_preimage model.measurable_F).map_eq
    have hqmp : QuasiMeasurePreserving (fun h : BKSpinGroup => γ.val * h)
        (model.μ.restrict (A γ)) (model.μ.restrict model.F) :=
      ⟨hmp.measurable.aemeasurable, by rw [hmap]⟩
    filter_upwards [hqmp.ae_eq_comp hF] with h hh
    simpa only [Function.comp_apply, hinv₁ γ h, hinv₂ γ h] using hh
  have hcover : ∀ᵐ h ∂model.μ, h ∈ ⋃ γ : bkAppendixH3Subgroup q, A γ := by
    filter_upwards [model.fundamental] with h ⟨y, ⟨hyF, γ, hγ⟩, _⟩
    exact mem_iUnion.mpr ⟨γ, by simpa [A, hγ] using hyF⟩
  have hres : model.μ.restrict (⋃ γ : bkAppendixH3Subgroup q, A γ) = model.μ :=
    Measure.restrict_eq_self_of_ae_mem hcover
  rw [← hres]
  exact (ae_restrict_iUnion_iff A (fun a => f₁ a = f₂ a)).mpr hγ_ae

private theorem bk_mul_qmp_prod_restrict
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ) :
    QuasiMeasurePreserving (fun p : BKSpinGroup × BKSpinGroup => p.2 * p.1)
      (model.μ.prod (model.μ.restrict model.F)) model.μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ : SigmaFinite model.μ := spin_sigmaFinite model.μ
  have hm : Measurable (fun p : BKSpinGroup × BKSpinGroup => p.2 * p.1) :=
    (continuous_snd.mul continuous_fst).measurable
  refine ⟨hm.aemeasurable, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun E hE hE0 => ?_
  rw [Measure.map_apply hm hE, Measure.prod_apply_symm (hE.preimage hm)]
  have hslice (a : BKSpinGroup) :
      model.μ ((fun g : BKSpinGroup => (g, a)) ⁻¹'
        ((fun p : BKSpinGroup × BKSpinGroup => p.2 * p.1) ⁻¹' E)) = 0 := by
    have hmp := measurePreserving_mul_left model.μ a
    rw [← hmp.measure_preimage hE.nullMeasurableSet] at hE0
    exact hE0
  simp [hslice]

private theorem bkBumpConv_pairing_eq
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    {χ : BKSpinGroup → ℝ} (hχc : Continuous χ) (hχk : HasCompactSupport χ)
    (v : V) (w : BKSpinQuotientL2 model.μ model.F) :
    IntegrableOn (fun a => ⟪w a, bkBumpConv model χ v a⟫_ℂ) model.F model.μ ∧
    ⟪w, model.embed (bkBumpOp ρ model.μ χ v)⟫_ℂ =
      ∫ a in model.F, ⟪w a, bkBumpConv model χ v a⟫_ℂ ∂model.μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ : SigmaFinite model.μ := spin_sigmaFinite model.μ
  let U := model.rep (model.embed v)
  let G : BKSpinGroup × BKSpinGroup → ℂ :=
    fun p => (χ p.1 : ℂ) * ⟪w p.2, U (p.2 * p.1)⟫_ℂ
  have hG_meas : AEStronglyMeasurable G (model.μ.prod (model.μ.restrict model.F)) := by
    have h1 : AEStronglyMeasurable (fun p : BKSpinGroup × BKSpinGroup => (χ p.1 : ℂ))
        (model.μ.prod (model.μ.restrict model.F)) :=
      (Complex.continuous_ofReal.comp (hχc.comp continuous_fst)).aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun p : BKSpinGroup × BKSpinGroup => w p.2)
        (model.μ.prod (model.μ.restrict model.F)) :=
      (Lp.aestronglyMeasurable w).comp_snd
    have h3 : AEStronglyMeasurable (fun p : BKSpinGroup × BKSpinGroup => U (p.2 * p.1))
        (model.μ.prod (model.μ.restrict model.F)) :=
      (bkModelRep_aestronglyMeasurable model (model.embed v)).comp_quasiMeasurePreserving
        (bk_mul_qmp_prod_restrict model)
    exact h1.mul (h2.inner h3)
  have hslice_bound (g : BKSpinGroup) :
      (∫⁻ a in model.F, ‖w a‖ₑ * ‖U (a * g)‖ₑ ∂model.μ) ≤
        (∫⁻ a in model.F, ‖w a‖ₑ ^ 2 ∂model.μ) +
          (∫⁻ a in model.F, ‖(model.embed v) a‖ₑ ^ 2 ∂model.μ) := by
    have hmul_le (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
      rcases le_total x y with hxy | hyx
      · calc x * y ≤ y * y := mul_le_mul_left hxy y
          _ = y ^ 2 := (pow_two y).symm
          _ ≤ x ^ 2 + y ^ 2 := le_add_self
      · calc x * y ≤ x * x := mul_le_mul_right hyx x
          _ = x ^ 2 := (pow_two x).symm
          _ ≤ x ^ 2 + y ^ 2 := le_self_add
    have hreg_ae : (fun a => U (a * g)) =ᵐ[model.μ.restrict model.F]
        model.regular.operator g (model.embed v) :=
      EventuallyEq.trans
        (ae_restrict_of_ae (model.right_translation g (model.embed v)).symm)
        (model.rep_ae (model.regular.operator g (model.embed v)))
    have hnorm_eq : (∫⁻ a in model.F, ‖U (a * g)‖ₑ ^ 2 ∂model.μ) =
        ∫⁻ a in model.F, ‖(model.embed v) a‖ₑ ^ 2 ∂model.μ := by
      have h1 : (∫⁻ a in model.F, ‖U (a * g)‖ₑ ^ 2 ∂model.μ) =
          ∫⁻ a in model.F, ‖(model.regular.operator g (model.embed v)) a‖ₑ ^ 2 ∂model.μ :=
        lintegral_congr_ae (hreg_ae.mono fun a ha => by simp [ha])
      rw [h1]
      have h2 : eLpNorm (model.regular.operator g (model.embed v)) 2 (model.μ.restrict model.F) =
          eLpNorm (model.embed v) 2 (model.μ.restrict model.F) := by
        have hnorm : ‖model.regular.operator g (model.embed v)‖ = ‖model.embed v‖ :=
          (model.regular.operator g).norm_map _
        rw [Lp.norm_def, Lp.norm_def] at hnorm
        exact (ENNReal.toReal_eq_toReal_iff'
          (Lp.memLp _).eLpNorm_lt_top.ne (Lp.memLp _).eLpNorm_lt_top.ne).mp hnorm
      have hsq := congrArg (fun x : ℝ≥0∞ => x ^ (2 : ℝ)) h2
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable _),
          eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
            (Lp.aestronglyMeasurable _)] at hsq
      simp only [ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, one_div] at hsq
      norm_num at hsq
      simpa [ENNReal.rpow_two] using hsq
    calc
      (∫⁻ a in model.F, ‖w a‖ₑ * ‖U (a * g)‖ₑ ∂model.μ)
        ≤ ∫⁻ a in model.F, (‖w a‖ₑ ^ 2 + ‖U (a * g)‖ₑ ^ 2) ∂model.μ :=
          lintegral_mono fun a => hmul_le _ _
      _ = (∫⁻ a in model.F, ‖w a‖ₑ ^ 2 ∂model.μ) +
            (∫⁻ a in model.F, ‖U (a * g)‖ₑ ^ 2 ∂model.μ) := by
          rw [lintegral_add_left' ((Lp.aestronglyMeasurable w).eNorm.pow_const 2)]
      _ = _ := by rw [hnorm_eq]
  have hfin_lp (z : BKSpinQuotientL2 model.μ model.F) :
      (∫⁻ a in model.F, ‖z a‖ₑ ^ 2 ∂model.μ) < ⊤ :=
    bkSpinL2_lintegral_sq_lt_top z
  have hG_int : Integrable G (model.μ.prod (model.μ.restrict model.F)) := by
    refine ⟨hG_meas, ?_⟩
    change (∫⁻ p, ‖G p‖ₑ ∂(model.μ.prod (model.μ.restrict model.F))) < ⊤
    rw [lintegral_prod _ hG_meas.eNorm]
    let C : ℝ≥0∞ := (∫⁻ a in model.F, ‖w a‖ₑ ^ 2 ∂model.μ) +
      (∫⁻ a in model.F, ‖(model.embed v) a‖ₑ ^ 2 ∂model.μ)
    have hC_lt : C < ⊤ := ENNReal.add_lt_top.mpr ⟨hfin_lp w, hfin_lp (model.embed v)⟩
    have hχ_fin : (∫⁻ g, ‖χ g‖ₑ ∂model.μ) < ⊤ :=
      (hχc.integrable_of_hasCompactSupport hχk).hasFiniteIntegral
    calc
      (∫⁻ g, ∫⁻ a in model.F, ‖G (g, a)‖ₑ ∂model.μ ∂model.μ)
        ≤ ∫⁻ g, ‖χ g‖ₑ * C ∂model.μ := by
          refine lintegral_mono fun g => ?_
          have heq : (fun a => ‖G (g, a)‖ₑ) = fun a => ‖χ g‖ₑ * (‖w a‖ₑ * ‖U (a * g)‖ₑ) := by
            ext a
            rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _)]
            congr 1
            simp only [G, RCLike.inner_apply, norm_mul, Complex.norm_real, RCLike.norm_conj]
            ring
          rw [heq, lintegral_const_mul' _ _ (by simp)]
          exact mul_le_mul_right (hslice_bound g) _
      _ = (∫⁻ g, ‖χ g‖ₑ ∂model.μ) * C := lintegral_mul_const' _ _ hC_lt.ne
      _ < ⊤ := ENNReal.mul_lt_top hχ_fin hC_lt
  have hswap := integral_integral_swap (f := fun g a => G (g, a)) hG_int
  have hinner_eq (a : BKSpinGroup) :
      (∫ g, G (g, a) ∂model.μ) = ⟪w a, bkBumpConv model χ v a⟫_ℂ := by
    dsimp only [G, bkBumpConv]
    have h1 : (fun g => (χ g : ℂ) * ⟪w a, U (a * g)⟫_ℂ) =
        fun g => star (w a) * ((χ g : ℂ) * U (a * g)) := by
      ext g; simp [RCLike.inner_apply]; ring
    rw [h1, integral_const_mul]
    simp only [RCLike.inner_apply, U]
    rw [mul_comm, Complex.star_def]
  have houter_eq (g : BKSpinGroup) :
      (∫ a in model.F, G (g, a) ∂model.μ) =
        (χ g : ℂ) * ⟪w, model.embed (ρ.operator g v)⟫_ℂ := by
    dsimp only [G]
    rw [integral_const_mul, model.intertwine g v, L2.inner_def]
    congr 1
    apply integral_congr_ae
    have hreg := EventuallyEq.trans
      (ae_restrict_of_ae (model.right_translation g (model.embed v)).symm)
      (model.rep_ae (model.regular.operator g (model.embed v)))
    filter_upwards [hreg] with a ha
    dsimp only [U]
    rw [ha]
  have hF_int : IntegrableOn (fun a => ⟪w a, bkBumpConv model χ v a⟫_ℂ) model.F model.μ := by
    have := hG_int.integral_prod_right
    exact this.congr (Eventually.of_forall hinner_eq)
  refine ⟨hF_int, ?_⟩
  let L : V →L[ℂ] ℂ := (innerSL ℂ w).comp model.embed.toContinuousLinearMap
  have hL : ⟪w, model.embed (bkBumpOp ρ model.μ χ v)⟫_ℂ =
      ∫ g, (χ g : ℂ) * ⟪w, model.embed (ρ.operator g v)⟫_ℂ ∂model.μ := by
    change (L.restrictScalars ℝ) (∫ g, (χ g : ℂ) • ρ.operator g v ∂model.μ) = _
    rw [← (L.restrictScalars ℝ).integral_comp_comm (bkBumpOp_integrable ρ model.μ hχc hχk v)]
    congr 1; ext g
    change L ((χ g : ℂ) • ρ.operator g v) = _
    rw [map_smul, smul_eq_mul]; rfl
  rw [hL]
  calc
    (∫ g, (χ g : ℂ) * ⟪w, model.embed (ρ.operator g v)⟫_ℂ ∂model.μ)
      = ∫ g, ∫ a in model.F, G (g, a) ∂model.μ ∂model.μ := by
        congr 1; ext g; exact (houter_eq g).symm
    _ = ∫ a in model.F, ∫ g, G (g, a) ∂model.μ ∂model.μ := hswap
    _ = ∫ a in model.F, ⟪w a, bkBumpConv model χ v a⟫_ℂ ∂model.μ := by
        congr 1; ext a; exact hinner_eq a

/-- `model.rep (model.embed (bkBumpOp ρ model.μ χ v)) =ᵐ[model.μ] bkBumpConv model χ v`
for any continuous compactly supported kernel `χ`. -/
theorem bkBumpConv_rep_ae
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    {χ : BKSpinGroup → ℝ} (hχc : Continuous χ) (hχk : HasCompactSupport χ) (v : V) :
    model.rep (model.embed (bkBumpOp ρ model.μ χ v)) =ᵐ[model.μ] bkBumpConv model χ v := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ : SigmaFinite model.μ := spin_sigmaFinite model.μ
  let ν := model.μ.restrict model.F
  let _ : SigmaFinite ν := inferInstance
  let z := model.embed (bkBumpOp ρ model.μ χ v)
  let r := bkBumpConv model χ v
  have hr_cont : Continuous r := bkBumpConv_continuous model hχc hχk v
  have hF_ae : z =ᵐ[ν] r := by
    let S := MeasureTheory.spanningSets ν
    have hE (n : ℕ) : ∀ᵐ a ∂ν.restrict (S n), z a = r a := by
      have hSn_meas : MeasurableSet (S n) := measurableSet_spanningSets ν n
      have hSn_fin : ν (S n) < ⊤ := measure_spanningSets_lt_top ν n
      let d (a : BKSpinGroup) : ℂ := z a - r a
      let w₀ (a : BKSpinGroup) : ℂ := (S n).indicator (fun a => d a / (‖d a‖ : ℂ)) a
      have hw₀_meas : AEStronglyMeasurable w₀ ν := by
        have hd_meas : AEStronglyMeasurable d ν :=
          (Lp.aestronglyMeasurable z).sub hr_cont.aestronglyMeasurable
        exact (hd_meas.aemeasurable.div
          (Complex.continuous_ofReal.measurable.comp_aemeasurable
            hd_meas.norm.aemeasurable)).aestronglyMeasurable.indicator hSn_meas
      have hw₀_norm (a : BKSpinGroup) : ‖w₀ a‖ ≤ (S n).indicator (fun _ => (1 : ℝ)) a := by
        by_cases ha : a ∈ S n
        · rw [Set.indicator_of_mem ha]
          simp only [w₀, Set.indicator_of_mem ha]
          by_cases h0 : d a = 0
          · simp [h0]
          · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
              div_self (norm_ne_zero_iff.mpr h0)]
        · simp [w₀, ha]
      have hw₀_mem : MemLp w₀ 2 ν := by
        have h1 : MemLp ((S n).indicator (fun _ => (1 : ℝ))) 2 ν :=
          (memLp_indicator_const 2 hSn_meas.nullMeasurableSet (1 : ℝ) (Or.inr hSn_fin.ne))
        exact h1.mono' hw₀_meas (Eventually.of_forall hw₀_norm)
      let w : BKSpinQuotientL2 model.μ model.F := hw₀_mem.toLp w₀
      have hw_ae : w =ᵐ[ν] w₀ := hw₀_mem.coeFn_toLp
      obtain ⟨hr_int, hpair⟩ := bkBumpConv_pairing_eq model hχc hχk v w
      have hz_int : Integrable (fun a => ⟪w a, z a⟫_ℂ) ν := L2.integrable_inner (𝕜 := ℂ) w z
      have hsub_zero : (∫ a, ⟪w a, z a - r a⟫_ℂ ∂ν) = 0 := by
        have heq : (fun a => ⟪w a, z a - r a⟫_ℂ) = fun a => ⟪w a, z a⟫_ℂ - ⟪w a, r a⟫_ℂ := by
          ext a; exact inner_sub_right _ _ _
        rw [heq, integral_sub hz_int hr_int, ← L2.inner_def, hpair, sub_self]
      have hnorm_ae : (fun a => ⟪w a, z a - r a⟫_ℂ) =ᵐ[ν]
          (S n).indicator (fun a => (‖d a‖ : ℂ)) := by
        filter_upwards [hw_ae] with a ha
        rw [ha]
        by_cases hmem : a ∈ S n
        · simp only [w₀, Set.indicator_of_mem hmem, d]
          by_cases h0 : z a - r a = 0
          · simp [h0]
          · simp only [RCLike.inner_apply, map_div₀, Complex.conj_ofReal]
            have hmul : (z a - r a) * (starRingEnd ℂ) (z a - r a) = (‖z a - r a‖ : ℂ) ^ 2 :=
              Complex.mul_conj' (z a - r a)
            have hne : (‖z a - r a‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h0
            field_simp [hne]
            rw [hmul]
        · simp [w₀, hmem]
      have hint_ind : Integrable ((S n).indicator (fun a => (‖d a‖ : ℂ))) ν :=
        (hz_int.sub hr_int).congr (by
          filter_upwards [hnorm_ae] with a ha
          dsimp only [r] at ha
          simpa only [Pi.sub_apply, inner_sub_right] using ha)
      have hre_zero : (∫ a in S n, ‖d a‖ ∂ν) = 0 := by
        have h1 : (∫ a, (S n).indicator (fun a => (‖d a‖ : ℂ)) a ∂ν) = 0 := by
          rw [← integral_congr_ae hnorm_ae, hsub_zero]
        rw [integral_indicator hSn_meas] at h1
        have hre := congrArg Complex.re h1
        have h2 : IntegrableOn (fun a => (‖d a‖ : ℂ)) (S n) ν := by
          rwa [← integrable_indicator_iff hSn_meas]
        have hre2 := Complex.reCLM.integral_comp_comm h2
        change (∫ a in S n, (‖d a‖ : ℂ) ∂ν).re = 0 at hre
        change (∫ a in S n, ((‖d a‖ : ℂ)).re ∂ν) = (∫ a in S n, (‖d a‖ : ℂ) ∂ν).re at hre2
        simpa [hre] using hre2
      have hnorm_int : IntegrableOn (fun a => ‖d a‖) (S n) ν := by
        have h2 : IntegrableOn (fun a => (‖d a‖ : ℂ)) (S n) ν := by
          rwa [← integrable_indicator_iff hSn_meas]
        simpa using h2.re
      have hzero_ae := (integral_eq_zero_iff_of_nonneg_ae
        (Eventually.of_forall fun a => norm_nonneg (d a)) hnorm_int).mp hre_zero
      filter_upwards [hzero_ae] with a ha
      exact sub_eq_zero.mp (norm_eq_zero.mp ha)
    have hcov : (⋃ n : ℕ, S n) = Set.univ := iUnion_spanningSets ν
    have hall : ∀ᵐ a ∂ν.restrict (⋃ n : ℕ, S n), z a = r a :=
      (ae_restrict_iUnion_iff S (fun a => z a = r a)).mpr hE
    rw [hcov, Measure.restrict_univ] at hall
    exact hall
  exact bk_ae_eq_of_restrict_F model
    (model.rep_invariant (model.embed (bkBumpOp ρ model.μ χ v)))
    (bkBumpConv_left_invariant model χ v)
    ((model.rep_ae z).trans hF_ae)

/-- Matrix-coordinate smoothness of `bkBumpConv` for radial bump kernels vanishing
for squared Frobenius norm `≥ 3`. -/
theorem bkBumpConv_smooth_entries
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    {χ : BKSpinGroup → ℝ}
    (hχ : ∃ F : (Fin 2 → Fin 2 → ℂ) → ℝ, ContDiff ℝ ∞ F ∧
      (∀ g : BKSpinGroup, F (bkSpinEntries g) = χ g) ∧
      (∀ X : Fin 2 → Fin 2 → ℂ, 3 ≤ (∑ i : Fin 2, ∑ j : Fin 2, Complex.normSq (X i j)) → F X = 0))
    (v : V) (g₀ : BKSpinGroup) :
    ∃ (U : Set (Fin 2 → Fin 2 → ℂ)) (R : (Fin 2 → Fin 2 → ℂ) → ℂ),
      IsOpen U ∧ bkSpinEntries g₀ ∈ U ∧ ContDiffOn ℝ ∞ R U ∧
      ∀ a : BKSpinGroup, bkSpinEntries a ∈ U → R (bkSpinEntries a) = bkBumpConv model χ v a := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  let _ : model.μ.IsHaarMeasure := model.haar
  obtain ⟨F, hF, hFeq, hFsupp⟩ := hχ
  obtain ⟨U, K, hU_open, hg₀, hcl_comp, hK_comp, hUK⟩ := spinMat_support_compact g₀
  let μK := model.μ.restrict K
  let U_rep := model.rep (model.embed v)
  let R (X : SpinMat) : ℂ :=
    ∫ h in K, (F (spinMatMul (spinMatAdj X) (bkSpinEntries h)) : ℂ) *
      U_rep h ∂model.μ
  have hΦ_smooth : ContDiff ℝ ∞ (fun p : SpinMat × SpinMat =>
      (F (spinMatMul (spinMatAdj p.1) p.2) : ℂ)) := by
    let mulB : SpinMat →L[ℝ] SpinMat →L[ℝ] SpinMat :=
      LinearMap.mkContinuous₂
        { toFun := fun X =>
            { toFun := fun Y => spinMatMul X Y
              map_add' := fun Y₁ Y₂ => by
                ext a b; simp [spinMatMul, mul_add, Finset.sum_add_distrib]
              map_smul' := fun r Y => by
                ext a b
                simp only [spinMatMul, Pi.smul_apply, Complex.real_smul, Finset.mul_sum,
                  RingHom.id_apply]
                exact Finset.sum_congr rfl fun c _ => by ring }
          map_add' := fun X₁ X₂ => by
            apply LinearMap.ext; intro Y; ext a b
            simp [spinMatMul, add_mul, Finset.sum_add_distrib]
          map_smul' := fun r X => by
            apply LinearMap.ext; intro Y; ext a b
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, spinMatMul,
              Pi.smul_apply, Complex.real_smul, Finset.mul_sum, RingHom.id_apply]
            exact Finset.sum_congr rfl fun c _ => by ring }
        (2 : ℝ) (fun X Y => by
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro a
          rw [pi_norm_le_iff_of_nonneg (by positivity)]
          intro b
          change ‖∑ c : Fin 2, X a c * Y c b‖ ≤ 2 * ‖X‖ * ‖Y‖
          calc
            ‖∑ c : Fin 2, X a c * Y c b‖
              ≤ ∑ c : Fin 2, ‖X a c * Y c b‖ := norm_sum_le _ _
            _ ≤ ∑ _c : Fin 2, ‖X‖ * ‖Y‖ := Finset.sum_le_sum fun c _ => by
                rw [norm_mul]
                exact mul_le_mul ((norm_le_pi_norm (X a) c).trans (norm_le_pi_norm X a))
                  ((norm_le_pi_norm (Y c) b).trans (norm_le_pi_norm Y c))
                  (norm_nonneg _) (norm_nonneg _)
            _ = 2 * ‖X‖ * ‖Y‖ := by norm_num; ring)
    have hmul : ContDiff ℝ ∞ (fun p : SpinMat × SpinMat => spinMatMul (spinMatAdj p.1) p.2) :=
      mulB.isBoundedBilinearMap.contDiff.comp
        ((spinMatAdj_contDiff.comp contDiff_fst).prodMk contDiff_snd)
    exact Complex.ofRealCLM.contDiff.comp (hF.comp hmul)
  let Φ : SpinMat × SpinMat → ℂ :=
    fun p => (F (spinMatMul (spinMatAdj p.1) p.2) : ℂ)
  have hT : HasFTaylorSeriesUpToOn ∞ Φ (ftaylorSeries ℝ Φ) Set.univ :=
    hΦ_smooth.ftaylorSeries.hasFTaylorSeriesUpToOn Set.univ
  let q_ser (X : SpinMat) (h : BKSpinGroup) (i : ℕ) :
      ContinuousMultilinearMap ℝ (fun _ : Fin i => SpinMat) ℂ :=
    (ftaylorSeries ℝ Φ (X, bkSpinEntries h) i).compContinuousLinearMap
      (fun _ => ContinuousLinearMap.inl ℝ SpinMat SpinMat)
  let p_ser (X : SpinMat) (h : BKSpinGroup) : FormalMultilinearSeries ℝ SpinMat ℂ :=
    fun i => U_rep h • q_ser X h i
  have hq_cont (i : ℕ) : Continuous (fun z : SpinMat × BKSpinGroup => q_ser z.1 z.2 i) := by
    have h1 : Continuous (fun p : SpinMat × SpinMat => ftaylorSeries ℝ Φ p i) :=
      continuousOn_univ.mp (hT.cont i (by simp))
    have h2 : Continuous (fun z : SpinMat × BKSpinGroup =>
        ftaylorSeries ℝ Φ (z.1, bkSpinEntries z.2) i) :=
      h1.comp (continuous_fst.prodMk (bkSpinEntries_continuous.comp continuous_snd))
    exact (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin i => ContinuousLinearMap.inl ℝ SpinMat SpinMat)).continuous.comp h2
  have hC_exists (i : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
      ∀ X ∈ U, ∀ h ∈ K, ‖q_ser X h i‖ ≤ C := by
    obtain ⟨C, hC⟩ := (hcl_comp.prod hK_comp).exists_bound_of_continuousOn (hq_cont i).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun X hX h hh =>
      (hC (X, h) ⟨subset_closure hX, hh⟩).trans (le_max_left _ _)⟩
  choose C hC0 hC using hC_exists
  have hU_int_K : IntegrableOn U_rep K model.μ :=
    bkModelRep_integrableOn_compact model (model.embed v) hK_comp
  have hR_taylor : HasFTaylorSeriesUpToOn ∞ R (fun X i => ∫ h in K, p_ser X h i ∂model.μ) U := by
    have hR_eq : R = fun X => ∫ h, U_rep h * Φ (X, bkSpinEntries h) ∂μK := by
      ext X; dsimp only [R, μK, Φ]; congr 1; ext h; ring
    rw [hR_eq]
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (μ := μK)
      (bound := fun i h => C i * ‖U_rep h‖) hU_open ?_ ?_ ?_ ?_
    · intro X _ i _
      have hq_meas : AEStronglyMeasurable (fun h => q_ser X h i) μK :=
        ((hq_cont i).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      exact (bkModelRep_aestronglyMeasurable model (model.embed v)).restrict.smul hq_meas
    · filter_upwards [ae_restrict_mem hK_comp.measurableSet] with h hh X hX i _
      dsimp only [p_ser]
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC i X hX h hh) (norm_nonneg _)
    · intro i _
      exact hU_int_K.norm.const_mul (C i)
    · refine Eventually.of_forall fun h => ?_
      let g_aff : SpinMat →ᴬ[ℝ] SpinMat × SpinMat :=
        { toFun := fun X => (X, bkSpinEntries h)
          linear := LinearMap.inl ℝ SpinMat SpinMat
          map_vadd' := fun p w => by simp
          cont := continuous_id.prodMk continuous_const }
      have h1 := (hT.comp_continuousAffineMap g_aff).mono (Set.subset_univ U)
      let L_mul : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ (U_rep h)
      have h2 := h1.continuousLinearMap_comp L_mul
      refine h2.congr_series (fun X _ i _ => ?_)
      ext v
      simp [p_ser, q_ser, L_mul, g_aff]
  refine ⟨U, R, hU_open, hg₀, hR_taylor.contDiffOn, ?_⟩
  intro a ha
  rw [bkBumpConv_eq_left_shift]
  dsimp only [R]
  rw [← integral_indicator hK_comp.measurableSet]
  congr 1; ext h
  have hadj : spinMatMul (spinMatAdj (bkSpinEntries a)) (bkSpinEntries h) =
      bkSpinEntries (a⁻¹ * h) := by
    rw [spinMatAdj_eq_inv]; rfl
  by_cases hh : h ∈ K
  · rw [Set.indicator_of_mem hh, hadj, hFeq]
  · rw [Set.indicator_of_notMem hh]
    have hge : 3 ≤ spinMatFrobSq (spinMatMul (spinMatAdj (bkSpinEntries a)) (bkSpinEntries h)) := by
      by_contra hlt
      push Not at hlt
      exact hh (hUK (bkSpinEntries a) ha h hlt)
    have hz : χ (a⁻¹ * h) = 0 := by
      rw [← hFeq, ← hadj]
      exact hFsupp _ hge
    simp [hz]

private theorem bkBumpPsi_entries_vanish :
    ∃ F : SpinMat → ℝ, ContDiff ℝ ∞ F ∧
      (∀ g : BKSpinGroup, F (bkSpinEntries g) = bkBumpPsi g) ∧
      (∀ X : SpinMat, 3 ≤ spinMatFrobSq X → F X = 0) := by
  let F (X : SpinMat) : ℝ := bkBumpEta (spinMatFrobSq X - 2)
  have hns : ContDiff ℝ ∞ Complex.normSq := by
    have heq : Complex.normSq = fun z : ℂ => z.re * z.re + z.im * z.im :=
      funext Complex.normSq_apply
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hsum : ContDiff ℝ ∞ spinMatFrobSq := by
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => hns.comp ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).contDiff
  refine ⟨F, bkBumpEta_smooth.comp (hsum.sub contDiff_const), fun _ => rfl, fun X hX => ?_⟩
  apply bkBumpEta_eq_zero_of_abs_ge
  rw [abs_of_nonneg (by linarith)]
  linarith

private theorem bkBumpLapPsi_entries_vanish :
    ∃ F : SpinMat → ℝ, ContDiff ℝ ∞ F ∧
      (∀ g : BKSpinGroup, F (bkSpinEntries g) = bkBumpLapPsi g) ∧
      (∀ X : SpinMat, 3 ≤ spinMatFrobSq X → F X = 0) := by
  let F (X : SpinMat) : ℝ := bkBumpLapEta (spinMatFrobSq X - 2)
  have hns : ContDiff ℝ ∞ Complex.normSq := by
    have heq : Complex.normSq = fun z : ℂ => z.re * z.re + z.im * z.im :=
      funext Complex.normSq_apply
    rw [heq]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  have hsum : ContDiff ℝ ∞ spinMatFrobSq := by
    refine ContDiff.sum fun i _ => ContDiff.sum fun j _ => hns.comp ?_
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℂ) i)).contDiff
  refine ⟨F, bkBumpLapEta_smooth.comp (hsum.sub contDiff_const), fun _ => rfl, fun X hX => ?_⟩
  have habs : 1 ≤ |spinMatFrobSq X - 2| := by
    rw [abs_of_nonneg (by linarith)]; linarith
  simp [F, bkBumpLapEta, bkBumpEta_deriv_eq_zero_of_abs_ge habs,
    bkBumpEta_deriv2_eq_zero_of_abs_ge habs]

/-- Smooth `bkAppendixH3Subgroup q`-invariant scalar descent of `bkBumpSmooth ρ model.μ v`. -/
theorem bkBumpSmooth_scalar_descent
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ) (v : V) :
    ∃ f : BKH3Coordinates → ℂ,
      ContDiffOn ℝ ∞ f bkH3 ∧
      (∀ (γ : bkAppendixH3Subgroup q) z, z ∈ bkH3 → f (bkH3Act γ z) = f z) ∧
      (model.rep (model.embed (bkBumpSmooth ρ model.μ v)) =ᵐ[model.μ] fun a => f (spinFoot a)) ∧
      (∀ a : BKSpinGroup, f (spinFoot a) = bkBumpConv model bkBumpPsi v a) := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : model.μ.IsHaarMeasure := model.haar
  have hrep := bkBumpConv_rep_ae model bkBumpPsi_continuous bkBumpPsi_compact v
  have hr := bkBumpConv_smooth_entries model bkBumpPsi_entries_vanish v
  obtain ⟨f, hf, hinv, hfae⟩ := bk_rayleigh_scalar_of_smooth_frame q D φ ρ model
    (bkBumpSmooth ρ model.μ v) (bkBumpSmooth_fixed ρ model.μ v)
    (bkBumpConv model bkBumpPsi v) hrep hr
  have hfoot_cont : Continuous spinFoot := by
    have h1 : Continuous (fun g : BKSpinGroup => bkH3Act g (0, 1)) := by
      unfold bkH3Act
      have hden (g : BKSpinGroup) :
          ‖g 1 0 * (0 : ℂ) + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * (1 : ℝ) ^ 2 ≠ 0 :=
        (bkH3_denom_pos g (show ((0, 1) : BKH3Coordinates) ∈ bkH3 from by simp [bkH3])).ne'
      have h00 : Continuous (fun g : BKSpinGroup => g 0 0) :=
        (continuous_apply 0).comp ((continuous_apply 0).comp bkSpinEntries_continuous)
      have h01 : Continuous (fun g : BKSpinGroup => g 0 1) :=
        (continuous_apply 1).comp ((continuous_apply 0).comp bkSpinEntries_continuous)
      have h10 : Continuous (fun g : BKSpinGroup => g 1 0) :=
        (continuous_apply 0).comp ((continuous_apply 1).comp bkSpinEntries_continuous)
      have h11 : Continuous (fun g : BKSpinGroup => g 1 1) :=
        (continuous_apply 1).comp ((continuous_apply 1).comp bkSpinEntries_continuous)
      have hcden : Continuous (fun g : BKSpinGroup =>
          ‖g 1 0 * (0 : ℂ) + g 1 1‖ ^ 2 + ‖g 1 0‖ ^ 2 * (1 : ℝ) ^ 2) := by
        fun_prop
      refine Continuous.prodMk ?_ ?_
      · exact ((((h00.mul continuous_const).add h01).mul
          ((h10.mul continuous_const).add h11).star).add
          ((h00.mul h10.star).mul continuous_const)).div
          (Complex.continuous_ofReal.comp hcden) (fun g => by dsimp only; exact_mod_cast hden g)
      · exact continuous_const.div hcden hden
    exact h1
  have hfc : Continuous (fun a => f (spinFoot a)) :=
    hf.continuousOn.comp_continuous hfoot_cont spinFoot_mem
  have hrc : Continuous (bkBumpConv model bkBumpPsi v) :=
    bkBumpConv_continuous model bkBumpPsi_continuous bkBumpPsi_compact v
  have hall : ∀ a, f (spinFoot a) = bkBumpConv model bkBumpPsi v a :=
    congrFun (Measure.eq_of_ae_eq (hfae.symm.trans hrep) hfc hrc)
  exact ⟨f, hf, hinv, hfae, hall⟩

/-! ### Section 6: Cartan derivatives of `bkBumpConv` and scalar Laplacian descent -/

private theorem bkBumpConv_pcurve_hasDerivAt
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    {χ : BKSpinGroup → ℝ} (hχk : HasCompactSupport χ)
    (hχe : ∃ F : SpinMat → ℝ, ContDiff ℝ ∞ F ∧ ∀ g, F (bkSpinEntries g) = χ g)
    (v : V) (a : BKSpinGroup) (j : Fin 3) (t₀ : ℝ) :
    HasDerivAt (fun t => bkBumpConv model χ v (a * bkPCurve j t))
      (bkBumpConv model (bkLeftDeriv j χ) v (a * bkPCurve j t₀)) t₀ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : model.μ.IsHaarMeasure := model.haar
  have hχc : Continuous χ := by
    obtain ⟨F, hF, heq⟩ := hχe
    simpa [show χ = F ∘ bkSpinEntries from funext fun g => (heq g).symm] using
      hF.continuous.comp bkSpinEntries_continuous
  have hdχc : Continuous (bkLeftDeriv j χ) := bkLeftDeriv_continuous j hχe
  have hdχk : HasCompactSupport (bkLeftDeriv j χ) := bkLeftDeriv_hasCompactSupport j hχk
  obtain ⟨M, hM0, hM⟩ := spin_continuous_compact_bdd hdχc hdχk
  let U_rep := model.rep (model.embed v)
  let K_t : Set BKSpinGroup := bkPCurve j '' Metric.closedBall t₀ 1
  have hK_t : IsCompact K_t := (isCompact_closedBall t₀ 1).image (bkPCurve_continuous j)
  let K_h : Set BKSpinGroup :=
    (fun p : BKSpinGroup × BKSpinGroup => a * (p.1 * p.2)) '' (K_t ×ˢ tsupport χ)
  have hK_h : IsCompact K_h :=
    (hK_t.prod hχk).image (continuous_const.mul (continuous_fst.mul continuous_snd))
  have hbound_int : Integrable (K_h.indicator (fun h => M * ‖U_rep h‖)) model.μ := by
    rw [integrable_indicator_iff hK_h.measurableSet]
    exact (bkModelRep_integrableOn_compact model (model.embed v) hK_h).norm.const_mul M
  have hmul_inv (t : ℝ) (h : BKSpinGroup) :
      (a * bkPCurve j t)⁻¹ * h = bkPCurve j (-t) * (a⁻¹ * h) := by
    rw [mul_inv_rev, ← bkPCurve_neg, mul_assoc]
  have hfn : (fun t => bkBumpConv model χ v (a * bkPCurve j t)) =
      fun t => ∫ h, (χ (bkPCurve j (-t) * (a⁻¹ * h)) : ℂ) * U_rep h ∂model.μ := by
    ext t; dsimp only [U_rep]; rw [bkBumpConv_eq_left_shift]; simp_rw [hmul_inv]
  rw [hfn, bkBumpConv_eq_left_shift]
  simp_rw [hmul_inv]
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := model.μ)
    (F := fun t h => (χ (bkPCurve j (-t) * (a⁻¹ * h)) : ℂ) * U_rep h)
    (F' := fun t h => (bkLeftDeriv j χ (bkPCurve j (-t) * (a⁻¹ * h)) : ℂ) * U_rep h)
    (bound := K_h.indicator (fun h => M * ‖U_rep h‖))
    (Metric.ball_mem_nhds t₀ zero_lt_one)
    (Eventually.of_forall fun t =>
      (Complex.continuous_ofReal.comp
        (hχc.comp (continuous_const.mul (continuous_const.mul continuous_id)))).aestronglyMeasurable.mul
        (bkModelRep_aestronglyMeasurable model (model.embed v)))
    (by
      obtain ⟨M₀, hM₀0, hM₀⟩ := spin_continuous_compact_bdd hχc hχk
      have hdom0 : Integrable (K_h.indicator (fun h => M₀ * ‖U_rep h‖)) model.μ := by
        rw [integrable_indicator_iff hK_h.measurableSet]
        exact (bkModelRep_integrableOn_compact model (model.embed v) hK_h).norm.const_mul M₀
      refine hdom0.mono' ?_ (Eventually.of_forall fun h => ?_)
      · exact (Complex.continuous_ofReal.comp
          (hχc.comp (continuous_const.mul (continuous_const.mul continuous_id)))).aestronglyMeasurable.mul
          (bkModelRep_aestronglyMeasurable model (model.embed v))
      · by_cases h0 : χ (bkPCurve j (-t₀) * (a⁻¹ * h)) = 0
        · simp only [h0, Complex.ofReal_zero, zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM₀0 (norm_nonneg _)) h
        · have hmem_K : h ∈ K_h :=
            ⟨(bkPCurve j t₀, bkPCurve j (-t₀) * (a⁻¹ * h)),
              ⟨⟨t₀, Metric.mem_closedBall_self zero_le_one, rfl⟩, subset_tsupport χ h0⟩, by
              dsimp only
              rw [← mul_assoc (bkPCurve j t₀), ← bkPCurve_add, add_neg_cancel, bkPCurve_zero,
                one_mul, mul_inv_cancel_left]⟩
          rw [Set.indicator_of_mem hmem_K, norm_mul, Complex.norm_real]
          exact mul_le_mul_of_nonneg_right (hM₀ _) (norm_nonneg _))
    ((Complex.continuous_ofReal.comp
      (hdχc.comp (continuous_const.mul (continuous_const.mul continuous_id)))).aestronglyMeasurable.mul
      (bkModelRep_aestronglyMeasurable model (model.embed v)))
    (Eventually.of_forall fun h t ht => by
      by_cases h0 : bkLeftDeriv j χ (bkPCurve j (-t) * (a⁻¹ * h)) = 0
      · simp only [h0, Complex.ofReal_zero, zero_mul, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM0 (norm_nonneg _)) h
      · have hmem_ts : bkPCurve j (-t) * (a⁻¹ * h) ∈ tsupport χ :=
          bkLeftDeriv_tsupport_subset j χ (subset_tsupport _ h0)
        have hmem_K : h ∈ K_h :=
          ⟨(bkPCurve j t, bkPCurve j (-t) * (a⁻¹ * h)),
            ⟨⟨t, Metric.ball_subset_closedBall ht, rfl⟩, hmem_ts⟩, by
            dsimp only
            rw [← mul_assoc (bkPCurve j t), ← bkPCurve_add, add_neg_cancel, bkPCurve_zero, one_mul,
              mul_inv_cancel_left]⟩
        rw [Set.indicator_of_mem hmem_K, norm_mul, Complex.norm_real]
        exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _) )
    hbound_int
    (Eventually.of_forall fun h t _ => by
      have hd := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
        (bkLeftDeriv_hasDerivAt j hχe (a⁻¹ * h) t)
      simpa using hd.mul_const (U_rep h))
  exact hres.2

/-- Componentwise scalar Laplacian descent of `bkBumpLapSmooth ρ model.μ v`. -/
theorem bkBumpLapSmooth_eq_component_laplace
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ) (v : V)
    (f : BKH3Coordinates → ℂ) (hf : ContDiffOn ℝ ∞ f bkH3)
    (hfeq : ∀ a : BKSpinGroup, f (spinFoot a) = bkBumpConv model bkBumpPsi v a)
    (b : Bool) (a : BKSpinGroup) :
    bkRayleighComponent b (bkBumpConv model bkBumpLapPsi v a) =
      bkH3Laplace (bkRayleighComponent b ∘ f) (spinFoot a) := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : model.μ.IsHaarMeasure := model.haar
  have hfb : ContDiffOn ℝ ∞ (bkRayleighComponent b ∘ f) bkH3 :=
    (bkRayleighComponent b).contDiff.comp_contDiffOn hf
  have hlap := bk_pcurve_laplace hfb a
  have h1 (j : Fin 3) (t : ℝ) :
      deriv (fun τ => (bkRayleighComponent b ∘ f) (spinFoot (a * bkPCurve j (t + τ)))) 0 =
        bkRayleighComponent b (bkBumpConv model (bkLeftDeriv j bkBumpPsi) v (a * bkPCurve j t)) := by
    have hfn : (fun τ => (bkRayleighComponent b ∘ f) (spinFoot (a * bkPCurve j (t + τ)))) =
        fun τ => bkRayleighComponent b (bkBumpConv model bkBumpPsi v ((a * bkPCurve j t) * bkPCurve j τ)) := by
      ext τ
      rw [Function.comp_apply, hfeq, bkPCurve_add, mul_assoc]
    rw [hfn]
    have hd := (bkRayleighComponent b).hasFDerivAt.comp_hasDerivAt 0
      (bkBumpConv_pcurve_hasDerivAt model bkBumpPsi_compact bkBumpPsi_entries v (a * bkPCurve j t) j 0)
    simpa only [Function.comp_def, bkPCurve_zero, mul_one] using hd.deriv
  have h2 (j : Fin 3) :
      deriv (fun t => deriv (fun τ => (bkRayleighComponent b ∘ f) (spinFoot (a * bkPCurve j (t + τ)))) 0) 0 =
        bkRayleighComponent b (bkBumpConv model (bkLeftDeriv j (bkLeftDeriv j bkBumpPsi)) v a) := by
    simp_rw [h1]
    have hd := (bkRayleighComponent b).hasFDerivAt.comp_hasDerivAt 0
      (bkBumpConv_pcurve_hasDerivAt model (bkLeftDeriv_hasCompactSupport j bkBumpPsi_compact)
        (bkLeftDeriv_entries j bkBumpPsi bkBumpPsi_entries) v a j 0)
    simpa only [Function.comp_def, bkPCurve_zero, mul_one] using hd.deriv
  simp_rw [h2] at hlap
  have hsum_conv :
      (∑ j : Fin 3, bkBumpConv model (bkLeftDeriv j (bkLeftDeriv j bkBumpPsi)) v a) =
        -bkBumpConv model bkBumpLapPsi v a := by
    have hint_j (j : Fin 3) :
        Integrable (fun g => (bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) g : ℂ) *
          model.rep (model.embed v) (a * g)) model.μ := by
      let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
      have hd2c := bkLeftDeriv_continuous j (bkLeftDeriv_entries j bkBumpPsi bkBumpPsi_entries)
      have hd2k := bkLeftDeriv_hasCompactSupport j (bkLeftDeriv_hasCompactSupport j bkBumpPsi_compact)
      obtain ⟨M, hM0, hM⟩ := spin_continuous_compact_bdd hd2c hd2k
      let K := (fun g => a * g) '' tsupport (bkLeftDeriv j (bkLeftDeriv j bkBumpPsi))
      have hK : IsCompact K := hd2k.image (continuous_const.mul continuous_id)
      have hshift : Integrable (fun h => (bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (a⁻¹ * h) : ℂ) *
          model.rep (model.embed v) h) model.μ := by
        have hdom : Integrable (K.indicator (fun h => M * ‖model.rep (model.embed v) h‖)) model.μ := by
          rw [integrable_indicator_iff hK.measurableSet]
          exact (bkModelRep_integrableOn_compact model (model.embed v) hK).norm.const_mul M
        refine hdom.mono' ?_ (Eventually.of_forall fun h => ?_)
        · exact (Complex.continuous_ofReal.comp
            (hd2c.comp (continuous_const.mul continuous_id))).aestronglyMeasurable.mul
            (bkModelRep_aestronglyMeasurable model (model.embed v))
        · by_cases h0 : bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) (a⁻¹ * h) = 0
          · simp only [h0, Complex.ofReal_zero, zero_mul, norm_zero]
            exact Set.indicator_nonneg (fun _ _ => mul_nonneg hM0 (norm_nonneg _)) h
          · have hmem : h ∈ K := ⟨a⁻¹ * h, subset_tsupport _ h0, by simp [← mul_assoc]⟩
            rw [Set.indicator_of_mem hmem, norm_mul, Complex.norm_real]
            exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      have hmp := measurePreserving_mul_left model.μ a
      simpa [Function.comp_def, ← mul_assoc] using
        (hmp.integrable_comp_emb (Homeomorph.mulLeft a).measurableEmbedding).mpr hshift
    unfold bkBumpConv
    rw [← integral_finsetSum Finset.univ (fun j _ => hint_j j), ← integral_neg]
    congr 1; ext g
    rw [← Finset.sum_mul]
    have hsum := bk_left_deriv_second_sum bkBumpPsiH3_smooth bkBumpPsi_eq_foot bkBumpPsi_inv g
    rw [← bkBumpLapPsi_eq_laplace g⁻¹, bkBumpLapPsi_inv] at hsum
    have hcast : (∑ j : Fin 3, (bkLeftDeriv j (bkLeftDeriv j bkBumpPsi) g : ℂ)) =
        -(bkBumpLapPsi g : ℂ) := by
      exact_mod_cast hsum
    rw [hcast, neg_mul]
  rw [← map_sum, hsum_conv, map_neg] at hlap
  linarith

/-! ### Section 7: Bump test kernel `bkBumpEnergyKernel`, energy identity, and Rayleigh witness -/

/-- The compactly supported bi-`K`-invariant test kernel
`Φ_μ(Q)(u) = ∫ h, (bkBumpLapPsi (h * u) - Q * bkBumpPsi (h * u)) * bkBumpPsi h ∂μ`. -/
def bkBumpEnergyKernel (μ : Measure BKSpinGroup) (Q : ℝ) (u : BKSpinGroup) : ℝ :=
  ∫ h, (bkBumpLapPsi (h * u) - Q * bkBumpPsi (h * u)) * bkBumpPsi h ∂μ

theorem bkBumpEnergyKernel_compactSupport (μ : Measure BKSpinGroup) (Q : ℝ) :
    ∃ K : Set BKSpinGroup, IsCompact K ∧ ∀ u ∉ K, bkBumpEnergyKernel μ Q u = 0 := by
  let K₃ : Set BKSpinGroup := {g | bisectorFrobeniusSq g ≤ 3}
  let K : Set BKSpinGroup := (fun p : BKSpinGroup × BKSpinGroup => p.1⁻¹ * p.2) '' (K₃ ×ˢ K₃)
  have hK : IsCompact K :=
    ((isCompact_spin_radial_le 3).prod (isCompact_spin_radial_le 3)).image
      ((continuous_fst.inv).mul continuous_snd)
  refine ⟨K, hK, fun u hu => ?_⟩
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun h => ?_
  by_cases h1 : bkBumpPsi h = 0
  · simp [h1]
  · have hmem1 : h ∈ K₃ := bkBumpPsi_support_ball h1
    have h2 : bkBumpLapPsi (h * u) = 0 := by
      by_contra hne
      exact hu ⟨(h, h * u), ⟨hmem1, bkBumpLapPsi_support_ball hne⟩, by simp [← mul_assoc]⟩
    have h3 : bkBumpPsi (h * u) = 0 := by
      by_contra hne
      exact hu ⟨(h, h * u), ⟨hmem1, bkBumpPsi_support_ball hne⟩, by simp [← mul_assoc]⟩
    simp [h2, h3]

theorem bkBumpEnergyKernel_continuous (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (Q : ℝ) :
    Continuous (bkBumpEnergyKernel μ Q) := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  obtain ⟨M₁, hM₁0, hM₁⟩ := spin_continuous_compact_bdd bkBumpLapPsi_continuous bkBumpLapPsi_compact
  obtain ⟨M₂, hM₂0, hM₂⟩ := spin_continuous_compact_bdd bkBumpPsi_continuous bkBumpPsi_compact
  let M := M₁ + |Q| * M₂
  refine continuous_of_dominated (bound := fun h => M * ‖bkBumpPsi h‖) ?_ ?_ ?_ ?_
  · intro u
    exact (((bkBumpLapPsi_continuous.comp (continuous_id.mul continuous_const)).sub
      (continuous_const.mul (bkBumpPsi_continuous.comp (continuous_id.mul continuous_const)))).mul
      bkBumpPsi_continuous).aestronglyMeasurable
  · intro u
    refine Eventually.of_forall fun h => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    calc
      ‖bkBumpLapPsi (h * u) - Q * bkBumpPsi (h * u)‖
        ≤ ‖bkBumpLapPsi (h * u)‖ + ‖Q * bkBumpPsi (h * u)‖ := norm_sub_le _ _
      _ ≤ M₁ + |Q| * M₂ := add_le_add (hM₁ _) (by
          rw [norm_mul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hM₂ _) (abs_nonneg _))
  · exact (bkBumpPsi_continuous.norm.integrable_of_hasCompactSupport bkBumpPsi_compact.norm).const_mul M
  · refine Eventually.of_forall fun h => ?_
    exact ((bkBumpLapPsi_continuous.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul (bkBumpPsi_continuous.comp (continuous_const.mul continuous_id)))).mul
      continuous_const

theorem bkBumpEnergyKernel_integrable (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] (Q : ℝ) :
    Integrable (fun u => (bkBumpEnergyKernel μ Q u : ℂ)) μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  obtain ⟨K, hK, hsupp⟩ := bkBumpEnergyKernel_compactSupport μ Q
  have hcs : HasCompactSupport (fun u => (bkBumpEnergyKernel μ Q u : ℂ)) :=
    HasCompactSupport.of_support_subset_isCompact hK fun u hu => by
      by_contra hnot; exact hu (by simp [hsupp u hnot])
  exact (Complex.continuous_ofReal.comp (bkBumpEnergyKernel_continuous μ Q)).integrable_of_hasCompactSupport hcs

private theorem bkSphericalCoefficient_norm_le_one {s : ℝ} (hs : 1 < s) (hs₂ : s ≤ 2)
    (g : BKSpinGroup) : ‖bkSphericalCoefficient s g‖ ≤ 1 := by
  unfold bkSphericalCoefficient
  dsimp only
  set z := bkFrobenius g ^ 2 / 2
  set t := Real.log (z + Real.sqrt (z ^ 2 - 1))
  split_ifs with ht
  · simp
  · have hge2 : 2 ≤ bkFrobenius g ^ 2 := by
      have hsq : bkFrobenius g ^ 2 = bisectorFrobeniusSq g := by
        unfold bkFrobenius bisectorFrobeniusSq
        have hnn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2, ‖g i j‖ ^ 2 :=
          Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
        rw [Real.sq_sqrt hnn]
        simp only [Complex.sq_norm]
      rw [hsq, spin_origin_height]
      exact h3Height_ge_two (bkH3Act_mem g (show (0 : ℝ) < 1 from zero_lt_one))
    have hz1 : 1 ≤ z := by dsimp [z]; linarith
    have ht0 : 0 ≤ t := Real.log_nonneg (by linarith [Real.sqrt_nonneg (z ^ 2 - 1)])
    have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    let a := s - 1
    have ha0 : 0 < a := by dsimp [a]; linarith
    have ha1 : a ≤ 1 := by dsimp [a]; linarith
    have hsinh_pos : 0 < Real.sinh t := Real.sinh_pos_iff.mpr htpos
    have hnum_nn : 0 ≤ Real.sinh (a * t) := Real.sinh_nonneg_iff.mpr (mul_nonneg ha0.le ht0)
    have hmono : MonotoneOn (fun x => a * Real.sinh x - Real.sinh (a * x)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact ((Real.continuous_sinh.const_mul a).sub
          (Real.continuous_sinh.comp (continuous_const.mul continuous_id))).continuousOn
      · intro x _
        exact (((Real.hasDerivAt_sinh x).const_mul a).sub
          ((Real.hasDerivAt_sinh (a * x)).comp x ((hasDerivAt_id x).const_mul a))).differentiableAt.differentiableWithinAt
      · intro x hx
        have hx0 : 0 ≤ x := by simp at hx; exact hx.le
        have hd : HasDerivAt (fun y => a * Real.sinh y - Real.sinh (a * y))
            (a * (Real.cosh x - Real.cosh (a * x))) x := by
          have h1 := ((Real.hasDerivAt_sinh x).const_mul a).sub
            ((Real.hasDerivAt_sinh (a * x)).comp x ((hasDerivAt_id x).const_mul a))
          have h2 : a * Real.cosh x - Real.cosh (a * x) * (a * 1) =
              a * (Real.cosh x - Real.cosh (a * x)) := by ring
          rw [h2] at h1
          exact h1
        rw [hd.deriv]
        refine mul_nonneg ha0.le (sub_nonneg.mpr ?_)
        have hax : a * x ≤ x := by nlinarith
        have hcosh_mono : MonotoneOn Real.cosh (Set.Ici 0) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
            (fun y _ => (Real.hasDerivAt_cosh y).differentiableAt.differentiableWithinAt)
            (fun y hy => by
              rw [Real.deriv_cosh]; exact Real.sinh_nonneg_iff.mpr (by simp at hy; exact hy.le))
        exact hcosh_mono (mul_nonneg ha0.le hx0) hx0 hax
    have hle : Real.sinh (a * t) ≤ a * Real.sinh t := by
      have h0 : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
      have h := hmono h0 ht0 ht0
      simp only [Real.sinh_zero, mul_zero, sub_self] at h
      linarith
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hnum_nn (mul_pos ha0 hsinh_pos).le),
      div_le_one (mul_pos ha0 hsinh_pos)]
    exact hle

theorem bkBumpEnergyKernel_mul_spherical_integrable
    (μ : Measure BKSpinGroup) [μ.IsHaarMeasure] {s : ℝ} (hs : 1 < s) (hs₂ : s ≤ 2) (Q : ℝ) :
    Integrable (fun u => (bkBumpEnergyKernel μ Q u : ℂ) * bkSphericalCoefficient s u) μ := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  have hmeas : Measurable (bkSphericalCoefficient s) := by
    unfold bkSphericalCoefficient
    have hfrob : Measurable bkFrobenius := by
      unfold bkFrobenius
      have hsum : Continuous (fun g : BKSpinGroup => ∑ i : Fin 2, ∑ j : Fin 2, ‖g i j‖ ^ 2) := by
        have heq : (fun g : BKSpinGroup => ∑ i : Fin 2, ∑ j : Fin 2, ‖g i j‖ ^ 2) =
            fun g => ‖g 0 0‖ ^ 2 + ‖g 0 1‖ ^ 2 + (‖g 1 0‖ ^ 2 + ‖g 1 1‖ ^ 2) := by
          ext g; simp [Fin.sum_univ_two]
        rw [heq]
        have h (i j : Fin 2) : Continuous (fun g : BKSpinGroup => ‖g i j‖ ^ 2) :=
          (((continuous_apply j).comp ((continuous_apply i).comp bkSpinEntries_continuous)).norm).pow 2
        exact ((h 0 0).add (h 0 1)).add ((h 1 0).add (h 1 1))
      exact (Real.continuous_sqrt.comp hsum).measurable
    have hz : Measurable (fun g : BKSpinGroup => bkFrobenius g ^ 2 / 2) :=
      (hfrob.pow_const 2).div_const 2
    have ht : Measurable (fun g : BKSpinGroup =>
        Real.log (bkFrobenius g ^ 2 / 2 + Real.sqrt ((bkFrobenius g ^ 2 / 2) ^ 2 - 1))) :=
      Real.measurable_log.comp (hz.add (Real.continuous_sqrt.measurable.comp ((hz.pow_const 2).sub_const 1)))
    refine Measurable.ite (measurableSet_eq_fun ht measurable_const) measurable_const ?_
    exact Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sinh.measurable.comp (ht.const_mul (s - 1))).div
        ((Real.continuous_sinh.measurable.comp ht).const_mul (s - 1)))
  have hi := bkBumpEnergyKernel_integrable μ Q
  refine hi.norm.mono' (hi.aestronglyMeasurable.mul hmeas.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun u => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (bkSphericalCoefficient_norm_le_one hs hs₂ u)

/-- Exact representation-side evaluation of `bkBumpEnergyKernel`. -/
theorem bkBumpEnergyKernel_matrix_coeff {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]
    (Q : ℝ) (v : V) :
    ∫ u, (bkBumpEnergyKernel μ Q u : ℂ) * ⟪ρ.operator u v, v⟫_ℂ ∂μ =
      ((∑ j : Fin 3, ‖bkBumpOp ρ μ (bkLeftDeriv j bkBumpPsi) v‖ ^ 2 : ℝ) : ℂ) -
        (Q : ℂ) * ((‖bkBumpSmooth ρ μ v‖ ^ 2 : ℝ) : ℂ) := by
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : LocallyCompactSpace BKSpinGroup := spin_locallyCompact
  let _ : SecondCountableTopology BKSpinGroup := spin_secondCountable
  have h1 := bkBumpOp_inner_eq ρ μ bkBumpLapPsi bkBumpPsi
    bkBumpLapPsi_continuous bkBumpLapPsi_compact bkBumpPsi_continuous bkBumpPsi_compact v
  have h2 := bkBumpOp_inner_eq ρ μ bkBumpPsi bkBumpPsi
    bkBumpPsi_continuous bkBumpPsi_compact bkBumpPsi_continuous bkBumpPsi_compact v
  have hnorm : ⟪bkBumpSmooth ρ μ v, bkBumpSmooth ρ μ v⟫_ℂ = ((‖bkBumpSmooth ρ μ v‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_pow]; exact inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _
  rw [← bkBumpLapSmooth_inner_eq_sum_leftDeriv_sq ρ μ v, ← hnorm]
  change _ = ⟪bkBumpOp ρ μ bkBumpLapPsi v, bkBumpOp ρ μ bkBumpPsi v⟫_ℂ -
    (Q : ℂ) * ⟪bkBumpOp ρ μ bkBumpPsi v, bkBumpOp ρ μ bkBumpPsi v⟫_ℂ
  rw [h1, h2]
  have hint_conv (χ : BKSpinGroup → ℝ) (hχc : Continuous χ) (hχk : HasCompactSupport χ) :
      Integrable (fun u => ((∫ h, χ (h * u) * bkBumpPsi h ∂μ : ℝ) : ℂ) * ⟪ρ.operator u v, v⟫_ℂ) μ := by
    obtain ⟨M, _, hM⟩ := spin_continuous_compact_bdd hχc hχk
    have hc : Continuous (fun u => ∫ h, χ (h * u) * bkBumpPsi h ∂μ) := by
      refine continuous_of_dominated (bound := fun h => M * ‖bkBumpPsi h‖) ?_ ?_ ?_ ?_
      · intro u
        exact ((hχc.comp (continuous_id.mul continuous_const)).mul bkBumpPsi_continuous).aestronglyMeasurable
      · intro u
        refine Eventually.of_forall fun h => ?_
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
      · exact (bkBumpPsi_continuous.norm.integrable_of_hasCompactSupport bkBumpPsi_compact.norm).const_mul M
      · refine Eventually.of_forall fun h => ?_
        exact (hχc.comp (continuous_const.mul continuous_id)).mul continuous_const
    let K := (fun p : BKSpinGroup × BKSpinGroup => p.1⁻¹ * p.2) '' (tsupport bkBumpPsi ×ˢ tsupport χ)
    have hK : IsCompact K := (bkBumpPsi_compact.prod hχk).image ((continuous_fst.inv).mul continuous_snd)
    have hcs : HasCompactSupport (fun u => ((∫ h, χ (h * u) * bkBumpPsi h ∂μ : ℝ) : ℂ) * ⟪ρ.operator u v, v⟫_ℂ) := by
      refine HasCompactSupport.of_support_subset_isCompact hK fun u hu => ?_
      by_contra hnot
      apply hu
      have hz : (∫ h, χ (h * u) * bkBumpPsi h ∂μ) = 0 := by
        apply integral_eq_zero_of_ae
        refine Eventually.of_forall fun h => ?_
        by_cases hh : bkBumpPsi h = 0
        · simp [hh]
        · by_cases hχ0 : χ (h * u) = 0
          · simp [hχ0]
          · exact False.elim (hnot ⟨(h, h * u), ⟨subset_tsupport _ hh, subset_tsupport _ hχ0⟩,
              by simp [← mul_assoc]⟩)
      simp [hz]
    exact ((Complex.continuous_ofReal.comp hc).mul
      ((ρ.strong_continuous v).inner continuous_const)).integrable_of_hasCompactSupport hcs
  have hi1 := hint_conv bkBumpLapPsi bkBumpLapPsi_continuous bkBumpLapPsi_compact
  have hi2 := hint_conv bkBumpPsi bkBumpPsi_continuous bkBumpPsi_compact
  rw [← integral_const_mul, ← integral_sub hi1 (hi2.const_mul (Q : ℂ))]
  congr 1; ext u
  have hinner_int1 : Integrable (fun h => bkBumpLapPsi (h * u) * bkBumpPsi h) μ :=
    ((bkBumpLapPsi_continuous.comp (continuous_id.mul continuous_const)).mul
      bkBumpPsi_continuous).integrable_of_hasCompactSupport bkBumpPsi_compact.mul_left
  have hinner_int2 : Integrable (fun h => (Q * bkBumpPsi (h * u)) * bkBumpPsi h) μ :=
    ((continuous_const.mul (bkBumpPsi_continuous.comp (continuous_id.mul continuous_const))).mul
      bkBumpPsi_continuous).integrable_of_hasCompactSupport bkBumpPsi_compact.mul_left
  have hkernel : bkBumpEnergyKernel μ Q u =
      (∫ h, bkBumpLapPsi (h * u) * bkBumpPsi h ∂μ) -
        Q * (∫ h, bkBumpPsi (h * u) * bkBumpPsi h ∂μ) := by
    unfold bkBumpEnergyKernel
    have hsplit : (fun h => (bkBumpLapPsi (h * u) - Q * bkBumpPsi (h * u)) * bkBumpPsi h) =
        fun h => bkBumpLapPsi (h * u) * bkBumpPsi h - (Q * bkBumpPsi (h * u)) * bkBumpPsi h := by
      ext h; ring
    rw [hsplit, integral_sub hinner_int1 hinner_int2]
    congr 1
    have hmul : (fun h => (Q * bkBumpPsi (h * u)) * bkBumpPsi h) =
        fun h => Q * (bkBumpPsi (h * u) * bkBumpPsi h) := by ext h; ring
    rw [hmul, integral_const_mul]
  rw [hkernel]
  push_cast
  ring

/-- Exact scalar energy identity for the bump-smoothed vector `bkBumpSmooth ρ model.μ v`
and its scalar descent `f`. -/
theorem bkBumpSmooth_energy_identity
    {q : ℕ} {D : Set BKH3Coordinates} {φ : BKH3Coordinates → ℝ}
    (hφ : ContinuousOn φ bkH3)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    {ρ : BKUnitaryAction V} (model : BKQuotientGroundComplement q D φ ρ)
    (c : ℝ≥0∞) (hc : 0 < c) (hct : c < ⊤)
    (hm : (model.μ.restrict model.F).map spinFoot =
      c • (volume.restrict D).withDensity (fun z => ENNReal.ofReal (1 / z.2 ^ 3)))
    (Q : ℝ) (v : V) (f : BKH3Coordinates → ℂ) (hf : ContDiffOn ℝ ∞ f bkH3)
    (hrep : model.rep (model.embed (bkBumpSmooth ρ model.μ v)) =ᵐ[model.μ] fun a => f (spinFoot a))
    (hfeq : ∀ a : BKSpinGroup, f (spinFoot a) = bkBumpConv model bkBumpPsi v a) :
    IntegrableOn (fun z => Complex.normSq (f z) / z.2 ^ 3) D ∧
    IntegrableOn (bkH3ComplexEnergyDensity f) D ∧
    IntegrableOn (fun z => f z * (φ z : ℂ) / (↑(z.2 ^ 3) : ℂ)) D ∧
    (∫ z in D, f z * (φ z : ℂ) / (↑(z.2 ^ 3) : ℂ)) = 0 ∧
    (∫ u, (bkBumpEnergyKernel model.μ Q u : ℂ) * ⟪ρ.operator u v, v⟫_ℂ ∂model.μ).re =
      c.toReal * ((∫ z in D, bkH3ComplexEnergyDensity f z) -
        Q * ∫ z in D, Complex.normSq (f z) / z.2 ^ 3) := by
  let _ : model.μ.IsHaarMeasure := model.haar
  obtain ⟨hNI, hN, hOI, hO⟩ := bk_rayleigh_model_scalar_data q D φ hφ ρ model c hc hct hm
    (bkBumpSmooth ρ model.μ v) f hf.continuousOn (ae_restrict_of_ae hrep)
  let wj (j : Fin 3) : V := bkBumpOp ρ model.μ (bkLeftDeriv j bkBumpPsi) v
  let e (a : BKSpinGroup) : ℝ :=
    ∑ j : Fin 3, Complex.normSq (model.rep (model.embed (wj j)) a)
  have hj_ae (j : Fin 3) :
      model.rep (model.embed (wj j)) =ᵐ[model.μ.restrict model.F]
        fun a => deriv (fun t => f (spinFoot (a * bkPCurve j t))) 0 := by
    have hconv_ae := bkBumpConv_rep_ae model
      (bkLeftDeriv_continuous j bkBumpPsi_entries)
      (bkLeftDeriv_hasCompactSupport j bkBumpPsi_compact) v
    refine EventuallyEq.trans (ae_restrict_of_ae hconv_ae) (Eventually.of_forall fun a => ?_)
    have hd := bkBumpConv_pcurve_hasDerivAt model bkBumpPsi_compact bkBumpPsi_entries v a j 0
    have hfn : (fun t => f (spinFoot (a * bkPCurve j t))) =
        fun t => bkBumpConv model bkBumpPsi v (a * bkPCurve j t) := funext fun t => hfeq _
    dsimp only
    rw [hfn, hd.deriv, bkPCurve_zero, mul_one]
  have he_ae : e =ᵐ[model.μ.restrict model.F]
      fun a => (spinFoot a).2 ^ 3 * bkH3ComplexEnergyDensity f (spinFoot a) := by
    filter_upwards [hj_ae 0, hj_ae 1, hj_ae 2] with a h0 h1 h2
    dsimp only [e]
    rw [← bk_pcurve_complex_energy hf a]
    simp only [Fin.sum_univ_three, h0, h1, h2]
  have hj_int (j : Fin 3) :
      Integrable (fun a => Complex.normSq (model.rep (model.embed (wj j)) a))
        (model.μ.restrict model.F) ∧
      (∫ a in model.F, Complex.normSq (model.rep (model.embed (wj j)) a) ∂model.μ) =
        ‖wj j‖ ^ 2 := by
    let u := model.embed (wj j)
    have hae : (fun a => Complex.normSq (model.rep u a)) =ᵐ[model.μ.restrict model.F]
        fun a => (⟪u a, u a⟫_ℂ).re := by
      filter_upwards [model.rep_ae u] with a ha
      rw [ha, RCLike.inner_apply, Complex.mul_conj, Complex.ofReal_re]
    have hi := (L2.integrable_inner (𝕜 := ℂ) u u).re.congr hae.symm
    refine ⟨hi, ?_⟩
    rw [integral_congr_ae hae]
    have hre := Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) u u)
    change (∫ a in model.F, (⟪u a, u a⟫_ℂ).re ∂model.μ) =
      (∫ a in model.F, ⟪u a, u a⟫_ℂ ∂model.μ).re at hre
    rw [hre, ← L2.inner_def, inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    change ((‖u‖ : ℂ) ^ 2).re = ‖wj j‖ ^ 2
    rw [← Complex.ofReal_pow, Complex.ofReal_re, model.embed.norm_map]
  have he_int : Integrable e (model.μ.restrict model.F) :=
    integrable_finsetSum Finset.univ fun j _ => (hj_int j).1
  have he_sum : (∫ a in model.F, e a ∂model.μ) = ∑ j : Fin 3, ‖wj j‖ ^ 2 := by
    dsimp only [e]
    rw [integral_finsetSum Finset.univ (fun j _ => (hj_int j).1)]
    exact Finset.sum_congr rfl fun j _ => (hj_int j).2
  obtain ⟨hEI, hE⟩ := bk_rayleigh_scalar_energy D model.scalar_fundamental.1
    model.scalar_fundamental.2.1 (model.μ.restrict model.F) c hc hct hm f hf e he_ae he_int
  have hmc := congrArg Complex.re (bkBumpEnergyKernel_matrix_coeff ρ model.μ Q v)
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero] at hmc
  refine ⟨hNI, hEI, hOI, hO, ?_⟩
  rw [hmc, ← he_sum, hE, ← hN]
  ring

/-- Main Rayleigh-witness reduction: if the bump test kernel has negative real
spherical pairing at `(s, Q)`, then weak containment of `bkSphericalCoefficient s`
yields a unit smooth `bkAppendixH3Subgroup q`-invariant scalar test orthogonal to `φ`
with Rayleigh quotient at most `Q`. -/
theorem bk_rayleigh_witness_of_bump_kernel_neg
    (q : ℕ) (D : Set BKH3Coordinates) (φ : BKH3Coordinates → ℝ)
    (hφ : ContinuousOn φ bkH3)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (s Q : ℝ) (hs : 1 < s) (hs₂ : s ≤ 2)
    (hweak : bkWeaklyContainsSpherical ρ s)
    (hneg : (∫ u, (bkBumpEnergyKernel model.μ Q u : ℂ) * bkSphericalCoefficient s u ∂model.μ).re < 0) :
    ∃ F : BKH3Coordinates → ℝ,
      ContDiffOn ℝ ∞ F bkH3 ∧ bkH3Invariant (bkAppendixH3Subgroup q) F ∧
      IntegrableOn (fun z => F z * F z / z.2 ^ 3) D ∧
      IntegrableOn (bkH3EnergyDensity F) D ∧
      bkH3ScalarProduct D F φ = 0 ∧ bkH3ScalarProduct D F F = 1 ∧
      (∫ z in D, bkH3EnergyDensity F z) ≤ Q := by
  let _ : model.μ.IsHaarMeasure := model.haar
  by_contra hno
  obtain ⟨c, hc, hct, hm⟩ := model.scalar_measure
  have hc_pos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hct.ne
  have hpos (v : V) :
      0 ≤ (∫ u, (bkBumpEnergyKernel model.μ Q u : ℂ) * ⟪ρ.operator u v, v⟫_ℂ ∂model.μ).re := by
    obtain ⟨f, hf, hinv, hrep, hfeq⟩ := bkBumpSmooth_scalar_descent model v
    obtain ⟨hNI, hEI, hOI, hO, hEq⟩ :=
      bkBumpSmooth_energy_identity hφ model c hc hct hm Q v f hf hrep hfeq
    rw [hEq]
    refine mul_nonneg hc_pos.le (sub_nonneg.mpr ?_)
    by_contra hlt
    push Not at hlt
    apply hno
    exact bk_rayleigh_of_complex_family (ι := Unit) q D model.scalar_fundamental φ Q
      (fun _ => f) (fun _ => hf) (fun _ => hinv) (fun _ => hNI) (fun _ => hEI)
      (fun _ => hOI) (fun _ => hO) (by simpa using hlt)
  obtain ⟨K, hK, hsupp⟩ := bkBumpEnergyKernel_compactSupport model.μ Q
  have hge := bk_rayleigh_fell_integral_nonneg ρ s hweak model.μ K hK
    (fun u => (bkBumpEnergyKernel model.μ Q u : ℂ))
    (bkBumpEnergyKernel_integrable model.μ Q)
    (fun u hu => by simp [hsupp u hu])
    (bkBumpEnergyKernel_mul_spherical_integrable model.μ hs hs₂ Q)
    hpos
  exact not_lt_of_ge hge hneg

end Kontorovich.ApollonianLocalGlobal
