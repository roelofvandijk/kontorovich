module

public import Kontorovich.ApollonianLocalGlobal.SelbergStripGreen
public import Kontorovich.ApollonianLocalGlobal.RellichTiles
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Tactic

/-! The Fourier test on a strip. Differentiate the conjugate seed
in each variable before applying Green's identity. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped ContDiff

theorem selberg_seed_partials (c : ℂ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x y : ℝ) :
    let E := fun x : ℝ => Complex.exp (c * (x : ℂ))
    let S := fun p : ℝ × ℝ => E p.1 * (φ p.2 : ℂ)
    partialX S (x,y) = E x * c * (φ y : ℂ) ∧
    partialY S (x,y) = E x * ((deriv φ y : ℝ) : ℂ) := by
  intro E S
  have he (t : ℝ) : HasDerivAt E (E t * c) t := by
    have hu : HasDerivAt (fun r : ℝ => c * (r : ℂ)) c t := by
      simpa using (show HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t from Complex.ofRealCLM.hasDerivAt).const_mul c
    exact hu.cexp
  have hd : DifferentiableAt ℝ S (x,y) := by
    have hE : Differentiable ℝ E := fun t => (he t).differentiableAt
    have hφd := hφ.differentiable (by simp)
    unfold S
    fun_prop
  constructor
  · have h : HasDerivAt (fun t => S (t,y)) (partialX S (x,y)) x := hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,y)) x ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))
    exact h.unique ((he x).mul_const (φ y : ℂ))
  · have h : HasDerivAt (fun t => S (x,t)) (partialY S (x,y)) y := hd.hasFDerivAt.comp_hasDerivAt (f := fun t => (x,t)) y ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))
    exact h.unique (((hφ.differentiable (by simp) y).hasDerivAt.ofReal_comp).const_mul (E x))

theorem selberg_seed_green {N a b : ℝ} (hN : 0 ≤ N) (ha : 0 < a) (hab : a ≤ b)
    (c : ℂ) (hper : Complex.exp (c * (N : ℂ)) = 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (h₀ : deriv φ a = 0) (h₁ : deriv φ b = 0)
    {v : ℝ × ℝ → ℂ} (hv : ContDiffOn ℝ ∞ v upperHalfPlaneSet)
    (hp : ∀ y, 0 < y → v (N,y) = v (0,y)) :
    let E := fun x : ℝ => Complex.exp (c * (x : ℂ))
    let S := fun p : ℝ × ℝ => E p.1 * (φ p.2 : ℂ)
    (∫ y in Ioc a b, ∫ x in Ioc 0 N,
      star (partialX S (x,y)) * partialX v (x,y) + star (partialY S (x,y)) * partialY v (x,y)) =
    ∫ y in Ioc a b, ∫ x in Ioc 0 N,
      star (E x * (-(c ^ 2) * (φ y : ℂ) - ((deriv (deriv φ) y : ℝ) : ℂ))) * v (x,y) := by
  intro E S
  have he (t : ℝ) : HasDerivAt E (E t * c) t := by
    have hu : HasDerivAt (fun r : ℝ => c * (r : ℂ)) c t := by
      simpa using (show HasDerivAt (fun r : ℝ => (r : ℂ)) 1 t from Complex.ofRealCLM.hasDerivAt).const_mul c
    exact hu.cexp
  have hEc : Continuous E := continuous_iff_continuousAt.mpr fun t => (he t).continuousAt
  have hd := (contDiff_infty_iff_deriv.mp hφ).2
  have hdd := (contDiff_infty_iff_deriv.mp hd).2
  have hsub : Icc 0 N ×ˢ Icc a b ⊆ upperHalfPlaneSet :=
    fun p h => ha.trans_le h.2.1
  have hf := (hv.continuousOn_fderiv_of_isOpen isOpen_uhp_local (by simp)).mono hsub
  let X := fun p : ℝ × ℝ => star (E p.1 * c * (φ p.2 : ℂ))
  let Y := fun p : ℝ × ℝ => star (E p.1 * ((deriv φ p.2 : ℝ) : ℂ))
  let XX := fun p : ℝ × ℝ => star (E p.1 * c * c * (φ p.2 : ℂ))
  let YY := fun p : ℝ × ℝ => star (E p.1 * ((deriv (deriv φ) p.2 : ℝ) : ℂ))
  have hφc := hφ.continuous
  have hdc := hd.continuous
  have hddc := hdd.continuous
  have hg := selberg_strip_green hN hab v (partialX v) (partialY v) X Y XX YY
    (hv.continuousOn.mono hsub) (hf.clm_apply continuousOn_const) (hf.clm_apply continuousOn_const)
    (by unfold X; fun_prop) (by unfold Y; fun_prop) (by unfold XX; fun_prop) (by unfold YY; fun_prop)
    (fun y hy x _ => ((hv.differentiableOn (by simp)).differentiableAt
      (isOpen_uhp_local.mem_nhds (show (0:ℝ) < y from ha.trans_le hy.1))).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))
    (fun x _ y hy => ((hv.differentiableOn (by simp)).differentiableAt
      (isOpen_uhp_local.mem_nhds (show (0:ℝ) < y from ha.trans_le hy.1))).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))
    (fun y _ x _ => (((he x).mul_const c).mul_const (φ y : ℂ)).star)
    (fun x _ y _ => (((hd.differentiable (by simp) y).hasDerivAt.ofReal_comp).const_mul (E x)).star)
    (fun y hy => by simp [X,E,hper,hp y (ha.trans_le hy.1)])
    (fun x _ => by simp [Y,h₀,h₁])
  have hs (x y : ℝ) := selberg_seed_partials c hφ x y
  dsimp only at hs
  simp_rw [show ∀ x y, star (partialX S (x,y)) = X (x,y) from fun x y => congrArg star (hs x y).1,
    show ∀ x y, star (partialY S (x,y)) = Y (x,y) from fun x y => congrArg star (hs x y).2]
  rw [hg]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro y _
  apply setIntegral_congr_fun measurableSet_Ioc
  intro x _
  dsimp only [XX,YY]
  simp only [star_mul',star_sub,star_neg,star_pow]
  ring

end Kontorovich.ApollonianLocalGlobal
