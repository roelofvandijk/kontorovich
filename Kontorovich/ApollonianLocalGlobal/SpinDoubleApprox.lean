module
public import Kontorovich.ApollonianLocalGlobal.SpinInnerApprox
public import Mathlib.Topology.Instances.Matrix

/-! BK (5.23). Freeze the leading form for both spin factors. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix.Norms.Frobenius

def spinDoubleQuad (s : Seed) (z t x y : BisectorSphere) : RealQuad :=
  let X := spinLeading (GaussianInt.toComplex.mapMatrix (spinForm s.bend)) (spinLine x) (spinLine y)
  decodeSpin (spinLeading X (spinLine z) (spinLine t))

theorem spin_double_quad_signed (A : BisectorCartan) (s : Seed) (a : bkAppendixGroup)
    (x y : BisectorSphere) (g : BisectorSL2) (he : g = spinEmbed a ∨ g = -spinEmbed a)
    (hg : 2 < bisectorFrobeniusSq g) (i : Fin 4) :
    let H := bisectorFrobeniusSq g
    let X := spinLeading (GaussianInt.toComplex.mapMatrix (spinForm s.bend)) (spinLine x) (spinLine y)
    |spinInnerQuad s a x y i - H * spinDoubleQuad s (A.left g) (A.right g) x y i| ≤ 128*‖X‖ := by
  intro H X
  let M := bisectorHyperbolicAction g X
  let N := spinDirectionForm A X g
  let D := M - (H:ℂ) • N
  have hshift : decodeSpin D i = decodeSpin M i - H * decodeSpin N i := by
    fin_cases i <;>
      simp only [D, decodeSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Complex.sub_re,
        Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, add_zero] <;> ring
  have hre (j k) : |(D j k).re| ≤ ‖D‖ :=
    (Complex.abs_re_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm D j k)
  have him : |(D 0 1).im| ≤ ‖D‖ :=
    (Complex.abs_im_le_norm _).trans (Matrix.norm_apply_le_frobenius_norm D 0 1)
  have hd : |decodeSpin D i| ≤ 4 * ‖D‖ := by
    have h₀₀ := abs_le.mp (hre 0 0)
    have h₁₁ := abs_le.mp (hre 1 1)
    have h₀₁ := abs_le.mp (hre 0 1)
    have hIm := abs_le.mp him
    fin_cases i <;>
      simp only [decodeSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Fin.reduceFinMk] <;> apply abs_le.mpr <;> constructor <;>
      linarith only [h₀₀.1, h₀₀.2, h₁₁.1, h₁₁.2, h₀₁.1, h₀₁.2, hIm.1, hIm.2]
  have hact : bisectorHyperbolicAction (spinEmbed a) X = M := by
    change bisectorHyperbolicAction (spinEmbed a) X = bisectorHyperbolicAction g X
    rcases he with hg' | hg'
    · rw [hg']
    · rw [hg']
      simp [bisectorHyperbolicAction]
  change |decodeSpin (bisectorHyperbolicAction (spinEmbed a) X) i - H * decodeSpin N i| ≤ _
  rw [hact, ← hshift]
  exact hd.trans ((mul_le_mul_of_nonneg_left (spin_direction_error A X g hg)
    (by norm_num)).trans_eq (by ring))

theorem spin_leading_line_norm_le (X : BisectorMatrix) (x y : BisectorSphere) :
    ‖spinLeading X (spinLine x) (spinLine y)‖ ≤ 32*‖X‖ := by
  rw [spinLeading, norm_smul]
  have htrace : ‖(spinLine y * X).trace‖ ≤ 8*‖X‖ :=
    (spin_trace_product_le _ _).trans
      (mul_le_mul_of_nonneg_right
        (show 2*‖spinLine y‖ ≤ 8 by linarith only [spinLine_norm_le y]) (norm_nonneg _))
  exact (mul_le_mul htrace (spinLine_norm_le x) (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem spin_double_quad_approx (A : BisectorCartan) (s : Seed) (a : bkAppendixGroup)
    (x y : BisectorSphere) (ha : 2 < bisectorFrobeniusSq (spinEmbed a)) (i : Fin 4) :
    let g := spinEmbed a
    let H := bisectorFrobeniusSq g
    let X := spinLeading (GaussianInt.toComplex.mapMatrix (spinForm s.bend)) (spinLine x) (spinLine y)
    |spinInnerQuad s a x y i - H * spinDoubleQuad s (A.left g) (A.right g) x y i| ≤ 128*‖X‖ := by
  exact spin_double_quad_signed A s a x y (spinEmbed a) (Or.inl rfl) ha i

theorem spin_double_quad_continuous (s : Seed) :
    Continuous fun q : BisectorSphere × BisectorSphere × BisectorSphere × BisectorSphere =>
      spinDoubleQuad s q.1 q.2.1 q.2.2.1 q.2.2.2 := by
  have hline : Continuous spinLine := by
    apply LipschitzWith.continuous (K := 4)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simpa only [dist_eq_norm, NNReal.coe_ofNat] using spinLine_sub_norm_le x y
  let X := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
  let C := BisectorSphere × BisectorSphere × BisectorSphere × BisectorSphere
  have hlead (M P Q : C → BisectorMatrix) (hm : Continuous M) (hp : Continuous P)
      (hq : Continuous Q) : Continuous (fun q => spinLeading (M q) (P q) (Q q)) :=
    (hq.matrix_mul hm).matrix_trace.smul hp
  have h (q : C) : spinDoubleQuad s q.1 q.2.1 q.2.2.1 q.2.2.2 =
      decodeSpin (spinLeading (spinLeading X (spinLine q.2.2.1) (spinLine q.2.2.2))
        (spinLine q.1) (spinLine q.2.1)) := rfl
  simp only [h]
  have hmat : Continuous (fun q : C => spinLeading
      (spinLeading X (spinLine q.2.2.1) (spinLine q.2.2.2)) (spinLine q.1) (spinLine q.2.1)) :=
    hlead _ _ _
      (hlead _ _ _ continuous_const
        (hline.comp (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        (hline.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
      (hline.comp continuous_fst) (hline.comp (continuous_fst.comp continuous_snd))
  apply continuous_pi
  intro i
  have hRe (j k : Fin 2) := Complex.continuous_re.comp (hmat.matrix_elem j k)
  have hIm := Complex.continuous_im.comp (hmat.matrix_elem 0 1)
  fin_cases i <;>
    simp only [decodeSpin, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Fin.reduceFinMk] <;> fun_prop

end Kontorovich.ApollonianLocalGlobal
