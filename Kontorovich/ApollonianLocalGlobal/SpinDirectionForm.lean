module
public import Kontorovich.ApollonianLocalGlobal.SpinLeadingDiff
public import Kontorovich.ApollonianLocalGlobal.SpinCartanHeight
public import Kontorovich.ApollonianLocalGlobal.SpinEulerProjector
public import Kontorovich.ApollonianLocalGlobal.SpinBendCross
public import Kontorovich.ApollonianLocalGlobal.SpinSectorWidth

/-! BK (5.22)–(5.23). Extract the rank-one term uniformly in the twist. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

def spinDirectionForm (A : BisectorCartan) (X : BisectorMatrix) (g : BisectorSL2) :=
  spinLeading X (spinLine (A.left g)) (spinLine (A.right g))

theorem spin_direction_error (A : BisectorCartan) (X : BisectorMatrix) (g : BisectorSL2)
    (hg : 2 < bisectorFrobeniusSq g) :
    ‖bisectorHyperbolicAction g X - (bisectorFrobeniusSq g : ℂ) • spinDirectionForm A X g‖ ≤
      32*‖X‖ := by
  have ht := bisector_radial_pos_of_two_lt A g hg
  have hl := (bisectorEulerSection_unitary (A.left g)).2
  have hr := (bisectorEulerSection_unitary (A.right g)).2
  have hh := spin_cartan_remainder (A.radial g) (A.twist g) ht.le _ _ X hl hr
  dsimp only [spinProjector,spinPole] at hh
  rw [← A.decomposition g ht,← spin_cartan_height A g ht hl hr,
    bisectorEulerSection_projector,bisectorEulerSection_projector] at hh
  exact hh

private theorem spin_direction_diff (A : BisectorCartan) (X : BisectorMatrix)
    (V : InnerCell ℕ) {r : ℝ} (hr : 0 < r) (hl : V.r ≤ 2*r) (hu : V.u ≤ 2*r)
    (g u : BisectorSL2) (hg : V.directions A g) (hv : V.directions A u) :
    ‖spinDirectionForm A X g - spinDirectionForm A X u‖ ≤ 128*(2*r)*‖X‖ := by
  have h (x y z : BisectorSphere) {t : ℝ} (ha : x ∈ bisectorCap z t) (hb : y ∈ bisectorCap z t)
      (ht : t ≤ 2*r) : ‖spinLine x - spinLine y‖ ≤ 8*(2*r) := by
    change dist x z < t at ha
    change dist y z < t at hb
    refine (spinLine_sub_norm_le x y).trans ?_
    linarith only [dist_triangle_right x y z,ha,hb,ht]
  exact spin_leading_diff _ _ _ _ _ _ (by positivity) (spinLine_norm_le _) (spinLine_norm_le _)
    (h _ _ _ hg.1 hv.1 hl) (h _ _ _ (sphereNeg_cap hg.2.1) (sphereNeg_cap hv.2.1) hu)

theorem spin_bend_cross_cap (A : BisectorCartan) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (a : bkAppendixGroup) (V : InnerCell ℕ) {Y r : ℝ} (hy : 0 < Y) (hr : 0 < r)
    (hl : V.r ≤ 2*r) (hu : V.u ≤ 2*r)
    (g u : BisectorSL2) (hg : V.directions A g) (hv : V.directions A u)
    (h₁ : 2 < bisectorFrobeniusSq g) (h₂ : bisectorFrobeniusSq g ≤ 4*Y)
    (h₃ : 2 < bisectorFrobeniusSq u) (h₄ : bisectorFrobeniusSq u ≤ 4*Y) :
    spinCutBend s σ a g * bisectorFrobeniusSq u - spinCutBend s σ a u * bisectorFrobeniusSq g ≤
      spinBendScale s a * (256*Y + 2048*(2*r)*Y^2) := by
  let X := GaussianInt.toComplex.mapMatrix (spinForm s.bend)
  have he := spin_matrix_cross X _ _ _ _ (bisectorFrobeniusSq g) (bisectorFrobeniusSq u) Y (2*r) (by linarith only [h₁])
    (by linarith only [h₃]) hy (by positivity) h₂ h₄ (spin_direction_error A X g h₁)
    (spin_direction_error A X u h₃) (spin_direction_diff A X V hr hl hu g u hg hv)
  have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed a) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  refine (le_abs_self _).trans ((spinCutBend_cross_le s σ a g u).trans
    ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_))
  unfold X spinBendScale
  ring

end Kontorovich.ApollonianLocalGlobal
