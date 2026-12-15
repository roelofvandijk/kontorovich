module
public import Kontorovich.ApollonianLocalGlobal.ChamberDescent
public import Kontorovich.ApollonianLocalGlobal.SpinChamber
public import Kontorovich.ApollonianLocalGlobal.SpinCoercive
public import Kontorovich.ApollonianLocalGlobal.RealChamberDisjoint
import Mathlib.Tactic.Linarith

/-! BK §4.1. Properness and coverage of the even reflection domain. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix Classical

theorem chamber_real_eq (w z : List (Fin 4)) (h : ∀ v, orbit v w = orbit v z)
    (x : RealQuad) : realOrbit x w = realOrbit x z := by
  let e (i : Fin 4) : Quad := Pi.single i 1
  let E (i : Fin 4) : RealQuad := fun j => (e i j : ℝ)
  have he (i : Fin 4) : realOrbitLinear w (E i) = realOrbitLinear z (E i) := by
    change realOrbit (fun j => (e i j : ℝ)) w = realOrbit (fun j => (e i j : ℝ)) z
    rw [spinChamber_realOrbit_intCast, spinChamber_realOrbit_intCast, h]
  have hx : (∑ i : Fin 4, x i • E i) = x := by
    funext j
    fin_cases j <;> simp [E, e, Pi.single_apply, smul_eq_mul]
  change realOrbitLinear w x = realOrbitLinear z x
  rw [← hx]
  simp only [map_sum, map_smul, he]

private theorem chamber_move (i j : Fin 4) (X : BisectorMatrix) (hX : Xᴴ = X) :
    ∃ k ∈ bkAppendixH3Subgroup 1, decodeSpin (bisectorHyperbolicAction k X) =
      realReflect j (realReflect i (decodeSpin X)) := by
  obtain ⟨g,hg,h⟩ := spin_pair_lift i j
  rw [spin_level_one]
  refine ⟨bkAppendixSpinEmbedding g, ⟨g,hg,rfl⟩, ?_⟩
  let a : bkAppendixGroup := ⟨g,hg⟩
  rw [decodeSpin_action a X hX]
  apply chamber_real_eq (spinWord a) [i,j]
  intro v
  exact spinForm_injective (((spinWord_spec a).2 v).symm.trans (h v))

theorem trace_chamberScore (X : BisectorMatrix) (hX : bisectorHyperbolicPoint X) :
    (X 0 0).re + (X 1 1).re ≤ 6 * chamberScore (decodeSpin X) := by
  have he (i j : Fin 2) : star (X j i) = X i j :=
    congrArg (fun M : BisectorMatrix => M i j) hX.1
  have h₀ := congrArg Complex.im (he 0 0)
  simp at h₀
  have hd := congrArg Complex.re hX.2.2
  rw [Matrix.det_fin_two, ← he 1 0] at hd
  simp [Complex.mul_re, show (X 0 0).im = 0 by linarith] at hd
  have hd' : (X 0 0).re*(X 1 1).re -
      ((X 0 1).re*(X 0 1).re + (X 0 1).im*(X 0 1).im) = 1 := by linarith
  have hv : 0 ≤ (X 1 1).re := by
    apply nonneg_of_mul_nonneg_right _ hX.2.1
    nlinarith
  have hp := chamberScore_scalar _ _ _ _ hX.2.1 hv hd'
  have hm := chamberScore_scalar _ _ (-(X 0 1).re) (X 0 1).im hX.2.1 hv (by simpa using hd')
  rw [chamberScore, realHeight_reflect, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 6)]
  norm_num [realFace, realHeight, decodeSpin] at *
  constructor <;> linarith

private theorem chamber_minimizer (X : BisectorMatrix) (hX : bisectorHyperbolicPoint X) :
    ∃ g ∈ bkAppendixH3Subgroup 1, ∀ k ∈ bkAppendixH3Subgroup 1,
      chamberScore (decodeSpin (bisectorHyperbolicAction g X)) ≤
      chamberScore (decodeSpin (bisectorHyperbolicAction k X)) := by
  let f (g : BisectorSL2) := chamberScore (decodeSpin (bisectorHyperbolicAction g X))
  have hs := spin_geometric_height_finite hX (6*f 1)
  have incl (k : BisectorSL2) (hk : k ∈ bkAppendixH3Subgroup 1) (hle : f k ≤ f 1) :
      k ∈ hs.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact ⟨hk, (trace_chamberScore _ (bisectorHyperbolicAction_point k hX)).trans
      (mul_le_mul_of_nonneg_left hle (by norm_num))⟩
  have h1 := incl 1 (Subgroup.one_mem _) le_rfl
  obtain ⟨g,hg,hm⟩ := Finset.exists_min_image hs.toFinset f ⟨1,h1⟩
  refine ⟨g, ((Set.Finite.mem_toFinset hs).mp hg).1, ?_⟩
  intro k hk
  rcases le_total (f k) (f 1) with he|he
  · exact hm k (incl k hk he)
  · exact (hm 1 h1).trans he

theorem chamber_cover (X : BisectorMatrix) (hX : bisectorHyperbolicPoint X) :
    ∃ g ∈ bkAppendixH3Subgroup 1,
      let x := decodeSpin (bisectorHyperbolicAction g X)
      ∀ i : Fin 4, i ≠ 0 → 0 ≤ realFace x i ∧ 0 ≤ realFace x i + 2 * realFace x 0 := by
  obtain ⟨g,hg,hm⟩ := chamber_minimizer X hX
  refine ⟨g,hg,chamberScore_min _ ?_⟩
  intro i j
  obtain ⟨k,hk,h⟩ := chamber_move i j _ (bisectorHyperbolicAction_point g hX).1
  rw [← h]
  have he : bisectorHyperbolicAction k (bisectorHyperbolicAction g X) =
      bisectorHyperbolicAction (k*g) X := by
    simp [bisectorHyperbolicAction, Matrix.mul_assoc]
  rw [he]
  exact hm _ (Subgroup.mul_mem _ hk hg)

theorem chamber_center (X : BisectorMatrix) (hX : bisectorHyperbolicPoint X)
    (hx : doubledChamber (decodeSpin X)) (g : BisectorSL2) (hg : g ∈ bkAppendixH3Subgroup 1)
    (hy : doubledChamber (decodeSpin (bisectorHyperbolicAction g X))) :
    (g : BisectorMatrix) = 1 ∨ (g : BisectorMatrix) = -1 := by
  rw [spin_level_one] at hg
  obtain ⟨k,hk,rfl⟩ := hg
  let a : bkAppendixGroup := ⟨k,hk⟩
  rw [decodeSpin_action a _ hX.1] at hy
  have he := realOrbit_doubledChamber_disjoint _ _ (spinWord_spec a).1 hx hy
  have hs : ∀ v, spinAct k (spinForm v) = spinForm v :=
    fun v => ((spinWord_spec a).2 v).trans (congrArg spinForm (he v))
  rcases spin_kernel k hs with h|h
  · left
    rw [h, map_one]
    rfl
  · right
    rw [h]
    ext i j
    simp [bkAppendixSpinEmbedding, Matrix.one_apply]

end Kontorovich.ApollonianLocalGlobal
