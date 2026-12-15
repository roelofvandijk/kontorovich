module

public import Kontorovich.ApollonianLocalGlobal.SpinChamber
public import Kontorovich.ApollonianLocalGlobal.RealChamber

import Mathlib.LinearAlgebra.Matrix.Trace

/-! The doubled Descartes chamber in Hermitian trace coordinates. The
undoubled walls have nonzero Descartes index. The other three walls are
their reflections in wall zero. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Matrix Classical

def chamberNormal (i : Fin 4) (reflected : Bool) : BisectorMatrix :=
  let α : ℝ := if i = 1 then 0 else -(1/2)
  let β : ℝ := if i = 2 then 0 else -2
  let r : ℝ := if reflected then -(1/2) else 1/2
  let s : ℝ := if i = 3 then 1 else 0
  !![⟨α,0⟩, ⟨r,s⟩; ⟨r,-s⟩, ⟨β,0⟩]

/-- The six face normals in the trace convention of
`bisectorFiniteSideDomain`. -/
def chamberFaces : Finset BisectorMatrix :=
  ((Finset.univ.erase (0 : Fin 4)) ×ˢ (Finset.univ : Finset Bool)).image
    (fun p => chamberNormal p.1 p.2)

private theorem forall_chamberFaces (P : BisectorMatrix → Prop) :
    (∀ N ∈ chamberFaces, P N) ↔
      ∀ i : Fin 4, i ≠ 0 → P (chamberNormal i false) ∧ P (chamberNormal i true) := by
  have hm (i : Fin 4) (hi : i ≠ 0) (e : Bool) : chamberNormal i e ∈ chamberFaces :=
    mem_image.mpr ⟨(i,e), mem_product.mpr ⟨mem_erase.mpr ⟨hi,mem_univ i⟩,mem_univ e⟩, rfl⟩
  constructor
  · intro h i hi
    exact ⟨h _ (hm i hi false), h _ (hm i hi true)⟩
  · intro h N hN
    obtain ⟨⟨i,e⟩, he, rfl⟩ := mem_image.mp hN
    have hi := (mem_erase.mp (mem_product.mp he).1).1
    cases e
    · exact (h i hi).1
    · exact (h i hi).2

private theorem trace_chamberNormal_encode (x : RealQuad) (i : Fin 4) (hi : i ≠ 0)
    (e : Bool) :
    ((chamberNormal i e * encodeSpin x).trace).re =
      -(realFace x i + if e then 2 * realFace x 0 else 0) := by
  fin_cases i <;> norm_num at hi
  all_goals
    cases e <;>
      norm_num [chamberNormal, encodeSpin, realFace, realHeight, Matrix.trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, Complex.add_re, Complex.mul_re] <;> ring

private theorem trace_chamberNormal (X : BisectorMatrix) (hX : Xᴴ = X)
    (i : Fin 4) (hi : i ≠ 0) (e : Bool) :
    ((chamberNormal i e * X).trace).re =
      -(realFace (decodeSpin X) i + if e then 2 * realFace (decodeSpin X) 0 else 0) := by
  calc
    _ = ((chamberNormal i e * encodeSpin (decodeSpin X)).trace).re := by
      rw [encodeSpin_decodeSpin X hX]
    _ = _ := trace_chamberNormal_encode (decodeSpin X) i hi e

/-- Weak trace inequalities are exactly the closed doubled chamber. -/
theorem chamberFaces_closed (X : BisectorMatrix) (hX : Xᴴ = X) :
    (∀ N ∈ chamberFaces, ((N * X).trace).re ≤ 0) ↔
      ∀ i : Fin 4, i ≠ 0 → 0 ≤ realFace (decodeSpin X) i ∧
        0 ≤ realFace (decodeSpin X) i + 2 * realFace (decodeSpin X) 0 := by
  rw [forall_chamberFaces]
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  simp [trace_chamberNormal X hX i hi]
  intro _
  constructor <;> intro h <;> linarith only [h]

/-- Strict trace inequalities are exactly the open doubled chamber. -/
theorem chamberFaces_interior (X : BisectorMatrix) (hX : Xᴴ = X) :
    (∀ N ∈ chamberFaces, ((N * X).trace).re < 0) ↔ doubledChamber (decodeSpin X) := by
  rw [forall_chamberFaces]
  unfold doubledChamber
  refine forall_congr' fun i => imp_congr_right fun hi => ?_
  simp [trace_chamberNormal X hX i hi]
  intro _
  constructor <;> intro h <;> linarith only [h]

/-- The spin form of the all-ones vector scaled to determinant one. -/
def chamberInteriorPoint : BisectorMatrix :=
  encodeSpin (fun _ => (Real.sqrt 8)⁻¹)

theorem chamberInteriorPoint_eq_scaled :
    chamberInteriorPoint = ((Real.sqrt 8)⁻¹ : ℝ) • encodeSpin (fun _ => 1) := by
  have hs (t : ℝ) : encodeSpin (fun _ => t) = t • encodeSpin (fun _ => 1) := by
    apply Matrix.ext
    intro i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      norm_num [encodeSpin, Matrix.smul_apply, Complex.smul_re, Complex.smul_im, smul_eq_mul] <;>
      ring
  exact hs _

theorem chamberInteriorPoint_hyperbolic : bisectorHyperbolicPoint chamberInteriorPoint := by
  let t : ℝ := (Real.sqrt 8)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have ht₂ : t^2 = 1/8 := by
    unfold t
    rw [inv_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨encodeSpin_hermitian _, ?_, ?_⟩
  · change 0 < 4*(t+t)
    positivity
  · change (encodeSpin (fun _ => t)).det = 1
    apply Complex.ext
    · norm_num [encodeSpin, Matrix.det_fin_two, Complex.sub_re, Complex.mul_re]
      nlinarith only [ht₂]
    · norm_num [encodeSpin, Matrix.det_fin_two, Complex.sub_im, Complex.mul_im]
      ring

theorem chamberInteriorPoint_interior :
    ∀ N ∈ chamberFaces, ((N * chamberInteriorPoint).trace).re < 0 := by
  apply (chamberFaces_interior _ chamberInteriorPoint_hyperbolic.1).2
  rw [chamberInteriorPoint, decodeSpin_encodeSpin]
  intro i _
  have ht : 0 < (Real.sqrt (8 : ℝ))⁻¹ := by positivity
  constructor <;> simp only [realFace, realHeight] <;> linarith only [ht]

/-- The two trace conventions and the nonempty interior needed for the
finite-sided-domain interface. -/
private theorem exists_chamberFaces :
    ∃ faces : Finset BisectorMatrix,
      (∀ X : BisectorMatrix, Xᴴ = X →
        ((∀ N ∈ faces, ((N * X).trace).re ≤ 0) ↔
          ∀ i : Fin 4, i ≠ 0 → 0 ≤ realFace (decodeSpin X) i ∧
            0 ≤ realFace (decodeSpin X) i + 2 * realFace (decodeSpin X) 0) ∧
        ((∀ N ∈ faces, ((N * X).trace).re < 0) ↔ doubledChamber (decodeSpin X))) ∧
      ∃ X : BisectorMatrix, bisectorHyperbolicPoint X ∧
        ∀ N ∈ faces, ((N * X).trace).re < 0 := by
  exact ⟨chamberFaces, fun X hX => ⟨chamberFaces_closed X hX, chamberFaces_interior X hX⟩,
    chamberInteriorPoint, chamberInteriorPoint_hyperbolic, chamberInteriorPoint_interior⟩

end Kontorovich.ApollonianLocalGlobal
