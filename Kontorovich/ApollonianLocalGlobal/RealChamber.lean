module

public import Kontorovich.ApollonianLocalGlobal.DescartesOrbit
public import Mathlib.Basic.Real.Basic

/-! BK §4. The interior of the chamber doubled across face zero. -/

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

abbrev RealQuad := Fin 4 → ℝ

def realHeight (x : RealQuad) : ℝ := x 0 + x 1 + x 2 + x 3

def realFace (x : RealQuad) (i : Fin 4) : ℝ := realHeight x - 2 * x i

def realReflect (i : Fin 4) (x : RealQuad) : RealQuad :=
  fun j => if j = i then 2 * realHeight x - 3 * x i else x j

def realOrbit (x : RealQuad) (w : List (Fin 4)) : RealQuad :=
  w.foldl (fun u i => realReflect i u) x

def doubledChamber (x : RealQuad) : Prop :=
  ∀ i : Fin 4, i ≠ 0 → 0 < realFace x i ∧ 0 < realFace x i + 2 * realFace x 0

end Kontorovich.ApollonianLocalGlobal
