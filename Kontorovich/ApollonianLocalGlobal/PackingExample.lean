module

public import Kontorovich.ApollonianLocalGlobal.Gasket
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! A bounded integral packing. The enclosing circle is the unit circle.
The two circles of radius 1/2 have centres (±1/2, 0). The fourth has
centre (0, 2/3) and radius 1/3. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking

private def unitCircles : Fin 4 → CircleCoordinates :=
  ![circleOfCenter (-1) 0 0, circleOfCenter 2 (1/2) 0,
    circleOfCenter 2 (-1/2) 0, circleOfCenter 3 0 (2/3)]

private theorem unitGeometry :
    (∀ i, CircleUnit (unitCircles i)) ∧
    Pairwise (fun i j => CircleContact (unitCircles i) (unitCircles j)) ∧
    Pairwise (fun i j => Disjoint (circleInterior (unitCircles i))
      (circleInterior (unitCircles j))) := by
  have hu : ∀ i, CircleUnit (unitCircles i) := by
    intro i
    fin_cases i <;> norm_num [unitCircles, circleOfCenter, CircleUnit, circlePair]
  have ht : Pairwise fun i j => CircleTangent (unitCircles i) (unitCircles j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [unitCircles, circleOfCenter, CircleTangent, circlePair] at *
  have hb : Pairwise fun i j => 0 < unitCircles i 0 + unitCircles j 0 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [unitCircles] at *
  refine ⟨hu, ?_, ?_⟩
  · intro i j hij
    obtain ⟨p,hp,_⟩ := circleTangent_finite_contact (hu i) (hu j) (ht hij) (hb hij).ne'
    exact Or.inl ⟨p,hp,(circleTangent_iff_opposed_normals (hu i) (hu j) hp.1 hp.2).mp (ht hij)⟩
  · intro i j hij
    let z := unitCircles i + unitCircles j
    have hz : circlePair z z = 0 := by
      have huu : ∀ i, circlePair (unitCircles i) (unitCircles i) = 1 := hu
      have htt : ∀ {i j}, i ≠ j → circlePair (unitCircles i) (unitCircles j) = -1 := fun h => ht h
      norm_num [z, huu, htt hij, htt (Ne.symm hij)]
    rw [Set.disjoint_left]
    intro p hi hj
    change circleEval (unitCircles i) p.1 p.2 < 0 at hi
    change circleEval (unitCircles j) p.1 p.2 < 0 at hj
    have hneg : circleEval z p.1 p.2 < 0 := by
      unfold circleEval at *
      simp only [z, Pi.add_apply]
      linarith only [hi,hj]
    have h := mul_neg_of_pos_of_neg (show 0 < z 0 from hb hij) hneg
    rw [circleEval_mul, hz, sub_zero] at h
    exact (not_lt_of_ge (add_nonneg (sq_nonneg _) (sq_nonneg _))) h

private def unitFrame : CircleFrame :=
  CircleFrame.ofEuclideanPacking unitCircles unitGeometry.1 unitGeometry.2.1 unitGeometry.2.2

/-- The Apollonian packing with initial bends (−1, 2, 2, 3). -/
public def unitGasket : PrimitiveIntegralPacking where
  initial := unitFrame
  integral := by
    intro i
    exact ⟨(![-1, 2, 2, 3] : Quad) i, by fin_cases i <;> norm_num [unitFrame, CircleFrame.ofEuclideanPacking, unitCircles]⟩
  primitive := by
    intro d hd
    have hc : (-1 : ℤ) ∈ unitFrame.curvatures :=
      ⟨unitFrame.circle 0, ⟨[], 0, rfl⟩, by norm_num [unitFrame, CircleFrame.ofEuclideanPacking, unitCircles]⟩
    have h : (d : ℤ) ∣ 1 := by simpa using hd (-1) hc
    exact Nat.eq_one_of_dvd_one (by exact_mod_cast h)

public theorem unitGasket_bends : unitGasket.initialBends = ![-1, 2, 2, 3] := by
  funext i
  apply Int.cast_injective (α := ℝ)
  rw [initialBends_cast]
  fin_cases i <;> norm_num [unitGasket, unitFrame, CircleFrame.ofEuclideanPacking, unitCircles]

end Kontorovich.ApollonianLocalGlobal.PrimitiveIntegralPacking
