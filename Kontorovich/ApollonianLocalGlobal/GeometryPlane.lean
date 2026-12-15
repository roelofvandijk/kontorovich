module

public import Kontorovich.ApollonianLocalGlobal.GeometryTangency
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Connected.PathConnected

/-! From Euclidean oriented circles and their geometric contact to a Descartes frame. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

/-- The oriented circle of signed curvature `b` and center `(x,y)`. -/
def circleOfCenter (b x y : ℝ) : CircleCoordinates :=
  ![b, b*x, b*y, b*(x^2 + y^2) - b⁻¹]

@[simp] theorem circleOfCenter_bend (b x y : ℝ) : circleOfCenter b x y 0 = b := rfl

theorem circleOfCenter_unit {b : ℝ} (hb : b ≠ 0) (x y : ℝ) :
    CircleUnit (circleOfCenter b x y) := by
  simp [CircleUnit, circlePair, circleOfCenter]
  field_simp
  ring

theorem circleOfCenter_eval (b x y u v : ℝ) :
    circleEval (circleOfCenter b x y) u v = b*((u-x)^2+(v-y)^2) - b⁻¹ := by
  simp [circleEval, circleOfCenter]
  ring

/-- The oriented line with unit outward normal `(x,y)` and offset `t`. -/
def circleOfLine (x y t : ℝ) : CircleCoordinates := ![0, -x, -y, -2*t]

theorem circleOfLine_unit {x y : ℝ} (t : ℝ) (h : x^2 + y^2 = 1) :
    CircleUnit (circleOfLine x y t) := by
  simp [CircleUnit, circlePair, circleOfLine]
  nlinarith only [h]

theorem circleOfLine_eval (x y t u v : ℝ) :
    circleEval (circleOfLine x y t) u v = 2*(x*u + y*v - t) := by
  simp [circleEval, circleOfLine]
  ring

/-- Euclidean boundary contact with opposed outward normals, or the two
opposed parallel supporting lines of a strip. -/
def CircleContact (c d : CircleCoordinates) : Prop :=
  (∃ p ∈ circleBoundary c ∩ circleBoundary d,
    (c 0 * p.1 - c 1) + (d 0 * p.1 - d 1) = 0 ∧
    (c 0 * p.2 - c 2) + (d 0 * p.2 - d 2) = 0) ∨
  (c 0 = 0 ∧ d 0 = 0 ∧ c 1 + d 1 = 0 ∧ c 2 + d 2 = 0 ∧ 0 < c 3 + d 3)

theorem CircleContact.tangent {c d : CircleCoordinates}
    (hc : CircleUnit c) (hd : CircleUnit d) (h : CircleContact c d) : CircleTangent c d := by
  rcases h with ⟨p, ⟨hp, hq⟩, hn⟩ | ⟨hc0, hd0, h1, h2, _⟩
  · exact (circleTangent_iff_opposed_normals hc hd hp hq).mpr hn
  · have he1 : d 1 = -c 1 := by linarith only [h1]
    have he2 : d 2 = -c 2 := by linarith only [h2]
    simp [CircleTangent, circlePair, hc0, hd0, he1, he2]
    unfold CircleUnit circlePair at hc
    simp [hc0] at hc
    linarith only [hc]

private theorem isOpen_circleInterior (c : CircleCoordinates) : IsOpen (circleInterior c) := by
  apply isOpen_lt _ continuous_const
  unfold circleEval
  exact ((continuous_const.mul (continuous_fst.pow 2 |>.add (continuous_snd.pow 2))).sub
    (continuous_const.mul continuous_fst)).sub (continuous_const.mul continuous_snd) |>.add
      continuous_const

private theorem circleEval_sum_four (C : Fin 4 → CircleCoordinates) (x y : ℝ) :
    circleEval (∑ i, C i) x y = ∑ i, circleEval (C i) x y := by
  simp only [circleEval, Finset.sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, ← Finset.mul_sum]

/-- Disjoint interiors select the positive Descartes orientation. -/
theorem CircleFrame.orientation_of_disjoint (C : Fin 4 → CircleCoordinates)
    (hu : ∀ i, CircleUnit (C i)) (ht : Pairwise fun i j => CircleTangent (C i) (C j))
    (hd : Pairwise fun i j => Disjoint (circleInterior (C i)) (circleInterior (C j))) :
    0 < ∑ i, C i 0 := by
  classical
  let t := ∑ i, C i
  have hgram (i j : Fin 4) : circlePair (C i) (C j) = if i=j then 1 else -1 := by
    by_cases h : i = j
    · subst j; simpa [CircleUnit] using hu i
    · exact (ht h).trans (ite_eq_right h).symm
  have hsum (j : Fin 4) : circlePair t (C j) = -2 := by
    change circlePairLinear (C j) (∑ i, C i) = _
    rw [map_sum]
    simp only [circlePairLinear_apply, hgram]
    fin_cases j <;> norm_num [Fin.sum_univ_four]
  have hnorm : circlePair t t = -8 := by
    change circlePairLinear t (∑ i, C i) = _
    rw [map_sum]
    simp only [circlePairLinear_apply]
    calc
      (∑ i, circlePair (C i) t) = ∑ _ : Fin 4, (-2 : ℝ) :=
        Finset.sum_congr rfl fun i _ => (circlePair_symm _ _).trans (hsum i)
      _ = -8 := by norm_num
  change 0 < ∑ i, C i 0
  by_contra! hn
  have hb : t 0 ≤ 0 := by simpa [t, Finset.sum_apply] using hn
  have hcover (p : ℝ × ℝ) : ∃ i, p ∈ circleInterior (C i) := by
    by_contra! h
    have he : 0 ≤ circleEval t p.1 p.2 := by
      rw [circleEval_sum_four]
      exact Finset.sum_nonneg fun i _ => le_of_not_gt (h i)
    have hm := mul_nonpos_of_nonpos_of_nonneg hb he
    rw [circleEval_mul, hnorm] at hm
    linarith only [hm, sq_nonneg (t 0 * p.1 - t 1), sq_nonneg (t 0 * p.2 - t 2)]
  let U := circleInterior (C 0)
  let W := ⋃ i : {j : Fin 4 // j ≠ 0}, circleInterior (C i)
  have hopenU : IsOpen U := isOpen_circleInterior _
  have hopenW : IsOpen W := isOpen_iUnion fun i => isOpen_circleInterior _
  have hsub : (Set.univ : Set (ℝ × ℝ)) ⊆ U ∪ W := by
    intro p _
    obtain ⟨i, hi⟩ := hcover p
    by_cases h : i = 0
    · subst i; exact Or.inl hi
    · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨i,h⟩, hi⟩)
  obtain ⟨p, hp⟩ := circleInterior_nonempty (hu 0)
  obtain ⟨q, hq⟩ := circleInterior_nonempty (hu 1)
  have hU : ((Set.univ : Set (ℝ × ℝ)) ∩ U).Nonempty := ⟨p, Set.mem_univ _, hp⟩
  have hW : ((Set.univ : Set (ℝ × ℝ)) ∩ W).Nonempty :=
    ⟨q, Set.mem_univ _, Set.mem_iUnion.mpr ⟨⟨1, by decide⟩, hq⟩⟩
  obtain ⟨r, _, hrU, hrW⟩ := isPreconnected_univ U W hopenU hopenW hsub hU hW
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hrW
  exact (Set.disjoint_left.mp (hd (Ne.symm j.property))) hrU hj

/-- Build the starting Descartes frame from geometric contacts and a packing
of the corresponding oriented disks. -/
def CircleFrame.ofEuclideanPacking (C : Fin 4 → CircleCoordinates)
    (hu : ∀ i, CircleUnit (C i)) (ht : Pairwise fun i j => CircleContact (C i) (C j))
    (hd : Pairwise fun i j => Disjoint (circleInterior (C i)) (circleInterior (C j))) : CircleFrame :=
  { circle := C
    unit := hu
    tangent := fun {i j} h => (ht h).tangent (hu i) (hu j)
    oriented := CircleFrame.orientation_of_disjoint C hu (fun {i j} h =>
      (ht h).tangent (hu i) (hu j)) hd }

theorem CircleFrame.contact (F : CircleFrame) {i j : Fin 4} (h : i ≠ j) :
    CircleContact (F.circle i) (F.circle j) := by
  by_cases hb : F.circle i 0 + F.circle j 0 = 0
  · exact Or.inr (F.contact_at_infinity h hb)
  · obtain ⟨p, hp, _⟩ := circleTangent_finite_contact (F.unit i) (F.unit j) (F.tangent h) hb
    exact Or.inl ⟨p, hp, (circleTangent_iff_opposed_normals (F.unit i) (F.unit j) hp.1 hp.2).mp
      (F.tangent h)⟩

end Kontorovich.ApollonianLocalGlobal
