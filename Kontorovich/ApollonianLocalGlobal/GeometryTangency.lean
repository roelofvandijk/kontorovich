module

public import Kontorovich.ApollonianLocalGlobal.GeometryReflection

/-! Euclidean contact points and the circle separating the two sides of a tangent triple. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

@[simp] theorem circlePair_add_left (c d e : CircleCoordinates) :
    circlePair (c + d) e = circlePair c e + circlePair d e := by
  rw [← circlePairLinear_apply, map_add]
  rfl

@[simp] theorem circlePair_add_right (c d e : CircleCoordinates) :
    circlePair c (d + e) = circlePair c d + circlePair c e := by
  rw [circlePair_symm c, circlePair_add_left, circlePair_symm d, circlePair_symm e]

theorem circleEval_mul (c : CircleCoordinates) (x y : ℝ) :
    c 0 * circleEval c x y =
      (c 0 * x - c 1)^2 + (c 0 * y - c 2)^2 - circlePair c c := by
  unfold circleEval circlePair
  ring

private theorem circleEval_null_center (c z : CircleCoordinates) (hz : circlePair z z = 0)
    (hb : z 0 ≠ 0) :
    z 0 * circleEval c (z 1 / z 0) (z 2 / z 0) = -2 * circlePair c z := by
  unfold circleEval circlePair at *
  field_simp
  linear_combination c 0 * hz

private theorem circleTangent_pair_zero {c d : CircleCoordinates}
    (hc : CircleUnit c) (hd : CircleUnit d) (h : CircleTangent c d) :
    circlePair c (c+d) = 0 ∧ circlePair d (c+d) = 0 ∧ circlePair (c+d) (c+d) = 0 := by
  have hcc : circlePair c c = 1 := hc
  have hdd : circlePair d d = 1 := hd
  have hcd : circlePair c d = -1 := h
  have hdc : circlePair d c = -1 := (circlePair_symm d c).trans hcd
  norm_num [hcc, hdd, hcd, hdc]

/-- The nonparallel tangent circles have exactly one common boundary point. -/
theorem circleTangent_finite_contact {c d : CircleCoordinates}
    (hc : CircleUnit c) (hd : CircleUnit d) (h : CircleTangent c d)
    (hb : c 0 + d 0 ≠ 0) :
    ∃! p, p ∈ circleBoundary c ∩ circleBoundary d := by
  let z := c + d
  change z 0 ≠ 0 at hb
  obtain ⟨hcz, hdz, hzz⟩ := circleTangent_pair_zero hc hd h
  refine ⟨(z 1 / z 0, z 2 / z 0), ⟨?_, ?_⟩, ?_⟩
  · change circleEval c (z 1 / z 0) (z 2 / z 0) = 0
    exact (mul_eq_zero.mp ((circleEval_null_center c z hzz hb).trans
      (by rw [hcz, mul_zero]))).resolve_left hb
  · change circleEval d (z 1 / z 0) (z 2 / z 0) = 0
    exact (mul_eq_zero.mp ((circleEval_null_center d z hzz hb).trans
      (by rw [hdz, mul_zero]))).resolve_left hb
  · intro p hp
    obtain ⟨hp₁, hp₂⟩ := hp
    change circleEval c p.1 p.2 = 0 at hp₁
    change circleEval d p.1 p.2 = 0 at hp₂
    have hpz : circleEval z p.1 p.2 = 0 := by
      simp [z, circleEval] at hp₁ hp₂ ⊢
      linarith only [hp₁, hp₂]
    have he := circleEval_mul z p.1 p.2
    rw [hpz, hzz, mul_zero, sub_zero] at he
    apply Prod.ext
    · apply (eq_div_iff hb).mpr
      by_contra hn
      have hh := sq_pos_of_ne_zero (show z 0 * p.1 - z 1 ≠ 0 from fun hz =>
        hn ((mul_comm _ _).trans (sub_eq_zero.mp hz)))
      linarith only [he, hh, sq_nonneg (z 0 * p.2 - z 2)]
    · apply (eq_div_iff hb).mpr
      by_contra hn
      have hh := sq_pos_of_ne_zero (show z 0 * p.2 - z 2 ≠ 0 from fun hz =>
        hn ((mul_comm _ _).trans (sub_eq_zero.mp hz)))
      linarith only [he, hh, sq_nonneg (z 0 * p.1 - z 1)]

/-- At a common Euclidean boundary point, the inversive product is `-1`
exactly when the unit outward normals oppose one another. -/
theorem circleTangent_iff_opposed_normals {c d : CircleCoordinates} {p : ℝ × ℝ}
    (hc : CircleUnit c) (hd : CircleUnit d)
    (hpc : p ∈ circleBoundary c) (hpd : p ∈ circleBoundary d) :
    CircleTangent c d ↔
      (c 0 * p.1 - c 1) + (d 0 * p.1 - d 1) = 0 ∧
      (c 0 * p.2 - c 2) + (d 0 * p.2 - d 2) = 0 := by
  have hcn : circlePair c c = 1 := hc
  have hdn : circlePair d d = 1 := hd
  have hec := circleEval_mul c p.1 p.2
  have hed := circleEval_mul d p.1 p.2
  change circleEval c p.1 p.2 = 0 at hpc
  change circleEval d p.1 p.2 = 0 at hpd
  rw [hpc, hcn, mul_zero] at hec
  rw [hpd, hdn, mul_zero] at hed
  have hdot : (c 0 * p.1 - c 1) * (d 0 * p.1 - d 1) +
      (c 0 * p.2 - c 2) * (d 0 * p.2 - d 2) = circlePair c d := by
    unfold circleEval at hpc hpd
    unfold circlePair
    linear_combination (d 0 / 2) * hpc + (c 0 / 2) * hpd
  let a := (c 0 * p.1 - c 1) + (d 0 * p.1 - d 1)
  let b := (c 0 * p.2 - c 2) + (d 0 * p.2 - d 2)
  have he : a^2 + b^2 = 2 * (1 + circlePair c d) := by
    dsimp [a, b]
    linear_combination -hec - hed + 2 * hdot
  change circlePair c d = -1 ↔ a = 0 ∧ b = 0
  constructor
  · intro h
    constructor
    · by_contra hh
      linarith only [he, h, sq_pos_of_ne_zero hh, sq_nonneg b]
    · by_contra hh
      linarith only [he, h, sq_nonneg a, sq_pos_of_ne_zero hh]
  · rintro ⟨ha, hb⟩
    rw [ha, hb] at he
    norm_num at he
    linarith only [he]

namespace CircleFrame

/-- The zero-sum curvature case is a pair of opposed parallel supporting lines. -/
theorem contact_at_infinity (F : CircleFrame) {i j : Fin 4} (h : i ≠ j)
    (hb : F.circle i 0 + F.circle j 0 = 0) :
    F.circle i 0 = 0 ∧ F.circle j 0 = 0 ∧
    F.circle i 1 + F.circle j 1 = 0 ∧ F.circle i 2 + F.circle j 2 = 0 ∧
    0 < F.circle i 3 + F.circle j 3 := by
  let c := F.circle i
  let d := F.circle j
  let z := c + d
  let t := ∑ k, F.circle k
  obtain ⟨hcz, hdz, hzz⟩ := circleTangent_pair_zero (F.unit i) (F.unit j) (F.tangent h)
  change z 0 = 0 at hb
  change circlePair z z = 0 at hzz
  have ht : circlePair t z = -4 := by norm_num [t, z, c, d, F.pair_total]
  have ht0 : 0 < t 0 := by simpa [t, Finset.sum_apply] using F.oriented
  have hz12 : z 1 = 0 ∧ z 2 = 0 := by
    unfold circlePair at hzz
    rw [hb] at hzz
    constructor
    · by_contra h1
      nlinarith only [hzz, sq_pos_of_ne_zero h1, sq_nonneg (z 2)]
    · by_contra h2
      nlinarith only [hzz, sq_nonneg (z 1), sq_pos_of_ne_zero h2]
  have hz3 : 0 < z 3 := by
    apply pos_of_mul_pos_right _ ht0.le
    simp [circlePair, hb, hz12.1, hz12.2] at ht
    rw [mul_comm]
    linarith only [ht]
  change circlePair c z = 0 at hcz
  change circlePair d z = 0 at hdz
  simp [circlePair, hb, hz12.1, hz12.2] at hcz hdz
  exact ⟨hcz.resolve_right hz3.ne', hdz.resolve_right hz3.ne',
    hz12.1, hz12.2, hz3⟩

/-- Circle through the contact points of the three circles other than `i`,
with orientation toward their gap opposite to `F.circle i`. -/
def separator (F : CircleFrame) (i : Fin 4) : CircleCoordinates :=
  (1 / 2 : ℝ) • (∑ j, F.circle j) - F.circle i

private theorem separator_pair (F : CircleFrame) (i j : Fin 4) :
    circlePair (F.separator i) (F.circle j) = if i = j then -2 else 0 := by
  rw [← circlePairLinear_apply, separator, map_sub, map_smul]
  simp only [circlePairLinear_apply, F.pair_total, F.gram, smul_eq_mul]
  split <;> norm_num

private theorem separator_unit (F : CircleFrame) (i : Fin 4) : CircleUnit (F.separator i) := by
  have he (j : Fin 4) : circlePair (F.circle j) (F.separator i) = if j = i then -2 else 0 := by
    rw [circlePair_symm, F.separator_pair]
    by_cases hj : j = i
    · subst j; rfl
    · simp [hj, Ne.symm hj]
  change circlePairLinear (F.separator i) ((1 / 2 : ℝ) • (∑ j, F.circle j) - F.circle i) = 1
  norm_num [map_sub, map_smul, map_sum, he]

/-- A finite contact of two members of the triple lies on the separating circle. -/
private theorem separator_contains_contact (F : CircleFrame) {i j k : Fin 4}
    (h : j ≠ k) (hj : j ≠ i) (hk : k ≠ i)
    (hb : F.circle j 0 + F.circle k 0 ≠ 0) :
    ∃ p, p ∈ circleBoundary (F.circle j) ∩ circleBoundary (F.circle k) ∧
      p ∈ circleBoundary (F.separator i) := by
  let z := F.circle j + F.circle k
  obtain ⟨hc, hd, hz⟩ := circleTangent_pair_zero (F.unit j) (F.unit k) (F.tangent h)
  have hs : circlePair (F.separator i) z = 0 := by
    simp [z, F.separator_pair, Ne.symm hj, Ne.symm hk]
  refine ⟨(z 1 / z 0, z 2 / z 0), ⟨?_, ?_⟩, ?_⟩
  all_goals
    apply (mul_eq_zero.mp ((circleEval_null_center _ z hz hb).trans ?_)).resolve_left hb
    simp [hc, hd, hs, z] at *

end CircleFrame
end Kontorovich.ApollonianLocalGlobal
