module
public import Kontorovich.ApollonianLocalGlobal.H3CoreBound
public import Kontorovich.ApollonianLocalGlobal.H3NormalPull
public import Kontorovich.ApollonianLocalGlobal.H3HalfChamber
public import Kontorovich.ApollonianLocalGlobal.H3LowerChamber
import Kontorovich.ApollonianLocalGlobal.H3Perm
import Kontorovich.ApollonianLocalGlobal.H3PermChamber
import Kontorovich.ApollonianLocalGlobal.H3Normalizer
import Mathlib.Tactic.Group

/-! Sullivan §5 for the signed level-one group. A small pair of Descartes
coordinates moves to the north end by a permutation. The half-period
translation returns the reflected chamber to the simple chamber. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Set MeasureTheory

theorem h3_simple_l2 (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ) (hu : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      h3SimpleChamber := by
  classical
  let I := {p : Fin 4 × Fin 4 // p.1 ≠ p.2}
  let T := h3SimpleChamber \ h3SimpleBox
  let F (z : BKH3Coordinates) := psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3
  have ht : IntegrableOn F T := h3_simple_tail_integral A hd hp ν hμ hk hcap
  have hm : MeasurableSet T := h3_simple_chamber_measurable.diff h3_simple_box_measurable
  have aux (p : I) : ∃ U : Set BKH3Coordinates, IntegrableOn F U ∧
      ∀ z ∈ h3SimpleChamber, let x := decodeSpin (h3Chart z)
        x p.val.1 + x p.val.2 < realHeight x / 100 → z ∈ U := by
    obtain ⟨g,σ,he,hg⟩ := h3_permute_pair _ _ p.property
    refine ⟨_,h3_normalizer_l2 A hd hp hu ν hμ hk hcap g (h3LevelOne_conjEquiv g σ hg)
      (h3LevelOne_conjEquiv_apply g σ hg) hm ht,?_⟩
    intro z hz x h
    have hh : x (σ 2) + x (σ 3) < realHeight x / 100 := by
      rcases he with ⟨a,b⟩|⟨a,b⟩
      · rwa [a,b]
      · rwa [a,b,add_comm]
    obtain ⟨h₁,h₂⟩ := h3_perm_tail g σ hg hz hh
    exact ⟨hz.1,h₁,fun hbox => h₂ hbox.2⟩
  choose U hU hcov using aux
  have hs : IntegrableOn F (⋃ i, U i) := integrableOn_finite_iUnion.mpr hU
  apply (((h3_core_l2 A hd hp ν hμ hk hcap).union ht).union hs).mono_set
  intro z hz
  by_cases hb : z ∈ h3SimpleBox
  · by_cases hc : z ∈ h3SimpleCore
    · exact Or.inl (Or.inl hc)
    have h : ¬ ∀ i j : Fin 4, i ≠ j → realHeight (decodeSpin (h3Chart z)) / 100 ≤
        decodeSpin (h3Chart z) i + decodeSpin (h3Chart z) j := fun h => hc ⟨hb,h⟩
    push Not at h
    obtain ⟨i,j,hij,he⟩ := h
    exact Or.inr (mem_iUnion.mpr ⟨⟨(i,j),hij⟩,hcov ⟨(i,j),hij⟩ z hz he⟩)
  exact Or.inl (Or.inr ⟨hz,hb⟩)

theorem h3_half_conjugation :
    ∃ e : bkAppendixH3Subgroup 1 ≃* bkAppendixH3Subgroup 1, ∀ a,
      (e a).val = bkH3HalfTranslation * a.val * bkH3HalfTranslation⁻¹ := by
  let g := bkH3HalfTranslation
  have h (x : BKH3Spin) : g * x * g⁻¹ ∈ bkAppendixH3Subgroup 1 ↔ x ∈ bkAppendixH3Subgroup 1 :=
    bkH3HalfTranslation_conj_mem_iff x
  have hi (a : bkAppendixH3Subgroup 1) : g⁻¹ * a.val * g ∈ bkAppendixH3Subgroup 1 := by
    apply (h _).mp
    rw [show g * (g⁻¹ * a.val * g) * g⁻¹ = a.val by group]
    exact a.property
  refine ⟨{ toFun := fun a => ⟨_,(h _).mpr a.property⟩
            invFun := fun a => ⟨_,hi a⟩
            left_inv := ?_
            right_inv := ?_
            map_mul' := ?_ },fun a => rfl⟩
  · intro a
    apply Subtype.ext
    change g⁻¹ * (g * a.val * g⁻¹) * g = a.val
    group
  · intro a
    apply Subtype.ext
    change g * (g⁻¹ * a.val * g) * g⁻¹ = a.val
    group
  · intro a b
    apply Subtype.ext
    change g * (a.val * b.val) * g⁻¹ = (g * a.val * g⁻¹) * (g * b.val * g⁻¹)
    group

theorem h3_doubled_l2 (A : BisectorCartan) {δ C κ : ℝ}
    (hd : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A) (hp : 1 < δ) (hu : δ < 2)
    (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (hμ : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν)
    (hk : 0 < κ) (hcap : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 4 →
      (ν (bisectorCap x r)).toReal ≤ C*r^κ) :
    IntegrableOn (fun z => psPoissonIntegral δ ν z * psPoissonIntegral δ ν z / z.2 ^ 3)
      {z : BKH3Coordinates | z ∈ bkH3 ∧ ∀ N ∈ chamberFaces, ((N * h3Chart z).trace).re ≤ 0} := by
  have hs := h3_simple_l2 A hd hp hu ν hμ hk hcap
  obtain ⟨e,he⟩ := h3_half_conjugation
  have ht := h3_normalizer_l2 A hd hp hu ν hμ hk hcap bkH3HalfTranslation e he
    h3_simple_chamber_measurable hs
  apply (hs.union ht).mono_set
  intro z hz
  have h := (chamberFaces_closed _ (h3Chart_point hz.1).1).mp hz.2
  rcases le_total 0 (realFace (decodeSpin (h3Chart z)) 0) with h0|h0
  · refine Or.inl ⟨hz.1,fun i => ?_⟩
    by_cases hi : i = 0
    · rwa [hi]
    exact (h i hi).1
  exact Or.inr ⟨hz.1,bkH3Act_mem _ hz.1,bkH3HalfTranslation_faces hz.1 h h0⟩

end Kontorovich.ApollonianLocalGlobal
