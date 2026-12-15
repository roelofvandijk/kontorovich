module
public import Kontorovich.ApollonianLocalGlobal.H3Order
import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Function.Jacobian

/-! Sullivan §5. Transfer the integral from a region covering the quotient
to an arbitrary measurable fundamental set. Uniqueness concerns orbit points,
so no freeness assumption on the signed action is needed. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ENNReal Function

theorem h3_fundamental_lintegral_le {Γ : Subgroup BKH3Spin} [Countable Γ]
    {D R : Set BKH3Coordinates} (hD : bkH3FundamentalDomain Γ D)
    (hR : MeasurableSet R) (hcover : ∀ z ∈ bkH3, ∃ g : Γ, bkH3Act g.val z ∈ R)
    (F : BKH3Coordinates → ℝ≥0∞)
    (hmove : ∀ (g : Γ) (S : Set BKH3Coordinates), MeasurableSet S → S ⊆ bkH3 →
      MeasurableSet (bkH3Act g.val '' S) ∧
        (∫⁻ z in bkH3Act g.val '' S, F z) = ∫⁻ z in S, F z) :
    (∫⁻ z in D, F z) ≤ ∫⁻ z in R, F z := by
  classical
  obtain ⟨g,hg⟩ := exists_surjective_nat Γ
  let good (z : BKH3Coordinates) := ∃! w, w ∈ D ∧ ∃ a : Γ, bkH3Act a.val z = w
  have hh : MeasurableSet bkH3 := measurableSet_lt measurable_const measurable_snd
  have ha : ∀ᵐ z ∂volume, z ∈ bkH3 → good z := (ae_restrict_iff' hh).mp hD.2.2
  obtain ⟨N,hN,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  let A (i : ℕ) := (D \ N) ∩ bkH3Act (g i).val ⁻¹' R
  let S := disjointed A
  let T (i : ℕ) := bkH3Act (g i).val '' S i
  have sub (i : ℕ) : S i ⊆ A i := disjointed_subset A i
  have ms : ∀ i, MeasurableSet (S i) := MeasurableSet.disjointed fun i =>
    (hD.1.diff hm).inter ((measurable_bkH3Act _ ) hR)
  have he (i : ℕ) : MeasurableSet (T i) ∧ (∫⁻ z in T i, F z) = ∫⁻ z in S i, F z :=
    hmove (g i) _ (ms i) fun z hz => hD.2.1 (sub i hz).1.1
  have hd : Pairwise (Disjoint on T) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro w ⟨x,hx,rfl⟩ ⟨y,hy,hyx⟩
    have ax := (sub i hx).1
    have ay := (sub j hy).1
    have hgood : good x := by
      by_contra hb
      exact ax.2 (hN (show ¬ (x ∈ bkH3 → good x) from fun h => hb (h (hD.2.1 ax.1))))
    have eq : x = y := by
      apply ExistsUnique.unique hgood
      · exact ⟨ax.1,1,bkH3Act_one (hD.2.1 ax.1)⟩
      refine ⟨ay.1,(g j)⁻¹ * g i,?_⟩
      change bkH3Act ((g j).val⁻¹ * (g i).val) x = y
      rw [bkH3Act_mul _ _ (hD.2.1 ax.1), ← hyx, ← bkH3Act_mul _ _ (hD.2.1 ay.1),
        inv_mul_cancel, bkH3Act_one (hD.2.1 ay.1)]
    exact Set.disjoint_left.mp (disjoint_disjointed A hij) hx (eq.symm ▸ hy)
  have hc : D ≤ᵐ[volume] ⋃ i, S i := by
    change D ≤ᵐ[volume] ⋃ i, disjointed A i
    rw [iUnion_disjointed]
    have hn' : ∀ᵐ z ∂volume, z ∉ N := ae_iff.mpr (by simpa using hn)
    filter_upwards [hn'] with z hz
    intro h
    obtain ⟨a,ha⟩ := hcover z (hD.2.1 h)
    obtain ⟨i,rfl⟩ := hg a
    exact Set.mem_iUnion.mpr ⟨i,⟨h,hz⟩,ha⟩
  have ht : (⋃ i, T i) ⊆ R := by
    refine Set.iUnion_subset fun i => ?_
    rintro _ ⟨x,hx,rfl⟩
    exact (sub i hx).2
  calc
    _ ≤ ∫⁻ z in ⋃ i, S i, F z := lintegral_mono' (Measure.restrict_mono_ae hc) le_rfl
    _ = ∑' i, ∫⁻ z in S i, F z := lintegral_iUnion ms (disjoint_disjointed A) F
    _ = ∑' i, ∫⁻ z in T i, F z := tsum_congr fun i => (he i).2.symm
    _ = ∫⁻ z in ⋃ i, T i, F z := (lintegral_iUnion (fun i => (he i).1) hd F).symm
    _ ≤ _ := lintegral_mono' (Measure.restrict_mono_set _ ht) le_rfl

end Kontorovich.ApollonianLocalGlobal
