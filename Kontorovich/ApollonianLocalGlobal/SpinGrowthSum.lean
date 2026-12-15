module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith

public section
namespace Kontorovich.ApollonianLocalGlobal.Growth

open scoped BigOperators

variable {Z : Type} (h : Z → ℝ) (e : Fin 4 → Z → Z)
  (f : Fin 4 → Z → ℝ) (w : Z → ℝ)

/-- Antisymmetric flux on each finite sublevel bounds the total nonnegative weight. -/
theorem converges (hf : ∀ R, {z | h z ≤ R}.Finite)
    (he : ∀ i, Function.Involutive (e i))
    (ha : ∀ i z, f i (e i z) = -f i z)
    (hp : ∀ i z, h z < h (e i z) → 0 ≤ f i z)
    (hw : ∀ z, 0 ≤ w z)
    (hb : ∀ z, 4 < h z → (∑ i, f i z) + w z ≤ 0) : Summable w := by
  classical
  let sublevel := fun R : ℝ => (hf R).toFinset
  have mem_sublevel (R : ℝ) (z : Z) : z ∈ sublevel R ↔ h z ≤ R :=
    Set.Finite.mem_toFinset (hf R)
  have flux_nonneg (R : ℝ) : 0 ≤ ∑ z ∈ sublevel R, ∑ i, f i z := by
    rw [Finset.sum_comm]
    refine Finset.sum_nonneg fun i _ => ?_
    let s := sublevel R
    have interior : ∑ z ∈ s.filter (fun z => e i z ∈ s), f i z = 0 := by
      refine Finset.sum_involution (fun z _ => e i z) ?_ ?_ ?_ ?_
      · intro z hz
        rw [ha i z, add_neg_cancel]
      · intro z hz hne hfixed
        have hanti := ha i z
        rw [hfixed] at hanti
        exact hne (by linarith)
      · intro z hz
        obtain ⟨hz, hez⟩ := Finset.mem_filter.mp hz
        exact Finset.mem_filter.mpr ⟨hez, by rwa [he i z]⟩
      · intro z hz
        exact he i z
    change 0 ≤ ∑ z ∈ s, f i z
    rw [← Finset.sum_filter_add_sum_filter_not s (fun z => e i z ∈ s) (f i),
      interior, zero_add]
    refine Finset.sum_nonneg fun z hz => hp i z ?_
    obtain ⟨hz, hez⟩ := Finset.mem_filter.mp hz
    exact ((mem_sublevel R z).mp hz).trans_lt
      (lt_of_not_ge (fun hle => hez ((mem_sublevel R (e i z)).mpr hle)))
  let total := fun z : Z => (∑ i, f i z) + w z
  refine summable_of_sum_le hw (c := ∑ z ∈ sublevel 4, total z) fun t => ?_
  let heights := insert (4 : ℝ) (t.image h)
  let R := heights.max' ⟨4, Finset.mem_insert_self _ _⟩
  have hR : 4 ≤ R := heights.le_max' 4 (Finset.mem_insert_self _ _)
  have hsmall : sublevel 4 ⊆ sublevel R := fun z hz =>
    (mem_sublevel R z).mpr (((mem_sublevel 4 z).mp hz).trans hR)
  have ht : t ⊆ sublevel R := fun z hz =>
    (mem_sublevel R z).mpr
      (heights.le_max' (h z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem h hz)))
  have hlarge : ∑ z ∈ sublevel R \ sublevel 4, total z ≤ 0 := by
    refine Finset.sum_nonpos fun z hz => hb z ?_
    exact lt_of_not_ge (fun hle => (Finset.mem_sdiff.mp hz).2 ((mem_sublevel 4 z).mpr hle))
  have htotal : ∑ z ∈ sublevel R, total z ≤ ∑ z ∈ sublevel 4, total z := by
    rw [← Finset.sum_sdiff hsmall]
    exact add_le_of_nonpos_left hlarge
  calc
    ∑ z ∈ t, w z ≤ ∑ z ∈ sublevel R, w z :=
      Finset.sum_le_sum_of_subset_of_nonneg ht (fun z _ _ => hw z)
    _ ≤ ∑ z ∈ sublevel R, total z := by
      simp only [total, Finset.sum_add_distrib]
      exact le_add_of_nonneg_left (flux_nonneg R)
    _ ≤ ∑ z ∈ sublevel 4, total z := htotal

/-- Positive divergence is incompatible with absolute summability of the flux. -/
theorem diverges [Nonempty Z] (he : ∀ i, Function.Involutive (e i))
    (ha : ∀ i z, f i (e i z) = -f i z)
    (hb : ∀ i z, |f i z| ≤ w z)
    (hp : ∀ z, 0 < ∑ i, f i z) : ¬ Summable w := by
  intro hs
  have hf (i : Fin 4) : Summable (f i) :=
    hs.of_norm_bounded (fun z => by simpa only [Real.norm_eq_abs] using hb i z)
  have hzero (i : Fin 4) : ∑' z, f i z = 0 := by
    have hneg : (∑' z, f i z) = -(∑' z, f i z) := calc
      (∑' z, f i z) = ∑' z, f i (e i z) := ((he i).toPerm (e i) |>.tsum_eq (f i)).symm
      _ = ∑' z, -f i z := tsum_congr (ha i)
      _ = -(∑' z, f i z) := tsum_neg
    linarith
  have hsum : Summable (fun z => ∑ i, f i z) :=
    summable_sum (fun i _ => hf i)
  have htotal : ∑' z, ∑ i, f i z = 0 := by
    rw [Summable.tsum_finsetSum (fun i _ => hf i)]
    simp only [hzero, Finset.sum_const_zero]
  let z : Z := Classical.choice inferInstance
  have hpositive := hsum.tsum_pos (fun z => (hp z).le) z (hp z)
  exact (ne_of_gt hpositive) htotal

end Kontorovich.ApollonianLocalGlobal.Growth
