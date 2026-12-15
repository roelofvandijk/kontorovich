module

public import Kontorovich.ApollonianLocalGlobal.SpinBandCount
import Kontorovich.ApollonianLocalGlobal.InnerCells
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory

/-- Every index in a spin list accounts for at most two signed elements. -/
private theorem SpinList.indices_of_subset_band {Y : ℝ} (L : SpinList Y)
    (Q : Set BisectorSL2) (hQ : Q ⊆ spinBand Y) :
    ∃ S : Finset ℕ, S ⊆ L.indices ∧ Q.ncard ≤ 2 * S.card ∧
      ∀ i ∈ S, ∃ g ∈ Q, g = bkAppendixSpinEmbedding (L.lift i).val ∨
        g = -bkAppendixSpinEmbedding (L.lift i).val := by
  classical
  let G (i : ℕ) := bkAppendixSpinEmbedding (L.lift i).val
  let S := L.indices.filter fun i => ∃ g ∈ Q, g = G i ∨ g = -G i
  let P (i : ℕ) : Finset BisectorSL2 := {G i, -G i}
  have hfin := (spinBand_finite Y).subset hQ
  have hsub : hfin.toFinset ⊆ S.biUnion P := by
    intro g hg
    have hgQ := (Set.Finite.mem_toFinset hfin).mp hg
    obtain ⟨i, hi, he⟩ := L.covers g (hQ hgQ)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, g, hgQ, he⟩, ?_⟩
    simpa [P] using he
  refine ⟨S, Finset.filter_subset _ _, ?_, fun i hi => (Finset.mem_filter.mp hi).2⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  calc
    _ ≤ (S.biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ i ∈ S, (P i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ S, (2 : ℕ) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [P, Finset.card_singleton] using
        (Finset.card_insert_le (a := G i) (s := ({-G i} : Finset BisectorSL2)))
    _ = 2 * S.card := by simp [Nat.mul_comm]

/-- A fixed pair of caps of positive mass captures a positive proportion of
first-list indices in every radial subannulus of the stated minimum width. -/
theorem spinFirstBand_count (A : BisectorCartan) (δ D κ : ℝ)
    (ν : Measure BisectorSphere)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (cap : CapRate A δ D κ ν)
    (x y : BisectorSphere) (r u : ℝ)
    (hr : 0 ≤ r) (hr₂ : r ≤ 2) (hu : 0 ≤ u) (hu₂ : u ≤ 2)
    (hbr : bisectorCapBoundaryBound ν D κ x r) (hbu : bisectorCapBoundaryBound ν D κ y u)
    (hmx : 0 < (ν (bisectorCap x r)).toReal) (hmy : 0 < (ν (bisectorCap y u)).toReal) :
    ∃ c Y₀ : ℝ, 0 < c ∧ 2 < Y₀ ∧ ∀ Y : ℝ, Y₀ ≤ Y →
      ∀ a b : ℝ, 1 ≤ a → a < b → b ≤ 2 → 1 / 10000 ≤ b-a →
      ∀ L : SpinList Y, ∃ S : Finset ℕ, S ⊆ L.indices ∧ c*Y^δ ≤ (S.card : ℝ) ∧
        ∀ i ∈ S, ∃ g ∈ bisectorShell (bkAppendixH3Subgroup 1) A
          (bisectorCap x r) (bisectorCap y u) bisectorFullArc (a*Y) (b*Y),
          g = bkAppendixSpinEmbedding (L.lift i).val ∨
          g = -bkAppendixSpinEmbedding (L.lift i).val := by
  have hcount := cap.shells (spin_height_finite 1)
  obtain ⟨c, θ, B, T₀, hc, hθ, hθδ, hB, hT₀, _⟩ := cap
  let M := c * (ν (bisectorCap x r)).toReal * (ν (bisectorCap y u)).toReal
  let q := M / 10000
  have hM : 0 < M := by dsimp [M]; positivity
  have hq : 0 < q := by dsimp [q]; positivity
  obtain ⟨W, hW⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop (sub_pos.mpr hθδ)) (16 * B / q)
  let Y₀ := max 3 (max T₀ W)
  have h₀ : 2 < Y₀ := (by norm_num : (2 : ℝ) < 3).trans_le (le_max_left _ _)
  refine ⟨q / 4, Y₀, by positivity, h₀, ?_⟩
  intro Y hY a b ha hab hb hgap L
  have hY₀ : 0 < Y := by linarith only [h₀, hY]
  have hYa : Y ≤ a * Y := by simpa using mul_le_mul_of_nonneg_right ha hY₀.le
  have habY := mul_le_mul_of_nonneg_right hab.le hY₀.le
  have hbY := mul_le_mul_of_nonneg_right hb hY₀.le
  have hT : T₀ ≤ a * Y :=
    ((le_max_left T₀ W).trans (le_max_right 3 (max T₀ W))).trans (hY.trans hYa)
  have hrad : Y ^ δ / 10000 ≤ (b * Y) ^ δ - (a * Y) ^ δ := by
    apply inner_radial_gain Y 10000 (a*Y) (b*Y) δ hY₀ (by norm_num) hδ₁ hYa
    nlinarith only [mul_le_mul_of_nonneg_right hgap hY₀.le]
  have hmain : q * Y ^ δ ≤ M * ((b * Y) ^ δ - (a * Y) ^ δ) := by
    calc
      _ = M * (Y ^ δ / 10000) := by dsimp [q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrad hM.le
  have hbound (t : ℝ) (ht : 0 ≤ t) (htY : t ≤ 2 * Y) : t ^ θ ≤ 4 * Y ^ θ := by
    calc
      _ ≤ (2 * Y) ^ θ := Real.rpow_le_rpow ht htY hθ.le
      _ = (2 : ℝ) ^ θ * Y ^ θ := Real.mul_rpow (by norm_num) hY₀.le
      _ ≤ 4 * Y ^ θ := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hY₀.le _)
        calc
          (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (hθδ.trans hδ₂).le
          _ = 4 := by norm_num [Real.rpow_two]
  have hfast := hW Y (((le_max_right T₀ W).trans (le_max_right 3 (max T₀ W))).trans hY)
  rw [Real.rpow_sub hY₀] at hfast
  have habsorb : (16 * B) * Y ^ θ ≤ q * Y ^ δ := by
    simpa [mul_comm] using
      (div_le_div_iff₀ hq (Real.rpow_pos_of_pos hY₀ θ)).mp hfast
  have hb₀ : 0 ≤ b * Y := hY₀.le.trans (hYa.trans habY)
  have ha₀ : 0 ≤ a * Y := hY₀.le.trans hYa
  have herror : B * ((b * Y) ^ θ + (a * Y) ^ θ) ≤ q * Y ^ δ / 2 := by
    have hsum := mul_le_mul_of_nonneg_left
      (add_le_add (hbound (b*Y) hb₀ hbY) (hbound (a*Y) ha₀ (habY.trans hbY))) hB
    linarith only [hsum, habsorb]
  let Q := bisectorShell (bkAppendixH3Subgroup 1) A
    (bisectorCap x r) (bisectorCap y u) bisectorFullArc (a*Y) (b*Y)
  have hQ : Q ⊆ spinBand Y := fun g hg =>
    ⟨hg.1.1, hYa.trans hg.2, hg.1.2.2.2.2.2.trans_le hbY⟩
  have he := (abs_le.mp (hcount x y r u hr hr₂ hu hu₂ hbr hbu
    (a*Y) (b*Y) hT habY)).1
  change -(B * ((b * Y) ^ θ + (a * Y) ^ θ)) ≤
    (Q.ncard : ℝ) - M * 1 * ((b * Y) ^ δ - (a * Y) ^ δ) at he
  rw [mul_one] at he
  obtain ⟨S, hS, hcard, hsign⟩ := L.indices_of_subset_band Q hQ
  have hcard' : (Q.ncard : ℝ) ≤ 2 * (S.card : ℝ) := by exact_mod_cast hcard
  exact ⟨S, hS, by linarith only [hmain, herror, he, hcard'], hsign⟩

end Kontorovich.ApollonianLocalGlobal
