module

public import Kontorovich.ApollonianLocalGlobal.InnerCells
public import Kontorovich.ApollonianLocalGlobal.SpinBandCount
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.EquivFin

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped BigOperators

/-- Enumerate one inner cell for each first index and each pair of cap centers.
Disjointness holds within each first index, and the angular masses multiply. -/
theorem exists_spin_net_product (A : BisectorCartan) (ν : Measure BisectorSphere)
    (S : Finset ℕ) (P Q : ℕ → Finset BisectorSphere) (ρ : BisectorSphere → ℝ)
    (l b : ℕ → BisectorSphere → BisectorSphere → ℝ) (m B : ℝ) (hm : 0 ≤ m)
    (hP : ∀ i ∈ S, (↑(P i) : Set BisectorSphere).PairwiseDisjoint (fun x => bisectorCap x (ρ x)))
    (hQ : ∀ i ∈ S, (↑(Q i) : Set BisectorSphere).PairwiseDisjoint (fun x => bisectorCap x (ρ x)))
    (hmP : ∀ i ∈ S, m ≤ ∑ x ∈ P i, (ν (bisectorCap x (ρ x))).toReal)
    (hmQ : ∀ i ∈ S, m ≤ ∑ x ∈ Q i, (ν (bisectorCap x (ρ x))).toReal)
    (hBP : ∀ i ∈ S, ((P i).card : ℝ) ≤ B)
    (hBQ : ∀ i ∈ S, ((Q i).card : ℝ) ≤ B) :
    ∃ T : Finset ℕ, ∃ V : ℕ → InnerCell ℕ,
      (∀ j ∈ T, (V j).first ∈ S ∧ (V j).left ∈ P (V j).first ∧ (V j).right ∈ Q (V j).first ∧
        (V j).r = ρ (V j).left ∧ (V j).u = ρ (V j).right ∧ (V j).arc = bisectorFullArc ∧
        (V j).lo = l (V j).first (V j).left (V j).right ∧
        (V j).hi = b (V j).first (V j).left (V j).right) ∧
      (∀ i ∈ S, ∀ x ∈ P i, ∀ y ∈ Q i, ∃ j ∈ T, V j = ⟨i, x, y, ρ x, ρ y,
        l i x y, b i x y⟩) ∧
      (↑T : Set ℕ).PairwiseDisjoint (fun j => (V j).points A) ∧
      (S.card : ℝ) * m ^ 2 ≤ ∑ j ∈ T, (V j).angular ν ∧
      (T.card : ℝ) ≤ (S.card : ℝ) * B ^ 2 := by
  classical
  let D := S.sigma (fun i => P i ×ˢ Q i)
  let e := D.equivFin
  let center (j : ℕ) : Σ _ : ℕ, BisectorSphere × BisectorSphere :=
    if hj : j < D.card then (e.symm ⟨j, hj⟩).val else ⟨0, A.left 1, A.right 1⟩
  have hcenter (j : Fin D.card) : center j = (e.symm j).val := by
    simp [center, j.isLt]
  let T := Finset.range D.card
  let V (j : ℕ) : InnerCell ℕ :=
    let p := center j
    ⟨p.1, p.2.1, p.2.2, ρ p.2.1, ρ p.2.2,
      l p.1 p.2.1 p.2.2, b p.1 p.2.1 p.2.2⟩
  have hcenters {j : ℕ} (hj : j ∈ T) :
      (center j).1 ∈ S ∧ (center j).2.1 ∈ P (center j).1 ∧ (center j).2.2 ∈ Q (center j).1 := by
    let j' : Fin D.card := ⟨j, Finset.mem_range.mp hj⟩
    have hmem : center j ∈ D := by
      change center j'.val ∈ D
      rw [hcenter]
      exact (e.symm j').property
    obtain ⟨hS, hPQ⟩ := Finset.mem_sigma.mp hmem
    exact ⟨hS, Finset.mem_product.mp hPQ⟩
  have hinj {j k : ℕ} (hj : j ∈ T) (hk : k ∈ T) (h : center j = center k) : j = k := by
    let j' : Fin D.card := ⟨j, Finset.mem_range.mp hj⟩
    let k' : Fin D.card := ⟨k, Finset.mem_range.mp hk⟩
    have he : (e.symm j').val = (e.symm k').val := by
      rw [← hcenter j', ← hcenter k']
      exact h
    exact congrArg Fin.val (e.symm.injective (Subtype.ext he))
  have hpoint {j : ℕ} {g : ℕ × BisectorSL2} (hg : g ∈ (V j).points A) :
      g.1 = (center j).1 ∧ A.left g.2 ∈ bisectorCap (center j).2.1 (ρ (center j).2.1) ∧
        sphereNeg (A.right g.2) ∈ bisectorCap (center j).2.2 (ρ (center j).2.2) := by
    obtain ⟨hfirst, hsecond⟩ := Finset.mem_product.mp hg
    have hr := (Set.Finite.mem_toFinset _).mp hsecond
    exact ⟨Finset.mem_singleton.mp hfirst, hr.1.2.2.1, hr.1.2.2.2.1⟩
  let mass (x : BisectorSphere) := (ν (bisectorCap x (ρ x))).toReal
  refine ⟨T, V, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hS, hPj, hQj⟩ := hcenters hj
    exact ⟨hS, hPj, hQj, rfl, rfl, rfl, rfl, rfl⟩
  · intro i hi x hx y hy
    let d : D := ⟨⟨i, x, y⟩, Finset.mem_sigma.mpr ⟨hi, Finset.mem_product.mpr ⟨hx, hy⟩⟩⟩
    refine ⟨e d, Finset.mem_range.mpr (e d).isLt, ?_⟩
    have hc : center (e d) = ⟨i, x, y⟩ := by rw [hcenter, Equiv.symm_apply_apply]
    simp [V, hc]
  · intro j hj k hk hjk
    apply Finset.disjoint_left.mpr
    intro g hg hg'
    obtain ⟨hij, hxj, hyj⟩ := hcenters hj
    obtain ⟨hik, hxk, hyk⟩ := hcenters hk
    obtain ⟨hgj, hgx, hgy⟩ := hpoint hg
    obtain ⟨hgk, hgx', hgy'⟩ := hpoint hg'
    have hfirst : (center j).1 = (center k).1 := hgj.symm.trans hgk
    by_cases hleft : (center j).2.1 = (center k).2.1
    · have hright : (center j).2.2 ≠ (center k).2.2 := by
        intro he
        exact hjk (hinj hj hk (Sigma.ext hfirst (heq_of_eq (Prod.ext hleft he))))
      have hkQ : (center k).2.2 ∈ Q (center j).1 := hfirst.symm ▸ hyk
      exact Set.disjoint_left.mp (hQ _ hij hyj hkQ hright) hgy hgy'
    · have hkP : (center k).2.1 ∈ P (center j).1 := hfirst.symm ▸ hxk
      exact Set.disjoint_left.mp (hP _ hij hxj hkP hleft) hgx hgx'
  · calc
      (S.card : ℝ) * m ^ 2 = ∑ i ∈ S, m ^ 2 := by simp
      _ ≤ ∑ i ∈ S, (∑ x ∈ P i, mass x) * (∑ y ∈ Q i, mass y) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_two]
        exact mul_le_mul (hmP i hi) (hmQ i hi) hm (hm.trans (hmP i hi))
      _ = ∑ d ∈ D, mass d.2.1 * mass d.2.2 := by
        dsimp only [D]
        rw [Finset.sum_sigma]
        apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.sum_product, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mul_sum]
      _ = ∑ d : D, mass d.val.2.1 * mass d.val.2.2 :=
        (Finset.sum_coe_sort D (fun d => mass d.2.1 * mass d.2.2)).symm
      _ = ∑ j : Fin D.card, (V j).angular ν := by
        symm
        apply Fintype.sum_equiv e.symm
        intro j
        simp [V, InnerCell.angular, InnerCell.arc, hcenter, mass, bisectorFullArc]
      _ = ∑ j ∈ T, (V j).angular ν := Fin.sum_univ_eq_sum_range (fun j => (V j).angular ν) D.card
  · dsimp only [T, D]
    rw [Finset.card_range, Finset.card_sigma, Nat.cast_sum]
    simp only [Finset.card_product, Nat.cast_mul]
    calc
      (∑ i ∈ S, ((P i).card : ℝ) * ((Q i).card : ℝ)) ≤ ∑ i ∈ S, B ^ 2 := by
        apply Finset.sum_le_sum
        intro i hi
        rw [pow_two]
        exact mul_le_mul (hBP i hi) (hBQ i hi) (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans (hBP i hi))
      _ = _ := by simp

end Kontorovich.ApollonianLocalGlobal
