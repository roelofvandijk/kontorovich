module

public import Kontorovich.ApollonianLocalGlobal.LabelTransfer

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

/-- For each output label, one ensemble per dyadic shell and residue class, fixed before the cutoff N.
This does not assume a mod-24 characterization of admissibility. -/
abbrev Family := ℕ → Fin 24 → Window

def residue24 (n : ℕ) : Fin 24 := ⟨n % 24, Nat.mod_lt _ (by decide)⟩

def selectWindow (F : Family) (n : ℕ) : Window :=
  F n.log2 (residue24 n)

open scoped Classical

/-- All admissible targets on one complete half-open dyadic shell and residue. -/
noncomputable def shell (B : Set ℤ) (k : ℕ) (r : Fin 24) : Finset ℕ :=
  (candidates B (2 ^ (k+1) - 1)).filter fun n => n.log2 = k ∧ residue24 n = r

/-- A bound for complete shells controls every cutoff, including a partial
last shell. Each full shell is charged once per residue. -/
theorem sum_from_shells (B : Set ℤ) (F : Family) (f : Window → ℕ → ℝ)
    (hf : ∀ W n, 0 ≤ f W n) (β D : ℝ) (hβ : 0 < β) (hD : 0 < D)
    (h : ∀ k r, (∑ n ∈ shell B k r, f (F k r) n) ≤ D * ((2:ℝ)^k) ^ β)
    (N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ candidates B N, f (selectWindow F n) n) ≤
      (24 * D / ((2:ℝ)^β - 1) * (2:ℝ)^β) * (N:ℝ)^β := by
  let T (k : ℕ) := ((2:ℝ)^k) ^ β
  let c := 24 * D / ((2:ℝ)^β - 1)
  have h2 := Real.one_lt_rpow (by norm_num : (1:ℝ) < 2) hβ
  have hc : 0 < c := div_pos (by positivity) (sub_pos.mpr h2)
  have step (k : ℕ) : T (k+1) = T k * (2:ℝ)^β := by
    unfold T
    rw [pow_succ, Real.mul_rpow (by positivity) (by norm_num)]
  have hn0 : N ≠ 0 := by omega
  have maps : ∀ n ∈ candidates B N, n.log2 ∈ Finset.range (N.log2+1) := by
    intro n hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le ((Nat.le_log2 hn0).mpr
      (((Nat.le_log2 (by omega : n ≠ 0)).mp le_rfl).trans hu)))
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  calc
    _ ≤ ∑ k ∈ Finset.range (N.log2+1), c * (T (k+1) - T k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      let S := (candidates B N).filter (fun n => n.log2 = k)
      rw [← Finset.sum_fiberwise S residue24]
      calc
        _ ≤ ∑ _r : Fin 24, D * T k := by
          refine Finset.sum_le_sum fun r _ => ?_
          have sub : S.filter (fun n => residue24 n = r) ⊆ shell B k r := by
            intro n hn
            obtain ⟨hn,hr⟩ := Finset.mem_filter.mp hn
            obtain ⟨hn,hk⟩ := Finset.mem_filter.mp hn
            obtain ⟨hi,ha⟩ := Finset.mem_filter.mp hn
            have hl := (Finset.mem_Icc.mp hi).1
            have hu := (Nat.log2_lt (by omega : n ≠ 0) (k := k+1)).mp (by omega)
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨hl, by omega⟩,ha⟩, hk, hr⟩
          refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub
            (f := fun n => f (selectWindow F n) n) (fun n _ _ => hf _ _)) ?_
          refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) (h k r)
          intro n hn
          obtain ⟨hk,hr⟩ := (Finset.mem_filter.mp hn).2
          simp only [selectWindow, hk, hr]
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat, step, c]
          have hn := ne_of_gt (sub_pos.mpr h2)
          field_simp
    _ = c * (T (N.log2+1) - T 0) := by rw [← Finset.mul_sum, Finset.sum_range_sub]
    _ ≤ c * (T N.log2 * (2:ℝ)^β) := by
      rw [step]
      exact mul_le_mul_of_nonneg_left (sub_le_self _ (by unfold T; positivity)) hc.le
    _ ≤ _ := by
      have hh : T N.log2 ≤ (N:ℝ)^β := by
        apply Real.rpow_le_rpow (by positivity) _ hβ.le
        exact_mod_cast (Nat.le_log2 hn0).mp le_rfl
      rw [mul_comm (T N.log2), ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hh (by positivity)

end Kontorovich.ApollonianLocalGlobal
