module

public import Kontorovich.ApollonianLocalGlobal.VarjuCRTGaussian
public import Kontorovich.ApollonianLocalGlobal.VarjuModels
import Mathlib.Tactic.FinCases

/-! Subgroup CRT for the signed generating subgroups of Appendix A. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem varju_signedSubgroup_eq_central_closure (b : Fin 2) :
    varjuSignedSubgroup b = Subgroup.closure
      ({-1, bkAppendixGenerator 0, bkAppendixGenerator (varjuGeneratorIndex b 1)} :
        Set BKGaussianSL2) := by
  rw [varjuSignedSubgroup_eq_closure]
  let a := bkAppendixGenerator 0
  let c := bkAppendixGenerator (varjuGeneratorIndex b 1)
  let H : Subgroup BKGaussianSL2 := Subgroup.closure {a,-a,c,-c}
  let J : Subgroup BKGaussianSL2 := Subgroup.closure {-1,a,c}
  change H = J
  have ha : a ∈ H := Subgroup.subset_closure (by simp)
  have hc : c ∈ H := Subgroup.subset_closure (by simp)
  have hna : -a ∈ H := Subgroup.subset_closure (by simp)
  have hz : (-1 : BKGaussianSL2) ∈ H := by
    simpa only [neg_mul, mul_inv_cancel] using H.mul_mem hna (H.inv_mem ha)
  have hja : a ∈ J := Subgroup.subset_closure (by simp)
  have hjc : c ∈ J := Subgroup.subset_closure (by simp)
  have hjz : (-1 : BKGaussianSL2) ∈ J := Subgroup.subset_closure (by simp)
  have hneg {x : BKGaussianSL2} (hx : x ∈ J) : -x ∈ J := by
    have hh := J.mul_mem hjz hx
    rwa [neg_mul, one_mul] at hh
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hja
    · exact hneg hja
    · exact hjc
    · exact hneg hjc
  · apply (Subgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · exact hz
    · exact ha
    · exact hc

theorem varju_signedSubgroup_crt {I : Type*} [Fintype I] (n : I → ℕ)
    (hn : ∀ i, n i ≠ 0) (hcop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (b : Fin 2) :
    Function.Surjective (subgroupCRTMap (fun i => bkAppendixReduction (n i))
      (varjuSignedSubgroup b)) := by
  rw [varju_signedSubgroup_eq_central_closure]
  refine varju_crt_gaussian_signed n hn hcop _ ?_
  fin_cases b <;> decide

end Kontorovich.ApollonianLocalGlobal
