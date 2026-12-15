module

public import Kontorovich.ApollonianLocalGlobal.VarjuProduct
public import Mathlib.Data.Fintype.Defs
public import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.GroupTheory.OrderOfElement

/-! Subgroup CRT for the periodic generators and the common central sign in Appendix A. -/
public section
namespace Kontorovich.ApollonianLocalGlobal

variable {I G : Type*} [Fintype I] [Group G] {K : I → Type*} [∀ i, Group (K i)]

/-- A power of a generator realizes that generator in one component and the identity elsewhere. -/
private theorem varju_crt_isolate_power (ρ : ∀ i, G →* K i) (n : I → ℕ)
    (hn : ∀ i, n i ≠ 0) (hcop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (x : G) (hx : ∀ i, (ρ i x) ^ n i = 1) (i : I) :
    ∃ k : ℕ, ∀ j, ρ j (x^k) = @Pi.mulSingle I K _ (Classical.decEq I) i (ρ i x) j := by
  classical
  let a (j : I) := if j = i then 1 else 0
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a n Finset.univ
    (fun j _ => hn j) (fun j _ l _ h => hcop j l h)
  refine ⟨k, fun j => ?_⟩
  have he := pow_eq_pow_of_modEq (hk j (Finset.mem_univ _)) (hx j)
  rw [map_pow, he]
  by_cases h : j = i
  · subst j
    simp [a]
  · simp [a, h]

/-- A sign already generated in every odd component can be supported at the
unique even component by correcting the other coordinates of the global sign. -/
theorem varju_subgroup_crt_surjective (ρ : ∀ i, G →* K i) (n : I → ℕ)
    (hn : ∀ i, n i ≠ 0) (hcop : ∀ i j, i ≠ j → (n i).Coprime (n j))
    (S : Set G) (z : G) (hperiod : ∀ x ∈ S, ∀ i, (ρ i x)^n i = 1)
    (hsign : ∀ i, ¬ 2 ∣ n i → ρ i z ∈ (Subgroup.closure S).map (ρ i)) :
    Function.Surjective (subgroupCRTMap ρ (Subgroup.closure (insert z S))) := by
  classical
  let H := Subgroup.closure (insert z S)
  let A := Subgroup.closure S
  let π : G →* (∀ i, K i) := MonoidHom.pi ρ
  let J := H.map π
  have hAS : A ≤ H := Subgroup.closure_mono (Set.subset_insert z S)
  have hu (i : I) {x : K i} (hx : x ∈ A.map (ρ i)) : Pi.mulSingle i x ∈ J := by
    have hc : A.map (ρ i) ≤ J.comap (MonoidHom.mulSingle K i) := by
      change (Subgroup.closure S).map (ρ i) ≤ _
      rw [MonoidHom.map_closure]
      apply (Subgroup.closure_le _).mpr
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨k, hk⟩ := varju_crt_isolate_power ρ n hn hcop a (hperiod a ha) i
      exact ⟨a^k, H.pow_mem (hAS (Subgroup.subset_closure ha)) k, funext hk⟩
    exact hc hx
  have hz (i : I) : Pi.mulSingle i (ρ i z) ∈ J := by
    by_cases hi : 2 ∣ n i
    · let y (j : I) : K j := if j = i then 1 else ρ j z
      have hy : y ∈ J := by
        apply Subgroup.pi_mem_of_mulSingle_mem y
        intro j
        by_cases hj : j = i
        · subst j
          simp [y]
        · have ho : ¬ 2 ∣ n j := by
            intro hd
            have hh := Nat.dvd_gcd hd hi
            rw [(hcop j i hj).gcd_eq_one] at hh
            exact (by decide : ¬ (2 : ℕ) ∣ 1) hh
          simpa [y, hj] using hu j (hsign j ho)
      have hπz : π z ∈ J := ⟨z, Subgroup.subset_closure (by simp), rfl⟩
      have he : π z * y⁻¹ = Pi.mulSingle i (ρ i z) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [π, y]
        · simp [π, y, hj]
      exact he ▸ J.mul_mem hπz (J.inv_mem hy)
    · exact hu i (hsign i hi)
  have hc (i : I) : H.map (ρ i) ≤ J.comap (MonoidHom.mulSingle K i) := by
    change (Subgroup.closure (insert z S)).map (ρ i) ≤ _
    rw [MonoidHom.map_closure]
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨a, ha, rfl⟩
    rw [Set.mem_insert_iff] at ha
    rcases ha with rfl | ha
    · exact hz i
    · exact hu i ⟨a, Subgroup.subset_closure ha, rfl⟩
  intro v
  let x (i : I) : K i := v i
  have hx : x ∈ J :=
    Subgroup.pi_mem_of_mulSingle_mem x (fun i => hc i (v i).property)
  obtain ⟨a, ha, he⟩ := hx
  exact ⟨⟨a, ha⟩, funext fun i => Subtype.ext (congrFun he i)⟩

end Kontorovich.ApollonianLocalGlobal
