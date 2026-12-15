module
public import Kontorovich.ApollonianLocalGlobal.VarjuCRTModels
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Data.Nat.Factorization.Basic

/-! Varjú Lemmas A.3 and A.4. Simultaneously lift every factor of the
local factorizations. The ambient matrix image need not be assumed to
be a product. Congruence at all prime powers detects matrix equality. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Classical
open Matrix

abbrev varjuLocalImage (q : ℕ) (b : Fin 2) :=
  (varjuSignedSubgroup b).map (bkAppendixReduction q)

private theorem varju_reduction_ext {I : Type*} [Fintype I] (q : ℕ) (n : I → ℕ)
    (hc : Pairwise fun i j => (n i).Coprime (n j)) (he : q = ∏ i, n i)
    (g h : BKGaussianSL2) (hl : ∀ i, bkAppendixReduction (n i) g = bkAppendixReduction (n i) h) :
    bkAppendixReduction q g = bkAppendixReduction q h := by
  apply SpecialLinearGroup.ext
  intro j k
  change Ideal.Quotient.mk (bkGaussianLevelIdeal q) (g j k) =
    Ideal.Quotient.mk _ (h j k)
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem,bkGaussianLevelIdeal,he,
    ← Ideal.iInf_span_singleton_natCast (R := GaussianInt) hc,Ideal.mem_iInf]
  intro i
  apply (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp
  exact congrArg (fun x : SpecialLinearGroup (Fin 2) (BKGaussianResidue (n i)) => x j k) (hl i)

private theorem varju_large_local {p m : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) (hm : 0 < m)
    (g : BKGaussianSL2) :
    ∃ a : Fin (2*10^13) → SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m)),
      (∀ j, a j ∈ alternatingSubgroups (10^13) (varjuLocalImage (p^m) 0)
        (varjuLocalImage (p^m) 1) j) ∧ (List.ofFn a).prod = bkAppendixReduction (p^m) g := by
  let : Fact p.Prime := ⟨hp⟩
  let q := p^m
  have hs (b : Fin 2) : Subgroup.closure
      ({bkAppendixReduction q (bkAppendixGenerator 0),
        bkAppendixReduction q (bkAppendixGenerator (varjuGeneratorIndex b 1))} :
        Set (SpecialLinearGroup (Fin 2) (BKGaussianResidue q))) ≤ varjuLocalImage q b := by
    apply (Subgroup.closure_le _).mpr
    intro x hx
    rw [varjuLocalImage,varju_signedSubgroup_eq_central_closure]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ⟨_,Subgroup.subset_closure (by simp),rfl⟩
    · exact ⟨_,Subgroup.subset_closure (by simp),rfl⟩
  obtain ⟨a,ha,he⟩ := varju_gaussian_prime_power_product hp₅ hm (bkAppendixReduction q g)
  refine ⟨a,?_,he⟩
  intro j
  specialize ha j
  unfold alternatingSubgroups at ha ⊢
  split at ha <;> rename_i h
  · rw [ite_eq_left h]
    exact hs 0 ha
  · rw [ite_eq_right h]
    exact hs 1 ha

private theorem varju_product_of_local (q k : ℕ) [NeZero q] (g : BKGaussianSL2)
    (hlocal : ∀ p : ℕ, p.Prime → ∀ m : ℕ, 0 < m →
      ∃ a : Fin (2*k) → SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m)),
        (∀ j, a j ∈ alternatingSubgroups k (varjuLocalImage (p^m) 0)
          (varjuLocalImage (p^m) 1) j) ∧ (List.ofFn a).prod = bkAppendixReduction (p^m) g) :
    ∃ a : Fin (2*k) → BKGaussianSL2, (∀ j, a j ∈ alternatingSubgroups k
      (varjuSignedSubgroup 0) (varjuSignedSubgroup 1) j) ∧
        bkAppendixReduction q (List.ofFn a).prod = bkAppendixReduction q g := by
  let n (p : q.primeFactors) := (p:ℕ)^q.factorization p
  have hp (p : q.primeFactors) : (p:ℕ).Prime := (Nat.mem_primeFactors.mp p.property).1
  have hn (p : q.primeFactors) : n p ≠ 0 := pow_ne_zero _ (hp p).ne_zero
  have hc : Pairwise fun i j => (n i).Coprime (n j) := by
    intro i j hij
    exact Nat.coprime_pow_primes _ _ (hp i) (hp j) (fun h => hij (Subtype.ext h))
  let ρ (p : q.primeFactors) := bkAppendixReduction (n p)
  let H := alternatingSubgroups k (varjuSignedSubgroup 0) (varjuSignedSubgroup 1)
  have hs (j : Fin (2*k)) : Function.Surjective (subgroupCRTMap ρ (H j)) := by
    let P (A : Subgroup BKGaussianSL2) := Function.Surjective (subgroupCRTMap ρ A)
    change P (H j)
    by_cases hj : j.val % 2 = 0
    · have he : H j = varjuSignedSubgroup 0 := ite_eq_left hj
      rw [he]
      exact varju_signedSubgroup_crt n hn (fun _ _ h => hc h) 0
    · have he : H j = varjuSignedSubgroup 1 := ite_eq_right hj
      rw [he]
      exact varju_signedSubgroup_crt n hn (fun _ _ h => hc h) 1
  have hx (p : q.primeFactors) : ∃ a : Fin (2*k) →
      SpecialLinearGroup (Fin 2) (BKGaussianResidue (n p)),
      (∀ j, a j ∈ (H j).map (ρ p)) ∧ (List.ofFn a).prod = ρ p g := by
    have hm := ((hp p).dvd_iff_one_le_factorization (NeZero.ne q)).mp
      (Nat.mem_primeFactors.mp p.property).2.1
    obtain ⟨a,ha,he⟩ := hlocal p (hp p) _ hm
    refine ⟨a,?_,he⟩
    intro j
    specialize ha j
    unfold H alternatingSubgroups
    unfold alternatingSubgroups at ha
    split at ha <;> rename_i h <;> simpa only [h,ite_true,ite_false] using ha
  obtain ⟨a,ha,he⟩ := (orderedSubgroupProduct_crt_iff ρ H hs (fun i => ρ i g)).mpr hx
  exact ⟨a,ha,varju_reduction_ext q n hc (Nat.prod_primeFactors_coe_pow_factorization
    (NeZero.ne q)) _ _ he⟩

/-- A.3 from the two small-prime cases of A.4. At the bad primes
the product is required only on the image of the Appendix group. -/
theorem varju_signed_product_of_small
    (small : ∀ p : ℕ, p = 2 ∨ p = 3 → ∀ m : ℕ, 0 < m →
      ∀ g ∈ bkAppendixGroup,
      ∃ a : Fin (2*10^13) → SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m)),
        (∀ j, a j ∈ alternatingSubgroups (10^13) (varjuLocalImage (p^m) 0)
          (varjuLocalImage (p^m) 1) j) ∧ (List.ofFn a).prod = bkAppendixReduction (p^m) g)
    (q : ℕ) [NeZero q] (y : BKAppendixQuotient q) :
    ∃ a : Fin (2*10^13) → BKAppendixQuotient q,
      (∀ j, a j ∈ alternatingSubgroups (10^13) (varjuSignedAt q 0) (varjuSignedAt q 1) j) ∧
      (List.ofFn a).prod = y := by
  obtain ⟨g,hg,hgy⟩ := y.property
  obtain ⟨a,ha,he⟩ := varju_product_of_local q (10^13) g (by
    intro p hp m hm
    by_cases h : p = 2 ∨ p = 3
    · exact small p h m hm g hg
    · have hp₅ : 5 ≤ p := by
        have h4 : p ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) hp
        have := hp.two_le
        omega
      exact varju_large_local hp hp₅ hm g)
  suffices lift : ∀ (k : ℕ) (f : Fin (2*k) → BKGaussianSL2),
      (∀ j, f j ∈ alternatingSubgroups k (varjuSignedSubgroup 0) (varjuSignedSubgroup 1) j) →
      bkAppendixReduction q (List.ofFn f).prod = bkAppendixReduction q g →
      ∃ b : Fin (2*k) → BKAppendixQuotient q,
        (∀ j, b j ∈ alternatingSubgroups k (varjuSignedAt q 0) (varjuSignedAt q 1) j) ∧
        (List.ofFn b).prod = y from lift (10^13) a ha he
  clear he ha a
  intro k a ha he
  have hg' (j) : a j ∈ bkAppendixGroup := by
    specialize ha j
    unfold alternatingSubgroups at ha
    split at ha
    · exact varjuSignedSubgroup_le 0 ha
    · exact varjuSignedSubgroup_le 1 ha
  let b (j) : bkAppendixGroup := ⟨a j,hg' j⟩
  let ρ := (bkAppendixReduction q).subgroupMap bkAppendixGroup
  refine ⟨fun j => ρ (b j),?_,?_⟩
  · intro j
    specialize ha j
    unfold alternatingSubgroups at ha ⊢
    split at ha <;> rename_i hh
    · rw [ite_eq_left hh]
      exact ⟨b j,ha,rfl⟩
    · rw [ite_eq_right hh]
      exact ⟨b j,ha,rfl⟩
  · apply Subtype.ext
    have hh := map_list_prod (BKAppendixQuotient q).subtype (List.ofFn (fun j => ρ (b j)))
    rw [← List.ofFn_comp'] at hh
    have hmap := map_list_prod (bkAppendixReduction q) (List.ofFn a)
    rw [← List.ofFn_comp', he, hgy] at hmap
    exact Eq.trans hh hmap.symm

theorem varju_gap_of_small
    (small : ∀ p : ℕ, p = 2 ∨ p = 3 → ∀ m : ℕ, 0 < m →
      ∀ g ∈ bkAppendixGroup,
      ∃ a : Fin (2*10^13) → SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m)),
        (∀ j, a j ∈ alternatingSubgroups (10^13) (varjuLocalImage (p^m) 0)
          (varjuLocalImage (p^m) 1) j) ∧ (List.ofFn a).prod = bkAppendixReduction (p^m) g) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (q : ℕ) [NeZero q], HasDirichletGap (bkAppendixGeneratorsAt q) ε := by
  exact appendix_gap_of_signed_products (10^13) (by decide)
    (varju_signed_product_of_small small)

/-- The arithmetic models and CRT have been discharged. The remaining
finite group inputs are precisely the two small-prime products. -/
theorem varju_decay_of_small
    (small : ∀ p : ℕ, p = 2 ∨ p = 3 → ∀ m : ℕ, 0 < m →
      ∀ g ∈ bkAppendixGroup,
      ∃ a : Fin (2*10^13) → SpecialLinearGroup (Fin 2) (BKGaussianResidue (p^m)),
        (∀ j, a j ∈ alternatingSubgroups (10^13) (varjuLocalImage (p^m) 0)
          (varjuLocalImage (p^m) 1) j) ∧ (List.ofFn a).prod = bkAppendixReduction (p^m) g)
    (A : BisectorCartan) (hΓ : bisectorFiniteSideDomain (bkAppendixH3Subgroup 1))
    (hfinite : ∀ T : ℝ, {g : BisectorSL2 | g ∈ bkAppendixH3Subgroup 1 ∧
      bisectorFrobeniusSq g < T}.Finite)
    (δ : ℝ) (hδ : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A)
    (hδ₁ : 1 < δ) (hδ₂ : δ < 2)
    (D₁ : Set BKH3Coordinates) (hD₁ : bkH3FundamentalDomain (bkAppendixH3Subgroup 1) D₁) :
    ∃ φ : BKH3Coordinates → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) φ bkH3 ∧
      bkH3Invariant (bkAppendixH3Subgroup 1) φ ∧
      (∀ z ∈ bkH3, 0 < φ z) ∧ bkH3ScalarProduct D₁ φ φ = 1 ∧
      (∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z) ∧
    ∃ Θ : ℝ, 1 < Θ ∧ Θ < δ ∧ ∃ C > 0,
      ∀ (q : ℕ) [NeZero q] (D : Set BKH3Coordinates)
        {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
        (ρ : BKUnitaryAction V), BKQuotientGroundComplement q D φ ρ →
        ∀ (v w : V) (g : BKSpinGroup), bkSmoothVector ρ v → bkSmoothVector ρ w →
          ‖@inner ℂ V _ (ρ.operator g v) w‖ ≤
            C * bkSobolevTwo ρ v * bkSobolevTwo ρ w * bkMixingDecay Θ g := by
  obtain ⟨φ,hφ,hi,hp,hn,he,η,hη,hg⟩ :=
    geometric_gap_of_appendix (varju_gap_of_small small) A hΓ hfinite δ hδ hδ₁ hδ₂ D₁ hD₁
  refine ⟨φ,hφ,hi,hp,hn,he,?_⟩
  apply bk_uniform_mixing_of_spherical_exclusion δ hδ₂ φ
  exact bk_uniform_spherical_exclusion_of_scalar_gap δ η hδ₁ hδ₂ hη φ hφ hg

end Kontorovich.ApollonianLocalGlobal
