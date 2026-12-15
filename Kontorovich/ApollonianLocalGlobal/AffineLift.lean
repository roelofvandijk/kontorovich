module

public import Kontorovich.ApollonianLocalGlobal.ModularCounting
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix

private theorem det_natAbs_le (D : Matrix (Fin 4) (Fin 4) ℤ) (B : ℕ)
    (hD : ∀ i j, |D i j| ≤ (B : ℤ)) : D.det.natAbs ≤ 24 * B ^ 4 := by
  have h : |D.det| ≤ (24 : ℤ) * (B : ℤ) ^ 4 := by
    rw [Matrix.det_apply']
    calc
      _ ≤ ∑ σ : Equiv.Perm (Fin 4), |(Equiv.Perm.sign σ : ℤ) * ∏ j, D (σ j) j| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ : Equiv.Perm (Fin 4), (B : ℤ) ^ 4 := by
        apply Finset.sum_le_sum
        intro σ _
        rw [abs_mul, Equiv.Perm.sign_abs, one_mul, Finset.abs_prod]
        calc
          _ ≤ ∏ _j : Fin 4, (B : ℤ) :=
            Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) (fun j _ => hD (σ j) j)
          _ = _ := by simp
      _ = _ := by norm_num [Fintype.card_perm, Nat.factorial_succ]
  rw [Int.abs_eq_natAbs] at h
  exact_mod_cast h

private theorem exists_rat_normal {ι : Type*} (d : ι → Fin 4 → ℤ)
    (hdet : ∀ f : Fin 4 → ι, (Matrix.of fun i j => d (f i) j).det = 0) :
    ∃ w : Fin 4 → ℚ, w ≠ 0 ∧ ∀ i, (fun j => (d i j : ℚ)) ⬝ᵥ w = 0 := by
  classical
  let row : ι → Fin 4 → ℚ := fun i j => d i j
  let W := Submodule.span ℚ (Set.range row)
  have hW : W ≠ ⊤ := by
    intro htop
    obtain ⟨s, hs, hspan, hli⟩ := exists_linearIndependent ℚ (Set.range row)
    let basis : Module.Basis s ℚ (Fin 4 → ℚ) := Module.Basis.mk hli (by
      rw [Subtype.range_coe, hspan]
      change ⊤ ≤ W
      rw [htop])
    let e : Fin 4 ≃ s := (Pi.basisFun ℚ (Fin 4)).indexEquiv basis
    choose f hf using fun j : Fin 4 => hs (e j).property
    let D : Matrix (Fin 4) (Fin 4) ℚ := Matrix.of fun i j => row (f i) j
    have hrows : Set.range D.row = s := by
      change Set.range (row ∘ f) = s
      rw [show row ∘ f = Subtype.val ∘ e from funext hf,
        Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_coe]
    have hunit : IsUnit D := Matrix.vecMul_surjective_iff_isUnit.mp <| by
      rw [← Matrix.coe_vecMulLinear, ← LinearMap.range_eq_top,
        range_vecMulLinear, hrows, hspan]
      exact htop
    have hz : D.det = 0 := by
      have h := hdet f
      exact (Int.cast_det (R := ℚ) (Matrix.of fun i j => d (f i) j)).symm.trans
        (by simp [h])
    exact ((D.isUnit_iff_isUnit_det.mp hunit).ne_zero) hz
  have hAnn : W.dualAnnihilator ≠ ⊥ := fun h =>
    hW (Submodule.dualAnnihilator_eq_bot_iff.mp h)
  obtain ⟨l, hl, hl₀⟩ := W.dualAnnihilator.ne_bot_iff.mp hAnn
  let w : Fin 4 → ℚ := fun j => l (Pi.single j 1)
  have hdot (x : Fin 4 → ℚ) : x ⬝ᵥ w = l x := by
    conv_rhs => rw [← (Pi.basisFun ℚ (Fin 4)).sum_repr x]
    simp [dotProduct, w, Pi.basisFun_apply, Pi.basisFun_repr, smul_eq_mul]
  refine ⟨w, fun hw => hl₀ (LinearMap.ext fun x => ?_), fun i => ?_⟩
  · rw [← hdot x, hw, dotProduct_zero]
    rfl
  · exact (hdot (row i)).trans ((Submodule.mem_dualAnnihilator l).mp hl (row i)
      (Submodule.subset_span (Set.mem_range_self i)))

private theorem exists_int_normal {ι : Type*} (d : ι → Fin 4 → ℤ)
    (w : Fin 4 → ℚ) (hw : w ≠ 0)
    (h : ∀ i, (fun j => (d i j : ℚ)) ⬝ᵥ w = 0) :
    ∃ u : Fin 4 → ℤ, u ≠ 0 ∧ ∀ i, d i ⬝ᵥ u = 0 := by
  let D : ℕ := ∏ j, (w j).den
  have hD : (D : ℚ) ≠ 0 := by
    exact_mod_cast (Finset.prod_ne_zero_iff.mpr fun j _ => (w j).den_ne_zero : D ≠ 0)
  have hden (j : Fin 4) : (w j).den ∣ D :=
    Finset.dvd_prod_of_mem (fun k => (w k).den) (Finset.mem_univ j)
  choose c hc using hden
  let u : Fin 4 → ℤ := fun j => (c j : ℤ) * (w j).num
  have hu (j : Fin 4) : (u j : ℚ) = (D : ℚ) * w j := by
    have hDj : (D : ℚ) = (w j).den * (c j : ℚ) := by exact_mod_cast hc j
    calc
      (u j : ℚ) = (c j : ℚ) * (w j).num := by simp [u]
      _ = (c j : ℚ) * ((w j).den * w j) := by rw [Rat.den_mul_eq_num]
      _ = (D : ℚ) * w j := by rw [hDj]; ring
  refine ⟨u, fun h₀ => hw (funext fun j => ?_), fun i => ?_⟩
  · have hj : (D : ℚ) * w j = 0 := by simpa [h₀] using (hu j).symm
    exact (mul_eq_zero.mp hj).resolve_left hD
  · have hj : (fun j => (d i j : ℚ)) ⬝ᵥ (fun j => (u j : ℚ)) = 0 := by
      simp only [hu]
      change (fun j => (d i j : ℚ)) ⬝ᵥ ((D : ℚ) • w) = 0
      rw [dotProduct_smul, h i, smul_zero]
    exact_mod_cast (show ((d i ⬝ᵥ u : ℤ) : ℚ) = 0 by simpa [dotProduct] using hj)

private theorem normalize_int_normal {ι : Type*} (d : ι → Fin 4 → ℤ)
    (u : Fin 4 → ℤ) (hu : u ≠ 0) (h : ∀ i, d i ⬝ᵥ u = 0) :
    ∃ (w b : Fin 4 → ℤ), b ⬝ᵥ w = 1 ∧ ∀ i, d i ⬝ᵥ w = 0 := by
  let L : (Fin 4 → ℤ) →ₗ[ℤ] ℤ := dotProductBilin ℤ ℤ u
  let I : Ideal ℤ := LinearMap.range L
  let g := Submodule.IsPrincipal.generator I
  have hmem (j : Fin 4) : u j ∈ I := by
    refine ⟨Pi.single j 1, ?_⟩
    change u ⬝ᵥ Pi.single j 1 = u j
    simp [dotProduct_single]
  have hg : g ≠ 0 := by
    intro h₀
    apply hu
    funext j
    have hd := (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (hmem j)
    change g ∣ u j at hd
    simpa [h₀] using hd
  choose w hw using fun j => (Submodule.IsPrincipal.mem_iff_generator_dvd I).mp (hmem j)
  have hscale : u = g • w := funext hw
  obtain ⟨b, hb⟩ : g ∈ LinearMap.range L := Submodule.IsPrincipal.generator_mem I
  change u ⬝ᵥ b = g at hb
  refine ⟨w, b, ?_, fun i => ?_⟩
  · rw [hscale, smul_dotProduct, smul_eq_mul, dotProduct_comm w b] at hb
    exact mul_left_cancel₀ hg (hb.trans (mul_one g).symm)
  · have hi := h i
    rw [hscale, dotProduct_smul, smul_eq_mul] at hi
    exact (mul_eq_zero.mp hi).resolve_left hg

/-- BK Lemma 5.2, equation (5.18). A congruence shared by a family of bounded rows
at a modulus above the maximal-minor bound forces a common integral affine
hyperplane. Both the modular and integral normals have Bézout witnesses.
The index type may be empty, and there is no lower bound on the row rank. -/
theorem common_primitive_normal {ι : Type*} (rows : ι → Fin 4 → ℤ)
    (H q : ℕ) (v b : Fin 4 → ℤ) (a : ℤ)
    (height : ∀ i j, |rows i j| ≤ (H : ℤ))
    (primitive : b ⬝ᵥ v = 1)
    (congruence : ∀ i, (q : ℤ) ∣ rows i ⬝ᵥ v - a)
    (large : 24 * (2 * H) ^ 4 < q) :
    ∃ (w e : Fin 4 → ℤ) (A : ℤ), e ⬝ᵥ w = 1 ∧ ∀ i, rows i ⬝ᵥ w = A := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨v, b, 0, primitive, fun i => (hι.false i).elim⟩
  obtain ⟨i₀⟩ := hι
  let d : ι → Fin 4 → ℤ := fun i => rows i - rows i₀
  choose z hz using congruence
  have hdet (f : Fin 4 → ι) : (Matrix.of fun i j => d (f i) j).det = 0 := by
    let D : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of fun i j => d (f i) j
    refine small_minor_zero D v b (fun j => z (f j) - z i₀) (q : ℤ) primitive ?_ ?_
    · funext j
      change (rows (f j) - rows i₀) ⬝ᵥ v = (q : ℤ) * (z (f j) - z i₀)
      rw [sub_dotProduct]
      calc
        _ = (rows (f j) ⬝ᵥ v - a) - (rows i₀ ⬝ᵥ v - a) := by ring
        _ = _ := by rw [hz, hz, mul_sub]
    · change D.det.natAbs < q
      refine (det_natAbs_le D (2 * H) fun i j => ?_).trans_lt large
      change |rows (f i) j - rows i₀ j| ≤ ((2 * H : ℕ) : ℤ)
      have hi := abs_le.mp (height (f i) j)
      have h₀ := abs_le.mp (height i₀ j)
      exact abs_le.mpr ⟨by omega, by omega⟩
  obtain ⟨wQ, hQ, hdotQ⟩ := exists_rat_normal d hdet
  obtain ⟨wZ, hZ, hdotZ⟩ := exists_int_normal d wQ hQ hdotQ
  obtain ⟨w, e, he, hdot⟩ := normalize_int_normal d wZ hZ hdotZ
  refine ⟨w, e, rows i₀ ⬝ᵥ w, he, fun i => sub_eq_zero.mp ?_⟩
  simpa only [d, sub_dotProduct] using hdot i

end Kontorovich.ApollonianLocalGlobal
