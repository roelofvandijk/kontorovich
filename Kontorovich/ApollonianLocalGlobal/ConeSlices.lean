module

public import Kontorovich.ApollonianLocalGlobal.LocalInvolution
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Matrix Module Polynomial

private def conePair (K : Type*) [Field K] :
    (Fin 4 → K) →ₗ[K] Dual K (Fin 4 → K) :=
  let L : (Fin 4 → K) →ₗ[K] K := dotProductBilin K K (fun _ => 1)
  (2 : K) • dotProductBilin K K - L.smulRight L

private theorem conePair_apply {K : Type*} [Field K] (x y : Fin 4 → K) :
    conePair K x y = 2 * (x ⬝ᵥ y) -
      ((fun _ => 1) ⬝ᵥ x) * ((fun _ => 1) ⬝ᵥ y) := rfl

private theorem conePair_injective {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    Function.Injective (conePair K) := by
  apply LinearMap.ker_eq_bot.mp
  apply ((conePair K).ker.eq_bot_iff).mpr
  intro x hx
  have hj (j : Fin 4) : (2 : K) * x j = (fun _ => 1) ⬝ᵥ x := by
    have h := DFunLike.congr_fun (LinearMap.mem_ker.mp hx) (Pi.single j 1)
    simpa only [conePair_apply, dotProduct_single_one, mul_one, LinearMap.zero_apply,
      sub_eq_zero] using h
  let c : K := (fun _ => 1) ⬝ᵥ x
  have hc : (2 : K) * c = 4 * c := by
    calc
      _ = ∑ j : Fin 4, (2 : K) * x j := by simp [c, dotProduct, Finset.mul_sum]
      _ = _ := by simp [hj, ← show c = (fun _ => 1) ⬝ᵥ x from rfl]
  have hc0 : c = 0 := by
    have h : (2 : K) * c = 0 := by linear_combination -hc
    exact (mul_eq_zero.mp h).resolve_left h2
  exact funext fun j => (mul_eq_zero.mp ((hj j).trans hc0)).resolve_left h2

private theorem cone_translate_pair {K : Type*} [Field K] (x w : Fin 4 → K) (z : K) :
    coneForm (x + z • w) = coneForm w * z ^ 2 + 2 * conePair K x w * z + coneForm x := by
  simp [coneForm, conePair_apply, dotProduct, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul]
  ring

private theorem exists_cone_direction {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (L : (Fin 4 → K) →ₗ[K] K) (hdim : finrank K L.ker = 3) :
    ∃ w ∈ L.ker, coneForm w ≠ 0 := by
  by_contra! h
  let W := L.ker
  have hpair (x y : W) : conePair K x.val y.val = 0 := by
    have hz := cone_translate_pair x.val y.val (1 : K)
    rw [one_smul, h _ (W.add_mem x.property y.property), h _ x.property, h _ y.property] at hz
    have he : (2 : K) * conePair K x.val y.val = 0 := by
      simpa using hz.symm
    exact (mul_eq_zero.mp he).resolve_left h2
  let J : W →ₗ[K] W.dualAnnihilator :=
    ((conePair K).comp W.subtype).codRestrict W.dualAnnihilator fun x =>
      (Submodule.mem_dualAnnihilator _).mpr fun y hy => hpair x ⟨y, hy⟩
  have hJ : Function.Injective J := fun x y hxy =>
    Subtype.ext ((conePair_injective h2) (congrArg Subtype.val hxy))
  have hle := LinearMap.finrank_le_finrank_of_injective hJ
  have hann := Subspace.finrank_add_finrank_dualAnnihilator_eq W
  have hfour : finrank K (Fin 4 → K) = 4 := by simp
  change finrank K W = 3 at hdim
  omega

private theorem card_cone_slice_field {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : (2 : K) ≠ 0) (a : Fin 4 → K) (ha : a ≠ 0) (t level : K) :
    Fintype.card {v : Fin 4 → K // coneForm v = level ∧ a ⬝ᵥ v = t} ≤
      2 * Fintype.card K ^ 2 := by
  classical
  let L : (Fin 4 → K) →ₗ[K] K := dotProductBilin K K a
  obtain ⟨j, hj⟩ : ∃ j, a j ≠ 0 := by
    by_contra! h
    exact ha (funext h)
  have hL : Function.Surjective L := by
    intro z
    refine ⟨Pi.single j ((a j)⁻¹ * z), ?_⟩
    change a ⬝ᵥ Pi.single j ((a j)⁻¹ * z) = z
    rw [dotProduct_single, ← mul_assoc, mul_inv_cancel₀ hj, one_mul]
  have hdim : finrank K L.ker = 3 := by
    have h := L.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_self,
      Module.finrank_pi, Fintype.card_fin] at h
    omega
  obtain ⟨w, hw, hwQ⟩ := exists_cone_direction h2 L hdim
  have hwL : L w = 0 := hw
  let S := {v : Fin 4 → K // coneForm v = level ∧ a ⬝ᵥ v = t}
  let T := {v : Fin 4 → K // a ⬝ᵥ v = t}
  obtain ⟨v₀, hv₀⟩ := hL t
  let E : T ≃ L.ker :=
    { toFun := fun v => ⟨v.val - v₀, by
        change L (v.val - v₀) = 0
        rw [map_sub, show L v.val = t from v.property, hv₀, sub_self]⟩
      invFun := fun u => ⟨u.val + v₀, by
        change L (u.val + v₀) = t
        rw [map_add, show L u.val = 0 from u.property, hv₀, zero_add]⟩
      left_inv := fun v => Subtype.ext (sub_add_cancel _ _)
      right_inv := fun u => Subtype.ext (add_sub_cancel_right _ _) }
  have hcardT : Fintype.card T = Fintype.card K ^ 3 := by
    rw [Fintype.card_congr E, Module.card_eq_pow_finrank (K := K) (V := L.ker), hdim]
  let F : S × K → T := fun z => ⟨z.1.val + z.2 • w, by
    change L (z.1.val + z.2 • w) = t
    rw [map_add, map_smul, hwL, smul_zero, add_zero]
    exact z.1.property.2⟩
  have hfiber (x : T) : Fintype.card {z : S × K // F z = x} ≤ 2 := by
    let P : K[X] := C (coneForm w) * X^2 + C (-(2 * conePair K x.val w)) * X +
      C (coneForm x.val - level)
    have hP : P ≠ 0 := by
      intro hzero
      have hdeg : P.natDegree = 2 := natDegree_quadratic hwQ
      rw [hzero, natDegree_zero] at hdeg
      omega
    have hrep (z : {z : S × K // F z = x}) : x.val - z.val.2 • w = z.val.1.val :=
      sub_eq_of_eq_add (congrArg Subtype.val z.property).symm
    let f : {z : S × K // F z = x} → P.roots.toFinset := fun z =>
      ⟨z.val.2, Multiset.mem_toFinset.mpr <| (Polynomial.mem_roots hP).mpr <| by
        change P.eval z.val.2 = 0
        have h := cone_translate_pair x.val w (-z.val.2)
        rw [neg_smul, ← sub_eq_add_neg, hrep z, z.val.1.property.1] at h
        simp [P]
        linear_combination -h⟩
    have hf : Function.Injective f := by
      intro z z' he
      have hz : z.val.2 = z'.val.2 := congrArg Subtype.val he
      apply Subtype.ext
      apply Prod.ext _ hz
      apply Subtype.ext
      rw [← hrep z, ← hrep z', hz]
    exact (Fintype.card_le_of_injective f hf).trans <| by
      rw [Fintype.card_coe]
      exact (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' P).trans natDegree_quadratic_le)
  have hcount : Fintype.card S * Fintype.card K ≤ Fintype.card T * 2 := by
    rw [← Fintype.card_prod, ← Fintype.card_congr (Equiv.sigmaFiberEquiv F),
      Fintype.card_sigma]
    calc
      _ ≤ ∑ _x : T, 2 := Finset.sum_le_sum fun x _ => hfiber x
      _ = _ := by simp
  rw [hcardT, pow_succ, mul_right_comm, mul_comm (Fintype.card K ^ 2) 2] at hcount
  exact (Nat.le_of_mul_le_mul_right hcount Fintype.card_pos)

/-- A Descartes level-set slice by a nonzero normal has at most `2 * p^2`
points over an odd prime field. This bound also applies to any orbit
contained in the cone, and the normal may be chosen independently of it. -/
theorem card_quadric_slice_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (ha : a ≠ 0) (t level : ZMod p) :
    Fintype.card {v : Fin 4 → ZMod p // coneForm v = level ∧ a ⬝ᵥ v = t} ≤ 2 * p ^ 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    exact (Nat.not_le_of_lt hp) (Nat.le_of_dvd (by decide) hd)
  simpa only [ZMod.card] using card_cone_slice_field h2 a ha t level

private theorem card_cone_slice_le {p : ℕ} [Fact p.Prime] (hp : 2 < p)
    (a : Fin 4 → ZMod p) (ha : a ≠ 0) (t : ZMod p) :
    Fintype.card {v : Fin 4 → ZMod p // coneForm v = 0 ∧ a ⬝ᵥ v = t} ≤ 2 * p ^ 2 :=
  card_quadric_slice_le hp a ha t 0

end Kontorovich.ApollonianLocalGlobal
