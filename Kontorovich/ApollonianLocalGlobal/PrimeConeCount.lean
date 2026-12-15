module

public import Kontorovich.ApollonianLocalGlobal.LocalInvolution
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Kontorovich.ApollonianLocalGlobal

/-- Write the coordinate-three cone slice in the frame coordinates
`(A,B,C)` with determinant `A*C-B^2=t^2`. -/
noncomputable def coneSliceFrameEquiv {K : Type*} [Field K] (h₂ : (2 : K) ≠ 0) (t : K) :
    {v : Fin 4 → K // coneForm v = 0 ∧ v 3 = t} ≃
      {abc : K × K × K // abc.1 * abc.2.2 = abc.2.1 ^ 2 + t ^ 2} := by
  let coordinates (v : Fin 4 → K) : K × K × K :=
    (v 0 + t, (v 0 + v 2 + t - v 1) / 2, v 2 + t)
  let vector (abc : K × K × K) : Fin 4 → K :=
    ![abc.1 - t, abc.1 + abc.2.2 - t - 2 * abc.2.1, abc.2.2 - t, t]
  have hcone (abc : K × K × K) :
      coneForm (vector abc) = 4 * (abc.2.1 ^ 2 + t ^ 2 - abc.1 * abc.2.2) := by
    simp [coneForm, vector]
    ring
  have hv (v : {v : Fin 4 → K // coneForm v = 0 ∧ v 3 = t}) :
      vector (coordinates v) = v := by
    funext i
    fin_cases i
    · simp [vector, coordinates]
    · simp [vector, coordinates]
      field_simp [h₂]
      ring
    · simp [vector, coordinates]
    · exact v.2.2.symm
  have hcoord (abc : K × K × K) : coordinates (vector abc) = abc := by
    apply Prod.ext
    · simp [coordinates, vector]
    · apply Prod.ext
      · simp [coordinates, vector]
        field_simp [h₂]
        ring
      · simp [coordinates, vector]
  have h₄ : (4 : K) ≠ 0 := by
    simpa [show (4 : K) = 2 * 2 by norm_num] using mul_ne_zero h₂ h₂
  refine ⟨fun v ↦ ⟨coordinates v, ?_⟩, fun abc ↦ ⟨vector abc, ?_, rfl⟩,
    fun v ↦ Subtype.ext (hv v), fun abc ↦ Subtype.ext (hcoord abc)⟩
  · have hh := hcone (coordinates v)
    rw [hv v, v.2.1] at hh
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hh.symm).resolve_left h₄)).symm
  · rw [hcone, abc.2, sub_self, mul_zero]

/-- The `A ≠ 0` part has one `C` for each `(A,B)`; the `A = 0` part
has arbitrary `C` for each root of `B^2+t^2`. -/
private theorem card_frame_determinant_slice {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (t : K) :
    Fintype.card {abc : K × K × K // abc.1 * abc.2.2 = abc.2.1 ^ 2 + t ^ 2} =
      Fintype.card K * (Fintype.card K - 1) +
        Fintype.card K * Fintype.card {b : K // b ^ 2 + t ^ 2 = 0} := by
  classical
  let X := {abc : K × K × K // abc.1 * abc.2.2 = abc.2.1 ^ 2 + t ^ 2}
  let P (abc : X) := abc.val.1 ≠ 0
  let e₁ : {abc : X // P abc} ≃ {a : K // a ≠ 0} × K :=
    { toFun := fun abc ↦ (⟨abc.val.val.1, abc.2⟩, abc.val.val.2.1)
      invFun := fun ab ↦ ⟨⟨(ab.1, ab.2, (ab.2 ^ 2 + t ^ 2) / ab.1), by
          rw [mul_comm, div_mul_cancel₀ _ ab.1.2]⟩, ab.1.2⟩
      left_inv := fun abc ↦ by
        apply Subtype.ext
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · apply Prod.ext
          · rfl
          · exact (div_eq_iff abc.2).mpr (by rw [mul_comm, abc.val.2])
      right_inv := fun _ ↦ rfl }
  let e₀ : {abc : X // ¬ P abc} ≃ {b : K // b ^ 2 + t ^ 2 = 0} × K :=
    { toFun := fun abc ↦ (⟨abc.val.val.2.1, by
          have ha : abc.val.val.1 = 0 := not_ne_iff.mp abc.2
          simpa only [ha, zero_mul] using abc.val.2.symm⟩, abc.val.val.2.2)
      invFun := fun bc ↦ ⟨⟨(0, bc.1, bc.2), by simp [bc.1.2]⟩, not_not_intro rfl⟩
      left_inv := fun abc ↦ by
        apply Subtype.ext
        apply Subtype.ext
        exact Prod.ext (not_ne_iff.mp abc.2).symm rfl
      right_inv := fun _ ↦ rfl }
  have hc := Fintype.card_congr (Equiv.sumCompl P)
  simp only [Fintype.card_sum, Fintype.card_congr e₁, Fintype.card_congr e₀,
    Fintype.card_prod] at hc
  change Fintype.card X = _
  rw [← hc, Fintype.card_subtype_compl (fun a : K ↦ a = 0), Fintype.card_subtype_eq]
  simp only [mul_comm]

/-- Exact primitive coordinate fibre, removing the origin when `t = 0`. -/
private theorem card_primitiveCone_coord_three {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) (t : ZMod p) :
    ((primitiveCone (ZMod p)).filter (fun v ↦ v 3 = t)).card =
      p * (p - 1) + p * Fintype.card {b : ZMod p // b ^ 2 + t ^ 2 = 0} -
        (if t = 0 then 1 else 0) := by
  classical
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    rcases (Nat.dvd_prime Nat.prime_two).mp hd with hp₁ | hp₂'
    · exact (Fact.out : p.Prime).ne_one hp₁
    · exact hp₂ hp₂'
  let X := {v : Fin 4 → ZMod p // coneForm v = 0 ∧ v 3 = t}
  let Z := {v : X // (v.val : Fin 4 → ZMod p) ≠ 0}
  let S := (primitiveCone (ZMod p)).filter (fun v ↦ v 3 = t)
  have hm (v : Fin 4 → ZMod p) : v ∈ primitiveCone (ZMod p) ↔ coneForm v = 0 ∧ v ≠ 0 := by
    simp only [primitiveCone, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h, hp⟩
      refine ⟨h, fun hz ↦ one_ne_zero (hp 1 ?_)⟩
      simp [hz]
    · rintro ⟨h, hv⟩
      exact ⟨h, fun c hc ↦ (smul_eq_zero.mp hc).resolve_right hv⟩
  let e : Z ≃ ↑S :=
    { toFun := fun v ↦ ⟨v.val.val, Finset.mem_filter.mpr
        ⟨(hm v.val.val).mpr ⟨v.val.2.1, v.2⟩, v.val.2.2⟩⟩
      invFun := fun v ↦
        let h := Finset.mem_filter.mp v.2
        let hh := (hm v.val).mp h.1
        ⟨⟨v.val, hh.1, h.2⟩, hh.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hcard : S.card = Fintype.card Z := by
    simpa only [Fintype.card_coe] using (Fintype.card_congr e).symm
  have hX : Fintype.card X = p * (p - 1) + p * Fintype.card {b : ZMod p // b ^ 2 + t ^ 2 = 0} := by
    rw [Fintype.card_congr (coneSliceFrameEquiv h₂ t), card_frame_determinant_slice, ZMod.card]
  have hzero : Fintype.card {v : X // v.val = 0} = if t = 0 then 1 else 0 := by
    split_ifs with ht
    · let z : X := ⟨0, by simp [coneForm, ht]⟩
      have hiff (v : X) : v.val = 0 ↔ v = z :=
        ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
      rw [Fintype.card_congr (Equiv.subtypeEquivRight hiff), Fintype.card_subtype_eq]
    · have : IsEmpty {v : X // v.val = 0} := ⟨fun v ↦ ht (by simpa [v.2] using v.val.2.2.symm)⟩
      exact Fintype.card_eq_zero
  change S.card = _
  rw [hcard, show Fintype.card Z = Fintype.card X - Fintype.card {v : X // v.val = 0} from
    Fintype.card_subtype_compl _, hX, hzero]

/-- The coordinate-zero fibre contains exactly `p² - 1` primitive vectors. -/
theorem card_primitiveCone_coord_three_zero {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2) :
    ((primitiveCone (ZMod p)).filter (fun v ↦ v 3 = 0)).card = p ^ 2 - 1 := by
  rw [card_primitiveCone_coord_three hp₂]
  have hroot (b : ZMod p) : b ^ 2 + (0 : ZMod p) ^ 2 = 0 ↔ b = 0 := by
    simp [pow_two]
  rw [Fintype.card_congr (Equiv.subtypeEquivRight hroot), Fintype.card_subtype_eq,
    ite_eq_left rfl, mul_one, pow_two, Nat.mul_sub_left_distrib, mul_one]
  have hp : p ≤ p * p := Nat.le_mul_of_pos_right _ (Fact.out : p.Prime).pos
  omega

/-- Every nonzero coordinate fibre has the same cardinality, governed by
the number of square roots of `-1` in the prime field. -/
theorem card_primitiveCone_coord_three_ne_zero {p : ℕ} [Fact p.Prime] (hp₂ : p ≠ 2)
    {t : ZMod p} (ht : t ≠ 0) :
    ((primitiveCone (ZMod p)).filter (fun v ↦ v 3 = t)).card =
      p * (p - 1) + p * Fintype.card {b : ZMod p // b ^ 2 = -1} := by
  rw [card_primitiveCone_coord_three hp₂, ite_eq_right ht, Nat.sub_zero]
  let e : {b : ZMod p // b ^ 2 + t ^ 2 = 0} ≃ {b : ZMod p // b ^ 2 = -1} :=
    { toFun := fun b ↦ ⟨b.val / t, by
        rw [div_pow, div_eq_iff (pow_ne_zero _ ht)]
        linear_combination b.2⟩
      invFun := fun b ↦ ⟨b.val * t, by
        rw [mul_pow, b.2]
        ring⟩
      left_inv := fun b ↦ Subtype.ext (div_mul_cancel₀ b.val ht)
      right_inv := fun b ↦ Subtype.ext (mul_div_cancel_right₀ b.val ht) }
  rw [Fintype.card_congr e]

end Kontorovich.ApollonianLocalGlobal
