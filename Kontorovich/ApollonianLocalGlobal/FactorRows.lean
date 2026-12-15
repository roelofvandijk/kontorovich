module
public import Kontorovich.ApollonianLocalGlobal.SpinRow
public import Kontorovich.ApollonianLocalGlobal.FactorCosets

/-! BK (5.18). Apply the uniform coset count after lifting the row condition. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset
open scoped Classical

theorem SpinList.row_bound {Y : ℝ} (L : SpinList Y) (A e : ℝ)
    (ha : 16*(L.indices.card:ℝ) ≤ A) (he : 0 ≤ e)
    (count : ∀ (q : ℕ) [NeZero q] (S : Subgroup bkAppendixGroup) (a : bkAppendixGroup),
      (spinProject q).ker ≤ S → spinMinus ∈ S → 1 ≤ S.index →
      ((L.indices.filter fun i => a⁻¹ * L.lift i ∈ S).card:ℝ) ≤
        (L.indices.card:ℝ)/S.index + e)
    (q : ℕ) [NeZero q] (j : Fin 4)
    (hsize : q^3 ≤ 16*(spinRowOrbit q j).card) (x : Fin 4 → ZMod q) :
    ((L.indices.filter fun i => reduceQuad q (outputRow j (spinWord (L.lift i))) = x).card:ℝ) ≤
      A/(q:ℝ)^3 + e := by
  have ha' : 0 ≤ A := le_trans (by positivity) ha
  by_cases hx : x ∈ spinRowOrbit q j
  · obtain ⟨H,hk,hm,hi,heq⟩ := spinRow_cosets q j
    obtain ⟨a,rfl⟩ := (mem_spinRowOrbit q j x).mp hx
    obtain ⟨S,hs,hn,hs',hs₀⟩ := spin_move_stabilizer q H hk hm a
    have hp : 1 ≤ S.index := by
      rw [hs',hi]
      exact card_pos.mpr ⟨_,hx⟩
    have hh := count q S a hs hn hp
    simp only [hs₀,heq,hs',hi] at hh
    refine hh.trans (add_le_add_left ?_ _)
    have hc : 0 < ((spinRowOrbit q j).card : ℝ) := by
      exact_mod_cast card_pos.mpr ⟨_,hx⟩
    have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
    apply (div_le_div_iff₀ hc (by positivity : 0 < (q:ℝ)^3)).mpr
    have hq' : (q:ℝ)^3 ≤ 16*(spinRowOrbit q j).card := by exact_mod_cast hsize
    linarith only [mul_le_mul_of_nonneg_left hq' (Nat.cast_nonneg (α := ℝ) L.indices.card),
      mul_le_mul_of_nonneg_right ha hc.le]
  · have hb (i : ℕ) : reduceQuad q (outputRow j (spinWord (L.lift i))) ≠ x :=
      fun hi => hx ((mem_spinRowOrbit q j x).mpr ⟨L.lift i,hi⟩)
    simp only [hb,filter_false,card_empty,Nat.cast_zero]
    positivity

end Kontorovich.ApollonianLocalGlobal
