module

public import Kontorovich.ApollonianLocalGlobal.VarjuModels
import Mathlib.Algebra.Field.ZMod

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Matrix

/-- Reduction of a Gaussian integer modulo the prime above 2. -/
def varjuBaseGaussianModTwo : GaussianInt →+* ZMod 2 :=
  Zsqrtd.lift ⟨1, by decide⟩

def varjuBaseReduction : BKGaussianResidue 128 →+* ZMod 2 :=
  Ideal.Quotient.lift (bkGaussianLevelIdeal 128) varjuBaseGaussianModTwo (by
    intro z hz
    have hker : bkGaussianLevelIdeal 128 ≤ RingHom.ker varjuBaseGaussianModTwo := by
      rw [bkGaussianLevelIdeal, Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
      decide
    exact RingHom.mem_ker.mp (hker hz))

private theorem varjuBase_isUnit_of_reduction_ne_zero (z : BKGaussianResidue 128)
    (hz : varjuBaseReduction z ≠ 0) : IsUnit z := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective (I := bkGaussianLevelIdeal 128) z
  have hred : varjuBaseGaussianModTwo a ≠ 0 := by
    intro he
    apply hz
    rw [varjuBaseReduction, Ideal.Quotient.lift_mk]
    exact he
  have hstar : varjuBaseGaussianModTwo (star a) = varjuBaseGaussianModTwo a := by
    change ((star a).re : ZMod 2) + ((star a).im : ZMod 2) * 1 =
      (a.re : ZMod 2) + (a.im : ZMod 2) * 1
    rw [Zsqrtd.re_star, Zsqrtd.im_star, Int.cast_neg, ZMod.neg_eq_self_mod_two]
  have hN : (a.norm : ZMod 2) ≠ 0 := by
    rw [← map_intCast varjuBaseGaussianModTwo, Zsqrtd.norm_eq_mul_conj, map_mul, hstar]
    exact mul_ne_zero hred hred
  have hodd : ¬ 2 ∣ a.norm.natAbs := by
    intro hd
    exact hN ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
      (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd)))
  have hU : IsUnit (a.norm.natAbs : ZMod 128) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (Nat.prime_two.coprime_pow_of_not_dvd (m := 7) hodd)
  have hu : IsUnit (a.norm : ZMod 128) := by
    obtain h | h := Int.natAbs_eq a.norm
    · rw [h, Int.cast_natCast]
      exact hU
    · rw [h, Int.cast_neg, Int.cast_natCast]
      exact hU.neg
  have hq : IsUnit (a.norm : BKGaussianResidue 128) := by
    simpa only [map_intCast] using hu.map (varjuRealResidue 128)
  have hm := congrArg (Ideal.Quotient.mk (bkGaussianLevelIdeal 128)) (Zsqrtd.norm_eq_mul_conj a)
  simp only [map_intCast, map_mul] at hm
  rw [hm] at hq
  exact (IsUnit.mul_iff.mp hq).1

theorem varjuBase_top_row_unit (g : SpecialLinearGroup (Fin 2) (BKGaussianResidue 128)) :
    IsUnit (g 0 0) ∨ IsUnit (g 0 1) := by
  by_cases h : varjuBaseReduction (g 0 0) = 0
  · right
    apply varjuBase_isUnit_of_reduction_ne_zero
    intro hz
    have hd : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.property
    have he := congrArg varjuBaseReduction hd
    simp only [map_sub, map_mul, map_one, h, hz, zero_mul, sub_zero] at he
    exact zero_ne_one he
  · exact Or.inl (varjuBase_isUnit_of_reduction_ne_zero _ h)

theorem varjuBase_sl2_card_le_of_top_row_units (R : Type*) [CommRing R] [Fintype R]
    [Fintype (SpecialLinearGroup (Fin 2) R)]
    (h : ∀ g : SpecialLinearGroup (Fin 2) R, IsUnit (g 0 0) ∨ IsUnit (g 0 1)) :
    Fintype.card (SpecialLinearGroup (Fin 2) R) ≤ 2 * (Fintype.card R)^3 := by
  classical
  let f (g : SpecialLinearGroup (Fin 2) R) : Bool × R × R × R :=
    if IsUnit (g 0 0) then (true, g 0 0, g 0 1, g 1 0)
    else (false, g 0 0, g 0 1, g 1 1)
  have hinj : Function.Injective f := by
    intro x y heq
    have hd (g : SpecialLinearGroup (Fin 2) R) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using g.property
    have hdet := (hd x).trans (hd y).symm
    by_cases hx : IsUnit (x 0 0) <;> by_cases hy : IsUnit (y 0 0)
    · simp only [f, ite_eq_left hx, ite_eq_left hy, Prod.mk.injEq, true_and] at heq
      obtain ⟨ha,hb,hc⟩ := heq
      rw [← ha, ← hb, ← hc] at hdet
      have hd : x 1 1 = y 1 1 := hx.mul_left_cancel (sub_left_inj.mp hdet)
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
    · simp [f, hx, hy] at heq
    · simp [f, hx, hy] at heq
    · simp only [f, ite_eq_right hx, ite_eq_right hy, Prod.mk.injEq, true_and] at heq
      obtain ⟨ha,hb,hd⟩ := heq
      rw [← ha, ← hb, ← hd] at hdet
      have hc : x 1 0 = y 1 0 :=
        ((h x).resolve_left hx).mul_left_cancel (sub_right_inj.mp hdet)
      ext i j
      fin_cases i <;> fin_cases j <;> assumption
  calc
    _ ≤ Fintype.card (Bool × R × R × R) := Fintype.card_le_of_injective f hinj
    _ = _ := by simp only [Fintype.card_prod, Fintype.card_bool, pow_succ, pow_zero, one_mul, mul_assoc]

end Kontorovich.ApollonianLocalGlobal
