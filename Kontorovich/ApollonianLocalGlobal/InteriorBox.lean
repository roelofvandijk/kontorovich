module

public import Kontorovich.ApollonianLocalGlobal.RealWindowBox

import Mathlib.Algebra.Order.Floor.Semiring

/-! A positive proportion of the spatial box lies in the interior plateau
for both scaled coordinates and is primitive for the doubled first coordinate. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

/-- An explicit eventual lower bound on primitive pairs in the interior
rectangle with scaled coordinates between 5/4 and 7/4. -/
theorem exists_interior_primitive_pairs (X : ℝ) (hX : 100000000 ≤ X) :
    ∃ S : Finset (ℕ × ℕ),
      S ⊆ Icc 1 ⌈X⌉₊ ×ˢ Icc 1 ⌈2*X⌉₊ ∧
      (∀ p ∈ S, Nat.gcd (2*p.1) p.2 = 1 ∧
        2*(p.1:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4) ∧
        (p.2:ℝ)/X ∈ Set.Icc (5/4:ℝ) (7/4)) ∧
      X^2/10000 ≤ (S.card:ℝ) := by
  let a := ⌊5*X/8⌋₊
  let b := ⌊5*X/4⌋₊
  let W := ⌊X/4⌋₊
  let H := ⌊X/2⌋₊
  let R := Ioc a (a+W) ×ˢ Ioc b (b+H)
  let S := R.filter fun p => IsCoprime (2*(p.1:ℤ)) (p.2:ℤ)
  have hXp : 0 < X := by linarith
  have ha : (a:ℝ) ≤ 5*X/8 := Nat.floor_le (by positivity)
  have hb : (b:ℝ) ≤ 5*X/4 := Nat.floor_le (by positivity)
  have hw : (W:ℝ) ≤ X/4 := Nat.floor_le (by positivity)
  have hh : (H:ℝ) ≤ X/2 := Nat.floor_le (by positivity)
  have haW : (a:ℝ)+W ≤ 7*X/8 := by linarith only [ha,hw]
  have hbH : (b:ℝ)+H ≤ 7*X/4 := by linarith only [hb,hh]
  have hwlo : X/8 ≤ (W:ℝ) := by
    have h : X/4 < (W:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,hX]
  have hhlo : X/4 ≤ (H:ℝ) := by
    have h : X/2 < (H:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [h,hX]
  have hprod : X^2/32 ≤ (W:ℝ)*H := by
    calc
      _ = (X/8)*(X/4) := by ring
      _ ≤ _ := mul_le_mul hwlo hhlo (by positivity) (by positivity)
  have hboundary : 2*(W:ℝ) + 16384*(2*W+2*H+4) ≤ (W:ℝ)*H/72 := by
    have hsq : 100000000*X ≤ X^2 := by
      nlinarith only [mul_nonneg hXp.le (sub_nonneg.mpr hX)]
    linarith only [hw,hh,hX,hsq,hprod]
  have htail : 4*((a:ℝ)+W)*(b+H)/16384 ≤ (W:ℝ)*H/72 := by
    have hprod' := mul_le_mul haW hbH (by positivity : 0 ≤ (b:ℝ)+H)
      (by positivity : 0 ≤ 7*X/8)
    nlinarith only [hprod,hprod']
  have hcard : X^2/10000 ≤ (S.card:ℝ) := by
    have hbase : (W:ℝ)*H/18 - 2*W - 16384*(2*W+2*H+4) -
        4*((a:ℝ)+W)*(b+H)/16384 ≤ (S.card:ℝ) := by
      simpa only [Nat.cast_ofNat] using
        primitive_rectangle_lower a b W H 16384 (by decide)
    linarith only [hbase,hboundary,htail,hprod,sq_nonneg X]
  have haEnd : a+W ≤ ⌈X⌉₊ := by
    have h : (a:ℝ)+W ≤ (⌈X⌉₊:ℝ) :=
      (haW.trans (by linarith only [hXp])).trans (Nat.le_ceil X)
    exact_mod_cast h
  have hbEnd : b+H ≤ ⌈2*X⌉₊ := by
    have h : (b:ℝ)+H ≤ (⌈2*X⌉₊:ℝ) :=
      (hbH.trans (by linarith only [hXp])).trans (Nat.le_ceil (2*X))
    exact_mod_cast h
  refine ⟨S, ?_, ?_, hcard⟩
  · intro p hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp (mem_filter.mp hp).1
    have hx := mem_Ioc.mp hp₁
    have hy := mem_Ioc.mp hp₂
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hx.2.trans haEnd⟩,
      mem_Icc.mpr ⟨by omega, hy.2.trans hbEnd⟩⟩
  · intro p hp
    obtain ⟨hp,hcop⟩ := mem_filter.mp hp
    obtain ⟨hp₁,hp₂⟩ := mem_product.mp hp
    have hx := mem_Ioc.mp hp₁
    have hy := mem_Ioc.mp hp₂
    have hxlo : (a:ℝ)+1 ≤ (p.1:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hx.1)
    have hylo : (b:ℝ)+1 ≤ (p.2:ℝ) := by exact_mod_cast (Nat.succ_le_iff.mpr hy.1)
    have hxhi : (p.1:ℝ) ≤ (a:ℝ)+W := by exact_mod_cast hx.2
    have hyhi : (p.2:ℝ) ≤ (b:ℝ)+H := by exact_mod_cast hy.2
    have haf : 5*X/8 < (a:ℝ)+1 := Nat.lt_floor_add_one _
    have hbf : 5*X/4 < (b:ℝ)+1 := Nat.lt_floor_add_one _
    have hprim : Nat.Coprime (2*p.1) p.2 := by
      apply Nat.isCoprime_iff_coprime.mp
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcop
    refine ⟨hprim, ⟨(le_div_iff₀ hXp).mpr ?_, (div_le_iff₀ hXp).mpr ?_⟩,
      ⟨(le_div_iff₀ hXp).mpr ?_, (div_le_iff₀ hXp).mpr ?_⟩⟩
    · linarith only [haf,hxlo]
    · linarith only [hxhi,haW]
    · linarith only [hbf,hylo]
    · linarith only [hyhi,hbH]

end Kontorovich.ApollonianLocalGlobal
