module

public import Kontorovich.ApollonianLocalGlobal.RealWindow

import Mathlib.Tactic.FieldSimp

/-! Primitive points in an interior rectangle for the spatial weights of
BK §3. Every loss from restricting to gcd(2x,y)=1 is charged explicitly. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open Finset
open scoped Classical

private theorem multiples_Ioc_le (a X d : ℕ) (hd : 0 < d) :
    (((Ioc a (a + X)).filter (d ∣ ·)).card : ℝ) ≤ (X : ℝ) / d + 2 := by
  let I := (Ioc a (a + X)).filter (d ∣ ·)
  let J := Icc (a / d) ((a + X) / d)
  have hc : I.card ≤ J.card := by
    refine Finset.card_le_card_of_injOn (fun x => x / d) ?_ ?_
    · intro x hx
      obtain ⟨hl, hu⟩ := mem_Ioc.mp (mem_filter.mp (Finset.mem_coe.mp hx)).1
      exact Finset.mem_coe.mpr (mem_Icc.mpr
        ⟨Nat.div_le_div_right hl.le, Nat.div_le_div_right hu⟩)
    · intro x hx y hy hxy
      have ex := Nat.div_mul_cancel (mem_filter.mp (Finset.mem_coe.mp hx)).2
      have ey := Nat.div_mul_cancel (mem_filter.mp (Finset.mem_coe.mp hy)).2
      change x / d = y / d at hxy
      rw [← ex, ← ey, hxy]
  have hbase : a / d ≤ (a + X) / d := Nat.div_le_div_right (by omega)
  have hc' : (J.card : ℝ) = ((a + X) / d : ℕ) + 1 - (a / d : ℕ) := by
    rw [show J.card = (a + X) / d + 1 - a / d by simp [J]]
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  have ha : a < (a / d) * d + d := by
    have := Nat.mod_add_div a d
    have := Nat.mod_lt a hd
    rw [Nat.mul_comm d] at *
    omega
  have hb := Nat.div_mul_le_self (a + X) d
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [hc']
  have ha' : (a : ℝ) < (a / d : ℕ) * (d : ℝ) + d := by exact_mod_cast ha
  have hb' : (((a + X) / d : ℕ) : ℝ) * (d : ℝ) ≤ (a : ℝ) + X := by exact_mod_cast hb
  have hbound : ((((a + X) / d : ℕ) : ℝ) + 1 - (a / d : ℕ)) * (d : ℝ) ≤
      (X : ℝ) + 2 * d := by linarith
  calc
    _ ≤ ((X : ℝ) + 2 * d) / d := (le_div_iff₀ hd').2 hbound
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hd'.ne']

private theorem sum_inv_sq_Icc_three_le (U : ℕ) :
    (∑ d ∈ Icc 3 U, (1 : ℝ) / (d : ℝ)^2) ≤ 4 / 9 := by
  by_cases h : 3 ≤ U
  · let f (d : ℕ) : ℝ := -(1 / (d : ℝ))
    have step (d : ℕ) (hd : d ∈ Icc 3 U) :
        (1 : ℝ) / (d : ℝ)^2 ≤ (4/3) * (f (d+1) - f d) := by
      have hd' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_Icc.mp hd).1
      have hp : (0 : ℝ) < d := by linarith
      have hq : (0 : ℝ) < (d : ℝ) + 1 := by linarith
      simp only [f, Nat.cast_add, Nat.cast_one]
      field_simp [hp.ne', hq.ne']
      nlinarith only [hd', mul_nonneg (sub_nonneg.mpr hd') hp.le]
    calc
      _ ≤ ∑ d ∈ Icc 3 U, (4/3) * (f (d+1) - f d) := sum_le_sum step
      _ = (4/3) * (f (U+1) - f 3) := by rw [← mul_sum, sum_Icc_sub h]
      _ ≤ _ := by
        have h0 : f (U+1) ≤ 0 := neg_nonpos.mpr (by positivity)
        have h3 : f 3 = -(1/3 : ℝ) := by norm_num [f]
        rw [h3]
        linarith only [h0]
  · rw [Icc_eq_empty h, sum_empty]
    norm_num

/-- Rectangular core points primitive for the doubled first coordinate.
The lower bound subtracts a boundary term and the large-divisor tail. -/
theorem primitive_rectangle_lower (a b X Y U : ℕ) (hU : 0 < U) :
    let Q := Ioc a (a+X) ×ˢ Ioc b (b+Y)
    let S := Q.filter fun p => IsCoprime (2 * (p.1 : ℤ)) (p.2 : ℤ)
    (X : ℝ) * Y / 18 - 2*X - U * (2*X+2*Y+4) -
      4 * (a+X) * (b+Y) / U ≤ (S.card : ℝ) := by
  let Q := Ioc a (a+X) ×ˢ Ioc b (b+Y)
  let C (p : ℕ × ℕ) : Prop := IsCoprime (2 * (p.1 : ℤ)) (p.2 : ℤ)
  let S := Q.filter C
  let V := Q.filter (fun p => ¬ C p)
  let F (d : ℕ) (p : ℕ × ℕ) : ℝ := if d ∣ p.1 ∧ d ∣ p.2 then 1 else 0
  let Z (p : ℕ × ℕ) : ℝ := if 2 ∣ p.2 then 1 else 0
  let U₀ := Icc 3 U
  let tail (p : ℕ × ℕ) : ℝ := (mobiusTail U p.1 p.2).card
  have hbox : Q ⊆ Icc 1 (a+X) ×ˢ Icc 1 (b+Y) := by
    intro p hp
    obtain ⟨hx, hy⟩ := mem_product.mp hp
    have hx' := mem_Ioc.mp hx
    have hy' := mem_Ioc.mp hy
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hx'.2⟩,
      mem_Icc.mpr ⟨by omega, hy'.2⟩⟩
  have hZ (p : ℕ × ℕ) : 0 ≤ Z p := by simp [Z]; split <;> norm_num
  have hF (d : ℕ) (p : ℕ × ℕ) : 0 ≤ F d p := by simp [F]; split <;> norm_num
  have ht (p : ℕ × ℕ) : 0 ≤ tail p := Nat.cast_nonneg _
  have bad (p : ℕ × ℕ) (hp : p ∈ Q) :
      (if ¬ C p then (1 : ℝ) else 0) ≤ Z p + (∑ d ∈ U₀, F d p) + tail p := by
    have hs := sum_nonneg (s := U₀) (fun d _ => hF d p)
    by_cases hc : C p
    · simp [hc]
      positivity
    simp only [hc, not_false_eq_true, ite_eq_left]
    by_cases he : 2 ∣ p.2
    · simp [Z, he]
      linarith [ht p]
    have hNat : ¬ Nat.Coprime (2*p.1) p.2 := by
      intro h
      apply hc
      simpa only [C, Nat.cast_mul, Nat.cast_ofNat] using Nat.isCoprime_iff_coprime.mpr h
    let d := Nat.gcd p.1 p.2
    have hd₁ : d ∣ p.1 := Nat.gcd_dvd_left _ _
    have hd₂ : d ∣ p.2 := Nat.gcd_dvd_right _ _
    have hy : 0 < p.2 := by
      have hyopen := (mem_Ioc.mp (mem_product.mp hp).2).1
      omega
    have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ hy
    have hdne₁ : d ≠ 1 := fun hd => hNat
      (Nat.coprime_mul_iff_left.mpr ⟨Nat.prime_two.coprime_iff_not_dvd.mpr he, hd⟩)
    have hdne₂ : d ≠ 2 := fun hd => he (hd ▸ hd₂)
    have hdmin : 3 ≤ d := by omega
    by_cases hdu : d ≤ U
    · have hmem : d ∈ U₀ := mem_Icc.mpr ⟨hdmin, hdu⟩
      have hle : F d p ≤ ∑ e ∈ U₀, F e p :=
        single_le_sum (fun e _ => hF e p) hmem
      simp only [F, hd₁, hd₂, and_self, ite_eq_left] at hle
      linarith [ht p, hZ p]
    · have hgd : d ∣ Nat.gcd (2*p.1) p.2 :=
        Nat.dvd_gcd (dvd_mul_of_dvd_right hd₁ _) hd₂
      have hm : d ∈ mobiusTail U p.1 p.2 := by
        refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hgd, ?_⟩, le_of_not_ge hdu⟩
        exact (Nat.gcd_pos_of_pos_right _ hy).ne'
      have hcard : (1 : ℝ) ≤ tail p := by
        change (1 : ℝ) ≤ ((mobiusTail U p.1 p.2).card : ℝ)
        exact_mod_cast (Nat.succ_le_iff.mpr (Finset.card_pos.mpr ⟨d, hm⟩))
      linarith [hZ p]
  have hV : (V.card : ℝ) ≤ (∑ p ∈ Q, Z p) +
      (∑ d ∈ U₀, ∑ p ∈ Q, F d p) + ∑ p ∈ Q, tail p := by
    simpa only [V, ← sum_filter, sum_const, nsmul_eq_mul, mul_one] using
      (show (∑ p ∈ Q, if ¬ C p then (1 : ℝ) else 0) ≤
        (∑ p ∈ Q, Z p) + (∑ d ∈ U₀, ∑ p ∈ Q, F d p) + ∑ p ∈ Q, tail p by
        calc
          _ ≤ ∑ p ∈ Q, (Z p + (∑ d ∈ U₀, F d p) + tail p) := sum_le_sum bad
          _ = _ := by simp only [sum_add_distrib]; rw [sum_comm (s := Q) (t := U₀)])
  have hzsum : (∑ p ∈ Q, Z p) ≤ (X : ℝ) * Y / 2 + 2*X := by
    have he : Q.filter (fun p => 2 ∣ p.2) =
        Ioc a (a+X) ×ˢ (Ioc b (b+Y)).filter (2 ∣ ·) := by
      ext p
      simp [Q, and_assoc]
    simp only [Z, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, he, card_product,
      Nat.card_Ioc, Nat.add_sub_cancel_left, Nat.cast_mul]
    calc
      _ ≤ (X : ℝ) * ((Y : ℝ)/2 + 2) :=
        mul_le_mul_of_nonneg_left (multiples_Ioc_le b Y 2 (by decide)) (by positivity)
      _ = _ := by ring
  have hsmall : (∑ d ∈ U₀, ∑ p ∈ Q, F d p) ≤
      (4/9) * (X : ℝ) * Y + U * (2*X+2*Y+4) := by
    have step (d : ℕ) (hd : d ∈ U₀) : (∑ p ∈ Q, F d p) ≤
        ((X : ℝ)*Y) * (1/(d : ℝ)^2) + (2*X+2*Y+4) := by
      have hdN : 3 ≤ d := (mem_Icc.mp hd).1
      have hdR : (3 : ℝ) ≤ d := by exact_mod_cast hdN
      have hdpos : (0 : ℝ) < d := by linarith
      have he : Q.filter (fun p => d ∣ p.1 ∧ d ∣ p.2) =
          ((Ioc a (a+X)).filter (d ∣ ·)) ×ˢ ((Ioc b (b+Y)).filter (d ∣ ·)) := by
        ext p
        simp only [Q, mem_filter, mem_product]
        tauto
      simp only [F, ← sum_filter, sum_const, nsmul_eq_mul, mul_one, he, card_product, Nat.cast_mul]
      calc
        _ ≤ ((X : ℝ)/d+2) * ((Y : ℝ)/d+2) :=
          mul_le_mul (multiples_Ioc_le a X d (by omega))
            (multiples_Ioc_le b Y d (by omega)) (by positivity) (by positivity)
        _ ≤ _ := by
          have hx := div_le_self (Nat.cast_nonneg (α := ℝ) X) (by linarith : 1 ≤ (d:ℝ))
          have hy := div_le_self (Nat.cast_nonneg (α := ℝ) Y) (by linarith : 1 ≤ (d:ℝ))
          rw [mul_add, add_mul, add_mul, div_mul_div_comm, ← pow_two]
          simp only [div_eq_mul_inv, one_mul] at hx hy ⊢
          nlinarith only [hx, hy]
    refine (sum_le_sum step).trans ?_
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have hc : (U₀.card : ℝ) ≤ U := by
      exact_mod_cast (show U₀.card ≤ U by simp [U₀, Nat.card_Icc])
    have h₁ := mul_le_mul_of_nonneg_left (sum_inv_sq_Icc_three_le U)
      (by positivity : 0 ≤ (X : ℝ)*Y)
    have h₂ := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ (2 : ℝ)*X+2*Y+4)
    linarith only [h₁,h₂]
  have htail : (∑ p ∈ Q, tail p) ≤ 4*(a+X)*(b+Y)/U :=
    (sum_le_sum_of_subset_of_nonneg hbox (fun p _ _ => ht p)).trans
      (by simpa only [Nat.cast_add] using sum_mobiusTail_card_box_le U (a+X) (b+Y) hU)
  have hcard : (S.card : ℝ) + V.card = (X : ℝ)*Y := by
    have he : S.card + V.card = X * Y := by
      have h := Finset.card_filter_add_card_filter_not (s := Q) C
      simpa [Q, S, V, Nat.card_Ioc] using h
    exact_mod_cast he
  change _ ≤ (S.card : ℝ)
  linarith only [hV,hzsum,hsmall,htail,hcard]

variable {ι κ : Type*}

/-- Use an interior rectangle where the spatial weight is bounded below.
With a fixed relative side length, choose the auxiliary divisor cutoff
large enough for the divisor tail, then the box large enough for the
boundary term. The auxiliary cutoff is independent of the shell's
Möbius truncation. -/
private theorem WordShell.normalized_innerMass_of_rectangle (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (A : Finset ℕ) (a b X Y U : ℕ) (L K c H R : ℝ)
    (hL : 0 < L) (hK : 0 < K) (hc : 0 ≤ c) (hH : 0 ≤ H) (hU : 0 < U)
    (hx : a+X ≤ D.X) (hy : b+Y ≤ D.Y)
    (hboundary : 2*(X : ℝ) + U*(2*X+2*Y+4) ≤ (X : ℝ)*Y/72)
    (htail : 4*((a : ℝ)+X)*(b+Y)/U ≤ (X : ℝ)*Y/72)
    (hspatial : ∀ p ∈ Ioc a (a+X) ×ˢ Ioc b (b+Y), c ≤ D.spatial p)
    (hwidth : D.width = K/(2*L))
    (hpair : ∀ n ∈ A, ∀ p ∈ Ioc a (a+X) ×ˢ Ioc b (b+Y),
      H ≤ (P.innerCount s σ T (L/K) p n : ℝ))
    (hnorm : 8*R ≤ D.width * ((X : ℝ)*Y/36*c*scale*H)) :
    ∀ n ∈ A, 8*R ≤ (P.box s σ T scale hs D).width *
      innerMass s (P.box s σ T scale hs D).window n := by
  let Q := Ioc a (a+X) ×ˢ Ioc b (b+Y)
  let S := Q.filter (fun p => IsCoprime (2 * (p.1 : ℤ)) (p.2 : ℤ))
  have hS : S ⊆ D.primitive := by
    intro p hp
    obtain ⟨hp, hc⟩ := mem_filter.mp hp
    obtain ⟨hp₁, hp₂⟩ := mem_product.mp hp
    have h₁ := mem_Ioc.mp hp₁
    have h₂ := mem_Ioc.mp hp₂
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, h₁.2.trans hx⟩,
      mem_Icc.mpr ⟨by omega, h₂.2.trans hy⟩⟩, hc⟩
  have hcard : (X : ℝ)*Y/36 ≤ (S.card : ℝ) := by
    have hcount : (X : ℝ)*Y/18 - 2*X - U*(2*X+2*Y+4) -
        4*((a : ℝ)+X)*(b+Y)/U ≤ (S.card : ℝ) :=
      primitive_rectangle_lower a b X Y U hU
    linarith only [hcount,hboundary,htail]
  have hnorm' : 8*R ≤ D.width * ((S.card : ℝ)*c*scale*H) :=
    hnorm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard hc) hs) hH)
      D.width_pos.le)
  exact P.normalized_innerMass s σ T scale hs D S A L K c H R hL hK hH hS
    (fun p hp => hspatial p (mem_filter.mp hp).1) hwidth
    (fun n hn p hp => hpair n hn p (mem_filter.mp hp).1) hnorm'

end Kontorovich.ApollonianLocalGlobal
