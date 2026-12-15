module

public import Kontorovich.ApollonianLocalGlobal.CollisionAssemblyCore
public import Kontorovich.ApollonianLocalGlobal.CollisionSum
import Mathlib.NumberTheory.Divisors

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open TauCeti
open scoped BigOperators Matrix

def collisionNormalResidues (a q : ℕ) : Finset ℕ :=
  (Finset.range q).filter fun b : ℕ => (b : ZMod q)^2 + (a : ZMod q)^2 = 0

def collisionNormalKeys (a z : ℕ) : Finset (ℕ × ℕ) :=
  z.divisors.biUnion fun q => (collisionNormalResidues a q).image fun b => (q,b)

private theorem collisionNormalResidues_card_le (a q : ℕ) (hq : q ≠ 0) :
    ((collisionNormalResidues a q).card : ℝ) ≤
      (2 : ℝ)^q.primeFactors.card * Real.sqrt (Nat.gcd q (a^2) : ℝ) := by
  classical
  have : NeZero q := ⟨hq⟩
  let R := {x : ZMod q // x^2 + (a : ZMod q)^2 = 0}
  have hinj : (collisionNormalResidues a q).card ≤ Nat.card R := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card_of_injOn (fun b : ℕ => (b : ZMod q))
    · intro b hb
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2⟩
    · intro b₁ hb₁ b₂ hb₂ he
      have h₁ := Finset.mem_range.mp (Finset.mem_filter.mp hb₁).1
      have h₂ := Finset.mem_range.mp (Finset.mem_filter.mp hb₂).1
      simpa only [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using
        congrArg (ZMod.val (n := q)) he
  have hsq : (Nat.card R : ℝ)^2 ≤ (4 : ℝ)^q.primeFactors.card * (Nat.gcd q (a^2) : ℝ) := by
    have hh := collision_neg_square_roots_card_sq_le q a hq
    change (Nat.card R)^2 ≤ _ at hh
    exact_mod_cast hh
  have hc : ((2 : ℝ)^q.primeFactors.card)^2 = (4 : ℝ)^q.primeFactors.card := by
    rw [← pow_mul, mul_comm q.primeFactors.card, pow_mul]
    norm_num
  calc
    _ ≤ (Nat.card R : ℝ) := by exact_mod_cast hinj
    _ = Real.sqrt ((Nat.card R : ℝ)^2) := (Real.sqrt_sq (by positivity)).symm
    _ ≤ Real.sqrt ((4 : ℝ)^q.primeFactors.card * (Nat.gcd q (a^2) : ℝ)) := Real.sqrt_le_sqrt hsq
    _ = _ := by rw [← hc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

theorem collisionNormalKeys_card_le (a z : ℕ) (hz : 0 < z) :
    ((collisionNormalKeys a z).card : ℝ) ≤ (z.divisors.card : ℝ) *
      (2 : ℝ)^z.primeFactors.card * Real.sqrt (Nat.gcd z (a^2) : ℝ) := by
  classical
  have hkeys : (collisionNormalKeys a z).card ≤
      ∑ q ∈ z.divisors, (collisionNormalResidues a q).card := by
    unfold collisionNormalKeys
    refine Finset.card_biUnion_le.trans (Finset.sum_le_sum fun q _ => Finset.card_image_le)
  calc
    _ ≤ ∑ q ∈ z.divisors, ((collisionNormalResidues a q).card : ℝ) := by exact_mod_cast hkeys
    _ ≤ ∑ _q ∈ z.divisors, (2 : ℝ)^z.primeFactors.card * Real.sqrt (Nat.gcd z (a^2) : ℝ) := by
      apply Finset.sum_le_sum
      intro q hq
      have hdvd := Nat.dvd_of_mem_divisors hq
      refine (collisionNormalResidues_card_le a q (Nat.pos_of_mem_divisors hq).ne').trans ?_
      apply mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (by positivity)
      · exact pow_le_pow_right₀ (by norm_num)
          (Finset.card_le_card (Nat.primeFactors_mono hdvd hz.ne'))
      · apply Real.sqrt_le_sqrt
        exact_mod_cast Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hz)
          (Nat.gcd_dvd_gcd_of_dvd_left _ hdvd)
    _ = _ := by simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- Joint form and representation count at a positive represented value.
The pair maps to a primitive normal-form key and a bounded substitution
relative to a representative of that key. -/
theorem collision_pairs_of_value_le (S : Finset (BinaryQuadraticForm ℤ))
    (W : Finset (ℤ × ℤ)) (a z H K : ℕ) (ha : a ≠ 0) (hz : 0 < z)
    (hscale : (H : ℤ)^2 ≤ (a : ℤ)^2 * (K : ℤ)^2)
    (hS : ∀ F ∈ S, ∃ B : ℤ, F.b = 2*B ∧ F.a*F.c-B^2 = (a : ℤ)^2 ∧
      0 ≤ F.a ∧ F.a ≤ H ∧ 0 ≤ F.c ∧ F.c ≤ H) :
    (((S.product W).filter fun x => x.1.eval x.2.1 x.2.2 = (z : ℤ)).card : ℝ) ≤
      ((2*K+1 : ℕ) : ℝ)^4 * (z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card *
        Real.sqrt (Nat.gcd z (a^2) : ℝ) := by
  classical
  let E := (S.product W).filter fun x => x.1.eval x.2.1 x.2.2 = (z : ℤ)
  change (E.card : ℝ) ≤ _
  let d (x : E) := Int.gcd x.val.2.1 x.val.2.2
  have hn (x : E) : ∃ (q b c : ℤ) (g : CollisionSL2),
      0 < q ∧ 0 ≤ b ∧ b < q ∧ q*c-b^2 = (a : ℤ)^2 ∧
      (z : ℤ) = (d x : ℤ)^2*q ∧ g • x.val.1 = ⟨q, 2*b, c⟩ ∧
      x.val.2.1 = (g⁻¹) 0 0 * (d x : ℤ) ∧ x.val.2.2 = (g⁻¹) 1 0 * (d x : ℤ) := by
    have hx := Finset.mem_filter.mp x.property
    obtain ⟨B, hB, hdet, _⟩ := hS x.val.1 (Finset.mem_product.mp hx.1).1
    have hF : x.val.1 = ⟨x.val.1.a, 2*B, x.val.1.c⟩ := by ext <;> simp [hB]
    have he := hx.2
    rw [hF, BinaryQuadraticForm.eval_def] at he
    simpa only [← hF, d] using
      collisionAssembly_normalize x.val.1.a B x.val.1.c a x.val.2.1 x.val.2.2 z
        hdet he (by exact_mod_cast hz)
  choose q b c g hq hb₀ hbq hhdet hzq hform hfirst hsecond using hn
  let key (x : E) : ℕ × ℕ := ((q x).natAbs, (b x).natAbs)
  have hcq (x : E) : ((q x).natAbs : ℤ) = q x := Int.natAbs_of_nonneg (hq x).le
  have hcb (x : E) : ((b x).natAbs : ℤ) = b x := Int.natAbs_of_nonneg (hb₀ x)
  have hkey (x : E) : key x ∈ collisionNormalKeys a z := by
    have hdvd : ((q x).natAbs : ℤ) ∣ (z : ℤ) := by
      rw [hcq x]
      exact ⟨(d x : ℤ)^2, by rw [hzq x]; ring⟩
    have hmem : (q x).natAbs ∈ z.divisors :=
      Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp hdvd, hz.ne'⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨(q x).natAbs, hmem, Finset.mem_image.mpr ⟨(b x).natAbs, ?_, rfl⟩⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by exact_mod_cast (show ((b x).natAbs : ℤ) <
      ((q x).natAbs : ℤ) by rw [hcb x, hcq x]; exact hbq x)), ?_⟩
    have he : (((q x).natAbs : ℕ) : ℤ) ∣ (b x)^2 + (a : ℤ)^2 := by
      refine ⟨c x, ?_⟩
      rw [hcq x]
      linarith [hhdet x]
    have hr := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr he
    rw [← hcb x] at hr
    simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast] using hr
  have heq {x y : E} (h : key x = key y) :
      q x = q y ∧ b x = b y ∧ c x = c y ∧ d x = d y := by
    have hq' := congrArg (fun p : ℕ × ℕ => (p.1 : ℤ)) h
    have hb' := congrArg (fun p : ℕ × ℕ => (p.2 : ℤ)) h
    change ((q x).natAbs : ℤ) = ((q y).natAbs : ℤ) at hq'
    change ((b x).natAbs : ℤ) = ((b y).natAbs : ℤ) at hb'
    rw [hcq x, hcq y] at hq'
    rw [hcb x, hcb y] at hb'
    refine ⟨hq', hb', ?_, ?_⟩
    · have hdx := hhdet x
      rw [hq', hb'] at hdx
      exact mul_left_cancel₀ (hq y).ne' (by linarith [hhdet y, hdx])
    · have hs : (d x : ℤ)^2 = (d y : ℤ)^2 :=
        mul_right_cancel₀ (hq y).ne' (by
          have hh := (hzq x).symm.trans (hzq y)
          rwa [hq'] at hh)
      have habs := (sq_eq_sq_iff_abs_eq_abs (d x : ℤ) (d y : ℤ)).mp hs
      exact_mod_cast (show (d x : ℤ) = (d y : ℤ) by simpa only [abs_of_nonneg (Int.natCast_nonneg _)] using habs)
  have hfibre (k : ℕ × ℕ) (hk : k ∈ collisionNormalKeys a z) :
      ((Finset.univ : Finset E).filter fun x => key x = k).card ≤ (2*K+1)^4 := by
    let L := (Finset.univ : Finset E).filter fun x => key x = k
    change L.card ≤ _
    by_cases hL : L.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hL
      have hk₀ := (Finset.mem_filter.mp hx₀).2
      let U (x : L) := (g x.val)⁻¹ * g x₀
      have hkeyEq (x : L) : key x.val = key x₀ :=
        (Finset.mem_filter.mp x.property).2.trans hk₀.symm
      have hU (x : L) : U x • x₀.val.1 = x.val.val.1 := by
        obtain ⟨hq', hb', hc', _⟩ := heq (hkeyEq x)
        change ((g x.val)⁻¹ * g x₀) • x₀.val.1 = x.val.val.1
        rw [mul_smul, hform x₀, ← hq', ← hb', ← hc', ← hform x.val, inv_smul_smul]
      obtain ⟨B, hB, hdet, hA, hAH, hC, hCH⟩ := hS x₀.val.1
        (Finset.mem_product.mp (Finset.mem_filter.mp x₀.property).1).1
      have hF₀ : x₀.val.1 = ⟨x₀.val.1.a, 2*B, x₀.val.1.c⟩ := by ext <;> simp [hB]
      let box := Finset.Icc (-(K : ℤ)) (K : ℤ)
      have hbox (x : L) (i j : Fin 2) : U x i j ∈ box := by
        obtain ⟨_, _, _, _, hF₁A, _, hF₁C⟩ := hS x.val.val.1
          (Finset.mem_product.mp (Finset.mem_filter.mp x.val.property).1).1
        apply Finset.mem_Icc.mpr
        apply abs_le.mp
        apply collisionAssembly_sl2_box x₀.val.1.a B x₀.val.1.c a (U x) x.val.val.1 H K
          hdet (by exact_mod_cast ha) hA hAH hC hCH hscale _ hF₁A hF₁C i j
        rw [← hF₀]
        exact hU x
      let enc (x : L) (i j : Fin 2) : ↥box := ⟨U x i j, hbox x i j⟩
      have henc : Function.Injective enc := by
        intro x y hxy
        have hUU : U x = U y := by
          ext i j
          exact congrArg (fun f : Fin 2 → Fin 2 → ↥box => (f i j).val) hxy
        have hgxy : g x.val = g y.val := by
          have hi : (g x.val)⁻¹ = (g y.val)⁻¹ := mul_right_cancel hUU
          exact inv_injective hi
        have hFF : x.val.val.1 = y.val.val.1 := by rw [← hU x, ← hU y, hUU]
        have hdxy := (heq ((hkeyEq x).trans (hkeyEq y).symm)).2.2.2
        apply Subtype.ext
        apply Subtype.ext
        refine Prod.ext hFF (Prod.ext ?_ ?_)
        · rw [hfirst x.val, hfirst y.val, hgxy, hdxy]
        · rw [hsecond x.val, hsecond y.val, hgxy, hdxy]
      have hcard := Fintype.card_le_of_injective enc henc
      have hboxcard : box.card = 2*K+1 := by
        change (Finset.Icc (-(K : ℤ)) (K : ℤ)).card = 2*K+1
        rw [Int.card_Icc]
        omega
      simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hboxcard,
        ← pow_mul, show 2*2 = (4 : ℕ) by decide] using hcard
    · simp [Finset.not_nonempty_iff_eq_empty.mp hL]
  have hcnt : E.card ≤ (2*K+1)^4 * (collisionNormalKeys a z).card := by
    calc
      _ = (Finset.univ : Finset E).card := by simp
      _ = ∑ k ∈ collisionNormalKeys a z, ((Finset.univ : Finset E).filter fun x => key x = k).card :=
        Finset.card_eq_sum_card_fiberwise (fun x _ => hkey x)
      _ ≤ ∑ _k ∈ collisionNormalKeys a z, (2*K+1)^4 := Finset.sum_le_sum hfibre
      _ = _ := by simp [mul_comm]
  calc
    _ ≤ ((2*K+1 : ℕ) : ℝ)^4 * ((collisionNormalKeys a z).card : ℝ) := by exact_mod_cast hcnt
    _ ≤ ((2*K+1 : ℕ) : ℝ)^4 * ((z.divisors.card : ℝ) *
        (2 : ℝ)^z.primeFactors.card * Real.sqrt (Nat.gcd z (a^2) : ℝ)) :=
      mul_le_mul_of_nonneg_left (collisionNormalKeys_card_le a z hz) (by positivity)
    _ = _ := by ring

/-- Positivity and the zero case for a fixed positive-definite form. -/
private theorem collisionAssembly_eval_nonneg (A B C a u v : ℤ) (hdet : A*C-B^2 = a^2)
    (hC : 0 < C) : 0 ≤ A*u^2+2*B*u*v+C*v^2 := by
  have he := collision_complete_square A B C a u v hdet
  have hnon : 0 ≤ C*(A*u^2+2*B*u*v+C*v^2) := by
    rw [he]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  exact nonneg_of_mul_nonneg_right hnon hC

/-- Signed-box form count with the divisor losses displayed. A zero input
can contribute at most one pair per distinct form. -/
theorem collision_signed_box_form_count (S : Finset (BinaryQuadraticForm ℤ))
    (W : Finset (ℤ × ℤ)) (A B C : ℤ) (a H K M : ℕ) (L : ℝ)
    (ha : a ≠ 0) (hC : 0 < C) (hprim : Int.gcd (Int.gcd A B : ℤ) C = 1)
    (hdet : A*C-B^2 = (a : ℤ)^2) (hscale : (H : ℤ)^2 ≤ (a : ℤ)^2 * (K : ℤ)^2)
    (hL : 0 ≤ L)
    (hS : ∀ F ∈ S, ∃ B' : ℤ, F.b = 2*B' ∧ F.a*F.c-B'^2 = (a : ℤ)^2 ∧
      0 ≤ F.a ∧ F.a ≤ H ∧ 0 ≤ F.c ∧ F.c ≤ H)
    (hdiv : ∀ x ∈ (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M),
      let z := A*x.1^2+2*B*x.1*x.2+C*x.2^2
      0 < z → (z.natAbs.divisors.card : ℝ) * (2 : ℝ)^z.natAbs.primeFactors.card ≤ L) :
    (∑ x ∈ (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M),
      (((S.product W).filter fun y => y.1.eval y.2.1 y.2.2 =
        A*x.1^2+2*B*x.1*x.2+C*x.2^2).card : ℝ)) ≤
      (S.card : ℝ) + 4 * (((2*K+1 : ℕ) : ℝ)^4 * L) * ((a^2).divisors.card : ℝ) *
        ((M : ℝ)^2 + (2*M+1)*a) := by
  classical
  let X := (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M)
  let Q (x : ℤ × ℤ) := A*x.1^2+2*B*x.1*x.2+C*x.2^2
  let E (z : ℤ) := (S.product W).filter fun y => y.1.eval y.2.1 y.2.2 = z
  let K₀ := ((2*K+1 : ℕ) : ℝ)^4 * L
  let G (x : ℤ × ℤ) := collisionGcdWeight A B C (a : ℤ) x.1 x.2
  let Z (x : ℤ × ℤ) : ℝ := if x = (0,0) then S.card else 0
  have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  change (∑ x ∈ X, ((E (Q x)).card : ℝ)) ≤ _
  have hzero : (E 0).card ≤ S.card := by
    have hz (y : BinaryQuadraticForm ℤ × (ℤ × ℤ)) (hy : y ∈ E 0) : y.2 = (0,0) := by
      have hy' := Finset.mem_filter.mp hy
      obtain ⟨B', hB', he, _, _, _, _⟩ := hS y.1 (Finset.mem_product.mp hy'.1).1
      have hC' : y.1.c ≠ 0 := by
        intro h
        rw [h, mul_zero] at he
        nlinarith only [he, sq_nonneg B', sq_pos_of_ne_zero haZ]
      have hval := hy'.2
      rw [BinaryQuadraticForm.eval_def, hB'] at hval
      obtain ⟨h₁,h₂⟩ := (collision_eval_eq_zero_iff y.1.a B' y.1.c a y.2.1 y.2.2
        he haZ hC').mp hval
      exact Prod.ext h₁ h₂
    apply Finset.card_le_card_of_injOn Prod.fst
    · exact fun y hy => (Finset.mem_product.mp (Finset.mem_filter.mp hy).1).1
    · exact fun x hx y hy h => Prod.ext h ((hz x hx).trans (hz y hy).symm)
  have hpoint (x : ℤ × ℤ) (hx : x ∈ X) : ((E (Q x)).card : ℝ) ≤ Z x + K₀ * G x := by
    have hnon : 0 ≤ Q x := collisionAssembly_eval_nonneg A B C a x.1 x.2 hdet hC
    by_cases hQ : Q x = 0
    · obtain ⟨h₁,h₂⟩ := (collision_eval_eq_zero_iff A B C a x.1 x.2 hdet haZ hC.ne').mp hQ
      have hx₀ : x = (0,0) := Prod.ext h₁ h₂
      rw [hQ, show Z x = (S.card : ℝ) by simp [Z, hx₀]]
      exact (by exact_mod_cast hzero : ((E 0).card : ℝ) ≤ S.card).trans
        (le_add_of_nonneg_right (mul_nonneg hK₀ (Real.sqrt_nonneg _)))
    · have hpos : 0 < Q x := lt_of_le_of_ne hnon (Ne.symm hQ)
      let z := (Q x).natAbs
      have hz : 0 < z := Int.natAbs_pos.mpr hQ
      have hZ : (z : ℤ) = Q x := Int.natAbs_of_nonneg hnon
      have hcount := collision_pairs_of_value_le S W a z H K ha hz hscale hS
      change ((E (z : ℤ)).card : ℝ) ≤ _ at hcount
      rw [hZ] at hcount
      have hG : G x = Real.sqrt (Nat.gcd z (a^2) : ℝ) := by
        simp only [G, collisionGcdWeight, Int.gcd_def, Int.natAbs_pow, Int.natAbs_natCast, z, Q]
      have hw : (z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card ≤ L := hdiv x hx hpos
      calc
        _ ≤ _ := hcount
        _ = ((2*K+1 : ℕ) : ℝ)^4 * ((z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card) * G x := by
          rw [hG]
          ring
        _ ≤ K₀ * G x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hw (by positivity)) (Real.sqrt_nonneg _)
        _ ≤ _ := le_add_of_nonneg_left (by unfold Z; split <;> positivity)
  have hZsum : (∑ x ∈ X, Z x) ≤ (S.card : ℝ) := by
    simp only [Z, Finset.sum_ite_eq']
    split
    · exact le_rfl
    · positivity
  have hGsum : (∑ x ∈ X, G x) ≤
      4 * (((a^2).divisors.card : ℝ) * ((M : ℝ)^2 + (2*M+1)*a)) := by
    simpa only [Int.natAbs_natCast] using
      collision_gcd_signed_box_sum A B C a M haZ hprim hdet
  calc
    _ ≤ ∑ x ∈ X, (Z x + K₀ * G x) := Finset.sum_le_sum hpoint
    _ = (∑ x ∈ X, Z x) + K₀ * ∑ x ∈ X, G x := by rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ (S.card : ℝ) + K₀ * (4 * (((a^2).divisors.card : ℝ) *
        ((M : ℝ)^2 + (2*M+1)*a))) :=
      add_le_add hZsum (mul_le_mul_of_nonneg_left hGsum hK₀)
    _ = _ := by dsimp only [K₀]; ring

end Kontorovich.ApollonianLocalGlobal
