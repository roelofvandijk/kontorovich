module

public import Kontorovich.ApollonianLocalGlobal.CollisionAssemblyTotals
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Kontorovich.ApollonianLocalGlobal.CollisionAssemblyLoss

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open TauCeti
open scoped BigOperators

private theorem collisionAssembly_value_le (A B C a u v : ℤ) (H M : ℕ)
    (hdet : A*C-B^2 = a^2) (_hA : 0 ≤ A) (hAH : A ≤ H) (hC : 0 ≤ C) (hCH : C ≤ H)
    (hu : |u| ≤ (M : ℤ)) (hv : |v| ≤ (M : ℤ)) :
    A*u^2+2*B*u*v+C*v^2 ≤ (4 : ℤ)*H*M^2 := by
  have hH : (0 : ℤ) ≤ H := by positivity
  have hB : |B| ≤ (H : ℤ) := by
    have hs : B^2 ≤ (H : ℤ)^2 := calc
      _ ≤ A*C := by linarith [sq_nonneg a]
      _ ≤ (H : ℤ)*(H : ℤ) := mul_le_mul hAH hCH hC hH
      _ = _ := (pow_two _).symm
    simpa only [abs_of_nonneg hH] using sq_le_sq.mp hs
  have hus : u^2 ≤ (M : ℤ)^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg (Int.natCast_nonneg M)] using hu)
  have hvs : v^2 ≤ (M : ℤ)^2 := sq_le_sq.mpr (by simpa only [abs_of_nonneg (Int.natCast_nonneg M)] using hv)
  calc
    _ ≤ A*u^2 + |2 * B * u * v| + C*v^2 := by gcongr; exact le_abs_self _
    _ = A*u^2 + 2 * |B| * |u| * |v| + C*v^2 := by simp only [abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)]
    _ ≤ (H : ℤ)*M^2 + 2*H*M*M + H*M^2 := by gcongr
    _ = _ := by ring

/-- BK Proposition 5.14 for distinct forms. On the paper's shell, `H` is a
constant times `T`, and `K` is fixed since the common shift `a` is comparable
to `T`. The count includes the origin. -/
private theorem collision_prop_5_14_distinct (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (S : Finset (BinaryQuadraticForm ℤ)) (W : Finset (ℤ × ℤ))
      (A B C : ℤ) (a H M : ℕ), a ≠ 0 → a ≤ H → 0 < M →
      0 ≤ A → A ≤ H → 0 < C → C ≤ H →
      Int.gcd (Int.gcd A B : ℤ) C = 1 → A*C-B^2 = (a : ℤ)^2 →
      (H : ℤ)^2 ≤ (a : ℤ)^2 * (K : ℤ)^2 →
      (∀ F ∈ S, ∃ B' : ℤ, F.b = 2*B' ∧ F.a*F.c-B'^2 = (a : ℤ)^2 ∧
        0 ≤ F.a ∧ F.a ≤ H ∧ 0 ≤ F.c ∧ F.c ≤ H) →
      (∑ x ∈ (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M),
        (((S.product W).filter fun y => y.1.eval y.2.1 y.2.2 =
          A*x.1^2+2*B*x.1*x.2+C*x.2^2).card : ℝ)) ≤
        D * ((H : ℝ)*M)^ε * ((M : ℝ)^2 + (H : ℝ)*M) := by
  let η := ε/4
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨C₁, hC₁, hloss⟩ := collision_normal_key_loss_subpower η hη
  obtain ⟨C₂, hC₂, hτloss⟩ := collision_divisor_card_subpower η hη
  let K₀ := ((2*K+1 : ℕ) : ℝ)^4
  have hK₀ : 0 < K₀ := by dsimp [K₀]; positivity
  refine ⟨13*K₀*C₁*C₂*(4 : ℝ)^η, by positivity, ?_⟩
  intro S W A B C a H M ha haH hM hA hAH hC hCH hprim hdet hscale hS
  have hH : 0 < H := (Nat.pos_of_ne_zero ha).trans_le haH
  let t := (H : ℝ)*M
  let V := (M : ℝ)^2 + (H : ℝ)*M
  let L := C₁ * (4*t^2)^η
  have ht : 0 < t := by dsimp [t]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hHr : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hHM : (H : ℝ) ≤ t := le_mul_of_one_le_right (by positivity) hMr
  have hHs : (H : ℝ) ≤ (H : ℝ)^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right (by positivity) hHr
  have hts : t ≤ t^2 := by
    rw [pow_two]
    exact le_mul_of_one_le_right ht.le (hHr.trans hHM)
  have hbudget (z : ℕ) (hz : z ≠ 0) (hle : (z : ℝ) ≤ 4*t^2) :
      (z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card ≤ L :=
    (hloss z hz).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hle hη.le) hC₁.le)
  have hdivS (z : ℕ) (hz : z ∈ Finset.Icc 1 H) :
      (z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card ≤ L := by
    obtain ⟨hz₀,hzH⟩ := Finset.mem_Icc.mp hz
    exact hbudget z (Nat.ne_of_gt hz₀)
      ((show (z : ℝ) ≤ H by exact_mod_cast hzH).trans (hHM.trans (hts.trans (by nlinarith))))
  have hdivQ (x : ℤ × ℤ)
      (hx : x ∈ (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M)) :
      let z := A*x.1^2+2*B*x.1*x.2+C*x.2^2
      0 < z → (z.natAbs.divisors.card : ℝ) * (2 : ℝ)^z.natAbs.primeFactors.card ≤ L := by
    intro z hz
    obtain ⟨hxu,hxv⟩ := Finset.mem_product.mp hx
    have hu := abs_le.mpr ⟨(Finset.mem_Ioo.mp hxu).1.le, (Finset.mem_Ioo.mp hxu).2.le⟩
    have hv := abs_le.mpr ⟨(Finset.mem_Ioo.mp hxv).1.le, (Finset.mem_Ioo.mp hxv).2.le⟩
    have hZ : (z.natAbs : ℤ) = z := Int.natAbs_of_nonneg hz.le
    have hle : (z.natAbs : ℤ) ≤ (4 : ℤ)*H*M^2 := by
      rw [hZ]
      exact collisionAssembly_value_le A B C a x.1 x.2 H M hdet hA hAH hC.le hCH hu hv
    apply hbudget z.natAbs (Int.natAbs_pos.mpr hz.ne').ne'
    calc
      _ ≤ 4*(H : ℝ)*(M : ℝ)^2 := by exact_mod_cast hle
      _ ≤ 4*(H : ℝ)^2*(M : ℝ)^2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hHs (by norm_num)) (by positivity)
      _ = _ := by dsimp [t]; ring
  have hτ : ((a^2).divisors.card : ℝ) ≤ C₂ * (t^2)^η := by
    refine (hτloss (a^2) (pow_ne_zero _ ha)).trans (mul_le_mul_of_nonneg_left ?_ hC₂.le)
    apply Real.rpow_le_rpow (by positivity) ?_ hη.le
    rw [Nat.cast_pow]
    have haa : (a : ℝ) ≤ H := by exact_mod_cast haH
    exact pow_le_pow_left₀ (by positivity) (haa.trans hHM) 2
  have hform := collision_total_form_card_le S a H K L ha hL hscale hS hdivS
  have hsigned := collision_signed_box_form_count S W A B C a H K M L ha hC hprim hdet
    hscale hL hS hdivQ
  change _ ≤ (S.card : ℝ) + 4*(K₀*L)*((a^2).divisors.card : ℝ)*
    ((M : ℝ)^2+(2*M+1)*a) at hsigned
  change (S.card : ℝ) ≤ K₀ * L * ((a^2).divisors.card : ℝ) * H at hform
  have hgeo : (H : ℝ)+4*((M : ℝ)^2 + (2*M+1)*a) ≤ 13*V := by
    have haa : (a : ℝ) ≤ H := by exact_mod_cast haH
    have hmul : (2*(M : ℝ)+1)*(a : ℝ) ≤ 3*(M : ℝ)*(H : ℝ) :=
      mul_le_mul (by linarith) haa (by positivity) (by positivity)
    dsimp [V]
    dsimp [t] at hHM
    linarith [sq_nonneg (M : ℝ)]
  have hlossProd : L * ((a^2).divisors.card : ℝ) ≤ C₁ * C₂ * (4 : ℝ)^η * t^ε := by
    calc
      _ ≤ L * (C₂ * (t^2)^η) := mul_le_mul_of_nonneg_left hτ hL
      _ = C₁*C₂*(4 : ℝ)^η * ((t^2)^η * (t^2)^η) := by
        dsimp only [L]
        rw [Real.mul_rpow (by norm_num) (sq_nonneg t)]
        ring
      _ = _ := by
        rw [← Real.rpow_add (sq_pos_of_pos ht), ← Real.rpow_natCast_mul ht.le]
        congr 2
        dsimp [η]
        ring
  calc
    _ ≤ _ := hsigned
    _ ≤ K₀ * L * ((a^2).divisors.card : ℝ) * ((H : ℝ)+4*((M : ℝ)^2 + (2*M+1)*a)) := by
      linarith
    _ ≤ K₀ * L * ((a^2).divisors.card : ℝ) * (13*V) := by gcongr
    _ = K₀ * (L * ((a^2).divisors.card : ℝ)) * (13*V) := by ring
    _ ≤ K₀ * (C₁*C₂*(4 : ℝ)^η * t^ε) * (13*V) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlossProd hK₀.le) (by positivity)
    _ = _ := by change _ = (13*K₀*C₁*C₂*(4 : ℝ)^η) * t^ε * V; ring

/-- Multiply the distinct-form collision bound by the maximum number of word
pairs representing one form. This counts repeated factorizations in the indexed family. -/
private theorem collision_indexed_sum_le {ι : Type*} (I : Finset ι) (F : ι → BinaryQuadraticForm ℤ)
    (X W : Finset (ℤ × ℤ)) (Q : ℤ × ℤ → ℤ) (J : ℕ)
    (hJ : ∀ f : BinaryQuadraticForm ℤ, (I.filter fun i => F i = f).card ≤ J) :
    (∑ x ∈ X, (((I.product W).filter fun y => (F y.1).eval y.2.1 y.2.2 = Q x).card : ℝ)) ≤
      (J : ℝ) * ∑ x ∈ X, ((((I.image F).product W).filter fun y =>
        y.1.eval y.2.1 y.2.2 = Q x).card : ℝ) := by
  classical
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  let P := (I.product W).filter fun y => (F y.1).eval y.2.1 y.2.2 = Q x
  let E := ((I.image F).product W).filter fun y => y.1.eval y.2.1 y.2.2 = Q x
  let f (z : ι × (ℤ × ℤ)) := (F z.1, z.2)
  have hsub : P.image f ⊆ E := by
    intro y hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hz', hval⟩ := Finset.mem_filter.mp hz
    obtain ⟨hI,hW⟩ := Finset.mem_product.mp hz'
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_image_of_mem F hI, hW⟩, hval⟩
  have hfib (y : BinaryQuadraticForm ℤ × (ℤ × ℤ)) (_ : y ∈ P.image f) :
      (P.filter fun z => f z = y).card ≤ J := by
    refine (Finset.card_le_card_of_injOn Prod.fst ?_ ?_).trans (hJ y.1)
    · intro z hz
      have ⟨hp, he⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1,
        congrArg Prod.fst he⟩
    · intro z hz z' hz' h
      have he := (Finset.mem_filter.mp hz).2.trans (Finset.mem_filter.mp hz').2.symm
      exact Prod.ext h (congrArg (fun w : BinaryQuadraticForm ℤ × (ℤ × ℤ) => w.2) he)
  have hcount : P.card ≤ E.card * J := calc
    _ = ∑ y ∈ P.image f, (P.filter fun z => f z = y).card := Finset.card_eq_sum_card_image f P
    _ ≤ ∑ _y ∈ P.image f, J := Finset.sum_le_sum hfib
    _ = (P.image f).card * J := by simp
    _ ≤ _ := Nat.mul_le_mul_right J (Finset.card_le_card hsub)
  change (P.card : ℝ) ≤ (J : ℝ) * (E.card : ℝ)
  rw [mul_comm]
  exact_mod_cast hcount

/-- Proposition 5.14 on the indexed family with occurrence factor `J`. -/
theorem collision_prop_5_14_indexed {ι : Type*} (K : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ D : ℝ, 0 < D ∧ ∀ (I : Finset ι) (F : ι → BinaryQuadraticForm ℤ) (W : Finset (ℤ × ℤ))
      (A B C : ℤ) (a H M J : ℕ), a ≠ 0 → a ≤ H → 0 < M →
      0 ≤ A → A ≤ H → 0 < C → C ≤ H →
      Int.gcd (Int.gcd A B : ℤ) C = 1 → A*C-B^2 = (a : ℤ)^2 →
      (H : ℤ)^2 ≤ (a : ℤ)^2 * (K : ℤ)^2 →
      (∀ f ∈ I.image F, ∃ B' : ℤ, f.b = 2*B' ∧ f.a*f.c-B'^2 = (a : ℤ)^2 ∧
        0 ≤ f.a ∧ f.a ≤ H ∧ 0 ≤ f.c ∧ f.c ≤ H) →
      (∀ f : BinaryQuadraticForm ℤ, (I.filter fun i => F i = f).card ≤ J) →
      (∑ x ∈ (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M),
        (((I.product W).filter fun y => (F y.1).eval y.2.1 y.2.2 =
          A*x.1^2+2*B*x.1*x.2+C*x.2^2).card : ℝ)) ≤
        (J : ℝ) * (D * ((H : ℝ)*M)^ε * ((M : ℝ)^2 + (H : ℝ)*M)) := by
  obtain ⟨D, hD, hcount⟩ := collision_prop_5_14_distinct K ε hε
  refine ⟨D, hD, ?_⟩
  intro I F W A B C a H M J ha haH hM hA hAH hC hCH hprim hdet hscale hS hJ
  let X := (Finset.Ioo (-(M : ℤ)) M).product (Finset.Ioo (-(M : ℤ)) M)
  let Q (x : ℤ × ℤ) := A*x.1^2+2*B*x.1*x.2+C*x.2^2
  exact (collision_indexed_sum_le I F X W Q J hJ).trans
    (mul_le_mul_of_nonneg_left (hcount (I.image F) W A B C a H M ha haH hM hA hAH
      hC hCH hprim hdet hscale hS) (by positivity))

end Kontorovich.ApollonianLocalGlobal
