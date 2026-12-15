module
public import Kontorovich.ApollonianLocalGlobal.MinorSmall

/-! BK (8.2) and (9.1). On a Farey arc a single frequency box works
for every form. The extra cutoff Y makes the discarded tail quantitative. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff
open CircleMethod

theorem minor_farey_tail (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c q₀ : ℕ} [NeZero c] [NeZero q₀]
      (h : q₀ ∣ c) (U : (ZMod q₀)ˣ) (r : (ZMod c)ˣ)
      (X : ℝ) (u : ℕ) (A B C a : ℤ) (β Y T D : ℝ) (M : ℕ), 0 < X → 0 < u → 1 ≤ Y → 0 < T → 0 ≤ D →
      |β| * T * X * c ≤ 1 → 4*R*(4*|(A:ℝ)|+4*|(B:ℝ)|+|(C:ℝ)|) ≤ D*T →
      (u:ℝ)*D ≤ M → Y*u*c ≤ X*M →
      let x := X * ((u:ℝ) * q₀)⁻¹
      let J := Finset.Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
      let G (n : Fin 2 → ℤ) := minorCompletedTerm h U β a
        (PhaseData.ofMinor u A B C (n 0, n 1)) (minorPoissonWeight χ X q₀ u A B C β n) r
      ‖(∑' n, G n) - ∑ n ∈ J, G n‖ ≤ K * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3) := by
  obtain ⟨K,hK,hb⟩ := minor_completed_box_error χ hχ hcompact R hR hsupp N
  refine ⟨K,hK,?_⟩
  intro c q _ _ h U r X u A B C a β Y T D M hx hu hy ht hd ha hf hm hm' x J G
  apply hb h U r X u A B C a β Y M hx hu hy
  have hq : (q:ℝ) ≤ c := by exact_mod_cast Nat.le_of_dvd (NeZero.pos _) h
  have hp : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  apply max_le <;> rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  · have hh := mul_le_mul_of_nonneg_left hq (show 0 ≤ Y*u by positivity)
    linarith
  · have hβ := (mul_le_mul_of_nonneg_left hq (show 0 ≤ |β| *T*X by positivity)).trans ha
    have hg := (minor_hessian_mass X R β hR u A B C).trans
      (mul_le_mul_of_nonneg_left hf (by positivity))
    refine (mul_le_mul_of_nonneg_right hg (show 0 ≤ (u:ℝ)*q by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left hβ (show 0 ≤ X*u*D by positivity),
      mul_le_mul_of_nonneg_left hm hx.le,hx]

theorem minor_square_with_error {ι ρ : Type*} [Fintype ρ] (I : Finset ι)
    (F G : ι → ρ → ℂ) (E : ℝ) (h : ∀ i ∈ I, ∀ r, ‖F i r - G i r‖ ≤ E) :
    (∑ r, ‖∑ i ∈ I, F i r‖^2) ≤ 2*(∑ r, ‖∑ i ∈ I, G i r‖^2) +
      2*Fintype.card ρ*((I.card:ℝ)*E)^2 := by
  have hh (r : ρ) : ‖∑ i ∈ I, F i r‖^2 ≤
      2*‖∑ i ∈ I, G i r‖^2 + 2*((I.card:ℝ)*E)^2 := by
    have he : ‖(∑ i ∈ I, F i r) - ∑ i ∈ I, G i r‖ ≤ (I.card:ℝ)*E := by
      rw [← Finset.sum_sub_distrib]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i hi => h i hi r)).trans_eq
        (by rw [Finset.sum_const,nsmul_eq_mul]))
    have ha := norm_sub_norm_le (∑ i ∈ I, F i r) (∑ i ∈ I, G i r)
    have hb := pow_le_pow_left₀ (norm_nonneg _) (sub_le_iff_le_add'.mp (ha.trans he)) 2
    nlinarith [sq_nonneg (‖∑ i ∈ I, G i r‖ - (I.card:ℝ)*E)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun r _ => hh r)).trans_eq ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  ring

end Kontorovich.ApollonianLocalGlobal
