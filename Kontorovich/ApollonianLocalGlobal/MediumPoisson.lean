module

public import Kontorovich.ApollonianLocalGlobal.MediumCorrelation
public import Kontorovich.ApollonianLocalGlobal.MinorPoisson
import Mathlib.Tactic.Ring

/-! BK (8.2)–(8.5) before integration in β. The coherent numerator square
retains each form occurrence and each selected integer frequency. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open CircleMethod
open scoped BigOperators

/-- At one denominator and real offset, sum over reduced numerators before
bounding the paired complete sums. B bounds the Poisson coefficients with
their u⁻² Jacobian included. -/
theorem medium_poisson_square_le (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {ι : Type*} (I : Finset ι) (J : Finset (Fin 2 → ℤ)) (s : Seed)
        (w : ι → List (Fin 4)) (σ : ι → Equiv.Perm (Fin 4)) (a : ι → ℕ)
        (_ha : ∀ i ∈ I, frame s (w i) (σ i) 0 = (a i : ℤ))
        (c : ℕ) [NeZero c] (u : ℕ)
        (h : minorDenominator c u ∣ c) (U : (ZMod (minorDenominator c u))ˣ)
        (X β B : ℝ) (_hB : 0 ≤ B) (χ : ι → OscillatoryPlane → ℂ),
        let q₀ := minorDenominator c u
        letI : NeZero q₀ := minorDenominator_neZero c u
        let F i := form (frame s (w i) (σ i))
        let L (i : ι) (n : Fin 2 → ℤ) :=
          minorPoissonWeight (χ i) X q₀ u (F i).a ((F i).b / 2) (F i).c β n
        (∀ i ∈ I, ∀ n ∈ J, ‖L i n‖ ≤ B) →
        (∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, ∑ n ∈ J, minorCompletedTerm h U β (a i : ℤ)
          (PhaseData.ofMinor u (F i).a ((F i).b / 2) (F i).c (n 0, n 1)) (L i n) r‖^2) ≤
          (K * (c : ℝ)^ε * ((c : ℝ) / q₀)^2 / (c : ℝ)^(5/4 : ℝ)) *
            ((J.card : ℝ) * B)^2 * ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c := by
  classical
  obtain ⟨K, hK, H⟩ := medium_frame_paired ε hε
  refine ⟨K, hK, ?_⟩
  intro ι I J s w σ a ha c _ u h U X β B hB χ q₀ F L hL
  let _ : NeZero q₀ := minorDenominator_neZero c u
  let P := I.product J
  let v (p : ι × (Fin 2 → ℤ)) : ZMod q₀ × ZMod q₀ := (p.2 0, p.2 1)
  let f (p : ι × (Fin 2 → ℤ)) := PhaseData.ofMinor u (F p.1).a ((F p.1).b / 2) (F p.1).c (v p)
  let D := K * (c : ℝ)^ε * ((c : ℝ) / q₀)^2 / (c : ℝ)^(5/4 : ℝ)
  let S (p p' : ι × (Fin 2 → ℤ)) :=
    (L p.1 p.2 * star (L p'.1 p'.2) * stdExp (β * (((a p'.1 : ℤ) - a p.1 : ℤ) : ℝ))) *
      pairedAt h (f p) (f p') U (a p'.1 - (a p.1 : ℤ))
  let E : ℝ := ∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, ∑ n ∈ J,
    minorCompletedTerm h U β (a i : ℤ) (PhaseData.ofMinor u (F i).a ((F i).b / 2)
      (F i).c (n 0, n 1)) (L i n) r‖^2
  have he : (E : ℂ) = ∑ p ∈ P, ∑ p' ∈ P, S p p' := by
    simpa only [E, P, F, L, S, f, v, Finset.product_eq_sprod, Finset.sum_product] using
      minor_poisson_square_open u X β P (fun i => (F i).a) (fun i => (F i).b / 2)
        (fun i => (F i).c) (fun i => (a i : ℤ)) χ h U
  have hnorm : E = ‖∑ p ∈ P, ∑ p' ∈ P, S p p'‖ := by
    have hn := congrArg norm he
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ E from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hn
    exact hn
  have ht (p p' : ι × (Fin 2 → ℤ)) (hp : p ∈ P) (hp' : p' ∈ P) :
      ‖S p p'‖ ≤ (D * B^2) * mediumWeight (a p.1) (a p'.1) c := by
    obtain ⟨hi, hn⟩ := Finset.mem_product.mp hp
    obtain ⟨hi', hn'⟩ := Finset.mem_product.mp hp'
    have hc := H s (w p.1) (w p'.1) (σ p.1) (σ p'.1) q₀ c h U u (v p) (v p')
      (a p.1) (a p'.1) (ha _ hi) (ha _ hi')
    have hbound : ‖pairedAt h (f p) (f p') U (a p'.1 - (a p.1 : ℤ))‖ ≤
        D * mediumWeight (a p.1) (a p'.1) c := by
      exact hc.trans_eq (by dsimp only [D]; ring)
    have hβ : ‖stdExp (β * (((a p'.1 : ℤ) - a p.1 : ℤ) : ℝ))‖ = 1 := by
      simp [stdExp_def, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    simp only [S, norm_mul, norm_star, hβ, mul_one]
    calc
      _ ≤ (B * B) * (D * mediumWeight (a p.1) (a p'.1) c) :=
        mul_le_mul (mul_le_mul (hL _ hi _ hn) (hL _ hi' _ hn') (norm_nonneg _) hB)
          hbound (norm_nonneg _) (mul_nonneg hB hB)
      _ = _ := by ring
  change E ≤ D * ((J.card : ℝ) * B)^2 * ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c
  rw [hnorm]
  calc
    _ ≤ ∑ p ∈ P, ∑ p' ∈ P, ‖S p p'‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p ∈ P, ∑ p' ∈ P, (D * B^2) * mediumWeight (a p.1) (a p'.1) c :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => ht p p' hp hp'
    _ = _ := by
      simp only [P, Finset.product_eq_sprod, Finset.sum_product, Finset.sum_const, nsmul_eq_mul]
      simp_rw [← mul_assoc, ← Finset.mul_sum]
      ring

end Kontorovich.ApollonianLocalGlobal
