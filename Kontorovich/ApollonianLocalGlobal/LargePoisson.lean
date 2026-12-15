module

public import Kontorovich.ApollonianLocalGlobal.MinorPoisson
public import Kontorovich.ApollonianLocalGlobal.ShiftedForms

/-! BK (9.4) before integration in β. Preserve the norm of every paired
complete sum so the large-denominator argument can treat its diagonals
and off-diagonals separately. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open CircleMethod
open scoped BigOperators

/-- The arithmetic factor in the large-arc square at one pair of form
occurrences and integer frequencies. -/
def largePair {c : ℕ} [NeZero c] (u : ℕ) (h : minorDenominator c u ∣ c)
    (U : (ZMod (minorDenominator c u))ˣ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (w w' : List (Fin 4)) (n m : Fin 2 → ℤ) : ℝ :=
  letI : NeZero (minorDenominator c u) := minorDenominator_neZero c u
  let v := frame s w σ
  let v' := frame s w' σ
  let f := form v
  let g := form v'
  ‖pairedAt h (PhaseData.ofMinor u f.a (f.b / 2) f.c (n 0, n 1))
    (PhaseData.ofMinor u g.a (g.b / 2) g.c (m 0, m 1)) U (v' 0 - v 0)‖

/-- The truncated Poisson square summed over the reduced numerators. The
common coefficient bound B includes the Poisson Jacobian. -/
theorem large_poisson_square_le {ι : Type*} (I : Finset ι) (J : Finset (Fin 2 → ℤ))
    (s : Seed) (w : ι → List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (c : ℕ) [NeZero c] (u : ℕ) (h : minorDenominator c u ∣ c)
    (U : (ZMod (minorDenominator c u))ˣ) (X β B : ℝ) (hB : 0 ≤ B)
    (χ : ι → OscillatoryPlane → ℂ) :
    let q₀ := minorDenominator c u
    letI : NeZero q₀ := minorDenominator_neZero c u
    let a (i : ι) := frame s (w i) σ 0
    let F (i : ι) := form (frame s (w i) σ)
    let L (i : ι) (n : Fin 2 → ℤ) :=
      minorPoissonWeight (χ i) X q₀ u (F i).a ((F i).b / 2) (F i).c β n
    (∀ i ∈ I, ∀ n ∈ J, ‖L i n‖ ≤ B) →
    (∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, ∑ n ∈ J, minorCompletedTerm h U β (a i)
      (PhaseData.ofMinor u (F i).a ((F i).b / 2) (F i).c (n 0, n 1)) (L i n) r‖^2) ≤
      B^2 * ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ J, ∑ m ∈ J, largePair u h U s σ (w i) (w j) n m := by
  classical
  intro q₀ a F L hL
  let _ : NeZero q₀ := minorDenominator_neZero c u
  let P := I.product J
  let f (p : ι × (Fin 2 → ℤ)) : PhaseData q₀ :=
    PhaseData.ofMinor u (F p.1).a ((F p.1).b / 2) (F p.1).c (p.2 0, p.2 1)
  let S (p p' : ι × (Fin 2 → ℤ)) :=
    (L p.1 p.2 * star (L p'.1 p'.2) * stdExp (β * ((a p'.1 - a p.1 : ℤ) : ℝ))) *
      pairedAt h (f p) (f p') U (a p'.1 - a p.1)
  let E : ℝ := ∑ r : (ZMod c)ˣ, ‖∑ i ∈ I, ∑ n ∈ J,
    minorCompletedTerm h U β (a i) (f (i, n)) (L i n) r‖^2
  have he : (E : ℂ) = ∑ p ∈ P, ∑ p' ∈ P, S p p' := by
    simpa only [E, P, F, L, S, f, Finset.product_eq_sprod, Finset.sum_product] using
      minor_poisson_square_open u X β P (fun i => (F i).a) (fun i => (F i).b / 2)
        (fun i => (F i).c) a χ h U
  have hnorm : E = ‖∑ p ∈ P, ∑ p' ∈ P, S p p'‖ := by
    have hn := congrArg norm he
    rw [Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ E from Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hn
    exact hn
  have ht (p p' : ι × (Fin 2 → ℤ)) (hp : p ∈ P) (hp' : p' ∈ P) :
      ‖S p p'‖ ≤ B^2 * largePair u h U s σ (w p.1) (w p'.1) p.2 p'.2 := by
    obtain ⟨hi, hn⟩ := Finset.mem_product.mp hp
    obtain ⟨hi', hn'⟩ := Finset.mem_product.mp hp'
    have hβ : ‖stdExp (β * ((a p'.1 - a p.1 : ℤ) : ℝ))‖ = 1 := by
      simp [stdExp_def, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
    simp only [S, norm_mul, norm_star, hβ, mul_one]
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (hL _ hi _ hn) (hL _ hi' _ hn') (norm_nonneg _) hB) (norm_nonneg _)
  change E ≤ _
  rw [hnorm]
  calc
    _ ≤ ∑ p ∈ P, ∑ p' ∈ P, ‖S p p'‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p ∈ P, ∑ p' ∈ P, B^2 * largePair u h U s σ (w p.1) (w p'.1) p.2 p'.2 :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun p' hp' => ht p p' hp hp'
    _ = _ := by
      simp only [P, Finset.product_eq_sprod, Finset.sum_product, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

end Kontorovich.ApollonianLocalGlobal
