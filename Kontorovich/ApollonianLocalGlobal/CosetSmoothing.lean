module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The quantitative deductions in BK Lemmas 5.1 and 5.3. The shell
and moving-cut boundary estimates and the uniform matrix-coefficient
bound enter as analytic inputs. The smoothing radii and output exponents
are explicit. -/

public section
namespace Kontorovich.ApollonianLocalGlobal

/-- Take the first bump in the chart (g=c^{-1}u). Unfolding puts both
perturbations outside the coset element. In the weighted shell use
`c = a⁻¹ * g₀` and the test evaluated at `a * (u⁻¹ * (c * γ) * v)`.
The bump is periodized from a fixed identity bump in this chart. Left
translation commutes with the right-action derivatives of the bump. -/
private theorem smoothing_unfold_center {G : Type*} [Group G] (c u γ v : G) :
    (c⁻¹ * u)⁻¹ * γ * v = u⁻¹ * (c * γ) * v := by
  simp [mul_assoc]

/-- A fixed identity chart separated for the full discrete group is also
separated for the chart centered at any element of that group, at every
intermediate level. This is the support-overlap condition for periodizing
the local bumps with the same Sobolev bound. -/
private theorem smoothing_center_separated {G : Type*} [Group G]
    (Γ H : Subgroup G) (hH : H ≤ Γ) (U : Set G) {c : G} (hc : c ∈ Γ)
    (hU : ∀ u ∈ U, ∀ v ∈ U, u * v⁻¹ ∈ Γ → u = v)
    {u v : G} (hu : u ∈ U) (hv : v ∈ U) {γ : G} (hγ : γ ∈ H)
    (he : γ * (c⁻¹ * v) = c⁻¹ * u) : u = v := by
  apply hU u hu v hv
  have he' : u = c * γ * c⁻¹ * v := by
    calc
      u = c * (c⁻¹ * u) := by simp
      _ = c * (γ * (c⁻¹ * v)) := by rw [he]
      _ = c * γ * c⁻¹ * v := by simp only [mul_assoc]
  rw [he', mul_inv_cancel_right]
  exact Γ.mul_mem (Γ.mul_mem hc (hH hγ)) (Γ.inv_mem hc)

/-- Compare the two sharp counts through the common ground contribution.
The coefficient `1 / d` scales both the ground term and the level-one
error. The bounds on each level can be taken uniformly in the coset. -/
theorem smoothing_cover_compare (Nq N1 Hq H1 B : ℂ) (d Sq S1 Mq M1 : ℝ)
    (hd : 1 ≤ d)
    (hsq : ‖Nq - Hq‖ ≤ Sq) (hs1 : ‖N1 - H1‖ ≤ S1)
    (hmq : ‖Hq - d⁻¹ • B‖ ≤ Mq) (hm1 : ‖H1 - B‖ ≤ M1) :
    ‖Nq - d⁻¹ • N1‖ ≤ Sq + S1 + Mq + M1 := by
  have hdpos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  have hscale : d⁻¹ ≤ 1 := (inv_le_one₀ hdpos).2 hd
  have hscale' : 0 ≤ d⁻¹ := inv_nonneg.mpr hdpos.le
  have hbase : ‖d⁻¹ • (H1 - B)‖ ≤ M1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale']
    exact (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans (by simpa using hm1)
  have hsharp : ‖d⁻¹ • (N1 - H1)‖ ≤ S1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hscale']
    exact (mul_le_mul_of_nonneg_right hscale (norm_nonneg _)).trans (by simpa using hs1)
  have hmid : ‖Hq - d⁻¹ • H1‖ ≤ Mq + M1 := by
    rw [show Hq - d⁻¹ • H1 = (Hq - d⁻¹ • B) - d⁻¹ • (H1 - B) by
      rw [smul_sub]
      abel]
    exact (norm_sub_le _ _).trans (add_le_add hmq hbase)
  rw [show Nq - d⁻¹ • N1 = ((Nq - Hq) + (Hq - d⁻¹ • H1)) - d⁻¹ • (N1 - H1) by
    rw [smul_sub]
    abel]
  calc
    _ ≤ ‖(Nq - Hq) + (Hq - d⁻¹ • H1)‖ + ‖d⁻¹ • (N1 - H1)‖ := norm_sub_le _ _
    _ ≤ (Sq + (Mq + M1)) + S1 :=
      add_le_add ((norm_add_le _ _).trans (add_le_add hsq hmid)) hsharp
    _ = _ := by ring

/-- The two terms in the BK balance have the same powers of the shell
radius and of the phase parameter. `r` remains free to enforce an
absolute upper bound on the bump radius. -/
private theorem smoothing_balance (Y K r δ ε : ℝ) (hY : 0 < Y) (hK : 0 < K) (hr : 0 < r) :
    let η := r * Y ^ (-ε / 11) * K ^ (-(1 : ℝ) / 11)
    η * K * Y ^ δ = r * (Y ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11)) ∧
      Y ^ (δ - ε) * η ^ (-(10 : ℝ)) =
        r ^ (-(10 : ℝ)) * (Y ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11)) := by
  dsimp only
  constructor
  · calc
      _ = r * ((Y ^ (-ε / 11) * Y ^ δ) * (K ^ (-(1 : ℝ) / 11) * K ^ (1 : ℝ))) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hY, ← Real.rpow_add hK]
        rw [show -ε / 11 + δ = δ - ε / 11 by ring,
          show -(1 : ℝ) / 11 + 1 = 10 / 11 by norm_num]
  · rw [Real.mul_rpow (mul_nonneg hr.le (Real.rpow_nonneg hY.le _))
      (Real.rpow_nonneg hK.le _), Real.mul_rpow hr.le (Real.rpow_nonneg hY.le _),
      ← Real.rpow_mul hY.le, ← Real.rpow_mul hK.le]
    calc
      _ = r ^ (-(10 : ℝ)) * ((Y ^ (δ - ε) * Y ^ ((-ε / 11) * (-(10 : ℝ)))) *
          K ^ ((-(1 : ℝ) / 11) * (-(10 : ℝ)))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hY, show δ - ε + (-ε / 11) * (-(10 : ℝ)) = δ - ε / 11 by ring,
          show (-(1 : ℝ) / 11) * (-(10 : ℝ)) = 10 / 11 by norm_num]

/-- Optimize (5.7), including the smaller sharp-boundary power error.
At `K = 1` this gives the exponent `δ - ε / 11` in Lemma 5.1.
The general case gives the per-first-factor bound in Lemma 5.3.
The same input constant and bump cap work simultaneously for all the
counts indexed by `ι`. -/
theorem smoothing_uniform_power {ι : Type*} (D : ι → ℝ) (Y K r δ ε C : ℝ)
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hr : 0 < r) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (h : ∀ η, 0 < η → η ≤ r → ∀ i,
      D i ≤ C * (η * K * Y ^ δ + Y ^ (δ - ε) +
        Y ^ (δ - ε) * η ^ (-(10 : ℝ)))) :
    ∀ i, D i ≤ C * (r + 1 + r ^ (-(10 : ℝ))) *
      (Y ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11)) := by
  intro i
  have hY' : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  have hK' : 0 < K := lt_of_lt_of_le zero_lt_one hK
  let η := r * Y ^ (-ε / 11) * K ^ (-(1 : ℝ) / 11)
  have hη : 0 < η := by dsimp [η]; positivity
  have hYr : Y ^ (-ε / 11) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hY (show -ε / 11 ≤ (0 : ℝ) by linarith)
  have hKr : K ^ (-(1 : ℝ) / 11) ≤ 1 := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK (show -(1 : ℝ) / 11 ≤ 0 by norm_num)
  have hηr : η ≤ r := by
    calc
      η ≤ r * 1 * 1 := mul_le_mul
        (mul_le_mul_of_nonneg_left hYr hr.le) hKr (Real.rpow_nonneg hK'.le _) (by positivity)
      _ = r := by ring
  obtain ⟨hl, hm⟩ := smoothing_balance Y K r δ ε hY' hK' hr
  change η * K * Y ^ δ = _ at hl
  change Y ^ (δ - ε) * η ^ (-(10 : ℝ)) = _ at hm
  have hrest : Y ^ (δ - ε) ≤ Y ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11) := by
    have hpow : 1 ≤ K ^ ((10 : ℝ) / 11) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hK (show (0 : ℝ) ≤ 10/11 by norm_num)
    calc
      _ ≤ Y ^ (δ - ε / 11) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
      _ = Y ^ (δ - ε / 11) * 1 := by rw [mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hY'.le _)
  refine (h η hη hηr i).trans ?_
  rw [hl, hm]
  nlinarith

/-- After summing the per-first-factor estimate using the shell count
`T₁ ^ δ`, convert the saving from the second-factor radius to `T = T₁ T₂`.
Here `A` is the exponent in BK (3.3), `T₂ = T₁ ^ A`. -/
private theorem smoothing_product_power (T₁ T₂ A K δ ε : ℝ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hA : 0 < A) (hK : 1 ≤ K)
    (hscale : T₂ = T₁ ^ A) :
    T₁ ^ δ * (T₂ ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11)) ≤
      (T₁ * T₂) ^ (δ - (ε / 11) * (A / (A + 1))) * K := by
  have hexp : δ + A * (δ - ε / 11) =
      (δ - (ε / 11) * (A / (A + 1))) + A * (δ - (ε / 11) * (A / (A + 1))) := by
    have hne : A + 1 ≠ 0 := by positivity
    field_simp; ring
  have hpow : T₁ ^ δ * T₂ ^ (δ - ε / 11) =
      (T₁ * T₂) ^ (δ - (ε / 11) * (A / (A + 1))) := by
    rw [hscale, Real.mul_rpow hT₁.le (Real.rpow_nonneg hT₁.le _),
      ← Real.rpow_mul hT₁.le, ← Real.rpow_mul hT₁.le,
      ← Real.rpow_add hT₁, ← Real.rpow_add hT₁, hexp]
  have hKpow : K ^ ((10 : ℝ) / 11) ≤ K := by
    simpa using Real.rpow_le_rpow_of_exponent_le hK (show (10 : ℝ) / 11 ≤ 1 by norm_num)
  rw [← mul_assoc, hpow]
  exact mul_le_mul_of_nonneg_left hKpow (Real.rpow_nonneg (mul_nonneg hT₁.le hT₂.le) _)


/-- Uniform passage from sharp-to-smoothed estimates and the projected
spectral estimates to the sharp coset count. The index may depend on the
level and on the chosen subgroup. The analytic constants are common to
all the parameters encoded by `i`. -/
private theorem smoothing_coset_power {ι : Type*} (Nq N1 : ι → ℂ)
    (Hq H1 B : ℝ → ι → ℂ) (d : ι → ℝ)
    (Y K r δ ε CS CM : ℝ)
    (hY : 1 ≤ Y) (hK : 1 ≤ K) (hr : 0 < r) (hε : 0 ≤ ε)
    (hCS : 0 ≤ CS) (hCM : 0 ≤ CM) (hd : ∀ i, 1 ≤ d i)
    (sharp : ∀ η, 0 < η → η ≤ r → ∀ i,
      ‖Nq i - Hq η i‖ + ‖N1 i - H1 η i‖ ≤
        CS * (η * K * Y ^ δ + Y ^ (δ - ε)))
    (mix : ∀ η, 0 < η → η ≤ r → ∀ i,
      ‖Hq η i - (d i)⁻¹ • B η i‖ + ‖H1 η i - B η i‖ ≤
        CM * (Y ^ (δ - ε) * η ^ (-(10 : ℝ)))) :
    ∀ i, ‖Nq i - (d i)⁻¹ • N1 i‖ ≤ (CS + CM) * (r + 1 + r ^ (-(10 : ℝ))) *
      (Y ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11)) := by
  apply smoothing_uniform_power _ Y K r δ ε (CS + CM) hY hK hr hε (add_nonneg hCS hCM)
  intro η hη hηr i
  have hc := smoothing_cover_compare (Nq i) (N1 i) (Hq η i) (H1 η i) (B η i)
    (d i) _ _ _ _ (hd i) le_rfl le_rfl le_rfl le_rfl
  have hs := sharp η hη hηr i
  have hm := mix η hη hηr i
  have hS0 : 0 ≤ η * K * Y ^ δ + Y ^ (δ - ε) := by positivity
  have hM0 : 0 ≤ Y ^ (δ - ε) * η ^ (-(10 : ℝ)) := by positivity
  nlinarith only [hc, hs, hm,
    mul_nonneg hCM hS0, mul_nonneg hCS hM0]

/-- Lemma 5.1 with the two error estimates as explicit uniform inputs.
Choosing `K = 1` in the previous theorem gives this specialization. -/
theorem smoothing_lemma_5_1 {ι : Type*} (Nq N1 : ι → ℂ)
    (Hq H1 B : ℝ → ι → ℂ) (d : ι → ℝ)
    (Y r δ ε CS CM : ℝ)
    (hY : 1 ≤ Y) (hr : 0 < r) (hε : 0 < ε)
    (hCS : 0 ≤ CS) (hCM : 0 ≤ CM) (hd : ∀ i, 1 ≤ d i)
    (sharp : ∀ η, 0 < η → η ≤ r → ∀ i,
      ‖Nq i - Hq η i‖ + ‖N1 i - H1 η i‖ ≤ CS * (η * Y ^ δ + Y ^ (δ - ε)))
    (mix : ∀ η, 0 < η → η ≤ r → ∀ i,
      ‖Hq η i - (d i)⁻¹ • B η i‖ + ‖H1 η i - B η i‖ ≤
        CM * (Y ^ (δ - ε) * η ^ (-(10 : ℝ)))) :
    ∀ i, ‖Nq i - (d i)⁻¹ • N1 i‖ ≤
      (CS + CM) * (r + 1 + r ^ (-(10 : ℝ))) * Y ^ (δ - ε / 11) := by
  have h₁ : ∀ η, 0 < η → η ≤ r → ∀ i,
      ‖Nq i - Hq η i‖ + ‖N1 i - H1 η i‖ ≤
        CS * (η * 1 * Y ^ δ + Y ^ (δ - ε)) := by simpa using sharp
  simpa only [Real.one_rpow, mul_one] using
    smoothing_coset_power Nq N1 Hq H1 B d Y 1 r δ ε CS CM hY le_rfl hr hε.le
      hCS hCM hd h₁ mix

/-- Lemma 5.3 from the uniform per-first-factor estimate and the count of
first factors. The sum is over factor instances, so different products
with the same value still contribute with their full multiplicity. -/
theorem smoothing_lemma_5_3 {ι : Type*} (I : Finset ι) (Nq N1 : ι → ℂ)
    (d T₁ T₂ A K δ ε C₁ C₂ : ℝ)
    (hT₁ : 0 < T₁) (hT₂ : 0 < T₂) (hA : 0 < A) (hK : 1 ≤ K)
    (hscale : T₂ = T₁ ^ A) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hcount : (I.card : ℝ) ≤ C₁ * T₁ ^ δ)
    (hterm : ∀ i ∈ I, ‖Nq i - d⁻¹ • N1 i‖ ≤
      C₂ * (T₂ ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11))) :
    ‖(∑ i ∈ I, Nq i) - d⁻¹ • (∑ i ∈ I, N1 i)‖ ≤
      (C₁ * C₂) * ((T₁ * T₂) ^ (δ - (ε / 11) * (A / (A + 1))) * K) := by
  rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le I _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hweight : 0 ≤ C₂ * (T₂ ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11)) := by positivity
  refine (mul_le_mul_of_nonneg_right hcount hweight).trans ?_
  calc
    _ = (C₁ * C₂) * (T₁ ^ δ * (T₂ ^ (δ - ε / 11) * K ^ ((10 : ℝ) / 11))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (smoothing_product_power T₁ T₂ A K δ ε hT₁ hT₂ hA hK hscale)
      (mul_nonneg hC₁ hC₂)

end Kontorovich.ApollonianLocalGlobal
