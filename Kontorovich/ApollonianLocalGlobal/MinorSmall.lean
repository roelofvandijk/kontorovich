module
public import Kontorovich.ApollonianLocalGlobal.MinorTail

/-! BK Proposition 7.2, with explicit truncation error and both parities
of the divisor. The retained frequencies use (7.8), and only this step
inherits the external quadratic Fresnel estimate. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped FourierTransform ContDiff
open CircleMethod MeasureTheory Finset
variable {c q : ℕ} [NeZero c] [NeZero q]

private theorem minor_complete_sqrt (u : ℕ) (A B C : ℤ)
    (hp : Int.gcd (Int.gcd A B : ℤ) C = 1) (v : ZMod q × ZMod q) (r : (ZMod q)ˣ) :
    ‖(PhaseData.ofMinor u A B C v).sum r‖ ≤ 3 / Real.sqrt q := by
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [div_pow,Real.sq_sqrt hq.le]
  unfold PhaseData.ofMinor PhaseData.sum minorFirstScale
  split
  · simp only [one_pow,mul_one]
    exact (norm_complete_sq_le q A B C r v.1 v.2 hp r.isUnit).trans
      (div_le_div_of_nonneg_right (by norm_num) hq.le)
  · simp only [show (2:ℤ)^2 = 4 by norm_num, mul_comm A 4, mul_comm B 2]
    exact (norm_complete_scaled_sq_le q A B C r v.1 v.2 hp r.isUnit).trans
      (div_le_div_of_nonneg_right (by norm_num) hq.le)

theorem minor_weight_stationary (χ : OscillatoryPlane → ℂ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (X : ℝ) (hX : 0 < X) (q₀ u : ℕ)
    (A B C a : ℤ) (ha : a ≠ 0) (hd : A*C-B^2=a^2)
    (β : ℝ) (hβ : β ≠ 0) (n : Fin 2 → ℤ) :
    ‖minorPoissonWeight χ X q₀ u A B C β n‖ ≤
      ((u:ℝ)^2)⁻¹ * ((∫ η : OscillatoryPlane, ‖𝓕 χ η‖) / (2 * |β| * |(a:ℝ)|)) := by
  let d := minorFirstScale u
  have hd1 : (1:ℝ) ≤ d := by unfold d minorFirstScale; split <;> norm_num
  have hd0 : (0:ℝ) < d := by linarith
  have ha0 : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have he : ((A*d^2:ℤ):ℝ) * C - ((B*d:ℤ):ℝ)^2 = ((a:ℝ)*d)^2 := by
    have hh : (A:ℝ)*C-(B:ℝ)^2=(a:ℝ)^2 := by exact_mod_cast hd
    push_cast
    linear_combination (d:ℝ)^2 * hh
  rw [minorPoissonWeight,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine ((bkQuadraticIntegral_stationary χ hχ hc X _ _ _ _ β hX
    (mul_ne_zero ha0 hd0.ne') hβ he _).trans (min_le_right _ _)).trans ?_
  rw [abs_mul, abs_of_pos hd0]
  have hi : 0 ≤ ∫ η : OscillatoryPlane, ‖𝓕 χ η‖ := integral_nonneg fun _ => norm_nonneg _
  exact div_le_div_of_nonneg_left hi (by positivity)
    (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg _) hd1) (by positivity))

private theorem minor_completed_retained (h : q ∣ c) (U : (ZMod q)ˣ) (r : (ZMod c)ˣ)
    (χ : OscillatoryPlane → ℂ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (X : ℝ) (hX : 0 < X) (u : ℕ) (A B C a : ℤ) (ha : a ≠ 0) (hd : A*C-B^2=a^2)
    (hp : Int.gcd (Int.gcd A B : ℤ) C = 1)
    (β : ℝ) (hβ : β ≠ 0) (M : ℕ) :
    let G (n : Fin 2 → ℤ) := minorCompletedTerm h U β a
      (PhaseData.ofMinor u A B C (n 0,n 1)) (minorPoissonWeight χ X q u A B C β n) r
    ‖∑ n ∈ Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ)), G n‖ ≤
      (2*(M:ℝ)+1)^2 * (((u:ℝ)^2)⁻¹ *
        ((∫ η : OscillatoryPlane, ‖𝓕 χ η‖) / (2 * |β| * |(a:ℝ)|)) * (3 / Real.sqrt q)) := by
  intro G
  let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
  have he : (2*(M:ℝ)+1)^2 = (J.card:ℝ) := by
    unfold J
    rw [minor_frequency_box_card]
    push_cast
    rfl
  rw [he, ← nsmul_eq_mul, ← sum_const]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  have hb : ‖stdExp (-β * a)‖ = 1 := by
    simp [stdExp_def, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  unfold G minorCompletedTerm
  simp only [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe, hb, one_mul]
  exact mul_le_mul (minor_weight_stationary χ hχ hc X hX q u A B C a ha hd β hβ n)
    (minor_complete_sqrt u A B C hp _ _) (norm_nonneg _)
    ((norm_nonneg _).trans (minor_weight_stationary χ hχ hc X hX q u A B C a ha hd β hβ n))

private theorem minor_tail_budget (u q X Y x B K : ℝ)
    (hu : 1 ≤ u) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hX : 0 < X) (hY : 0 < Y) (hB : 0 < B) (hK : 0 ≤ K) (hβ : X^2*B ≤ Y) :
    K * (u^2)⁻¹ * X^2 * (Y^1)⁻¹ * (x⁻¹^3) ≤ K / (Real.sqrt q * B) := by
  have hx : 1 ≤ x := hq.trans hqx
  have hq' := zero_lt_one.trans_le hq
  have hs : Real.sqrt q ≤ x^3 :=
    (show Real.sqrt q ≤ q by nlinarith [Real.sq_sqrt hq'.le]).trans (hqx.trans (le_self_pow₀ hx (by decide)))
  have ht := mul_le_mul hs hβ (by positivity) (by positivity)
  have hu' := zero_lt_one.trans_le hu
  have hx' := zero_lt_one.trans_le hx
  rw [pow_one, inv_pow, le_div_iff₀ (by positivity)]
  field_simp
  have hu2 : 1 ≤ u^2 := one_le_pow₀ hu
  nlinarith only [mul_le_mul_of_nonneg_left ht hK,
    mul_le_mul_of_nonneg_left hu2 (show 0 ≤ K*x^3*Y by positivity)]

private theorem minor_retained_budget (M u q B L D : ℝ)
    (hu : 0 < u) (hq : 0 < q) (hB : 0 < B) (hL : 0 ≤ L)
    (hm : 0 ≤ M) (hD : 2*M+1 ≤ D*u) :
    (2*M+1)^2 * ((u^2)⁻¹ * (L/(2*B)) * (3 / Real.sqrt q)) ≤
      (3*D^2*L/2) / (Real.sqrt q * B) := by
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2)
    (by positivity : 0 ≤ (u^2)⁻¹ * (L/(2*B)) * (3 / Real.sqrt q))).trans_eq ?_
  field_simp

/-- Proposition 7.2 on the small-denominator range used in Theorem 7.3.
The box includes the gradient range. The Jacobian cancels its cardinality. -/
private theorem minor_small_completed (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c q : ℕ} [NeZero c] [NeZero q]
      (h : q ∣ c) (U : (ZMod q)ˣ) (r : (ZMod c)ˣ)
      (X : ℝ) (u : ℕ) (A B C a : ℤ) (β : ℝ) (M : ℕ),
      0 < X → 0 < u → a ≠ 0 → β ≠ 0 → A*C-B^2=a^2 →
      Int.gcd (Int.gcd A B : ℤ) C = 1 → 2*(M:ℝ)+1 ≤ D*u →
      let x := X * ((u:ℝ) * q)⁻¹
      let H := bkNormalizedHessian X ((A * minorFirstScale u ^ 2 : ℤ) : ℝ)
        ((B * minorFirstScale u : ℤ) : ℝ) C β
      let G (n : Fin 2 → ℤ) := minorCompletedTerm h U β a
        (PhaseData.ofMinor u A B C (n 0,n 1)) (minorPoissonWeight χ X q u A B C β n) r
      (q:ℝ) ≤ x →
      max (X^2 * (|β| * |(a:ℝ)|)) (2*R * (∑ i, ∑ j, |H i j|)) ≤ x * (M+1) →
      ‖∑' n, G n‖ ≤ K / (Real.sqrt q * (|β| * |(a:ℝ)|)) := by
  obtain ⟨K,hK,hb⟩ := minor_completed_box_error χ hχ hc R hR hsupp 1
  let L := ∫ η : OscillatoryPlane, ‖𝓕 χ η‖
  have hL : 0 ≤ L := integral_nonneg fun _ => norm_nonneg _
  refine ⟨K+3*D^2*L/2,by positivity,?_⟩
  intro c q _ _ h U r X u A B C a β M hX hu ha hβ hd hp hM x H G hqx hg
  let Y := x * (M+1)
  have hq : (1:ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hu' : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hy : 1 ≤ Y := one_le_mul_of_one_le_of_one_le (hq.trans hqx) (by simp)
  have ha' : (a:ℝ) ≠ 0 := by exact_mod_cast ha
  have htail := hb h U r X u A B C a β Y M hX hu hy
    (max_le le_rfl (max_le_iff.mp hg).2)
  have ht := htail.trans (minor_tail_budget _ _ _ _ _ _ _ hu' hq hqx hX
    (zero_lt_one.trans_le hy) (by positivity) hK (max_le_iff.mp hg).1)
  have hret := minor_completed_retained h U r χ hχ hc X hX u A B C a ha hd hp β hβ M
  rw [mul_assoc (2:ℝ) |β|] at hret
  have hr := hret.trans (minor_retained_budget _ _ _ _ L D (by positivity)
    (zero_lt_one.trans_le hq) (by positivity) hL (by positivity) hM)
  rw [add_div]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add ht hr)

private theorem minor_sqrt_conductor (u : ℕ) (hu : 0 < u) (c : ℕ) [NeZero c] :
    Real.sqrt c ≤ u * Real.sqrt (minorDenominator c u) := by
  have he : (u^2).gcd c * minorDenominator c u = c :=
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hc : c ≤ u^2 * minorDenominator c u :=
    he.symm.le.trans (Nat.mul_le_mul_right _ (Nat.le_of_dvd (pow_pos hu _) (Nat.gcd_dvd_left _ c)))
  have hr : (c:ℝ) ≤ (u:ℝ)^2 * minorDenominator c u := by exact_mod_cast hc
  simpa only [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg u)] using
    Real.sqrt_le_sqrt hr

/-- The signed lattice sum in (7.1) with the outer denominator restored.
The explicit assumptions on M and x describe the small arcs only. -/
private theorem minor_small_lattice (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (D : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℕ} [NeZero c] (r : (ZMod c)ˣ)
      (X T : ℝ) (u : ℕ) (A B C a : ℤ) (β : ℝ) (M : ℕ),
      0 < X → 0 < T → 0 < u → T/100 ≤ |(a:ℝ)| → β ≠ 0 → A*C-B^2=a^2 →
      Int.gcd (Int.gcd A B : ℤ) C = 1 → 2*(M:ℝ)+1 ≤ D*u →
      let q := minorDenominator c u
      let x := X * ((u:ℝ) * q)⁻¹
      let H := bkNormalizedHessian X ((A * minorFirstScale u ^ 2 : ℤ) : ℝ)
        ((B * minorFirstScale u : ℤ) : ℝ) C β
      (q:ℝ) ≤ x →
      max (X^2 * (|β| * |(a:ℝ)|)) (2*R * (∑ i, ∑ j, |H i j|)) ≤ x * (M+1) →
      ‖∑' t : Fin 2 → ℤ, χ (X⁻¹ • ((u : ℝ) • integerCoordinates t)) *
        stdExp ((((r : ZMod c).val : ℝ)/c + β) *
          ((minorLatticeQuadratic A B C ((u : ℤ)*minorFirstScale u*t 0) ((u : ℤ)*t 1) - a : ℤ) : ℝ))‖ ≤
        K * u / (Real.sqrt c * |β| * T) := by
  obtain ⟨K,hK,hb⟩ := minor_small_completed χ hχ hc R hR hsupp D
  refine ⟨100*K,by positivity,?_⟩
  intro c _ r X T u A B C a β M hX hT hu ha hβ hd hp hM q x H hqx hg
  have ha' : 0 < |(a:ℝ)| := lt_of_lt_of_le (by positivity) ha
  have han : a ≠ 0 := by exact_mod_cast (abs_pos.mp ha')
  let : NeZero q := minorDenominator_neZero c u
  obtain ⟨h,U,hU⟩ := minor_conductor_unit c u
  rw [minor_poisson_completed_terms u hu A B C a X β hX χ hχ hc r h U hU]
  refine (hb h U r X u A B C a β M hX hu han hβ hd hp hM hqx hg).trans ?_
  have hq : (0:ℝ) < q := by exact_mod_cast NeZero.pos q
  have hc' : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he : Real.sqrt c * T ≤ (u * Real.sqrt q) * (100 * |(a:ℝ)|) :=
    mul_le_mul (minor_sqrt_conductor u hu c) (by linarith) hT.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_left he (show 0 ≤ K * |β| by positivity)]

theorem minor_hessian_mass (X R β : ℝ) (hR : 0 < R) (u : ℕ) (A B C : ℤ) :
    let H := bkNormalizedHessian X ((A * minorFirstScale u ^ 2 : ℤ) : ℝ)
      ((B * minorFirstScale u : ℤ) : ℝ) C β
    2*R * (∑ i, ∑ j, |H i j|) ≤
      X^2 * |β| * (4*R*(4 * |(A:ℝ)|+4 * |(B:ℝ)|+|(C:ℝ)|)) := by
  intro H
  unfold H bkNormalizedHessian minorFirstScale
  split <;> simp [Fin.sum_univ_two,abs_mul,abs_pow] <;>
    ring_nf <;> first | exact le_rfl |
      nlinarith only [show 0 ≤ R*X^2 * |β| * |(A:ℝ)| by positivity,
        show 0 ≤ R*X^2 * |β| * |(B:ℝ)| by positivity]

/-- BK (7.6) for the small arcs of Theorem 7.3. The quadratic coefficient
bounds are uniform over the chosen shell. Both divisor parities are allowed. -/
theorem minor_small_arc_estimate (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (D : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c : ℕ} [NeZero c] (r : (ZMod c)ˣ)
      (X T : ℝ) (u : ℕ) (A B C a : ℤ) (β : ℝ),
      0 < X → 0 < T → 0 < u → T/100 ≤ |(a:ℝ)| → β ≠ 0 → A*C-B^2=a^2 →
      Int.gcd (Int.gcd A B : ℤ) C = 1 → (u:ℝ) * (c:ℝ)^2 ≤ X →
      |β| * T * X * c ≤ 1 → |(a:ℝ)| ≤ D*T →
      4*R*(4 * |(A:ℝ)|+4 * |(B:ℝ)|+|(C:ℝ)|) ≤ D*T →
      ‖∑' t : Fin 2 → ℤ, χ (X⁻¹ • ((u : ℝ) • integerCoordinates t)) *
        stdExp ((((r : ZMod c).val : ℝ)/c + β) *
          ((minorLatticeQuadratic A B C ((u : ℤ)*minorFirstScale u*t 0) ((u : ℤ)*t 1) - a : ℤ) : ℝ))‖ ≤
        K * u / (Real.sqrt c * |β| * T) := by
  obtain ⟨K,hK,hb⟩ := minor_small_lattice χ hχ hc R hR hsupp (2*(D:ℝ)+1)
  refine ⟨K,hK,?_⟩
  intro c _ r X T u A B C a β hX hT hu ha hβ hd hp hsmall harc hsize hcoeff
  let q := minorDenominator c u
  have hq : (0:ℝ) < q := by
    let : NeZero q := minorDenominator_neZero c u
    exact_mod_cast NeZero.pos q
  have hqc : (q:ℝ) ≤ c := by exact_mod_cast Nat.div_le_self c ((u^2).gcd c)
  have hur : (1:ℝ) ≤ u := by exact_mod_cast hu
  have hu' := zero_lt_one.trans_le hur
  refine hb r X T u A B C a β (D*u) hX hT hu ha hβ hd hp ?_ ?_ ?_
  · push_cast
    linarith
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    change (q:ℝ) * (u * (q:ℝ)) ≤ X
    rw [mul_left_comm,← sq]
    exact le_trans (by gcongr) hsmall
  · have hβq : |β| * T*X*q ≤ 1 :=
      (mul_le_mul_of_nonneg_left hqc (by positivity : 0 ≤ |β| * T*X)).trans harc
    have hh : X^2 * |β| * ((D:ℝ)*T) ≤ X * ((u:ℝ)*q)⁻¹ * (((D*u:ℕ):ℝ)+1) := by
      push_cast
      rw [← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hβq (show 0 ≤ X * D * u by positivity), hX]
    refine le_trans (max_le ?_ ?_) hh
    · rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsize (by positivity)
    · exact (minor_hessian_mass X R β hR u A B C).trans
        (mul_le_mul_of_nonneg_left hcoeff (by positivity))

end Kontorovich.ApollonianLocalGlobal
