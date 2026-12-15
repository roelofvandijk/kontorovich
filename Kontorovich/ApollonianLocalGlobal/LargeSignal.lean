module
public import Kontorovich.ApollonianLocalGlobal.LargePoisson
public import Kontorovich.ApollonianLocalGlobal.ArcDivisors

/-! BK (9.3)–(9.6). On large arcs use the trivial integral bound.
Retain integer frequencies, charging a rapid tail uniformly on the arc. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset AddCircle CircleMethod MeasureTheory
open scoped Classical ContDiff
variable {ι κ : Type*}

def largeUnit (u c : ℕ) : (ZMod (minorDenominator c u))ˣ :=
  if h : c = 0 then 1 else
    letI : NeZero c := ⟨h⟩
    (minor_conductor_unit c u).2.choose

def WordShell.largeMass (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
    (T : ℝ) (u M c : ℕ) [NeZero c] : ℝ :=
  let I := P.indices s (σ 0) T
  let w (z : ι × κ) := P.right z.2 ++ P.left z.1
  let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
  ∑ i ∈ I, ∑ j ∈ I, ∑ n ∈ J, ∑ m ∈ J,
    largePair u (minor_conductor_unit c u).1 (largeUnit u c) s σ (w i) (w j) n m

private theorem large_weight_trivial (χ : OscillatoryPlane → ℂ) (X : ℝ) (q u : ℕ)
    (A B C : ℤ) (β : ℝ) (n : Fin 2 → ℤ) (hX : 0 < X) :
    ‖minorPoissonWeight χ X q u A B C β n‖ ≤ (∫ z, ‖χ z‖) * X^2 / (u:ℝ)^2 := by
  let L : ℝ := ∫ z, ‖χ z‖
  let Z := minorPoissonWeight χ X q u A B C β n
  change ‖Z‖ ≤ L*X^2/(u:ℝ)^2
  have hsmall (A' B' C' : ℝ) (ξ : OscillatoryPlane) :
      ‖bkQuadraticIntegral χ X A' B' C' β ξ‖ ≤ X^2*L := by
    rw [bkQuadraticIntegral_rescale χ X A' B' C' β hX, norm_smul,
      Real.norm_of_nonneg (sq_nonneg X)]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg X)
    unfold oscillatoryIntegral L
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    apply integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    simp [Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  dsimp only [Z]
  rw [minorPoissonWeight, norm_mul, norm_inv, norm_pow, Complex.norm_natCast]
  calc
    _ ≤ ((u : ℝ)^2)⁻¹ * (X^2*L) :=
      mul_le_mul_of_nonneg_left (hsmall _ _ _ _) (by positivity)
    _ = L * X^2 / (u : ℝ)^2 := by rw [div_eq_mul_inv]; ring

private theorem WordShell.large_numerators (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (N : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (c : ℕ) [NeZero c] (u M : ℕ) (X T β H Y : ℝ),
      0 < X → 0 < T → 0 < u → 0 ≤ H → 1 ≤ Y →
      |β| * T * X * c ≤ 1 → (u:ℝ)*H ≤ M → Y*u*c ≤ X*M →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ H*T) →
      (∀ p ∈ divisibleBox D u, χ (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let q := minorDenominator c u
      let x := X * ((u:ℝ)*q)⁻¹
      let B := (∫ z, ‖χ z‖) * X^2/(u:ℝ)^2
      let E := Z * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3)
      (∑ r : (ZMod c)ˣ, ‖∑ z ∈ I, spatialSignal D (P.quadAt s σ z) u
        (arcCenter c (r:ZMod c).val + (β : AddCircle (1:ℝ)))‖^2) ≤
        2*(B^2 * P.largeMass s σ T u M c) +
        2*Fintype.card (ZMod c)ˣ*((I.card:ℝ)*E)^2 := by
  obtain ⟨Z,hZ,htail⟩ := minor_farey_tail χ hχ hc R hR hsupp N
  refine ⟨Z,hZ,?_⟩
  intro P s σ D c _ u M X T β H Y hx ht hu hh hy harc hm hm' hf hw ho I q x B E
  let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
  let _ : NeZero q := minorDenominator_neZero c u
  let h := (minor_conductor_unit c u).1
  let U := largeUnit u c
  have hU : (U : ZMod (minorDenominator c u)) = ((u^2 / (u^2).gcd c : ℕ) : ZMod _) := by
    unfold U largeUnit
    rw [dite_eq_right (NeZero.ne c)]
    exact (minor_conductor_unit c u).2.choose_spec
  let w (z : ι × κ) := P.right z.2 ++ P.left z.1
  let v := P.quadAt s σ
  let f z := form (v z)
  let G (z : ι × κ) (r : (ZMod c)ˣ) := ∑ n ∈ J,
    minorCompletedTerm h U β (v z 0)
      (PhaseData.ofMinor u (f z).a ((f z).b/2) (f z).c (n 0,n 1))
      (minorPoissonWeight χ X q u (f z).a ((f z).b/2) (f z).c β n) r
  have hb : 0 ≤ B := div_nonneg (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hp := large_poisson_square_le I J s w σ c u h U X β B hb (fun _ => χ)
  have hg : ∀ i ∈ I, ∀ n ∈ J,
      ‖minorPoissonWeight χ X q u (f i).a ((f i).b/2) (f i).c β n‖ ≤ B := by
    intro i hi n _
    exact large_weight_trivial χ X q u _ _ _ β n hx
  refine (minor_square_with_error I (fun z (r : (ZMod c)ˣ) => spatialSignal D (v z) u
    (arcCenter c (r:ZMod c).val + (β : AddCircle (1:ℝ)))) G E ?_).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hp hg) (by norm_num)) _)
  intro z hz r
  have hb : (form (v z)).b = 2*((form (v z)).b/2) := by
    obtain ⟨b,hb,_⟩ := frame_form_primitive s (w z) σ
    change (form (v z)).b = 2*b at hb
    omega
  rw [arcCenter,← AddCircle.coe_add,spatialSignal_lattice D (v z) u X _ χ _ hb hw ho,
    minor_poisson_completed_terms u hu _ _ _ _ X β hx χ hχ hc r h U hU]
  exact htail h U r X u _ _ _ _ β Y T H M hx hu hy ht hh harc (hf z hz) hm hm'

theorem WordShell.large_divisor_arc (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (N : ℕ) :
    ∃ Z : ℝ, 0 ≤ Z ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (c : ℕ) [NeZero c] (u M F : ℕ) (X T H Y : ℝ),
      0 < X → 0 < T → 0 < u → 0 ≤ H → 1 ≤ Y →
      T*X ≤ F → (u:ℝ)*H ≤ M → Y*u*c ≤ X*M →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ H*T) →
      (∀ p ∈ divisibleBox D u, χ (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let q := minorDenominator c u
      let x := X * ((u:ℝ)*q)⁻¹
      let B := (∫ z, ‖χ z‖) * X^2/(u:ℝ)^2
      let E := Z * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3)
      arcEnergy (P.divisorSignal s σ T D u) F c ≤
        2*(1/((c:ℝ)*F)) * (2*(B^2 * P.largeMass s σ T u M c) +
          2*Fintype.card (ZMod c)ˣ*((I.card:ℝ)*E)^2) := by
  obtain ⟨Z,hZ,h⟩ := WordShell.large_numerators (ι := ι) (κ := κ) χ hχ hc R hR hsupp N
  refine ⟨Z,hZ,?_⟩
  intro P s σ D c _ u M F X T H Y hx ht hu hh hy hf hm hm' hs hw ho I q x B E
  let r := 1/((c:ℝ)*F)
  have hc' : (0:ℝ) < c := by exact_mod_cast NeZero.pos c
  have hf' := (mul_pos ht hx).trans_le hf
  have hr : 0 ≤ r := by unfold r; positivity
  have ha : r*T*X*c ≤ 1 := by unfold r; field_simp; linarith
  let G := 2*(B^2 * P.largeMass s σ T u M c) + 2*Fintype.card (ZMod c)ˣ*((I.card:ℝ)*E)^2
  have hg : IntegrableOn (fun _ : ℝ => G) (Set.Icc (-r) r) :=
    integrableOn_const measure_Icc_lt_top.ne
  rw [arcEnergy_eq_integral_units]
  refine (setIntegral_mono_on (arc_unit_sum_integrableOn_Icc _ c _ _) hg measurableSet_Icc ?_).trans_eq ?_
  · intro β hβ
    have hab := abs_le.mpr hβ
    have hb : |β| * T * X * c ≤ 1 := by refine le_trans ?_ ha; gcongr
    simp_rw [P.divisorSignal_apply]
    exact h P s σ D c u M X T β H Y hx ht hu hh hy hb hm hm' hs hw ho
  · rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc_of_le (by linarith : -r ≤ r)]
    rw [show r - -r = 2*r by ring]

end Kontorovich.ApollonianLocalGlobal
