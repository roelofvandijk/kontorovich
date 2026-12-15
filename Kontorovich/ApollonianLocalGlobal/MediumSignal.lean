module
public import Kontorovich.ApollonianLocalGlobal.MediumPoisson
public import Kontorovich.ApollonianLocalGlobal.MediumWeight
public import Kontorovich.ApollonianLocalGlobal.MediumWords
public import Kontorovich.ApollonianLocalGlobal.MinorFareyTail
public import Kontorovich.ApollonianLocalGlobal.WordSignal

/-! BK (8.2) before the β integral. The original spatial sum is retained
on the left, including all factorizations of a form. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset AddCircle CircleMethod
open scoped Classical ContDiff
variable {ι κ : Type*}

private theorem WordShell.medium_numerators (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K L Z : ℝ, 0 < K ∧ 0 < L ∧ 0 ≤ Z ∧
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
      let a := P.cutBend s (σ 0)
      let q := minorDenominator c u
      let x := X * ((u:ℝ)*q)⁻¹
      let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
      let B := Real.sqrt ((2*(L*X^2/(u:ℝ)^2)^2) * (1+(X^2*T*β)^2)⁻¹)
      let E := Z * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3)
      (∑ r : (ZMod c)ˣ, ‖∑ z ∈ I, spatialSignal D (P.quadAt s σ z) u
        (arcCenter c (r:ZMod c).val + (β : AddCircle (1:ℝ)))‖^2) ≤
        2*((K * (c:ℝ)^ε * ((c:ℝ)/q)^2 / (c:ℝ)^(5/4:ℝ)) *
          ((J.card:ℝ)*B)^2 * ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c) +
        2*Fintype.card (ZMod c)ˣ*((I.card:ℝ)*E)^2 := by
  obtain ⟨K,hK,hpair⟩ := medium_poisson_square_le ε hε
  obtain ⟨L,hL,harch⟩ := minor_weight_envelope χ hχ hc
  obtain ⟨Z,hZ,htail⟩ := minor_farey_tail χ hχ hc R hR hsupp N
  refine ⟨K,L,Z,hK,hL,hZ,?_⟩
  intro P s σ D c _ u M X T β H Y hx ht hu hh hy harc hm hm' hf hw ho I a q x J B E
  let _ : NeZero q := minorDenominator_neZero c u
  obtain ⟨h,U,hU⟩ := minor_conductor_unit c u
  let w (z : ι × κ) := P.right z.2 ++ P.left z.1
  let v := P.quadAt s σ
  let f z := form (v z)
  have he (z) (hz : z ∈ I) : v z 0 = (a z:ℤ) :=
    (P.cutBend_pos_cast s (σ 0) T ht.le hz).2.symm
  let G (z : ι × κ) (r : (ZMod c)ˣ) := ∑ n ∈ J,
    minorCompletedTerm h U β (a z:ℤ)
      (PhaseData.ofMinor u (f z).a ((f z).b/2) (f z).c (n 0,n 1))
      (minorPoissonWeight χ X q u (f z).a ((f z).b/2) (f z).c β n) r
  have hp := hpair I J s w (fun _ => σ) a he c u h U X β B (Real.sqrt_nonneg _) (fun _ => χ)
  have hg : ∀ i ∈ I, ∀ n ∈ J,
      ‖minorPoissonWeight χ X q u (f i).a ((f i).b/2) (f i).c β n‖ ≤ B := by
    intro i hi n _
    exact harch X T q u _ _ _ (v i 0) β n hx ht
      ((show T/100 < (v i 0:ℝ) from (mem_filter.mp hi).2).le.trans (le_abs_self _))
      (framePhase_data s (w i) σ 1 0 0).2
  refine (minor_square_with_error I (fun z (r : (ZMod c)ˣ) => spatialSignal D (v z) u
    (arcCenter c (r:ZMod c).val + (β : AddCircle (1:ℝ)))) G E ?_).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hp hg) (by norm_num)) _)
  intro z hz r
  have hb : (form (v z)).b = 2*((form (v z)).b/2) := by
    obtain ⟨b,hb,_⟩ := frame_form_primitive s (w z) σ
    change (form (v z)).b = 2*b at hb
    omega
  rw [arcCenter,← AddCircle.coe_add,spatialSignal_lattice D (v z) u X _ χ _ hb hw ho,
    he z hz, minor_poisson_completed_terms u hu _ _ _ _ X β hx χ hχ hc r h U hU]
  exact htail h U r X u _ _ _ _ β Y T H M hx hu hy ht hh harc (hf z hz) hm hm'

open MeasureTheory

private theorem medium_integrate (f : ℝ → ℝ) (r A B E v : ℝ)
    (hr : 0 ≤ r) (ha : 0 ≤ A) (he : 0 ≤ E) (hv : 0 < v)
    (h : ∀ t ∈ Set.Icc (-r) r, f t ≤
      A * (Real.sqrt ((2*B^2)*(1+(v*t)^2)⁻¹))^2 + E) :
    (∫ t in Set.Icc (-r) r, f t) ≤ A * (2*B^2*Real.pi/v) + 2*r*E := by
  let g (t : ℝ) := (Real.sqrt ((2*B^2)*(1+(v*t)^2)⁻¹))^2
  have hg : Integrable g := integrable_medium_envelope_sq B v hv.ne'
  have hg' := (hg.const_mul A).integrableOn (s := Set.Icc (-r) r)
  have hc : IntegrableOn (fun _ => E) (Set.Icc (-r) r) :=
    integrableOn_const (measure_Icc_lt_top.ne)
  by_cases hf : IntegrableOn f (Set.Icc (-r) r)
  · refine (setIntegral_mono_on hf (hg'.add hc) measurableSet_Icc h).trans ?_
    ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [integral_add hg' hc, integral_const_mul, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith : -r ≤ r), show r - -r = 2*r by ring])
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ ha
    exact (setIntegral_le_integral hg (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans_eq
      (medium_envelope_integral B v hv)
  · rw [integral_undef hf]
    positivity

theorem WordShell.medium_integral (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ K L Z : ℝ, 0 < K ∧ 0 < L ∧ 0 ≤ Z ∧
    ∀ (P : WordShell ι κ) (s : Seed) (σ : Equiv.Perm (Fin 4))
      (D : BoxEnsemble) (c : ℕ) [NeZero c] (u M : ℕ) (X T r H Y : ℝ),
      0 < X → 0 < T → 0 < u → 0 ≤ H → 1 ≤ Y →
      0 ≤ r → r * T * X * c ≤ 1 → (u:ℝ)*H ≤ M → Y*u*c ≤ X*M →
      (∀ z ∈ P.indices s (σ 0) T, let v := P.quadAt s σ z
        4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ H*T) →
      (∀ p ∈ divisibleBox D u, χ (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ)) →
      (∀ n ∉ (divisibleBox D u).image (minorParameter u),
        χ (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0) →
      let I := P.indices s (σ 0) T
      let a := P.cutBend s (σ 0)
      let q := minorDenominator c u
      let x := X * ((u:ℝ)*q)⁻¹
      let J := Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
      let E := Z * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3)
      (∫ β in Set.Icc (-r) r, ∑ r : (ZMod c)ˣ, ‖∑ z ∈ I, spatialSignal D (P.quadAt s σ z) u
        (arcCenter c (r:ZMod c).val + (β : AddCircle (1:ℝ)))‖^2) ≤
        2*((K * (c:ℝ)^ε * ((c:ℝ)/q)^2 / (c:ℝ)^(5/4:ℝ)) *
          (J.card:ℝ)^2 * ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c) *
          (2*(L*X^2/(u:ℝ)^2)^2*Real.pi/(X^2*T)) +
        2*r*(2*Fintype.card (ZMod c)ˣ*((I.card:ℝ)*E)^2) := by
  obtain ⟨K,L,Z,hK,hL,hZ,h⟩ :=
    WordShell.medium_numerators (ι := ι) (κ := κ) χ hχ hc R hR hsupp N ε hε
  refine ⟨K,L,Z,hK,hL,hZ,?_⟩
  intro P s σ D c _ u M X T r H Y hx ht hu hh hy hr harc hm hm' hf hw ho I a q x J E
  have hwgt : 0 ≤ ∑ i ∈ I, ∑ j ∈ I, mediumWeight (a i) (a j) c :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => medium_weight_nonneg _ _ _
  apply medium_integrate _ _ _ _ _ _ hr (by positivity) (by positivity) (by positivity)
  intro β hβ
  have hb : |β| * T * X * c ≤ 1 := by
    refine le_trans ?_ harc
    have hu' := abs_le.mpr hβ
    gcongr
  refine (h P s σ D c u M X T β H Y hx ht hu hh hy hb hm hm' hf hw ho).trans_eq ?_
  dsimp only [I,a,q,x,J,E]
  ring

end Kontorovich.ApollonianLocalGlobal
