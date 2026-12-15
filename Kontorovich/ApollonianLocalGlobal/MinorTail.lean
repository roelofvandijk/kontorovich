module
public import Mathlib.Data.Pi.Interval
public import Kontorovich.ApollonianLocalGlobal.MinorPoisson
public import Mathlib.Algebra.Module.ZLattice.Summable

/-! BK §§7–9. A smooth cutoff has infinite Fourier support. Spend three
powers of decay to sum on the two-dimensional integer lattice. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff
open Finset

private theorem minor_lattice_summable :
    Summable fun n : Fin 2 → ℤ => ‖integerCoordinates n‖⁻¹ ^ 3 := by
  let ι := Fin 2
  classical
  let o := EuclideanSpace.basisFun ι ℝ
  let L : Submodule ℤ (EuclideanSpace ℝ ι) := Submodule.span ℤ (Set.range o.toBasis)
  let e : (ι → ℤ) ≃ₗ[ℤ] L := (o.toBasis.restrictScalars ℤ).equivFun.symm
  have he (n : ι → ℤ) : (e n : EuclideanSpace ℝ ι) = integerCoordinates n := by
    apply o.repr.injective
    ext i
    change o.repr (e n : EuclideanSpace ℝ ι) i = (n i : ℝ)
    rw [← o.coe_toBasis_repr_apply, ← o.toBasis.restrictScalars_repr_apply ℤ]
    change (((o.toBasis.restrictScalars ℤ).equivFun (e n)) i : ℝ) = _
    rw [show (o.toBasis.restrictScalars ℤ).equivFun (e n) = n from
      (o.toBasis.restrictScalars ℤ).equivFun.apply_symm_apply n]
  have hr : Module.finrank ℤ L < 3 := by
    rw [← e.finrank_eq]
    simp [ι]
  have h := ZLattice.summable_norm_pow_inv L 3 hr
  refine (e.toEquiv.summable_iff.mpr h).congr fun n => ?_
  change ‖(e n : EuclideanSpace ℝ ι)‖⁻¹ ^ 3 = _
  rw [he]

private theorem minor_lattice_tail (L : (Fin 2 → ℤ) → ℂ) (J : Finset (Fin 2 → ℤ))
    (D : ℝ) (hd : 0 ≤ D)
    (h : ∀ n ∉ J, ‖L n‖ ≤ D * (‖integerCoordinates n‖⁻¹ ^ 3)) :
    (∑' n : {n // n ∉ J}, ‖L n‖) ≤
      D * ∑' n : Fin 2 → ℤ, ‖integerCoordinates n‖⁻¹ ^ 3 := by
  let f (n : Fin 2 → ℤ) := D * (‖integerCoordinates n‖⁻¹ ^ 3)
  have hs : Summable f := minor_lattice_summable.mul_left D
  rw [← tsum_mul_left]
  refine Summable.tsum_le_of_sum_le ?_ ?_
  · exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => h n.val n.property) (hs.subtype _)
  · intro s
    refine (sum_le_sum (fun n _ => h n.val n.property)).trans ?_
    have hb := hs.sum_le_tsum (s.image Subtype.val) (by intros; unfold f; positivity)
    rw [sum_image (by exact Set.injOn_of_injective Subtype.val_injective)] at hb
    exact hb

private theorem minor_decay_split (x y Y : ℝ) (N : ℕ) (hx : 0 < x)
    (hY : 0 < Y) (hy : Y ≤ x*y) :
    ((x*y)^(N+3))⁻¹ ≤ (Y^N)⁻¹ * (x⁻¹ ^ 3) * (y⁻¹ ^ 3) := by
  have ha := pow_le_pow_left₀ hY.le hy N
  have hxy := hY.trans_le hy
  have hp : 0 < y := pos_of_mul_pos_right hxy hx.le
  rw [pow_add, mul_assoc (Y^N)⁻¹, ← mul_pow, ← mul_inv x y, inv_pow, ← mul_inv]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (mul_le_mul_of_nonneg_right ha (by positivity))

/-- The loss of three powers is uniform in the form, phase, denominator,
and finite set. Every omitted frequency must exceed the gradient threshold
and have rescaled norm at least Y. -/
private theorem minor_poisson_rapid_tail (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X : ℝ) (q₀ u : ℕ) (A B C : ℤ) (β Y : ℝ)
      (J : Finset (Fin 2 → ℤ)), 0 < X → 0 < q₀ → 0 < u → 1 ≤ Y →
      let x := X * ((u:ℝ) * q₀)⁻¹
      let H := bkNormalizedHessian X ((A * minorFirstScale u ^ 2 : ℤ) : ℝ)
        ((B * minorFirstScale u : ℤ) : ℝ) C β
      (∀ n ∉ J, max Y (2 * R * (∑ i, ∑ j, |H i j|)) ≤ x * ‖integerCoordinates n‖) →
      (∑' n : {n // n ∉ J}, ‖minorPoissonWeight χ X q₀ u A B C β n‖) ≤
        K * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3) := by
  obtain ⟨K,hK,Hk⟩ := bkQuadraticIntegral_nonstationary χ hχ hcompact R hR hsupp (N+3)
  let Z := ∑' n : Fin 2 → ℤ, ‖integerCoordinates n‖⁻¹ ^ 3
  have hz : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨K*Z,by positivity,?_⟩
  intro X q₀ u A B C β Y J hX hq hu hY x H hJ
  have hx : 0 < x := by unfold x; positivity
  have hy : 0 < Y := lt_of_lt_of_le zero_lt_one hY
  let D := ((u:ℝ)^2)⁻¹ * (X^2*K) * ((Y^N)⁻¹ * (x⁻¹^3))
  refine (minor_lattice_tail _ J D (by unfold D; positivity) ?_).trans_eq ?_
  · intro n hn
    obtain ⟨ha,hb⟩ := max_le_iff.mp (hJ n hn)
    let ξ := ((u:ℝ)*q₀)⁻¹ • integerCoordinates n
    have he : ‖X • ξ‖ = x * ‖integerCoordinates n‖ := by
      unfold ξ x
      rw [smul_smul,norm_smul,Real.norm_of_nonneg (by positivity)]
    have hi := Hk X ((A * minorFirstScale u ^ 2 : ℤ) : ℝ)
      ((B * minorFirstScale u : ℤ) : ℝ) C β hX ξ
      ((hY.trans ha).trans_eq he.symm) (hb.trans_eq he.symm)
    rw [he] at hi
    rw [minorPoissonWeight,norm_mul,norm_inv,norm_pow,Complex.norm_natCast]
    have hsplit := minor_decay_split x _ Y N hx hy ha
    refine (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_left hsplit
      (by positivity))) (by positivity : 0 ≤ ((u:ℝ)^2)⁻¹)).trans_eq ?_
    unfold D
    ring
  · unfold D Z
    ring

theorem minor_frequency_box_card (M : ℕ) :
    (Finset.Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))).card = (2*M+1)^2 := by
  rw [Pi.card_Icc]
  simp [Int.card_Icc]
  omega

private theorem minor_frequency_box_outside (M : ℕ) (n : Fin 2 → ℤ)
    (hn : n ∉ Finset.Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))) :
    (M:ℝ) + 1 ≤ ‖integerCoordinates n‖ := by
  by_contra! h
  apply hn
  have hh (i : Fin 2) : |n i| ≤ (M:ℤ) := by
    have hc : ‖integerCoordinates n i‖ ≤ ‖integerCoordinates n‖ :=
      PiLp.norm_apply_le _ _
    change ‖((n i:ℤ):ℝ)‖ ≤ _ at hc
    rw [Real.norm_eq_abs] at hc
    have ha : |n i| < (M:ℤ)+1 := by exact_mod_cast hc.trans_lt h
    omega
  exact mem_Icc.mpr ⟨fun i => (abs_le.mp (hh i)).1, fun i => (abs_le.mp (hh i)).2⟩

/-- Uniform error on replacing the full completed signal by a finite square
of exactly (2M+1)² frequencies, at every reduced numerator. -/
theorem minor_completed_box_error (χ : OscillatoryPlane → ℂ)
    (hχ : ContDiff ℝ ∞ χ) (hcompact : HasCompactSupport χ)
    (R : ℝ) (hR : 0 < R) (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (N : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {c q₀ : ℕ} [NeZero c] [NeZero q₀]
      (h : q₀ ∣ c) (U : (ZMod q₀)ˣ) (r : (ZMod c)ˣ)
      (X : ℝ) (u : ℕ) (A B C a : ℤ) (β Y : ℝ) (M : ℕ), 0 < X → 0 < u → 1 ≤ Y →
      let x := X * ((u:ℝ) * q₀)⁻¹
      let H := bkNormalizedHessian X ((A * minorFirstScale u ^ 2 : ℤ) : ℝ)
        ((B * minorFirstScale u : ℤ) : ℝ) C β
      let J := Finset.Icc (fun _ : Fin 2 => -(M:ℤ)) (fun _ => (M:ℤ))
      let G (n : Fin 2 → ℤ) := minorCompletedTerm h U β a
        (PhaseData.ofMinor u A B C (n 0, n 1)) (minorPoissonWeight χ X q₀ u A B C β n) r
      max Y (2 * R * (∑ i, ∑ j, |H i j|)) ≤ x * (M+1) →
      ‖(∑' n, G n) - ∑ n ∈ J, G n‖ ≤ K * ((u:ℝ)^2)⁻¹ * X^2 * (Y^N)⁻¹ * (x⁻¹ ^ 3) := by
  obtain ⟨K,hK,hb⟩ := minor_poisson_rapid_tail χ hχ hcompact R hR hsupp N
  refine ⟨K,hK,?_⟩
  intro c q₀ _ _ h U r X u A B C a β Y M hX hu hY x H J G hM
  refine (minor_poisson_tail_le χ hχ hcompact X hX u hu A B C a β h U r J).trans
    (hb X q₀ u A B C β Y J hX (NeZero.pos _) hu hY ?_)
  intro n hn
  exact hM.trans (mul_le_mul_of_nonneg_left (minor_frequency_box_outside M n hn)
    (by unfold x; positivity))

end Kontorovich.ApollonianLocalGlobal
