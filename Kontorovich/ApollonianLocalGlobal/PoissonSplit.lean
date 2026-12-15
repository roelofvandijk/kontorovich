module

public import TauCeti.Analysis.Fourier.PoissonSummation
public import Kontorovich.ApollonianLocalGlobal.QuadraticSums
import TauCeti.Analysis.Fourier.ChangeOfVariables

@[expose] public section

open scoped Real RealInnerProductSpace SchwartzMap FourierTransform ContDiff

namespace Kontorovich.ApollonianLocalGlobal

/-- Embed an integer coordinate vector into the corresponding Euclidean space. -/
def integerCoordinates {ι : Type*} (n : ι → ℤ) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i ↦ (n i : ℝ)

/-- Poisson summation over the integer coordinate lattice with a real shift. -/
private theorem poisson_integer_coordinates {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (v : EuclideanSpace ℝ ι) :
    (∑' n : ι → ℤ, f (v + integerCoordinates n)) =
      ∑' n : ι → ℤ, 𝓕 (f : EuclideanSpace ℝ ι → ℂ) (integerCoordinates n) *
        Complex.exp (2 * Real.pi * Complex.I * ⟪v, integerCoordinates n⟫) := by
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
  have h := SchwartzMap.tsum_eq_tsum_fourier_span_orthonormalBasis f o v
  change (∑' ℓ : L, f (v + (ℓ : EuclideanSpace ℝ ι))) =
    ∑' m : L, 𝓕 (f : EuclideanSpace ℝ ι → ℂ) m *
      Complex.exp (2 * Real.pi * Complex.I * ⟪v, (m : EuclideanSpace ℝ ι)⟫) at h
  have hl := e.toEquiv.tsum_eq (fun ℓ : L ↦ f (v + (ℓ : EuclideanSpace ℝ ι)))
  have hr := e.toEquiv.tsum_eq (fun m : L ↦
    𝓕 (f : EuclideanSpace ℝ ι → ℂ) m *
      Complex.exp (2 * Real.pi * Complex.I * ⟪v, (m : EuclideanSpace ℝ ι)⟫))
  exact (by simpa only [LinearEquiv.coe_toEquiv, he] using hl.trans (h.trans hr.symm))

/-- Schwartz functions are absolutely summable on translates of the integer lattice. -/
private theorem summable_norm_integer_coordinates {ι : Type*} [Fintype ι]
    (f : 𝓢(EuclideanSpace ℝ ι, ℂ)) (v : EuclideanSpace ℝ ι) :
    Summable fun n : ι → ℤ ↦ ‖f (v + integerCoordinates n)‖ := by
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
  have h : Summable (fun ℓ : L ↦ ‖f (v + (ℓ : EuclideanSpace ℝ ι))‖) :=
    ZLattice.summable_norm_poisson_left L f v
  refine (e.toEquiv.summable_iff.mpr h).congr fun n ↦ ?_
  change ‖f (v + (e n : EuclideanSpace ℝ ι))‖ = _
  rw [he]

/-- Poisson summation on the affine lattice in the bracket of BK Lemma 7.1.
The physical shift is `b`, the lattice spacing is `a`, and the positive dual
phase pairs the normalized shift `a⁻¹ • b` with the integer frequency. In the
paper `a = u * q₀` and `b = u • (k, ℓ)`. -/
private theorem poisson_residue_class (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ))
    (a : ℝ) (ha : 0 < a) (b : EuclideanSpace ℝ (Fin 2)) :
    (∑' n : Fin 2 → ℤ, f (b + a • integerCoordinates n)) =
      ((a : ℂ) ^ 2)⁻¹ *
        ∑' n : Fin 2 → ℤ,
          𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a⁻¹ • integerCoordinates n) *
            Complex.exp (2 * Real.pi * Complex.I * ⟪a⁻¹ • b, integerCoordinates n⟫) := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.equivOfInverse
      (a • ContinuousLinearMap.id ℝ E) (a⁻¹ • ContinuousLinearMap.id ℝ E)
      (fun x ↦ by simp [smul_smul, ha.ne'])
      (fun x ↦ by simp [smul_smul, ha.ne'])
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A f
  have hg (x : E) : g x = f (a • x) := by
    simp [g, A]
  have hgF : (g : E → ℂ) = fun x ↦ f (a • x) := funext hg
  have h := poisson_integer_coordinates g (a⁻¹ • b)
  simp_rw [hg, smul_add, smul_smul, mul_inv_cancel₀ ha.ne', one_smul, hgF,
    TauCeti.fourier_comp_smul, finrank_euclideanSpace_fin, abs_of_nonneg (sq_nonneg a),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, mul_assoc, tsum_mul_left] at h
  convert h using 1
  ac_rfl

/-- The residue-class bracket in (7.1), with physical spacing `u * q₀` and
dual phase shift `q₀⁻¹ • integerCoordinates k`. The smooth compactly supported
function `F` includes the cutoffs and the real oscillatory factor. -/
private theorem poisson_residue_class_bk
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (u q₀ : ℝ) (hu : 0 < u) (hq₀ : 0 < q₀)
    (k : Fin 2 → ℤ) :
    (∑' n : Fin 2 → ℤ, F (u • (q₀ • integerCoordinates n + integerCoordinates k))) =
      (((u : ℂ) * (q₀ : ℂ)) ^ 2)⁻¹ *
        ∑' n : Fin 2 → ℤ, 𝓕 F ((u * q₀)⁻¹ • integerCoordinates n) *
          Complex.exp (2 * Real.pi * Complex.I *
            ⟪q₀⁻¹ • integerCoordinates k, integerCoordinates n⟫) := by
  let f := hcompact.toSchwartzMap hF
  have hshift : (u * q₀)⁻¹ • (u • integerCoordinates k) = q₀⁻¹ • integerCoordinates k := by
    rw [smul_smul, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hu.ne', mul_one]
  have h := poisson_residue_class f (u * q₀) (mul_pos hu hq₀) (u • integerCoordinates k)
  simp only [smul_add, smul_smul, add_comm, Complex.ofReal_mul, hshift, f] at h ⊢
  exact h

/-- The sampled Fourier transform of a Schwartz function is absolutely summable. -/
theorem summable_norm_fourier_integer_coordinates
    (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) (a : ℝ) (ha : 0 < a) :
    Summable fun n : Fin 2 → ℤ ↦
      ‖𝓕 (f : EuclideanSpace ℝ (Fin 2) → ℂ) (a⁻¹ • integerCoordinates n)‖ := by
  let E := EuclideanSpace ℝ (Fin 2)
  let A : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.equivOfInverse
      (a⁻¹ • ContinuousLinearMap.id ℝ E) (a • ContinuousLinearMap.id ℝ E)
      (fun x ↦ by simp [smul_smul, ha.ne'])
      (fun x ↦ by simp [smul_smul, ha.ne'])
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A (𝓕 f)
  simpa [g, A, E, SchwartzMap.fourier_coe] using summable_norm_integer_coordinates g 0

/-- The least nonnegative integer representatives of a residue pair. -/
def residueCoordinates {q : ℕ} (z : ZMod q × ZMod q) : Fin 2 → ℤ :=
  ![(z.1.val : ℤ), (z.2.val : ℤ)]

/-- The positive Poisson phase on a residue pair agrees with the modular character. -/
private theorem residuePhase {q : ℕ} [NeZero q] (z : ZMod q × ZMod q) (n : Fin 2 → ℤ) :
    Complex.exp (2 * Real.pi * Complex.I *
        ⟪(q : ℝ)⁻¹ • integerCoordinates (residueCoordinates z), integerCoordinates n⟫) =
      ZMod.stdAddChar ((n 0 : ZMod q) * z.1 + (n 1 : ZMod q) * z.2) := by
  let j : ℤ := n 0 * (z.1.val : ℤ) + n 1 * (z.2.val : ℤ)
  have hj : (j : ZMod q) = (n 0 : ZMod q) * z.1 + (n 1 : ZMod q) * z.2 := by
    simp [j]
  have hi : ⟪integerCoordinates (residueCoordinates z), integerCoordinates n⟫ = (j : ℝ) := by
    simp [j, residueCoordinates, integerCoordinates, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
  rw [← hj, ZMod.stdAddChar_coe, real_inner_smul_left, hi]
  push_cast
  rw [div_eq_mul_inv]
  ac_rfl

/-- The Poisson formula in BK Lemma 7.1, starting from the sum split into
residue classes and using the normalized complete sum (5.25). -/
private theorem poisson_complete_bk {q : ℕ} [NeZero q] (A B C : ℤ) (r : ZMod q)
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (u : ℝ) (hu : 0 < u) :
    (∑ z : ZMod q × ZMod q, ZMod.stdAddChar (quadPhase A B C r 0 0 z) *
      ∑' n : Fin 2 → ℤ,
        F (u • ((q : ℝ) • integerCoordinates n + integerCoordinates (residueCoordinates z)))) =
      ((u : ℂ) ^ 2)⁻¹ *
        ∑' n : Fin 2 → ℤ, 𝓕 F ((u * q)⁻¹ • integerCoordinates n) *
          complete q A B C r (n 0) (n 1) := by
  classical
  have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  let W (z : ZMod q × ZMod q) := ZMod.stdAddChar (quadPhase A B C r 0 0 z)
  let J (n : Fin 2 → ℤ) := 𝓕 F ((u * q)⁻¹ • integerCoordinates n)
  let P (z : ZMod q × ZMod q) (n : Fin 2 → ℤ) :=
    Complex.exp (2 * Real.pi * Complex.I *
      ⟪(q : ℝ)⁻¹ • integerCoordinates (residueCoordinates z), integerCoordinates n⟫)
  let d : ℂ := (((u : ℂ) * (q : ℂ)) ^ 2)⁻¹
  have hd : d = ((u : ℂ) ^ 2)⁻¹ / (q : ℂ) ^ 2 := by
    simp [d, mul_pow, mul_inv_rev, div_eq_mul_inv, mul_comm]
  have hJ : Summable fun n ↦ ‖J n‖ := by
    exact summable_norm_fourier_integer_coordinates (hcompact.toSchwartzMap hF)
      (u * q) (mul_pos hu hq)
  have hP (z : ZMod q × ZMod q) (n : Fin 2 → ℤ) : ‖P z n‖ = 1 := by
    simp [P, Complex.norm_exp, Complex.mul_re, Complex.mul_im]
  have hsum (z : ZMod q × ZMod q) :
      Summable fun n ↦ W z * (J n * P z n) := by
    apply (hJ.mul_left ‖W z‖).of_norm_bounded
    intro n
    simp [hP]
  have hc (z : ZMod q × ZMod q) (n : Fin 2 → ℤ) :
      W z * P z n = ZMod.stdAddChar (quadPhase A B C r (n 0) (n 1) z) := by
    rw [show P z n = _ from residuePhase z n]
    dsimp only [W]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp [quadPhase, add_assoc]
  change (∑ z : ZMod q × ZMod q, W z *
      ∑' n : Fin 2 → ℤ, F (u • ((q : ℝ) • integerCoordinates n +
        integerCoordinates (residueCoordinates z)))) = _
  calc
    _ = ∑ z : ZMod q × ZMod q, W z * (d * ∑' n, J n * P z n) := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have hz := poisson_residue_class_bk F hF hcompact u q hu hq (residueCoordinates z)
      rw [hz, Complex.ofReal_natCast]
    _ = d * ∑ z : ZMod q × ZMod q, ∑' n, W z * (J n * P z n) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [tsum_mul_left]
      ac_rfl
    _ = d * ∑' n, ∑ z : ZMod q × ZMod q,
          W z * (J n * P z n) := by
      rw [Summable.tsum_finsetSum]
      exact fun z _ ↦ hsum z
    _ = d * ∑' n, J n * ∑ z : ZMod q × ZMod q,
          ZMod.stdAddChar (quadPhase A B C r (n 0) (n 1) z) := by
      congr 1
      refine tsum_congr fun n ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [← hc]
      ac_rfl
    _ = _ := by
      rw [hd, div_eq_mul_inv, mul_assoc]
      rw [← tsum_mul_left]
      congr 1
      refine tsum_congr fun n ↦ ?_
      change _ = J n * complete q A B C r (n 0) (n 1)
      rw [complete, div_eq_mul_inv]
      ac_rfl

/-- Euclidean division of an integer by a positive modulus. -/
def integerResidueEquiv (q : ℕ) [NeZero q] : ℤ ≃ ZMod q × ℤ := by
  refine ⟨fun n ↦ (n, n / q), fun p ↦ (p.1.val : ℤ) + (q : ℤ) * p.2, ?_, ?_⟩
  · intro n
    simpa only [ZMod.val_intCast] using Int.emod_add_mul_ediv n q
  · intro p
    apply Prod.ext
    · simp
    · have hq : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
      change ((p.1.val : ℤ) + (q : ℤ) * p.2) / q = p.2
      rw [Int.add_mul_ediv_left _ _ hq, Int.ediv_eq_zero_of_lt]
      · simp
      · exact_mod_cast Nat.zero_le p.1.val
      · exact_mod_cast p.1.val_lt

/-- BK Lemma 7.1 for the even-dilation signal. The smooth compactly supported
function `F` contains the real-frequency quadratic phase and the two cutoffs.
The reduced rational numerator is `r` and its denominator is `q`. -/
theorem poisson_signal_bk {q : ℕ} [NeZero q] (A B C : ℤ) (r : ZMod q)
    (F : EuclideanSpace ℝ (Fin 2) → ℂ) (hF : ContDiff ℝ ∞ F)
    (hcompact : HasCompactSupport F) (u : ℝ) (hu : 0 < u) :
    (∑' t : Fin 2 → ℤ, ZMod.stdAddChar (quadPhase A B C r 0 0 (t 0, t 1)) *
        F (u • integerCoordinates t)) =
      ((u : ℂ) ^ 2)⁻¹ *
        ∑' n : Fin 2 → ℤ, 𝓕 F ((u * q)⁻¹ • integerCoordinates n) *
          complete q A B C r (n 0) (n 1) := by
  classical
  let e : ((ZMod q × ZMod q) × (Fin 2 → ℤ)) ≃ (Fin 2 → ℤ) :=
    (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv ℤ)).trans
      ((Equiv.prodProdProdComm (ZMod q) (ZMod q) ℤ ℤ).trans
        ((Equiv.prodCongr (integerResidueEquiv q).symm (integerResidueEquiv q).symm).trans
          (finTwoArrowEquiv ℤ).symm))
  let H (t : Fin 2 → ℤ) := ZMod.stdAddChar (quadPhase A B C r 0 0 (t 0, t 1)) *
    F (u • integerCoordinates t)
  have he (z : ZMod q × ZMod q) (n : Fin 2 → ℤ) :
      e (z, n) = ![(z.1.val : ℤ) + (q : ℤ) * n 0, (z.2.val : ℤ) + (q : ℤ) * n 1] := rfl
  have hterm (z : ZMod q × ZMod q) (n : Fin 2 → ℤ) :
      H (e (z, n)) = ZMod.stdAddChar (quadPhase A B C r 0 0 z) *
        F (u • ((q : ℝ) • integerCoordinates n + integerCoordinates (residueCoordinates z))) := by
    have hz : ((e (z, n) 0 : ZMod q), (e (z, n) 1 : ZMod q)) = z := by
      rw [he]
      ext <;> simp
    have hn : integerCoordinates (e (z, n)) =
        (q : ℝ) • integerCoordinates n + integerCoordinates (residueCoordinates z) := by
      rw [he]
      ext i
      fin_cases i <;> simp [integerCoordinates, residueCoordinates, add_comm]
    simp only [H, hz, hn]
  let E := EuclideanSpace ℝ (Fin 2)
  let U : E ≃L[ℝ] E :=
    ContinuousLinearEquiv.equivOfInverse
      (u • ContinuousLinearMap.id ℝ E) (u⁻¹ • ContinuousLinearMap.id ℝ E)
      (fun x ↦ by simp [smul_smul, hu.ne'])
      (fun x ↦ by simp [smul_smul, hu.ne'])
  let g := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ U (hcompact.toSchwartzMap hF)
  have hg : Summable fun t : Fin 2 → ℤ ↦ ‖F (u • integerCoordinates t)‖ := by
    simpa [g, U, E] using summable_norm_integer_coordinates g 0
  have hH : Summable H := hg.of_norm_bounded fun t ↦ by
    simp [H, ZMod.stdAddChar_apply, Circle.norm_coe]
  change (∑' t, H t) = _
  calc
    _ = ∑' p, H (e p) := (e.tsum_eq H).symm
    _ = ∑' z, ∑' n, H (e (z, n)) := ((e.summable_iff).mpr hH).tsum_prod
    _ = _ := by
      simp only [tsum_fintype, hterm, tsum_mul_left]
      exact poisson_complete_bk A B C r F hF hcompact u hu

end Kontorovich.ApollonianLocalGlobal
