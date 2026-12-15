module
public import Kontorovich.ApollonianLocalGlobal.BisectorModelPair
public import Kontorovich.ApollonianLocalGlobal.BisectorModelAverage
public import Kontorovich.ApollonianLocalGlobal.BisectorRadialErrorCap
public import Kontorovich.ApollonianLocalGlobal.BisectorRieszLimit
import Kontorovich.ApollonianLocalGlobal.BisectorRadialErrorAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Angular main term in (4.10). The right factor tests the inverse endpoint
because the repelling pole is antipodal to the attracting pole. -/
noncomputable section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
local instance : CompactSpace BisectorSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

public theorem bcr_angular_pair {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (m : Measure bkRayleighCompactSubgroup)
    [IsProbabilityMeasure m] [m.IsMulLeftInvariant] :
    ∃ q C : ℝ, 0 < 2*q ∧ 2*q < s-1 ∧ 0 < C ∧
      ∀ (e v : SpinLp 1 μ) (F : C(BisectorSphere,ℂ)),
      (∀ a, ⟪(spinRegular 1 μ).operator a e,e⟫_ℂ = bkSphericalCoefficient s a) →
      (v,F) ∈ bcrOrbitGraph (spinRegular 1 μ) e s →
      ∀ (x y : BisectorSphere) (r u t : ℝ), 1 ≤ t →
        ‖(Real.exp ((2-s)*t) : ℂ) * ⟪(spinRegular 1 μ).operator (bkCartanRay t)
            (bcrAngularAverage m (spinRegular 1 μ) (bisectorCap (sphereNeg y) u) v),
            bcrAngularAverage m (spinRegular 1 μ) (bisectorCap x r) v⟫_ℂ -
          (∫ z in bisectorCap x r, bcrRiesz s F z ∂bkSphereArea) *
           conj (∫ z in bisectorCap y u, bcrRiesz s F z ∂bkSphereArea) / ((s-1 : ℝ):ℂ)‖ ≤
          C * ‖F‖ * ‖F‖ * Real.exp (-2*q*t) := by
  obtain ⟨q,C,hq,hq',hC,h⟩ := bcrRiesz_ray_error hs hs'
  refine ⟨q,C,hq,hq',hC,?_⟩
  intro e v F he hv x y r u t ht
  let ρ := spinRegular 1 μ
  obtain ⟨U,hU,hu,hN,_⟩ := bcr_model_angular_average ρ m hs hs' hv
    (Φ := bisectorCap x r) Metric.isOpen_ball
  obtain ⟨W,hW,hw,_,hS⟩ := bcr_model_angular_average ρ m hs hs' hv
    (Φ := bisectorCap (sphereNeg y) u) Metric.isOpen_ball
  have heq : sphereNeg ⁻¹' bisectorCap (sphereNeg y) u = bisectorCap y u := by
    ext z
    change dist (-z.val) (-y.val) < u ↔ dist z.val y.val < u
    rw [dist_neg_neg]
  rw [heq] at hS
  have hh := h U (fun x => conj (W x)) U.continuous W.continuous.star ‖F‖ ‖F‖
    (fun x => (U.norm_coe_le_norm x).trans hu)
    (fun x => by rw [Complex.norm_conj]; exact (W.norm_coe_le_norm x).trans hw) t ht
  dsimp only at hh
  rw [bcrRiesz_conj,hN,hS] at hh
  unfold bcrAngularAverage
  erw [bcr_model_pair ρ hs hs' he hW hU]
  exact hh

public theorem bcr_mass_product {s d C a b ε X Y : ℝ} (hs : 1 < s) (hd : 0 < d) (hC : 0 < C)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) (hε : 0 ≤ ε) (hε' : ε ≤ 1)
    (hx : |X-d*a| ≤ C*ε) (hy : |Y-d*b| ≤ C*ε) :
    ‖(X:ℂ) * conj (Y:ℂ) / ((s-1:ℝ):ℂ) - ((d^2/(s-1)*a*b : ℝ):ℂ)‖ ≤
      (C*(2*d+C)/(s-1)) * ε := by
  have hY : |Y| ≤ d+C := by
    have h := abs_sub_abs_le_abs_sub Y (d*b)
    rw [abs_of_nonneg (mul_nonneg hd.le hb)] at h
    nlinarith
  have hX : |d*a| ≤ d := by rw [abs_of_nonneg (mul_nonneg hd.le ha)]; nlinarith
  have h : |X*Y - d^2*a*b| ≤ C*(2*d+C)*ε := by
    rw [show X*Y - d^2*a*b = (X-d*a)*Y + d*a*(Y-d*b) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul hx hY (abs_nonneg _) (by positivity))
      (mul_le_mul hX hy (abs_nonneg _) hd.le)).trans_eq (by ring)
  rw [Complex.conj_ofReal,← Complex.ofReal_mul,← Complex.ofReal_div,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,show X*Y/(s-1)-d^2/(s-1)*a*b = (X*Y-d^2*a*b)/(s-1) by ring,
    abs_div,abs_of_pos (sub_pos.mpr hs),div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h (by linarith)

public theorem bcr_angular_real {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    {μ : Measure BKSpinGroup} [μ.IsHaarMeasure] (m : Measure bkRayleighCompactSubgroup)
    [IsProbabilityMeasure m] [m.IsMulLeftInvariant] :
    ∃ q C : ℝ, 0 < 2*q ∧ 2*q < s-1 ∧ 0 < C ∧
      ∀ (e v : SpinLp 1 μ) (F : C(BisectorSphere,ℂ)),
      (∀ a, ⟪(spinRegular 1 μ).operator a e,e⟫_ℂ = bkSphericalCoefficient s a) →
      (v,F) ∈ bcrOrbitGraph (spinRegular 1 μ) e s →
      (∀ᵐ z ∂bkSphereArea, (bcrRiesz s F z).im = 0) →
      ∀ (x y : BisectorSphere) (r u t : ℝ), 1 ≤ t →
        ‖(Real.exp ((2-s)*t) : ℂ) * ⟪(spinRegular 1 μ).operator (bkCartanRay t)
            (bcrAngularAverage m (spinRegular 1 μ) (bisectorCap (sphereNeg y) u) v),
            bcrAngularAverage m (spinRegular 1 μ) (bisectorCap x r) v⟫_ℂ -
          ((∫ z in bisectorCap x r, (bcrRiesz s F z).re ∂bkSphereArea : ℝ) : ℂ) *
           conj ((∫ z in bisectorCap y u, (bcrRiesz s F z).re ∂bkSphereArea : ℝ) : ℂ) / ((s-1 : ℝ):ℂ)‖ ≤
          C * ‖F‖ * ‖F‖ * Real.exp (-2*q*t) := by
  obtain ⟨q,C,hq,hsq,hC,h⟩ := bcr_angular_pair (μ := μ) hs hs' m
  refine ⟨q,C,hq,hsq,hC,?_⟩
  intro e v F he hv hre x y r u t ht
  have heq (S : Set BisectorSphere) :
      ((∫ z in S, (bcrRiesz s F z).re ∂bkSphereArea : ℝ) : ℂ) =
        ∫ z in S, bcrRiesz s F z ∂bkSphereArea := by
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hre] with z hz
    exact Complex.ext rfl (by simpa using hz.symm)
  rw [heq,heq]
  exact h e v F he hv x y r u t ht

end Kontorovich.ApollonianLocalGlobal
