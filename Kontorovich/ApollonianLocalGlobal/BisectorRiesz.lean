module

public import Kontorovich.ApollonianLocalGlobal.RayleighBumpKernel
import all Kontorovich.ApollonianLocalGlobal.MixingRepSphericalLift
import Kontorovich.ApollonianLocalGlobal.BoundaryAppSphere
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The complementary-series Riesz kernel smooths bounded continuous functions. -/

noncomputable section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped InnerProductSpace Topology

/-- The normalized complementary-series Riesz transform in chordal coordinates. -/
@[expose] public def bcrRiesz (s : ℝ) (G : BisectorSphere → ℂ) (x : BisectorSphere) : ℂ :=
  ((s - 1 : ℝ) : ℂ) * ∫ z : BisectorSphere,
    (((dist x z ^ 2 / 4) ^ (-(2 - s)) : ℝ) : ℂ) * G z ∂bkSphereArea

private def bcrRieszKernel (s : ℝ) (x z : BisectorSphere) : ℝ :=
  (dist x z ^ 2 / 4) ^ (-(2 - s))

private theorem bcrRiesz_area_eq : bkSphereArea = liftSphereProb := by
  unfold bkSphereArea liftSphereProb castMeasure liftCastMeasure
  rfl

private theorem bcrRiesz_chord_eq (x z : BisectorSphere) :
    dist x z ^ 2 / 4 = (1 - inner ℝ x.val z.val) / 2 := by
  have hx : ‖x.val‖ = 1 := (dist_zero_right _).symm.trans x.property
  have hz : ‖z.val‖ = 1 := (dist_zero_right _).symm.trans z.property
  change dist x.val z.val ^ 2 / 4 = _
  rw [dist_eq_norm, norm_sub_sq_real, hx, hz]
  ring

theorem bcrRiesz_eq_compIntertwiner (s : ℝ) (G : BisectorSphere → ℂ) (x : BisectorSphere) :
    bcrRiesz s G x = compIntertwiner s G x := by
  unfold bcrRiesz compIntertwiner
  rw [bcrRiesz_area_eq, ← integral_const_mul]
  have he : -(2 - s) = (s - 1) - 1 := by ring
  simp_rw [bcrRiesz_chord_eq, he, Complex.ofReal_mul, mul_assoc]

private theorem bcrRieszKernel_nonneg (s : ℝ) (x z : BisectorSphere) :
    0 ≤ bcrRieszKernel s x z :=
  Real.rpow_nonneg (by positivity) _

private theorem bcrRieszKernel_integrable {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    (x : BisectorSphere) : Integrable (bcrRieszKernel s x) bkSphereArea := by
  have he : (s - 1) - 1 = -(2 - s) := by ring
  have hi := compIntertwiner_kernel_integrable hs hs' x
  rw [← bcrRiesz_area_eq] at hi
  convert hi.const_mul ((s - 1)⁻¹) using 1
  funext z
  change bcrRieszKernel s x z =
    (s - 1)⁻¹ * ((s - 1) * ((1 - inner ℝ x.val z.val) / 2) ^ ((s - 1) - 1))
  rw [bcrRieszKernel, bcrRiesz_chord_eq, he, ← mul_assoc,
    inv_mul_cancel₀ (sub_ne_zero.mpr hs.ne'), one_mul]

private theorem bcrRieszKernel_mass {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    (x : BisectorSphere) : (∫ z, bcrRieszKernel s x z ∂bkSphereArea) = (s - 1)⁻¹ := by
  have h := (bcrRiesz_eq_compIntertwiner s (fun _ => 1) x).trans
    (compIntertwiner_one hs hs' x)
  simp only [bcrRiesz, mul_one] at h
  rw [integral_complex_ofReal, ← Complex.ofReal_mul] at h
  have hm : (s - 1) * (∫ z, bcrRieszKernel s x z ∂bkSphereArea) = 1 :=
    congrArg Complex.re h
  calc
    (∫ z, bcrRieszKernel s x z ∂bkSphereArea) =
        (s - 1)⁻¹ * ((s - 1) * ∫ z, bcrRieszKernel s x z ∂bkSphereArea) := by
      rw [← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hs.ne'), one_mul]
    _ = _ := by rw [hm, mul_one]

private theorem bcrRieszKernel_mul_integrable {s B : ℝ} (hs : 1 < s) (hs' : s < 2)
    {G : BisectorSphere → ℂ} (hG : Continuous G) (hB : ∀ z, ‖G z‖ ≤ B)
    (x : BisectorSphere) :
    Integrable (fun z => (bcrRieszKernel s x z : ℂ) * G z) bkSphereArea := by
  have hi := bcrRieszKernel_integrable hs hs' x
  refine (hi.mul_const B).mono'
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable hi.aestronglyMeasurable).mul
      hG.aestronglyMeasurable) (Filter.Eventually.of_forall fun z => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bcrRieszKernel_nonneg s x z)]
  exact mul_le_mul_of_nonneg_left (hB z) (bcrRieszKernel_nonneg s x z)

public theorem bcrRiesz_norm_le {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    {G : BisectorSphere → ℂ} (hG : Continuous G)
    {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B) (x : BisectorSphere) :
    ‖bcrRiesz s G x‖ ≤ B := by
  change ‖((s - 1 : ℝ) : ℂ) * ∫ z, (bcrRieszKernel s x z : ℂ) * G z ∂bkSphereArea‖ ≤ B
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hs.le)]
  calc
    _ ≤ (s - 1) * ∫ z, ‖(bcrRieszKernel s x z : ℂ) * G z‖ ∂bkSphereArea :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (sub_nonneg.mpr hs.le)
    _ ≤ (s - 1) * ∫ z, bcrRieszKernel s x z * B ∂bkSphereArea := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs.le)
      apply integral_mono (bcrRieszKernel_mul_integrable hs hs' hG hB x).norm
        ((bcrRieszKernel_integrable hs hs' x).mul_const B)
      intro z
      change ‖(bcrRieszKernel s x z : ℂ) * G z‖ ≤ bcrRieszKernel s x z * B
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (bcrRieszKernel_nonneg s x z)]
      exact mul_le_mul_of_nonneg_left (hB z) (bcrRieszKernel_nonneg s x z)
    _ = B := by rw [integral_mul_const, bcrRieszKernel_mass hs hs', ← mul_assoc,
        mul_inv_cancel₀ (sub_ne_zero.mpr hs.ne'), one_mul]

private theorem bcrRiesz_rpow_diff {a b p r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hp : 0 < p) (hp' : p ≤ 1) (hr : 0 < r) (hr' : r ≤ 1) :
    |a ^ (-p) - b ^ (-p)| ≤ |a - b| ^ r * (a ^ (-p-r) + b ^ (-p-r)) := by
  wlog hab : a ≤ b generalizing a b
  · simpa only [abs_sub_comm (a ^ (-p)) (b ^ (-p)), abs_sub_comm a b, add_comm] using
      this hb ha (le_of_not_ge hab)
  rcases ha.eq_or_lt with hzero | ha
  · subst a
    have hsum : r + (-p-r) = -p := by ring
    simp only [Real.zero_rpow (by linarith : -p ≠ 0),
      Real.zero_rpow (by linarith : -p-r ≠ 0), zero_sub, abs_neg,
      abs_of_nonneg hb, abs_of_nonneg (Real.rpow_nonneg hb _), zero_add]
    rw [← Real.rpow_add' hb (by rw [hsum]; linarith), hsum]
  have hb' : 0 < b := ha.trans_le hab
  have hd : 0 ≤ b - a := sub_nonneg.mpr hab
  have ht := Real.self_le_rpow_of_le_one (div_nonneg ha.le hb)
    ((div_le_one hb').2 hab) hp'
  have hu : 1 - (a / b) ^ p ≤ ((b - a) / a) ^ r := by
    by_cases h : (b - a) / a ≤ 1
    · calc
        _ ≤ 1 - a / b := sub_le_sub_left ht _
        _ = (b - a) / b := by rw [sub_div, div_self hb'.ne']
        _ ≤ (b - a) / a := div_le_div_of_nonneg_left hd ha hab
        _ ≤ _ := Real.self_le_rpow_of_le_one (div_nonneg hd ha.le) h hr'
    · have h1 := Real.rpow_le_rpow zero_le_one (le_of_not_ge h) hr.le
      rw [Real.one_rpow] at h1
      linarith [Real.rpow_nonneg (div_nonneg ha.le hb) p]
  have he : a ^ (-p) - b ^ (-p) = a ^ (-p) * (1 - (a/b) ^ p) := by
    rw [Real.div_rpow ha.le hb, Real.rpow_neg ha.le, Real.rpow_neg hb]
    have hpa := (Real.rpow_pos_of_pos ha p).ne'
    have hpb := (Real.rpow_pos_of_pos hb' p).ne'
    field_simp
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos ha hab (by linarith))),
    he, abs_sub_comm a b, abs_of_nonneg hd]
  calc
    _ ≤ a ^ (-p) * ((b - a) / a) ^ r :=
      mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg ha.le _)
    _ = (b - a) ^ r * a ^ (-p-r) := by
      rw [Real.div_rpow hd ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le,
        show a ^ (-p-r) = a ^ (-p) * a ^ (-r) from Real.rpow_add ha (-p) (-r)]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (Real.rpow_nonneg hb _)) (Real.rpow_nonneg hd _)

private theorem bcrRiesz_chord_sub_le (x y z : BisectorSphere) :
    |dist x z ^ 2 / 4 - dist y z ^ 2 / 4| ≤ dist x y := by
  have h0 : 0 ≤ dist x z + dist y z := by positivity
  have h4 : dist x z + dist y z ≤ 4 := by
    linarith [bisectorSphere_dist_le_two x z, bisectorSphere_dist_le_two y z]
  calc
    _ = |dist x z - dist y z| * (dist x z + dist y z) / 4 := by
      rw [show dist x z ^ 2 / 4 - dist y z ^ 2 / 4 =
        (dist x z - dist y z) * (dist x z + dist y z) / 4 by ring,
        abs_div, abs_mul, abs_of_nonneg h0, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    _ ≤ dist x y * 4 / 4 := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (abs_dist_sub_le x y z) h4 h0 dist_nonneg) (by norm_num)
    _ = _ := by ring

private theorem bcrRieszKernel_diff {s r : ℝ} (hs : 1 < s) (hs' : s < 2)
    (hr : 0 < r) (hrs : r < s - 1) (x y z : BisectorSphere) :
    |bcrRieszKernel s x z - bcrRieszKernel s y z| ≤
      dist x y ^ r * (bcrRieszKernel (s-r) x z + bcrRieszKernel (s-r) y z) := by
  have h := bcrRiesz_rpow_diff
    (a := dist x z ^ 2 / 4) (b := dist y z ^ 2 / 4)
    (by positivity) (by positivity) (sub_pos.mpr hs') (by exact (sub_le_sub_left hs.le 2).trans_eq (by norm_num) : 2 - s ≤ 1)
    hr (by linarith : r ≤ 1)
  have he : -(2-s)-r = -(2-(s-r)) := by ring
  rw [he] at h
  refine h.trans (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (abs_nonneg _) (bcrRiesz_chord_sub_le x y z) hr.le) ?_)
  exact add_nonneg (bcrRieszKernel_nonneg (s-r) x z) (bcrRieszKernel_nonneg (s-r) y z)

/-- The Hölder exponent used for the cap error in (4.10). -/
public theorem bcrRiesz_holder_explicit {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (G : BisectorSphere → ℂ), Continuous G → ∀ B : ℝ, (∀ x, ‖G x‖ ≤ B) →
        ∀ x y, ‖bcrRiesz s G x - bcrRiesz s G y‖ ≤ C * B * (dist x y ^ 2 / 4) ^ ((s - 1) / 4) := by
  let r := (s - 1) / 2
  let q := (s - 1) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  have hrs : r < s - 1 := by dsimp [r]; linarith
  have hq : 2 * q = r := by dsimp [q, r]; ring
  have hs0 : 0 ≤ s - 1 := sub_nonneg.mpr hs.le
  have hs1 : 1 < s - r := by linarith
  have hs2 : s - r < 2 := by linarith
  have hC : 0 < (s - 1) * (2 * (s - r - 1)⁻¹) * (4 : ℝ) ^ q :=
    mul_pos (mul_pos (sub_pos.mpr hs) (mul_pos (by norm_num)
      (inv_pos.mpr (sub_pos.mpr hs1)))) (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨(s - 1) * (2 * (s - r - 1)⁻¹) * (4 : ℝ) ^ q, hC, ?_⟩
  intro G hG B hB x y
  let F (z : BisectorSphere) : ℂ :=
    (bcrRieszKernel s x z : ℂ) * G z - (bcrRieszKernel s y z : ℂ) * G z
  let W (z : BisectorSphere) : ℝ := bcrRieszKernel (s - r) x z + bcrRieszKernel (s - r) y z
  have hFi : Integrable F bkSphereArea :=
    (bcrRieszKernel_mul_integrable hs hs' hG hB x).sub
      (bcrRieszKernel_mul_integrable hs hs' hG hB y)
  have hWi : Integrable W bkSphereArea :=
    (bcrRieszKernel_integrable hs1 hs2 x).add (bcrRieszKernel_integrable hs1 hs2 y)
  have hB0 : 0 ≤ B := (norm_nonneg (G x)).trans (hB x)
  have hbound (z : BisectorSphere) : ‖F z‖ ≤ (dist x y ^ r * B) * W z := by
    dsimp only [F]
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc _ ≤ |bcrRieszKernel s x z - bcrRieszKernel s y z| * B :=
          mul_le_mul_of_nonneg_left (hB z) (abs_nonneg _)
      _ ≤ (dist x y ^ r * W z) * B :=
          mul_le_mul_of_nonneg_right (bcrRieszKernel_diff hs hs' hr hrs x y z) hB0
      _ = _ := by ring
  have hm : (∫ z, W z ∂bkSphereArea) = 2 * (s - r - 1)⁻¹ := by
    dsimp only [W]
    rw [integral_add (bcrRieszKernel_integrable hs1 hs2 x)
      (bcrRieszKernel_integrable hs1 hs2 y), bcrRieszKernel_mass hs1 hs2 x,
      bcrRieszKernel_mass hs1 hs2 y, two_mul]
  have hp : dist x y ^ r = (4 : ℝ) ^ q * (dist x y ^ 2 / 4) ^ q := by
    rw [← hq, Real.div_rpow (sq_nonneg _) (by norm_num : (0 : ℝ) ≤ 4)]
    have he := Real.rpow_natCast_mul (dist_nonneg (x := x) (y := y)) 2 q
    norm_num only [Nat.cast_ofNat] at he
    rw [he, mul_div_cancel₀ _ (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) q).ne']
  have hd : bcrRiesz s G x - bcrRiesz s G y = ((s - 1 : ℝ) : ℂ) * ∫ z, F z ∂bkSphereArea := by
    change ((s - 1 : ℝ) : ℂ) * (∫ z, (bcrRieszKernel s x z : ℂ) * G z ∂bkSphereArea) -
      ((s - 1 : ℝ) : ℂ) * (∫ z, (bcrRieszKernel s y z : ℂ) * G z ∂bkSphereArea) = _
    rw [← mul_sub]; congr 1
    exact (integral_sub (bcrRieszKernel_mul_integrable hs hs' hG hB x)
      (bcrRieszKernel_mul_integrable hs hs' hG hB y)).symm
  rw [hd, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0]
  calc _ ≤ (s - 1) * ∫ z, ‖F z‖ ∂bkSphereArea :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) hs0
    _ ≤ (s - 1) * ∫ z, (dist x y ^ r * B) * W z ∂bkSphereArea :=
        mul_le_mul_of_nonneg_left (integral_mono hFi.norm (hWi.const_mul _) hbound) hs0
    _ = _ := by rw [integral_const_mul, hm, hp]; ring

/-- Uniform Hölder control in squared chordal distance. -/
public theorem bcrRiesz_holder {s : ℝ} (hs : 1 < s) (hs' : s < 2) :
    ∃ q C : ℝ, 0 < 2*q ∧ 2*q < s-1 ∧ 0 < C ∧
      ∀ (G : BisectorSphere → ℂ), Continuous G → ∀ B : ℝ, (∀ x, ‖G x‖ ≤ B) →
        ∀ x y, ‖bcrRiesz s G x - bcrRiesz s G y‖ ≤ C*B*(dist x y^2/4)^q := by
  obtain ⟨C, hC, h⟩ := bcrRiesz_holder_explicit hs hs'
  exact ⟨(s - 1) / 4, C, by linarith, by linarith, hC, h⟩

public theorem bcrRiesz_continuous {s : ℝ} (hs : 1 < s) (hs' : s < 2)
    {G : BisectorSphere → ℂ} (hG : Continuous G) :
    Continuous (bcrRiesz s G) := by
  let : CompactSpace BisectorSphere := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hG.continuousOn
  obtain ⟨q, C, hq, -, -, h⟩ := bcrRiesz_holder hs hs'
  have hq0 : 0 < q := by linarith
  refine continuous_iff_continuousAt.2 fun x => tendsto_iff_dist_tendsto_zero.2 ?_
  have hcont : Continuous fun y : BisectorSphere => C*B*(dist y x^2/4)^q :=
    continuous_const.mul ((Real.continuous_rpow_const hq0.le).comp
      (((continuous_id.dist continuous_const).pow 2).div_const 4))
  have hlim : Filter.Tendsto (fun y : BisectorSphere => C*B*(dist y x^2/4)^q)
      (𝓝 x) (𝓝 0) := by
    have ht : Filter.Tendsto (fun y : BisectorSphere => C*B*(dist y x^2/4)^q)
        (𝓝 x) (𝓝 (C*B*(dist x x^2/4)^q)) := hcont.continuousAt
    simpa [Real.zero_rpow hq0.ne'] using ht
  refine squeeze_zero (fun y => dist_nonneg) (fun y => ?_) hlim
  rw [dist_eq_norm]
  exact h G hG B (fun z => hB z (Set.mem_univ _)) y x

end Kontorovich.ApollonianLocalGlobal
