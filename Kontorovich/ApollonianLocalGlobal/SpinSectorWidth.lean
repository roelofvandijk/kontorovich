module
public import Kontorovich.ApollonianLocalGlobal.SpinBendSector

/-! BK (5.22)–(5.23). Extract the rank-one term uniformly in the twist. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

def spinSectorWidth (L Y ξ r : ℝ) := 1000000*L*(ξ+r+Y⁻¹)

theorem spinBendScale_nonneg (s : Seed) (a : bkAppendixGroup) : 0 ≤ spinBendScale s a := by
  have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed a) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _
  unfold spinBendScale
  positivity

theorem spin_sector_width (s : Seed) (a : bkAppendixGroup) (T Y ξ r R L : ℝ)
    (ht : 0 < T) (hy : 0 < Y) (hξ : 0 < ξ) (hr : 0 < r) (_hR : 0 < R)
    (hl : 1 ≤ L) (hm : spinBendScale s a * Y ≤ L*T)
    (hmin : 400*L*R ≤ Y) (hsmall : 4800*L*ξ ≤ 1) :
    let w := spinSectorWidth L Y ξ r
    0 < w ∧ spinBendScale s a * R + spinBendWidth s a Y ξ < T/100 ∧
    1600*spinBendWidth s a Y ξ ≤ T*w ∧
    spinBendScale s a * (256*Y + 2048*(2*r)*Y^2) ≤ T*w*Y/200 := by
  intro w
  have hl' : 0 < L := by linarith
  have hn := spinBendScale_nonneg s a
  have he : spinBendWidth s a Y ξ = 12*spinBendScale s a*Y*ξ := by
    unfold spinBendWidth spinBendScale
    ring
  have h₁ : 400*spinBendScale s a*R ≤ T := by
    apply (mul_le_mul_iff_right₀ hl').mp
    linarith only [mul_le_mul_of_nonneg_left hmin hn,hm]
  have h₂ : 4800*spinBendScale s a*Y*ξ ≤ T := by
    linarith only [mul_le_mul_of_nonneg_right hm hξ.le,mul_le_mul_of_nonneg_right hsmall ht.le]
  rw [he]
  unfold w spinSectorWidth
  refine ⟨by positivity,by linarith only [h₁,h₂,ht],?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right hm hξ.le,
      show 0 ≤ T*L*ξ by positivity,show 0 ≤ T*L*r by positivity,show 0 ≤ T*L*Y⁻¹ by positivity]
  · have h₃ := mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ r*Y)
    have h₄ : T*L*Y⁻¹*Y = T*L := by field_simp
    linarith only [hm,h₃,h₄,show 0 ≤ T*L by positivity,show 0 ≤ T*L*r*Y by positivity,
      show 0 ≤ T*L*ξ*Y by positivity]

theorem spin_sector_list_scale (s : Seed) {Y₁ Y T : ℝ} (L : SpinList Y₁)
    (i : ℕ) (hi : i ∈ L.indices) (hy : 0 < Y) (ht : 0 < T) (hh : Y₁*Y ≤ T) :
    spinBendScale s (L.lift i) * Y ≤
      (1+8*‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖)*T := by
  let M := ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖
  have hn : 0 ≤ M := norm_nonneg _
  have hx : spinBendScale s (L.lift i) ≤ (4*M)*(2*Y₁) := L.height i hi (4*M) (by positivity)
  change _ ≤ (1+8*M)*T
  linarith only [mul_le_mul_of_nonneg_right hx hy.le,mul_le_mul_of_nonneg_left hh hn,ht]

end Kontorovich.ApollonianLocalGlobal
