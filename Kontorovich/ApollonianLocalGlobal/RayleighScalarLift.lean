module

public import Kontorovich.ApollonianLocalGlobal.RayleighSphericalAverage
import Kontorovich.ApollonianLocalGlobal.SpinBallChart
import Kontorovich.ApollonianLocalGlobal.SpinUnimodular
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases

/-! Descent of smooth spherical frame representatives to scalar tests. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped ContDiff Matrix
open Filter MeasureTheory

theorem bk_rayleigh_scalar_section (z : BKH3Coordinates) (hz : z ∈ bkH3) :
    spinFoot (spinSimilarity z.1 z.2 hz) = z := by
  change bkH3Act (spinSimilarity z.1 z.2 hz) (0,1) = z
  erw [spinSimilarity_act]
  simp

theorem bk_rayleigh_same_foot (a b : BKSpinGroup) (h : spinFoot b = spinFoot a) :
    a⁻¹*b ∈ bkRayleighCompactSubgroup := by
  apply (bk_rayleigh_compact_iff_foot_one _).mpr
  rw [spinFoot_mul, h, ← spinFoot_mul, inv_mul_cancel]
  change bkH3Act 1 (0,1) = (0,1)
  apply bkH3Act_one
  exact (show (0 : ℝ) < 1 from zero_lt_one)

/-- A smooth frame representative of a compact-fixed quotient vector
descends through the upper-half-space section. -/
theorem bk_rayleigh_scalar_of_smooth_frame
    (q : ℕ) (D : Set BKH3Coordinates) (φ : BKH3Coordinates → ℝ)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (model : BKQuotientGroundComplement q D φ ρ)
    (v : V) (hv : ∀ k : bkRayleighCompactSubgroup, ρ.operator k.val v = v)
    (r : BKSpinGroup → ℂ) (hrep : model.rep (model.embed v) =ᵐ[model.μ] r)
    (hr : ∀ g : BKSpinGroup,
      ∃ (U : Set (Fin 2 → Fin 2 → ℂ)) (R : (Fin 2 → Fin 2 → ℂ) → ℂ),
        IsOpen U ∧ bkSpinEntries g ∈ U ∧ ContDiffOn ℝ ∞ R U ∧
          ∀ a : BKSpinGroup, bkSpinEntries a ∈ U → R (bkSpinEntries a) = r a) :
    ∃ f : BKH3Coordinates → ℂ,
      ContDiffOn ℝ ∞ f bkH3 ∧
      (∀ (γ : bkAppendixH3Subgroup q) z, z ∈ bkH3 → f (bkH3Act γ z) = f z) ∧
      model.rep (model.embed v) =ᵐ[model.μ] fun a => f (spinFoot a) := by
  classical
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  let _ : model.μ.IsHaarMeasure := model.haar
  let _ : model.μ.IsMulRightInvariant := spin_right_invariant model.μ
  have ho : IsOpen bkH3 := isOpen_lt continuous_const continuous_snd
  have hentry : Continuous bkSpinEntries := continuous_subtype_val
  have hrc : Continuous r := by
    apply continuous_iff_continuousAt.mpr
    intro a
    obtain ⟨U, R, hU, ha, hR, he⟩ := hr a
    have hcont := (hR.continuousOn.continuousAt (hU.mem_nhds ha)).comp hentry.continuousAt
    refine hcont.congr ?_
    filter_upwards [hentry.continuousAt.eventually_mem (hU.mem_nhds ha)] with y hy
    exact he y hy
  have hright (k : bkRayleighCompactSubgroup) (a : BKSpinGroup) : r (a*k.val) = r a := by
    have hm := measurePreserving_mul_right model.μ k.val
    have he : model.rep (model.embed v) =ᵐ[model.μ] fun a => r (a*k.val) :=
      (bk_rayleigh_model_rep_right_fixed q D φ ρ model v hv k).trans (hm.quasiMeasurePreserving.ae_eq_comp hrep)
    have he' := hrep.symm.trans he
    exact (congrFun (Measure.eq_of_ae_eq he' hrc (hrc.comp (continuous_id.mul continuous_const))) a).symm
  have hleft (γ : bkAppendixH3Subgroup q) (a : BKSpinGroup) : r (γ.val*a) = r a := by
    have hm := measurePreserving_mul_left model.μ γ.val
    have hi : (fun a => model.rep (model.embed v) (γ.val*a)) =ᵐ[model.μ] model.rep (model.embed v) :=
      Filter.Eventually.of_forall (model.rep_invariant (model.embed v) γ)
    have he : (fun a => r (γ.val*a)) =ᵐ[model.μ] r :=
      (hm.quasiMeasurePreserving.ae_eq_comp hrep).symm.trans (hi.trans hrep)
    exact congrFun (Measure.eq_of_ae_eq he (hrc.comp (continuous_const.mul continuous_id)) hrc) a
  let f (z : BKH3Coordinates) := if hz : z ∈ bkH3 then r (spinSimilarity z.1 z.2 hz) else 0
  let S (z : BKH3Coordinates) : ℂ := Real.sqrt z.2
  let T (z : BKH3Coordinates) : Fin 2 → Fin 2 → ℂ := !![S z, z.1 / S z; 0, 1 / S z]
  have hS : ContDiffOn ℝ ∞ S bkH3 := Complex.ofRealCLM.contDiff.comp_contDiffOn <|
    contDiff_snd.contDiffOn.sqrt fun z hz => (show 0 < z.2 from hz).ne'
  have hS₀ (z : BKH3Coordinates) (hz : z ∈ bkH3) : S z ≠ 0 := by
    change (↑(Real.sqrt z.2) : ℂ) ≠ 0
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < z.2 from hz)).ne'
  have hfst : ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => z.1) bkH3 := contDiff_fst.contDiffOn
  have hT : ContDiffOn ℝ ∞ T bkH3 := by
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact hS
    · change ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => z.1 / S z) bkH3
      simpa only [div_eq_mul_inv, Pi.inv_apply] using hfst.mul (hS.inv hS₀)
    · exact contDiffOn_const
    · change ContDiffOn ℝ ∞ (fun z : BKH3Coordinates => 1 / S z) bkH3
      have hone : ContDiffOn ℝ ∞ (fun _ : BKH3Coordinates => (1 : ℂ)) bkH3 := contDiffOn_const
      simpa only [div_eq_mul_inv, Pi.inv_apply] using hone.mul (hS.inv hS₀)
  have hf : ContDiffOn ℝ ∞ f bkH3 := by
    rw [ho.contDiffOn_iff]
    intro z hz
    obtain ⟨U, R, hU, hzU, hR, he⟩ := hr (spinSimilarity z.1 z.2 hz)
    have hzat : T z ∈ U := hzU
    have hTat := hT.contDiffAt (ho.mem_nhds hz)
    refine ((hR.contDiffAt (hU.mem_nhds hzat)).comp z hTat).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hz, hTat.continuousAt.eventually_mem (hU.mem_nhds hzat)] with w hw hwU
    change f w = R (T w)
    have hTw : T w = bkSpinEntries (spinSimilarity w.1 w.2 hw) := rfl
    rw [hTw]
    simpa [f, hw] using (he (spinSimilarity w.1 w.2 hw) hwU).symm
  have hval (a : BKSpinGroup) : f (spinFoot a) = r a := by
    let b := spinSimilarity (spinFoot a).1 (spinFoot a).2 (spinFoot_mem a)
    have hb : spinFoot b = spinFoot a := bk_rayleigh_scalar_section _ (spinFoot_mem a)
    let k : bkRayleighCompactSubgroup := ⟨b⁻¹*a, bk_rayleigh_same_foot b a hb.symm⟩
    have hk : b * k.val = a := by
      change b * (b⁻¹ * a) = a
      simp [← mul_assoc]
    calc
      _ = r b := by simp [f, b, spinFoot_mem]
      _ = r (b * k.val) := (hright k b).symm
      _ = _ := congrArg r hk
  refine ⟨f, hf, ?_, hrep.trans (Filter.Eventually.of_forall fun a => (hval a).symm)⟩
  intro γ z hz
  let b := spinSimilarity z.1 z.2 hz
  have hb : spinFoot b = z := bk_rayleigh_scalar_section z hz
  calc
    f (bkH3Act γ.val z) = f (spinFoot (γ.val*b)) := by rw [spinFoot_mul, hb]
    _ = r (γ.val*b) := hval _
    _ = r b := hleft γ b
    _ = f z := by simp [f, b, hz]

end Kontorovich.ApollonianLocalGlobal
