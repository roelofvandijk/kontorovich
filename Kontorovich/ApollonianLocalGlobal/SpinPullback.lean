module
public import Kontorovich.ApollonianLocalGlobal.SpinDegree
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Pullback from the base to a principal cover in (4.5). -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace ENNReal

variable (q : ℕ) [NeZero q] (μ : Measure BKSpinGroup) [μ.IsHaarMeasure]

theorem spin_cover_operator :
    ∃ L : SpinLp 1 μ →L[ℂ] SpinLp q μ,
      ∀ v, L v = (spin_cover_mem q μ v).toLp _ := by
  let T (v : SpinLp 1 μ) := (spin_cover_mem q μ v).toLp _
  have pull {f g : BKSpinGroup → ℂ} (h : f =ᵐ[μ.restrict (spinDomain 1)] g) :
      f ∘ spinFrame 1 =ᵐ[μ.restrict (spinDomain q)] g ∘ spinFrame 1 := by
    have hh : f =ᵐ[Measure.map (spinFrame 1) (μ.restrict (spinDomain q))] g := by
      rw [spin_frame_degree]
      exact Measure.ae_smul_measure h _
    exact ae_of_ae_map (spinFrame_measurable 1).aemeasurable hh
  let L : SpinLp 1 μ →ₗ[ℂ] SpinLp q μ := {
    toFun := T
    map_add' := by
      intro v w
      apply Lp.ext
      refine (spin_cover_mem q μ (v+w)).coeFn_toLp.trans ?_
      refine (pull (Lp.coeFn_add v w)).trans ?_
      exact (((spin_cover_mem q μ v).coeFn_toLp.symm.add
        (spin_cover_mem q μ w).coeFn_toLp.symm).trans (Lp.coeFn_add _ _).symm)
    map_smul' := by
      intro c v
      apply Lp.ext
      refine (spin_cover_mem q μ (c • v)).coeFn_toLp.trans ?_
      refine (pull (Lp.coeFn_smul c v)).trans ?_
      filter_upwards [(spin_cover_mem q μ v).coeFn_toLp,Lp.coeFn_smul c (T v)] with z hz hh
      change c • spinLpRep 1 μ v z = (c • T v : SpinLp q μ) z
      rw [hh]
      exact congrArg (c • ·) hz.symm }
  let d : ℝ := Fintype.card (BKAppendixQuotient q)
  have hd : 0 ≤ d := by unfold d; positivity
  have hb (v : SpinLp 1 μ) : ‖L v‖ ≤ Real.sqrt d * ‖v‖ := by
    have he : ⟪L v,L v⟫_ℂ = d • ⟪v,v⟫_ℂ := spin_cover_inner q μ v v
    have hr := congrArg Complex.re he
    simp only [inner_self_eq_norm_sq_to_K,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,
      ← RCLike.ofReal_pow,Complex.ofReal_im,zero_mul,sub_zero] at hr
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hd]
    exact hr.le
  exact ⟨L.mkContinuous _ hb,fun v => rfl⟩

omit [NeZero q] in
theorem spin_rep_ext {x y : SpinLp q μ} (h : spinLpRep q μ x =ᵐ[μ] spinLpRep q μ y) :
    x = y := by
  let _ := spin_right_invariant μ
  apply Lp.ext
  exact (spinLpRep_fixed q μ x).symm.trans (h.restrict.trans (spinLpRep_fixed q μ y))

theorem spin_cover_action (g : BKSpinGroup) (v : SpinLp 1 μ) :
    (spin_cover_operator q μ).choose ((spinRegular 1 μ).operator g v) =
      (spinRegular q μ).operator g ((spin_cover_operator q μ).choose v) := by
  let _ := spin_right_invariant μ
  let _ : BorelSpace BKSpinGroup := ⟨rfl⟩
  apply spin_rep_ext
  have he (m : ℕ) (u : SpinLp m μ) :
      spinLpRep m μ ((spinRegular m μ).operator g u) =ᵐ[μ] fun x => spinLpRep m μ u (x*g) := by
    unfold spinRegular
    rw [(spin_regular_action m μ).choose_spec]
    exact spinLpRep_right m μ g u
  rw [(spin_cover_operator q μ).choose_spec,(spin_cover_operator q μ).choose_spec]
  refine (spin_cover_lift q μ _).trans ((he 1 v).trans ?_)
  refine Filter.EventuallyEq.trans ?_ (he q _).symm
  exact (measurePreserving_mul_right μ g).quasiMeasurePreserving.ae_eq_comp
    (spin_cover_lift q μ v).symm

theorem spin_cover_ground (φ : BKH3Coordinates → ℝ)
    (v : SpinLp 1 μ) (hv : v ∈ spinGroundLifts 1 μ φ) :
    spinGroundLifts q μ φ = {(spin_cover_operator q μ).choose v} := by
  rw [(spin_cover_operator q μ).choose_spec]
  have he : spinLpRep q μ ((spin_cover_mem q μ v).toLp _) =ᵐ[μ]
      (fun g => (φ (spinFoot g) : ℂ)) := (spin_cover_lift q μ v).trans hv
  ext u
  constructor
  · intro hu
    exact spin_rep_ext q μ (Filter.EventuallyEq.trans hu he.symm)
  · rintro rfl
    exact he

end Kontorovich.ApollonianLocalGlobal
