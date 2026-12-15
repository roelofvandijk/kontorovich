module
public import Kontorovich.ApollonianLocalGlobal.SpinPeriodNorm

/-! Pairwise orthogonality of translates on distinct sheets in (5.5). -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped InnerProductSpace Classical Topology

variable {q m : ℕ} {μ : Measure BKSpinGroup} {P : SpinLp q μ} {Q : SpinLp 1 μ}

private theorem SpinSheetData.orthogonal (D : SpinSheetData q m μ P Q)
    (hd : ∀ i j, (D.shift i).val⁻¹*(D.shift j).val ∈ bkAppendixH3Subgroup q → i = j)
    (i j : Fin m) (hne : i ≠ j) : ⟪D.sheet i,D.sheet j⟫_ℂ = 0 := by
  rw [MeasureTheory.L2.inner_def]
  refine Eq.trans (integral_congr_ae (g := fun _ => (0:ℂ)) ?_) (by simp)
  filter_upwards [D.period i,D.period j] with g hi hj
  rw [hi,hj]
  by_cases hk : ∃ k : bkAppendixH3Subgroup q, D.ψ ((D.shift i).val*(k.val*g)) ≠ 0
  · obtain ⟨k,hk⟩ := hk
    have hz (l : bkAppendixH3Subgroup q) : D.ψ ((D.shift j).val*(l.val*g)) = 0 := by
      by_contra hl
      let f := Subgroup.inclusion (h3Level_le q)
      have he : D.shift i*f k = D.shift j*f l := D.injective g _ _
        (by simpa [f,mul_assoc] using hk) (by simpa [f,mul_assoc] using hl)
      have hh : (D.shift i).val*k.val = (D.shift j).val*l.val := congrArg Subtype.val he
      apply hne
      apply hd
      rw [eq_mul_inv_iff_mul_eq.mpr hh.symm,← mul_assoc,inv_mul_cancel_left]
      exact (bkAppendixH3Subgroup q).mul_mem k.property ((bkAppendixH3Subgroup q).inv_mem l.property)
    simp [spinPeriod,hz]
  push Not at hk
  simp [spinPeriod,hk]

theorem SpinSheetData.norm (D : SpinSheetData q m μ P Q)
    (hm : 0 < m)
    (hd : ∀ i j, (D.shift i).val⁻¹*(D.shift j).val ∈ bkAppendixH3Subgroup q → i = j)
    (hn : ∀ i, ‖D.sheet i‖ = ‖Q‖) : ‖P‖ = ‖Q‖ := by
  have he (i : Fin m) : ⟪D.sheet i,∑ j, D.sheet j⟫_ℂ = (‖Q‖:ℂ)^2 := by
    rw [inner_sum,Finset.sum_eq_single i,inner_self_eq_norm_sq_to_K,hn]
    · rfl
    · exact fun j _ h => D.orthogonal hd i j h.symm
    · simp
  have hs : ⟪∑ i, D.sheet i,∑ i, D.sheet i⟫_ℂ = (m:ℂ)*(‖Q‖:ℂ)^2 := by
    rw [sum_inner]
    simp [he]
  rw [inner_self_eq_norm_sq_to_K] at hs
  have hh : ‖∑ i, D.sheet i‖^2 = (m:ℝ)*‖Q‖^2 := by
    apply Complex.ofReal_injective
    push_cast
    exact hs
  rw [D.normalized,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity)]
  apply (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp
  rw [mul_pow,inv_pow,Real.sq_sqrt (by positivity),hh,inv_mul_cancel_left₀ (by positivity)]

private theorem spin_injective_patch_of_finite {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T1Space G] (H : Subgroup G) (f : G → ℝ)
    (hc : Continuous f) (T : ℝ) (ht : f 1 < T)
    (hf : {g : G | g ∈ H ∧ f g < T}.Finite) :
    ∃ U : Set G, IsOpen U ∧ 1 ∈ U ∧
      ∀ (g : G) (k l : H), k.val*g ∈ U → l.val*g ∈ U → k = l := by
  let F := {g : G | g ∈ H ∧ f g < T}
  let V := {g : G | f g < T} ∩ (F \ {1})ᶜ
  have hv : V ∈ 𝓝 (1 : G) := by
    refine Filter.inter_mem ((isOpen_lt hc continuous_const).mem_nhds ?_)
      ((hf.sdiff.isClosed.isOpen_compl).mem_nhds ?_)
    · exact ht
    · simp
  have he : Continuous (fun p : G × G => p.1*p.2⁻¹) := by fun_prop
  have hh : (fun p : G × G => p.1*p.2⁻¹) ⁻¹' V ∈
      𝓝 ((1,1) : G × G) :=
    he.continuousAt.preimage_mem_nhds (by simpa using hv)
  rw [nhds_prod_eq] at hh
  obtain ⟨A,hA,B,hB,h⟩ := Filter.mem_prod_iff.mp hh
  obtain ⟨U,hu,ho,h1⟩ := mem_nhds_iff.mp (Filter.inter_mem hA hB)
  refine ⟨U,ho,h1,?_⟩
  intro g k l hk hl
  have hm : k.val*l.val⁻¹ ∈ V := by
    have hh : k.val*g*(l.val*g)⁻¹ ∈ V := h (show (k.val*g,l.val*g) ∈ A ×ˢ B from
      ⟨(hu hk).1,(hu hl).2⟩)
    simpa [mul_assoc] using hh
  by_contra hn
  exact hm.2 ⟨⟨H.mul_mem k.property
    (H.inv_mem l.property),hm.1⟩,
    fun he => hn (Subtype.ext (mul_inv_eq_one.mp he))⟩

theorem spin_injective_patch :
    ∃ U : Set BKSpinGroup, IsOpen U ∧ 1 ∈ U ∧
      ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
        k.val*g ∈ U → l.val*g ∈ U → k = l := by
  let T := bisectorFrobeniusSq (1 : BKSpinGroup) + 1
  exact spin_injective_patch_of_finite (bkAppendixH3Subgroup 1) bisectorFrobeniusSq
    continuous_bisectorFrobeniusSq T (lt_add_of_pos_right _ zero_lt_one) (spin_height_finite 1 T)

theorem spin_periodized_pair_norm [μ.IsHaarMeasure] (ψ : BKSpinGroup → ℂ)
    (hm : Measurable ψ) (hl : MemLp ψ 2 μ)
    (hu : ∀ (g : BKSpinGroup) (k l : bkAppendixH3Subgroup 1),
      ψ (k.val*g) ≠ 0 → ψ (l.val*g) ≠ 0 → k = l)
    (hm' : 0 < m) (a : Fin m → bkAppendixH3Subgroup 1)
    (hd : ∀ i j, (a i).val⁻¹*(a j).val ∈ bkAppendixH3Subgroup q → i = j) :
    ∃ (X : SpinLp q μ) (Y : SpinLp 1 μ) (D : SpinSheetData q m μ X Y),
      D.ψ = ψ ∧ D.shift = a ∧ ‖X‖ = ‖hl.toLp ψ‖ ∧ ‖Y‖ = ‖hl.toLp ψ‖ := by
  obtain ⟨X,Y,D,hψ,ha,hY,hX⟩ := spinPeriod_construct q μ ψ hm hl hu m a
  refine ⟨X,Y,D,hψ,ha,?_,hY⟩
  refine (D.norm hm' ?_ (fun i => (hX i).trans hY.symm)).trans hY
  rwa [ha]

end Kontorovich.ApollonianLocalGlobal
