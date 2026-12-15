module

public import Kontorovich.ApollonianLocalGlobal.MixingRepCHH
import all Kontorovich.ApollonianLocalGlobal.MixingRepCHH
public import Kontorovich.ApollonianLocalGlobal.MixingIrreducible
import TauCeti.Analysis.VonNeumannAlgebra.Density
import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky
import TauCeti.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Compact conjugation averages for the strong Gelfand-pair argument. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory
open scoped ENNReal InnerProductSpace Matrix

local instance : BorelSpace BKSpinGroup := ⟨rfl⟩
local instance : SecondCountableTopology BKSpinGroup := by
  let _ : SecondCountableTopology BisectorMatrix :=
    inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℂ))
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val (n := Fin 2) (R := ℂ)).isEmbedding.secondCountableTopology
local instance : SecondCountableTopology bkRayleighCompactSubgroup :=
  Topology.IsInducing.subtypeVal.secondCountableTopology
local instance : BorelSpace bkRayleighCompactSubgroup := Subtype.borelSpace _
local instance : CompactSpace bkRayleighCompactSubgroup :=
  isCompact_iff_compactSpace.mp bk_rayleigh_compact_subgroup

local instance (priority := low) mixingAdmissibleRealNormedSpace {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

private def bkCompactTranspose : bkRayleighCompactSubgroup ≃ₜ bkRayleighCompactSubgroup where
  toFun k := ⟨bkTranspose k.val, bkTranspose_mem_compact k.property⟩
  invFun k := ⟨bkTranspose k.val, bkTranspose_mem_compact k.property⟩
  left_inv k := by ext i j; simp [bkTranspose]
  right_inv k := by ext i j; simp [bkTranspose]
  continuous_toFun := by
    refine Continuous.subtype_mk ((Matrix.SpecialLinearGroup.isClosedEmbedding_val
      (n := Fin 2) (R := ℂ)).isEmbedding.continuous_iff.mpr ?_) _
    exact continuous_matrix fun i j => (continuous_apply_apply j i).comp
      ((Matrix.SpecialLinearGroup.isClosedEmbedding_val
        (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val)
  continuous_invFun := by
    refine Continuous.subtype_mk ((Matrix.SpecialLinearGroup.isClosedEmbedding_val
      (n := Fin 2) (R := ℂ)).isEmbedding.continuous_iff.mpr ?_) _
    exact continuous_matrix fun i j => (continuous_apply_apply j i).comp
      ((Matrix.SpecialLinearGroup.isClosedEmbedding_val
        (n := Fin 2) (R := ℂ)).continuous.comp continuous_subtype_val)

private theorem bkCompactTranspose_mul (k l : bkRayleighCompactSubgroup) :
    bkCompactTranspose (k * l) = bkCompactTranspose l * bkCompactTranspose k :=
  Subtype.ext (bkTranspose_mul k.val l.val)

private theorem bkCompactTranspose_mp :
    MeasurePreserving bkCompactTranspose bkCHHKHaar bkCHHKHaar := by
  let μ := Measure.map bkCompactTranspose bkCHHKHaar
  have hm := bkCompactTranspose.continuous.measurable
  let : IsProbabilityMeasure μ := ⟨by simp [μ, Measure.map_apply hm MeasurableSet.univ]⟩
  let : μ.IsMulLeftInvariant := ⟨fun k => by
    obtain ⟨l, rfl⟩ := bkCompactTranspose.surjective k
    dsimp only [μ]; rw [Measure.map_map (measurable_const_mul _) hm]
    have hcomp : ((bkCompactTranspose l * ·) ∘ bkCompactTranspose) =
        (bkCompactTranspose ∘ (· * l)) := by
      funext a
      exact (bkCompactTranspose_mul a l).symm
    rw [hcomp, ← Measure.map_map hm (measurable_mul_const l), map_mul_right_eq_self]⟩
  let c := μ.haarScalarFactor bkCHHKHaar
  have hc : μ = c • bkCHHKHaar := Measure.isMulLeftInvariant_eq_smul μ bkCHHKHaar
  have hc' := congrArg (fun η : Measure bkRayleighCompactSubgroup => η Set.univ) hc
  simp only [measure_univ, smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hc'
  have hc1 : c = 1 := ENNReal.coe_inj.mp hc'.symm
  exact ⟨hm, by simpa [hc1] using hc⟩

private theorem bkConjugate_integrable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (ρ : BKUnitaryAction V) (g : BKSpinGroup) (v : V) :
    Integrable (fun k : bkRayleighCompactSubgroup => ρ.operator (k.val * g * k.val⁻¹) v)
      bkCHHKHaar :=
  ((ρ.strong_continuous v).comp ((continuous_subtype_val.mul continuous_const).mul
    continuous_subtype_val.inv)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Average the operator at one group element over compact conjugation. -/
def bkConjugateAverage {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (g : BKSpinGroup) : V →L[ℂ] V :=
  LinearMap.mkContinuous
    { toFun := fun v => ∫ k : bkRayleighCompactSubgroup,
        ρ.operator (k.val * g * k.val⁻¹) v ∂bkCHHKHaar
      map_add' := fun v w => by
        simp only [map_add, integral_add (bkConjugate_integrable ρ g v) (bkConjugate_integrable ρ g w)]
      map_smul' := fun a v => by
        simp only [map_smul, integral_smul, RingHom.id_apply] }
    1 fun v => by
      rw [one_mul]
      simpa [Measure.real] using
        (norm_integral_le_of_norm_le_const (C := ‖v‖) (μ := bkCHHKHaar)
          (Filter.Eventually.of_forall fun k : bkRayleighCompactSubgroup =>
            (ρ.operator (k.val * g * k.val⁻¹)).norm_map v |>.le))

theorem bkConjugateAverage_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (g : BKSpinGroup) (v : V) :
    bkConjugateAverage ρ g v =
      ∫ k : bkRayleighCompactSubgroup, ρ.operator (k.val * g * k.val⁻¹) v ∂bkCHHKHaar := by
  rfl

theorem bkConjugateAverage_isKCentral {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) : IsKCentral (bkConjugateAverage ρ) := by
  intro l g
  ext v
  simp only [bkConjugateAverage_apply]
  rw [← integral_mul_right_eq_self (μ := bkCHHKHaar)
    (fun k : bkRayleighCompactSubgroup => ρ.operator (k.val * g * k.val⁻¹) v) l]
  congr 1
  funext k
  congr 2
  simp [mul_assoc, mul_inv_rev]

theorem bkConjugateAverage_mul_apply {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (g h : BKSpinGroup) (v : V) :
    bkConjugateAverage ρ g (bkConjugateAverage ρ h v) =
      ∫ l : bkRayleighCompactSubgroup, bkConjugateAverage ρ (g * l.val * h * l.val⁻¹) v
        ∂bkCHHKHaar := by
  let K := bkRayleighCompactSubgroup
  let F : K × K → V := fun p =>
    ρ.operator (p.1.val * (g * p.2.val * h * p.2.val⁻¹) * p.1.val⁻¹) v
  have hc1 : Continuous (fun p : K × K => p.1.val) := continuous_subtype_val.comp continuous_fst
  have hc2 : Continuous (fun p : K × K => p.2.val) := continuous_subtype_val.comp continuous_snd
  have hF : Integrable F (bkCHHKHaar.prod bkCHHKHaar) :=
    ((ρ.strong_continuous v).comp ((hc1.mul (((continuous_const.mul hc2).mul
      continuous_const).mul hc2.inv)).mul hc1.inv)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hinner (k : K) :
      ρ.operator (k.val * g * k.val⁻¹) (bkConjugateAverage ρ h v) =
        ∫ l : K, F (k, l) ∂bkCHHKHaar := by
    let T := (ρ.operator (k.val * g * k.val⁻¹)).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    rw [bkConjugateAverage_apply]
    change T (∫ l : K, ρ.operator (l.val * h * l.val⁻¹) v ∂bkCHHKHaar) = _
    rw [← T.integral_comp_comm (bkConjugate_integrable ρ h v)]
    rw [← integral_mul_left_eq_self (μ := bkCHHKHaar)
      (fun l : K => T (ρ.operator (l.val * h * l.val⁻¹) v)) k]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun l => ?_
    change ρ.operator (k.val * g * k.val⁻¹)
        (ρ.operator ((k.val * l.val) * h * (k.val * l.val)⁻¹) v) = F (k, l)
    rw [← ρ.map_mul]
    congr 2
    dsimp [F]
    group
  calc
    bkConjugateAverage ρ g (bkConjugateAverage ρ h v) =
        (∫ k : K, ∫ l : K, F (k, l) ∂bkCHHKHaar ∂bkCHHKHaar) := by
      rw [bkConjugateAverage_apply]
      exact integral_congr_ae (Filter.Eventually.of_forall hinner)
    _ = (∫ l : K, ∫ k : K, F (k, l) ∂bkCHHKHaar ∂bkCHHKHaar) := integral_integral_swap hF
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun l =>
      (bkConjugateAverage_apply ρ (g * l.val * h * l.val⁻¹) v).symm)

theorem bkConjugateAverage_comm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] (ρ : BKUnitaryAction V) (g h : BKSpinGroup) :
    Commute (bkConjugateAverage ρ g) (bkConjugateAverage ρ h) := by
  have hC := bkConjugateAverage_isKCentral ρ
  have ht := hC.transpose_eq
  change bkConjugateAverage ρ g * bkConjugateAverage ρ h =
    bkConjugateAverage ρ h * bkConjugateAverage ρ g
  ext v
  change bkConjugateAverage ρ g (bkConjugateAverage ρ h v) =
    bkConjugateAverage ρ h (bkConjugateAverage ρ g v)
  conv_rhs => rw [← ht h, ← ht g]
  rw [bkConjugateAverage_mul_apply, bkConjugateAverage_mul_apply]
  conv_rhs => rw [← bkCompactTranspose_mp.integral_comp bkCompactTranspose.measurableEmbedding]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  have hi : bkTranspose k.val⁻¹ = (bkTranspose k.val)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← bkTranspose_mul, mul_inv_cancel]
    ext i j
    simp [bkTranspose]
  let l := bkCompactTranspose k
  have hrot : bkTranspose (g * k.val * h * k.val⁻¹) =
      l.val⁻¹ * (bkTranspose h * l.val * bkTranspose g * l.val⁻¹) * (l.val⁻¹)⁻¹ := by
    rw [bkTranspose_mul, bkTranspose_mul, bkTranspose_mul, hi]
    change _ = (bkTranspose k.val)⁻¹ *
      (bkTranspose h * bkTranspose k.val * bkTranspose g * (bkTranspose k.val)⁻¹) *
        ((bkTranspose k.val)⁻¹)⁻¹
    group
  change bkConjugateAverage ρ (g * k.val * h * k.val⁻¹) v =
    bkConjugateAverage ρ (bkTranspose h * l.val * bkTranspose g * l.val⁻¹) v
  rw [← ht (g * k.val * h * k.val⁻¹), hrot]
  exact congrArg (fun T : V →L[ℂ] V => T v)
    (hC l⁻¹ (bkTranspose h * l.val * bkTranspose g * l.val⁻¹))

section Irreducible

open ContinuousLinearMap Complex
open scoped ComplexStarModule

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

def bkActionCLM (ρ : BKUnitaryAction V) (x : BKSpinGroup) : V →L[ℂ] V :=
  (ρ.operator x).toContinuousLinearEquiv.toContinuousLinearMap

omit [CompleteSpace V] in
private theorem bkActionCLM_apply (ρ : BKUnitaryAction V) (x : BKSpinGroup) (v : V) :
    bkActionCLM ρ x v = ρ.operator x v := by rfl

private theorem bkActionCLM_star (ρ : BKUnitaryAction V) (x : BKSpinGroup) :
    star (bkActionCLM ρ x) = bkActionCLM ρ x⁻¹ := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  rw [bkActionCLM_apply, bkActionCLM_apply, bkUnitaryAction_inner_inv, inv_inv]

private theorem bkActionCentralizer_mem (ρ : BKUnitaryAction V) (T : V →L[ℂ] V) :
    T ∈ StarSubalgebra.centralizer ℂ (Set.range (bkActionCLM ρ)) ↔
      ∀ g, Commute (bkActionCLM ρ g) T := by
  rw [StarSubalgebra.mem_centralizer_iff]
  constructor
  · intro h g
    exact (h _ ⟨g, rfl⟩).1
  · intro h g hg
    obtain ⟨x, rfl⟩ := hg
    exact ⟨h x, bkActionCLM_star ρ x ▸ h x⁻¹⟩

private theorem bkIrreducible_selfAdjoint_scalar (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) (A : V →L[ℂ] V) (hA : IsSelfAdjoint A)
    (hC : ∀ g, Commute (bkActionCLM ρ g) A) :
    ∃ c : ℝ, A = algebraMap ℝ (V →L[ℂ] V) c := by
  let : Nontrivial V := hirr.1
  let : Nontrivial (V →L[ℂ] V) := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    exact ⟨⟨1, 0, fun h => hv (by simpa using congrArg (fun T : V →L[ℂ] V => T v) h)⟩⟩
  have hn : (spectrum ℝ A).Nonempty := ContinuousFunctionalCalculus.spectrum_nonempty A hA
  suffices hh : ∀ a ∈ spectrum ℝ A, ∀ b ∈ spectrum ℝ A, ¬ a < b by
    obtain ⟨c, hc⟩ := hn
    refine ⟨c, ?_⟩
    calc
      A = cfc (fun x : ℝ => x) A := (cfc_id' ℝ A hA).symm
      _ = cfc (fun _ : ℝ => c) A := cfc_congr fun x hx =>
        le_antisymm (le_of_not_gt (hh c hc x hx)) (le_of_not_gt (hh x hx c hc))
      _ = algebraMap ℝ _ c := cfc_const c A hA
  intro a ha b hb hab
  let c := (a + b) / 2
  have hac : a < c := by dsimp [c]; linarith
  have hcb : c < b := by dsimp [c]; linarith
  let f : ℝ → ℝ := fun x => max (x - c) 0
  let q : ℝ → ℝ := fun x => max (c - x) 0
  have hf : Continuous f := by fun_prop
  have hq : Continuous q := by fun_prop
  have hqf : (fun x => q x * f x) = (0 : ℝ → ℝ) := by
    funext x
    rcases le_total x c with h | h
    · simp [f, max_eq_right (sub_nonpos.mpr h)]
    · simp [q, max_eq_right (sub_nonpos.mpr h)]
  have hp0 : cfc q A * cfc f A = 0 := by
    rw [← cfc_mul q f A hq.continuousOn hf.continuousOn, hqf, cfc_zero]
  have hne (φ : ℝ → ℝ) (hφ : Continuous φ) (x : ℝ) (hx : x ∈ spectrum ℝ A)
      (hφx : φ x ≠ 0) : cfc φ A ≠ 0 := by
    intro hz
    have hs := cfc_map_spectrum φ A hA hφ.continuousOn
    have hmem : φ x ∈ spectrum ℝ (cfc φ A) := hs ▸ ⟨x, hx, rfl⟩
    rw [hz, spectrum.zero_eq, Set.mem_singleton_iff] at hmem
    exact hφx hmem
  have hf0 : cfc f A ≠ 0 := hne f hf b hb (by
    simp only [f, max_eq_left (sub_nonneg.mpr hcb.le)]
    exact (sub_pos.mpr hcb).ne')
  have hq0 : cfc q A ≠ 0 := hne q hq a ha (by
    simp only [q, max_eq_left (sub_nonneg.mpr hac.le)]
    exact (sub_pos.mpr hac).ne')
  let W := (cfc q A).ker
  have hW : ∀ g v, v ∈ W → ρ.operator g v ∈ W := by
    intro g v hv
    have hh := congrArg (fun T : V →L[ℂ] V => T v) ((hC g).symm.cfc_real q).symm.eq
    change cfc q A v = 0 at hv
    change cfc q A (bkActionCLM ρ g v) = 0
    change bkActionCLM ρ g (cfc q A v) = cfc q A (bkActionCLM ρ g v) at hh
    rw [← hh, hv, map_zero]
  rcases hirr.2 W (cfc q A).isClosed_ker hW with hbot | htop
  · apply hf0
    ext v
    have hv : cfc f A v ∈ W := by
      change cfc q A (cfc f A v) = 0
      simpa using congrArg (fun T : V →L[ℂ] V => T v) hp0
    rwa [hbot, Submodule.mem_bot] at hv
  · apply hq0
    ext v
    have hv : v ∈ W := htop ▸ Submodule.mem_top
    exact hv

/-- Bounded Schur lemma for strongly continuous unitary actions. -/
theorem bkIrreducible_boundedSchur (ρ : BKUnitaryAction V) (hirr : BKTopologicallyIrreducible ρ)
    (T : V →L[ℂ] V) (hT : ∀ g v, ρ.operator g (T v) = T (ρ.operator g v)) :
    ∃ c : ℂ, T = c • (1 : V →L[ℂ] V) := by
  let C := StarSubalgebra.centralizer ℂ (Set.range (bkActionCLM ρ))
  have hTC : T ∈ C := (bkActionCentralizer_mem ρ T).2 fun g =>
    ContinuousLinearMap.ext (hT g)
  have hTstar : star T ∈ C := C.star_mem' hTC
  have hre : (ℜ T : V →L[ℂ] V) ∈ C := by
    rw [realPart_apply_coe]
    exact Submodule.smul_of_tower_mem C.toSubalgebra.toSubmodule _ (C.add_mem hTC hTstar)
  have him : (ℑ T : V →L[ℂ] V) ∈ C := by
    rw [imaginaryPart_apply_coe]
    exact C.smul_mem (Submodule.smul_of_tower_mem C.toSubalgebra.toSubmodule _ (C.sub_mem hTC hTstar)) _
  obtain ⟨a, ha⟩ := bkIrreducible_selfAdjoint_scalar ρ hirr _ (ℜ T).2
    ((bkActionCentralizer_mem ρ _).1 hre)
  obtain ⟨b, hb⟩ := bkIrreducible_selfAdjoint_scalar ρ hirr _ (ℑ T).2
    ((bkActionCentralizer_mem ρ _).1 him)
  refine ⟨a + I * b, ?_⟩
  conv_lhs => rw [← realPart_add_I_smul_imaginaryPart T, ha, hb]
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul,
    ← Complex.coe_smul, smul_smul, ← add_smul]

end Irreducible

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

omit [CompleteSpace V] in
private theorem bkActionCLM_mul (ρ : BKUnitaryAction V) (x y : BKSpinGroup) :
    bkActionCLM ρ (x * y) = bkActionCLM ρ x * bkActionCLM ρ y := by
  ext v
  exact ρ.map_mul x y v

omit [CompleteSpace V] in
private theorem bkActionCLM_one (ρ : BKUnitaryAction V) :
    bkActionCLM ρ 1 = 1 := by
  ext v
  exact ρ.map_one v

private def bkActionSpan (ρ : BKUnitaryAction V) : StarSubalgebra ℂ (V →L[ℂ] V) where
  carrier := Submodule.span ℂ (Set.range (bkActionCLM ρ))
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  one_mem' := bkActionCLM_one ρ ▸ Submodule.subset_span (Set.mem_range_self 1)
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one, ← bkActionCLM_one ρ]
    exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_range_self 1))
  mul_mem' := by
    have H (g : BKSpinGroup) (y : V →L[ℂ] V)
        (hy : y ∈ Submodule.span ℂ (Set.range (bkActionCLM ρ))) :
        bkActionCLM ρ g * y ∈ Submodule.span ℂ (Set.range (bkActionCLM ρ)) := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨h, rfl⟩
        rw [← bkActionCLM_mul]
        exact Submodule.subset_span (Set.mem_range_self _)
      · simp
      · intro a b _ _ ha hb
        rw [mul_add]
        exact Submodule.add_mem _ ha hb
      · intro a b _ hb
        rw [mul_smul_comm]
        exact Submodule.smul_mem _ a hb
    intro x y hx hy
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      exact H g y hy
    · simp
    · intro a b _ _ ha hb
      rw [add_mul]
      exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ a hb
  star_mem' := by
    intro x hx
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨g, rfl⟩
      rw [bkActionCLM_star]
      exact Submodule.subset_span (Set.mem_range_self _)
    · simp
    · intro a b _ _ ha hb
      rw [star_add]
      exact Submodule.add_mem _ ha hb
    · intro a b _ hb
      rw [star_smul]
      exact Submodule.smul_mem _ (star a) hb

theorem bkIrreducible_span_approximates (ρ : BKUnitaryAction V) (hirr : BKTopologicallyIrreducible ρ)
    (T : V →L[ℂ] V) {ι : Type*} [Finite ι] (v : ι → V) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ Submodule.span ℂ (Set.range (bkActionCLM ρ)), ∀ i, ‖T (v i) - S (v i)‖ < ε := by
  have hmem : T ∈ (bkActionSpan ρ : Set (V →L[ℂ] V)).centralizer.centralizer := by
    rw [Set.mem_centralizer_iff]
    intro S hS
    have hSg : ∀ g v, ρ.operator g (S v) = S (ρ.operator g v) := by
      rw [Set.mem_centralizer_iff] at hS
      intro g v
      exact congrArg (fun T : V →L[ℂ] V => T v)
        (hS (bkActionCLM ρ g) (Submodule.subset_span (Set.mem_range_self g)))
    obtain ⟨c, rfl⟩ := bkIrreducible_boundedSchur ρ hirr S hSg
    rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  exact (bkActionSpan ρ).exists_forall_norm_sub_apply_lt_of_mem_centralizer_centralizer hmem v hε

omit [CompleteSpace V] in
private theorem bkActionCLM_norm_le (ρ : BKUnitaryAction V) (x : BKSpinGroup) :
    ‖bkActionCLM ρ x‖ ≤ 1 :=
  (bkActionCLM ρ x).opNorm_le_bound zero_le_one fun v => by
    rw [bkActionCLM_apply, (ρ.operator x).norm_map, one_mul]

private theorem bkCompactConjugateOp_continuous (ρ : BKUnitaryAction V) (T : V →L[ℂ] V)
    (v : V) :
    Continuous (fun k : bkRayleighCompactSubgroup => ρ.operator k.val (T (ρ.operator k.val⁻¹ v))) := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  have hi : Continuous (fun k : bkRayleighCompactSubgroup => T (ρ.operator k.val⁻¹ v)) :=
    T.continuous.comp ((ρ.strong_continuous v).comp continuous_subtype_val.inv)
  exact (by
  exact (by
  exact ContinuousLinearMap.tendsto_apply_of_eventually_norm_le
    (T := fun l : bkRayleighCompactSubgroup => bkActionCLM ρ l.val)
    (g := fun l : bkRayleighCompactSubgroup => T (ρ.operator l.val⁻¹ v))
    (l := nhds k) (C := 1)
    (Filter.Eventually.of_forall fun l => bkActionCLM_norm_le ρ l.val)
    (((ρ.strong_continuous (T (ρ.operator k.val⁻¹ v))).comp continuous_subtype_val).continuousAt)
    hi.continuousAt))

private theorem bkCompactConjugateOp_integrable (ρ : BKUnitaryAction V) (T : V →L[ℂ] V)
    (v : V) :
    Integrable (fun k : bkRayleighCompactSubgroup => ρ.operator k.val (T (ρ.operator k.val⁻¹ v)))
      bkCHHKHaar :=
  (bkCompactConjugateOp_continuous ρ T v).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

/-- Haar averaging sends an operator to its compact-conjugation average. -/
def bkAverageCompact (ρ : BKUnitaryAction V) : (V →L[ℂ] V) →ₗ[ℂ] (V →L[ℂ] V) where
  toFun T := LinearMap.mkContinuous
    { toFun := fun v => ∫ k : bkRayleighCompactSubgroup,
        ρ.operator k.val (T (ρ.operator k.val⁻¹ v)) ∂bkCHHKHaar
      map_add' := fun v w => by
        simp only [map_add, integral_add (bkCompactConjugateOp_integrable ρ T v)
          (bkCompactConjugateOp_integrable ρ T w)]
      map_smul' := fun c v => by simp only [map_smul, integral_smul, RingHom.id_apply] }
    ‖T‖ fun v => by
      have hn (k : bkRayleighCompactSubgroup) :
          ‖ρ.operator k.val (T (ρ.operator k.val⁻¹ v))‖ ≤ ‖T‖ * ‖v‖ := by
        rw [(ρ.operator k.val).norm_map]
        calc
          ‖T (ρ.operator k.val⁻¹ v)‖ ≤ ‖T‖ * ‖ρ.operator k.val⁻¹ v‖ := T.le_opNorm _
          _ = ‖T‖ * ‖v‖ := by rw [(ρ.operator k.val⁻¹).norm_map]
      simpa [Measure.real] using norm_integral_le_of_norm_le_const (C := ‖T‖ * ‖v‖)
        (μ := bkCHHKHaar) (Filter.Eventually.of_forall hn)
  map_add' T S := by
    ext v
    change (∫ k : bkRayleighCompactSubgroup, ρ.operator k.val ((T + S) (ρ.operator k.val⁻¹ v))
      ∂bkCHHKHaar) = _
    simp only [add_apply, map_add]
    exact integral_add (bkCompactConjugateOp_integrable ρ T v)
      (bkCompactConjugateOp_integrable ρ S v)
  map_smul' c T := by
    ext v
    change (∫ k : bkRayleighCompactSubgroup, ρ.operator k.val ((c • T) (ρ.operator k.val⁻¹ v))
      ∂bkCHHKHaar) = _
    simp only [smul_apply, map_smul, integral_smul, RingHom.id_apply]
    rfl

theorem bkAverageCompact_apply (ρ : BKUnitaryAction V) (T : V →L[ℂ] V) (v : V) :
    bkAverageCompact ρ T v = ∫ k : bkRayleighCompactSubgroup,
      ρ.operator k.val (T (ρ.operator k.val⁻¹ v)) ∂bkCHHKHaar := by rfl

theorem bkAverageCompact_action (ρ : BKUnitaryAction V) (g : BKSpinGroup) :
    bkAverageCompact ρ (bkActionCLM ρ g) = bkConjugateAverage ρ g := by
  ext v
  rw [bkAverageCompact_apply, bkConjugateAverage_apply]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  simp only [bkActionCLM_apply, ← ρ.map_mul, mul_assoc]

theorem bkAverageCompact_fixed (ρ : BKUnitaryAction V) (T : V →L[ℂ] V)
    (hT : ∀ k : bkRayleighCompactSubgroup, ∀ v, ρ.operator k.val (T v) = T (ρ.operator k.val v)) :
    bkAverageCompact ρ T = T := by
  ext v
  rw [bkAverageCompact_apply]
  simp only [hT, ← ρ.map_mul, mul_inv_cancel, ρ.map_one, integral_const, probReal_univ, one_smul]

private theorem bkAverageCompact_span_comm (ρ : BKUnitaryAction V)
    {T S : V →L[ℂ] V} (hT : T ∈ bkActionSpan ρ) (hS : S ∈ bkActionSpan ρ) :
    Commute (bkAverageCompact ρ T) (bkAverageCompact ρ S) := by
  change T ∈ Submodule.span ℂ (Set.range (bkActionCLM ρ)) at hT
  change S ∈ Submodule.span ℂ (Set.range (bkActionCLM ρ)) at hS
  have H (g : BKSpinGroup) :
      Commute (bkConjugateAverage ρ g) (bkAverageCompact ρ S) := by
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hS
    · rintro _ ⟨h, rfl⟩
      rw [bkAverageCompact_action]
      exact bkConjugateAverage_comm ρ g h
    · simp
    · intro a b _ _ ha hb
      rw [map_add]
      exact ha.add_right hb
    · intro a b _ hb
      rw [map_smul]
      exact hb.smul_right a
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hT
  · rintro _ ⟨g, rfl⟩
    rw [bkAverageCompact_action]
    exact H g
  · simp
  · intro a b _ _ ha hb
    rw [map_add]
    exact ha.add_left hb
  · intro a b _ hb
    rw [map_smul]
    exact hb.smul_left a

private theorem bkIrreducible_mem_doubleCentralizer (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) (T : V →L[ℂ] V) :
    T ∈ (bkActionSpan ρ : Set (V →L[ℂ] V)).centralizer.centralizer := by
  rw [Set.mem_centralizer_iff]
  intro S hS
  have hSg : ∀ g v, ρ.operator g (S v) = S (ρ.operator g v) := by
    rw [Set.mem_centralizer_iff] at hS
    intro g v
    exact congrArg (fun T : V →L[ℂ] V => T v)
      (hS (bkActionCLM ρ g) (Submodule.subset_span (Set.mem_range_self g)))
  obtain ⟨c, rfl⟩ := bkIrreducible_boundedSchur ρ hirr S hSg
  rw [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

private theorem bkIrreducible_span_unit_ball_approximates (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) (T : V →L[ℂ] V) (hT : ‖T‖ ≤ 1)
    {ι : Type*} [Finite ι] (v : ι → V) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ bkActionSpan ρ, ‖S‖ ≤ 1 ∧ ∀ i, ‖T (v i) - S (v i)‖ < ε := by
  let L := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) V V
  let U : Set (V →L[ℂ] V) := {S | S ∈ bkActionSpan ρ ∧ ‖S‖ ≤ 1}
  have hcl : L T ∈ closure (L '' U) := by
    rw [show closure (L '' U) = L '' {S | S ∈
        (bkActionSpan ρ : Set (V →L[ℂ] V)).centralizer.centralizer ∧ ‖S‖ ≤ 1} from
      (bkActionSpan ρ).closure_unitBall_eq_unitBall_double_centralizer]
    exact ⟨T, ⟨bkIrreducible_mem_doubleCentralizer ρ hirr T, hT⟩, rfl⟩
  let W : Set _ := ⋂ i, (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) V (v i)) ⁻¹'
    Metric.ball (T (v i)) ε
  have hW : IsOpen W := isOpen_iInter_of_finite fun i => Metric.isOpen_ball.preimage
    (PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) V (v i)).continuous
  have hTW : L T ∈ W := by
    apply Set.mem_iInter.mpr
    intro i
    change dist (T (v i)) (T (v i)) < ε
    simpa using hε
  obtain ⟨_, hSW, ⟨S, hSU, rfl⟩⟩ := mem_closure_iff.mp hcl W hW hTW
  refine ⟨S, hSU.1, hSU.2, fun i => ?_⟩
  have hi := Set.mem_iInter.mp hSW i
  change dist (S (v i)) (T (v i)) < ε at hi
  rwa [dist_comm, dist_eq_norm] at hi

private theorem bkIrreducible_span_uniform_unit_ball (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) (T : V →L[ℂ] V) (hT : ‖T‖ ≤ 1)
    {K : Set V} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ bkActionSpan ρ, ‖S‖ ≤ 1 ∧ ∀ v ∈ K, ‖T v - S v‖ ≤ ε := by
  obtain ⟨B, -, hB, hcover⟩ := hK.finite_cover_balls (show 0 < ε / 3 by positivity)
  have := hB.to_subtype
  obtain ⟨S, hS, hSn, hSB⟩ := bkIrreducible_span_unit_ball_approximates ρ hirr T hT
    (fun b : B => b.val) (show 0 < ε / 3 by positivity)
  refine ⟨S, hS, hSn, fun v hv => ?_⟩
  obtain ⟨b, hb, hvb⟩ := Set.mem_iUnion₂.mp (hcover hv)
  have hd : ‖v - b‖ < ε / 3 := by simpa [Metric.mem_ball, dist_eq_norm] using hvb
  have ht1 := (T.le_of_opNorm_le hT (v - b)).trans (by rw [one_mul])
  have hmid := (hSB ⟨b, hb⟩).le
  exact (by
  have hs : ‖S (v - b)‖ ≤ ‖v - b‖ := by simpa using S.le_of_opNorm_le hSn (v - b)
  have hm : ‖T b - S b‖ ≤ ε / 3 := hmid
  exact (by
  calc
    ‖T v - S v‖ = ‖T (v - b) + (T b - S b) - S (v - b)‖ := by
      simp only [map_sub]
      congr 1
      abel
    _ ≤ (‖T (v - b)‖ + ‖T b - S b‖) + ‖S (v - b)‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ε := by linarith))

private theorem bkCompactIntertwiner_average_approximates
    (ρ : BKUnitaryAction V) (hirr : BKTopologicallyIrreducible ρ)
    (T : V →L[ℂ] V) (hT : ∀ k : bkRayleighCompactSubgroup, ∀ v,
      ρ.operator k.val (T v) = T (ρ.operator k.val v))
    (hTn : ‖T‖ ≤ 1) (v w : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ S ∈ bkActionSpan ρ, ‖T v - bkAverageCompact ρ S v‖ ≤ ε ∧
      ‖T w - bkAverageCompact ρ S w‖ ≤ ε := by
  let K (u : V) := Set.range fun k : bkRayleighCompactSubgroup => ρ.operator k.val⁻¹ u
  have hc (u : V) : IsCompact (K u) := isCompact_range
    ((ρ.strong_continuous u).comp continuous_subtype_val.inv)
  obtain ⟨S, hS, _, hb⟩ :=
    bkIrreducible_span_uniform_unit_ball ρ hirr T hTn ((hc v).union (hc w)) hε
  have h (u : V) (hu : K u ⊆ K v ∪ K w) : ‖T u - bkAverageCompact ρ S u‖ ≤ ε := by
    conv_lhs => rw [← bkAverageCompact_fixed ρ T hT]
    rw [← sub_apply, ← map_sub, bkAverageCompact_apply]
    have hn (k : bkRayleighCompactSubgroup) :
        ‖ρ.operator k.val ((T - S) (ρ.operator k.val⁻¹ u))‖ ≤ ε := by
      rw [(ρ.operator k.val).norm_map, sub_apply]
      exact hb _ (hu (Set.mem_range_self k))
    simpa [Measure.real] using norm_integral_le_of_norm_le_const (C := ε)
      (μ := bkCHHKHaar) (Filter.Eventually.of_forall hn)
  exact ⟨S, hS, h v Set.subset_union_left, h w Set.subset_union_right⟩

omit [CompleteSpace V] in
private theorem bkCommute_of_approx_pair (T U : V →L[ℂ] V)
    (h : ∀ (v w : V) (ε : ℝ), 0 < ε → ∃ S : V →L[ℂ] V,
      Commute S U ∧ ‖T v - S v‖ ≤ ε ∧ ‖T w - S w‖ ≤ ε) : Commute T U := by
  change T * U = U * T
  ext v
  change T (U v) = U (T v)
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _)
  let δ := ε / (1 + ‖U‖)
  have hden : 0 < 1 + ‖U‖ := by positivity
  obtain ⟨S, hS, huv, hv⟩ := h (U v) v δ (div_pos hε hden)
  have heq : S (U v) = U (S v) := congrArg (fun T : V →L[ℂ] V => T v) hS.eq
  calc
    ‖T (U v) - U (T v)‖ = ‖(T (U v) - S (U v)) - U (T v - S v)‖ := by
      rw [map_sub, heq]
      congr 1
      abel
    _ ≤ ‖T (U v) - S (U v)‖ + ‖U (T v - S v)‖ := norm_sub_le _ _
    _ ≤ δ + ‖U‖ * δ :=
      add_le_add huv ((U.le_opNorm _).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)))
    _ = 0 + ε := by
      simp only [zero_add]
      rw [← one_add_mul]
      exact mul_div_cancel₀ _ hden.ne'

/-- The compact commutant of an irreducible SL₂(ℂ) unitary action is commutative. -/
theorem bkCompactIntertwiner_comm_of_norm_le_one (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) (T U : V →L[ℂ] V)
    (hT : ∀ k : bkRayleighCompactSubgroup, ∀ v, ρ.operator k.val (T v) = T (ρ.operator k.val v))
    (hU : ∀ k : bkRayleighCompactSubgroup, ∀ v, ρ.operator k.val (U v) = U (ρ.operator k.val v))
    (hTn : ‖T‖ ≤ 1) (hUn : ‖U‖ ≤ 1) : Commute T U := by
  have hU' (S : V →L[ℂ] V) (hS : S ∈ bkActionSpan ρ) : Commute (bkAverageCompact ρ S) U := by
    symm
    apply bkCommute_of_approx_pair
    intro v w ε hε
    obtain ⟨S', hS', hv, hw⟩ := bkCompactIntertwiner_average_approximates ρ hirr U hU hUn v w hε
    exact ⟨bkAverageCompact ρ S', bkAverageCompact_span_comm ρ hS' hS, hv, hw⟩
  apply bkCommute_of_approx_pair
  intro v w ε hε
  obtain ⟨S, hS, hv, hw⟩ := bkCompactIntertwiner_average_approximates ρ hirr T hT hTn v w hε
  exact ⟨bkAverageCompact ρ S, hU' S hS, hv, hw⟩

theorem bkCompactIntertwiner_comm (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) (T U : V →L[ℂ] V)
    (hT : ∀ k : bkRayleighCompactSubgroup, ∀ v, ρ.operator k.val (T v) = T (ρ.operator k.val v))
    (hU : ∀ k : bkRayleighCompactSubgroup, ∀ v, ρ.operator k.val (U v) = U (ρ.operator k.val v)) :
    Commute T U := by
  let a : ℂ := ((1 + ‖T‖ : ℝ)⁻¹ : ℝ)
  let b : ℂ := ((1 + ‖U‖ : ℝ)⁻¹ : ℝ)
  have han : 0 < 1 + ‖T‖ := by positivity
  have hbn : 0 < 1 + ‖U‖ := by positivity
  have ha0 : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (inv_pos.mpr han).ne'

  have hb0 : b ≠ 0 := by
    dsimp [b]
    exact_mod_cast (inv_pos.mpr hbn).ne'

  have ha : ‖a • T‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr han.le), ← div_eq_inv_mul]
    exact (div_le_one han).mpr (by linarith)
  have hb : ‖b • U‖ ≤ 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hbn.le), ← div_eq_inv_mul]
    exact (div_le_one hbn).mpr (by linarith)
  have h := (bkCompactIntertwiner_comm_of_norm_le_one ρ hirr (a • T) (b • U)
    (fun k v => by simp [hT])
    (fun k v => by simp [hU]) ha hb).eq
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm b a] at h
  exact smul_right_injective _ (mul_ne_zero ha0 hb0) h

omit [CompleteSpace V] in
theorem bkCompactSubspace_projection_intertwines (ρ : BKUnitaryAction V)
    (W : Submodule ℂ V) [W.HasOrthogonalProjection]
    (hW : ∀ k : bkRayleighCompactSubgroup, ∀ v ∈ W, ρ.operator k.val v ∈ W)
    (k : bkRayleighCompactSubgroup) (v : V) :
    ρ.operator k.val (W.starProjection v) = W.starProjection (ρ.operator k.val v) := by
  symm
  refine W.eq_starProjection_of_mem_of_inner_eq_zero (hW k _ (W.starProjection_apply_mem v)) ?_
  intro w hw
  rw [← map_sub, bkUnitaryAction_inner_inv]
  exact W.starProjection_inner_eq_zero v _ (hW k⁻¹ w hw)

/-- A finite-dimensional compact module cannot occur in two orthogonal copies. -/
theorem bkNoOrthogonalCompactCopies (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (τ : bkRayleighCompactSubgroup → E →L[ℂ] E)
    (I J : E →L[ℂ] V) (hI : Function.Injective I)
    (hIK : ∀ k x, I (τ k x) = ρ.operator k.val (I x))
    (hJK : ∀ k x, J (τ k x) = ρ.operator k.val (J x))
    (horth : ∀ x, J x ∈ I.rangeᗮ) : J = 0 := by
  let W := I.range
  let e : E ≃L[ℂ] W := (LinearEquiv.ofInjective I.toLinearMap hI).toContinuousLinearEquiv
  have he (x : E) : (e x : V) = I x := by rfl
  have hW : ∀ k : bkRayleighCompactSubgroup, ∀ v ∈ W, ρ.operator k.val v ∈ W := by
    intro k v hv
    obtain ⟨x, rfl⟩ := hv
    exact ⟨τ k x, hIK k x⟩
  let R : V →L[ℂ] V := J.comp (e.symm.toContinuousLinearMap.comp W.orthogonalProjectionOnto)
  have hR (k : bkRayleighCompactSubgroup) (v : V) :
      ρ.operator k.val (R v) = R (ρ.operator k.val v) := by
    change ρ.operator k.val (J (e.symm (W.orthogonalProjectionOnto v))) =
      J (e.symm (W.orthogonalProjectionOnto (ρ.operator k.val v)))
    rw [← hJK]
    congr 1
    apply e.injective
    rw [e.apply_symm_apply]
    apply Subtype.ext
    rw [he, hIK, ← he, e.apply_symm_apply]
    exact bkCompactSubspace_projection_intertwines ρ W hW k v
  have hc := (bkCompactIntertwiner_comm ρ hirr W.starProjection R
    (bkCompactSubspace_projection_intertwines ρ W hW) hR).eq
  ext x
  have hpx : W.orthogonalProjectionOnto (I x) = e x := by
    apply Subtype.ext
    change W.starProjection (I x) = I x
    exact W.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  have hRIx : R (I x) = J x := by
    change J (e.symm (W.orthogonalProjectionOnto (I x))) = J x
    rw [hpx, e.symm_apply_apply]
  have hx := congrArg (fun F : V →L[ℂ] V => F (I x)) hc
  change W.starProjection (R (I x)) = R (W.starProjection (I x)) at hx
  rw [hRIx, W.starProjection_eq_self_iff.mpr (show I x ∈ W from ⟨x, rfl⟩), hRIx,
    W.starProjection_apply_eq_zero_iff.mpr (horth x)] at hx
  exact hx.symm

theorem bkKTypeProj_compactIntertwiner_comm (ρ : BKUnitaryAction V) (n : ℕ)
    (T : V →L[ℂ] V)
    (hT : ∀ k : bkRayleighCompactSubgroup, ∀ v, ρ.operator k.val (T v) = T (ρ.operator k.val v))
    (v : V) : bkKTypeProj ρ n (T v) = T (bkKTypeProj ρ n v) := by
  let Tℝ := T.restrictScalars ℝ
  unfold bkKTypeProj
  change ((n : ℂ) + 1) • (∫ k : bkRayleighCompactSubgroup,
    (bkSU2Char n k : ℂ) • ρ.operator k.val (T v) ∂bkCHHKHaar) =
      T (((n : ℂ) + 1) • (∫ k : bkRayleighCompactSubgroup,
        (bkSU2Char n k : ℂ) • ρ.operator k.val v ∂bkCHHKHaar))
  rw [map_smul]
  congr 1
  change _ = Tℝ _
  rw [← Tℝ.integral_comp_comm (bkKTypeProj_integrable ρ n v)]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun k => ?_
  change (bkSU2Char n k : ℂ) • ρ.operator k.val (T v) =
    T ((bkSU2Char n k : ℂ) • ρ.operator k.val v)
  rw [hT, map_smul]

/-- An irreducible unitary action is admissible at every compact type for which
the nonzero isotypic projection supplies copies of the given finite module. -/
theorem bkKTypeRange_finite_of_intertwiners (ρ : BKUnitaryAction V)
    (hirr : BKTopologicallyIrreducible ρ) (n : ℕ) (hn : bkKTypeProj ρ n ≠ 0)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (τ : bkRayleighCompactSubgroup → E →L[ℂ] E)
    (hcopy : ∀ (W : Submodule ℂ V), IsClosed (W : Set V) →
      (∀ k : bkRayleighCompactSubgroup, ∀ v ∈ W, ρ.operator k.val v ∈ W) →
      ∀ v ∈ W, bkKTypeProj ρ n v ≠ 0 →
      ∃ I : E →L[ℂ] V, I ≠ 0 ∧ Function.Injective I ∧
        (∀ x, I x ∈ W) ∧ (∀ k x, I (τ k x) = ρ.operator k.val (I x))) :
    Module.Finite ℂ (bkKTypeProj ρ n).range := by
  obtain ⟨v, hv⟩ : ∃ v, bkKTypeProj ρ n v ≠ 0 := by
    by_contra! h
    exact hn (ContinuousLinearMap.ext h)
  obtain ⟨I, -, hI, -, hIK⟩ :=
    hcopy ⊤ isClosed_univ (fun _ _ _ => Submodule.mem_top) v Submodule.mem_top hv
  let W := I.range
  have hW : ∀ k : bkRayleighCompactSubgroup, ∀ v ∈ W, ρ.operator k.val v ∈ W := by
    intro k v hv
    obtain ⟨x, rfl⟩ := hv
    exact ⟨τ k x, hIK k x⟩
  have hWperp : ∀ k : bkRayleighCompactSubgroup, ∀ v ∈ Wᗮ, ρ.operator k.val v ∈ Wᗮ := by
    intro k v hv
    rw [Submodule.mem_orthogonal'] at hv ⊢
    intro w hw
    rw [bkUnitaryAction_inner_inv]
    exact hv _ (hW k⁻¹ w hw)
  have hle : (bkKTypeProj ρ n).range ≤ W := by
    intro w hw
    by_contra hnot
    let x := w - W.starProjection w
    have hx : x ∈ Wᗮ := W.sub_starProjection_mem_orthogonal w
    have hx0 : x ≠ 0 := by
      intro hz
      have hh : W.starProjection w = w := (sub_eq_zero.mp hz).symm
      exact hnot (W.starProjection_eq_self_iff.mp hh)
    have hPw : bkKTypeProj ρ n w = w := by
      obtain ⟨w₀, rfl⟩ := hw
      ((dsimp (config := { zeta := false, zetaDelta := false, unfoldPartialApp := true })); rw [bkKTypeProj_comp, ite_eq_left rfl])
    have hPx : bkKTypeProj ρ n x = x := by
      dsimp [x]
      rw [map_sub, bkKTypeProj_compactIntertwiner_comm ρ n W.starProjection
        (bkCompactSubspace_projection_intertwines ρ W hW), hPw]
    obtain ⟨J, hJ, -, hJorth, hJK⟩ :=
      hcopy Wᗮ (Submodule.isClosed_orthogonal W) hWperp x hx (hPx.symm ▸ hx0)
    exact hJ (bkNoOrthogonalCompactCopies ρ hirr τ I J hI hIK hJK hJorth)
  exact Submodule.finiteDimensional_of_le hle

end Kontorovich.ApollonianLocalGlobal
