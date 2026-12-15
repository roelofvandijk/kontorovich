module

public import Kontorovich.ApollonianLocalGlobal.RayleighSpectral
import Mathlib.Topology.Sequences

/-! Orthogonality correction in the smooth form core. The form norm makes
both the mass map and the square-root energy map continuous. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped InnerProductSpace Topology
open Filter

/-- Subtracting a multiple of one core vector enforces the continuous
orthogonality condition while keeping convergence in the form norm. -/
theorem bk_rayleigh_orthogonal_core_sequence {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (C : Submodule ℂ E) (hC : Dense (C : Set E)) (p : E →L[ℂ] ℂ)
    (u : E) (hu : p u = 0) :
    ∃ v : ℕ → E, (∀ n, v n ∈ C ∧ p (v n) = 0) ∧ Tendsto v atTop (𝓝 u) := by
  obtain ⟨w, hwC, hw⟩ := mem_closure_iff_seq_limit.mp (hC u)
  by_cases hex : ∃ ψ ∈ C, p ψ ≠ 0
  · obtain ⟨ψ, hψC, hψ⟩ := hex
    let c (n : ℕ) := p (w n) / p ψ
    let v (n : ℕ) := w n - c n • ψ
    have hc : Tendsto c atTop (𝓝 0) := by
      simpa only [c, Function.comp_apply, hu, zero_div] using
        ((p.continuous.continuousAt.tendsto.comp hw).div_const (p ψ))
    have hv : Tendsto v atTop (𝓝 u) := by
      simpa only [v, zero_smul, sub_zero] using hw.sub (hc.smul tendsto_const_nhds)
    refine ⟨v, fun n => ⟨C.sub_mem (hwC n) (C.smul_mem (c n) hψC), ?_⟩, hv⟩
    change p (w n - c n • ψ) = 0
    rw [map_sub, map_smul, smul_eq_mul, show c n * p ψ = p (w n) from div_mul_cancel₀ _ hψ,
      sub_self]
  · exact ⟨w, fun n => ⟨hwC n, not_ne_iff.mp (fun h => hex ⟨w n, hwC n, h⟩)⟩, hw⟩

/-- Correcting the approximating sequence preserves the two limits used in
`bk_rayleigh_of_spectral_core`. -/
theorem bk_rayleigh_form_core_mass_energy {E H J : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup J] [NormedSpace ℂ J]
    (C : Submodule ℂ E) (hC : Dense (C : Set E))
    (mass : E →L[ℂ] H) (gradient : E →L[ℂ] J) (ground : H) (u : E)
    (hu : ⟪ground, mass u⟫_ℂ = 0) :
    ∃ v : ℕ → E, (∀ n, v n ∈ C ∧ ⟪ground, mass (v n)⟫_ℂ = 0) ∧
      Tendsto (fun n => ‖mass (v n)‖^2) atTop (𝓝 (‖mass u‖^2)) ∧
      Tendsto (fun n => ‖gradient (v n)‖^2) atTop (𝓝 (‖gradient u‖^2)) := by
  let p := (innerSL ℂ ground).comp mass
  obtain ⟨v, hv, hlim⟩ := bk_rayleigh_orthogonal_core_sequence C hC p u hu
  have hm : Continuous fun x => ‖mass x‖^2 := mass.continuous.norm.pow 2
  have he : Continuous fun x => ‖gradient x‖^2 := gradient.continuous.norm.pow 2
  exact ⟨v, hv, hm.continuousAt.tendsto.comp hlim, he.continuousAt.tendsto.comp hlim⟩

end Kontorovich.ApollonianLocalGlobal
