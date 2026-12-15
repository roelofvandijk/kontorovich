module

public import Kontorovich.ApollonianLocalGlobal.H3ConeGeometry

/-! A coordinate permutation sends a small pair in the simple chamber outside the north box. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

theorem h3_perm_tail (g : BisectorSL2) (σ : Equiv.Perm (Fin 4))
    (hg : ∀ x : RealQuad, bisectorHyperbolicAction g (encodeSpin x) = encodeSpin (x ∘ σ))
    {z : BKH3Coordinates} (hz : z ∈ h3SimpleChamber)
    (hsmall : decodeSpin (h3Chart z) (σ 2) + decodeSpin (h3Chart z) (σ 3) <
      realHeight (decodeSpin (h3Chart z)) / 100) :
    bkH3Act g z ∈ h3SimpleChamber ∧
      ¬ ((bkH3Act g z).2 ≤ 1 ∧ |(bkH3Act g z).1.im| ≤ 3) := by
  let x := decodeSpin (h3Chart z)
  have he : decodeSpin (h3Chart (bkH3Act g z)) = x ∘ σ := by
    have hencode : encodeSpin x = h3Chart z :=
      encodeSpin_decodeSpin _ (h3Chart_point hz.1).1
    rw [h3Chart_action g hz.1, ← hencode, hg, decodeSpin_encodeSpin]
  have hh : realHeight (x ∘ σ) = realHeight x := by
    exact (by
  simpa [realHeight, Fin.sum_univ_four, Function.comp_apply] using Equiv.sum_comp σ x)
  have hp : bkH3Act g z ∈ h3SimpleChamber := by
    refine ⟨bkH3Act_mem g hz.1, ?_⟩
    intro i
    rw [he, realFace, hh]
    exact hz.2 (σ i)
  refine ⟨hp, ?_⟩
  intro hbox
  have hb := h3_simple_chamber_box_height_le hp hbox.2 hbox.1
  rw [he, hh] at hb
  exact (not_le_of_gt hsmall) hb

end Kontorovich.ApollonianLocalGlobal
