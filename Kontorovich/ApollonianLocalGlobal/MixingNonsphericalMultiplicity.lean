module

public import Kontorovich.ApollonianLocalGlobal.MixingNonsphericalAdmissible
public import Kontorovich.ApollonianLocalGlobal.MixingNonsphericalCopies

/-! Admissibility of irreducible unitary actions of SL₂(ℂ) at every compact type. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open TauCeti

private theorem bkCompactIntertwiner_injective {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] (ρ : BKUnitaryAction V) (n : ℕ)
    (I : EuclideanSpace ℂ (Fin (n + 1)) →L[ℂ] V) (hI0 : I ≠ 0)
    (hI : ∀ (k : bkRayleighCompactSubgroup) x,
      I (SU2.symPowerModel n (bkCompactSU2Equiv k) x) = ρ.operator k.val (I x)) :
    Function.Injective I := by
  let W : Subrepresentation (SU2.symPowerModel n).toRepresentation :=
    { toSubmodule := I.ker
      apply_mem_toSubmodule := by
        intro g x hx
        obtain ⟨k, rfl⟩ := bkCompactSU2Equiv.surjective g
        change I x = 0 at hx
        change I (SU2.symPowerModel n (bkCompactSU2Equiv k) x) = 0
        rw [hI, hx, map_zero] }
  have := SU2.isIrreducible_symPowerModel n
  rcases eq_bot_or_eq_top W with hbot | htop
  · have hh := congrArg Subrepresentation.toSubmodule hbot
    exact LinearMap.ker_eq_bot.mp hh
  · have hh := congrArg Subrepresentation.toSubmodule htop
    exfalso
    apply hI0
    ext x
    change x ∈ W.toSubmodule
    rw [hh]
    exact Submodule.mem_top

/-- Harish-Chandra admissibility for this strong Gelfand pair. -/
theorem bkIrreducible_ktype_finite {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : BKUnitaryAction V) (hirr : BKTopologicallyIrreducible ρ) (n : ℕ) :
    Module.Finite ℂ (bkKTypeProj ρ n).range := by
  by_cases hn : bkKTypeProj ρ n = 0
  · rw [hn]
    change Module.Finite ℂ (LinearMap.range (0 : V →ₗ[ℂ] V))
    rw [LinearMap.range_zero]
    infer_instance
  · refine bkKTypeRange_finite_of_intertwiners ρ hirr n hn
      (fun k => SU2.symPowerModel n (bkCompactSU2Equiv k)) ?_
    intro W hW hKW v hv hproj
    obtain ⟨I, hI0, hIW, hIK⟩ := bk_exists_ktype_intertwiner_in ρ n W hW hKW v hv hproj
    exact ⟨I, hI0, bkCompactIntertwiner_injective ρ n I hI0 hIK, hIW, hIK⟩

end Kontorovich.ApollonianLocalGlobal
