module

public import Kontorovich.ApollonianLocalGlobal.PrimitiveForm
public import Kontorovich.ApollonianLocalGlobal.QuadraticSums

public section
namespace Kontorovich.ApollonianLocalGlobal

/-- BK (5.25)–(5.26) and §7. Both phases for a frame, at any
positive reduced denominator. The stored middle coefficient is twice B.
In the odd-divisor case the first variable is doubled. -/
private theorem norm_frame_complete_sq_le (s : Seed) (w : List (Fin 4))
    (σ : Equiv.Perm (Fin 4)) (q : ℕ) [NeZero q] (r n m : ZMod q) (hr : IsUnit r) :
    let f := form (frame s w σ)
    ‖complete q f.a (f.b / 2) f.c r n m‖ ^ 2 ≤ 2 / (q : ℝ) ∧
      ‖complete q (4 * f.a) (2 * (f.b / 2)) f.c r n m‖ ^ 2 ≤ 8 / (q : ℝ) := by
  obtain ⟨B, hB, hprim⟩ := frame_form_primitive s w σ
  dsimp only
  rw [show (form (frame s w σ)).b / 2 = B by omega]
  exact ⟨norm_complete_sq_le q _ B _ r n m hprim hr,
    norm_complete_scaled_sq_le q _ B _ r n m hprim hr⟩

end Kontorovich.ApollonianLocalGlobal
