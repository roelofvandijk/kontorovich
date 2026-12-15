module
public import Kontorovich.ApollonianLocalGlobal.DualCRT

/-! BK Lemma 5.9, (5.33). Use the integral dual values at (m,−n)
before reducing the frequencies. The equal shift cancels in the difference. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

private theorem framePhase_dual (s : Seed) (w : List (Fin 4)) (σ : Equiv.Perm (Fin 4))
    (q : ℕ) (n m : ℤ) :
    let v := frame s w σ
    (framePhase q v n m).dual = ((form v).eval m (-n) : ZMod q) := by
  intro v
  obtain ⟨B,hB,_⟩ := frame_form_primitive s w σ
  change (form v).b = 2*B at hB
  have hb : (form v).b / 2 = B := by omega
  simp only [PhaseData.dual, framePhase, TauCeti.BinaryQuadraticForm.eval_def]
  rw [hb, hB]
  push_cast
  ring

private theorem frame_equal_bend_correlation :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : Seed) (w w' : List (Fin 4))
      (σ σ' : Equiv.Perm (Fin 4)) (q c : ℕ) [NeZero q] [NeZero c] (h : q ∣ c)
      (u : (ZMod q)ˣ) (n m n' m' : ℤ),
      let v := frame s w σ
      let v' := frame s w' σ'
      let D := (form v').eval m' (-n') - (form v).eval m (-n)
      v 0 = v' 0 → D ≠ 0 →
      ‖pairedAt h (framePhase q v n m) (framePhase q v' n' m') u 0‖ ≤
        C * ((c:ℝ)/q)^5 * (Int.gcd (q:ℤ) (v 0 ^ 2) : ℝ) /
          (c:ℝ)^(9/8:ℝ) * (D.natAbs:ℝ)^(1/2:ℝ) := by
  obtain ⟨C,hC,H⟩ := norm_pairedAt_dual_composite_le
  refine ⟨C,hC, ?_⟩
  intro s w w' σ σ' q c _ _ h u n m n' m' v v' D ha hD
  obtain ⟨hf,df⟩ := framePhase_data s w σ q n m
  obtain ⟨hg,dg⟩ := framePhase_data s w' σ' q n' m'
  refine H h _ _ u (v 0) D hf hg df (dg.trans (congrArg (fun x : ℤ => x^2) ha.symm)) ?_ hD
  unfold D v v'
  rw [framePhase_dual, framePhase_dual, Int.cast_sub]

end Kontorovich.ApollonianLocalGlobal
