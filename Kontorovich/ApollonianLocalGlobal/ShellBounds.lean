module

public import Kontorovich.ApollonianLocalGlobal.RealMass
public import Kontorovich.ApollonianLocalGlobal.CosetMass
public import Kontorovich.ApollonianLocalGlobal.Multiplier

/-! BK §6 and §§7–9. One list of rows, one spatial weight and one
normalization for the real, modular and minor terms. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

def innerMass (s : Seed) (W : Window) (n : ℕ) : ℝ :=
  (W.rows.map fun r =>
    if |W.width * ((value s W r - (n : ℤ) : ℤ) : ℝ)| ≤ 1 / 2
    then exactWeight r else 0).sum

private theorem BoxEnsemble.shell_bounds (E : BoxEnsemble) (s : Seed) (A : Finset ℕ)
    (edge : ℕ) (B H δ : ℝ) (hw : E.window.width ≤ 1) (hH : 0 ≤ H) (hδ : 0 ≤ δ)
    (he : ∀ r ∈ E.window.rows, Even (r.rightWord ++ r.leftWord).length)
    (hmod : ∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s E.window p n| ≤ H)
    (hcoset : ∀ p ∈ E.box, ∀ n ∈ A, ∀ d ∈ Finset.range (E.Q-1),
      ∀ v ∈ localOrbit s E.labels (d+1),
        |cosetMass s E.window p n (d+1) v -
          realAtPair s E.window (realKernel E.window) p n /
          (localOrbit s E.labels (d+1)).card| ≤ δ)
    (hmain : ∀ n ∈ A, 0 ≤ coordinateSeries s E.window n ∧
      (n ≠ edge → 2 ≤ coordinateSeries s E.window n * (E.width / 4 * innerMass s E.window n)))
    (herr : 2 + (E.primitive.card : ℝ) * (A.card * ((E.Q:ℝ)^6 * δ)) ≤ B)
    (htail : 4 * (E.X:ℝ) * E.Y / E.U *
      (A.card * ((E.Q:ℝ)^6 * δ) + (1 + 16 * H) * E.mass) ≤ B)
    (hminor : signalEnergy (minorSignal s E.window (minorMultiplier E.window hw)) ≤ B) :
    let W := E.window
    let K := realKernel W
    ∃ (hw : W.width ≤ 1) (H ε M : ℝ), 0 ≤ H ∧ E.mass ≤ M ∧
          ε + H * (16 * E.mass) ≤ M ∧ 4 * (E.X : ℝ) * E.Y / E.U * M ≤ B ∧
          (∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s W p n| ≤ H) ∧
          (∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s W p n -
            pairSeries s W p n * realAtPair s W K p n|) ≤ ε) ∧
          ((∑ n ∈ A, max 0 (2 - coordinateSeries s W n *
            ∑ p ∈ E.primitive, realAtPair s W K p n)) + E.primitive.card * ε ≤ B) ∧
          signalEnergy (minorSignal s W (minorMultiplier W hw)) ≤ B := by
  let ε := (A.card : ℝ) * ((E.Q:ℝ)^6 * δ)
  have hmass : 0 ≤ E.mass := by
    refine List.sum_nonneg fun x hx => ?_
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hx
    exact w.nonneg
  have heps : 0 ≤ ε := by unfold ε; positivity
  refine ⟨hw, H, ε, ε + (1 + 16 * H) * E.mass, hH, ?_, ?_, htail, hmod, ?_, ?_, hminor⟩
  · linarith [mul_nonneg hH hmass]
  · linarith
  · intro p hp
    refine (Finset.sum_le_sum (s := A) (fun n hn =>
      coset_discrepancy_le s E.window p n he δ hδ (hcoset p hp n hn))).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  · refine (add_le_add ?_ (le_refl ((E.primitive.card : ℝ) * ε))).trans herr
    refine le_trans (b := ∑ n ∈ A, if n = edge then (2:ℝ) else 0) ?_ ?_
    · apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hs,hi⟩ := hmain n hn
      split
      · have hm : 0 ≤ innerMass s E.window n := by
          refine List.sum_nonneg fun x hx => ?_
          obtain ⟨r,_,rfl⟩ := List.mem_map.mp hx
          unfold exactWeight
          split_ifs <;> first | exact r.nonneg | exact le_rfl
        have hp := mul_le_mul_of_nonneg_left (E.real_mass_lower s n) hs
        have hw' : 0 < E.width := E.width_pos
        exact max_le (by norm_num) (sub_le_self _ (le_trans (by bound) hp))
      · rename_i hne
        exact max_le le_rfl (sub_nonpos.mpr
          ((hi hne).trans (mul_le_mul_of_nonneg_left (E.real_mass_lower s n) hs)))
    · rw [Finset.sum_ite_eq']
      split <;> norm_num

/-- No asymptotic estimate is needed below the threshold scale. -/
def emptyBox (j : Fin 4) : BoxEnsemble where
  labels := Equiv.swap 3 j
  words := []
  X := 0
  Y := 0
  spatial := fun _ => 0
  spatial_nonneg := fun _ => le_rfl
  spatial_le := fun _ _ => zero_le_one
  U := 1
  U_pos := by decide
  Q := 1
  width := 1
  width_pos := zero_lt_one

private theorem emptyBox_bounds (s : Seed) (j : Fin 4) (A : Finset ℕ) (B : ℝ)
    (hB : (A.card : ℝ) * 2 ≤ B) :
    let E := emptyBox j
    let W := E.window
    let K := realKernel W
    W.labels 3 = j ∧ ∃ (hw : W.width ≤ 1) (H ε M : ℝ), 0 ≤ H ∧ E.mass ≤ M ∧
          ε + H * (16 * E.mass) ≤ M ∧ 4 * (E.X : ℝ) * E.Y / E.U * M ≤ B ∧
          (∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s W p n| ≤ H) ∧
          (∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s W p n -
            pairSeries s W p n * realAtPair s W K p n|) ≤ ε) ∧
          ((∑ n ∈ A, max 0 (2 - coordinateSeries s W n *
            ∑ p ∈ E.primitive, realAtPair s W K p n)) + E.primitive.card * ε ≤ B) ∧
          signalEnergy (minorSignal s W (minorMultiplier W hw)) ≤ B := by
  let E := emptyBox j
  have hp : E.box = ∅ := by simp [E, emptyBox, BoxEnsemble.box]
  have hprim : E.primitive = ∅ := by simp [BoxEnsemble.primitive, hp]
  have hmass : E.mass = 0 := rfl
  have hr : E.window.rows = [] := by
    simp [E, emptyBox, BoxEnsemble.window, rectangularRows]
  have hb : 0 ≤ B := le_trans (by positivity) hB
  have hw : E.window.width ≤ 1 := le_rfl
  refine ⟨Equiv.swap_apply_left _ _, hw, 0, 0, 0, le_rfl, hmass.le, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp
  · simpa only [mul_zero] using hb
  · intro p h
    exact False.elim (Finset.notMem_empty p (hp ▸ h))
  · intro p h
    exact False.elim (Finset.notMem_empty p (hp ▸ h))
  · change (∑ n ∈ A, max 0 (2 - coordinateSeries s E.window n *
      ∑ p ∈ E.primitive, realAtPair s E.window (realKernel E.window) p n)) +
        E.primitive.card * (0:ℝ) ≤ B
    simpa [hprim, Finset.sum_const, nsmul_eq_mul] using hB
  · change signalEnergy (minorSignal s E.window (minorMultiplier E.window hw)) ≤ B
    simpa [signalEnergy, minorSignal, hr] using hb

/-- Only the large shells require analytic inputs. The coset comparison,
both truncations, and the real lower bound use precisely the same rows.
The threshold changes the constant and leaves the exponent untouched. -/
theorem shell_family_of_large (s : Seed) (η : ℝ)
    (large : ∃ (C : ℝ) (k₀ : ℕ), 0 < η ∧ η < 1 ∧ 0 < C ∧
      ∀ (j : Fin 4) (k : ℕ) (r : Fin 24), k₀ ≤ k →
      let A := shell (labelBends s j) k r
      let B := C * ((2:ℝ)^k)^(1-η)
      ∃ (E : BoxEnsemble) (H δ : ℝ), E.labels 3 = j ∧
        ∃ (hw : E.window.width ≤ 1), 0 ≤ H ∧ 0 ≤ δ ∧
        (∀ x ∈ E.window.rows, Even (x.rightWord ++ x.leftWord).length) ∧
        (∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s E.window p n| ≤ H) ∧
        (∀ p ∈ E.box, ∀ n ∈ A, ∀ d ∈ Finset.range (E.Q-1),
          ∀ v ∈ localOrbit s E.labels (d+1),
            |cosetMass s E.window p n (d+1) v -
              realAtPair s E.window (realKernel E.window) p n /
              (localOrbit s E.labels (d+1)).card| ≤ δ) ∧
        (∀ n ∈ A, 0 ≤ coordinateSeries s E.window n ∧
          (n ≠ 2^k → 2 ≤ coordinateSeries s E.window n * (E.width / 4 * innerMass s E.window n))) ∧
        2 + (E.primitive.card : ℝ) * (A.card * ((E.Q:ℝ)^6 * δ)) ≤ B ∧
        4 * (E.X:ℝ) * E.Y / E.U *
          (A.card * ((E.Q:ℝ)^6 * δ) + (1 + 16 * H) * E.mass) ≤ B ∧
        signalEnergy (minorSignal s E.window (minorMultiplier E.window hw)) ≤ B) :
    ∃ (F : Fin 4 → ℕ → Fin 24 → BoxEnsemble) (C : ℝ),
      0 < η ∧ η < 1 ∧ 0 < C ∧ ∀ j k r,
        let E := F j k r
        let W := E.window
        let A := shell (labelBends s j) k r
        let B := C * ((2 : ℝ)^k) ^ (1 - η)
        let K := realKernel W
        W.labels 3 = j ∧ ∃ (hw : W.width ≤ 1) (H ε M : ℝ), 0 ≤ H ∧ E.mass ≤ M ∧
          ε + H * (16 * E.mass) ≤ M ∧ 4 * (E.X : ℝ) * E.Y / E.U * M ≤ B ∧
          (∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s W p n| ≤ H) ∧
          (∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s W p n -
            pairSeries s W p n * realAtPair s W K p n|) ≤ ε) ∧
          ((∑ n ∈ A, max 0 (2 - coordinateSeries s W n *
            ∑ p ∈ E.primitive, realAtPair s W K p n)) + E.primitive.card * ε ≤ B) ∧
          signalEnergy (minorSignal s W (minorMultiplier W hw)) ≤ B := by
  classical
  obtain ⟨C,k₀,hη,hη',hC,h⟩ := large
  let D := C + (2:ℝ)^k₀ * 2
  have hd : 0 < D := by unfold D; positivity
  have each (j : Fin 4) (k : ℕ) (r : Fin 24) :
      ∃ E : BoxEnsemble,
        let W := E.window
        let A := shell (labelBends s j) k r
        let B := D * ((2:ℝ)^k)^(1-η)
        let K := realKernel W
        W.labels 3 = j ∧ ∃ (hw : W.width ≤ 1) (H ε M : ℝ), 0 ≤ H ∧ E.mass ≤ M ∧
          ε + H * (16 * E.mass) ≤ M ∧ 4 * (E.X : ℝ) * E.Y / E.U * M ≤ B ∧
          (∀ p ∈ E.box, ∀ n ∈ A, |pairSeries s W p n| ≤ H) ∧
          (∀ p ∈ E.box, (∑ n ∈ A, |majorAtPair s W p n -
            pairSeries s W p n * realAtPair s W K p n|) ≤ ε) ∧
          ((∑ n ∈ A, max 0 (2 - coordinateSeries s W n *
            ∑ p ∈ E.primitive, realAtPair s W K p n)) + E.primitive.card * ε ≤ B) ∧
          signalEnergy (minorSignal s W (minorMultiplier W hw)) ≤ B := by
    by_cases hk : k₀ ≤ k
    · obtain ⟨E,H,δ,hj,hw,hH,hδ,he,hmod,hcoset,hmain,herr,htail,hminor⟩ := h j k r hk
      have hb : C * ((2:ℝ)^k)^(1-η) ≤ D * ((2:ℝ)^k)^(1-η) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      exact ⟨E,hj,E.shell_bounds s _ (2^k) _ H δ hw hH hδ he hmod hcoset hmain
        (herr.trans hb) (htail.trans hb) (hminor.trans hb)⟩
    · refine ⟨emptyBox j, emptyBox_bounds s j _ _ ?_⟩
      have ha : (shell (labelBends s j) k r).card ≤ 2^k₀ := by
        have sub : shell (labelBends s j) k r ⊆ Finset.range (2^(k+1)) := by
          intro n hn
          have hi := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1)
          exact Finset.mem_range.mpr (by omega)
        exact (Finset.card_le_card sub).trans (by
          rw [Finset.card_range]
          exact Nat.pow_le_pow_right (by decide) (by omega))
      have ht : (1:ℝ) ≤ ((2:ℝ)^k)^(1-η) :=
        Real.one_le_rpow (one_le_pow₀ (by norm_num)) (by linarith)
      refine le_trans ?_ (le_mul_of_one_le_right hd.le ht)
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast ha :
          ((shell (labelBends s j) k r).card:ℝ) ≤ (2:ℝ)^k₀) (by norm_num : (0:ℝ) ≤ 2)).trans
        (le_add_of_nonneg_left hC.le)
  choose F hF using each
  exact ⟨F,D,hη,hη',hd,hF⟩

end Kontorovich.ApollonianLocalGlobal
