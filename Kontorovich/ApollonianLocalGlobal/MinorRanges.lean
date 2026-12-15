module
public import Kontorovich.ApollonianLocalGlobal.WordSignal
public import Kontorovich.ApollonianLocalGlobal.ArcCover

/-! BK (3.14)–(3.23) and §7. Use integral Farey order M and an
integer breakpoint L for the two remaining ranges. -/
noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset AddCircle MeasureTheory
open scoped ContDiff
variable {ι κ : Type*}

def arcEnergy (Z : Signal) (M q : ℕ) :=
  ∑ a ∈ (range q).filter (Nat.Coprime · q),
    ∫ t in Set.Icc (-(1 / ((q:ℝ)*M))) (1 / ((q:ℝ)*M)),
      ‖Z (arcCenter q a + (t : AddCircle (1:ℝ)))‖^2

private theorem small_arc_spacing (w T X : ℝ) (q Q M : ℕ) (hw : 0 < w)
    (ht : 0 < T) (hx : 0 < X) (hq : q ∈ Ico 1 Q) (hM : T*X ≤ M)
    (hsep : 2*Q ≤ M) (hwq : 2*w*(Q:ℝ)^2 ≤ 1) (t : ℝ)
    (ht' : t ∈ Set.Icc (-(1 / ((q:ℝ)*M))) (1 / ((q:ℝ)*M))) :
    |t| * T*X*q ≤ 1 ∧ w + |t| ≤ 1/((q:ℝ)*Q) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hq
  have hp : (0:ℝ) < q := by exact_mod_cast hl
  have hQ : (q:ℝ) ≤ Q := by exact_mod_cast hu.le
  have hM' : (0:ℝ) < M := (mul_pos ht hx).trans_le hM
  have hh := (le_div_iff₀ (by positivity : 0 < (q:ℝ)*M)).mp (abs_le.mpr ht')
  constructor
  · have hb := mul_le_mul_of_nonneg_left hM (show 0 ≤ |t| * q by positivity)
    linarith
  · have h2 : 2*(Q:ℝ) ≤ M := by exact_mod_cast hsep
    have hz := mul_le_mul_of_nonneg_left h2 (show 0 ≤ |t| * q by positivity)
    have hQ' := hp.trans_le hQ
    have hc := mul_le_mul_of_nonneg_left hQ (show 0 ≤ w*Q by positivity)
    rw [le_div_iff₀ (by positivity)]
    linarith

/-- Reduce (3.14) to the two remaining denominator ranges after summing
the small arcs of the truncated word signal.

For the same weighted list of word pairs, write Q = D.Q and w = D.width.
The three terms on the right are the bound for q < Q from §7, the energy
for Q ≤ q < L from §8 and the energy for L ≤ q ≤ M from §9. Here M is
the Farey order, called F in WordShell.medium_range and WordShell.large_range.
The two tests χ encode the parity of the Möbius divisor u. The support
and matching conditions allow Poisson summation on the entire lattice. -/
theorem WordShell.energy_of_ranges (χ : Bool → OscillatoryPlane → ℂ)
    (hχ : ∀ i, ContDiff ℝ ∞ (χ i)) (hc : ∀ i, HasCompactSupport (χ i))
    (R : ℝ) (hR : 0 < R) (hsupp : ∀ i, tsupport (χ i) ⊆ Metric.closedBall 0 R)
    (H : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (P : WordShell ι κ) (s : Seed)
    (σ : Equiv.Perm (Fin 4)) (T scale : ℝ) (hs : 0 ≤ scale) (D : BoxEnsemble)
    (hw : D.width ≤ 1/2) (M L : ℕ)
    (X : ℝ) (hX : 0 < X) (hT : 0 < T)
    (hsmall : (D.U:ℝ) * (D.Q:ℝ)^2 ≤ X)
    (hM : 2 < M) (hq : 1 ≤ D.Q) (hl : D.Q ≤ L) (hlm : L ≤ M+1)
    (htx : T*X ≤ M) (hsep : 2*D.Q ≤ M) (hwq : 2*D.width*(D.Q:ℝ)^2 ≤ 1)
    (hsize : ∀ z ∈ P.indices s (σ 0) T,
      let v := P.quadAt s σ z
      |(v 0:ℝ)| ≤ H*T ∧
      4*R*(4* |((form v).a:ℝ)| + 4* |(((form v).b/2:ℤ):ℝ)| + |((form v).c:ℝ)|) ≤ H*T)
    (hweight : ∀ u ∈ Ico 1 D.U, ∀ p ∈ divisibleBox D u,
      χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates (minorParameter u p))) =
        (D.spatial p : ℂ))
    (hoff : ∀ u ∈ Ico 1 D.U, ∀ n ∉ (divisibleBox D u).image (minorParameter u),
      χ (decide (2 ∣ u)) (X⁻¹ • ((u:ℝ) • integerCoordinates n)) = 0),
    let W := (P.box s σ T scale hs D).window
    let m := minorMultiplier W (show W.width ≤ 1 from hw.trans (by norm_num))
    let Z := minorSignal s W m
    (∑ q ∈ Ico 1 D.Q, arcEnergy Z M q) ≤ D.Q * (2 * Real.pi * (scale * (P.indices s (σ 0) T).card *
      D.U^2 * K / T)^2 / D.width) ∧
    signalEnergy Z ≤ D.Q * (2 * Real.pi * (scale * (P.indices s (σ 0) T).card *
      D.U^2 * K / T)^2 / D.width) +
      (∑ q ∈ Ico D.Q L, arcEnergy Z M q) + (∑ q ∈ Ico L (M+1), arcEnergy Z M q) := by
  obtain ⟨K,hK,h⟩ := WordShell.small_arc_bound (ι := ι) (κ := κ) χ hχ hc R hR hsupp H
  refine ⟨K,hK,?_⟩
  intro P s σ T scale hs D hw M L X hX hT hsmall hM hq hl hlm htx hsep hwq hsize hweight hoff W m Z
  let A (q _a : ℕ) := Set.Icc (-(1 / ((q:ℝ)*M))) (1 / ((q:ℝ)*M))
  have he (q : ℕ) (h : q ∈ Ico 1 D.Q) :=
    small_arc_spacing D.width T X q D.Q M D.width_pos hT hX h htx hsep hwq
  have hb := h P s σ T scale hs D hw A (fun _ _ => measurableSet_Icc) X hX hT hsmall
    (fun q hq _ _ t h' => (he q hq t h').1) (fun q hq _ _ t h' => (he q hq t h').2)
    hsize hweight hoff
  refine ⟨hb, ?_⟩
  exact (farey_three_ranges Z M D.Q L hM hq hl hlm).trans
    (add_le_add (add_le_add hb le_rfl) le_rfl)

end Kontorovich.ApollonianLocalGlobal
