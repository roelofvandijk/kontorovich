module

public import Kontorovich.ApollonianLocalGlobal.H3Proper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-! A fixed compact tube meets only finitely many of its Appendix A translates. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped BigOperators

/-- The tube has a finite compact-overlap bound already at level one. -/
theorem bkH3_compact_translates_finite {K : Set BKH3Coordinates} (hK : IsCompact K)
    (hKH : K ⊆ bkH3) :
    {g : BKH3Spin | g ∈ bkAppendixH3Subgroup 1 ∧
      ∃ z ∈ K, bkH3Act g z ∈ K}.Finite := by
  by_cases hne : K.Nonempty
  swap
  · have hs : K = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    simp [hs]
  let a (z : BKH3Coordinates) := (‖z.1‖ ^ 2 + z.2 ^ 2) / z.2
  let c (z : BKH3Coordinates) := 2 + 2 * Complex.normSq (z.1 / (z.2 : ℂ)) + a z ^ 2
  have hf : Continuous (Prod.fst : BKH3Coordinates → ℂ) := continuous_fst
  have ht : Continuous (Prod.snd : BKH3Coordinates → ℝ) := continuous_snd
  have hn (z : BKH3Coordinates) (hz : z ∈ K) : z.2 ≠ 0 := ne_of_gt (hKH hz)
  have ha : ContinuousOn a K :=
    ((hf.continuousOn.norm.pow 2).add (ht.continuousOn.pow 2)).div ht.continuousOn hn
  have hdiv : ContinuousOn (fun z : BKH3Coordinates => z.1 / (z.2 : ℂ)) K :=
    hf.continuousOn.div (Complex.continuous_ofReal.comp ht).continuousOn
      (fun z hz => by exact_mod_cast hn z hz)
  have hc : ContinuousOn c K :=
    (continuousOn_const.add ((Complex.continuous_normSq.comp_continuousOn hdiv).const_mul 2)).add
      (ha.pow 2)
  have hT : ContinuousOn h3Height K := ha.add (continuousOn_const.div ht.continuousOn hn)
  obtain ⟨za, hza, hamin⟩ := hK.exists_isMinOn hne ha
  obtain ⟨zc, _, hcmax⟩ := hK.exists_isMaxOn hne hc
  obtain ⟨zt, _, hTmax⟩ := hK.exists_isMaxOn hne hT
  let m := a za
  let D := c zc
  let T := h3Height zt
  have hm : 0 < m := (h3Chart_point (hKH hza)).2.1
  have hD : 0 ≤ D := by
    dsimp only [D, c]
    exact add_nonneg
      (add_nonneg (by positivity) (mul_nonneg (by positivity) (Complex.normSq_nonneg _)))
      (sq_nonneg _)
  refine (spin_height_finite 1 (D*T/m+1)).subset ?_
  rintro g ⟨hg, z, hz, hgz⟩
  have hpoint := h3Chart_point (hKH hz)
  have hF : 0 ≤ bisectorFrobeniusSq g :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _
  have htrace : 0 ≤ h3Height (bkH3Act g z) := by
    have ht' : 0 < (bkH3Act g z).2 := hKH hgz
    unfold h3Height
    positivity
  have hco : a z * bisectorFrobeniusSq g ≤ c z * h3Height (bkH3Act g z) := by
    rw [h3Height_eq_chart_trace, h3Chart_action g (hKH hz),
      bisectorHyperbolicAction_diagonal, bisectorHyperbolicAction_diagonal]
    calc
      _ = a z * (Complex.normSq (g 0 0) + Complex.normSq (g 0 1)) +
          a z * (Complex.normSq (g 1 0) + Complex.normSq (g 1 1)) := by
        simp only [bisectorFrobeniusSq, Fin.sum_univ_two, mul_add]
      _ ≤ _ := by
        conv_rhs => rw [mul_add]
        exact add_le_add (bisectorRowForm_coercive hpoint _ _) (bisectorRowForm_coercive hpoint _ _)
  have hb : m * bisectorFrobeniusSq g ≤ D * T := calc
    _ ≤ a z * bisectorFrobeniusSq g := mul_le_mul_of_nonneg_right (hamin hz) hF
    _ ≤ c z * h3Height (bkH3Act g z) := hco
    _ ≤ D * h3Height (bkH3Act g z) := mul_le_mul_of_nonneg_right (hcmax hz) htrace
    _ ≤ _ := mul_le_mul_of_nonneg_left (hTmax hgz) hD
  have hb' : bisectorFrobeniusSq g ≤ D*T/m :=
    (le_div_iff₀ hm).2 ((mul_comm _ _).trans_le hb)
  exact ⟨hg, hb'.trans_lt (lt_add_one _)⟩

/-- There is a uniform bound on the number of level-one lifts of a point in
the compact tube, counted as group elements. -/
theorem bkH3_compact_overlap_bound {K : Set BKH3Coordinates} (hK : IsCompact K)
    (hKH : K ⊆ bkH3) :
    ∃ M : ℕ, ∀ {z : BKH3Coordinates}, z ∈ bkH3 →
      ∀ S : Finset (bkAppendixH3Subgroup 1),
        (∀ g ∈ S, bkH3Act g.val z ∈ K) → S.card ≤ M := by
  classical
  let hfin := bkH3_compact_translates_finite hK hKH
  refine ⟨hfin.toFinset.card, ?_⟩
  intro z hz S hS
  by_cases hn : S.Nonempty
  · obtain ⟨a, ha⟩ := hn
    let f (g : bkAppendixH3Subgroup 1) : BKH3Spin := g.val * a.val⁻¹
    have hfinj : Function.Injective f := by
      intro g h hgh
      exact Subtype.ext (mul_right_cancel hgh)
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injective S hfinj).symm
      _ ≤ hfin.toFinset.card := by
        apply Finset.card_le_card
        intro b hb
        obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hb
        refine (Set.Finite.mem_toFinset hfin).2 ⟨?_, bkH3Act a.val z, hS a ha, ?_⟩
        · exact (bkAppendixH3Subgroup 1).mul_mem g.property
            ((bkAppendixH3Subgroup 1).inv_mem a.property)
        · dsimp [f]
          rw [← bkH3Act_mul _ _ hz, inv_mul_cancel_right]
          exact hS g hg
  · simp [Finset.not_nonempty_iff_eq_empty.mp hn]

end Kontorovich.ApollonianLocalGlobal
