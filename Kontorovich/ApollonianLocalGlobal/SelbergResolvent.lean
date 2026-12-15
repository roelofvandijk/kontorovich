module

public import Kontorovich.ApollonianLocalGlobal.SelbergCutValues
import Mathlib.Tactic

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory Set UpperHalfPlane Filter
open scoped MatrixGroups Topology ContDiff

theorem selberg_series_linear {N m : ℕ} [NeZero N] {s : ℝ} (hs : 1 < s)
    (F G : Lp ℂ 2 (hypMeas N))
    (hf : ⇑F =ᵐ[hypMeas N] poincareSeries N m s)
    (hg : ⇑G =ᵐ[hypMeas N] poincareSeries N m ((s:ℂ)+1)) (b c : ℂ) :
    ⇑(b • F + c • G) =ᵐ[hypMeas N] fun z => ∑' q,
      (b * poincareCosetTerm N m s z q + c * poincareCosetTerm N m ((s:ℂ)+1) z q) := by
  filter_upwards [hf,hg,Lp.coeFn_add (b • F) (c • G),Lp.coeFn_smul b F,Lp.coeFn_smul c G]
    with z hfz hgz ha hb hc
  have h₀ := poincareSeries_summable (NeZero.pos N) m (w := (s:ℂ)) hs z
  have h₁ := poincareSeries_summable (NeZero.pos N) m (w := (s:ℂ)+1) (by simp; linarith) z
  rw [ha,Pi.add_apply,hb,hc,Pi.smul_apply,Pi.smul_apply,hfz,hgz,
    (h₀.mul_left b).tsum_add (h₁.mul_left c),tsum_mul_left,tsum_mul_left]
  rfl

theorem selberg_real_graph {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    {s : ℝ} (hs : 1 < s) (F G : Lp ℂ 2 (hypMeas N))
    (hf : ⇑F =ᵐ[hypMeas N] poincareSeries N m s)
    (hg : ⇑G =ᵐ[hypMeas N] poincareSeries N m ((s:ℂ)+1)) :
    selbergMass N (selbergMassLift N (F +
      (((s:ℂ) * (1-s)) • F + (((4*Real.pi*((m:ℝ)/N):ℝ):ℂ)*s) • G))) = F := by
  let a := 2 * Real.pi * ((m:ℝ)/N)
  let φ := fun n : ℕ => selbergCut selbergWindow s a ((n:ℝ)+1)
  have ht (n : ℕ) := selbergCut_test selbergWindow_spec.1 selbergWindow_spec.2.1 s a
    (t := (n:ℝ)+1) (by positivity)
  have hex (n : ℕ) := selbergMode_graph h4 hm (ht n).1 (ht n).2.1 (ht n).2.2
  choose f g hfn hgn he using hex
  obtain ⟨C,hC⟩ := selberg_cut_majorant N m s
  obtain ⟨hb,hB⟩ := selberg_period_envelope (N := N) hm hs C
  let zq := fun (z : ℍ) (q : Quotient (gammaInfSetoid N)) => (cosetRep N q : SL(2,ℤ)) • z
  let p := fun (ψ : ℝ → ℝ) (z : ℍ) (q : Quotient (gammaInfSetoid N)) =>
    selbergModeSeed N m ψ (ofUHP (zq z q))
  have hp (ψ : ℝ → ℝ) (z : ℍ) :
      selbergModePeriod N m ψ (ofUHP z) = ∑' q, p ψ z q := by
    simp only [p,zq,selbergModePeriod,mobiusAct_ofUHP]
  refine selbergMode_graph_limit (f := f) (g := g) ?_ ?_ he
  · refine selberg_period_limit f F (fun n => p (φ n)) (fun z q => poincareCosetTerm N m s z q)
      _ (fun n => (hfn n).trans (Eventually.of_forall (hp (φ n)))) hf hb hB ?_ ?_
    · intro z q
      rw [← selbergPoincareSeed_coset]
      exact tendsto_const_nhds.congr' ((selberg_cut_eventually N m s (zq z q)).mono fun n hn => hn.1.symm)
    · intro n z q
      simp only [← selbergPoincareSeed_coset]
      exact (hC n (zq z q)).1
  · refine selberg_period_limit g _ (fun n => p (selbergModeLap a (φ n))) _ _
      (fun n => (hgn n).trans (Eventually.of_forall (hp (selbergModeLap a (φ n)))))
      (selberg_series_linear hs F G hf hg _ _) hb hB ?_ ?_
    · intro z q
      simp only [← selbergPoincareSeed_coset]
      exact tendsto_const_nhds.congr' ((selberg_cut_eventually N m s (zq z q)).mono fun n hn => hn.2.symm)
    · intro n z q
      simp only [← selbergPoincareSeed_coset]
      exact (hC n (zq z q)).2

theorem selberg_poincare_resolvent {N m : ℕ} [NeZero N] (h4 : 4 ∣ N) (hm : 1 ≤ m)
    (U : ℂ → Lp ℂ 2 (hypMeas N))
    (hU : DifferentiableOn ℂ U {w : ℂ | 0 < w.re})
    (hcoe : ∀ w : ℂ, 0 < w.re → ⇑(U w) =ᵐ[hypMeas N] poincareSeries N m (w+1))
    (w : ℂ) (hw : 1 < w.re) :
    ∃ P : SobH N, (1 - (1 + w * (1 - w)) • gramM N) P =
        (((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ) * w) • selbergMassLift N (U w) ∧
      (∫ z in fundDom N, star (poincareSeries N m (star w + 1) z) * (P.1 0) z ∂volume) =
        selbergPoincareZeta N m w := by
  let k := ((4 * Real.pi * ((m : ℝ) / N) : ℝ) : ℂ)
  have hprev (z : ℂ) (hz : 1 < z.re) : ⇑(U (z-1)) =ᵐ[hypMeas N] poincareSeries N m z := by
    simpa only [sub_add_cancel] using hcoe (z-1) (by simp [hz])
  have h := selberg_graph_continuation U hU k (fun s hs =>
    selberg_real_graph h4 hm hs _ _ (hprev s hs) (hcoe s (zero_lt_one.trans hs))) w hw
  obtain ⟨P,hP,hres⟩ := selbergMode_graph_resolvent (U (w-1)) (U w) (w*(1-w)) (k*w) h
  refine ⟨P,hres,Eq.trans ?_ (selbergPoincare_pair_eq h4 hm hw)⟩
  change P.1 0 = U (w-1) at hP
  rw [hP]
  apply integral_congr_ae
  filter_upwards [hprev w hw] with z hz
  rw [hz]

end Kontorovich.ApollonianLocalGlobal
