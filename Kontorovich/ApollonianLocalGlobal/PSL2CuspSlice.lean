module

public import Kontorovich.ApollonianLocalGlobal.PSL2CuspCoordinates
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Ring

/-! Sullivan (1984), §§2 and 5. Integrate the parabolic series against
the weighted boundary measure on one finite-mass translation slice. -/

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Set
open scoped ENNReal

@[expose] def psL2CuspAt (δ : ℝ) (z : BKH3Coordinates) (x : ℝ × ℝ) : ℝ :=
  psL2CuspTerm δ z.2 ((z.1.re - x.1) ^ 2 + (z.1.im - x.2) ^ 2)

theorem ps_l2_poisson_of_translation_slice {ι : Type*} [Countable ι]
    (δ : ℝ) (ν : Measure BisectorSphere) (hν : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (σ : Measure (ℝ × ℝ)) [IsFiniteMeasure σ] (shift : ι → ℝ × ℝ)
    (hsplit : psL2CuspMeasure δ ν = Measure.sum (fun i => Measure.map (fun x => x + shift i) σ))
    {z : BKH3Coordinates} (hz : z ∈ bkH3) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ᵐ x ∂σ, Summable (fun i => psL2CuspAt δ z (x + shift i)) ∧
      (∑' i, psL2CuspAt δ z (x + shift i)) ≤ M) :
    psPoissonIntegral δ ν z ≤ σ.real univ * M := by
  have hy : 0 < z.2 := hz
  let F := psL2CuspAt δ z
  have hnon (x : ℝ × ℝ) : 0 ≤ F x := by
    change 0 ≤ psL2CuspTerm δ z.2 _
    unfold psL2CuspTerm
    positivity
  have hbase : Continuous (fun x : ℝ × ℝ =>
      z.2 / ((z.1.re - x.1) ^ 2 + (z.1.im - x.2) ^ 2 + z.2 ^ 2)) :=
    continuous_const.div (by fun_prop) (fun _ => ne_of_gt (by positivity))
  have hF : Measurable F := by
    unfold F psL2CuspAt psL2CuspTerm
    exact (hbase.rpow_const (fun _ => Or.inl (ne_of_gt (by positivity)))).measurable
  have htrans (i : ι) : Measurable (fun x : ℝ × ℝ => x + shift i) :=
    measurable_id.add measurable_const
  have heq : (∫⁻ x, ENNReal.ofReal (F x) ∂psL2CuspMeasure δ ν) =
      ∫⁻ x, ∑' i, ENNReal.ofReal (F (x + shift i)) ∂σ := by
    rw [hsplit, lintegral_sum_measure]
    calc
      _ = ∑' i, ∫⁻ x, ENNReal.ofReal (F (x + shift i)) ∂σ :=
        tsum_congr fun i => lintegral_map (f := fun x : ℝ × ℝ => ENNReal.ofReal (F x))
          (g := fun x : ℝ × ℝ => x + shift i) hF.ennreal_ofReal (htrans i)
      _ = _ := (lintegral_tsum
        (f := fun i x => ENNReal.ofReal (F (x + shift i)))
        (fun i => (hF.ennreal_ofReal.comp (htrans i)).aemeasurable)).symm
  have hle : (∫⁻ x, ∑' i, ENNReal.ofReal (F (x + shift i)) ∂σ) ≤ ENNReal.ofReal M * σ univ := by
    rw [← lintegral_const]
    apply lintegral_mono_ae
    filter_upwards [hbound] with x hx
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => hnon (x + shift i)) hx.1]
    exact ENNReal.ofReal_le_ofReal hx.2
  have hfinite : ENNReal.ofReal M * σ univ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
  rw [ps_l2_cusp_poisson_representation δ ν hν hz]
  change (∫ x, F x ∂psL2CuspMeasure δ ν) ≤ σ.real univ * M
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hnon) hF.aestronglyMeasurable, heq]
  calc
    _ ≤ (ENNReal.ofReal M * σ univ).toReal := ENNReal.toReal_mono hfinite.ne hle
    _ = _ := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, mul_comm]; rfl

private def psL2IntegerShift (k : ℤ) : ℤ ≃ ℤ where
  toFun n := n + k
  invFun n := n - k
  left_inv n := add_sub_cancel_right n k
  right_inv n := sub_add_cancel n k

theorem ps_l2_rank_one_from_translation_slice {δ : ℝ} (hδ : 1 / 2 < δ)
    (ν : Measure BisectorSphere) (hν : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (σ : Measure (ℝ × ℝ)) [IsFiniteMeasure σ]
    (hsplit : psL2CuspMeasure δ ν =
      Measure.sum (fun n : ℤ => Measure.map (fun x => x + ((n : ℝ), 0)) σ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : BKH3Coordinates, 1 ≤ z.2 →
      psPoissonIntegral δ ν z ≤ (σ.real univ * B) * z.2 ^ (1 - δ) := by
  obtain ⟨B, hB, hseries⟩ := ps_l2_rank_one_poisson_series hδ
  refine ⟨B, hB, fun z hy => ?_⟩
  have hy' : 0 < z.2 := zero_lt_one.trans_le hy
  rw [mul_assoc]
  refine ps_l2_poisson_of_translation_slice δ ν hν σ (fun n : ℤ => ((n : ℝ), 0))
    hsplit hy' (by positivity) ?_
  filter_upwards with x
  let a := x.1 - z.1.re
  let d := z.1.im - x.2
  let e := psL2IntegerShift ⌊a⌋
  let g (n : ℤ) := psL2CuspTerm δ z.2 (((n : ℝ) + Int.fract a) ^ 2 + d ^ 2)
  have hfrac : Int.fract a ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h := hseries (d := d) hy hfrac
  have he : (fun n : ℤ => psL2CuspAt δ z (x + ((n : ℝ), 0))) = g ∘ e := by
    funext n
    simp only [psL2CuspAt, Prod.fst_add, Prod.snd_add, add_zero, Function.comp_apply,
      g, e, psL2IntegerShift, Equiv.coe_fn_mk, Int.cast_add, Int.fract, a, d]
    congr 1
    ring
  rw [he, e.summable_iff]
  refine ⟨h.1, ?_⟩
  simpa only [Function.comp_def, e.tsum_eq] using h.2

theorem ps_l2_rank_two_from_translation_slice {δ : ℝ} (hδ : 1 < δ)
    (ν : Measure BisectorSphere) (hν : ∀ᵐ v : BisectorSphere ∂ν, v.val 2 < 1)
    (σ : Measure (ℝ × ℝ)) [IsFiniteMeasure σ]
    (hsplit : psL2CuspMeasure δ ν =
      Measure.sum (fun n : ℤ × ℤ => Measure.map (fun x => x + ((n.1 : ℝ), (n.2 : ℝ))) σ)) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : BKH3Coordinates, 1 ≤ z.2 →
      psPoissonIntegral δ ν z ≤ (σ.real univ * B) * z.2 ^ (2 - δ) := by
  obtain ⟨B, hB, hseries⟩ := ps_l2_rank_two_poisson_series hδ
  refine ⟨B, hB, fun z hy => ?_⟩
  have hy' : 0 < z.2 := zero_lt_one.trans_le hy
  rw [mul_assoc]
  refine ps_l2_poisson_of_translation_slice δ ν hν σ (fun n : ℤ × ℤ => ((n.1 : ℝ), (n.2 : ℝ)))
    hsplit hy' (by positivity) ?_
  filter_upwards with x
  let a := x.1 - z.1.re
  let b := x.2 - z.1.im
  let e := Equiv.prodCongr (psL2IntegerShift ⌊a⌋) (psL2IntegerShift ⌊b⌋)
  let g (n : ℤ × ℤ) :=
    psL2CuspTerm δ z.2 (((n.1 : ℝ) + Int.fract a) ^ 2 + ((n.2 : ℝ) + Int.fract b) ^ 2)
  have hfrac (t : ℝ) : Int.fract t ∈ Icc (0 : ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have h := hseries hy (hfrac a) (hfrac b)
  have he : (fun n : ℤ × ℤ => psL2CuspAt δ z (x + ((n.1 : ℝ), (n.2 : ℝ)))) = g ∘ e := by
    funext n
    have he₁ : (e n).1 = n.1 + ⌊a⌋ := rfl
    have he₂ : (e n).2 = n.2 + ⌊b⌋ := rfl
    simp only [psL2CuspAt, Prod.fst_add, Prod.snd_add, Function.comp_apply,
      g, he₁, he₂, Int.cast_add, Int.fract, a, b]
    congr 1
    ring
  rw [he, e.summable_iff]
  refine ⟨h.1, ?_⟩
  simpa only [Function.comp_def, e.tsum_eq] using h.2

end Kontorovich.ApollonianLocalGlobal
