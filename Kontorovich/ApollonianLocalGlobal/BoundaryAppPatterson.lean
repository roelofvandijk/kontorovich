module

public import Kontorovich.ApollonianLocalGlobal.BoundaryConformal
public import Kontorovich.ApollonianLocalGlobal.BoundarySupport
import Kontorovich.ApollonianLocalGlobal.BoundaryOrbit
import Kontorovich.ApollonianLocalGlobal.BoundaryWeight
import Kontorovich.ApollonianLocalGlobal.OrbitAverage
import Kontorovich.ApollonianLocalGlobal.SpinProjectionNorm
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Ultrafilter

/-! Non-circular Patterson slow-varying weight construction, conformal cluster
probability measure on `BisectorSphere`, and coset-tail atom vanishing. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open Filter MeasureTheory
open scoped ENNReal Matrix.Norms.Frobenius Topology

private lemma radial_not_summable_of_lt {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    {s : ℝ} (hδ : 0 < bisectorCriticalExponent Γ A)
    (hs : s < bisectorCriticalExponent Γ A) :
    ¬ Summable (fun g : Γ => Real.exp (-s * A.radial g.val)) := by
  intro hsum
  have hbdd : BddBelow {t : ℝ | Summable (fun g : Γ => Real.exp (-t * A.radial g.val))} := by
    by_contra hnot
    have h0 := Real.sInf_of_not_bddBelow hnot
    change bisectorCriticalExponent Γ A = 0 at h0
    linarith
  have hle : bisectorCriticalExponent Γ A ≤ s := csInf_le hbdd hsum
  linarith

private lemma min_sub_min_eq {a b t : ℝ} (hab : a ≤ b) :
    min t b - min t a = min (max (t - a) 0) (b - a) := by
  rcases le_total t a with hta | hat
  · have htb : t ≤ b := hta.trans hab
    rw [min_eq_left htb, min_eq_left hta, sub_self, max_eq_right (sub_nonpos.mpr hta),
      min_eq_left (sub_nonneg.mpr hab)]
  · rcases le_total t b with htb | hbt
    · rw [min_eq_left htb, min_eq_right hat, max_eq_left (sub_nonneg.mpr hat),
        min_eq_left (sub_le_sub_right htb a)]
    · rw [min_eq_right hbt, min_eq_right (hab.trans hbt),
        max_eq_left (sub_nonneg.mpr hat), min_eq_right (sub_le_sub_right hbt a)]

private lemma min_sub_min_mono {a b : ℝ} (hab : a ≤ b) :
    Monotone (fun t : ℝ => min t b - min t a) := by
  intro x y hxy
  dsimp only
  rw [min_sub_min_eq hab, min_sub_min_eq hab]
  exact min_le_min (max_le_max (sub_le_sub_right hxy a) le_rfl) le_rfl

private structure PattersonStep (Γ : Subgroup BisectorSL2) (A : BisectorCartan) (δ : ℝ) where
  R : ℝ
  f : ℝ → ℝ
  hR : 0 ≤ R
  hf0 : ∀ x ≤ 0, f x = 0
  hf_mono : Monotone f
  hf_const : ∀ x ≥ R, f x = f R
  hf_nonneg : ∀ x, 0 ≤ f x

private def pattersonEps (δ : ℝ) (n : ℕ) : ℝ :=
  min (δ / 2) (1 / ((n : ℝ) + 1))

private lemma pattersonEps_pos {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : 0 < pattersonEps δ n :=
  lt_min (half_pos hδ) (by positivity)

private lemma pattersonEps_lt {δ : ℝ} (hδ : 0 < δ) (n : ℕ) : pattersonEps δ n < δ :=
  (min_le_left _ _).trans_lt (half_lt_self hδ)

private lemma pattersonEps_antitone (δ : ℝ) : Antitone (pattersonEps δ) := by
  intro m n hmn
  apply min_le_min le_rfl
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)

private lemma pattersonEps_tendsto {δ : ℝ} (hδ : 0 < δ) : Tendsto (pattersonEps δ) atTop (𝓝 0) :=
  squeeze_zero (fun n => (pattersonEps_pos hδ n).le) (fun _ => min_le_right _ _)
    tendsto_one_div_add_atTop_nhds_zero_nat

private noncomputable def nextPattersonStep {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ = bisectorCriticalExponent Γ A)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (n : ℕ) (st : PattersonStep Γ A δ) :
    { st' : PattersonStep Γ A δ //
        st.R + 1 ≤ st'.R ∧
        (∀ x ≤ st.R, st'.f x = st.f x) ∧
        (∀ x : ℝ, st'.f x = st.f x + pattersonEps δ n * (min x st'.R - min x st.R)) ∧
        ∃ F : Finset Γ, (∀ g ∈ F, st.R ≤ A.radial g.val ∧ A.radial g.val < st'.R) ∧
          1 < ∑ g ∈ F, Real.exp (st'.f (A.radial g.val) - δ * A.radial g.val) } := by
  classical
  let ε := pattersonEps δ n
  have hεpos : 0 < ε := pattersonEps_pos hδ n
  have hεlt : ε < δ := pattersonEps_lt hδ n
  let gfn : ℝ → ℝ := fun x => if x ≤ st.R then st.f x else st.f st.R + ε * (x - st.R)
  let tail : Γ → ℝ := fun g =>
    if st.R ≤ A.radial g.val then Real.exp (gfn (A.radial g.val) - δ * A.radial g.val) else 0
  have htail_nonneg : ∀ g : Γ, 0 ≤ tail g := fun g => by
    dsimp [tail]; split_ifs <;> positivity
  have hnot : ¬ Summable tail := by
    intro hsum
    let head : Γ → ℝ := fun g => if A.radial g.val < st.R then
      Real.exp (st.f st.R - ε * st.R) * Real.exp (-(δ - ε) * A.radial g.val) else 0
    have hfin_lt : {g : Γ | A.radial g.val < st.R}.Finite :=
      (boundary_radial_finite Γ A hfin st.R).subset fun _ (h : A.radial _ < st.R) => h.le
    have hsum_head : Summable head := by
      refine summable_of_ne_finset_zero (s := hfin_lt.toFinset) fun g hg => ?_
      have hnotlt : ¬ A.radial g.val < st.R := by simpa [hfin_lt] using hg
      simp [head, hnotlt]
    have hsum_add : Summable (fun g : Γ => tail g + head g) := hsum.add hsum_head
    have hlow : ∀ g : Γ, Real.exp (st.f st.R - ε * st.R) *
        Real.exp (-(δ - ε) * A.radial g.val) ≤ tail g + head g := by
      intro g
      by_cases hr : st.R ≤ A.radial g.val
      · have hnotlt : ¬ A.radial g.val < st.R := not_lt.mpr hr
        dsimp [tail, head]
        simp only [hr, hnotlt, ite_true, ite_false, add_zero]
        have hgfn : gfn (A.radial g.val) = st.f st.R + ε * (A.radial g.val - st.R) := by
          by_cases heq : A.radial g.val = st.R
          · simp [gfn, heq]
          · simp [gfn, not_le.mpr (lt_of_le_of_ne hr (Ne.symm heq))]
        rw [hgfn, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      · have hlt : A.radial g.val < st.R := lt_of_not_ge hr
        dsimp [tail, head]
        simp only [hr, hlt, ite_true, ite_false, zero_add]
        exact le_rfl
    have hsum_mul : Summable (fun g : Γ => Real.exp (st.f st.R - ε * st.R) *
        Real.exp (-(δ - ε) * A.radial g.val)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity) hlow hsum_add
    have hsum_base : Summable (fun g : Γ => Real.exp (-(δ - ε) * A.radial g.val)) := by
      have h' := hsum_mul.mul_left (Real.exp (-(st.f st.R - ε * st.R)))
      refine h'.congr fun g => ?_
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    have hns := @radial_not_summable_of_lt Γ A (δ - ε) (hd ▸ hδ) (by linarith [hd])
    exact hns hsum_base
  have hex : ∃ F : Finset Γ, 1 < ∑ g ∈ F, tail g := by
    by_contra! hle
    exact hnot (summable_of_sum_le htail_nonneg hle)
  let F₀ := Classical.choose hex
  have hF₀ : 1 < ∑ g ∈ F₀, tail g := Classical.choose_spec hex
  let F := F₀.filter (fun g => st.R ≤ A.radial g.val)
  have hF_sum : 1 < ∑ g ∈ F, tail g := by
    have heq : ∑ g ∈ F, tail g = ∑ g ∈ F₀, tail g := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun g _ => ?_
      by_cases hr : st.R ≤ A.radial g.val
      · simp [hr]
      · simp [tail, hr]
    linarith
  have hF_ne : F.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty] at hF_sum
    linarith
  let R' := max (st.R + 1) (F.sup' hF_ne (fun g => A.radial g.val) + 1)
  have hR_le : st.R + 1 ≤ R' := le_max_left _ _
  have hR_lt : st.R < R' := by linarith
  let f' : ℝ → ℝ := fun x => if x ≤ R' then gfn x else gfn R'
  have hform : ∀ x : ℝ, f' x = st.f x + ε * (min x R' - min x st.R) := by
    intro x
    by_cases hx1 : x ≤ st.R
    · have hx2 : x ≤ R' := hx1.trans hR_lt.le
      simp [f', gfn, hx1, hx2]
    · have hstx : st.R < x := lt_of_not_ge hx1
      have hfx : st.f x = st.f st.R := st.hf_const x hstx.le
      by_cases hx2 : x ≤ R'
      · simp [f', gfn, hx1, hx2, hfx, min_eq_right hstx.le]
      · have hR'x : R' < x := lt_of_not_ge hx2
        have hn : ¬ R' ≤ st.R := not_le.mpr hR_lt
        simp [f', gfn, hx2, hn, hfx, min_eq_right hR'x.le, min_eq_right hstx.le]
  have hf'_mono : Monotone f' := by
    intro x y hxy
    have hx_le : min x R' - min x st.R ≤ min y R' - min y st.R :=
      min_sub_min_mono hR_lt.le hxy
    rw [hform x, hform y]
    exact add_le_add (st.hf_mono hxy) (mul_le_mul_of_nonneg_left hx_le hεpos.le)
  let st' : PattersonStep Γ A δ :=
    { R := R'
      f := f'
      hR := by linarith [st.hR]
      hf0 := fun x hx => by
        have hxR : x ≤ st.R := hx.trans st.hR
        have hxR' : x ≤ R' := hxR.trans hR_lt.le
        simpa [f', gfn, hxR, hxR'] using st.hf0 x hx
      hf_mono := hf'_mono
      hf_const := fun x hx => by
        by_cases heq : x = R'
        · subst heq; rfl
        · have hn : ¬ x ≤ R' := not_le.mpr (lt_of_le_of_ne hx (Ne.symm heq))
          simp [f', hn]
      hf_nonneg := fun x => by
        rw [hform x]
        have hmin : min x st.R ≤ min x R' := min_le_min le_rfl hR_lt.le
        exact add_nonneg (st.hf_nonneg x) (mul_nonneg hεpos.le (sub_nonneg.mpr hmin)) }
  refine ⟨st', hR_le, ?_, hform, F, ?_, ?_⟩
  · intro x hx
    have hx' : x ≤ R' := hx.trans hR_lt.le
    simp [st', f', gfn, hx, hx']
  · intro g hg
    refine ⟨(Finset.mem_filter.mp hg).2, ?_⟩
    have hsup := Finset.le_sup' (fun g : Γ => A.radial g.val) hg
    have hle' : F.sup' hF_ne (fun g => A.radial g.val) + 1 ≤ R' := le_max_right _ _
    linarith
  · refine lt_of_lt_of_le hF_sum (Finset.sum_le_sum fun g hg => ?_)
    have hr1 : st.R ≤ A.radial g.val := (Finset.mem_filter.mp hg).2
    have hsup := Finset.le_sup' (fun g : Γ => A.radial g.val) hg
    have hr2 : A.radial g.val ≤ R' := le_trans (by linarith) (le_max_right _ _)
    dsimp [tail, st', f']
    simp only [hr1, hr2, ite_true]
    exact le_rfl

private noncomputable def pattersonSeq {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ = bisectorCriticalExponent Γ A)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite) :
    ℕ → PattersonStep Γ A δ
  | 0 => ⟨0, fun _ => 0, le_rfl, fun _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ => rfl,
      fun _ => le_rfl⟩
  | n + 1 => (nextPattersonStep A hδ hd hfin n (pattersonSeq A hδ hd hfin n)).1

/-- Non-circular Patterson slowly varying weight for any subgroup with `0 < δ`. -/
theorem exists_patterson_weight_subgroup (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : 0 < bisectorCriticalExponent Γ A) :
    ∃ h : ℝ → ℝ,
      (∀ r, 0 < h r) ∧
      Monotone h ∧
      (∀ r, 1 ≤ h r) ∧
      (∀ t : ℝ, Tendsto (fun r => h (r + t) / h r) atTop (𝓝 1)) ∧
      (∀ ε > 0, ∃ C ≥ 1, ∀ x y : ℝ, 0 ≤ x → x ≤ y → h y ≤ C * Real.exp (ε * (y - x)) * h x) ∧
      (∀ s : ℝ, bisectorCriticalExponent Γ A < s →
        Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val))) ∧
      ¬ Summable (fun g : Γ => h (A.radial g.val) *
        Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val)) := by
  let δ := bisectorCriticalExponent Γ A
  let seq := pattersonSeq A hδ rfl hfin
  have hR_step (n : ℕ) : (seq n).R + 1 ≤ (seq (n + 1)).R :=
    (nextPattersonStep A hδ rfl hfin n (seq n)).2.1
  have hR_mono : Monotone (fun n => (seq n).R) := by
    intro m n hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (le_trans (by linarith) (hR_step _))
  have hR_ge (n : ℕ) : (n : ℝ) ≤ (seq n).R := by
    induction n with
    | zero => simp [seq, pattersonSeq]
    | succ n ih => push_cast; linarith [hR_step n]
  have hf_agree (m n : ℕ) (hmn : m ≤ n) {x : ℝ} (hx : x ≤ (seq m).R) :
      (seq n).f x = (seq m).f x := by
    induction hmn with
    | refl => rfl
    | @step k hk ih =>
      have hx' : x ≤ (seq k).R := hx.trans (hR_mono hk)
      exact ((nextPattersonStep A hδ rfl hfin k (seq k)).2.2.1 x hx').trans ih
  let logh (x : ℝ) : ℝ := (seq (Nat.ceil (max x 0))).f x
  have hlogh_eq (n : ℕ) {x : ℝ} (hx : x ≤ (seq n).R) : logh x = (seq n).f x := by
    let k := Nat.ceil (max x 0)
    have hxk : x ≤ (seq k).R := (le_max_left _ _).trans ((Nat.le_ceil _).trans (hR_ge k))
    rcases le_total k n with hkn | hnk
    · exact (hf_agree k n hkn hxk).symm
    · exact hf_agree n k hnk hx
  have hlogh_bound (n : ℕ) {x y : ℝ} (hx : (seq n).R ≤ x) (hxy : x ≤ y) :
      logh y - logh x ≤ pattersonEps δ n * (y - x) := by
    obtain ⟨m, hm1, hm2⟩ : ∃ m ≥ n, y ≤ (seq m).R := by
      let m := max n (Nat.ceil (max y 0))
      refine ⟨m, le_max_left _ _, (le_max_left y 0).trans ((Nat.le_ceil _).trans ?_)⟩
      exact (le_trans (by exact_mod_cast le_max_right n (Nat.ceil (max y 0))) (hR_ge m))
    have hx' : x ≤ (seq m).R := hxy.trans hm2
    rw [hlogh_eq m hm2, hlogh_eq m hx']
    have hstep (k : ℕ) : (seq k).f y - (seq k).f x ≤
        pattersonEps δ n * (min y (seq k).R - min x (seq k).R) := by
      induction k with
      | zero =>
        have hx0 : (seq 0).R ≤ x := (hR_mono (Nat.zero_le n)).trans hx
        have hy0 : (seq 0).R ≤ y := hx0.trans hxy
        simp [min_eq_right hx0, min_eq_right hy0, (seq 0).hf_const x hx0, (seq 0).hf_const y hy0]
      | succ k ih =>
        by_cases hkn : k < n
        · have hxk : (seq (k + 1)).R ≤ x := (hR_mono hkn).trans hx
          have hyk : (seq (k + 1)).R ≤ y := hxk.trans hxy
          simp [min_eq_right hxk, min_eq_right hyk,
            (seq (k + 1)).hf_const x hxk, (seq (k + 1)).hf_const y hyk]
        · have hnk : n ≤ k := not_lt.mp hkn
          have hform := (nextPattersonStep A hδ rfl hfin k (seq k)).2.2.2.1
          change (nextPattersonStep A hδ rfl hfin k (seq k)).1.f y -
              (nextPattersonStep A hδ rfl hfin k (seq k)).1.f x ≤
              pattersonEps δ n * (min y (nextPattersonStep A hδ rfl hfin k (seq k)).1.R -
                min x (nextPattersonStep A hδ rfl hfin k (seq k)).1.R)
          rw [hform y, hform x]
          have hmin : min y (seq k).R - min x (seq k).R ≤
              min y (seq (k + 1)).R - min x (seq (k + 1)).R := by
            have hr := hR_mono (Nat.le_succ k)
            have heq (t : ℝ) : min y t - min x t = min (max (t - x) 0) (y - x) := by
              rw [min_comm y t, min_comm x t]
              exact min_sub_min_eq hxy
            rw [heq, heq]
            exact min_le_min (max_le_max (sub_le_sub_right hr x) le_rfl) le_rfl
          have heps : pattersonEps δ k ≤ pattersonEps δ n := pattersonEps_antitone δ hnk
          have hdiff_nn : 0 ≤ (min y (seq (k + 1)).R - min x (seq (k + 1)).R) -
              (min y (seq k).R - min x (seq k).R) := sub_nonneg.mpr hmin
          calc ((seq k).f y + pattersonEps δ k * (min y (seq (k + 1)).R - min y (seq k).R)) -
                ((seq k).f x + pattersonEps δ k * (min x (seq (k + 1)).R - min x (seq k).R))
              = ((seq k).f y - (seq k).f x) + pattersonEps δ k *
                  ((min y (seq (k + 1)).R - min x (seq (k + 1)).R) -
                    (min y (seq k).R - min x (seq k).R)) := by ring
            _ ≤ pattersonEps δ n * (min y (seq k).R - min x (seq k).R) +
                  pattersonEps δ n * ((min y (seq (k + 1)).R - min x (seq (k + 1)).R) -
                    (min y (seq k).R - min x (seq k).R)) :=
                add_le_add ih (mul_le_mul_of_nonneg_right heps hdiff_nn)
            _ = pattersonEps δ n * (min y (seq (k + 1)).R - min x (seq (k + 1)).R) := by ring
    refine (hstep m).trans (mul_le_mul_of_nonneg_left ?_ (pattersonEps_pos hδ n).le)
    have hxR : min x (seq m).R = x := min_eq_left hx'
    have hyR : min y (seq m).R = y := min_eq_left hm2
    rw [hxR, hyR]
  let h : ℝ → ℝ := fun x => Real.exp (logh x)
  have hpos : ∀ r, 0 < h r := fun r => Real.exp_pos _
  have hlogh_mono : Monotone logh := by
    intro x y hxy
    let m := Nat.ceil (max y 0)
    have hym : y ≤ (seq m).R := (le_max_left _ _).trans ((Nat.le_ceil _).trans (hR_ge m))
    have hxm : x ≤ (seq m).R := hxy.trans hym
    rw [hlogh_eq m hxm, hlogh_eq m hym]
    exact (seq m).hf_mono hxy
  have hmono : Monotone h := fun _ _ hxy => Real.exp_le_exp.mpr (hlogh_mono hxy)
  have hge1 : ∀ r, 1 ≤ h r := fun r => by
    have hn : 0 ≤ logh r := by
      let m := Nat.ceil (max r 0)
      have hrm : r ≤ (seq m).R := (le_max_left _ _).trans ((Nat.le_ceil _).trans (hR_ge m))
      rw [hlogh_eq m hrm]
      exact (seq m).hf_nonneg r
    simpa [h] using Real.one_le_exp hn
  have hC_bound : ∀ ε > 0, ∃ C ≥ 1, ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      h y ≤ C * Real.exp (ε * (y - x)) * h x := by
    intro ε hε
    obtain ⟨N, hN⟩ := (pattersonEps_tendsto hδ).eventually (eventually_le_nhds hε) |>.exists
    refine ⟨Real.exp (logh (seq N).R), hge1 _, fun x y _ hxy => ?_⟩
    by_cases hyN : y ≤ (seq N).R
    · have h1 : logh y ≤ logh (seq N).R := hlogh_mono hyN
      have h2 : logh (seq N).R ≤ logh (seq N).R + ε * (y - x) + logh x := by
        have hx0 : 0 ≤ logh x := by
          let m := Nat.ceil (max x 0)
          rw [hlogh_eq m ((le_max_left _ _).trans ((Nat.le_ceil _).trans (hR_ge m)))]
          exact (seq m).hf_nonneg x
        nlinarith [sub_nonneg.mpr hxy]
      calc h y = Real.exp (logh y) := rfl
        _ ≤ Real.exp (logh (seq N).R + ε * (y - x) + logh x) := Real.exp_le_exp.mpr (h1.trans h2)
        _ = Real.exp (logh (seq N).R) * Real.exp (ε * (y - x)) * h x := by
            simp [h, Real.exp_add, mul_assoc]
    · have hNy : (seq N).R < y := lt_of_not_ge hyN
      by_cases hxN : (seq N).R ≤ x
      · have hb := (hlogh_bound N hxN hxy).trans (mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr hxy))
        have hx0 : 0 ≤ logh (seq N).R := by
          rw [hlogh_eq N le_rfl]; exact (seq N).hf_nonneg _
        calc h y = Real.exp (logh y) := rfl
          _ ≤ Real.exp (logh x + ε * (y - x)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Real.exp (logh (seq N).R + ε * (y - x) + logh x) :=
              Real.exp_le_exp.mpr (by linarith)
          _ = Real.exp (logh (seq N).R) * Real.exp (ε * (y - x)) * h x := by
              simp [h, Real.exp_add, mul_assoc]
      · have hxlt : x < (seq N).R := lt_of_not_ge hxN
        have hb := (hlogh_bound N le_rfl hNy.le).trans
          (mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr hNy.le))
        have hsub : (seq N).R - x ≥ 0 := sub_nonneg.mpr hxlt.le
        have hx0 : 0 ≤ logh x := by
          let m := Nat.ceil (max x 0)
          rw [hlogh_eq m ((le_max_left _ _).trans ((Nat.le_ceil _).trans (hR_ge m)))]
          exact (seq m).hf_nonneg x
        have heq : y - (seq N).R ≤ y - x := by linarith
        calc h y = Real.exp (logh y) := rfl
          _ ≤ Real.exp (logh (seq N).R + ε * (y - (seq N).R)) := Real.exp_le_exp.mpr (by linarith)
          _ ≤ Real.exp (logh (seq N).R + ε * (y - x) + logh x) :=
              Real.exp_le_exp.mpr (by nlinarith [hε])
          _ = Real.exp (logh (seq N).R) * Real.exp (ε * (y - x)) * h x := by
              simp [h, Real.exp_add, mul_assoc]
  have hratio : ∀ t : ℝ, Tendsto (fun r => h (r + t) / h r) atTop (𝓝 1) := by
    intro t
    rw [Metric.tendsto_atTop]
    intro η hη
    have hlog_bd : ∃ R₀ : ℝ, ∀ r ≥ R₀, |logh (r + t) - logh r| ≤ Real.log (1 + min (η / 2) (1 / 2)) := by
      let δ₀ := Real.log (1 + min (η / 2) (1 / 2))
      have hδ₀ : 0 < δ₀ := Real.log_pos (by linarith [lt_min (half_pos hη) (by norm_num : (0 : ℝ) < 1 / 2)])
      let eps := δ₀ / (|t| + 1)
      obtain ⟨N, hN⟩ := (pattersonEps_tendsto hδ).eventually (eventually_le_nhds (by positivity : 0 < eps)) |>.exists
      refine ⟨(seq N).R + |t|, fun r hr => ?_⟩
      have hrN : (seq N).R ≤ r := by linarith [abs_nonneg t]
      have hrtN : (seq N).R ≤ r + t := by linarith [neg_abs_le t]
      rw [abs_le]
      have hden : (0 : ℝ) < |t| + 1 := by positivity
      have ht_abs : |t| ≤ |t| + 1 := by linarith
      have hmul_abs : eps * |t| ≤ δ₀ := by
        calc eps * |t| = δ₀ * (|t| / (|t| + 1)) := by dsimp [eps]; ring
          _ ≤ δ₀ * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr ht_abs) hδ₀.le
          _ = δ₀ := mul_one δ₀
      by_cases ht0 : 0 ≤ t
      · have hb := (@hlogh_bound N r (r + t) hrN (by linarith)).trans
          (mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ (r + t) - r))
        have hm := hlogh_mono (by linarith : r ≤ r + t)
        have hmul : eps * t ≤ δ₀ := by simpa [abs_of_nonneg ht0] using hmul_abs
        constructor <;> linarith
      · have ht0' : t < 0 := lt_of_not_ge ht0
        have hb := (@hlogh_bound N (r + t) r hrtN (by linarith)).trans
          (mul_le_mul_of_nonneg_right hN (by linarith : 0 ≤ r - (r + t)))
        have hm := hlogh_mono (by linarith : r + t ≤ r)
        have hmul : eps * (-t) ≤ δ₀ := by simpa [abs_of_neg ht0'] using hmul_abs
        constructor <;> linarith
    obtain ⟨R₀, hR₀⟩ := hlog_bd
    refine ⟨R₀, fun r hr => ?_⟩
    have hbd := hR₀ r hr
    have hr_eq : h (r + t) / h r = Real.exp (logh (r + t) - logh r) := by
      simp [h, Real.exp_sub]
    rw [Real.dist_eq, hr_eq]
    have hle1 : Real.exp (logh (r + t) - logh r) ≤ 1 + min (η / 2) (1 / 2) := by
      have := Real.exp_le_exp.mpr (abs_le.mp hbd).2
      rwa [Real.exp_log (by linarith [lt_min (half_pos hη) (by norm_num : (0 : ℝ) < 1 / 2)])] at this
    have hge1' : (1 + min (η / 2) (1 / 2))⁻¹ ≤ Real.exp (logh (r + t) - logh r) := by
      have := Real.exp_le_exp.mpr (abs_le.mp hbd).1
      rwa [Real.exp_neg, Real.exp_log (by linarith [lt_min (half_pos hη) (by norm_num : (0 : ℝ) < 1 / 2)])] at this
    have hm1 : min (η / 2) (1 / 2) ≤ η / 2 := min_le_left _ _
    have hm2 : 0 ≤ min (η / 2) (1 / 2) := le_min (half_pos hη).le (by norm_num)
    have hinv : 1 - min (η / 2) (1 / 2) ≤ (1 + min (η / 2) (1 / 2))⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (min (η / 2) (1 / 2))]
    rw [abs_lt]
    constructor <;> linarith
  have hsum_gt : ∀ s : ℝ, δ < s → Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val)) := by
    intro s hs
    let ε := (s - δ) / 2
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨C, _, hC⟩ := hC_bound ε hε
    have hs' : δ < (s + δ) / 2 := by linarith
    have hbase := (boundary_series_summable Γ A hδ hs').mul_left (C * h 0)
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun g => ?_) hbase
    have hc := hC 0 (A.radial g.val) le_rfl (A.radial_nonneg g.val)
    rw [sub_zero] at hc
    calc h (A.radial g.val) * Real.exp (-s * A.radial g.val)
        ≤ (C * Real.exp (ε * A.radial g.val) * h 0) * Real.exp (-s * A.radial g.val) :=
          mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le
      _ = (C * h 0) * Real.exp (-((s + δ) / 2) * A.radial g.val) := by
          rw [show (C * Real.exp (ε * A.radial g.val) * h 0) * Real.exp (-s * A.radial g.val) =
              (C * h 0) * (Real.exp (ε * A.radial g.val) * Real.exp (-s * A.radial g.val)) by ring,
            ← Real.exp_add]
          congr 2; dsimp [ε]; ring
  have hnot_eq : ¬ Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-δ * A.radial g.val)) := by
    intro hsum
    obtain ⟨N, hN⟩ := exists_nat_gt (∑' g : Γ, h (A.radial g.val) * Real.exp (-δ * A.radial g.val))
    let F_of := fun k : ℕ => (nextPattersonStep A hδ rfl hfin k (seq k)).2.2.2.2
    let U : Finset Γ := (Finset.range N).biUnion fun k => Classical.choose (F_of k)
    have hsum_ge : (N : ℝ) ≤ ∑ g ∈ U, h (A.radial g.val) * Real.exp (-δ * A.radial g.val) := by
      have hdisj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ)
          fun k => Classical.choose (F_of k) := by
        intro i _ j _ hij
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro g hgi hgj
        have hi := (Classical.choose_spec (F_of i)).1 g hgi
        have hj := (Classical.choose_spec (F_of j)).1 g hgj
        rcases lt_or_gt_of_ne hij with hij | hij
        · have hle : (seq (i + 1)).R ≤ (seq j).R := hR_mono (Nat.succ_le_of_lt hij)
          change (seq i).R ≤ A.radial g.val ∧ A.radial g.val < (seq (i + 1)).R at hi
          linarith
        · have hle : (seq (j + 1)).R ≤ (seq i).R := hR_mono (Nat.succ_le_of_lt hij)
          change (seq j).R ≤ A.radial g.val ∧ A.radial g.val < (seq (j + 1)).R at hj
          linarith
      have hsub : ∑ g ∈ U, h (A.radial g.val) * Real.exp (-δ * A.radial g.val) =
          ∑ k ∈ Finset.range N, ∑ g ∈ Classical.choose (F_of k),
            h (A.radial g.val) * Real.exp (-δ * A.radial g.val) :=
        Finset.sum_biUnion hdisj
      rw [hsub]
      calc (N : ℝ) = ∑ _ ∈ Finset.range N, (1 : ℝ) := by simp
        _ ≤ ∑ k ∈ Finset.range N, ∑ g ∈ Classical.choose (F_of k),
              h (A.radial g.val) * Real.exp (-δ * A.radial g.val) := by
            refine Finset.sum_le_sum fun k _ => ?_
            have hspec := Classical.choose_spec (F_of k)
            have h1 : 1 < ∑ g ∈ Classical.choose (F_of k),
                Real.exp ((seq (k + 1)).f (A.radial g.val) - δ * A.radial g.val) := hspec.2
            refine h1.le.trans_eq (Finset.sum_congr rfl fun g hg => ?_)
            have hlt : A.radial g.val < (seq (k + 1)).R := (hspec.1 g hg).2
            dsimp only [h]
            rw [hlogh_eq (k + 1) hlt.le, Real.exp_sub, div_eq_mul_inv, ← Real.exp_neg, neg_mul]
    have htsum := hsum.sum_le_tsum U (fun _ _ => by positivity)
    linarith
  exact ⟨h, hpos, hmono, hge1, hratio, hC_bound, hsum_gt, hnot_eq⟩

/-- Orbital measure on `BisectorSphere` weighted by `w : Γ → ℝ`. -/
def pattersonWeightedMeasure {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (w : Γ → ℝ) : Measure BisectorSphere :=
  ENNReal.ofReal (∑' g : Γ, w g)⁻¹ •
    Measure.sum (fun g : Γ => ENNReal.ofReal (w g) • Measure.dirac (A.left g.val))

private lemma subgroup_countable_of_fin {Γ : Subgroup BisectorSL2}
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite) :
    Countable Γ := by
  have hcov : (Γ : Set BisectorSL2) ⊆ ⋃ n : ℕ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < n} := by
    intro g hg
    obtain ⟨n, hn⟩ := exists_nat_gt (bisectorFrobeniusSq g)
    exact Set.mem_iUnion.mpr ⟨n, hg, hn⟩
  have hc : (⋃ n : ℕ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < n}).Countable :=
    Set.countable_iUnion fun n => (hfin n).countable
  exact (hc.mono hcov).to_subtype

/-- `pattersonWeightedMeasure` is a probability measure whenever weights are nonnegative,
summable, and have positive total sum. -/
theorem pattersonWeightedMeasure_isProbability {Γ : Subgroup BisectorSL2} [Countable Γ]
    (A : BisectorCartan) {w : Γ → ℝ} (hw : ∀ g, 0 ≤ w g) (hsum : Summable w)
    (hpos : 0 < ∑' g : Γ, w g) :
    IsProbabilityMeasure (pattersonWeightedMeasure A w) := by
  refine ⟨?_⟩
  rw [pattersonWeightedMeasure, smul_apply, smul_eq_mul, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, Measure.dirac_apply' _ MeasurableSet.univ,
    Set.indicator_univ, Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg hw hsum, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Probability measure on `BisectorSphere` weighted by `w : Γ → ℝ`. -/
def pattersonWeightedProbability {Γ : Subgroup BisectorSL2} [Countable Γ] (A : BisectorCartan)
    (w : Γ → ℝ) (hw : ∀ g, 0 ≤ w g) (hsum : Summable w) (hpos : 0 < ∑' g : Γ, w g) :
    ProbabilityMeasure BisectorSphere :=
  ⟨pattersonWeightedMeasure A w, pattersonWeightedMeasure_isProbability A hw hsum hpos⟩

private lemma pattersonWeightedProbability_integral_nonneg {Γ : Subgroup BisectorSL2} [Countable Γ]
    (A : BisectorCartan) {w : Γ → ℝ} (hw : ∀ g, 0 ≤ w g) (hsum : Summable w)
    (hpos : 0 < ∑' g : Γ, w g) (f : BisectorSphere → ℝ) (hf_cont : Continuous f)
    (hf_nn : ∀ x, 0 ≤ f x) :
    ∫ x, f x ∂(pattersonWeightedProbability A w hw hsum hpos : Measure BisectorSphere) =
      (∑' g : Γ, w g)⁻¹ * ∑' g : Γ, w g * f (A.left g.val) := by
  let μ := (pattersonWeightedProbability A w hw hsum hpos : Measure BisectorSphere)
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : BisectorSphere, f x ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set BisectorSphere)).exists_isMaxOn
      ⟨A.left (1 : Γ), Set.mem_univ _⟩ hf_cont.continuousOn
    exact ⟨f x₀, hf_nn x₀, fun x => hx₀ (Set.mem_univ x)⟩
  obtain ⟨M, _, hM⟩ := hbdd
  have hsum_wf : Summable (fun g : Γ => w g * f (A.left g.val)) :=
    (hsum.mul_left M).of_nonneg_of_le (fun g => mul_nonneg (hw g) (hf_nn _))
      fun g => by rw [mul_comm M]; exact mul_le_mul_of_nonneg_left (hM _) (hw g)
  have hlint : ∫⁻ x, ENNReal.ofReal (f x) ∂μ =
      ENNReal.ofReal ((∑' g : Γ, w g)⁻¹ * ∑' g : Γ, w g * f (A.left g.val)) := by
    have hμ : μ = ENNReal.ofReal (∑' g : Γ, w g)⁻¹ •
        Measure.sum (fun g : Γ => ENNReal.ofReal (w g) • Measure.dirac (A.left g.val)) := rfl
    rw [hμ, lintegral_smul_measure, lintegral_sum_measure]
    have hterm (g : Γ) : ∫⁻ x, ENNReal.ofReal (f x) ∂(ENNReal.ofReal (w g) • Measure.dirac (A.left g.val)) =
        ENNReal.ofReal (w g * f (A.left g.val)) := by
      rw [lintegral_smul_measure, lintegral_dirac' _ (hf_cont.measurable.ennreal_ofReal),
        smul_eq_mul, ← ENNReal.ofReal_mul (hw g)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun g => mul_nonneg (hw g) (hf_nn _)) hsum_wf,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)]
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hf_nn) hf_cont.aestronglyMeasurable, hlint,
    ENNReal.toReal_ofReal (mul_nonneg (inv_nonneg.mpr hpos.le) (tsum_nonneg fun g =>
      mul_nonneg (hw g) (hf_nn _)))]

/-- Expectation formula for `pattersonWeightedProbability`. -/
theorem pattersonWeightedProbability_integral {Γ : Subgroup BisectorSL2} [Countable Γ]
    (A : BisectorCartan) {w : Γ → ℝ} (hw : ∀ g, 0 ≤ w g) (hsum : Summable w)
    (hpos : 0 < ∑' g : Γ, w g) (φ : BisectorSphere → ℝ) (hφ : Continuous φ) :
    ∫ x, φ x ∂(pattersonWeightedProbability A w hw hsum hpos : Measure BisectorSphere) =
      (∑' g : Γ, w g)⁻¹ * ∑' g : Γ, w g * φ (A.left g.val) := by
  let μ := (pattersonWeightedProbability A w hw hsum hpos : Measure BisectorSphere)
  let fp : BisectorSphere → ℝ := fun x => max (φ x) 0
  let fm : BisectorSphere → ℝ := fun x => max (-φ x) 0
  have hfp_c : Continuous fp := hφ.max continuous_const
  have hfm_c : Continuous fm := hφ.neg.max continuous_const
  have hfp_nn (x : BisectorSphere) : 0 ≤ fp x := le_max_right _ _
  have hfm_nn (x : BisectorSphere) : 0 ≤ fm x := le_max_right _ _
  have heq_f : φ = fun x => fp x - fm x := by
    ext x; dsimp [fp, fm]
    rcases le_total (φ x) 0 with hx | hx <;> simp [hx]
  have hbdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : BisectorSphere, |φ x| ≤ M := by
    obtain ⟨x₀, _, hx₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set BisectorSphere)).exists_isMaxOn
      ⟨A.left (1 : Γ), Set.mem_univ _⟩ hφ.abs.continuousOn
    exact ⟨|φ x₀|, abs_nonneg _, fun x => hx₀ (Set.mem_univ x)⟩
  obtain ⟨M, hM0, hM⟩ := hbdd
  have hsp : Summable (fun g : Γ => w g * fp (A.left g.val)) :=
    (hsum.mul_left M).of_nonneg_of_le (fun g => mul_nonneg (hw g) (hfp_nn _))
      fun g => by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (max_le ((le_abs_self _).trans (hM _)) hM0) (hw g)
  have hsm : Summable (fun g : Γ => w g * fm (A.left g.val)) :=
    (hsum.mul_left M).of_nonneg_of_le (fun g => mul_nonneg (hw g) (hfm_nn _))
      fun g => by
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (max_le ((neg_le_abs _).trans (hM _)) hM0) (hw g)
  have hip : Integrable fp μ := hfp_c.integrable_of_hasCompactSupport (.of_compactSpace _)
  have him : Integrable fm μ := hfm_c.integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [heq_f, integral_sub hip him,
    pattersonWeightedProbability_integral_nonneg A hw hsum hpos fp hfp_c hfp_nn,
    pattersonWeightedProbability_integral_nonneg A hw hsum hpos fm hfm_c hfm_nn,
    ← mul_sub, ← hsp.tsum_sub hsm]
  congr 1
  refine tsum_congr fun g => by ring

/-- Patterson conformal probability data built from `exists_patterson_weight_subgroup`. -/
structure PattersonData (Γ : Subgroup BisectorSL2) (A : BisectorCartan) where
  h : ℝ → ℝ
  U : Filter ℝ
  ν₀ : ProbabilityMeasure BisectorSphere
  hU_ne : U.NeBot
  hU_le : U ≤ 𝓝[>] (bisectorCriticalExponent Γ A)
  h_pos : ∀ r, 0 < h r
  h_mono : Monotone h
  h_ge1 : ∀ r, 1 ≤ h r
  h_ratio : ∀ t : ℝ, Tendsto (fun r => h (r + t) / h r) atTop (𝓝 1)
  h_C : ∀ ε > 0, ∃ C ≥ 1, ∀ x y : ℝ, 0 ≤ x → x ≤ y → h y ≤ C * Real.exp (ε * (y - x)) * h x
  h_sum : ∀ s : ℝ, bisectorCriticalExponent Γ A < s →
    Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val))
  h_div : ¬ Summable (fun g : Γ => h (A.radial g.val) *
    Real.exp (-bisectorCriticalExponent Γ A * A.radial g.val))
  h_tendsto : ∀ φ : BoundedContinuousFunction BisectorSphere ℝ,
    Tendsto (fun s => (∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val))⁻¹ *
      ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val) * φ (A.left g.val))
      U (𝓝 (∫ x, φ x ∂(ν₀ : Measure BisectorSphere)))
  h_conf : boundaryAngularConformal Γ (bisectorCriticalExponent Γ A) ν₀
  h_supp : (ν₀ : Measure BisectorSphere).support ⊆ boundaryAngularLimitSet Γ A

private lemma patterson_sum_tendsto {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r) (δ : ℝ) (U : Filter ℝ) (hU_le : U ≤ 𝓝[>] δ)
    (hsum : ∀ s : ℝ, δ < s → Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val)))
    (hdiv : ¬ Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-δ * A.radial g.val))) :
    Tendsto (fun s => ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val)) U atTop := by
  let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  have hw_nn (s : ℝ) (g : Γ) : 0 ≤ w s g := mul_nonneg (hpos _).le (Real.exp_pos _).le
  rw [tendsto_atTop]
  intro M
  have hex : ∃ S : Finset Γ, M + 1 < ∑ g ∈ S, w δ g := by
    by_contra! hle
    exact hdiv (summable_of_sum_le (hw_nn δ) hle)
  obtain ⟨S, hS⟩ := hex
  have hcont : Continuous (fun s : ℝ => ∑ g ∈ S, w s g) := by
    refine continuous_finsetSum S fun g _ => ?_
    exact continuous_const.mul (Real.continuous_exp.comp ((continuous_neg).mul continuous_const))
  have hnhds : ∀ᶠ s in 𝓝 δ, M < ∑ g ∈ S, w s g :=
    (hcont.tendsto δ).eventually (eventually_gt_nhds (by linarith : M < ∑ g ∈ S, w δ g))
  have hU_nhds : U ≤ 𝓝 δ := hU_le.trans nhdsWithin_le_nhds
  have hgt : ∀ᶠ s in U, δ < s := hU_le self_mem_nhdsWithin
  refine (hgt.and (hU_nhds hnhds)).mono fun s ⟨hsδ, hsM⟩ => ?_
  exact hsM.le.trans ((hsum s hsδ).sum_le_tsum S (fun _ _ => hw_nn s _))

private lemma patterson_norm_bounds {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r)
    (hC : ∀ ε > 0, ∃ C ≥ 1, ∀ x y : ℝ, 0 ≤ x → x ≤ y → h y ≤ C * Real.exp (ε * (y - x)) * h x)
    {δ : ℝ} (hδ : 0 < δ) (U : Filter ℝ) (hU_le : U ≤ 𝓝[>] δ)
    (hsum : ∀ s : ℝ, δ < s → Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val)))
    (hZ_top : Tendsto (fun s => ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val)) U atTop) :
    ∃ (c₀ : ℝ), 0 < c₀ ∧
      let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
      let wn : ℝ → Γ → ℝ := fun s g => c₀⁻¹ * w s g
      (∀ᶠ s in U, Summable (wn s)) ∧
      (∀ᶠ s in U, ∀ g : Γ, 0 ≤ wn s g ∧ wn s g ≤ 1) ∧
      Tendsto (fun s => ∑' g : Γ, wn s g) U atTop ∧
      (∀ (f : ℝ → Γ → ℝ) (s : ℝ), δ < s →
        (∑' g : Γ, wn s g * f s g) / ∑' g : Γ, wn s g =
          (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g * f s g) := by
  obtain ⟨C₀, hC₀_ge1, hC₀_bd⟩ := hC (δ / 2) (half_pos hδ)
  let c₀ := C₀ * h 0
  have hc₀_pos : 0 < c₀ := mul_pos (by linarith) (hpos 0)
  let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  let wn : ℝ → Γ → ℝ := fun s g => c₀⁻¹ * w s g
  have hgt : ∀ᶠ s in U, δ < s := hU_le self_mem_nhdsWithin
  refine ⟨c₀, hc₀_pos, ?_, ?_, ?_, ?_⟩
  · exact hgt.mono fun s hs => (hsum s hs).mul_left c₀⁻¹
  · refine hgt.mono fun s hs g =>
      ⟨mul_nonneg (inv_nonneg.mpr hc₀_pos.le) (mul_nonneg (hpos _).le (Real.exp_pos _).le), ?_⟩
    have hbd := hC₀_bd 0 (A.radial g.val) le_rfl (A.radial_nonneg g.val)
    rw [sub_zero] at hbd
    have hexp : Real.exp ((δ / 2) * A.radial g.val) * Real.exp (-s * A.radial g.val) ≤ 1 := by
      rw [← Real.exp_add]
      exact Real.exp_le_one_iff.mpr (by nlinarith [A.radial_nonneg g.val])
    have hw_le : w s g ≤ c₀ := by
      calc w s g = h (A.radial g.val) * Real.exp (-s * A.radial g.val) := rfl
        _ ≤ (C₀ * Real.exp ((δ / 2) * A.radial g.val) * h 0) * Real.exp (-s * A.radial g.val) :=
            mul_le_mul_of_nonneg_right hbd (Real.exp_pos _).le
        _ = c₀ * (Real.exp ((δ / 2) * A.radial g.val) * Real.exp (-s * A.radial g.val)) := by
            dsimp [c₀]; ring
        _ ≤ c₀ * 1 := mul_le_mul_of_nonneg_left hexp hc₀_pos.le
        _ = c₀ := mul_one c₀
    change wn s g ≤ 1
    rw [show wn s g = w s g / c₀ by dsimp [wn]; ring, div_le_one hc₀_pos]
    exact hw_le
  · have heq : (fun s => ∑' g : Γ, wn s g) = fun s => c₀⁻¹ * ∑' g : Γ, w s g := by
      funext s; exact tsum_mul_left
    rw [heq]
    exact Tendsto.const_mul_atTop (inv_pos.mpr hc₀_pos) hZ_top
  · intro f s hs
    have heq1 : ∑' g : Γ, wn s g * f s g = c₀⁻¹ * ∑' g : Γ, w s g * f s g := by
      rw [← tsum_mul_left]; refine tsum_congr fun g => by dsimp [wn]; ring
    have heq2 : ∑' g : Γ, wn s g = c₀⁻¹ * ∑' g : Γ, w s g := tsum_mul_left
    have hc₀_ne : c₀⁻¹ ≠ 0 := inv_ne_zero hc₀_pos.ne'
    rw [heq1, heq2, mul_div_mul_left _ _ hc₀_ne, div_eq_mul_inv, mul_comm]

private lemma patterson_hratio_shift {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r) (hmono : Monotone h)
    (hratio : ∀ t : ℝ, Tendsto (fun r => h (r + t) / h r) atTop (𝓝 1)) (u : Γ) :
    Tendsto (fun g : Γ => h (A.radial (u⁻¹ * g).val) / h (A.radial g.val)) cofinite (𝓝 1) := by
  have hrad_top : Tendsto (fun g : Γ => A.radial g.val) cofinite atTop := by
    rw [tendsto_atTop]
    intro T
    rw [Filter.eventually_cofinite]
    exact (boundary_radial_finite Γ A hfin T).subset fun g hg => not_le.mp hg |>.le
  let M_u := max (Real.log (2 * bisectorFrobeniusSq u⁻¹.val))
    (Real.log (2 * bisectorFrobeniusSq u.val))
  have hlo_r (g : Γ) : A.radial g.val + (-M_u) ≤ A.radial (u⁻¹ * g).val := by
    have hb := boundary_radial_mul_le A u.val (u⁻¹ * g).val
    have heq : u.val * (u⁻¹ * g).val = g.val := by
      change ((u * (u⁻¹ * g) : Γ) : BisectorSL2) = g.val; rw [mul_inv_cancel_left]
    rw [heq] at hb
    linarith [le_max_right (Real.log (2 * bisectorFrobeniusSq u⁻¹.val))
      (Real.log (2 * bisectorFrobeniusSq u.val))]
  have hhi_r (g : Γ) : A.radial (u⁻¹ * g).val ≤ A.radial g.val + M_u := by
    have hb := boundary_radial_mul_le A u⁻¹.val g.val
    have heq : (u⁻¹).val * g.val = (u⁻¹ * g).val := rfl
    rw [heq] at hb
    linarith [le_max_left (Real.log (2 * bisectorFrobeniusSq u⁻¹.val))
      (Real.log (2 * bisectorFrobeniusSq u.val))]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((hratio (-M_u)).comp hrad_top) ((hratio M_u).comp hrad_top)
    (fun g => div_le_div_of_nonneg_right (hmono (hlo_r g)) (hpos _).le)
    (fun g => div_le_div_of_nonneg_right (hmono (hhi_r g)) (hpos _).le)

private lemma patterson_transport_err {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r)
    (hC : ∀ ε > 0, ∃ C ≥ 1, ∀ x y : ℝ, 0 ≤ x → x ≤ y → h y ≤ C * Real.exp (ε * (y - x)) * h x)
    {δ : ℝ} (hδ : 0 < δ) (U : Filter ℝ) (hU_le : U ≤ 𝓝[>] δ)
    (hsum : ∀ s : ℝ, δ < s → Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val)))
    (hZ_top : Tendsto (fun s => ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val)) U atTop)
    (u : Γ) (φ : BoundedContinuousFunction BisectorMatrix ℝ) :
    let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
    Tendsto (fun s => (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g *
      (φ (boundaryProjectorAction u.val (spinLine (A.left g.val))) - φ (spinLine (A.left (u * g).val))))
      U (𝓝 0) := by
  obtain ⟨c₀, _, hwn_sum, hwn_bd, hwn_top, hwn_ratio⟩ :=
    patterson_norm_bounds A h hpos hC hδ U hU_le hsum hZ_top
  let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  let wn : ℝ → Γ → ℝ := fun s g => c₀⁻¹ * w s g
  let f₁ : ℝ → Γ → ℝ := fun _ g =>
    φ (boundaryProjectorAction u.val (spinLine (A.left g.val))) - φ (spinLine (A.left (u * g).val))
  have hK : IsCompact ((Set.range fun z : BisectorSphere => boundaryProjectorAction u.val (spinLine z)) ∪
      Set.range (spinLine : BisectorSphere → BisectorMatrix)) :=
    (isCompact_range (continuous_iff_continuousAt.mpr fun z =>
      (boundary_projector_action_continuousAt_line u.val z).comp
        boundary_spinLine_continuous.continuousAt)).union
      (isCompact_range boundary_spinLine_continuous)
  have hud : Tendsto (fun g : Γ => dist (φ (boundaryProjectorAction u.val (spinLine (A.left g.val))))
      (φ (spinLine (A.left (u * g).val)))) cofinite (𝓝 0) :=
    boundary_uniform_distance_limit hK φ (fun x _ => φ.continuous.continuousAt)
      (fun g : Γ => boundaryProjectorAction u.val (spinLine (A.left g.val)))
      (fun g : Γ => spinLine (A.left (u * g).val))
      (fun g => Or.inl ⟨A.left g.val, rfl⟩) (boundary_projector_transport_error Γ A hfin u)
  have hf₁_lim : Tendsto (Function.uncurry f₁) (U ×ˢ cofinite) (𝓝 0) := by
    have hg_lim : Tendsto (fun g : Γ => f₁ 0 g) cofinite (𝓝 0) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact hud.congr fun g => by simp [f₁, Real.dist_eq, dist_zero_right]
    exact hg_lim.comp tendsto_snd
  have hf₁_bd : ∀ g : Γ, ∃ B, ∀ᶠ s in U, |f₁ s g| ≤ B := fun g =>
    ⟨‖φ‖ + ‖φ‖, Eventually.of_forall fun _ =>
      (abs_sub _ _).trans (add_le_add (φ.norm_coe_le_norm _) (φ.norm_coe_le_norm _))⟩
  have hgt : ∀ᶠ s in U, δ < s := hU_le self_mem_nhdsWithin
  exact (orbital_average_error wn f₁ hwn_sum hwn_bd hwn_top hf₁_bd hf₁_lim).congr'
    (hgt.mono fun s hs => hwn_ratio f₁ s hs)

private lemma patterson_multiplier_lim {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r) (hmono : Monotone h)
    (hratio : ∀ t : ℝ, Tendsto (fun r => h (r + t) / h r) atTop (𝓝 1))
    {δ : ℝ} (U : Filter ℝ) (hU_le : U ≤ 𝓝[>] δ)
    (u : Γ) (φ : BoundedContinuousFunction BisectorMatrix ℝ)
    (M_P : ℝ) (hMP : ∀ z : BisectorSphere, |psKernel δ (boundaryShiftPoint u.val) z.val| ≤ M_P) :
    let f₂ : ℝ → Γ → ℝ := fun s g =>
      ((h (A.radial (u⁻¹ * g).val) / h (A.radial g.val)) *
          boundaryShiftRatio A u.val g.val ^ (-s) -
        psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val) * φ (spinLine (A.left g.val))
    Tendsto (Function.uncurry f₂) (U ×ˢ cofinite) (𝓝 0) := by
  have h_hratio := patterson_hratio_shift A hfin h hpos hmono hratio u
  have hpm := boundary_poisson_multiplier_limit Γ A hfin u
    (tendsto_id.mono_left (hU_le.trans nhdsWithin_le_nhds))
  have hA1 : Tendsto (fun q : ℝ × Γ => h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val) - 1)
      (U ×ˢ cofinite) (𝓝 0) := by
    have h1 : Tendsto (fun q : ℝ × Γ => h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val) - 1)
        (U ×ˢ cofinite) (𝓝 (1 - 1)) :=
      (h_hratio.comp tendsto_snd).sub tendsto_const_nhds
    rwa [sub_self] at h1
  have hAP : Tendsto (fun q : ℝ × Γ => (h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val) - 1) *
      psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val) (U ×ˢ cofinite) (𝓝 0) := by
    have hlim : Tendsto (fun q : ℝ × Γ => ‖h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val) - 1‖ * M_P)
        (U ×ˢ cofinite) (𝓝 0) := by
      simpa using hA1.norm.mul_const M_P
    refine squeeze_zero_norm (fun q => ?_) hlim
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hMP _) (abs_nonneg _)
  have hmain : Tendsto (fun q : ℝ × Γ =>
      (h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val)) *
        boundaryShiftRatio A u.val q.2.val ^ (-q.1) -
      psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val) (U ×ˢ cofinite) (𝓝 0) := by
    have hid (q : ℝ × Γ) :
        (h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val)) *
          boundaryShiftRatio A u.val q.2.val ^ (-q.1) -
        psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val =
        (h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val) - 1) *
          (boundaryShiftRatio A u.val q.2.val ^ (-q.1) -
            psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val) +
        (h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val) - 1) *
          psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val +
        (boundaryShiftRatio A u.val q.2.val ^ (-q.1) -
          psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val) := by ring
    simp_rw [hid]
    simpa using ((hA1.mul hpm).add hAP).add hpm
  have hlim2 : Tendsto (fun q : ℝ × Γ => ‖(h (A.radial (u⁻¹ * q.2).val) / h (A.radial q.2.val)) *
      boundaryShiftRatio A u.val q.2.val ^ (-q.1) -
      psKernel δ (boundaryShiftPoint u.val) (A.left q.2.val).val‖ * ‖φ‖) (U ×ˢ cofinite) (𝓝 0) := by
    simpa using hmain.norm.mul_const ‖φ‖
  refine squeeze_zero_norm (fun q => ?_) hlim2
  rw [Real.norm_eq_abs]
  dsimp only [Function.uncurry]
  rw [abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (abs_nonneg _)

private lemma patterson_multiplier_err {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r) (hmono : Monotone h)
    (hratio : ∀ t : ℝ, Tendsto (fun r => h (r + t) / h r) atTop (𝓝 1))
    (hC : ∀ ε > 0, ∃ C ≥ 1, ∀ x y : ℝ, 0 ≤ x → x ≤ y → h y ≤ C * Real.exp (ε * (y - x)) * h x)
    {δ : ℝ} (hδ : 0 < δ) (U : Filter ℝ) (hU_le : U ≤ 𝓝[>] δ)
    (hsum : ∀ s : ℝ, δ < s → Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val)))
    (hZ_top : Tendsto (fun s => ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val)) U atTop)
    (u : Γ) (φ : BoundedContinuousFunction BisectorMatrix ℝ) :
    let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
    Tendsto (fun s => (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g *
      (((h (A.radial (u⁻¹ * g).val) / h (A.radial g.val)) *
          boundaryShiftRatio A u.val g.val ^ (-s) -
        psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val) * φ (spinLine (A.left g.val))))
      U (𝓝 0) := by
  obtain ⟨c₀, _, hwn_sum, hwn_bd, hwn_top, hwn_ratio⟩ :=
    patterson_norm_bounds A h hpos hC hδ U hU_le hsum hZ_top
  let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  let wn : ℝ → Γ → ℝ := fun s g => c₀⁻¹ * w s g
  have hp_mem : boundaryShiftPoint u.val ∈ bkH3 :=
    bkH3Act_mem u.val (show ((0 : ℂ), (1 : ℝ)) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  obtain ⟨z₀, _, hz₀⟩ := (isCompact_univ : IsCompact (Set.univ : Set BisectorSphere)).exists_isMaxOn
    ⟨A.left (1 : Γ), Set.mem_univ _⟩ (boundary_poisson_continuous δ _ hp_mem).abs.continuousOn
  let M_P := |psKernel δ (boundaryShiftPoint u.val) z₀.val|
  have hMP0 : 0 ≤ M_P := abs_nonneg _
  have hMP (z : BisectorSphere) : |psKernel δ (boundaryShiftPoint u.val) z.val| ≤ M_P :=
    hz₀ (Set.mem_univ z)
  let f₂ : ℝ → Γ → ℝ := fun s g =>
    ((h (A.radial (u⁻¹ * g).val) / h (A.radial g.val)) *
        boundaryShiftRatio A u.val g.val ^ (-s) -
      psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val) * φ (spinLine (A.left g.val))
  have hf₂_lim := patterson_multiplier_lim A hfin h hpos hmono hratio U hU_le u φ M_P hMP
  have hgt : ∀ᶠ s in U, δ < s := hU_le self_mem_nhdsWithin
  have hf₂_bd : ∀ g : Γ, ∃ B, ∀ᶠ s in U, |f₂ s g| ≤ B := by
    intro g
    let b := boundaryShiftRatio A u.val g.val
    have hb : 0 < b := Real.exp_pos _
    let B := (h (A.radial (u⁻¹ * g).val) / h (A.radial g.val) * (1 + b ^ (-2 * δ)) + M_P) * ‖φ‖
    have hlt2 : ∀ᶠ s in U, s < 2 * δ :=
      (hU_le.trans nhdsWithin_le_nhds) (eventually_lt_nhds (by linarith [hδ]))
    refine ⟨B, (hgt.and hlt2).mono fun s ⟨hs1, hs2⟩ => ?_⟩
    have hr_le : b ^ (-s) ≤ 1 + b ^ (-2 * δ) := by
      rcases le_total b 1 with hb1 | hb1
      · linarith [Real.rpow_le_rpow_of_exponent_ge hb hb1 (by linarith : -2 * δ ≤ -s),
          Real.rpow_nonneg hb.le (-2 * δ)]
      · linarith [Real.rpow_le_one_of_one_le_of_nonpos hb1 (by linarith : -s ≤ 0),
          Real.rpow_nonneg hb.le (-2 * δ)]
    have hfirst : |h (A.radial (u⁻¹ * g).val) / h (A.radial g.val) * b ^ (-s) -
        psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val| ≤
        h (A.radial (u⁻¹ * g).val) / h (A.radial g.val) * (1 + b ^ (-2 * δ)) + M_P := by
      refine (abs_sub _ _).trans (add_le_add ?_ (hMP _))
      rw [abs_of_nonneg (mul_nonneg (div_nonneg (hpos _).le (hpos _).le) (Real.rpow_nonneg hb.le _))]
      exact mul_le_mul_of_nonneg_left hr_le (div_nonneg (hpos _).le (hpos _).le)
    rw [show |f₂ s g| = |h (A.radial (u⁻¹ * g).val) / h (A.radial g.val) * b ^ (-s) -
        psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val| * |φ (spinLine (A.left g.val))|
      from abs_mul _ _]
    exact mul_le_mul hfirst (φ.norm_coe_le_norm _) (abs_nonneg _)
      (add_nonneg (mul_nonneg (div_nonneg (hpos _).le (hpos _).le) (by positivity)) hMP0)
  exact (orbital_average_error wn f₂ hwn_sum hwn_bd hwn_top hf₂_bd hf₂_lim).congr'
    (hgt.mono fun s hs => hwn_ratio f₂ s hs)

private lemma patterson_cluster_conformal {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r) (hmono : Monotone h)
    (hratio : ∀ t : ℝ, Tendsto (fun r => h (r + t) / h r) atTop (𝓝 1))
    (hC : ∀ ε > 0, ∃ C ≥ 1, ∀ x y : ℝ, 0 ≤ x → x ≤ y → h y ≤ C * Real.exp (ε * (y - x)) * h x)
    {δ : ℝ} (hδ : 0 < δ) (U : Filter ℝ) (hU_ne : U.NeBot) (hU_le : U ≤ 𝓝[>] δ)
    (hsum : ∀ s : ℝ, δ < s → Summable (fun g : Γ => h (A.radial g.val) * Real.exp (-s * A.radial g.val)))
    (hZ_top : Tendsto (fun s => ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val)) U atTop)
    (ν₀ : Measure BisectorSphere)
    (h_tendsto : ∀ φ : BoundedContinuousFunction BisectorSphere ℝ,
      Tendsto (fun s => (∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val))⁻¹ *
        ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val) * φ (A.left g.val))
        U (𝓝 (∫ x, φ x ∂ν₀))) :
    boundaryAngularConformal Γ δ ν₀ := by
  let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  have hw_nn (s : ℝ) (g : Γ) : 0 ≤ w s g := mul_nonneg (hpos _).le (Real.exp_pos _).le
  intro u φ
  let φ₁ : BoundedContinuousFunction BisectorSphere ℝ :=
    BoundedContinuousFunction.mkOfCompact ⟨fun z => φ (boundaryProjectorAction u.val (spinLine z)),
      continuous_iff_continuousAt.mpr fun z =>
        φ.continuous.continuousAt.comp ((boundary_projector_action_continuousAt_line u.val z).comp
          boundary_spinLine_continuous.continuousAt)⟩
  have hLHS := h_tendsto φ₁
  have hf₁ := patterson_transport_err A hfin h hpos hC hδ U hU_le hsum hZ_top u φ
  have hgt : ∀ᶠ s in U, δ < s := hU_le self_mem_nhdsWithin
  have hM_lim : Tendsto (fun s => (∑' g : Γ, w s g)⁻¹ *
      ∑' g : Γ, w s g * φ (spinLine (A.left (u * g).val)))
      U (𝓝 (∫ z, φ (boundaryProjectorAction u.val (spinLine z)) ∂ν₀)) := by
    have hsub := hLHS.sub hf₁
    rw [sub_zero] at hsub
    refine hsub.congr' (hgt.mono fun s hs => ?_)
    have hS1 : Summable (fun g : Γ => w s g * φ (boundaryProjectorAction u.val (spinLine (A.left g.val)))) :=
      ((hsum s hs).mul_left ‖φ‖).of_norm_bounded fun g => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s g), mul_comm ‖φ‖]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (hw_nn s g)
    have hS2 : Summable (fun g : Γ => w s g * φ (spinLine (A.left (u * g).val))) :=
      ((hsum s hs).mul_left ‖φ‖).of_norm_bounded fun g => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s g), mul_comm ‖φ‖]
        exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (hw_nn s g)
    have hS12 : Summable (fun g : Γ => w s g *
        (φ (boundaryProjectorAction u.val (spinLine (A.left g.val))) - φ (spinLine (A.left (u * g).val)))) :=
      (hS1.sub hS2).congr fun g => by ring
    change (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g * φ (boundaryProjectorAction u.val (spinLine (A.left g.val))) -
        (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g *
          (φ (boundaryProjectorAction u.val (spinLine (A.left g.val))) - φ (spinLine (A.left (u * g).val))) =
      (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g * φ (spinLine (A.left (u * g).val))
    rw [← mul_sub, ← hS1.tsum_sub hS12]
    exact congrArg _ (tsum_congr fun g => by ring)
  have hp_mem : boundaryShiftPoint u.val ∈ bkH3 :=
    bkH3Act_mem u.val (show ((0 : ℂ), (1 : ℝ)) ∈ bkH3 by change (0 : ℝ) < 1; norm_num)
  let φ₂ : BoundedContinuousFunction BisectorSphere ℝ :=
    BoundedContinuousFunction.mkOfCompact
      ⟨fun z => psKernel δ (boundaryShiftPoint u.val) z.val * φ (spinLine z),
        (boundary_poisson_continuous δ _ hp_mem).mul (φ.continuous.comp boundary_spinLine_continuous)⟩
  have hRHS := h_tendsto φ₂
  have hf₂ := patterson_multiplier_err A hfin h hpos hmono hratio hC hδ U hU_le hsum hZ_top u φ
  have hM_eq_R : Tendsto (fun s => (∑' g : Γ, w s g)⁻¹ *
      ∑' g : Γ, w s g * φ (spinLine (A.left (u * g).val)))
      U (𝓝 (∫ z, psKernel δ (boundaryShiftPoint u.val) z.val * φ (spinLine z) ∂ν₀)) := by
    have hadd := hRHS.add hf₂
    rw [add_zero] at hadd
    refine hadd.congr' (hgt.mono fun s hs => ?_)
    have heq_idx : ∑' g : Γ, w s g * φ (spinLine (A.left (u * g).val)) =
        ∑' g : Γ, w s (u⁻¹ * g) * φ (spinLine (A.left g.val)) := by
      refine (Equiv.tsum_eq (Equiv.mulLeft u⁻¹) fun g =>
        w s g * φ (spinLine (A.left (u * g).val))).symm.trans (tsum_congr fun g => ?_)
      change w s (u⁻¹ * g) * φ (spinLine (A.left (u * (u⁻¹ * g)).val)) = _
      rw [mul_inv_cancel_left]
    have hdiv_r (g : Γ) : w s g * ((h (A.radial (u⁻¹ * g).val) / h (A.radial g.val)) *
        boundaryShiftRatio A u.val g.val ^ (-s)) = w s (u⁻¹ * g) := by
      have hpow : boundaryShiftRatio A u.val g.val ^ (-s) =
          Real.exp (-s * (A.radial (u⁻¹ * g).val - A.radial g.val)) := by
        change (Real.exp (A.radial (u⁻¹ * g).val - A.radial g.val)) ^ (-s) = _
        rw [← Real.exp_mul, mul_comm (-s)]
      rw [hpow]
      change (h (A.radial g.val) * Real.exp (-s * A.radial g.val)) *
          (h (A.radial (u⁻¹ * g).val) / h (A.radial g.val) *
            Real.exp (-s * (A.radial (u⁻¹ * g).val - A.radial g.val))) =
        h (A.radial (u⁻¹ * g).val) * Real.exp (-s * A.radial (u⁻¹ * g).val)
      rw [show (h (A.radial g.val) * Real.exp (-s * A.radial g.val)) *
          (h (A.radial (u⁻¹ * g).val) / h (A.radial g.val) *
            Real.exp (-s * (A.radial (u⁻¹ * g).val - A.radial g.val))) =
          (h (A.radial g.val) * (h (A.radial (u⁻¹ * g).val) / h (A.radial g.val))) *
          (Real.exp (-s * A.radial g.val) * Real.exp (-s * (A.radial (u⁻¹ * g).val - A.radial g.val))) by ring,
        mul_div_cancel₀ _ (hpos _).ne', ← Real.exp_add]
      congr 2; ring
    have hS1 : Summable (fun g : Γ => w s g *
        (psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val * φ (spinLine (A.left g.val)))) :=
      ((hsum s hs).mul_left ‖φ₂‖).of_norm_bounded fun g => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s g), mul_comm ‖φ₂‖]
        exact mul_le_mul_of_nonneg_left (φ₂.norm_coe_le_norm _) (hw_nn s g)
    have hS_re : Summable (fun g : Γ => w s (u⁻¹ * g) * φ (spinLine (A.left g.val))) := by
      refine (Equiv.summable_iff (Equiv.mulLeft u)).mp ?_
      have hS_ug : Summable (fun g : Γ => w s g * φ (spinLine (A.left (u * g).val))) :=
        ((hsum s hs).mul_left ‖φ‖).of_norm_bounded fun g => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn s g), mul_comm ‖φ‖]
          exact mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm _) (hw_nn s g)
      refine hS_ug.congr fun g => ?_
      change w s g * φ (spinLine (A.left (u * g).val)) =
        w s (u⁻¹ * (u * g)) * φ (spinLine (A.left (u * g).val))
      rw [inv_mul_cancel_left]
    have hS2 : Summable (fun g : Γ => w s g * (((h (A.radial (u⁻¹ * g).val) / h (A.radial g.val)) *
        boundaryShiftRatio A u.val g.val ^ (-s) -
        psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val) * φ (spinLine (A.left g.val)))) :=
      (hS_re.sub hS1).congr fun g => by linear_combination -φ (spinLine (A.left g.val)) * hdiv_r g
    change (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g *
          (psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val * φ (spinLine (A.left g.val))) +
        (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g *
          (((h (A.radial (u⁻¹ * g).val) / h (A.radial g.val)) *
            boundaryShiftRatio A u.val g.val ^ (-s) -
            psKernel δ (boundaryShiftPoint u.val) (A.left g.val).val) * φ (spinLine (A.left g.val))) =
      (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g * φ (spinLine (A.left (u * g).val))
    rw [heq_idx, ← mul_add, ← hS1.tsum_add hS2]
    exact congrArg _ (tsum_congr fun g => by linear_combination φ (spinLine (A.left g.val)) * hdiv_r g)
  have : U.NeBot := hU_ne
  exact tendsto_nhds_unique hM_lim hM_eq_R

private lemma patterson_cluster_supported {Γ : Subgroup BisectorSL2} (A : BisectorCartan)
    (h : ℝ → ℝ) (hpos : ∀ r, 0 < h r) (δ : ℝ) (U : Filter ℝ)
    (hU_ne : U.NeBot) (hU_le : U ≤ 𝓝[>] δ)
    (hZ_top : Tendsto (fun s => ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val)) U atTop)
    (ν₀ : Measure BisectorSphere) [IsFiniteMeasure ν₀]
    (h_tendsto : ∀ φ : BoundedContinuousFunction BisectorSphere ℝ,
      Tendsto (fun s => (∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val))⁻¹ *
        ∑' g : Γ, h (A.radial g.val) * Real.exp (-s * A.radial g.val) * φ (A.left g.val))
        U (𝓝 (∫ x, φ x ∂ν₀))) :
    ν₀.support ⊆ boundaryAngularLimitSet Γ A := by
  let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  have hw_nn (s : ℝ) (g : Γ) : 0 ≤ w s g := mul_nonneg (hpos _).le (Real.exp_pos _).le
  intro v hv
  change MapClusterPt v cofinite fun g : Γ => A.left g.val
  rw [MapClusterPt, clusterPt_iff_nonempty]
  intro S hS T hT
  rcases Metric.mem_nhds_iff.mp hS with ⟨ε, hε, hball⟩
  have hFin : ((fun g : Γ => A.left g.val) ⁻¹' T)ᶜ.Finite :=
    Filter.mem_cofinite.mp (Filter.mem_map.mp hT)
  let F : Finset Γ := hFin.toFinset
  let φ : BisectorSphere → ℝ := fun x => max 0 (1 - dist x v / ε)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const ε))
  have hφ_le1 (x : BisectorSphere) : φ x ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
  have hφ_supp (x : BisectorSphere) (hx : φ x ≠ 0) : dist x v < ε := by
    by_contra! hge
    exact hx (max_eq_left (by have : 1 ≤ dist x v / ε := (le_div_iff₀ hε).mpr (by linarith); linarith))
  have hpos_int : 0 < ∫ x, φ x ∂ν₀ := by
    have hpos_m : 0 < ν₀ (Metric.ball v (ε / 2)) :=
      (Measure.mem_support_iff_forall v).mp hv _ (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (half_pos hε)))
    have hpos_r : 0 < (ν₀ (Metric.ball v (ε / 2))).toReal := ENNReal.toReal_pos hpos_m.ne' (measure_ne_top _ _)
    let g_ind : BisectorSphere → ℝ := Set.indicator (Metric.ball v (ε / 2)) (fun _ => (1 / 2 : ℝ))
    have hg_le : g_ind ≤ φ := fun x => by
      dsimp [g_ind, Set.indicator]
      split_ifs with hx
      · have hx' : dist x v < ε / 2 := Metric.mem_ball.mp hx
        have hd : dist x v / ε ≤ 1 / 2 := (div_le_iff₀ hε).mpr (by linarith)
        exact le_max_of_le_right (by linarith)
      · exact le_max_left _ _
    have hmono := integral_mono ((integrable_const (μ := ν₀) (1 / 2 : ℝ)).indicator Metric.isOpen_ball.measurableSet)
      (hφ_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) hg_le
    have hind_val : ∫ x, g_ind x ∂ν₀ = (1 / 2 : ℝ) * (ν₀ (Metric.ball v (ε / 2))).toReal := by
      dsimp [g_ind]; rw [integral_indicator Metric.isOpen_ball.measurableSet, setIntegral_const, smul_eq_mul, mul_comm]; rfl
    nlinarith
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hzero_outside : ∀ g ∉ F, φ (A.left g.val) = 0 := by
    intro g hgF
    by_contra hnz
    have hgT : A.left g.val ∈ T := by by_contra hnotT; exact hgF (hFin.mem_toFinset.mpr hnotT)
    have hmem : A.left g.val ∈ S ∩ T := ⟨hball (hφ_supp _ hnz), hgT⟩
    rw [h_empty] at hmem
    exact Set.notMem_empty _ hmem
  have hgt : ∀ᶠ s in U, δ < s := hU_le self_mem_nhdsWithin
  have hupper : ∀ᶠ s in U,
      (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g * φ (A.left g.val) ≤
        (∑' g : Γ, w s g)⁻¹ * ∑ g ∈ F, w δ g := by
    refine hgt.mono fun s hs => ?_
    have htsum_eq : ∑' g : Γ, w s g * φ (A.left g.val) = ∑ g ∈ F, w s g * φ (A.left g.val) :=
      tsum_eq_sum fun g hg => by simp [hzero_outside g hg]
    rw [htsum_eq]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => ?_)
      (inv_nonneg.mpr (tsum_nonneg fun _ => hw_nn s _))
    exact (mul_le_of_le_one_right (hw_nn s g) (hφ_le1 _)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg hs.le) (A.radial_nonneg g.val))) (hpos _).le)
  have hlim_zero : Tendsto (fun s => (∑' g : Γ, w s g)⁻¹ * ∑ g ∈ F, w δ g) U (𝓝 0) := by
    have h1 : Tendsto (fun s => (∑' g : Γ, w s g)⁻¹ * ∑ g ∈ F, w δ g) U (𝓝 (0 * ∑ g ∈ F, w δ g)) :=
      (tendsto_inv_atTop_zero.comp hZ_top).mul_const (∑ g ∈ F, w δ g)
    rwa [zero_mul] at h1
  have : U.NeBot := hU_ne
  have hle0 := le_of_tendsto_of_tendsto (h_tendsto (BoundedContinuousFunction.mkOfCompact ⟨φ, hφ_cont⟩)) hlim_zero hupper
  change ∫ x, φ x ∂ν₀ ≤ 0 at hle0
  linarith

/-- Construct `PattersonData` non-circularly from `hfin` and `0 < δ`. -/
theorem exists_patterson_conformal_data (Γ : Subgroup BisectorSL2) (A : BisectorCartan)
    (hfin : ∀ T : ℝ, {g : BisectorSL2 | g ∈ Γ ∧ bisectorFrobeniusSq g < T}.Finite)
    (hδ : 0 < bisectorCriticalExponent Γ A) : Nonempty (PattersonData Γ A) := by
  classical
  have : Countable Γ := subgroup_countable_of_fin hfin
  obtain ⟨h, hpos, hmono, hge1, hratio, hC, hsum, hdiv⟩ :=
    exists_patterson_weight_subgroup Γ A hfin hδ
  let δ := bisectorCriticalExponent Γ A
  let w : ℝ → Γ → ℝ := fun s g => h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  have hw_nn (s : ℝ) (g : Γ) : 0 ≤ w s g := mul_nonneg (hpos _).le (Real.exp_pos _).le
  have hw_pos (s : ℝ) (hs : δ < s) : 0 < ∑' g : Γ, w s g :=
    lt_of_lt_of_le (mul_pos (hpos _) (Real.exp_pos _))
      ((hsum s hs).le_tsum (1 : Γ) fun _ _ => hw_nn s _)
  let μ : ℝ → ProbabilityMeasure BisectorSphere := fun s =>
    if hs : δ < s then pattersonWeightedProbability A (w s) (hw_nn s) (hsum s hs) (hw_pos s hs)
    else ⟨Measure.dirac (A.left (1 : Γ)), Measure.dirac.isProbabilityMeasure⟩
  obtain ⟨ν₀, _, hclust⟩ := (isCompact_univ : IsCompact (Set.univ : Set (ProbabilityMeasure BisectorSphere))).exists_clusterPt
    (f := Filter.map μ (𝓝[>] δ)) (by simp)
  let U : Filter ℝ := Filter.comap μ (𝓝 ν₀) ⊓ 𝓝[>] δ
  have hU_ne : U.NeBot := by
    rw [Filter.neBot_iff]
    intro he
    have hdisj : Disjoint (𝓝 ν₀) (Filter.map μ (𝓝[>] δ)) := by
      rw [Filter.disjoint_iff]
      rcases Filter.mem_inf_iff.mp (by rw [he]; exact Filter.mem_bot : (∅ : Set ℝ) ∈ U) with ⟨s, ⟨V, hV, hVs⟩, t, ht1, hst⟩
      refine ⟨V, hV, μ '' t, Filter.mem_map.mpr (Filter.mem_of_superset ht1 fun x hx => ⟨x, hx, rfl⟩), ?_⟩
      rw [Set.disjoint_left]
      rintro y hyV ⟨x, hxt, rfl⟩
      exact Set.notMem_empty x (hst ▸ ⟨hVs hyV, hxt⟩)
    exact hclust.neBot.ne hdisj.eq_bot
  have hU_le : U ≤ 𝓝[>] δ := inf_le_right
  have h_tendsto_prob : Tendsto μ U (𝓝 ν₀) := tendsto_iff_comap.mpr inf_le_left
  have h_tendsto : ∀ φ : BoundedContinuousFunction BisectorSphere ℝ,
      Tendsto (fun s => (∑' g : Γ, w s g)⁻¹ * ∑' g : Γ, w s g * φ (A.left g.val))
        U (𝓝 (∫ x, φ x ∂(ν₀ : Measure BisectorSphere))) := by
    intro φ
    have hgt : ∀ᶠ s in U, δ < s := hU_le self_mem_nhdsWithin
    refine ((ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp h_tendsto_prob) φ).congr'
      (hgt.mono fun s hs => ?_)
    have hμs : μ s = pattersonWeightedProbability A (w s) (hw_nn s) (hsum s hs) (hw_pos s hs) := by
      dsimp only [μ]
      exact dite_eq_left_of_eq_true (eq_true hs)
    rw [hμs]
    exact pattersonWeightedProbability_integral A (hw_nn s) (hsum s hs) (hw_pos s hs) φ φ.continuous
  have hZ_top := patterson_sum_tendsto A h hpos δ U hU_le hsum hdiv
  have hconf := patterson_cluster_conformal A hfin h hpos hmono hratio hC hδ U hU_ne hU_le hsum hZ_top ν₀ h_tendsto
  have hsupp := patterson_cluster_supported A h hpos δ U hU_ne hU_le hZ_top ν₀ h_tendsto
  exact ⟨⟨h, U, ν₀, hU_ne, hU_le, hpos, hmono, hge1, hratio, hC, hsum, hdiv, h_tendsto, hconf, hsupp⟩⟩

private def pattersonTailFn (δ : ℝ) (m : ℤ) : ℝ :=
  (max 1 |(m : ℝ)|) ^ (-(δ + 1))

private lemma pattersonTailFn_summable {δ : ℝ} (hd1 : 1 < δ) :
    Summable (pattersonTailFn δ) := by
  have hp : 1 < δ + 1 := by linarith
  have hnat : Summable (fun n : ℕ => (max 1 (n : ℝ)) ^ (-(δ + 1))) := by
    have h0 := Real.summable_nat_rpow_inv.mpr hp
    have h1 : Summable (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn => by simp_all
    refine (h0.add h1).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp; positivity
    · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
      simp only [max_eq_right hn1, hn0, ite_false, add_zero]
      exact (Real.rpow_neg (by positivity : (0 : ℝ) ≤ n) _).le
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨hnat.congr fun n => by simp [pattersonTailFn],
    hnat.congr fun n => by simp [pattersonTailFn, abs_neg]⟩

private lemma pattersonTailSum_tendsto {δ : ℝ} (hd1 : 1 < δ) :
    Tendsto (fun K : ℕ => ∑' m : {m : ℤ // K ≤ m.natAbs}, pattersonTailFn δ m.1) atTop (𝓝 0) := by
  let fz := pattersonTailFn δ
  have hfz_sum := pattersonTailFn_summable hd1
  have hfz_nonneg (m : ℤ) : 0 ≤ fz m := by dsimp [fz, pattersonTailFn]; positivity
  have hI : Tendsto (fun K : ℕ => Finset.Ico (-(K : ℤ) + 1) (K : ℤ)) atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro S
    by_cases hSne : S.Nonempty
    · refine ⟨(S.sup' hSne Int.natAbs) + 1, fun n hn m hm => ?_⟩
      have hle := Finset.le_sup' Int.natAbs hm
      rw [Finset.mem_Ico]; omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
      exact ⟨0, fun _ _ => Finset.empty_subset _⟩
  have hzero : Tendsto (fun K : ℕ => (∑' m : ℤ, fz m) -
      ∑ m ∈ Finset.Ico (-(K : ℤ) + 1) (K : ℤ), fz m) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℕ => (∑' m : ℤ, fz m) -
        ∑ m ∈ Finset.Ico (-(K : ℤ) + 1) (K : ℤ), fz m) atTop
        (𝓝 ((∑' m : ℤ, fz m) - ∑' m : ℤ, fz m)) :=
      tendsto_const_nhds.sub (hfz_sum.hasSum.comp hI)
    rwa [sub_self] at h1
  refine squeeze_zero (fun K => tsum_nonneg fun _ => hfz_nonneg _) (fun K => ?_) hzero
  have hsplit : (∑ m ∈ Finset.Ico (-(K : ℤ) + 1) (K : ℤ), fz m) +
      ∑' m : {m : ℤ // K ≤ m.natAbs}, fz m.1 = ∑' m : ℤ, fz m := by
    rw [← hfz_sum.sum_add_tsum_compl (s := Finset.Ico (-(K : ℤ) + 1) (K : ℤ))]
    congr 1
    let e : {m : ℤ // K ≤ m.natAbs} ≃ ↑((Finset.Ico (-(K : ℤ) + 1) (K : ℤ) : Set ℤ)ᶜ) :=
      Equiv.subtypeEquivRight fun m => by
        simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Ico, not_and, not_lt]; omega
    exact Equiv.tsum_eq e (fun x => fz x.1)
  linarith

private lemma patterson_coset_pointwise {Γ : Subgroup BisectorSL2} {A : BisectorCartan}
    (P : PattersonData Γ A) {C η C₁ s : ℝ} (hC0 : 0 ≤ C) (hη : 0 < η) (hC₁ : 1 ≤ C₁)
    (hC₁_bd : ∀ x y : ℝ, 0 ≤ x → x ≤ y → P.h y ≤ C₁ * Real.exp (η * (y - x)) * P.h x)
    (hs1 : bisectorCriticalExponent Γ A < s) (hs2 : s < 2 * bisectorCriticalExponent Γ A)
    (hη_eq : η = (bisectorCriticalExponent Γ A - 1) / 2)
    (π : Γ → Γ) (k : Γ → ℤ)
    (hlo : ∀ g : Γ, A.radial (π g).val + 2 * Real.log (max 1 |(k g : ℝ)|) - C ≤ A.radial g.val)
    (hhi : ∀ g : Γ, A.radial g.val ≤ A.radial (π g).val + 2 * Real.log (max 1 |(k g : ℝ)|) + C)
    (g : Γ) :
    let δ := bisectorCriticalExponent Γ A
    P.h (A.radial g.val) * Real.exp (-s * A.radial g.val) ≤
      (C₁ * Real.exp ((η + 2 * δ) * C)) *
        ((P.h (A.radial (π g).val) * Real.exp (-s * A.radial (π g).val)) * pattersonTailFn δ (k g)) := by
  let δ := bisectorCriticalExponent Γ A
  have hm1 : (1 : ℝ) ≤ max 1 |(k g : ℝ)| := le_max_left _ _
  have hr_diff : A.radial g.val - A.radial (π g).val ≤ 2 * Real.log (max 1 |(k g : ℝ)|) + C := by
    linarith [hhi g]
  have hh_le : P.h (A.radial g.val) ≤
      C₁ * Real.exp (η * (2 * Real.log (max 1 |(k g : ℝ)|) + C)) * P.h (A.radial (π g).val) := by
    by_cases hord : A.radial (π g).val ≤ A.radial g.val
    · calc P.h (A.radial g.val)
          ≤ C₁ * Real.exp (η * (A.radial g.val - A.radial (π g).val)) * P.h (A.radial (π g).val) :=
            hC₁_bd (A.radial (π g).val) (A.radial g.val) (A.radial_nonneg _) hord
        _ ≤ C₁ * Real.exp (η * (2 * Real.log (max 1 |(k g : ℝ)|) + C)) * P.h (A.radial (π g).val) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr_diff hη.le)) (by linarith)) (P.h_pos _).le
    · have h1e : 1 ≤ C₁ * Real.exp (η * (2 * Real.log (max 1 |(k g : ℝ)|) + C)) := by
        have harg : 0 ≤ η * (2 * Real.log (max 1 |(k g : ℝ)|) + C) :=
          mul_nonneg hη.le (add_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg hm1)) hC0)
        nlinarith [Real.one_le_exp harg]
      exact (P.h_mono (lt_of_not_ge hord).le).trans (le_mul_of_one_le_left (P.h_pos _).le h1e)
  have hexp_le : Real.exp (-s * A.radial g.val) ≤
      Real.exp (2 * δ * C) * Real.exp (-s * A.radial (π g).val) * (max 1 |(k g : ℝ)|) ^ (-2 * δ) := by
    have hsl : -s * A.radial g.val ≤
        -s * A.radial (π g).val + (-2 * s) * Real.log (max 1 |(k g : ℝ)|) + s * C := by
      nlinarith [hlo g]
    have hs_log : (-2 * s) * Real.log (max 1 |(k g : ℝ)|) ≤ (-2 * δ) * Real.log (max 1 |(k g : ℝ)|) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.log_nonneg hm1)
    have hsc : s * C ≤ 2 * δ * C := mul_le_mul_of_nonneg_right hs2.le hC0
    calc Real.exp (-s * A.radial g.val)
        ≤ Real.exp (-s * A.radial (π g).val + (-2 * δ) * Real.log (max 1 |(k g : ℝ)|) + 2 * δ * C) :=
          Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp (2 * δ * C) * Real.exp (-s * A.radial (π g).val) *
            (max 1 |(k g : ℝ)|) ^ (-2 * δ) := by
          rw [Real.rpow_def_of_pos (by linarith), mul_comm (Real.log _), ← Real.exp_add, ← Real.exp_add]
          congr 1; ring
  have hpows : Real.exp (η * (2 * Real.log (max 1 |(k g : ℝ)|))) * (max 1 |(k g : ℝ)|) ^ (-2 * δ) =
      pattersonTailFn δ (k g) := by
    rw [show η * (2 * Real.log (max 1 |(k g : ℝ)|)) = (2 * η) * Real.log (max 1 |(k g : ℝ)|) by ring,
      ← mul_comm (Real.log _), ← Real.rpow_def_of_pos (by linarith), ← Real.rpow_add (by linarith)]
    congr 1; rw [hη_eq]; ring
  calc P.h (A.radial g.val) * Real.exp (-s * A.radial g.val)
      ≤ (C₁ * Real.exp (η * (2 * Real.log (max 1 |(k g : ℝ)|) + C)) * P.h (A.radial (π g).val)) *
          (Real.exp (2 * δ * C) * Real.exp (-s * A.radial (π g).val) * (max 1 |(k g : ℝ)|) ^ (-2 * δ)) :=
        mul_le_mul hh_le hexp_le (Real.exp_pos _).le
          (mul_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le) (P.h_pos _).le)
    _ = (C₁ * Real.exp ((η + 2 * δ) * C)) *
          ((P.h (A.radial (π g).val) * Real.exp (-s * A.radial (π g).val)) * pattersonTailFn δ (k g)) := by
        rw [← hpows, mul_add η, Real.exp_add (η * (2 * Real.log (max 1 |(k g : ℝ)|))) (η * C),
          show Real.exp ((η + 2 * δ) * C) = Real.exp (η * C) * Real.exp (2 * δ * C) by
            rw [← Real.exp_add]; congr 1; ring]
        ring

private lemma patterson_coset_finset_le {Γ : Subgroup BisectorSL2} {A : BisectorCartan}
    {δ : ℝ} (hd1 : 1 < δ) {w : Γ → ℝ} (hw_nn : ∀ g, 0 ≤ w g) (hsum : Summable w)
    {p : BisectorSphere} {ε : ℝ} {φ : BisectorSphere → ℝ}
    (hφ_le1 : ∀ x, φ x ≤ 1) (hφ_supp : ∀ x, φ x ≠ 0 → dist x p < ε)
    {π : Γ → Γ} {k : Γ → ℤ} (hinj : Function.Injective (fun g : Γ => (π g, k g)))
    {K : ℕ} {F : Finset Γ} (htail_F : ∀ g ∉ F, dist (A.left g.val) p < ε → K ≤ (k g).natAbs)
    {D : ℝ} (hD0 : 0 ≤ D)
    (hpw_tail : ∀ g ∉ F, dist (A.left g.val) p < ε → w g ≤ D * (w (π g) * pattersonTailFn δ (k g)))
    (S₀ : Finset Γ) :
    ∑ g ∈ S₀, w g * φ (A.left g.val) ≤
      ∑ g ∈ F, w g + D * ((∑' g : Γ, w g) * ∑' m : {m : ℤ // K ≤ m.natAbs}, pattersonTailFn δ m.1) := by
  let fz := pattersonTailFn δ
  have hfz_nonneg (m : ℤ) : 0 ≤ fz m := by dsimp [fz, pattersonTailFn]; positivity
  have hfz_sum := pattersonTailFn_summable hd1
  let S₁ := S₀.filter (fun g => g ∈ F)
  let S₂ := S₀.filter (fun g => g ∉ F ∧ dist (A.left g.val) p < ε)
  have hsplit : ∑ g ∈ S₀, w g * φ (A.left g.val) ≤ ∑ g ∈ S₁, w g + ∑ g ∈ S₂, w g := by
    calc ∑ g ∈ S₀, w g * φ (A.left g.val)
        = ∑ g ∈ S₀, ((if g ∈ F then w g * φ (A.left g.val) else 0) +
            (if g ∉ F ∧ dist (A.left g.val) p < ε then w g * φ (A.left g.val) else 0)) := by
          refine Finset.sum_congr rfl fun g _ => ?_
          by_cases hgF : g ∈ F
          · simp [hgF]
          · by_cases hφ0 : φ (A.left g.val) = 0
            · simp [hgF, hφ0]
            · simp [hgF, hφ_supp _ hφ0]
      _ = ∑ g ∈ S₁, w g * φ (A.left g.val) + ∑ g ∈ S₂, w g * φ (A.left g.val) := by
          rw [Finset.sum_add_distrib, Finset.sum_filter, Finset.sum_filter]
      _ ≤ ∑ g ∈ S₁, w g + ∑ g ∈ S₂, w g :=
          add_le_add (Finset.sum_le_sum fun g _ => mul_le_of_le_one_right (hw_nn g) (hφ_le1 _))
            (Finset.sum_le_sum fun g _ => mul_le_of_le_one_right (hw_nn g) (hφ_le1 _))
  have hS₁ : ∑ g ∈ S₁, w g ≤ ∑ g ∈ F, w g :=
    Finset.sum_le_sum_of_subset_of_nonneg (fun _ hg => (Finset.mem_filter.mp hg).2) fun _ _ _ => hw_nn _
  let F₁ : Finset Γ := S₂.image π
  let F₂ : Finset {m : ℤ // K ≤ m.natAbs} :=
    S₂.attach.image fun g => ⟨k g.1, htail_F g.1 (Finset.mem_filter.mp g.2).2.1 (Finset.mem_filter.mp g.2).2.2⟩
  let ψ : {g : Γ // g ∈ S₂} → Γ × {m : ℤ // K ≤ m.natAbs} :=
    fun g => (π g.1, ⟨k g.1, htail_F g.1 (Finset.mem_filter.mp g.2).2.1 (Finset.mem_filter.mp g.2).2.2⟩)
  have hψ_inj : Function.Injective ψ := fun a b hab => by
    have h1 : π a.1 = π b.1 := congrArg Prod.fst hab
    have h2 : k a.1 = k b.1 := congrArg (fun x => x.2.1) hab
    exact Subtype.ext (hinj (Prod.ext h1 h2))
  have hprod : ∑ g ∈ S₂, w (π g) * fz (k g) ≤ (∑ u ∈ F₁, w u) * (∑ m ∈ F₂, fz m.1) := by
    calc ∑ g ∈ S₂, w (π g) * fz (k g)
        = ∑ g ∈ S₂.attach, w (ψ g).1 * fz (ψ g).2.1 := (Finset.sum_attach S₂ (fun g => w (π g) * fz (k g))).symm
      _ = ∑ q ∈ S₂.attach.image ψ, w q.1 * fz q.2.1 := by rw [Finset.sum_image (fun _ _ _ _ h => hψ_inj h)]
      _ ≤ ∑ q ∈ F₁ ×ˢ F₂, w q.1 * fz q.2.1 := Finset.sum_le_sum_of_subset_of_nonneg
          (fun q hq => by
            rcases Finset.mem_image.mp hq with ⟨g, hg, rfl⟩
            exact Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨g.1, g.2, rfl⟩, Finset.mem_image.mpr ⟨g, hg, rfl⟩⟩)
          (fun _ _ _ => mul_nonneg (hw_nn _) (hfz_nonneg _))
      _ = (∑ u ∈ F₁, w u) * (∑ m ∈ F₂, fz m.1) := by
          rw [Finset.sum_product, Finset.sum_mul]; refine Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum]
  have hS₂ : ∑ g ∈ S₂, w g ≤ D * ((∑' g : Γ, w g) * ∑' m : {m : ℤ // K ≤ m.natAbs}, fz m.1) :=
    calc ∑ g ∈ S₂, w g ≤ ∑ g ∈ S₂, D * (w (π g) * fz (k g)) :=
          Finset.sum_le_sum fun g hg => hpw_tail g (Finset.mem_filter.mp hg).2.1 (Finset.mem_filter.mp hg).2.2
      _ = D * ∑ g ∈ S₂, w (π g) * fz (k g) := by rw [← Finset.mul_sum]
      _ ≤ D * ((∑' g : Γ, w g) * ∑' m : {m : ℤ // K ≤ m.natAbs}, fz m.1) :=
          mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul
            (hsum.sum_le_tsum F₁ fun _ _ => hw_nn _) ((hfz_sum.subtype _).sum_le_tsum F₂ fun _ _ => hfz_nonneg _)
            (Finset.sum_nonneg fun _ _ => hfz_nonneg _) (tsum_nonneg hw_nn))) hD0
  linarith

/-- Coset-tail atom vanishing: any `p : BisectorSphere` admitting an injective coset
decomposition `(π g, k g)` with `K ≤ |k g|` on `bisectorCap p ε \ F` has `ν₀ {p} = 0`. -/
theorem patterson_atom_zero_of_coset_shift {Γ : Subgroup BisectorSL2} {A : BisectorCartan}
    (P : PattersonData Γ A) (hd1 : 1 < bisectorCriticalExponent Γ A)
    (p : BisectorSphere) (π : Γ → Γ) (k : Γ → ℤ) (C : ℝ) (hC0 : 0 ≤ C)
    (hinj : Function.Injective (fun g : Γ => (π g, k g)))
    (_hπ : ∀ g : Γ, A.radial (π g).val ≤ A.radial g.val + C)
    (hlo : ∀ g : Γ, A.radial (π g).val + 2 * Real.log (max 1 |(k g : ℝ)|) - C ≤ A.radial g.val)
    (hhi : ∀ g : Γ, A.radial g.val ≤ A.radial (π g).val + 2 * Real.log (max 1 |(k g : ℝ)|) + C)
    (htail : ∀ K : ℕ, ∃ (ε : ℝ) (F : Finset Γ), 0 < ε ∧ ∀ g ∉ F,
      dist (A.left g.val) p < ε → K ≤ (k g).natAbs) :
    (P.ν₀ : Measure BisectorSphere) {p} = 0 := by
  let δ := bisectorCriticalExponent Γ A
  let ν : Measure BisectorSphere := P.ν₀
  let w : ℝ → Γ → ℝ := fun s g => P.h (A.radial g.val) * Real.exp (-s * A.radial g.val)
  let Z : ℝ → ℝ := fun s => ∑' g : Γ, w s g
  have hw_nn (s : ℝ) (g : Γ) : 0 ≤ w s g := mul_nonneg (P.h_pos _).le (Real.exp_pos _).le
  have hZ_tendsto := patterson_sum_tendsto A P.h P.h_pos δ P.U P.hU_le P.h_sum P.h_div
  by_contra hne
  have hc_real : 0 < (ν {p}).toReal := ENNReal.toReal_pos (pos_iff_ne_zero.mpr hne).ne' (measure_ne_top ν _)
  let η : ℝ := (δ - 1) / 2
  have hη : 0 < η := by dsimp [η, δ]; linarith
  obtain ⟨C₁, hC₁, hC₁_bd⟩ := P.h_C η hη
  let D : ℝ := C₁ * Real.exp ((η + 2 * δ) * C)
  have hD_pos : 0 < D := by positivity
  let tailSum (K : ℕ) : ℝ := ∑' m : {m : ℤ // K ≤ m.natAbs}, pattersonTailFn δ m.1
  have : P.U.NeBot := P.hU_ne
  have htail_mul : Tendsto (fun K : ℕ => D * tailSum K) atTop (𝓝 0) := by
    simpa only [mul_zero] using (pattersonTailSum_tendsto hd1).const_mul D
  obtain ⟨K, hK_bd⟩ := (htail_mul.eventually (eventually_lt_nhds hc_real)).exists
  obtain ⟨ε, F, hε_pos, htail_F⟩ := htail K
  let φ : BisectorSphere → ℝ := fun x => max 0 (1 - dist x p / ε)
  have hφ_cont : Continuous φ :=
    continuous_const.max (continuous_const.sub ((continuous_id.dist continuous_const).div_const ε))
  have hφ_le1 (x : BisectorSphere) : φ x ≤ 1 := max_le zero_le_one (sub_le_self 1 (by positivity))
  have hφ_supp (x : BisectorSphere) (hx : φ x ≠ 0) : dist x p < ε := by
    by_contra! hge
    have h1 : 1 ≤ dist x p / ε := (le_div_iff₀ hε_pos).mpr (by linarith)
    exact hx (max_eq_left (by linarith))
  have hint_le : (ν {p}).toReal ≤ ∫ x, φ x ∂ν := by
    have hle : (fun x : BisectorSphere => if x = p then (1 : ℝ) else 0) ≤ φ := fun x => by
      by_cases hx : x = p
      · subst hx; simp [φ]
      · simp only [hx, ite_false]; exact le_max_left _ _
    have hind_eq : (fun x : BisectorSphere => if x = p then (1 : ℝ) else 0) =
        Set.indicator {p} (fun _ => (1 : ℝ)) := by
      ext x; by_cases hx : x = p <;> simp [hx]
    have hint1 : Integrable (fun x : BisectorSphere => if x = p then (1 : ℝ) else 0) ν := by
      rw [hind_eq]
      exact (integrable_const (1 : ℝ)).indicator (MeasurableSet.singleton p)
    have hind : ∫ x, (if x = p then (1 : ℝ) else 0) ∂ν = (ν {p}).toReal := by
      rw [hind_eq, integral_indicator (MeasurableSet.singleton p), setIntegral_const, smul_eq_mul, mul_one]
      rfl
    have hmono := integral_mono hint1 (hφ_cont.integrable_of_hasCompactSupport (.of_compactSpace _)) hle
    linarith
  let φB : BoundedContinuousFunction BisectorSphere ℝ := BoundedContinuousFunction.mkOfCompact ⟨φ, hφ_cont⟩
  have hU1 : ∀ᶠ s in P.U, δ < s := P.hU_le self_mem_nhdsWithin
  have hU2 : ∀ᶠ s in P.U, s < 2 * δ :=
    (P.hU_le.trans nhdsWithin_le_nhds) (eventually_lt_nhds (by dsimp [δ]; linarith [hd1]))
  have hfinite_zero : Tendsto (fun s => (Z s)⁻¹ * ∑ g ∈ F, w s g) P.U (𝓝 0) := by
    have hlim_bd : Tendsto (fun s => (Z s)⁻¹ * ∑ g ∈ F, w δ g) P.U (𝓝 0) := by
      have h0 : Tendsto (fun s => (Z s)⁻¹ * ∑ g ∈ F, w δ g) P.U (𝓝 (0 * ∑ g ∈ F, w δ g)) :=
        (tendsto_inv_atTop_zero.comp hZ_tendsto).mul_const (∑ g ∈ F, w δ g)
      rwa [zero_mul] at h0
    refine squeeze_zero' (Eventually.of_forall fun s =>
        mul_nonneg (inv_nonneg.mpr (tsum_nonneg (hw_nn s))) (Finset.sum_nonneg fun _ _ => hw_nn s _))
      (hU1.mono fun s hsδ =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hsδ.le) (A.radial_nonneg g.val)))
          (P.h_pos _).le) (inv_nonneg.mpr (tsum_nonneg (hw_nn s))))
      hlim_bd
  have hbound_ev : ∀ᶠ s in P.U,
      (Z s)⁻¹ * ∑' g : Γ, w s g * φ (A.left g.val) ≤ (Z s)⁻¹ * ∑ g ∈ F, w s g + D * tailSum K := by
    refine (hU1.and hU2).mono fun s ⟨hs1, hs2⟩ => ?_
    have hsum_s := P.h_sum s hs1
    have hZ_pos : 0 < Z s := lt_of_lt_of_le (mul_pos (P.h_pos _) (Real.exp_pos _))
      (hsum_s.le_tsum (1 : Γ) fun _ _ => hw_nn s _)
    have hsum_φ : Summable (fun g : Γ => w s g * φ (A.left g.val)) :=
      hsum_s.of_nonneg_of_le (fun g => mul_nonneg (hw_nn s g) (le_max_left _ _))
        (fun g => mul_le_of_le_one_right (hw_nn s g) (hφ_le1 _))
    have hpw (g : Γ) (_ : g ∉ F) (_ : dist (A.left g.val) p < ε) :
        w s g ≤ D * (w s (π g) * pattersonTailFn δ (k g)) :=
      patterson_coset_pointwise P hC0 hη hC₁ hC₁_bd hs1 hs2 rfl π k hlo hhi g
    have htsum_le := le_of_tendsto hsum_φ.hasSum (Eventually.of_forall
      (patterson_coset_finset_le hd1 (hw_nn s) hsum_s hφ_le1 hφ_supp hinj htail_F hD_pos.le hpw))
    calc (Z s)⁻¹ * ∑' g : Γ, w s g * φ (A.left g.val)
        ≤ (Z s)⁻¹ * (∑ g ∈ F, w s g + D * (Z s * tailSum K)) := mul_le_mul_of_nonneg_left htsum_le (inv_nonneg.mpr hZ_pos.le)
      _ = (Z s)⁻¹ * ∑ g ∈ F, w s g + D * tailSum K := by
          rw [mul_add, ← mul_assoc (Z s)⁻¹, mul_comm (Z s)⁻¹ D, mul_assoc D (Z s)⁻¹, inv_mul_cancel_left₀ hZ_pos.ne']
  have hfinal := le_of_tendsto_of_tendsto (P.h_tendsto φB) (hfinite_zero.add tendsto_const_nhds) hbound_ev
  change ∫ x, φ x ∂ν ≤ 0 + D * tailSum K at hfinal
  linarith [hint_le, hK_bd]

end Kontorovich.ApollonianLocalGlobal
