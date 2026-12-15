module

public import Kontorovich.ApollonianLocalGlobal.BisectorCoordinates

import Mathlib.Analysis.SpecificLimits.Basic

/-! A buffered choice of radius gives a cap-boundary power bound for any
probability measure, including measures with atoms. -/

noncomputable section
@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal

open MeasureTheory Filter
open scoped Classical Topology

variable {α : Type*} [MeasurableSpace α]

private def intervalMass (ν : Measure α) (f : α → ℝ) (a l : ℝ) : ℝ :=
  (ν (f ⁻¹' Set.Icc a (a+l))).toReal

private theorem toReal_measure_le_one (ν : Measure α) [IsProbabilityMeasure ν] (s : Set α) :
    (ν s).toReal ≤ 1 := by
  have hm : ν s ≤ ν Set.univ := measure_mono (Set.subset_univ _)
  simpa using ENNReal.toReal_mono (measure_ne_top ν Set.univ) hm

private theorem two_quarter_masses (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (a l : ℝ) (hl : 0 < l) :
    intervalMass ν f (a+l/8) (l/4) + intervalMass ν f (a+5*l/8) (l/4) ≤
      intervalMass ν f a l := by
  let L := f ⁻¹' Set.Icc (a+l/8) (a+l/8+l/4)
  let R := f ⁻¹' Set.Icc (a+5*l/8) (a+5*l/8+l/4)
  let I := f ⁻¹' Set.Icc a (a+l)
  have hd : Disjoint L R := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    have h₁ : f x ≤ a+l/8+l/4 := hx.2
    have h₂ : a+5*l/8 ≤ f x := hy.1
    linarith only [h₁,h₂,hl]
  have hsub : L ∪ R ⊆ I := by
    intro x hx
    change a ≤ f x ∧ f x ≤ a+l
    rcases hx with hx | hx
    · change a+l/8 ≤ f x ∧ f x ≤ a+l/8+l/4 at hx
      exact ⟨by linarith only [hx.1,hl], by linarith only [hx.2,hl]⟩
    · change a+5*l/8 ≤ f x ∧ f x ≤ a+5*l/8+l/4 at hx
      exact ⟨by linarith only [hx.1,hl], by linarith only [hx.2,hl]⟩
  have hR : MeasurableSet R := hf measurableSet_Icc
  change (ν L).toReal + (ν R).toReal ≤ (ν I).toReal
  rw [← ENNReal.toReal_add (measure_ne_top ν L) (measure_ne_top ν R), ← measure_union hd hR]
  exact ENNReal.toReal_mono (measure_ne_top ν I) (measure_mono hsub)

private def intervalStart (ν : Measure α) (f : α → ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 =>
      let a := intervalStart ν f n
      let l := (1/4:ℝ)^n
      let left := a+l/8
      let right := a+5*l/8
      if intervalMass ν f left (l/4) ≤ intervalMass ν f right (l/4) then left else right

private theorem intervalStart_buffer (ν : Measure α) (f : α → ℝ) (n : ℕ) :
    intervalStart ν f n + (1/4:ℝ)^n/8 ≤ intervalStart ν f (n+1) ∧
      intervalStart ν f (n+1) + (1/4:ℝ)^(n+1) ≤
        intervalStart ν f n + (1/4:ℝ)^n - (1/4:ℝ)^n/8 := by
  have hl : 0 < (1/4:ℝ)^n := by positivity
  rw [intervalStart, pow_succ]
  split <;> constructor <;> linarith only [hl]

private theorem intervalStart_mass (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) (n : ℕ) :
    intervalMass ν f (intervalStart ν f n) ((1/4:ℝ)^n) ≤ (1/2:ℝ)^n := by
  induction n with
  | zero =>
    simp only [pow_zero]
    exact toReal_measure_le_one ν _
  | succ n ih =>
    let a := intervalStart ν f n
    let l := (1/4:ℝ)^n
    have hsum := two_quarter_masses ν f hf a l (by positivity)
    change intervalMass ν f a l ≤ (1/2:ℝ)^n at ih
    rw [intervalStart, pow_succ, pow_succ]
    rw [show (1/4:ℝ)^n*(1/4) = l/4 by dsimp [l]; ring]
    change intervalMass ν f
      (if intervalMass ν f (a+l/8) (l/4) ≤ intervalMass ν f (a+5*l/8) (l/4)
       then a+l/8 else a+5*l/8) (l/4) ≤ (1/2:ℝ)^n * (1/2)
    split <;> rename_i h
    · linarith only [ih,hsum,h]
    · linarith only [ih,hsum,le_of_not_ge h]

/-- Every measurable real coordinate under a probability measure has a level
in [1,2] whose boundary neighborhoods have mass at most eight times the
square root of their width. -/
theorem exists_level_boundary_sqrt (ν : Measure α) [IsProbabilityMeasure ν]
    (f : α → ℝ) (hf : Measurable f) :
    ∃ r ∈ Set.Icc (1:ℝ) 2, ∀ h : ℝ, 0 < h →
        (ν {x | |f x-r| ≤ h}).toReal ≤ 8*Real.sqrt h := by
  let a := intervalStart ν f
  let l (n : ℕ) := (1/4:ℝ)^n
  let b (n : ℕ) := a n + l n
  have hbuffer (n : ℕ) : a n + l n/8 ≤ a (n+1) ∧ b (n+1) ≤ b n - l n/8 :=
    intervalStart_buffer ν f n
  have hl (n : ℕ) : 0 ≤ l n := by unfold l; positivity
  have ha : Monotone a := monotone_nat_of_le_succ fun n => by
    linarith only [(hbuffer n).1,hl n]
  have hb : Antitone b := antitone_nat_of_succ_le fun n => by
    linarith only [(hbuffer n).2,hl n]
  have hab (n m : ℕ) : a n ≤ b m := by
    rcases le_total n m with h | h
    · exact (ha h).trans (le_add_of_nonneg_right (hl m))
    · exact (le_add_of_nonneg_right (hl n)).trans (hb h)
  let r := sSup (Set.range a)
  have hra (n : ℕ) : a n ≤ r := le_csSup
    ⟨b 0, by rintro x ⟨j,rfl⟩; exact hab j 0⟩ ⟨n,rfl⟩
  have hrb (n : ℕ) : r ≤ b n := csSup_le (Set.range_nonempty a) (by
    rintro x ⟨j,rfl⟩
    exact hab j n)
  have hb₀ : b 0 = 2 := by norm_num [b,a,l,intervalStart]
  refine ⟨r,⟨hra 0,hb₀ ▸ hrb 0⟩,?_⟩
  intro h hh
  have local_bound (n : ℕ) (hn : h ≤ l n/8) :
      (ν {x | |f x-r| ≤ h}).toReal ≤ (1/2:ℝ)^n := by
    have hsub : {x | |f x-r| ≤ h} ⊆ f ⁻¹' Set.Icc (a n) (b n) := by
      intro x hx
      change |f x-r| ≤ h at hx
      obtain ⟨hx₁,hx₂⟩ := abs_le.mp hx
      change a n ≤ f x ∧ f x ≤ b n
      exact ⟨by linarith only [hx₁,hra (n+1),(hbuffer n).1,hn],
        by linarith only [hx₂,hrb (n+1),(hbuffer n).2,hn]⟩
    exact (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono hsub)).trans
      (intervalStart_mass ν f hf n)
  have hlimit : Tendsto l atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ n, l n/8 < h := by
    obtain ⟨n,hn⟩ := (hlimit.eventually (gt_mem_nhds (show (0:ℝ) < 8*h by positivity))).exists
    exact ⟨n, by linarith⟩
  have hsqrt : (Real.sqrt h)^2 = h := Real.sq_sqrt hh.le
  rcases hmin : Nat.find hex with _ | n
  · have hbig := Nat.find_spec hex
    rw [hmin] at hbig
    norm_num [l] at hbig
    refine (toReal_measure_le_one ν _).trans ?_
    apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    nlinarith only [hsqrt,hbig]
  · have hsmall : h ≤ l n/8 :=
      le_of_not_gt (Nat.find_min hex (by rw [hmin]; omega))
    have hlarge := Nat.find_spec hex
    rw [hmin] at hlarge
    have hpow : ((1/2:ℝ)^n)^2 = l n := by
      rw [← pow_mul, mul_comm n 2, pow_mul]
      norm_num [l]
    have hstep : l (n+1) = l n/4 := by dsimp [l]; rw [pow_succ]; ring
    refine (local_bound n hsmall).trans ?_
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
    rw [hpow]
    nlinarith only [hsqrt,hlarge,hstep,hh]

/-- A radius at least one, suitable for a finite open cap cover and with a
uniform boundary constant for the bisector count. -/
theorem exists_bisector_cap_radius (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (x : BisectorSphere) :
    ∃ r ∈ Set.Icc (1:ℝ) 2, bisectorCapBoundaryBound ν 8 (1/2) x r := by
  obtain ⟨r,hr,hbound⟩ := exists_level_boundary_sqrt ν (fun y => dist y x)
    (continuous_id.dist continuous_const).measurable
  refine ⟨r,hr,fun h hh _ => ?_⟩
  simpa only [Real.sqrt_eq_rpow] using hbound h hh

end Kontorovich.ApollonianLocalGlobal
