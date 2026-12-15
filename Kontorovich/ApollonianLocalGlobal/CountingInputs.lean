module
public import Kontorovich.ApollonianLocalGlobal.BisectorResult
public import Kontorovich.ApollonianLocalGlobal.VarjuFinal
public import Kontorovich.ApollonianLocalGlobal.SpinExponent
public import Kontorovich.ApollonianLocalGlobal.RateData
public import Kontorovich.ApollonianLocalGlobal.ShellConstruction
public import Mathlib.Data.Nat.Find

@[expose] public section
namespace Kontorovich.ApollonianLocalGlobal
open MeasureTheory
open scoped ContDiff InnerProductSpace

/-- Executable input. The first positive term is found by unbounded search.
The proof of termination is erased. No real numbers are evaluated. -/
structure PositiveStream where
  lower : ℕ → ℚ
  hits : ∃ n, 0 < lower n

def PositiveStream.first (a : PositiveStream) : ℚ := a.lower (Nat.find a.hits)

def exponentFromStreams (dimension laplace radial angular : PositiveStream) : ℚ :=
  effectiveSaving (min (min (dimension.first / 4) (laplace.first / 8))
    (min radial.first angular.first) / 22)

/-- An effective lower approximation to a positive real. Only rational
values are evaluated. A constant certified positive lower bound also suffices. -/
structure LowerApprox (x : ℝ) where
  lower : ℕ → ℚ
  sound : ∀ n, (lower n : ℝ) ≤ x
  eventually_pos : ∃ n, 0 < lower n

def LowerApprox.stream {x : ℝ} (a : LowerApprox x) : PositiveStream :=
  ⟨a.lower, a.eventually_pos⟩

def LowerApprox.bound {x : ℝ} (a : LowerApprox x) : ℚ :=
  a.stream.first

private theorem LowerApprox.spec {x : ℝ} (a : LowerApprox x) :
    0 < (a.bound : ℝ) ∧ (a.bound : ℝ) ≤ x := by
  refine ⟨?_, a.sound _⟩
  exact_mod_cast (show 0 < a.bound from Nat.find_spec a.eventually_pos)

/-- Lower names for computable reals can be obtained by subtracting the
error from the rational approximations. The loop terminates without an
a priori bound on the number of digits needed. -/
def LowerApprox.ofApprox {x : ℝ} (hx : 0 < x)
    (a : ℕ → ℚ) (ha : ∀ n : ℕ, |(a n : ℝ) - x| ≤ 1 / ((n:ℝ)+1)) :
    LowerApprox x where
  lower n := a n - 1 / ((n:ℚ)+1)
  sound n := by
    push_cast
    linarith only [(abs_le.mp (ha n)).2]
  eventually_pos := by
    obtain ⟨n,hn⟩ := exists_nat_gt (2/x)
    have h : 2 / ((n:ℝ)+1) < x := by
      rw [div_lt_iff₀ (by positivity)]
      linarith only [hx,(div_lt_iff₀ hx).mp hn]
    refine ⟨n, ?_⟩
    have h' : (0:ℝ) < ((a n - 1 / ((n:ℚ)+1) : ℚ) : ℝ) := by
      push_cast
      rw [show (2:ℝ)/((n:ℝ)+1) = 2 * (1 / ((n:ℝ)+1)) by ring] at h
      linarith only [h,(abs_le.mp (ha n)).1]
    exact Rat.cast_pos.mp h'

/-- The rates in BK (4.6) and (4.10), before any smoothing or shell
argument. One cap estimate covers both boundary classes.
There are no seed, weighted test, sector or exceptional-set hypotheses. -/
structure BKCountingInputs where
  A : BisectorCartan
  δ : ℝ
  D : ℝ
  κ : ℝ
  ν : Measure BisectorSphere
  prob : IsProbabilityMeasure ν
  dim : δ = bisectorCriticalExponent (bkAppendixH3Subgroup 1) A
  lo : 1 < δ
  hi : δ < 2
  ps : bisectorPattersonSullivan (bkAppendixH3Subgroup 1) A δ ν
  posD : 0 < D
  posκ : 0 < κ
  radii : ∀ x : BisectorSphere, ∀ r : ℝ, 0 < r → r ≤ 1 →
    ∃ t ∈ Set.Icc r (2*r), bisectorCapBoundaryBound ν D κ x t
  support : ∀ z : BisectorSphere, z = spinNorth ∨ z = spinSouth ∨
    (∃ (σ : Equiv.Perm (Fin 4)) (t : ℝ), 1 ≤ t ∧ t ≤ 9 ∧
      (t:ℂ) • spinLine z = encodeSpin (spinFrameParabolicRay σ)) →
    ∀ r : ℝ, 0 < r → 0 < (ν (bisectorCap z r)).toReal
  common : CapRate A δ (max D 8) (min κ (1/2)) ν
  φ : BKH3Coordinates → ℝ
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) φ bkH3
  invariant : bkH3Invariant (bkAppendixH3Subgroup 1) φ
  positive : ∀ z ∈ bkH3, 0 < φ z
  norm : bkH3ScalarProduct (h3BaseDomain 1) φ φ = 1
  eigen : ∀ z ∈ bkH3, bkH3Laplace φ z = δ*(2-δ)*φ z
  scalarGap : ℝ
  posgap : 0 < scalarGap
  scalar : ∀ (q : ℕ) [NeZero q] (E : Set BKH3Coordinates),
    bkH3FundamentalDomain (bkAppendixH3Subgroup q) E →
    bkScalarGroundGap q E φ (δ*(2-δ)+scalarGap)

theorem bisectorCapBoundaryBound.relax {ν : Measure BisectorSphere} {D κ B α : ℝ}
    {x : BisectorSphere} {r : ℝ} (h : bisectorCapBoundaryBound ν D κ x r)
    (hD : 0 ≤ D) (hB : D ≤ B) (ha : α ≤ κ) :
    bisectorCapBoundaryBound ν B α x r := by
  intro t ht ht'
  exact (h t ht ht').trans (mul_le_mul hB
    (Real.rpow_le_rpow_of_exponent_ge ht ht' ha) (Real.rpow_nonneg ht.le _) (hD.trans hB))

/-- Restrict (4.10) to a smaller family without changing any constant. -/
def CapRate.restrictBoundary {A : BisectorCartan} {δ D κ B α : ℝ} {ν : Measure BisectorSphere}
    (b : CapRate A δ B α ν) (hD : 0 ≤ D) (hB : D ≤ B) (ha : α ≤ κ) :
    CapRate A δ D κ ν :=
  ⟨b.c,b.θ,b.B,b.T₀,b.hc,b.hθ,b.lt,b.hB,b.hT,
    fun x y r t hr hr' ht ht' hx hy ↦ b.count x y r t hr hr' ht ht'
      (hx.relax hD hB ha) (hy.relax hD hB ha)⟩

noncomputable def BKCountingInputs.fixed (b : BKCountingInputs) : CapRate b.A b.δ 8 (1/2) b.ν :=
  b.common.restrictBoundary (by norm_num) (le_max_right _ _) (min_le_right _ _)

noncomputable def BKCountingInputs.moving (b : BKCountingInputs) : CapRate b.A b.δ b.D b.κ b.ν :=
  b.common.restrictBoundary b.posD.le (le_max_left _ _) (min_le_left _ _)

theorem bk_counting_inputs : Nonempty BKCountingInputs := by
  obtain ⟨A,d,M,ν,hprob,hd,hd₁,hd₂,hν,hM,hglobal,hpoles⟩ := shell_base_geometry
  obtain ⟨Cκ,κ,hκ,hκ',hcap⟩ := spin_cap_of_global_measure ν d M hd₁ hd₂ hM hglobal
  obtain ⟨D,hD,hρ⟩ := exists_spin_cap_radius ν Cκ κ hκ hκ' hcap
  have hΓ := spin_finite_domain
  have count (B α : ℝ) (ha : 0 < α) : Nonempty (CapRate A d B α ν) := by
    obtain ⟨c,θ,E,T,hc,hθ,lt,he,ht,h⟩ := inverse_endpoint_bisector_count
      A d B α ν hd hd₁ hd₂ hν ha
    exact ⟨⟨c,θ,E,T,hc,hθ,lt,he,ht,h⟩⟩
  obtain ⟨common⟩ := count (max D 8) (min κ (1/2))
    (lt_min hκ (by norm_num))
  obtain ⟨φ,hφ,hi,hp,hn,he,η,hη,hg⟩ :=
    geometric_gap_of_appendix varju_theorem_A1 A hΓ (spin_height_finite 1) d hd hd₁ hd₂
      (h3BaseDomain 1) (h3BaseDomain_fundamental 1)
  exact ⟨⟨A,d,D,κ,ν,hprob,hd,hd₁,hd₂,hν,hD,hκ,hρ,hpoles,common,
    φ,hφ,hi,hp,hn,he,η,hη,fun q _ E hE => hg q E hE⟩⟩

/-- Only these rational approximations are read by the exponent algorithm. -/
structure BKApprox (b : BKCountingInputs) where
  dimension : LowerApprox (b.δ - 1)
  laplace : LowerApprox b.scalarGap
  radial : LowerApprox (b.δ - b.common.θ)
  angular : LowerApprox (b.δ - b.common.θ)

/-- The reflection bound supplies the first lower approximation.
Only the gap in (4.6) and the common saving in (4.10) remain as inputs. -/
def BKCountingInputs.fromGaps (b : BKCountingInputs)
    (laplace : LowerApprox b.scalarGap) (cap : LowerApprox (b.δ - b.common.θ)) : BKApprox b :=
  ⟨⟨fun _ => 1/100, fun _ => by
      rw [b.dim]
      push_cast
      linarith only [(Growth.exponent_bounds b.A).1],
    ⟨0, by norm_num⟩⟩, laplace, cap, cap⟩

variable {b : BKCountingInputs}

/-- Inverting s(2-s) costs at most a factor four. Reserve another
factor two for matrix-coefficient slack, then 22 for smoothing and rounding. -/
def BKApprox.margin (e : BKApprox b) : ℚ :=
  min (min (e.dimension.bound / 4) (e.laplace.bound / 8))
    (min e.radial.bound e.angular.bound) / 22

def BKApprox.exponent (e : BKApprox b) : ℚ :=
  exponentFromStreams e.dimension.stream e.laplace.stream e.radial.stream e.angular.stream

theorem BKApprox.exponent_eq (e : BKApprox b) :
    e.exponent = effectiveSaving e.margin := rfl

theorem BKApprox.margin_spec (e : BKApprox b) :
    0 < (e.margin : ℝ) ∧ 22*(e.margin:ℝ) ≤ (b.δ-1)/4 ∧
    22*(e.margin:ℝ) ≤ b.scalarGap/8 ∧ 22*(e.margin:ℝ) ≤ b.δ-b.fixed.θ ∧
    22*(e.margin:ℝ) ≤ b.δ-b.moving.θ := by
  obtain ⟨h₁,u₁⟩ := e.dimension.spec
  obtain ⟨h₂,u₂⟩ := e.laplace.spec
  obtain ⟨h₃,u₃⟩ := e.radial.spec
  obtain ⟨h₄,u₄⟩ := e.angular.spec
  unfold margin
  push_cast
  let m := min (min ((e.dimension.bound:ℝ)/4) ((e.laplace.bound:ℝ)/8))
    (min (e.radial.bound:ℝ) (e.angular.bound:ℝ))
  have hm : 0 < m := by unfold m; positivity
  have hh : m ≤ min (min ((b.δ-1)/4) (b.scalarGap/8)) (min (b.δ-b.fixed.θ) (b.δ-b.moving.θ)) :=
    min_le_min (min_le_min (by linarith) (by linarith)) (min_le_min u₃ u₄)
  simp only [le_min_iff] at hh
  change 0 < m/22 ∧ 22*(m/22) ≤ _ ∧ 22*(m/22) ≤ _ ∧ 22*(m/22) ≤ _ ∧ 22*(m/22) ≤ _
  obtain ⟨⟨a,c⟩,d,f⟩ := hh
  exact ⟨by positivity,by linarith,by linarith,by linarith,by linarith⟩

end Kontorovich.ApollonianLocalGlobal
