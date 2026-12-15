module
public import Kontorovich.ApollonianLocalGlobal.SpinInnerInterval
public import Kontorovich.ApollonianLocalGlobal.SpinNetProduct
public import Kontorovich.ApollonianLocalGlobal.SpinNetPacking
public import Kontorovich.ApollonianLocalGlobal.SpinCapMass

/-! BK (5.23). Disjoint products of buffered caps with independently centered radial intervals. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open Finset MeasureTheory AddCircle CircleMethod
open scoped InnerProductSpace Classical

open scoped Matrix.Norms.Frobenius Matrix

theorem spin_inner_cells (A : BisectorCartan) (ν : Measure BisectorSphere) [IsProbabilityMeasure ν]
    (s : Seed) (σ : Equiv.Perm (Fin 4)) (p : ℕ × ℕ)
    (I : Finset ℕ) (G : ℕ → bkAppendixGroup) (S : Finset ℕ) (hS : S ⊆ I)
    (x y : BisectorSphere) (D κ R T₀ Y T N n K F r m : ℝ)
    (hy : 2 < Y) (hy' : T₀ ≤ Y) (ht : 0 < T) (hn : 0 < N)
    (hn₁ : N ≤ n) (hn₂ : n ≤ 2*N) (hk : 1 ≤ K) (hf : 1 ≤ F) (hr : 0 < r)
    (hr₁ : r ≤ 1) (hR : 10*r ≤ R) (hm : 0 ≤ m)
    (hx : m ≤ (ν (bisectorCap x (R/2))).toReal/4913)
    (hz : m ≤ (ν (bisectorCap (sphereNeg y) (R/2))).toReal/4913)
    (hρ : ∀ z, ∃ t ∈ Set.Icc r (2*r), bisectorCapBoundaryBound ν D κ z t)
    (he : ∀ i ∈ S, spinBendScale s (G i) * (32+256*r*Y) ≤ T/100)
    (he' : ∀ i ∈ S, (2*(2*(p.1:ℝ))^2 + 4*(2*(p.1:ℝ))*p.2 + 2*(p.2:ℝ)^2 + 1) *
      (spinBendScale s (G i) * (32+256*r*Y)) ≤ N/K)
    (hgood : ∀ i ∈ S, ∀ z ∈ bisectorCap x R, ∀ t ∈ bisectorCap y R,
      let f := spinInnerSlope s σ (G i) p z t
      T/50 < Y*spinInnerQuad s (G i) z t (σ 0) ∧ 0 < f ∧
        (1+1/F)*Y ≤ n/f ∧ n/f ≤ (2-1/F)*Y) :
    ∃ (J : Finset ℕ) (V : ℕ → InnerCell ℕ),
      (J : Set ℕ).PairwiseDisjoint (fun j => (V j).points A) ∧
      (∀ j ∈ J, let Z := V j
        Z.first ∈ I ∧ 0 ≤ Z.r ∧ Z.r ≤ 2 ∧ 0 ≤ Z.u ∧ Z.u ≤ 2 ∧
        bisectorCapBoundaryBound ν D κ Z.left Z.r ∧ bisectorCapBoundaryBound ν D κ Z.right Z.u ∧
        T₀ ≤ Z.lo ∧ Z.lo ≤ Z.hi) ∧
      (∀ j ∈ J, Y ≤ (V j).lo ∧ (V j).lo + Y/(8*F*K) ≤ (V j).hi ∧ (V j).hi ≤ 2*Y) ∧
      (∀ j ∈ J, ∀ g ∈ (V j).region A,
        let M := spinEmbed (G (V j).first)*g
        T/100 < spinQuad s.bend M (σ 0) ∧ |spinCellValue s σ p M - n| < 2*N/K) ∧
      (S.card:ℝ)*m^2 ≤ (∑ j ∈ J, (V j).angular ν) ∧
      (J.card:ℝ) ≤ (S.card:ℝ)*(512*r^(-3:ℝ))^2 := by
  choose ρ hrad hbound using hρ
  obtain ⟨P,hP,hPd,hPm,hPc⟩ := exists_spin_net_packing ν x r R hr hr₁ hR ρ hrad
  obtain ⟨Q,hQ,hQd,hQm,hQc⟩ := exists_spin_net_packing ν (sphereNeg y) r R hr hr₁ hR ρ hrad
  have hc (z) : z ∈ bisectorCap z (ρ z) := by
    change dist z z < ρ z
    rw [dist_self]
    exact hr.trans_le (hrad z).1
  have hQ' (t) (ht : t ∈ Q) : sphereNeg t ∈ bisectorCap y R := by
    have h : t ∈ bisectorCap (sphereNeg y) R := hQ t ht (hc t)
    change dist t.val (-y.val) < R at h
    change dist (-t.val) y.val < R
    rwa [← dist_neg_neg (-t.val) y.val, neg_neg]
  choose! l b hh using fun i hi z hzi t hti =>
    spin_inner_interval A s σ (G i) p z (sphereNeg t) Y T N n K F r hy ht hn hn₁ hn₂ hk hf hr
      (he i hi) (he' i hi)
      (hgood i hi z (hP z hzi (hc z)) (sphereNeg t) (hQ' t hti)).1
      (hgood i hi z (hP z hzi (hc z)) (sphereNeg t) (hQ' t hti)).2.1
      (hgood i hi z (hP z hzi (hc z)) (sphereNeg t) (hQ' t hti)).2.2.1
      (hgood i hi z (hP z hzi (hc z)) (sphereNeg t) (hQ' t hti)).2.2.2
  obtain ⟨J,V,hv,_,hd,hmass,hcard⟩ := exists_spin_net_product A ν S (fun _ => P) (fun _ => Q)
    ρ l b m (512*r^(-3:ℝ)) hm (fun _ _ => hPd) (fun _ _ => hQd)
    (fun _ _ => hx.trans hPm) (fun _ _ => hz.trans hQm) (fun _ _ => hPc) (fun _ _ => hQc)
  have hpos : 0 < Y := by linarith
  have hk' := zero_lt_one.trans_le hk
  have hf' := zero_lt_one.trans_le hf
  have hinterval (j) (hj : j ∈ J) : Y ≤ (V j).lo ∧ (V j).lo + Y/(8*F*K) ≤ (V j).hi ∧
      (V j).hi ≤ 2*Y := by
    obtain ⟨hi,hz',ht',_,_,_,hl,hb⟩ := hv j hj
    rw [hl,hb]
    have h := hh _ hi _ hz' _ ht'
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  refine ⟨J,V,hd,?_,hinterval,?_,hmass,hcard⟩
  · intro j hj
    obtain ⟨hi,_,_,hl,hu,_,_,_⟩ := hv j hj
    obtain ⟨ha,hb,_⟩ := hinterval j hj
    dsimp only
    rw [hl,hu]
    have hrange (z) : 0 ≤ ρ z ∧ ρ z ≤ 2 := ⟨hr.le.trans (hrad z).1,(hrad z).2.trans (by linarith)⟩
    exact ⟨hS hi,(hrange _).1,(hrange _).2,(hrange _).1,(hrange _).2,hbound _,hbound _,
      hy'.trans ha,(le_add_of_nonneg_right (by positivity)).trans hb⟩
  · intro j hj g hg
    obtain ⟨hi,hz',ht',hl,hu,_,ha,hb⟩ := hv j hj
    have hg₁ : (V j).lo ≤ bisectorFrobeniusSq g := hg.2
    have hg₂ : bisectorFrobeniusSq g < (V j).hi := hg.1.2.2.2.2.2
    have hg₃ : dist (A.left g) (V j).left < (V j).r := hg.1.2.2.1
    have hg₄ : dist (A.right g) (sphereNeg (V j).right) < (V j).u := sphereNeg_cap hg.1.2.2.2.1
    rw [ha] at hg₁
    rw [hb] at hg₂
    rw [hl] at hg₃
    rw [hu] at hg₄
    exact (hh _ hi _ hz' _ ht').2.2.2 g ⟨hg₁,hg₂⟩ (hg₃.le.trans (hrad _).2) (hg₄.le.trans (hrad _).2)

end Kontorovich.ApollonianLocalGlobal
