module
public import Kontorovich.ApollonianLocalGlobal.SpinInnerApprox

/-! BK (5.23). Choose the inner cap radius to absorb the bend and phase errors. -/
noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal
open scoped Matrix.Norms.Frobenius

theorem spin_inner_errors (s : Seed) {R : ℝ} (hR : 0 < R) :
    ∃ L : ℝ, 1 ≤ L ∧
      ∀ (Y₁ Y₂ T X N C K : ℝ) (G : SpinList Y₁) (p : ℕ × ℕ),
        0 < Y₁ → 0 < Y₂ → 0 < T → 100 ≤ X → 0 < N → 1/9 ≤ C → 1 ≤ K →
        Y₁*Y₂ = T → C*T*X^2 = (81/1000)*(2*N) → L*K ≤ Y₂ →
        2*(p.1:ℝ)/X ∈ Set.Icc (5/4) (7/4) → (p.2:ℝ)/X ∈ Set.Icc (5/4) (7/4) →
        let r := 1/(L*K)
        0 < r ∧ r ≤ 1 ∧ 10*r ≤ R ∧
        (∀ i ∈ G.indices, spinBendScale s (G.lift i) * (32+256*r*Y₂) ≤ T/100) ∧
        (∀ i ∈ G.indices,
          (2*(2*(p.1:ℝ))^2 + 4*(2*(p.1:ℝ))*p.2 + 2*(p.2:ℝ)^2 + 1) *
            (spinBendScale s (G.lift i) * (32+256*r*Y₂)) ≤ N/K) := by
  let M := ‖GaussianInt.toComplex.mapMatrix (spinForm s.bend)‖
  let L := max 1 (max (10/R) (230400*M))
  have hL : 1 ≤ L := le_max_left _ _
  have hRL : 10 / R ≤ L := (le_max_left _ _).trans (le_max_right _ _)
  have hML : 230400*M ≤ L := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨L, hL, ?_⟩
  intro Y₁ Y₂ T X N C K G p hY₁ hY₂ hT hX _hN hC hK hprod hscale hsize hp₁ hp₂
  let r := 1/(L*K)
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hLK : 0 < L*K := mul_pos hLpos hKpos
  have hr : 0 < r := one_div_pos.mpr hLK
  have hr₁ : r ≤ 1 := (div_le_iff₀ hLK).2 (by simpa using one_le_mul_of_one_le_of_one_le hL hK)
  have hr₂ : 1 ≤ r*Y₂ := by
    change 1 ≤ 1/(L*K)*Y₂
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ hLK).2 (by simpa using hsize)
  have hr₃ : 10*r ≤ R := by
    change 10*(1/(L*K)) ≤ R
    rw [mul_one_div]
    refine (div_le_iff₀ hLK).2 (((div_le_iff₀ hR).1 hRL).trans ?_)
    rw [mul_comm L R]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hLpos.le hK) hR.le
  have hXpos : 0 < X := by linarith
  have hpoly :
      2*(2*(p.1:ℝ))^2 + 4*(2*(p.1:ℝ))*p.2 + 2*(p.2:ℝ)^2 + 1 ≤ 26*X^2 := by
    have hu := (div_le_iff₀ hXpos).1 hp₁.2
    have hv := (div_le_iff₀ hXpos).1 hp₂.2
    have hsum : 2*(p.1:ℝ) + p.2 ≤ (7/2)*X := by linarith only [hu,hv]
    have hsq := mul_self_le_mul_self (show 0 ≤ 2*(p.1:ℝ) + p.2 by positivity) hsum
    have hXsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) (show 1 ≤ X by linarith)
    nlinarith only [hsq,hXsq]
  have hB (i : ℕ) (hi : i ∈ G.indices) :
      spinBendScale s (G.lift i) * (32+256*r*Y₂) ≤ T/(100*K) := by
    have hs : spinBendScale s (G.lift i) ≤ 4*M*(2*Y₁) :=
      G.height i hi (4*M) (by unfold M; positivity)
    have hM : 0 ≤ M := norm_nonneg _
    calc
      _ ≤ (4*M*(2*Y₁))*(288*r*Y₂) :=
        mul_le_mul hs (by linarith only [hr₂]) (by positivity) (by positivity)
      _ = (230400*M)*r*T/100 := by rw [← hprod]; ring
      _ ≤ L*r*T/100 := by gcongr
      _ = T/(100*K) := by dsimp [r]; field_simp
  have hNlower : (26/100)*(T*X^2) ≤ N := by
    have h := mul_le_mul_of_nonneg_right hC (show 0 ≤ T*X^2 by positivity)
    nlinarith only [h,hscale,sq_nonneg X, hT]
  refine ⟨hr, hr₁, hr₃, ?_, ?_⟩
  · intro i hi
    refine (hB i hi).trans ((div_le_div_iff_of_pos_left hT (by positivity) (by positivity)).2 ?_)
    linarith only [hK]
  · intro i hi
    have hn : 0 ≤ bisectorFrobeniusSq (spinEmbed (G.lift i)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    calc
      _ ≤ (26*X^2)*(T/(100*K)) :=
        mul_le_mul hpoly (hB i hi) (by unfold spinBendScale; positivity) (by positivity)
      _ = ((26/100)*(T*X^2))/K := by field_simp
      _ ≤ N/K := div_le_div_of_nonneg_right hNlower hKpos.le

end Kontorovich.ApollonianLocalGlobal
