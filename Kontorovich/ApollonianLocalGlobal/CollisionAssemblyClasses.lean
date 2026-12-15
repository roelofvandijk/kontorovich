module

public import Kontorovich.ApollonianLocalGlobal.CollisionAssembly

noncomputable section
public section
namespace Kontorovich.ApollonianLocalGlobal

open TauCeti

/-- BK Lemma 5.11, with the divisor loss explicit. A set of representatives
of distinct proper classes injects into the normalized root keys. The bound
also applies to representatives of distinct GL(2,ℤ) classes. -/
theorem collision_class_count_le (S : Finset (BinaryQuadraticForm ℤ)) (a z : ℕ)
    (hz : 0 < z)
    (hS : ∀ F ∈ S, ∃ B u v : ℤ, F.b = 2*B ∧ F.a*F.c-B^2 = (a : ℤ)^2 ∧
      F.eval u v = z)
    (hclasses : ∀ F ∈ S, ∀ G ∈ S, (∃ g : CollisionSL2, g • F = G) → F = G) :
    (S.card : ℝ) ≤ (z.divisors.card : ℝ) * (2 : ℝ)^z.primeFactors.card *
      Real.sqrt (Nat.gcd z (a^2) : ℝ) := by
  classical
  have hn (F : S) : ∃ (q b c : ℤ) (g : CollisionSL2),
      0 < q ∧ 0 ≤ b ∧ b < q ∧ q*c-b^2 = (a : ℤ)^2 ∧ q ∣ (z : ℤ) ∧
        g • F.val = ⟨q,2*b,c⟩ := by
    obtain ⟨B, u, v, hB, hdet, hval⟩ := hS F.val F.property
    rw [BinaryQuadraticForm.eval_def, hB] at hval
    obtain ⟨q,b,c,g,hq,hb,hbq,hdisc,hzq,hform,_,_⟩ :=
      collisionAssembly_normalize F.val.a B F.val.c a u v z hdet hval (by exact_mod_cast hz)
    have hF : F.val = ⟨F.val.a, 2*B, F.val.c⟩ := by ext <;> simp [hB]
    refine ⟨q,b,c,g,hq,hb,hbq,hdisc,⟨(Int.gcd u v : ℤ)^2, by rw [hzq]; ring⟩, ?_⟩
    rwa [hF]
  choose q b c g hq hb hbq hdisc hdiv hnorm using hn
  let key (F : S) := ((q F).natAbs, (b F).natAbs)
  have hcq (F : S) : ((q F).natAbs : ℤ) = q F := Int.natAbs_of_nonneg (hq F).le
  have hcb (F : S) : ((b F).natAbs : ℤ) = b F := Int.natAbs_of_nonneg (hb F)
  have hm (F : S) : key F ∈ collisionNormalKeys a z := by
    apply Finset.mem_biUnion.mpr
    refine ⟨(q F).natAbs, Nat.mem_divisors.mpr ⟨Int.natCast_dvd_natCast.mp ?_, hz.ne'⟩,
      Finset.mem_image.mpr ⟨(b F).natAbs, ?_, rfl⟩⟩
    · (expose_names; exact Int.natAbs_dvd.mpr (hdiv F))
    · apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_range.mpr (by exact_mod_cast (show ((b F).natAbs : ℤ) <
        ((q F).natAbs : ℤ) by rw [hcb F, hcq F]; exact hbq F)), ?_⟩
      have hd : ((q F).natAbs : ℤ) ∣ (b F)^2 + (a : ℤ)^2 := by
        refine ⟨c F, ?_⟩
        rw [hcq F]
        linarith [hdisc F]
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
      rw [← hcb F] at h
      simpa only [Int.cast_add, Int.cast_pow, Int.cast_natCast] using h
  have hinj : Function.Injective key := by
    intro F G he
    have hq' := congrArg (fun w : ℕ × ℕ => (w.1 : ℤ)) he
    have hb' := congrArg (fun w : ℕ × ℕ => (w.2 : ℤ)) he
    change ((q F).natAbs : ℤ) = ((q G).natAbs : ℤ) at hq'
    change ((b F).natAbs : ℤ) = ((b G).natAbs : ℤ) at hb'
    rw [hcq F, hcq G] at hq'
    rw [hcb F, hcb G] at hb'
    have hc' : c F = c G := by
      have hh := hdisc F
      rw [hq', hb'] at hh
      exact mul_left_cancel₀ (hq G).ne' (by linarith [hh, hdisc G])
    apply Subtype.ext
    apply hclasses F.val F.property G.val G.property
    refine ⟨(g G)⁻¹ * g F, ?_⟩
    rw [mul_smul, hnorm F, hq', hb', hc', ← hnorm G, inv_smul_smul]
  have hcard : S.card ≤ (collisionNormalKeys a z).card := by
    simpa only [Finset.card_univ, Fintype.card_coe] using
      Finset.card_le_card_of_injOn (s := Finset.univ) key (fun F _ => hm F) hinj.injOn
  exact (by exact_mod_cast hcard : (S.card : ℝ) ≤ (collisionNormalKeys a z).card).trans
    (collisionNormalKeys_card_le a z hz)

end Kontorovich.ApollonianLocalGlobal
