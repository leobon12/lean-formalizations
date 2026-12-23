import NonposCharge.Proofs.S09Cert
import NonposCharge.Proofs.S09Sta
import NonposCharge.Proofs.S11Prof
import NonposCharge.Checks.S11

/-!
# Proposition 11.17 (`prop:count`), Step 1: the constants `Λ(Λ₁,a)`, `ℓ₀(Λ)` and the list of profiles, from the proved lemmas

They come from Lemmas 9.6, 9.7(b) and 11.11.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric LQGMetric.MetricGeometry
open HigherDimLFPP.DGZ (cbox obox)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.Cnt

variable {d : ℕ} [NeZero d] {K : NoiseKernel d} {ξ : ℝ}

omit [NeZero d] in
/-- `Λ(Λ_1,a)` exists: all large `Λ` have the property `IsStableLevel` (Lemma 9.6). -/
theorem exists_stableLevel (hd : 3 ≤ d) (hξ : 0 < ξ) (q : ℝ) (L₁ : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → IsStableLevel d ξ q L₁ a L := by
  obtain ⟨C, -, hC⟩ := certificate_stable hd hξ q
  refine ⟨⌈C * 1 ^ 2 * Real.exp (2 * ξ * a) * (L₁ + a + 1)⌉₊, fun L hL η D E hη hD hE g hg hga h => ?_⟩
  have h1 := (hC L₁ 1 a le_rfl ha L (Nat.ceil_le.1 hL) ⊤ η D E hη hD hE g hg 1 (by simp) 1 (by simp)).1 hga h
  simp only [one_mul] at h1
  exact h1

/-- `ℓ_0(Λ)` exists (Lemma 9.7(b), with `φ = |·|_∞` and `I = [5,6]`). -/
theorem exists_crossConst (hd : 3 ≤ d) (hξ : 0 < ξ) (q : ℝ) (L : ℕ) : ∃ ell0 : ℝ, IsCrossConst d ξ q L ell0 := by
  obtain ⟨C, -, hC⟩ := certificate_consequences hd hξ q
  have hpos : (0 : ℝ) < 2 ^ (-(C * L * (L + 8 : ℕ))) := Real.rpow_pos_of_pos two_pos _
  refine ⟨min (1 / 2) (2 ^ (-(C * L * (L + 8 : ℕ)))), ⟨lt_min (by norm_num) hpos, (min_le_left _ _).trans_lt (by norm_num)⟩, ?_⟩
  intro η D E hη hD hE hcert AP T P hP
  let φ : Space d → ℝ := fun x => ‖WithLp.ofLp x‖
  have hφ : Continuous φ := continuous_norm.comp (PiLp.continuous_ofLp 2 _)
  have hsph : ∀ {x : Space d} {r : ℝ}, 0 ≤ r → x ∈ lsph 0 r → φ x = r := fun {x r} hr hx => by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg hr).2 fun i => by simpa using hx.1 i) (not_lt.1 fun h => hx.2 fun i => ?_)
    have h2 := norm_le_pi_norm (WithLp.ofLp x) i
    rw [Real.norm_eq_abs] at h2
    simpa using h2.trans_lt h
  have hc : ContinuousOn (φ ∘ P) (Icc 0 T) := (hφ.comp hD.continuous_val).comp_continuousOn hP.curve.2
  have hivt : Icc 5 6 ⊆ (φ ∘ P) '' Icc 0 T := by
    have h := intermediate_value_Icc hP.pos.le hc
    simpa only [Function.comp_apply, hsph (by norm_num) hP.start, hsph (by norm_num) hP.stop] using h
  have hfirst : ∀ τ : ℝ, ∃ s, τ ∈ Icc (5 : ℝ) 6 → s ∈ Icc 0 T ∧ φ (P s) = τ ∧ ∀ s' ∈ Ico 0 s, φ (P s') ≠ τ := fun τ => by
    by_cases hτ : τ ∈ Icc (5 : ℝ) 6
    swap; · exact ⟨0, fun h => absurd h hτ⟩
    obtain ⟨s₁, hs₁, hs₁'⟩ := hivt hτ
    have hK : IsCompact (Icc 0 T ∩ (φ ∘ P) ⁻¹' {τ}) := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
    obtain ⟨s, hs⟩ := hK.exists_isLeast ⟨s₁, hs₁, hs₁'⟩
    exact ⟨s, fun _ => ⟨hs.1.1, hs.1.2, fun s' hs' h => absurd (hs.2 ⟨⟨hs'.1, hs'.2.le.trans hs.1.1.2⟩, h⟩) (not_le.2 hs'.2)⟩⟩
  choose t ht using hfirst
  have hlen := hP.len_le 0 T le_rfl hP.pos.le le_rfl
  rw [sub_zero] at hlen
  have hlev : IsLevelPath D φ P 0 T 5 6 (P ∘ t) (L + 8) :=
    { lip := fun y z r hz => by
        have hr : 0 ≤ r := (abs_nonneg _).trans (hz 0)
        rw [abs_sub_comm]
        refine (abs_norm_sub_norm_le _ _).trans ((pi_norm_le_iff_of_nonneg hr).2 fun i => ?_)
        simpa using hz i
      curve := hP.curve
      mem := fun s hs => ⟨cbox_mono 0 (by norm_num) (hP.mapsTo hs).1, fun h => (hP.mapsTo hs).2 fun i => (h i).trans (by norm_num)⟩
      finite := (hlen.trans_lt ENNReal.ofReal_lt_top).ne
      sub := by rw [← image_comp]; exact hivt
      long := by
        have h1 : (5 : ℝ) - (L + 8 : ℕ) ≤ 0 := by push_cast; linarith [(Nat.cast_nonneg L : (0 : ℝ) ≤ L)]
        exact (Real.rpow_le_one_of_one_le_of_nonpos one_le_two h1).trans (by norm_num)
      first := fun τ hτ => ⟨t τ, (ht τ hτ).1, (ht τ hτ).2.1, rfl, (ht τ hτ).2.2⟩ }
  have h := ((hC L ⊤ η D E hη hD hE hcert D (Or.inl rfl) (L + 8) (Nat.le_add_right _ _) le_top φ P 0 T 5 6 (P ∘ t) hlev).2.1).trans hlen
  have h2 := (ENNReal.ofReal_le_ofReal_iff hP.pos.le).1 h
  exact (min_le_right _ _).trans (by norm_num at h2 ⊢; exact h2)

/-- The enumeration of the profiles exists: there are countably many data with rational `λ, μ` (Lemma 11.11). -/
theorem exists_profileList (hd : 3 ≤ d) (hξ : 0 < ξ) (b₀ : ℕ) : ∃ v : ℕ → TestNoise d, IsProfileList K ξ b₀ v := by
  let I := {q : (Fin 4 → Finset (ℤ × Zd d)) × ℚ × ℚ //
    IsProfileData (cubeUnion (q.1 0)) (cubeUnion (q.1 1)) (cubeUnion (q.1 2)) (cubeUnion (q.1 3)) q.2.1 q.2.2}
  have h0 : cubeUnion (∅ : Finset (ℤ × Zd d)) = ∅ := by simp [cubeUnion]
  have : Nonempty I := ⟨⟨(fun _ => ∅, 1 / 4, 1 / 2), by simpa only [h0] using isProfileData_empty⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat I
  choose w hw using fun q : I => exists_profile (K := K) hd hξ b₀ _ _ _ _ _ _ q.2
  refine ⟨fun i => w (e i), fun A Ap V Vp lam mu h => ?_, fun i => ⟨_, _, _, _, _, _, (e i).2, hw (e i)⟩⟩
  obtain ⟨T₁, rfl⟩ := h.cubical A (by simp)
  obtain ⟨T₂, rfl⟩ := h.cubical Ap (by simp)
  obtain ⟨T₃, rfl⟩ := h.cubical V (by simp)
  obtain ⟨T₄, rfl⟩ := h.cubical Vp (by simp)
  obtain ⟨i, hi⟩ := he ⟨(![T₁, T₂, T₃, T₄], lam, mu), h⟩
  exact ⟨i, by have h1 := hw (e i); simp only [hi] at h1 ⊢; exact h1⟩

end NonposCharge.Proofs.Cnt
