import NonposCharge.Proofs.S06MomPro
import NonposCharge.Proofs.S05CorB

/-!
# Proposition 16.20 (`prop:insert`), Step 4: the event `M_t = ∞`

`core_path`: any two points of `𝖪` are joined in `Ω` by at most `n` segments of bounded length, `n` depends on the geometry only.
`top_le`: the estimate of `S06Mom.top_le` for any variable `Z ≤ l e^{ξ sup |H_t|}`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S16Ins

variable {d : ℕ} [NeZero d]

theorem core_path (G : Geometry d) : ∃ l R : ℝ, 0 ≤ l ∧ 0 ≤ R ∧ ∀ {K : NoiseKernel d} {ξ : ℝ}, 0 < ξ → ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (S : Setup K P) (t : ℝ≥0) (ω : Ω) (f : Space d → ℝ), Continuous f → (∀ z, f z ≤ S.H 0 t z ω) → ∀ x ∈ G.core, ∀ y ∈ G.core,
      weightedDistanceIn ξ f G.dom x y ≤ ENNReal.ofReal (Real.exp (ξ * S06Mom.supT S R t ω) * l) := by
  obtain ⟨N, hN⟩ := S05Mta.exists_geo_bound G
  set R : ℝ := max 1 N with hR
  have hdR : G.dom ⊆ cbox 0 R := fun x hx i => by
    rw [PiLp.zero_apply, sub_zero]
    exact (hN x (S05Mta.dom_sub_domPlus G hx) i).trans (le_max_right _ _)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hrad := G.rad_pos
  have hs : 0 < G.rad / 4 := by positivity
  have hs1 : G.rad / 4 ≤ 1 := by linarith [G.rad_lt_one]
  refine ⟨2 * (3 * (R + 1) / (G.rad / 4)) ^ d * (Real.sqrt d * G.rad), R, by positivity, by linarith, fun {K ξ} hξ {Ω _ P} S t ω f hf hfH x hx y hy => ?_⟩
  obtain ⟨n, z, hn, hz0, hzn, hzA, hzs⟩ := S05Cor.exists_core_chain G.isConnected_core.isPreconnected hR1 (G.core_subset.trans hdR) hs hs1 hx hy
  set E := Real.exp (ξ * S06Mom.supT S R t ω) with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hstep : ∀ a, weightedDistanceIn ξ f G.dom (z a) (z (a + 1)) ≤ ENNReal.ofReal (E * (Real.sqrt d * G.rad)) := fun a => by
    have hsub : cbox (z a) G.rad ⊆ G.dom := Sha.cbox_sub_dom G (hzA a) le_rfl
    have h1 : z (a + 1) ∈ cbox (z a) G.rad := fun i => by rw [abs_sub_comm]; exact (hzs a i).trans_eq (by ring)
    have h0 : z a ∈ cbox (z a) G.rad := fun i => by simpa using hrad.le
    refine (Con.Joined.dist_le ((Sha.joined_seg hf (PositiveQMetric.convex_cbox' _ _) h0 h1 (B := E) fun q hq => ?_).mono hsub le_rfl)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (norm_le_of_mem_cbox_S04Aco h1) hE0.le))
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((hfH q).trans ((le_abs_self _).trans (S06Mom.le_supT S t ω (hdR (hsub hq))))) hξ.le)
  have hind : ∀ k : ℕ, weightedDistanceIn ξ f G.dom (z 0) (z k) ≤ ENNReal.ofReal (k * (E * (Real.sqrt d * G.rad))) := fun k => by
    induction k with
    | zero => exact (Con.Joined.dist_le (Sha.joined_self (G.core_subset (hzA 0)))).trans zero_le
    | succ k ih =>
      refine (weightedDistanceIn_triangle ξ hf _ _ (z k) _).trans ((add_le_add ih (hstep k)).trans (le_of_eq ?_))
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; push_cast; ring
  have h := hind n
  rw [hz0, hzn] at h
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  calc (n : ℝ) * (E * (Real.sqrt d * G.rad)) ≤ 2 * (3 * (R + 1) / (G.rad / 4)) ^ d * (E * (Real.sqrt d * G.rad)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = _ := by ring

/-- `S06Mom.top_le` for any variable `Z ≤ l e^{ξ sup |H_t|}`; `c, C` are the constants of the tail of `M_t`. -/
theorem top_le (hd : 3 ≤ d) (K : NoiseKernel d) {ξ : ℝ} (hξ : 0 < ξ) (hq : charge K ξ ≤ 0) {K₁ : ℝ} (hK : 0 < K₁) {b l : ℝ} (hb : 0 ≤ b) (hl0 : 0 ≤ l)
    (G : Geometry d) (C₀ : ℝ) (P₀ : Polynomial ℝ) (m₀ : ℕ) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) {u : ℝ} (hu : 0 < u) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} (X : MeshPoints S ξ) (Θ : Set ℝ≥0) (B : ℝ≥0 → ℝ),
      IsUpperProfile S ξ Θ K₁ B → ∀ t ∈ Θ,
        (∀ m : ℕ, m₀ ≤ m → (m : ℝ≥0) ≤ t → P {ω | ¬ X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω ≤ m} ≤
          ENNReal.ofReal (C * Real.exp (-c * (m : ℝ) ^ 2 / Real.log ((m : ℝ) + 2)))) →
        ∀ Z : Ω → ℝ≥0∞, (∀ ω, Z ω ≤ ENNReal.ofReal (Real.exp (ξ * S06Mom.supT S b t ω) * l)) →
          ∫⁻ ω in {ω | X.depth ⟨G, C₀, P₀, m₀, B⟩ t ω = ⊤}, (Z ω / ENNReal.ofReal (B t)) ^ u ∂P ≤ ENNReal.ofReal C' := by
  obtain ⟨c₀, hc₀, hlow⟩ := Sha.exists_le_profile hd K hξ hq
  obtain ⟨E, hE, hsup⟩ := S06Mom.supT_moment K hb (by positivity : 0 < 2 * (u * ξ))
  set γ := |chi K ξ + 1 / 100| with hγ
  set Q := l * K₁ / c₀ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set a : ℕ → ℝ := fun n => (Q * (2 : ℝ) ^ (γ * (n : ℝ))) ^ u with ha
  have ha0 : ∀ n, 0 ≤ a n := fun n => by positivity
  set A : ℝ := C + Real.exp (c * (2 * (m₀ : ℝ) ^ 2)) with hA
  have hA0 : 0 < A := by positivity
  set g : ℕ → ℝ := fun n => Real.exp (-(c / 2) * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) with hg
  have hg0 : ∀ n, 0 < g n := fun n => Real.exp_pos _
  have hgg : ∀ n : ℕ, Real.exp (-c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2)) = g n * g n := fun n => by
    simp only [hg]; rw [← Real.exp_add]; congr 1; ring
  set τ : ℕ → ℝ := fun n => g n * a n ^ 2 * Real.exp (E * (n + 2)) + (g n)⁻¹ * (A * (g n * g n)) with hτ
  have hτ0 : ∀ n, 0 ≤ τ n := fun n => by have := hg0 n; positivity
  have hτs : Summable τ := by
    set κ := 2 * u * γ * Real.log 2 with hκ
    have h1 := (summable_exp_log (half_pos hc) ((Q ^ u) ^ 2 * Real.exp (E - κ)) (κ + E)).add (summable_exp_log (half_pos hc) A 0)
    refine h1.congr fun n => ?_
    have e1 : a n ^ 2 * Real.exp (E * (n + 2)) = Real.exp ((κ + E) * (n + 1)) * ((Q ^ u) ^ 2 * Real.exp (E - κ)) := by
      have e0 : a n = Q ^ u * Real.exp (u * γ * Real.log 2 * n) := by
        simp only [ha]
        rw [Real.mul_rpow hQ0 (by positivity), ← Real.rpow_mul two_pos.le, Real.rpow_def_of_pos two_pos]
        congr 2; ring
      rw [e0, mul_pow, ← Real.exp_nat_mul]
      have e3 : Real.exp (((2 : ℕ) : ℝ) * (u * γ * Real.log 2 * n)) * Real.exp (E * (n + 2)) = Real.exp ((κ + E) * (n + 1)) * Real.exp (E - κ) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; rw [hκ]; push_cast; ring
      calc _ = (Q ^ u) ^ 2 * (Real.exp (((2 : ℕ) : ℝ) * (u * γ * Real.log 2 * n)) * Real.exp (E * (n + 2))) := by ring
        _ = _ := by rw [e3]; ring
    have e2 : (g n)⁻¹ * (A * (g n * g n)) = A * g n := by have := (hg0 n).ne'; field_simp
    simp only [hτ]
    rw [mul_assoc (g n), e1, e2, zero_mul, Real.exp_zero, one_mul]
    simp only [hg]; ring
  refine ⟨1 + ∑' n, τ n, add_pos_of_pos_of_nonneg one_pos (tsum_nonneg hτ0), fun {Ω _ P S} X Θ B hB t ht htail Z hZ => ?_⟩
  have := S.isProbabilityMeasure
  set D : DepthParam d := ⟨G, C₀, P₀, m₀, B⟩ with hD
  set n := ⌊t⌋₊ with hn
  have hnt : (n : ℝ≥0) ≤ t := Nat.floor_le zero_le
  have hBt : 0 < B t := hB.pos t ht
  -- the lower bound of the profile
  have hBl : l / B t ≤ Q * (2 : ℝ) ^ (γ * (n : ℝ)) := by
    have hΘ : t - n ∈ Θ := by
      rcases hB.index with h | h
      · rw [h] at ht ⊢
        obtain ⟨k, rfl⟩ := ht
        exact ⟨k - n, by simp⟩
      · rw [h]; trivial
    have h1 := hlow hB _ hΘ (by rw [tsub_le_iff_left, add_comm]; exact (Nat.lt_floor_add_one t).le.trans_eq (by rw [add_comm]))
    have h2 := h1.trans (hB.sub_le t ht n hnt)
    have h3 : (2 : ℝ) ^ ((chi K ξ + 1 / 100) * (n : ℝ)) ≤ (2 : ℝ) ^ (γ * (n : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_mul_of_nonneg_right (le_abs_self _) n.cast_nonneg)
    have h4 : c₀ ≤ K₁ * (2 : ℝ) ^ (γ * (n : ℝ)) * B t := h2.trans (by gcongr)
    rw [div_le_iff₀ hBt]
    calc l = l / c₀ * c₀ := by field_simp
      _ ≤ l / c₀ * (K₁ * (2 : ℝ) ^ (γ * (n : ℝ)) * B t) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = _ := by rw [hQ]; ring
  have hseg : ∀ ω, (Z ω / ENNReal.ofReal (B t)) ^ u ≤ ENNReal.ofReal (a n * Real.exp (u * ξ * S06Mom.supT S b t ω)) := fun ω => by
    have h1 := hZ ω
    have h2 : Z ω / ENNReal.ofReal (B t) ≤
        ENNReal.ofReal (Q * (2 : ℝ) ^ (γ * (n : ℝ)) * Real.exp (ξ * S06Mom.supT S b t ω)) := by
      refine (ENNReal.div_le_div_right h1 _).trans ?_
      rw [← ENNReal.ofReal_div_of_pos hBt]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_div_assoc, mul_comm]
      exact mul_le_mul_of_nonneg_right hBl (Real.exp_pos _).le
    refine (ENNReal.rpow_le_rpow h2 hu.le).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) hu.le, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 3; ring
  have hprob : P {ω | X.depth D t ω = ⊤} ≤ ENNReal.ofReal (A * (g n * g n)) := by
    rw [← hgg]
    have hpos := Real.exp_pos (-c * (n : ℝ) ^ 2 / Real.log ((n : ℝ) + 2))
    by_cases hmn : m₀ ≤ n
    · refine (measure_mono fun ω hω => ?_).trans ((htail n hmn hnt).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (by rw [hA]; linarith [Real.exp_pos (c * (2 * (m₀ : ℝ) ^ 2))]) hpos.le)))
      intro hle
      rw [show X.depth D t ω = ⊤ from hω, top_le_iff] at hle
      exact ENat.natCast_ne_top n hle
    · refine prob_le_one.trans ?_
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ((S05Mta.one_le_tail hc (not_le.1 hmn).le).trans (mul_le_mul_of_nonneg_right (by rw [hA]; linarith) hpos.le))
  obtain ⟨hF1, hF2⟩ := hsup S t
  have hF3 : ENNReal.ofReal (Real.exp (E * (t + 1))) ≤ ENNReal.ofReal (Real.exp (E * (n + 2))) := by
    have h1 : (t : ℝ) < n + 1 := by exact_mod_cast Nat.lt_floor_add_one t
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hE.le))
  simp only [mul_assoc] at hF1 hF2
  refine (lintegral_mono hseg).trans ((S05Cor.piece (f := fun ω => u * ξ * S06Mom.supT S b t ω) (ha0 n) (hg0 n) (by simpa only [mul_assoc] using hF1)
    (by simpa only [mul_assoc] using hF2.trans hF3) hprob (Real.exp_pos _).le (by have := hg0 n; positivity) fun ω _ => le_rfl).trans ?_)
  refine ENNReal.ofReal_le_ofReal ?_
  have := hτs.le_tsum n fun j _ => hτ0 j
  linarith

end NonposCharge.Proofs.S16Ins
