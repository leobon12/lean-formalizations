import PositiveQMetric.Prelim.E24Stages
import PositiveQMetric.Prelim.E24Eventual
import PositiveQMetric.Field.AnnularCount

/-!
# E-24: the almost-sure every-point density of local tests (Lemma 2.3 route)

§13 consequence 4 (paper text lines 2773–2778), in the stage form of Lemma 2.9's last
assertion: for events that are local tests of the field modulo additive constants, with
small marginal failure at rational centres, almost surely, in every integer box and at all
large stages `s`, every point `x` has a centre `z` (within half the smallest candidate radius,
in the cubical norm) at which at least a fraction `1-q` of the candidate levels
`m = s + L i`, `i ≤ s/L`, succeed. The radii `2^{-m}` are separated by Lemma 2.3's factor,
so no colouring is needed; Borel–Cantelli is E-24's `e24_eventually_all_net_points`.
Points live on `Fin d → ℝ` with the sup norm (S14's carrier); the field restriction annuli
are Euclidean annuli of `HigherDimLFPP.Rd d`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

/-- Grid points of mesh `(1/2)^(2s)/2` in `[-R,R]^d` have rational coordinates. -/
theorem e24_grid_rational {d : ℕ} (R : ℕ) (s : ℕ) {g : HigherDimLFPP.Rd d}
    (hg : g ∈ HigherDimLFPP.Osc.grid (0 : HigherDimLFPP.Rd d) (R : ℝ) ((1 / 2 : ℝ) ^ (2 * s) / 2)) :
    ∀ i, ∃ r : ℚ, (WithLp.ofLp g) i = (r : ℝ) := by
  obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hg
  intro i
  refine ⟨-(R : ℚ) + (1 / 2 : ℚ) ^ (2 * s) / 2 * ((k i : ℕ) : ℚ), ?_⟩
  rw [HigherDimLFPP.Osc.gridPt_apply]
  push_cast
  simp

open Classical in
/-- **The almost-sure every-point density of local tests at prescribed fraction `1-q`.**
Constants: `L` from Lemma 2.3 (depends only on `d, a, b`), then `p₀` from `q`. -/
theorem e24_everyPoint_density_of_local {d : ℕ} (hd : 1 ≤ d) {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ q : ℝ, 0 < q → ∃ p₀ : ℝ, 0 < p₀ ∧ p₀ ≤ 1 ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (h : Ω → DistRd d), IsWholeSpaceLGF h P →
      ∀ bad : (Fin d → ℝ) → ℕ → Set Ω,
      (∀ (z : Fin d → ℝ) (m : ℕ), ∃ F : Set Ω, MeasurableSet[restrictionSigma h
          (ann (WithLp.toLp 2 z) (a * (2⁻¹ : ℝ) ^ m) (b * (2⁻¹ : ℝ) ^ m))] F ∧
        bad z m =ᵐ[P] F) →
      (∀ (z : Fin d → ℝ) (m : ℕ), (∀ i, ∃ r : ℚ, z i = (r : ℝ)) →
        P (bad z m) ≤ ENNReal.ofReal p₀) →
      ∀ᵐ ω ∂P, ∀ R : ℕ, ∀ᶠ s in atTop, ∀ x : Fin d → ℝ, ‖x‖ ≤ R → ∃ z : Fin d → ℝ,
        (∀ i, ∃ r : ℚ, z i = (r : ℝ)) ∧
        (∀ i : Fin (s / L + 1), ‖x - z‖ < (1 / 2) * (2⁻¹ : ℝ) ^ (s + L * i.val)) ∧
        (1 - q) * ((s / L + 1 : ℕ) : ℝ) ≤
          ((Finset.univ.filter (fun i : Fin (s / L + 1) =>
            ω ∉ bad z (s + L * i.val))).card : ℝ) := by
  obtain ⟨κ, hκ, L₀, hcount⟩ := annular_bad_event_count hd ha hab (p := 2) (by norm_num)
  refine ⟨L₀ + 1, by omega, fun q hq => ?_⟩
  set L := L₀ + 1 with hLdef
  have hL : 0 < L := by omega
  set B : ℝ := 2 * d * L * Real.log 2 + 1 with hB
  have hB0 : 0 ≤ B := by positivity
  set θ : ℝ := Real.exp (-B) / 2 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by
    have := Real.exp_le_one_iff.2 (by linarith : -B ≤ 0)
    rw [hθ]; linarith
  set p₀ : ℝ := θ ^ (2 / q) with hp₀
  have hp₀0 : 0 < p₀ := Real.rpow_pos_of_pos hθ0 _
  have hp₀1 : p₀ ≤ 1 := Real.rpow_le_one hθ0.le hθ1 (by positivity)
  refine ⟨p₀, hp₀0, hp₀1, ?_⟩
  intro Ω _ P _ h hh bad hloc hmarg
  choose F hFm hbadF using hloc
  refine ae_all_iff.2 fun R => ?_
  -- the stage nets and the failure events at net points
  let τ : ℕ → ℝ := fun s => (1 / 2 : ℝ) ^ (2 * s) / 2
  have hτ : ∀ s, 0 < τ s := fun s => by positivity
  let net : ℕ → Finset (HigherDimLFPP.Rd d) := fun s => HigherDimLFPP.Osc.grid (0 : HigherDimLFPP.Rd d) (R : ℝ) (τ s)
  let n : ℕ → ℕ := fun s => s / L + 1
  let fail : ℕ → HigherDimLFPP.Rd d → Set Ω := fun s g =>
    {ω | q * (n s : ℝ) ≤ ((Finset.univ.filter (fun i : Fin (n s) =>
      ω ∈ bad (WithLp.ofLp g) (s + L * i.val))).card : ℝ)}
  have htail : ∀ s g, g ∈ net s → P.real (fail s g) ≤ 2 * Real.exp (-B * n s) := by
    intro s g hg
    have hrat := e24_grid_rational (d := d) R s hg
    let r : ℕ → ℝ := fun i => (2⁻¹ : ℝ) ^ (s + L * i)
    have hr : ∀ i, 0 < r i := fun i => by positivity
    have hstep : ∀ i, r (i + 1) ≤ (1 / 2 : ℝ) ^ L₀ * r i := by
      intro i
      have e : r (i + 1) = (2⁻¹ : ℝ) ^ L * r i := by
        simp only [r]; rw [← pow_add]; congr 1; ring
      rw [e, one_div]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) (hr i).le
    let E : Fin (n s) → Set Ω := fun i => F (WithLp.ofLp g) (s + L * i.val)
    have hgg : WithLp.toLp 2 (WithLp.ofLp g) = g := rfl
    have hc := hcount P h hh g (fun _ => g) r hr hstep
      (fun i => by simp only [sub_self, norm_zero]; exact (mul_pos hκ (hr i)).le) (n s)
      (fun i => ann g (a * r i) (b * r i)) E (fun i => subset_rfl)
      (fun i => by simpa [E, r, hgg] using hFm (WithLp.ofLp g) (s + L * i.val))
      p₀ q hp₀0.le hp₀1 hq.le (fun i => by
        have hm := hmarg (WithLp.ofLp g) (s + L * i.val) hrat
        rw [measure_congr (hbadF _ _)] at hm
        exact ENNReal.toReal_le_of_le_ofReal hp₀0.le hm)
    have hae : ∀ᵐ ω ∂P, ∀ i : Fin (n s),
        (ω ∈ bad (WithLp.ofLp g) (s + L * i.val) ↔ ω ∈ E i) := by
      refine ae_all_iff.2 fun i => ?_
      filter_upwards [hbadF (WithLp.ofLp g) (s + L * i.val)] with ω hω
      exact Iff.of_eq (congrArg (fun s : Prop => s) hω)
    have hcongr : P (fail s g) = P {ω | q * (n s : ℝ) ≤
        (((Finset.univ : Finset (Fin (n s))).filter (fun i => ω ∈ E i)).card : ℝ)} := by
      apply measure_congr
      filter_upwards [hae] with ω hω
      have hfilt : (Finset.univ.filter (fun i : Fin (n s) =>
          ω ∈ bad (WithLp.ofLp g) (s + L * i.val))) =
          Finset.univ.filter (fun i : Fin (n s) => ω ∈ E i) :=
        Finset.filter_congr fun i _ => hω i
      show (q * (n s : ℝ) ≤ ((Finset.univ.filter (fun i : Fin (n s) =>
        ω ∈ bad (WithLp.ofLp g) (s + L * i.val))).card : ℝ)) = _
      rw [hfilt]
    have hpow : (2 : ℝ) ^ (n s) * p₀ ^ (q * (n s : ℝ) / 2) = Real.exp (-B * n s) := by
      have e1 : p₀ ^ (q * (n s : ℝ) / 2) = θ ^ (n s) := by
        rw [hp₀, ← Real.rpow_mul hθ0.le, ← Real.rpow_natCast]
        congr 1
        field_simp
      rw [e1, ← mul_pow, hθ, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
        ← Real.exp_nat_mul]
      ring_nf
    calc P.real (fail s g) = (P (fail s g)).toReal := rfl
      _ ≤ (2 : ℝ) ^ (n s) * p₀ ^ (q * (n s : ℝ) / 2) := by
        rw [hcongr]
        exact ENNReal.toReal_le_of_le_ofReal (by positivity) hc
      _ ≤ 2 * Real.exp (-B * n s) := by rw [hpow]; linarith [Real.exp_pos (-B * n s)]
  have hcard : ∀ s, ((net s).card : ℝ) ≤
      (2 * (R : ℝ) * 2 + 1) ^ d * Real.exp ((2 * d * Real.log 2) * s) :=
    fun s => e24_grid_card (0 : HigherDimLFPP.Rd d) (Nat.cast_nonneg R) (by norm_num) s
  have hgap : 2 * d * Real.log 2 < B * (1 / (L : ℝ)) := by
    have hLr : (0 : ℝ) < L := by exact_mod_cast hL
    rw [hB, mul_one_div, lt_div_iff₀ hLr]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hev := e24_eventually_all_net_points P net n fail (by positivity) hB0 hgap hcard
    (fun s => (e24_logarithmic_candidates hL s).1) htail
  filter_upwards [hev] with ω hω
  filter_upwards [hω] with s hs x hx
  have hxbox : WithLp.toLp 2 x ∈ HigherDimLFPP.Osc.box (0 : HigherDimLFPP.Rd d) (R : ℝ) := by
    intro i
    have h1 : ‖x i‖ ≤ ‖x‖ := norm_le_pi_norm x i
    simp only [Real.norm_eq_abs] at h1
    change |x i - 0| ≤ (R : ℝ)
    rw [sub_zero]
    exact h1.trans hx
  set g := HigherDimLFPP.Osc.gridOf (0 : HigherDimLFPP.Rd d) (R : ℝ) (τ s) (WithLp.toLp 2 x) with hgdef
  have hgnet : g ∈ net s := HigherDimLFPP.Osc.gridOf_mem_grid _ (hτ s) hxbox
  have hnot := hs g hgnet
  refine ⟨WithLp.ofLp g, e24_grid_rational (d := d) R s hgnet, fun i => ?_, ?_⟩
  · have hclose : ‖x - WithLp.ofLp g‖ < τ s := by
      rw [pi_norm_lt_iff (hτ s)]
      intro j
      obtain ⟨h1, h2⟩ := HigherDimLFPP.Osc.gridOf_coord _ (hτ s) hxbox j
      rw [Real.norm_eq_abs, abs_lt]
      have e : (x - WithLp.ofLp g) j = x j - g j := rfl
      have e2 : (WithLp.toLp 2 x) j = x j := rfl
      rw [e2] at h1 h2
      constructor <;> linarith
    refine hclose.trans_le ?_
    have hi := ((e24_logarithmic_candidates hL s).2.1 i).2
    change (1 / 2 : ℝ) ^ (2 * s) / 2 ≤ 1 / 2 * (2⁻¹ : ℝ) ^ (s + L * i.val)
    rw [one_div, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi) (by norm_num)
  · have hlt : ((Finset.univ.filter (fun i : Fin (n s) =>
        ω ∈ bad (WithLp.ofLp g) (s + L * i.val))).card : ℝ) < q * (n s : ℝ) := by
      by_contra hge
      exact hnot (not_lt.1 hge)
    have hsplit := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n s))))
      (fun i => ω ∈ bad (WithLp.ofLp g) (s + L * i.val))
    rw [Finset.card_univ, Fintype.card_fin] at hsplit
    have hsplitR : ((Finset.univ.filter (fun i : Fin (n s) =>
        ω ∈ bad (WithLp.ofLp g) (s + L * i.val))).card : ℝ) +
        ((Finset.univ.filter (fun i : Fin (n s) =>
        ω ∉ bad (WithLp.ofLp g) (s + L * i.val))).card : ℝ) = (n s : ℝ) := by
      exact_mod_cast hsplit
    change (1 - q) * (n s : ℝ) ≤ _
    nlinarith

end PositiveQMetric
