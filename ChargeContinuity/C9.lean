import ChargeContinuity.SkelCB
import ChargeContinuity.C9Side
import ChargeContinuity.C9Num
import ChargeContinuity.C9Prob
import ChargeContinuity.B7

/-!
# From the graph to two roots, (3.16)

`main : (∀ K, StB5 d K) → (∀ K, StB7 d K) → StC9 d`. `StB5` gives the links, `StB7`(a) the uniform bound of `|χ|` on `[a,b]` which `StB5` asks for. `main'` has `StB6` instead of `StB7`.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology PositiveQMetric StrongConfluence
open NonposCharge (Setup)
open NonposCharge.Proofs.Mean (lev)
open HigherDimLFPP.DGZ (cbox)
open ChargeContinuity.Skel ChargeContinuity.Skel.Sec3
open scoped ENNReal

namespace ChargeContinuity.C9
variable {d : ℕ}

theorem norm_le_of_mem_cbox {x c : Space d} {r : ℝ} (hr : 0 ≤ r) (h : x ∈ cbox c r) : ‖x - c‖ ≤ √d * r :=
  (HigherDimLFPP.Upper.norm_le_sqrt_mul_sup _).trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hr).2 fun i => h i) (Real.sqrt_nonneg _))

theorem linked_congr {E : ℝ → ExtMetric (Space d)} {t : ℝ} {Rep : ℕ → Set (Space d)} {A Λ : ℝ} {c : ℝ → ℝ} {k : ℕ} {x : Space d} (h : Linked E {t} Rep A Λ c k x) : Linked E {t} Rep A Λ (fun _ => c t) k x :=
  ⟨h.rep, fun y hy v hv w hw a b s hs => by have e : s = t := hs; subst e; exact h.join y hy v hv w hw a b s rfl,
    fun v hv w hw a b s hs => by have e : s = t := hs; subst e; exact h.link v hv w hw a b s rfl⟩

variable [NeZero d]

/-- **The deterministic part**: one target. -/
theorem half {K : NoiseKernel d} {Y : Dat d} (hY : Y.Ok K) {κ σ τ₀ Q g A Λ M t R : ℝ} (hκ : 0 < κ) (hmarg : ∀ t ∈ Icc Y.a Y.b, κ ≤ chg Y.χ t - Y.δ₀ + Y.β) (hσ : 0 < σ) (hQ : 0 < Q) (hg : g = Y.a * κ * Real.log 2)
    (h1 : (2 + Y.b) * σ ≤ g / 4) (h2 : 3 * Y.b * τ₀ ≤ g / 4) (h3 : σ ≤ Y.a * Y.δ₀ * Real.log 2 / 2) (hτ : 0 < τ₀) (hΛ : 0 < Λ) (hA : 2 * √d ≤ A) (hM : M = 4 * Λ + 2 * √d)
    (hwb : ∀ t : ℝ, 0 < t → t ≤ Y.b → ∀ k : ℕ, M * (((k : ℝ) + 1) ^ 2 * msh k) ≤ 1 → ∀ z z' p : Space d,
      (p ≠ z ∧ ‖p - z‖ ≤ M * (((k : ℝ) + 1) ^ 2 * msh k)) ∨ (p ≠ z' ∧ ‖p - z'‖ ≤ M * (((k : ℝ) + 1) ^ 2 * msh k)) → Wb K t Y.β 0 z z' p ≤ Q * Real.exp (σ * k - t * Y.β * Real.log 2 * k))
    (ht : t ∈ Icc Y.a Y.b) (hR : 0 ≤ R) {m : ℕ} (hrad : ∀ k : ℕ, m ≤ k → M * (((k : ℝ) + 1) ^ 2 * msh k) ≤ 1) {T : Tgt d} (hT : T.Ok)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} (S : Setup K P) {ω : Ω} {Rep : ℕ → Set (Space d)} (hreg : Tkt.Reg (Y.D t (S.Hfine ω)).toExtMetric)
    (hL : ∀ k, m ≤ k → ∀ x ∈ Metric.closedBall (0 : Space d) (6 * √d), Linked (fun t => (Y.D t (S.Hfine ω)).toExtMetric) {t} Rep A Λ (fun t => R * Real.exp (σ * k) * uk S Y.χ k t x ω) k x)
    (i : Fin 2) (hH : ∀ k : ℕ, m ≤ k → |S.H 0 k (T.z i) ω| ≤ σ * k) {x : Space d} (hx : x ∈ T.W m i) (hlex : lexc (chg Y.χ t - Y.δ₀) m (T.z i) (lev S ω) x ≤ ENNReal.ofReal (3 * τ₀ * m)) {a' : ℝ} (ha' : 0 < a') :
    ∃ v ∈ Metric.closedBall (T.z i) a', wdist (Y.D t (S.Hfine ω)).toExtMetric (cutW (Wb K t Y.β 0 (T.z 0) (T.z 1)) (Metric.ball (T.z 0) (a' / 2) ∪ Metric.ball (T.z 1) (a' / 2))) (V3c d) v x ≤
      ENNReal.ofReal (Q * ((1 - Real.exp (-(g / 2)))⁻¹ + 1 + (1 - Real.exp (-(Y.a * Y.δ₀ * Real.log 2 / 2)))⁻¹) * R * Real.exp (-(g / 2 * m))) := by
  have ht0 : 0 < t := hY.a_pos.trans_le ht.1
  have hd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hz : ‖T.z i‖ ≤ √d * (5 / 2) := by simpa using norm_le_of_mem_cbox (by norm_num) (hT.mem i)
  have hxz : ‖x - T.z i‖ ≤ 2 * √d * msh m := (norm_le_of_mem_cbox (by have := msh_pos m; positivity) hx).trans (le_of_eq (by ring))
  have hx0 : x ∈ Metric.closedBall (0 : Space d) (6 * √d) := by
    rw [mem_closedBall_zero_iff]
    have h4 : 2 * √d * msh m ≤ 2 * √d := mul_le_of_le_one_right (by positivity) (msh_le_one m)
    have h5 : ‖x‖ ≤ ‖x - T.z i‖ + ‖T.z i‖ := by simpa using norm_add_le (x - T.z i) (T.z i)
    linarith
  have hz0 : T.z i ∈ Metric.closedBall (0 : Space d) (6 * √d) := by rw [mem_closedBall_zero_iff]; linarith
  have hlev : ∀ l : ℕ, S.H 0 (m + l : ℕ) x ω ≤ S.H 0 m (T.z i) ω + (chg Y.χ t - Y.δ₀) * (l * Real.log 2) + 3 * τ₀ * m := fun l => by
    have h4 := (le_iSup (fun l : ℕ => ENNReal.ofReal (lev S ω (m + l) x - lev S ω m (T.z i) - (chg Y.χ t - Y.δ₀) * (l * Real.log 2))) l).trans hlex
    rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
    have e : ∀ (j : ℕ) (y : Space d), lev S ω j y = S.H 0 j y ω := fun j y => S.bandC_apply (Nat.cast_nonneg j) ω y
    rw [e, e] at h4
    linarith
  have hw : ∀ k, m ≤ k → ∀ p ∈ Metric.closedBall (T.z i) (M * (((k : ℝ) + 1) ^ 2 * msh k)),
      cutW (Wb K t Y.β 0 (T.z 0) (T.z 1)) (Metric.ball (T.z 0) (a' / 2) ∪ Metric.ball (T.z 1) (a' / 2)) p ≤ Q * Real.exp (σ * k - t * Y.β * Real.log 2 * k) := fun k hk p hp => by
    refine cutW_le (by positivity) fun hpB => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    refine hwb t ht0 ht.2 k (hrad k hk) _ _ p ?_
    have h0 : p ≠ T.z 0 := fun e => hpB (Or.inl (e ▸ Metric.mem_ball_self (by positivity)))
    have h1 : p ≠ T.z 1 := fun e => hpB (Or.inr (e ▸ Metric.mem_ball_self (by positivity)))
    have h2 : i = 0 ∨ i = 1 := by omega
    rcases h2 with rfl | rfl
    exacts [Or.inl ⟨h0, hp⟩, Or.inr ⟨h1, hp⟩]
  have hF : ∀ k, m ≤ k → Metric.closedBall (T.z i) (M * (((k : ℝ) + 1) ^ 2 * msh k)) ⊆ V3c d := fun k hk p hp => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    rw [V3c, mem_closedBall_zero_iff]
    have h5 : ‖p‖ ≤ ‖p - T.z i‖ + ‖T.z i‖ := by simpa using norm_add_le (p - T.z i) (T.z i)
    linarith [hrad k hk]
  obtain ⟨v, hv, h⟩ := side (E := fun t => (Y.D t (S.Hfine ω)).toExtMetric) (t := t) (Rep := Rep) (A := A) hreg hΛ (M := M) (r := 2 * √d) (by positivity) hA hM.ge hxz
    (Bf := fun k => Q * Real.exp (σ * k - t * Y.β * Real.log 2 * k)) (cz := fun k => R * Real.exp (σ * k) * uk S Y.χ k t (T.z i) ω) (cx := fun k => R * Real.exp (σ * k) * uk S Y.χ k t x ω)
    (fun k => by positivity) hw hF (fun k hk => linked_congr (hL k hk _ hz0)) (fun k hk => linked_congr (hL k hk _ hx0)) ha'
  refine ⟨v, hv, h.trans ?_⟩
  refine sums (H := fun k => S.H 0 k (T.z i) ω) (H' := fun k => S.H 0 k x ω) (X := Y.χ t) (α := chg Y.χ t - Y.δ₀) hY.a_pos ht.1 ht.2 hκ hY.del_pos hσ hτ.le hQ hR hg ?_ (hmarg t ht) h1 h2 h3
    (fun k hk => (le_abs_self _).trans (hH k hk)) hlev (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  rw [chg, mul_sub, mul_div_cancel₀ _ ht0.ne']

/-- **`StC9`**, from the statements of `StB5` and `StB7` (`StB7`: only part (a), `|χ(t) - χ(s)| ≤ √(2d)|t-s|`). -/
theorem main (hB5 : ∀ K : NoiseKernel d, StB5 d K) (hB7 : ∀ K : NoiseKernel d, StB7 d K) : StC9 d := by
  intro hd K
  obtain ⟨pm, hpm, h5⟩ := hB5 K hd
  refine ⟨pm, hpm, fun Y hY _ hp1 => ?_⟩
  have ha := hY.a_pos
  have hb : 0 < Y.b := ha.trans_le hY.a_le
  have hδ := hY.del_pos
  obtain ⟨κ, hκ, hmarg⟩ := hY.marg
  have hlog : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hd1 : 1 ≤ √(d : ℝ) := Real.one_le_sqrt.2 (by exact_mod_cast NeZero.one_le)
  have hdd : √(d : ℝ) ≤ d + 1 := by rw [Real.sqrt_le_left (by positivity)]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  obtain ⟨g, hg⟩ : ∃ g : ℝ, g = Y.a * κ * Real.log 2 := ⟨_, rfl⟩
  have hg0 : 0 < g := by rw [hg]; positivity
  obtain ⟨σ, hσ, hσ1, h1, h3⟩ : ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧ (2 + Y.b) * σ ≤ g / 4 ∧ σ ≤ Y.a * Y.δ₀ * Real.log 2 / 2 := by
    refine ⟨min 1 (min (g / 4 / (2 + Y.b)) (Y.a * Y.δ₀ * Real.log 2 / 2)), by positivity, min_le_left _ _, ?_, (min_le_right _ _).trans (min_le_right _ _)⟩
    rw [← le_div_iff₀' (by positivity)]; exact (min_le_right _ _).trans (min_le_left _ _)
  obtain ⟨Λ, c₅, C₅, Φ, hΛ, hc₅, hC₅, -, h5⟩ := h5 Y.b (|Y.χ Y.a| + √(2 * d) * (Y.b - Y.a)) (6 * √d) (8 * (d + 1)) (by positivity) le_rfl
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 4 * Λ + 2 * √d := ⟨_, rfl⟩
  have hM0 : 0 < M := by rw [hM]; positivity
  obtain ⟨Q, hQ, hwb⟩ := wb_bound K hb.le hY.beta_pos.le hM0 hσ
  obtain ⟨B, hB, hfail⟩ := fail_exp hc₅ hC₅ hσ
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : ℕ, ∀ k : ℕ, m₀ ≤ k → M * (((k : ℝ) + 1) ^ 2 * msh k) ≤ 1 ∧ Φ (1 / σ) ≤ k := by
    refine eventually_atTop.1 (((B6.tendsto_rad M).eventually (gt_mem_nhds one_pos)).mp ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (Φ (1 / σ))).mono fun k h h' => ⟨?_, h⟩))
    rw [← mul_assoc]; exact h'.le
  have pos : ∀ h : ℝ, 0 < h → 0 < (1 - Real.exp (-h))⁻¹ := fun h hh => inv_pos.2 (sub_pos.2 (Real.exp_lt_one_iff.2 (by linarith)))
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = Q * ((1 - Real.exp (-(g / 2)))⁻¹ + 1 + (1 - Real.exp (-(Y.a * Y.δ₀ * Real.log 2 / 2)))⁻¹) := ⟨_, rfl⟩
  have hG0 : 0 < G := by rw [hG]; have := pos (g / 2) (by positivity); have := pos (Y.a * Y.δ₀ * Real.log 2 / 2) (by positivity); positivity
  obtain ⟨c, hc, c1, c2, c3⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ c ≤ σ ^ 2 / 2 ∧ c ≤ g / 2 := ⟨min 1 (min (σ ^ 2 / 2) (g / 2)), by positivity, min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  obtain ⟨B₁, hB₁⟩ : ∃ B₁ : ℝ, B₁ = B * (1 - Real.exp (-1))⁻¹ := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂⟩ : ∃ B₂ : ℝ, B₂ = 2 * (1 - Real.exp (-(σ ^ 2 / 2)))⁻¹ := ⟨_, rfl⟩
  have hB₁0 : 0 < B₁ := by rw [hB₁]; have := pos 1 one_pos; positivity
  have hB₂0 : 0 < B₂ := by rw [hB₂]; have := pos (σ ^ 2 / 2) (by positivity); positivity
  refine ⟨g / (12 * Y.b), c, B₁ + 2 * B₂ + 2 * G + Real.exp (c * m₀), by positivity, hc, by positivity, fun t ht R hR hup m _ τ₀ hτ hτs T hT => ?_⟩
  intro Ω _ P S
  have hP := S.isProbabilityMeasure
  have hE0 := Real.exp_pos (c * m₀)
  rcases lt_or_ge m m₀ with hmm | hmm
  · refine off_of_one_le ?_ _
    have h6 : (m : ℝ) ≤ m₀ := by exact_mod_cast hmm.le
    have h7 : 1 ≤ Real.exp (c * m₀) * Real.exp (-(c * m)) := by rw [← Real.exp_add]; exact Real.one_le_exp (by nlinarith)
    nlinarith [Real.exp_pos (-(c * m))]
  have ht0 : 0 < t := ha.trans_le ht.1
  have h2 : 3 * Y.b * τ₀ ≤ g / 4 := by
    refine (mul_le_mul_of_nonneg_left hτs (by positivity)).trans (le_of_eq ?_)
    field_simp; norm_num
  have hpar : IsPar K Y.χ Y.D Y.b (|Y.χ Y.a| + √(2 * d) * (Y.b - Y.a)) {t} := by
    refine ⟨hY.fam, countable_singleton t, fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩ <;> rw [mem_singleton_iff.1 hs]
    · exact ht0
    · exact ht.2
    · have h6 := (hB7 K hd Y.χ Y.D hY.fam).1 Y.a t ha ht0
      rw [abs_of_nonneg (sub_nonneg.2 ht.1)] at h6
      have h7 := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 Y.a) (Real.sqrt_nonneg (2 * (d : ℝ)))
      have h8 := abs_sub_abs_le_abs_sub (Y.χ t) (Y.χ Y.a)
      linarith
  obtain ⟨Rep, -, hRep⟩ := h5 Y.χ Y.D Y.β {t} R hpar hY.beta_pos.le hY.beta_lt hR (hup.mono Subset.rfl le_rfl hp1) S
  have E1 := off_from (P := P) hB.le one_pos (m := m) fun k hk => ((hRep S.Hfine (Or.inl rfl) σ k hσ hσ1 (hm₀ k (hmm.trans hk)).2).le ((hfail k).trans (le_of_eq (by rw [one_mul]))))
  have E2 := fun i : Fin 2 => off_from (P := P) (B := 2) (h := σ ^ 2 / 2) (m := m) two_pos.le (by positivity) fun k _ => H_pt_tail S hσ k (T.z i)
  have E3 : Off P 0 fun ω => Tkt.Reg (Y.D t (S.Hfine ω)).toExtMetric := off_zero.2 (A7.ae_reg (hY.fam t ht0) P S.Hfine (ST.isAdmissible_X S))
  rw [← hB₁] at E1
  rw [← hB₂] at E2
  have exp_le : ∀ h : ℝ, c ≤ h → Real.exp (-(h * m)) ≤ Real.exp (-(c * m)) := fun h hh => Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hh m.cast_nonneg))
  have hall := ((E1.and (E2 0) (by positivity) (by positivity)).and (E2 1) (by positivity) (by positivity)).and E3 (by positivity) le_rfl
  refine (hall.mono fun ω hω Gr hGr x hx a' ha' => ?_).le ?_
  · obtain ⟨⟨⟨hL, hH0⟩, hH1⟩, hreg⟩ := hω
    have hA : 2 * √(d : ℝ) ≤ 8 * (d + 1) := by linarith
    have H := fun (i : Fin 2) (hH : ∀ k : ℕ, m ≤ k → |S.H 0 k (T.z i) ω| ≤ σ * k) =>
      half hY hκ hmarg hσ hQ hg h1 h2 h3 hτ hΛ hA hM hwb ht (zero_le_one.trans hR) (fun k hk => (hm₀ k (hmm.trans hk)).1) hT S hreg hL i hH (hx i).1.2 (hx i).2 ha'.1
    obtain ⟨v₀, hv₀, w0⟩ := H 0 hH0
    obtain ⟨v₁, hv₁, w1⟩ := H 1 hH1
    rw [← hG] at w0 w1
    have hgr := graph_dist (w' := cutW (Wb K t Y.β 0 (T.z 0) (T.z 1)) (Metric.ball (T.z 0) (a' / 2) ∪ Metric.ball (T.z 1) (a' / 2))) (F := V3c d) hreg hGr Metric.ball_subset_closedBall
      (fun p hp => cutW_le (zero_le_one.trans (hY.weight.one_le p hp)) fun _ => (wb_le_one K (mul_nonneg ht0.le hY.beta_pos.le) _ _ p).trans (hY.weight.one_le p hp)) (hx 0).1.1 (hx 1).1.1
    refine (punD_le hreg ha'.1 (by linarith [ha'.2, hT.sep]) hv₀ hv₁).trans ?_
    refine (wdist_tri hreg (y := x 0)).trans ((add_le_add w0 ((wdist_tri hreg (y := x 1)).trans (add_le_add hgr ((wdist_symm hreg).le.trans w1)))).trans ?_)
    have hE : 0 ≤ G * R * Real.exp (-(g / 2 * m)) := by positivity
    rw [add_left_comm, ← ENNReal.ofReal_add hE hE]
    refine add_le_add le_rfl (ENNReal.ofReal_le_ofReal ?_)
    calc _ = 2 * G * R * Real.exp (-(g / 2 * m)) := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) (exp_le _ c3) (Real.exp_pos _).le (by positivity)
  · have e1 := mul_le_mul_of_nonneg_left (exp_le 1 c1) hB₁0.le
    have e2 := mul_le_mul_of_nonneg_left (exp_le _ c2) hB₂0.le
    have e3 : 0 ≤ (2 * G + Real.exp (c * m₀)) * Real.exp (-(c * m)) := by positivity
    linarith

/-- the same from `StB5` and `StB6` (`B7.main`) -/
theorem main' (hB5 : ∀ K : NoiseKernel d, StB5 d K) (hB6 : ∀ K : NoiseKernel d, StB6 d K) : StC9 d := main hB5 fun K => B7.main (hB5 K) (hB6 K)

end ChargeContinuity.C9
