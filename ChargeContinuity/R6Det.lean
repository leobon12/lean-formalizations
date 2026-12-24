import ChargeContinuity.SkelR2
import ChargeContinuity.A6Met

/-!
# `StR6`, part 1: the comparison (7.10) for one path, deterministic

* `chain`: numbers only. A path is cut into arcs with a gain and gaps with an error `ε`.
* `wdist_le_intDist`: where the weight is `1` the weighted distance is at most the internal distance.
* `count`: `Q` is a path for the source metric `Da`; at every centre of `J` it has an active arc for the metrics `Dh`, `Eh` of the output field, which agree with `Da`, `Ea` in the inspection region. Then `10 v b_v u |J| ≤ Γ U₀ + C₀ C₆ k u + (|J| + 1) ε`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (intDist)
open StrongConfluence.Tkt (Reg)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R6

/-! ### Numbers -/

/-- **The chain.** `E` satisfies the triangle inequality, `W` is additive. Between good times `E ≤ cW + ε`; on the disjoint intervals `[α_i, β_i]` even `E + l_i ≤ cW`. Then `E(0,t) + Σ l_i ≤ c W(0,t) + (n+1) ε`. -/
theorem chain {ι : Type*} (I : Finset ι) (E W : ℝ → ℝ → ℝ≥0∞) (G : ℝ → Prop) (α β : ι → ℝ) (l : ι → ℝ≥0∞) (c ε : ℝ≥0∞)
    (hE : ∀ s t r, E s r ≤ E s t + E t r) (hW : ∀ s t r, 0 ≤ s → s ≤ t → t ≤ r → r ≤ 1 → W s t + W t r = W s r)
    (gap : ∀ s t, 0 ≤ s → s ≤ t → t ≤ 1 → G s → G t → E s t ≤ c * W s t + ε)
    (arc : ∀ i ∈ I, 0 ≤ α i ∧ α i ≤ β i ∧ β i ≤ 1 ∧ G (α i) ∧ G (β i) ∧ E (α i) (β i) + l i ≤ c * W (α i) (β i))
    (disj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → β i < α j ∨ β j < α i) (h0 : G 0) :
    ∀ t, 0 ≤ t → t ≤ 1 → G t → (∀ i ∈ I, β i ≤ t) → E 0 t + ∑ i ∈ I, l i ≤ c * W 0 t + (I.card + 1) * ε := by
  classical
  induction I using Finset.induction_on_max_value α with
  | empty => intro t h1 h2 h3 _; simpa using gap 0 t le_rfl h1 h2 h0 h3
  | insert i J hi hmax ih =>
    intro t h1 h2 h3 h4
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := arc i (Finset.mem_insert_self _ _)
    have hbt : β i ≤ t := h4 i (Finset.mem_insert_self _ _)
    have hJ : ∀ j ∈ J, β j ≤ α i := fun j hj => by
      have hij : i ≠ j := fun h => hi (h ▸ hj)
      rcases disj i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj) hij with h | h
      · exact absurd (h.trans_le (hmax j hj)) (not_lt.2 a2)
      · exact h.le
    have h5 := ih (fun j hj => arc j (Finset.mem_insert_of_mem hj)) (fun j hj k hk => disj j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk)) (α i) a1 (a2.trans a3) a4 hJ
    have h6 := gap (β i) t (a1.trans a2) hbt h2 a5 h3
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have e1 : W 0 (α i) + W (α i) (β i) + W (β i) t = W 0 t := by
      rw [hW 0 (α i) (β i) le_rfl a1 a2 a3, hW 0 (β i) t le_rfl (a1.trans a2) hbt h2]
    calc E 0 t + (l i + ∑ j ∈ J, l j) ≤ (E 0 (α i) + E (α i) (β i) + E (β i) t) + (l i + ∑ j ∈ J, l j) := by
          gcongr; exact (hE 0 (β i) t).trans (by gcongr; exact hE _ _ _)
      _ = (E 0 (α i) + ∑ j ∈ J, l j) + (E (α i) (β i) + l i) + E (β i) t := by ring
      _ ≤ (c * W 0 (α i) + (J.card + 1) * ε) + c * W (α i) (β i) + (c * W (β i) t + ε) := by gcongr
      _ = c * (W 0 (α i) + W (α i) (β i) + W (β i) t) + (((J.card + 1 : ℕ) : ℝ≥0∞) + 1) * ε := by push_cast; ring
      _ = _ := by rw [e1]

/-! ### Geometry of one site -/

variable {d : ℕ}

theorem insR_plat {z : Space d} {r : ℝ} (hz : 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) (hr : 12 * r ≤ 1 / 20) {x : Space d} (hx : x ∈ insR z r) : x ∈ platA d := by
  have h1 : ‖x - z‖ < r * 12 := hx.2
  have h2 := abs_le.1 (abs_norm_sub_norm_le x z)
  exact mem_platA.2 ⟨by linarith [h2.1, hz.1], by linarith [h2.2, hz.2]⟩

theorem platA_subset : platA d ⊆ annA d := fun x hx => by
  have h := mem_platA.1 hx
  exact mem_annA.2 ⟨by linarith [h.1], by linarith [h.2]⟩

theorem ball_band {z : Space d} {r : ℝ} (hz : 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) (hr : 12 * r ≤ 1 / 20) {x : Space d} (hx : ‖x - z‖ ≤ r) : 6 / 5 < ‖x‖ ∧ ‖x‖ < 9 / 5 := by
  have h2 := abs_le.1 (abs_norm_sub_norm_le x z)
  exact ⟨by linarith [h2.1, hz.1], by linarith [h2.2, hz.2]⟩

/-- where the weight is `1`, the weighted distance is at most the internal distance -/
theorem wdist_le_intDist {E : ExtMetric (Space d)} {w : Space d → ℝ} {S U : Set (Space d)} (hS : S ⊆ U) (h1 : ∀ x ∈ S, w x = 1) (x y : Space d) : wdist E w U x y ≤ intDist E S x y := by
  rw [← wdist_one]
  refine le_iInf₂ fun P u => le_iInf₂ fun v hP => le_iInf₂ fun hm h0 => le_iInf fun h2 => ?_
  rw [← A6.wlen_congr hP (w := w) fun t ht => h1 _ (hm ht), ← h0, ← h2]
  exact A6.wdist_le hP (hm.mono_right hS)

/-- the length of an arc in `S` for `Dh` is at most the one for `Da`, if the internal distances in `S` agree -/
theorem len_le_of_loc {Da Dh : ExtMetric (Space d)} {S : Set (Space d)} (h : ∀ x y, intDist Da S x y = intDist Dh S x y) {Q : ℝ → Space d} {a b : ℝ} (hQ : Da.IsCurve Q a b) (hS : MapsTo Q (Icc a b) S) :
    Dh.len Q a b ≤ Da.len Q a b :=
  A6.len_le_of_le_len Dh Da fun _ _ hs hst ht => (Tkt.le_intDist (S := S)).trans ((h _ _).symm.trans_le (Tkt.intDist_le_len' hQ hS hs hst ht))

/-! ### The comparison -/

theorem count {Da Ea Dh Eh : ExtMetric (Space d)} (hDa : Reg Da) (hEa : Reg Ea) {w₀ : Space d → ℝ} {p : ℝ} (hw : IsBdyWeight (annA d) w₀ p (platA d)) {Rc : Set (Space d)} {Q : ℝ → Space d}
    {v bv u r c' C₀ Γ ε U₀ B : ℝ} (hv : 0 < v) (hbv : 0 < bv) (hu : 0 < u) (hr : 0 < r) (hr' : 12 * r ≤ 1 / 20) (hc : 1 + 24 * v ≤ c') (hC₀ : c' ≤ C₀) (hΓ : 0 ≤ Γ) (hε : 0 ≤ ε) (hU₀ : 0 ≤ U₀) (hB : 0 ≤ B) (hBU : B ≤ U₀)
    (J : Finset (Space d)) (shell : ∀ z ∈ J, 139 / 100 ≤ ‖z‖ ∧ ‖z‖ ≤ 161 / 100) (apart : ∀ z ∈ J, ∀ z' ∈ J, z ≠ z' → 24 * r < ‖z - z'‖)
    (loc : ∀ z ∈ J, ∀ x y, intDist Da (insR z r) x y = intDist Dh (insR z r) x y ∧ intDist Ea (insR z r) x y = intDist Eh (insR z r) x y)
    (act : ∀ z ∈ J, Active Dh Eh v (bv * u) z r Q 0 1) (good : GTest Da Ea w₀ Rc c' ε (2 * U₀)) (h0 : Q 0 ∈ Rc) (h1 : Q 1 ∈ Rc)
    (cost : wdist Da w₀ (annA d) (Q 0) (Q 1) ≤ ENNReal.ofReal U₀) (bad : ENNReal.ofReal (c' - Γ) * wdist Da w₀ (annA d) (Q 0) (Q 1) ≤ wdist Ea w₀ (annA d) (Q 0) (Q 1))
    (undo : wlen Da w₀ Q 0 1 ≤ wdist Da w₀ (annA d) (Q 0) (Q 1) + ENNReal.ofReal B) (maps : MapsTo Q (Icc 0 1) (annA d))
    (contacts : ∀ τ ∈ Icc (0 : ℝ) 1, 6 / 5 ≤ ‖Q τ‖ → ‖Q τ‖ ≤ 9 / 5 → Q τ ∈ Rc) :
    J.card * (10 * v * (bv * u)) ≤ Γ * U₀ + C₀ * B + (J.card + 1) * ε := by
  classical
  have hwc := A6.bdy_cont hw
  have hwp := A6.bdy_pos hw
  have hc0 : 0 ≤ c' := by linarith
  have hW1 : wlen Da w₀ Q 0 1 ≤ ENNReal.ofReal (2 * U₀) := undo.trans ((add_le_add cost (ENNReal.ofReal_le_ofReal hBU)).trans_eq (by rw [← ENNReal.ofReal_add hU₀ hU₀, two_mul]))
  have hP : IsPath Da Q 0 1 := by
    by_contra h
    rw [wlen, dite_eq_right h, top_le_iff] at hW1
    exact ENNReal.ofReal_ne_top hW1
  choose! α β ha hab hb hm hl hE using act
  have hball : ∀ z ∈ J, ∀ τ ∈ Icc (α z) (β z), τ ∈ Icc (0 : ℝ) 1 ∧ ‖Q τ - z‖ ≤ r := fun z hz τ hτ => ⟨⟨(ha z hz).trans hτ.1, hτ.2.trans (hb z hz)⟩, mem_closedBall_iff_norm.1 (hm z hz hτ).1⟩
  have hG : ∀ z ∈ J, ∀ τ ∈ Icc (α z) (β z), Q τ ∈ Rc := fun z hz τ hτ => by
    obtain ⟨h2, h3⟩ := hball z hz τ hτ
    have h4 := ball_band (shell z hz) hr' h3
    exact contacts τ h2 h4.1.le h4.2.le
  have key := chain J (fun s t => wdist Ea w₀ (annA d) (Q s) (Q t)) (fun s t => wlen Da w₀ Q s t) (fun s => Q s ∈ Rc) α β (fun _ => ENNReal.ofReal (10 * v * (bv * u))) (ENNReal.ofReal c') (ENNReal.ofReal ε)
    (fun s t r => A6.wdist_triangle hEa hwc hwp _ _ _) (fun s t r hs hst htr hr => A6.wlen_add hDa hwc hwp hP maps hs hst htr hr)
    (fun s t hs hst ht hGs hGt => by
      have h2 : wdist Da w₀ (annA d) (Q s) (Q t) ≤ wlen Da w₀ Q s t := A6.wdist_le (A7.isPath_sub hP hs hst ht) (maps.mono_left (Icc_subset_Icc hs ht))
      exact (good _ hGs _ hGt (h2.trans ((A6.wlen_sub_le hDa hwc hwp hP maps hs hst ht).trans hW1))).trans (by gcongr))
    (fun z hz => by
      have hI := left_mem_Icc.2 (hab z hz)
      have hI' := right_mem_Icc.2 (hab z hz)
      refine ⟨ha z hz, hab z hz, hb z hz, hG z hz _ hI, hG z hz _ hI', ?_⟩
      have hP' := A7.isPath_sub hP (ha z hz) (hab z hz) (hb z hz)
      have hm' : MapsTo Q (Icc (α z) (β z)) (insR z r) := fun τ hτ => (hm z hz hτ).2
      have h2 : ∀ x ∈ insR z r, w₀ x = 1 := fun x hx => hw.plateau x (insR_plat (shell z hz) hr' hx)
      have h3 : wlen Da w₀ Q (α z) (β z) = Da.len Q (α z) (β z) := by rw [A6.wlen_congr hP' (w' := fun _ => 1) fun t ht => h2 _ (hm' ht), wlen_one hP']
      have h4 := len_le_of_loc (fun x y => (loc z hz x y).1) hP'.curve hm'
      have h5 : wdist Ea w₀ (annA d) (Q (α z)) (Q (β z)) ≤ ENNReal.ofReal (1 + 14 * v) * Da.len Q (α z) (β z) :=
        (wdist_le_intDist (fun x hx => platA_subset (insR_plat (shell z hz) hr' hx)) h2 _ _).trans (((loc z hz _ _).2.trans_le (hE z hz)).trans (by gcongr))
      have h6 : ENNReal.ofReal (10 * v * (bv * u)) ≤ ENNReal.ofReal (10 * v) * Da.len Q (α z) (β z) := by
        rw [ENNReal.ofReal_mul (by positivity)]; gcongr; exact (hl z hz).trans h4
      change wdist Ea w₀ (annA d) (Q (α z)) (Q (β z)) + _ ≤ _ * wlen Da w₀ Q (α z) (β z)
      rw [h3]
      refine (add_le_add h5 h6).trans ?_
      rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
      gcongr; linarith)
    (fun z hz z' hz' hne => by
      by_contra h
      rw [not_or, not_lt, not_lt] at h
      -- the later of the two first times is in both intervals
      have h2 := (hball z hz (max (α z) (α z')) ⟨le_max_left _ _, max_le (hab z hz) h.1⟩).2
      have h3 := (hball z' hz' (max (α z) (α z')) ⟨le_max_right _ _, max_le h.2 (hab z' hz')⟩).2
      have h4 := norm_sub_le_norm_sub_add_norm_sub z (Q (max (α z) (α z'))) z'
      rw [norm_sub_rev z (Q _)] at h4
      linarith [apart z hz z' hz' hne])
    h0 1 zero_le_one le_rfl h1 (fun z hz => hb z hz)
  -- back to real numbers
  have hfin : wdist Da w₀ (annA d) (Q 0) (Q 1) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top cost
  obtain ⟨L, hL0, hL⟩ : ∃ L : ℝ, 0 ≤ L ∧ wdist Da w₀ (annA d) (Q 0) (Q 1) = ENNReal.ofReal L := ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hfin).symm⟩
  rw [hL] at cost bad undo
  have hLU : L ≤ U₀ := (ENNReal.ofReal_le_ofReal_iff hU₀).1 cost
  have hv' : 0 ≤ 10 * v * (bv * u) := by positivity
  have h2 : ENNReal.ofReal ((c' - Γ) * L + J.card * (10 * v * (bv * u))) ≤ ENNReal.ofReal (c' * (L + B) + (J.card + 1) * ε) := by
    refine ENNReal.ofReal_add_le.trans ?_
    rw [ENNReal.ofReal_mul' hL0, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hc0, ENNReal.ofReal_add hL0 hB, ENNReal.ofReal_mul (p := (J.card : ℝ) + 1) (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg _) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
    simp only [Finset.sum_const, nsmul_eq_mul] at key
    exact (add_le_add bad le_rfl).trans (key.trans (by gcongr))
  have h3 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h2
  nlinarith [mul_le_mul_of_nonneg_left hLU hΓ, mul_le_mul_of_nonneg_right hC₀ hB]

end ChargeContinuity.R6
