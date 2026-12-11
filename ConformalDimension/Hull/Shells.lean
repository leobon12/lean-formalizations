import ConformalDimension.Hull.Hulls
import HigherDimLQGMetric.Sharp.W3Geom

/-!
# Shell estimates SH1–SH4 (blueprint A §A2.4: (2.3), (2.4)–(2.5); packet PA-1)

Deterministic interfaces for parts B/C, for a centre `c` and Euclidean shells around it.

* `cross D c a b = Cross_D(c; a, b) = inf {D(p, q) : |p − c| ≤ a, |q − c| ≥ b}` (`cross_le`, `cross_nonneg`,
  `cross_pos`).
* **SH1** ((2.3) left): crossings add along a path (`sum_cross_le_len`, increasing radii; `sum_cross_le_len_anti`,
  decreasing labels), hence `Σ Cross ≤ D(c, q)` (`sum_cross_le_metric`) and, for shells `s : ℤ → ℝ`,
  `Σ_{j ≤ k−1} Cross(s_j, s_{j+1}) ≤ D(c, q)` for `|q − c| ≥ s_k`, summable (`tsum_cross_shells_le`).
* **SH2**: blocking sets bound escape levels (`escLevel_le_of_blocking`).
* **SH3** ((2.3) right): a chain of shell paths with connection costs (`IsShellChain`) bounds the escape level:
  `B̄^E_{s_k}(c) ⊆ H•_{Σ_{j ≤ k} (Λ_j + 2U_j)}(c)` (`escLevel_le_of_shellChain`).
* **SH4** ((2.4)–(2.5)): the interpolations `shellA`, `shellS` (`sumLE f k = Σ_{j ≤ k} f j`), with
  `A(t) ≤ D(c, q)` for `|q − c| ≥ e^t` (`shellA_le`) and `B^E_{e^t}(c) ⊆ H•_{S(t)}(c)` (`ball_subset_hullClosed_shellS`).

Crossings of shells are HigherDimLQGMetric's `IsShellCrossing` (extracted by `HigherDimLQGMetric.w3_crossing_segment`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-! ### The crossing distance -/

/-- `Cross_D(c; a, b) = inf {D(p, q) : |p − c| ≤ a, |q − c| ≥ b}` (`0` if there is no such pair). -/
def cross (D : ContMetric d) (c : Rd d) (a b : ℝ) : ℝ :=
  sInf {r | ∃ p q : Rd d, ‖p - c‖ ≤ a ∧ b ≤ ‖q - c‖ ∧ r = D.1 (p, q)}

variable {D : ContMetric d}

theorem cross_nonneg (c : Rd d) (a b : ℝ) : 0 ≤ cross D c a b :=
  Real.sInf_nonneg (by rintro _ ⟨p, q, -, -, rfl⟩; exact D.nonneg p q)

theorem cross_le {c p q : Rd d} {a b : ℝ} (hp : ‖p - c‖ ≤ a) (hq : b ≤ ‖q - c‖) : cross D c a b ≤ D.1 (p, q) :=
  csInf_le ⟨0, by rintro _ ⟨p, q, -, -, rfl⟩; exact D.nonneg p q⟩ ⟨p, q, hp, hq, rfl⟩

/-- `Cross_D(c; a, b) > 0` for `0 ≤ a < b` and `d ≥ 1`. -/
theorem cross_pos (hd : 0 < d) (c : Rd d) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) : 0 < cross D c a b := by
  have := nontrivial_rd hd
  set B : Set (Rd d) := {q | b ≤ ‖q - c‖} with hBdef
  have hBc : IsClosed B := isClosed_le continuous_const (continuous_id.sub continuous_const).norm
  have hBne : B.Nonempty := by
    obtain ⟨x, hx⟩ := exists_norm_eq (Rd d) (le_of_lt (ha.trans_lt hab))
    exact ⟨c + x, by simp [hBdef, hx]⟩
  have hB' : IsClosed (D.pt '' B) := D.isClosed_image_pt hBc
  have hB'ne : (D.pt '' B).Nonempty := hBne.image _
  let f : Rd d → ℝ := fun p => Metric.infDist (D.pt p) (D.pt '' B)
  have hf : Continuous f := Metric.continuous_infDist_pt _ |>.comp D.continuous_pt
  have hK : IsCompact (Metric.closedBall c a) := isCompact_closedBall c a
  obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn ⟨c, Metric.mem_closedBall_self ha⟩ hf.continuousOn
  have hp₀B : D.pt p₀ ∉ D.pt '' B := by
    rw [D.mem_image_pt]
    intro h
    have h1 : ‖p₀ - c‖ ≤ a := by rw [← dist_eq_norm]; exact hp₀
    exact absurd (h.trans h1) (not_le.2 hab)
  have hpos : 0 < f p₀ := (hB'.notMem_iff_infDist_pos hB'ne).1 hp₀B
  refine hpos.trans_le (le_csInf ?_ ?_)
  · obtain ⟨q, hq⟩ := hBne
    exact ⟨_, c, q, by simp [ha], hq, rfl⟩
  · rintro _ ⟨p, q, hp, hq, rfl⟩
    have h1 : f p₀ ≤ f p := hmin (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hp)
    have h2 : f p ≤ dist (D.pt p) (D.pt q) := Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hq)
    rw [ContMetric.dist_pt] at h2
    linarith

/-! ### SH1: crossings add -/

/-- **SH1 ((2.3) left)**: for radii `ρ 0 ≤ ρ 1 ≤ … ≤ ρ n` and a curve `π` on `[a, b]` from `B̄^E_{ρ 0}(c)` to
`{|· − c| ≥ ρ n}`, `Σ_{i < n} Cross_D(c; ρ i, ρ (i+1)) ≤ len_D(π; [a, b])`. -/
theorem sum_cross_le_len {c : Rd d} {ρ : ℕ → ℝ} (hρ : Monotone ρ) (n : ℕ) :
    ∀ {π : ℝ → Rd d} {a b : ℝ}, a ≤ b → ContinuousOn π (Icc a b) → ‖π a - c‖ ≤ ρ 0 → ρ n ≤ ‖π b - c‖ →
      ∑ i ∈ Finset.range n, ENNReal.ofReal (cross D c (ρ i) (ρ (i + 1))) ≤ D.len π a b := by
  induction n generalizing ρ with
  | zero => intros; simp
  | succ n ih =>
    intro π a b hab hπ h0 hn
    have hf : ContinuousOn (fun t => ‖π t - c‖) (Icc a b) := (hπ.sub continuousOn_const).norm
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hf
      ⟨h0.trans (hρ (Nat.zero_le 1)), (hρ (Nat.succ_le_succ (Nat.zero_le n))).trans hn⟩
    have hft' : ‖π t - c‖ = ρ 1 := hft
    have h1 : ENNReal.ofReal (cross D c (ρ 0) (ρ 1)) ≤ D.len π a t :=
      (ENNReal.ofReal_le_ofReal (cross_le h0 hft'.ge)).trans (D.ofReal_le_len π ht.1)
    have h2 := ih (ρ := fun i => ρ (i + 1)) (fun i j hij => hρ (by omega)) (π := π) ht.2
      (hπ.mono (Icc_subset_Icc ht.1 le_rfl)) hft'.le hn
    rw [Finset.sum_range_succ', ← D.len_add π ht.1 ht.2, add_comm]
    exact add_le_add h1 h2

/-- **SH1** with decreasing labels: for `ρ 0 ≥ ρ 1 ≥ … ≥ ρ n` and a curve `π` on `[a, b]` from `B̄^E_{ρ n}(c)` to
`{|· − c| ≥ ρ 0}`, `Σ_{i < n} Cross_D(c; ρ (i+1), ρ i) ≤ len_D(π; [a, b])`. -/
theorem sum_cross_le_len_anti {c : Rd d} {ρ : ℕ → ℝ} (hρ : Antitone ρ) (n : ℕ) :
    ∀ {π : ℝ → Rd d} {a b : ℝ}, a ≤ b → ContinuousOn π (Icc a b) → ‖π a - c‖ ≤ ρ n → ρ 0 ≤ ‖π b - c‖ →
      ∑ i ∈ Finset.range n, ENNReal.ofReal (cross D c (ρ (i + 1)) (ρ i)) ≤ D.len π a b := by
  induction n with
  | zero => intros; simp
  | succ n ih =>
    intro π a b hab hπ h0 hn
    have hf : ContinuousOn (fun t => ‖π t - c‖) (Icc a b) := (hπ.sub continuousOn_const).norm
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hab hf
      ⟨h0.trans (hρ (Nat.le_succ n)), (hρ (Nat.zero_le n)).trans hn⟩
    have hft' : ‖π t - c‖ = ρ n := hft
    have h1 : ENNReal.ofReal (cross D c (ρ (n + 1)) (ρ n)) ≤ D.len π a t :=
      (ENNReal.ofReal_le_ofReal (cross_le h0 hft'.ge)).trans (D.ofReal_le_len π ht.1)
    have h2 := ih (π := π) ht.2 (hπ.mono (Icc_subset_Icc ht.1 le_rfl)) hft'.le hn
    rw [Finset.sum_range_succ, ← D.len_add π ht.1 ht.2, add_comm]
    exact add_le_add h1 h2

/-- **SH1**, distance form: for `0 ≤ ρ 0 ≤ … ≤ ρ n` and `|q − c| ≥ ρ n`, `Σ_{i < n} Cross_D(c; ρ i, ρ (i+1)) ≤ D(c, q)`. -/
theorem sum_cross_le_metric (hL : D.IsLength) [ProperSpace D.Space] {c q : Rd d} {ρ : ℕ → ℝ} (hρ : Monotone ρ)
    (hρ0 : 0 ≤ ρ 0) {n : ℕ} (hq : ρ n ≤ ‖q - c‖) :
    ∑ i ∈ Finset.range n, cross D c (ρ i) (ρ (i + 1)) ≤ D.1 (c, q) := by
  obtain ⟨P, hP0, hP1, -, -, hlen⟩ := exists_geodesicMap D hL c q
  have h := sum_cross_le_len (D := D) (c := c) hρ n (D.nonneg c q) P.continuous.continuousOn
    (by rw [hP0, sub_self, norm_zero]; exact hρ0) (by rw [hP1]; exact hq)
  rw [hlen, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => cross_nonneg c _ _)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (D.nonneg c q)).1 h

/-- **SH1** for shells `s : ℤ → ℝ` (monotone, nonnegative): if `|q − c| ≥ s_k` then `j ↦ Cross_D(c; s_j, s_{j+1})`,
`j ≤ k − 1`, is summable and `Σ_{j ≤ k−1} Cross_D(c; s_j, s_{j+1}) ≤ D(c, q)`. -/
theorem tsum_cross_shells_le (hL : D.IsLength) [ProperSpace D.Space] {c q : Rd d} {s : ℤ → ℝ} (hs : Monotone s)
    (hs0 : ∀ j, 0 ≤ s j) {k : ℤ} (hq : s k ≤ ‖q - c‖) :
    Summable (fun i : ℕ => cross D c (s (k - 1 - i)) (s (k - i))) ∧
      ∑' i : ℕ, cross D c (s (k - 1 - i)) (s (k - i)) ≤ D.1 (c, q) := by
  obtain ⟨P, hP0, hP1, -, -, hlen⟩ := exists_geodesicMap D hL c q
  have hpart : ∀ n : ℕ, ∑ i ∈ Finset.range n, cross D c (s (k - 1 - i)) (s (k - i)) ≤ D.1 (c, q) := by
    intro n
    have hanti : Antitone fun i : ℕ => s (k - i) := fun i j hij => hs (by omega)
    have h := sum_cross_le_len_anti (D := D) (c := c) hanti n (D.nonneg c q) P.continuous.continuousOn
      (by rw [hP0, sub_self, norm_zero]; exact hs0 _) (by rw [hP1]; simpa using hq)
    rw [hlen, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => cross_nonneg c _ _)] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (D.nonneg c q)).1 h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h'
    congr 2
    push_cast
    ring
  have hsum : Summable (fun i : ℕ => cross D c (s (k - 1 - i)) (s (k - i))) :=
    summable_of_sum_range_le (fun _ => cross_nonneg c _ _) hpart
  exact ⟨hsum, Real.tsum_le_of_sum_range_le (fun _ => cross_nonneg c _ _) hpart⟩

/-! ### SH2: blocking sets -/

/-- **SH2**: if every curve on `[0, 1]` from `B̄^E_a(c)` to `{|· − c| ≥ b}` meets `S`, and `D(y, ·) ≤ M` on `S`
(`M ≥ 0`), then `B̄^E_a(c) ⊆ H•_M(y)`. -/
theorem escLevel_le_of_blocking {c y : Rd d} {a b M : ℝ} {S : Set (Rd d)} (hM0 : 0 ≤ M)
    (hM : ∀ q ∈ S, D.1 (y, q) ≤ M)
    (hS : ∀ π : ℝ → Rd d, ContinuousOn π (Icc 0 1) → ‖π 0 - c‖ ≤ a → b ≤ ‖π 1 - c‖ →
      ∃ t ∈ Icc (0 : ℝ) 1, π t ∈ S)
    {p : Rd d} (hp : ‖p - c‖ ≤ a) : escLevel D (cocompact (Rd d)) y p ≤ M := by
  refine escLevel_le_of_forall D hM0 fun γ hγ => ?_
  have hfar := ((tendsto_cocompact_iff_norm c).1 hγ.2).eventually_ge_atTop b
  obtain ⟨T, hTb, hT0⟩ := (hfar.and (eventually_ge_atTop 0)).exists
  obtain ⟨t, ht, htS⟩ := hS (fun t => γ (T * t)) (by fun_prop)
    (by simpa [hγ.1] using hp) (by simpa using hTb)
  exact (lev_le D (mul_nonneg hT0 ht.1)).trans (hM _ htS)

/-! ### SH3: crossing and connection costs bound escape levels -/

/-- The data of SH3 around a centre `c` for shells `s : ℤ → ℝ`: curves `P j` on `[0, 1]` from `B̄^E_{s_j}(c)` to
`{|· − c| ≥ s_{j+2}}` inside `B̄^E_{s_{j+2}}(c)`, of `D`-diameter `≤ Λ j`, such that every crossing (in the sense of
`HigherDimLQGMetric.IsShellCrossing`) of the shell `{s_j ≤ |· − c| ≤ s_{j+1}}` contains a point within `D`-distance
`U j` of `P j` (the connection cost). (A `D`-length bound `len_D(P j) ≤ Λ j` implies the diameter bound.) -/
structure IsShellChain (D : ContMetric d) (c : Rd d) (s : ℤ → ℝ) (P : ℤ → ℝ → Rd d) (Λ U : ℤ → ℝ) : Prop where
  cont : ∀ j, ContinuousOn (P j) (Icc 0 1)
  start : ∀ j, ‖P j 0 - c‖ ≤ s j
  finish : ∀ j, s (j + 2) ≤ ‖P j 1 - c‖
  inside : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ‖P j t - c‖ ≤ s (j + 2)
  diam : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, D.1 (P j t, P j t') ≤ Λ j
  conn : ∀ j (Q : ℝ → Rd d), IsShellCrossing c (s j) (s (j + 1)) Q →
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, D.1 (Q t, P j t') ≤ U j

/-- The diameter bounds of a shell chain are nonnegative. -/
theorem IsShellChain.diam_nonneg {c : Rd d} {s : ℤ → ℝ} {P : ℤ → ℝ → Rd d} {Λ U : ℤ → ℝ}
    (hP : IsShellChain D c s P Λ U) (j : ℤ) : 0 ≤ Λ j := by
  have h := hP.diam j 0 ⟨le_rfl, zero_le_one⟩ 0 ⟨le_rfl, zero_le_one⟩
  rwa [D.apply_self] at h

/-- Every curve from `B̄^E_{s_j}(c)` to `{|· − c| ≥ s_{j+1}}` passes within `U j` of `P j`. -/
theorem IsShellChain.exists_near {c : Rd d} {s : ℤ → ℝ} {P : ℤ → ℝ → Rd d} {Λ U : ℤ → ℝ}
    (hP : IsShellChain D c s P Λ U) (hs : StrictMono s) (j : ℤ) {π : ℝ → Rd d}
    (hπ : ContinuousOn π (Icc 0 1)) (h0 : ‖π 0 - c‖ ≤ s j) (h1 : s (j + 1) ≤ ‖π 1 - c‖) :
    ∃ t ∈ Icc (0 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, D.1 (π t, P j t') ≤ U j := by
  obtain ⟨Q, hQ, hQsub⟩ := w3_crossing_segment hπ (hs (lt_add_one j)) h0 h1
  obtain ⟨t₁, ht₁, t', ht', hle⟩ := hP.conn j Q hQ
  obtain ⟨t, ht, hQt⟩ := hQsub (mem_image_of_mem Q ht₁)
  exact ⟨t, ht, t', ht', by rw [hQt]; exact hle⟩

/-- The chain estimate of SH3: every point of `P k` has `D(c, ·) ≤ Σ_{j ≤ k} (Λ_j + U_j)`. -/
theorem IsShellChain.metric_le {c : Rd d} {s : ℤ → ℝ} {P : ℤ → ℝ → Rd d} {Λ U : ℤ → ℝ}
    (hP : IsShellChain D c s P Λ U) (hs : StrictMono s) (hs0 : Tendsto s atBot (𝓝 0))
    (hU : ∀ j, 0 ≤ U j) {k : ℤ} (hsum : Summable fun i : ℕ => Λ (k - i) + U (k - i))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : D.1 (c, P k t) ≤ ∑' i : ℕ, (Λ (k - i) + U (k - i)) := by
  have hΛ := hP.diam_nonneg
  set g : ℤ → ℝ := fun j => Λ j + U j with hg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  -- a small Euclidean ball around `c` on which `D(c, ·) < ε`
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_metric_lt D c hε)
  obtain ⟨b₀, hb₀⟩ := (eventually_atBot.1 (hs0.eventually (gt_mem_nhds hδ)))
  set b := min (b₀ - 2) k with hbdef
  have hbk : b ≤ k := min_le_right _ _
  have hbase : ∀ t ∈ Icc (0 : ℝ) 1, D.1 (c, P b t) < ε := fun t ht => by
    refine hball ?_
    rw [dist_eq_norm]
    exact (hP.inside b t ht).trans_lt (hb₀ (b + 2) (by omega))
  -- induction up the chain
  have hind : ∀ m : ℕ, ∀ t ∈ Icc (0 : ℝ) 1,
      D.1 (c, P (b + m) t) ≤ ε + ∑ i ∈ Finset.range m, g (b + 1 + i) := by
    intro m
    induction m with
    | zero => intro t ht; simpa using (hbase t ht).le
    | succ m ih =>
      intro t ht
      obtain ⟨t₂, ht₂, t', ht', hnear⟩ := hP.exists_near hs (b + m + 1) (hP.cont (b + m))
        ((hP.start (b + m)).trans (hs.monotone (by omega)))
        (by have := hP.finish (b + m); rw [show b + m + 1 + 1 = b + m + 2 by ring]; exact this)
      have h1 := ih t₂ ht₂
      have h2 := hP.diam (b + m + 1) t' ht' t ht
      have t1 := D.apply_triangle c (P (b + m) t₂) (P (b + (m + 1 : ℕ)) t)
      have t2 := D.apply_triangle (P (b + m) t₂) (P (b + m + 1) t') (P (b + m + 1) t)
      have hcast : b + ((m + 1 : ℕ) : ℤ) = b + m + 1 := by push_cast; ring
      rw [hcast] at t1 ⊢
      rw [Finset.sum_range_succ]
      have hgm : g (b + 1 + (m : ℤ)) = Λ (b + m + 1) + U (b + m + 1) := by
        simp only [hg]; rw [show b + 1 + (m : ℤ) = b + m + 1 by ring]
      rw [hgm]
      linarith
  -- at the top
  set N := (k - b).toNat with hN
  have hbN : b + N = k := by omega
  have htop := hind N t ht
  rw [hbN] at htop
  have hrefl : ∑ i ∈ Finset.range N, g (b + 1 + i) = ∑ i ∈ Finset.range N, g (k - i) := by
    rw [← Finset.sum_range_reflect (fun i => g (k - i)) N]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    congr 1
    omega
  rw [hrefl] at htop
  have hle : ∑ i ∈ Finset.range N, g (k - i) ≤ ∑' i : ℕ, g (k - i) :=
    hsum.sum_le_tsum _ fun i _ => add_nonneg (hΛ _) (hU _)
  linarith

/-- **SH3 ((2.3) right)**: for an `IsShellChain` with `s` strictly increasing, `s_j → 0` as `j → −∞`, `U ≥ 0` and
`Σ_{j ≤ k} (Λ_j + 2U_j) < ∞`: `B̄^E_{s_k}(c) ⊆ H•_{Σ_{j ≤ k} (Λ_j + 2U_j)}(c)`. -/
theorem escLevel_le_of_shellChain {c : Rd d} {s : ℤ → ℝ} {P : ℤ → ℝ → Rd d} {Λ U : ℤ → ℝ}
    (hP : IsShellChain D c s P Λ U) (hs : StrictMono s) (hs0 : Tendsto s atBot (𝓝 0))
    (hU : ∀ j, 0 ≤ U j) {k : ℤ}
    (hsum : Summable fun i : ℕ => Λ (k - i) + 2 * U (k - i)) {p : Rd d} (hp : ‖p - c‖ ≤ s k) :
    escLevel D (cocompact (Rd d)) c p ≤ ∑' i : ℕ, (Λ (k - i) + 2 * U (k - i)) := by
  have hΛ := hP.diam_nonneg
  have hsum1 : Summable fun i : ℕ => Λ (k - i) + U (k - i) :=
    hsum.of_nonneg_of_le (fun i => add_nonneg (hΛ _) (hU _)) fun i => by linarith [hU (k - i)]
  have hsumU : Summable fun i : ℕ => U (k - i) :=
    hsum.of_nonneg_of_le (fun i => hU _) fun i => by linarith [hU (k - i), hΛ (k - i)]
  set T := ∑' i : ℕ, (Λ (k - i) + U (k - i)) with hT
  have hT0 : 0 ≤ T := tsum_nonneg fun i => add_nonneg (hΛ _) (hU _)
  have hbound : T + U k ≤ ∑' i : ℕ, (Λ (k - i) + 2 * U (k - i)) := by
    have h1 : ∑' i : ℕ, (Λ (k - i) + 2 * U (k - i)) = T + ∑' i : ℕ, U (k - i) := by
      rw [hT, ← hsum1.tsum_add hsumU]
      exact tsum_congr fun i => by ring
    have h2 : U k ≤ ∑' i : ℕ, U (k - i) := by
      have := hsumU.le_tsum 0 fun j _ => hU _
      simpa using this
    linarith
  refine (escLevel_le_of_blocking (S := {q | D.1 (c, q) ≤ T + U k}) (a := s k) (b := s (k + 1))
    (by linarith [hU k]) (fun q hq => hq) (fun π hπ h0 h1 => ?_) hp).trans hbound
  obtain ⟨t, ht, t', ht', hnear⟩ := hP.exists_near hs k hπ h0 h1
  refine ⟨t, ht, ?_⟩
  show D.1 (c, π t) ≤ T + U k
  have h1 := hP.metric_le hs hs0 hU hsum1 ht'
  have h2 := D.apply_triangle c (P k t') (π t)
  rw [D.apply_comm (P k t') (π t)] at h2
  linarith

/-! ### SH4: the interpolations `A(t)`, `S(t)` -/

/-- `Σ_{j ≤ k} f j`, written `∑' i : ℕ, f (k − i)`. -/
def sumLE (f : ℤ → ℝ) (k : ℤ) : ℝ := ∑' i : ℕ, f (k - i)

/-- **(2.4)**: `A(t) = Σ_{j ≤ k−2} L_j + (t − k − Θ) L_{k−1}` for `t ∈ [k + Θ, k + Θ + 1)`, `k = ⌊t − Θ⌋`. -/
def shellA (L : ℤ → ℝ) (Θ t : ℝ) : ℝ :=
  sumLE L (⌊t - Θ⌋ - 2) + (t - ⌊t - Θ⌋ - Θ) * L (⌊t - Θ⌋ - 1)

/-- **(2.4)**: `S(t) = Σ_{j ≤ k+1} C_j + (t − k − Θ) C_{k+2}` for `t ∈ [k + Θ, k + Θ + 1)`, `k = ⌊t − Θ⌋`. -/
def shellS (C : ℤ → ℝ) (Θ t : ℝ) : ℝ :=
  sumLE C (⌊t - Θ⌋ + 1) + (t - ⌊t - Θ⌋ - Θ) * C (⌊t - Θ⌋ + 2)

theorem floor_bounds (Θ t : ℝ) : (⌊t - Θ⌋ : ℝ) + Θ ≤ t ∧ t < (⌊t - Θ⌋ : ℝ) + 1 + Θ := by
  have h1 := Int.floor_le (t - Θ)
  have h2 := Int.lt_floor_add_one (t - Θ)
  constructor <;> linarith

/-- The exponential shells `s_j = e^{j + Θ}` are strictly increasing and tend to `0` at `−∞`. -/
theorem expShell_strictMono (Θ : ℝ) : StrictMono fun j : ℤ => Real.exp (j + Θ) :=
  fun i j hij => Real.exp_lt_exp.2 (by
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith)

theorem expShell_tendsto (Θ : ℝ) : Tendsto (fun j : ℤ => Real.exp (j + Θ)) atBot (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_right _ Θ (tendsto_intCast_atBot_iff.2 tendsto_id))

/-- **SH4 ((2.5) left)**: if `0 ≤ L_j ≤ Cross_D(c; e^{j+Θ}, e^{j+1+Θ})` then `A(t) ≤ D(c, q)` whenever `|q − c| ≥ e^t`. -/
theorem shellA_le (hL : D.IsLength) [ProperSpace D.Space] {c q : Rd d} {Θ t : ℝ} {L : ℤ → ℝ}
    (hL0 : ∀ j, 0 ≤ L j) (hLc : ∀ j : ℤ, L j ≤ cross D c (Real.exp (j + Θ)) (Real.exp (j + 1 + Θ)))
    (hq : Real.exp t ≤ ‖q - c‖) : shellA L Θ t ≤ D.1 (c, q) := by
  set k := ⌊t - Θ⌋ with hk
  obtain ⟨hk1, hk2⟩ := floor_bounds Θ t
  set s : ℤ → ℝ := fun j => Real.exp (j + Θ) with hs
  have hsk : s k ≤ ‖q - c‖ := (Real.exp_le_exp.2 hk1).trans hq
  obtain ⟨hsum, hle⟩ := tsum_cross_shells_le hL (expShell_strictMono Θ).monotone (fun j => (Real.exp_pos _).le) hsk
  have hcross : ∀ i : ℕ, L (k - 1 - i) ≤ cross D c (s (k - 1 - i)) (s (k - i)) := fun i => by
    have := hLc (k - 1 - i)
    simp only [hs]
    convert this using 3
    push_cast; ring
  have hsumL : Summable fun i : ℕ => L (k - 1 - i) := hsum.of_nonneg_of_le (fun i => hL0 _) hcross
  have hLle : ∑' i : ℕ, L (k - 1 - i) ≤ D.1 (c, q) :=
    (hsumL.tsum_le_tsum hcross hsum).trans hle
  have hsplit : ∑' i : ℕ, L (k - 1 - i) = L (k - 1) + sumLE L (k - 2) := by
    rw [hsumL.tsum_eq_zero_add, sumLE]
    congr 1
    · simp
    · exact tsum_congr fun i => by congr 1; push_cast; ring
  have hτ0 : 0 ≤ t - k - Θ := by linarith
  have hτ1 : t - k - Θ ≤ 1 := by linarith
  have hA : shellA L Θ t ≤ sumLE L (k - 2) + L (k - 1) := by
    simp only [shellA, ← hk]
    have := mul_le_of_le_one_left (hL0 (k - 1)) hτ1
    linarith
  linarith

/-- **SH4 ((2.5) right)**: for an `IsShellChain` on the shells `s_j = e^{j+Θ}` with `U ≥ 0` and
`Σ_{j ≤ k} C_j < ∞` for all `k` (`C_j = Λ_j + 2U_j`): `B^E_{e^t}(c) ⊆ H•_{S(t)}(c)`. -/
theorem ball_subset_hullClosed_shellS {c : Rd d} {Θ : ℝ} {P : ℤ → ℝ → Rd d} {Λ U : ℤ → ℝ}
    (hP : IsShellChain D c (fun j => Real.exp (j + Θ)) P Λ U) (hU : ∀ j, 0 ≤ U j)
    (hsum : ∀ k : ℤ, Summable fun i : ℕ => Λ (k - i) + 2 * U (k - i)) (t : ℝ) :
    Metric.ball c (Real.exp t) ⊆ hullClosed D c (shellS (fun j => Λ j + 2 * U j) Θ t) := by
  intro p hp
  set k := ⌊t - Θ⌋ with hk
  obtain ⟨hk1, hk2⟩ := floor_bounds Θ t
  rw [Metric.mem_ball, dist_eq_norm] at hp
  have hp' : ‖p - c‖ ≤ Real.exp (((k + 1 : ℤ) : ℝ) + Θ) := by
    refine hp.le.trans (Real.exp_le_exp.2 ?_)
    push_cast; linarith
  have hΛ := hP.diam_nonneg
  have h := escLevel_le_of_shellChain hP (expShell_strictMono Θ) (expShell_tendsto Θ) hU (hsum (k + 1)) hp'
  refine h.trans ?_
  simp only [shellS, ← hk, sumLE]
  have hτ0 : 0 ≤ t - k - Θ := by linarith
  have := mul_nonneg hτ0 (add_nonneg (hΛ (k + 2)) (mul_nonneg zero_le_two (hU (k + 2))))
  linarith

end ConformalDimension.Hull
