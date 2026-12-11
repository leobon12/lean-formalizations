import ConformalDimension.Graph.Weights
import HigherDimLQGMetric.Metric.WeylMetric

/-!
# Local comparison of two metrics and scale bins (blueprint C §C.7.3.4, deterministic part; packet PC5, item 2)

Two length metrics `D₀, D₁` on `ℝ^d`, a set `U ⊇ B̄(o, ρ)` (open in the applications) on which the internal metrics agree up to a constant
factor `Λ > 0`, `D₁(·,·;U) = Λ D₀(·,·;U)`, and an escape bound `D₀(o, w) ≥ m` on the sphere `|w − o| = ρ`
(the blueprint: `o = 0`, `U = B(0, 2ρ)`, `m = 3/T`, `D₁ = e^{ξφ}·D₀` with `ξφ ≡ log Λ` on `U`; the hypotheses are
bundled in `LocalComparison`, and `LocalComparison.of_weylScale` builds them from a Weyl scaling by a weight that is
constant on `U`, through `HigherDimLQGMetric.internal_eq_of_eq_const`). Then:

* **escape distances** (`le_metric₀`, `le_metric₁`, first-exit argument): `D₀(o, y) ≥ m` and `D₁(o, y) ≥ Λ m` for
  `|y − o| ≥ ρ`;
* **balls** (`metric₁_eq`, `metric₀_lt_iff`, `ballD_eq`, `closedBallD_eq`): `D₀(o, z) < m ⟺ D₁(o, z) < Λ m`, and then
  `D₁(o, z) = Λ D₀(o, z)`; so `B^{D₀}_R(o) = B^{D₁}_{ΛR}(o)` for `R ≤ m` and `B̄^{D₀}_R(o) = B̄^{D₁}_{ΛR}(o)` for
  `R < m`, all inside `B(o, ρ)` (`mem_ball₀`);
* **escape levels and hulls** (`lt_escLevel_iff`, `hullOpen_eq`, `hullClosed_eq`, `hullSphere_eq`): for `c < m`,
  `c < e^{D₀}_o(z) ⟺ Λ c < e^{D₁}_o(z)`; `H°^{D₀}_R(o) = H°^{D₁}_{ΛR}(o)` (`R ≤ m`), `H•^{D₀}_R(o) = H•^{D₁}_{ΛR}(o)`
  (`R < m`), `Σ^{D₀}_v(o) = Σ^{D₁}_{Λv}(o)` (`v < m`);
* **hull-sphere diameters** (`metric₁_eq_of_le`, `dDiam_hullSphere_eq`): for `3v < m`,
  `diam_{D₁} Σ^{D₁}_{Λv}(o) = Λ diam_{D₀} Σ^{D₀}_v(o)`;
* **scale bins** (`vWeight_le_vWeight_bin`, `exists_bin`): if `λ ≤ Λ ≤ bλ` and `64 α^{j−1} < m/3`, then
  `v_j^{(1)}(D₀, o; 1) ≤ v_j^{(b)}(D₁, o; λ)`; every `Λ ∈ [Λ₋, Λ₊]` lies in a bin `[Λ₋ b^i, Λ₋ b^{i+1}]`, `i ≤ N`,
  once `Λ₊ ≤ Λ₋ b^{N+1}`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory
open scoped ENNReal

namespace ConformalDimension.Rooting

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Hull ConformalDimension.Graph

variable {d : ℕ}

/-! ### First exit from a ball -/

/-- **First exit.** For a length metric `D` and a set `U ⊇ B̄(o, ρ)`: if `M ≤ D(o, w; U)` for every `w`
on the sphere `|w − o| = ρ`, then `M ≤ D(o, y)` for every `y` with `|y − o| ≥ ρ`. (A near-optimal curve from `o` to
`y` has an initial piece in `B̄(o, ρ)` ending on the sphere.) -/
theorem le_metric_of_internal_sphere (D : ContMetric d) (hL : D.IsLength) {U : Set (Rd d)} {o : Rd d} {ρ M : ℝ}
    (hρ : 0 < ρ) (hU : Metric.closedBall o ρ ⊆ U)
    (hM : ∀ w, ‖w - o‖ = ρ → ENNReal.ofReal M ≤ D.internal U o w) {y : Rd d} (hy : ρ ≤ ‖y - o‖) :
    M ≤ D.1 (o, y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨P, hPc, hP0, hP1, hPlen⟩ := (D.isLength_iff_curves).1 hL o y ε hε
  set S : Set ℝ := Icc 0 1 ∩ P ⁻¹' {z | ρ ≤ ‖z - o‖} with hSdef
  have hS : IsClosed S := hPc.preimage_isClosed_of_isClosed isClosed_Icc
    (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
  have h1S : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, by simpa [hP1] using hy⟩
  have hbdd : BddBelow S := ⟨0, fun s hs => hs.1.1⟩
  set τ := sInf S with hτdef
  have hτS : τ ∈ S := hS.csInf_mem ⟨1, h1S⟩ hbdd
  have hτ1 : τ ≤ 1 := csInf_le hbdd h1S
  have hτ0 : 0 ≤ τ := hτS.1.1
  have hbefore : ∀ s, 0 ≤ s → s < τ → ‖P s - o‖ < ρ := fun s hs0 hsτ => by
    by_contra hs
    exact absurd (csInf_le hbdd ⟨⟨hs0, hsτ.le.trans hτ1⟩, not_lt.1 hs⟩) (not_le.2 hsτ)
  have hτpos : 0 < τ := by
    rcases hτ0.lt_or_eq with h | h
    · exact h
    · have := hτS.2
      rw [← h, mem_preimage, mem_ofPred_eq, hP0, sub_self, norm_zero] at this
      exact absurd this (not_le.2 hρ)
  have hτball : P τ ∈ Metric.closedBall o ρ := by
    have hcw : ContinuousWithinAt P (Ico 0 τ) τ :=
      (hPc τ ⟨hτ0, hτ1⟩).mono (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hτ1))
    have hcl : τ ∈ closure (Ico 0 τ) := by rw [closure_Ico hτpos.ne]; exact ⟨hτ0, le_rfl⟩
    have himg := hcw.mem_closure_image hcl
    refine closure_minimal ?_ Metric.isClosed_closedBall himg
    rintro _ ⟨s, hs, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact (hbefore s hs.1 hs.2).le
  have hτsph : ‖P τ - o‖ = ρ := by
    refine le_antisymm ?_ hτS.2
    have := hτball; rwa [Metric.mem_closedBall, dist_eq_norm] at this
  have hmaps : MapsTo P (Icc 0 τ) U := fun s hs => by
    refine hU ?_
    rcases hs.2.lt_or_eq with h | h
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact (hbefore s hs.1 h).le
    · rw [h]; exact hτball
  have hint := D.internal_le_len hτ0 (hPc.mono (Icc_subset_Icc le_rfl hτ1)) hmaps
  rw [hP0] at hint
  have h2 : ENNReal.ofReal M ≤ ENNReal.ofReal (D.1 (o, y) + ε) := by
    calc ENNReal.ofReal M ≤ D.internal U o (P τ) := hM _ hτsph
      _ ≤ D.len P 0 τ := hint
      _ ≤ D.len P 0 1 := D.len_mono P le_rfl hτ1
      _ ≤ ENNReal.ofReal (D.1 (o, y)) + ENNReal.ofReal ε := hPlen
      _ = ENNReal.ofReal (D.1 (o, y) + ε) := (ENNReal.ofReal_add (D.nonneg _ _) hε.le).symm
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (D.nonneg _ _) hε.le)).1 h2

/-! ### The comparison hypotheses -/

/-- **Hypotheses of the local comparison** (blueprint C §C.7.3.4 (ii)): `D₀, D₁` length metrics, `U ⊇ B̄(o, ρ)`,
`D₁(·,·;U) = Λ D₀(·,·;U)` on `U`, and the escape bound `m ≤ D₀(o, w)` on the sphere `|w − o| = ρ`. -/
structure LocalComparison (D₀ D₁ : ContMetric d) (U : Set (Rd d)) (o : Rd d) (ρ Λ m : ℝ) : Prop where
  isLength₀ : D₀.IsLength
  isLength₁ : D₁.IsLength
  rho_pos : 0 < ρ
  lam_pos : 0 < Λ
  closedBall_subset : Metric.closedBall o ρ ⊆ U
  internal_eq : ∀ z ∈ U, ∀ w ∈ U, D₁.internal U z w = ENNReal.ofReal Λ * D₀.internal U z w
  escape : ∀ w, ‖w - o‖ = ρ → m ≤ D₀.1 (o, w)

/-- The hypotheses from a Weyl scaling `D₁ = e^{ξ f}·D₀` by a weight with `ξ f ≡ c` on the open set `U`
(`Λ = e^c`). -/
theorem LocalComparison.of_weylScale {D₀ D₁ : ContMetric d} {ξ : ℝ} {f : C(Rd d, ℝ)}
    (hD₁ : ∀ x y : Rd d, ENNReal.ofReal (D₁.1 (x, y)) = weylScale ξ f D₀ x y) (hL₀ : D₀.IsLength)
    {U : Set (Rd d)} (hU : IsOpen U) {c : ℝ} (hf : ∀ x ∈ U, ξ * f x = c) {o : Rd d} {ρ m : ℝ} (hρ : 0 < ρ)
    (hsub : Metric.closedBall o ρ ⊆ U) (hesc : ∀ w, ‖w - o‖ = ρ → m ≤ D₀.1 (o, w)) :
    LocalComparison D₀ D₁ U o ρ (Real.exp c) m where
  isLength₀ := hL₀
  isLength₁ := isLength_of_eq_weylScale D₁ hD₁
  rho_pos := hρ
  lam_pos := Real.exp_pos c
  closedBall_subset := hsub
  internal_eq := fun z _ w _ => internal_eq_of_eq_const D₁ hD₁ hU hf z w
  escape := hesc

namespace LocalComparison

variable {D₀ D₁ : ContMetric d} {U : Set (Rd d)} {o : Rd d} {ρ Λ m : ℝ}

theorem center_mem (hC : LocalComparison D₀ D₁ U o ρ Λ m) : o ∈ U :=
  hC.closedBall_subset (Metric.mem_closedBall_self hC.rho_pos.le)

/-- **Escape distance of `D₀`**: `m ≤ D₀(o, y)` for `|y − o| ≥ ρ`. -/
theorem le_metric₀ (hC : LocalComparison D₀ D₁ U o ρ Λ m) {y : Rd d} (hy : ρ ≤ ‖y - o‖) : m ≤ D₀.1 (o, y) :=
  le_metric_of_internal_sphere D₀ hC.isLength₀ hC.rho_pos hC.closedBall_subset
    (fun w hw => (ENNReal.ofReal_le_ofReal (hC.escape w hw)).trans (D₀.ofReal_le_internal U o w)) hy

/-- **Escape distance of `D₁`**: `Λ m ≤ D₁(o, y)` for `|y − o| ≥ ρ`. -/
theorem le_metric₁ (hC : LocalComparison D₀ D₁ U o ρ Λ m) {y : Rd d} (hy : ρ ≤ ‖y - o‖) :
    Λ * m ≤ D₁.1 (o, y) := by
  refine le_metric_of_internal_sphere D₁ hC.isLength₁ hC.rho_pos hC.closedBall_subset (fun w hw => ?_) hy
  have hwU : w ∈ U := hC.closedBall_subset (by rw [Metric.mem_closedBall, dist_eq_norm, hw])
  rw [hC.internal_eq o hC.center_mem w hwU, ENNReal.ofReal_mul hC.lam_pos.le]
  exact mul_le_mul_right ((ENNReal.ofReal_le_ofReal (hC.escape w hw)).trans (D₀.ofReal_le_internal U o w)) _

theorem mem_ball₀ (hC : LocalComparison D₀ D₁ U o ρ Λ m) {z : Rd d} (hz : D₀.1 (o, z) < m) :
    z ∈ Metric.ball o ρ := by
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra h
  exact absurd (hC.le_metric₀ (not_lt.1 h)) (not_le.2 hz)

theorem mem_ball₁ (hC : LocalComparison D₀ D₁ U o ρ Λ m) {z : Rd d} (hz : D₁.1 (o, z) < Λ * m) :
    z ∈ Metric.ball o ρ := by
  rw [Metric.mem_ball, dist_eq_norm]
  by_contra h
  exact absurd (hC.le_metric₁ (not_lt.1 h)) (not_le.2 hz)

theorem mem_U₀ (hC : LocalComparison D₀ D₁ U o ρ Λ m) {z : Rd d} (hz : D₀.1 (o, z) < m) : z ∈ U :=
  hC.closedBall_subset (Metric.ball_subset_closedBall (hC.mem_ball₀ hz))

theorem mem_U₁ (hC : LocalComparison D₀ D₁ U o ρ Λ m) {z : Rd d} (hz : D₁.1 (o, z) < Λ * m) : z ∈ U :=
  hC.closedBall_subset (Metric.ball_subset_closedBall (hC.mem_ball₁ hz))

/-- **Distances from the centre**: `D₀(o, z) < m ⇒ D₁(o, z) = Λ D₀(o, z)`. -/
theorem metric₁_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) {z : Rd d} (hz : D₀.1 (o, z) < m) :
    D₁.1 (o, z) = Λ * D₀.1 (o, z) := by
  have hzU := hC.mem_U₀ hz
  have h0 : D₀.internal U o z = ENNReal.ofReal (D₀.1 (o, z)) :=
    D₀.internal_eq_of_ball_subset hC.isLength₀ (fun y hy => hC.mem_U₀ hy) hz
  have hle : D₁.1 (o, z) ≤ Λ * D₀.1 (o, z) := by
    have h := D₁.ofReal_le_internal U o z
    rw [hC.internal_eq o hC.center_mem z hzU, h0, ← ENNReal.ofReal_mul hC.lam_pos.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC.lam_pos.le (D₀.nonneg _ _))).1 h
  have hlt : D₁.1 (o, z) < Λ * m := hle.trans_lt (mul_lt_mul_of_pos_left hz hC.lam_pos)
  have h1 : D₁.internal U o z = ENNReal.ofReal (D₁.1 (o, z)) :=
    D₁.internal_eq_of_ball_subset hC.isLength₁ (fun y hy => hC.mem_U₁ hy) hlt
  have h := hC.internal_eq o hC.center_mem z hzU
  rw [h1, h0, ← ENNReal.ofReal_mul hC.lam_pos.le] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (D₁.nonneg _ _) (mul_nonneg hC.lam_pos.le (D₀.nonneg _ _))).1 h

/-- `D₀(o, z) < m ⟺ D₁(o, z) < Λ m`. -/
theorem metric₀_lt_iff (hC : LocalComparison D₀ D₁ U o ρ Λ m) (z : Rd d) :
    D₀.1 (o, z) < m ↔ D₁.1 (o, z) < Λ * m := by
  constructor
  · intro hz
    rw [hC.metric₁_eq hz]
    exact mul_lt_mul_of_pos_left hz hC.lam_pos
  · intro hz
    have hzU := hC.mem_U₁ hz
    have h1 : D₁.internal U o z = ENNReal.ofReal (D₁.1 (o, z)) :=
      D₁.internal_eq_of_ball_subset hC.isLength₁ (fun y hy => hC.mem_U₁ hy) hz
    have h := hC.internal_eq o hC.center_mem z hzU
    rw [h1] at h
    have hle : ENNReal.ofReal (Λ * D₀.1 (o, z)) ≤ ENNReal.ofReal (D₁.1 (o, z)) := by
      rw [h, ENNReal.ofReal_mul hC.lam_pos.le]
      exact mul_le_mul_right (D₀.ofReal_le_internal U o z) _
    have hle' := (ENNReal.ofReal_le_ofReal_iff (D₁.nonneg _ _)).1 hle
    by_contra hm
    have : Λ * m ≤ Λ * D₀.1 (o, z) := mul_le_mul_of_nonneg_left (not_lt.1 hm) hC.lam_pos.le
    linarith

/-- `min (D₁(o, z)) (Λ m) = Λ min (D₀(o, z)) m` for every `z`. -/
theorem min_metric_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) (z : Rd d) :
    min (D₁.1 (o, z)) (Λ * m) = Λ * min (D₀.1 (o, z)) m := by
  rcases lt_or_ge (D₀.1 (o, z)) m with hz | hz
  · rw [hC.metric₁_eq hz, min_eq_left (mul_le_mul_of_nonneg_left hz.le hC.lam_pos.le), min_eq_left hz.le]
  · have h1 : Λ * m ≤ D₁.1 (o, z) := not_lt.1 fun h => absurd ((hC.metric₀_lt_iff z).2 h) (not_lt.2 hz)
    rw [min_eq_right h1, min_eq_right hz]

/-- **Open `D`-balls**: `B^{D₀}_R(o) = B^{D₁}_{ΛR}(o)` for `R ≤ m`. -/
theorem ballD_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) {R : ℝ} (hR : R ≤ m) :
    {z | D₀.1 (o, z) < R} = {z | D₁.1 (o, z) < Λ * R} := by
  ext z
  simp only [mem_ofPred_eq]
  constructor
  · intro hz
    rw [hC.metric₁_eq (hz.trans_le hR)]
    exact mul_lt_mul_of_pos_left hz hC.lam_pos
  · intro hz
    have hm : D₀.1 (o, z) < m := (hC.metric₀_lt_iff z).2
      (hz.trans_le (mul_le_mul_of_nonneg_left hR hC.lam_pos.le))
    rw [hC.metric₁_eq hm] at hz
    exact lt_of_mul_lt_mul_left hz hC.lam_pos.le

/-- **Closed `D`-balls**: `B̄^{D₀}_R(o) = B̄^{D₁}_{ΛR}(o)` for `R < m`. -/
theorem closedBallD_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) {R : ℝ} (hR : R < m) :
    {z | D₀.1 (o, z) ≤ R} = {z | D₁.1 (o, z) ≤ Λ * R} := by
  ext z
  simp only [mem_ofPred_eq]
  constructor
  · intro hz
    rw [hC.metric₁_eq (hz.trans_lt hR)]
    exact mul_le_mul_of_nonneg_left hz hC.lam_pos.le
  · intro hz
    have hm : D₀.1 (o, z) < m := (hC.metric₀_lt_iff z).2
      (hz.trans_lt (mul_lt_mul_of_pos_left hR hC.lam_pos))
    rw [hC.metric₁_eq hm] at hz
    exact le_of_mul_le_mul_left hz hC.lam_pos

/-! ### Escape levels and hulls -/

/-- **Escape levels**: for `c < m`, `c < e^{D₀}_o(z) ⟺ Λ c < e^{D₁}_o(z)`. -/
theorem lt_escLevel_iff (hC : LocalComparison D₀ D₁ U o ρ Λ m) {c : ℝ} (hc : c < m) (z : Rd d) :
    c < escLevel D₀ (cocompact (Rd d)) o z ↔ Λ * c < escLevel D₁ (cocompact (Rd d)) o z := by
  have hΛ := hC.lam_pos
  constructor
  · intro h
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact (mul_neg_of_pos_of_neg hΛ hc0).trans_le (escLevel_nonneg D₁ _ o z)
    obtain ⟨γ, hγ, hlev⟩ := exists_lev_gt D₀ hc0 h
    have hmin : c < min (lev D₀ o γ) m := lt_min hlev hc
    have hlev₁ : Λ * min (lev D₀ o γ) m ≤ lev D₁ o γ := le_lev D₁ fun t ht => by
      have h1 := hC.min_metric_eq (γ t)
      have h2 : min (lev D₀ o γ) m ≤ min (D₀.1 (o, γ t)) m := min_le_min_right _ (lev_le D₀ ht)
      calc Λ * min (lev D₀ o γ) m ≤ Λ * min (D₀.1 (o, γ t)) m := mul_le_mul_of_nonneg_left h2 hΛ.le
        _ = min (D₁.1 (o, γ t)) (Λ * m) := h1.symm
        _ ≤ D₁.1 (o, γ t) := min_le_left _ _
    exact (mul_lt_mul_of_pos_left hmin hΛ).trans_le (hlev₁.trans (lev_le_escLevel D₁ hγ))
  · intro h
    rcases lt_or_ge c 0 with hc0 | hc0
    · exact hc0.trans_le (escLevel_nonneg D₀ _ o z)
    obtain ⟨γ, hγ, hlev⟩ := exists_lev_gt D₁ (mul_nonneg hΛ.le hc0) h
    have hmin : Λ * c < min (lev D₁ o γ) (Λ * m) := lt_min hlev (mul_lt_mul_of_pos_left hc hΛ)
    have hlev₀ : min (lev D₁ o γ) (Λ * m) / Λ ≤ lev D₀ o γ := le_lev D₀ fun t ht => by
      have h1 := hC.min_metric_eq (γ t)
      have h2 : min (lev D₁ o γ) (Λ * m) ≤ min (D₁.1 (o, γ t)) (Λ * m) := min_le_min_right _ (lev_le D₁ ht)
      rw [div_le_iff₀ hΛ]
      calc min (lev D₁ o γ) (Λ * m) ≤ min (D₁.1 (o, γ t)) (Λ * m) := h2
        _ = Λ * min (D₀.1 (o, γ t)) m := h1
        _ ≤ Λ * D₀.1 (o, γ t) := mul_le_mul_of_nonneg_left (min_le_left _ _) hΛ.le
        _ = D₀.1 (o, γ t) * Λ := mul_comm _ _
    have : c < min (lev D₁ o γ) (Λ * m) / Λ := by rw [lt_div_iff₀ hΛ, mul_comm]; exact hmin
    exact this.trans_le (hlev₀.trans (lev_le_escLevel D₀ hγ))

/-- **Open hulls**: `H°^{D₀}_R(o) = H°^{D₁}_{ΛR}(o)` for `R ≤ m`. -/
theorem hullOpen_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) {R : ℝ} (hR : R ≤ m) :
    hullOpen D₀ o R = hullOpen D₁ o (Λ * R) := by
  have hΛ := hC.lam_pos
  ext z
  simp only [mem_hullOpen]
  constructor
  · intro hz
    by_contra h
    have h' : Λ * escLevel D₀ (cocompact (Rd d)) o z < escLevel D₁ (cocompact (Rd d)) o z :=
      (mul_lt_mul_of_pos_left hz hΛ).trans_le (not_lt.1 h)
    exact lt_irrefl _ ((hC.lt_escLevel_iff (hz.trans_le hR) z).2 h')
  · intro hz
    by_contra h
    have hc : escLevel D₁ (cocompact (Rd d)) o z / Λ < R := by rw [div_lt_iff₀ hΛ, mul_comm]; exact hz
    have h' := (hC.lt_escLevel_iff (hc.trans_le hR) z).1 (hc.trans_le (not_lt.1 h))
    rw [mul_div_cancel₀ _ hΛ.ne'] at h'
    exact lt_irrefl _ h'

/-- **Closed hulls**: `H•^{D₀}_R(o) = H•^{D₁}_{ΛR}(o)` for `R < m`. -/
theorem hullClosed_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) {R : ℝ} (hR : R < m) :
    hullClosed D₀ o R = hullClosed D₁ o (Λ * R) := by
  ext z
  simp only [mem_hullClosed]
  constructor
  · intro hz
    by_contra h
    exact absurd ((hC.lt_escLevel_iff hR z).2 (not_le.1 h)) (not_lt.2 hz)
  · intro hz
    by_contra h
    exact absurd ((hC.lt_escLevel_iff hR z).1 (not_le.1 h)) (not_lt.2 hz)

/-- **Hull spheres**: `Σ^{D₀}_v(o) = Σ^{D₁}_{Λv}(o)` for `v < m`. -/
theorem hullSphere_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) {v : ℝ} (hv : v < m) :
    hullSphere D₀ o v = hullSphere D₁ o (Λ * v) := by
  have hΛ := hC.lam_pos
  have hO := hC.hullOpen_eq hv.le
  have hK := hC.hullClosed_eq hv
  ext z
  simp only [mem_hullSphere]
  have he : escLevel D₀ (cocompact (Rd d)) o z = v ↔ escLevel D₁ (cocompact (Rd d)) o z = Λ * v := by
    have h1 : z ∈ hullOpen D₀ o v ↔ z ∈ hullOpen D₁ o (Λ * v) := by rw [hO]
    have h2 : z ∈ hullClosed D₀ o v ↔ z ∈ hullClosed D₁ o (Λ * v) := by rw [hK]
    simp only [mem_hullOpen, mem_hullClosed] at h1 h2
    constructor
    · intro h
      exact le_antisymm (h2.1 h.le) (not_lt.1 fun h' => absurd (h1.2 h') (not_lt.2 h.ge))
    · intro h
      exact le_antisymm (h2.2 h.le) (not_lt.1 fun h' => absurd (h1.1 h') (not_lt.2 h.ge))
  rw [he]
  apply and_congr_right
  intro _
  constructor
  · intro h
    rw [hC.metric₁_eq (h ▸ hv), h]
  · intro h
    have hm : D₀.1 (o, z) < m := (hC.metric₀_lt_iff z).2 (h ▸ mul_lt_mul_of_pos_left hv hΛ)
    rw [hC.metric₁_eq hm] at h
    exact mul_left_cancel₀ hΛ.ne' h

/-! ### Distances between points near the centre; hull-sphere diameters -/

/-- **Pairs near the centre**: if `D₀(o, z), D₀(o, w) ≤ v` and `3 v < m`, then `D₁(z, w) = Λ D₀(z, w)`. -/
theorem metric₁_eq_of_le (hC : LocalComparison D₀ D₁ U o ρ Λ m) {v : ℝ} (hv : 3 * v < m) {z w : Rd d}
    (hz : D₀.1 (o, z) ≤ v) (hw : D₀.1 (o, w) ≤ v) : D₁.1 (z, w) = Λ * D₀.1 (z, w) := by
  have hΛ := hC.lam_pos
  have hv0 : 0 ≤ v := (D₀.nonneg _ _).trans hz
  have hvm : v < m := by linarith
  have hzU := hC.mem_U₀ (hz.trans_lt hvm)
  have hwU := hC.mem_U₀ (hw.trans_lt hvm)
  -- the `D₀` side
  have hzw₀ : D₀.1 (z, w) ≤ 2 * v := by
    have := D₀.apply_triangle z o w; have := D₀.apply_comm z o; linarith
  have h0 : D₀.internal U z w = ENNReal.ofReal (D₀.1 (z, w)) :=
    D₀.internal_eq_of_ball_subset hC.isLength₀ (r := m - v) (fun y hy => hC.mem_U₀ (by
      have := D₀.apply_triangle o z y; linarith)) (by linarith)
  have hle : D₁.1 (z, w) ≤ Λ * D₀.1 (z, w) := by
    have h := D₁.ofReal_le_internal U z w
    rw [hC.internal_eq z hzU w hwU, h0, ← ENNReal.ofReal_mul hΛ.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hΛ.le (D₀.nonneg _ _))).1 h
  -- the `D₁` side
  have hz₁ : D₁.1 (o, z) ≤ Λ * v := by
    rw [hC.metric₁_eq (hz.trans_lt hvm)]; exact mul_le_mul_of_nonneg_left hz hΛ.le
  have hw₁ : D₁.1 (o, w) ≤ Λ * v := by
    rw [hC.metric₁_eq (hw.trans_lt hvm)]; exact mul_le_mul_of_nonneg_left hw hΛ.le
  have hzw₁ : D₁.1 (z, w) ≤ 2 * (Λ * v) := by
    have := D₁.apply_triangle z o w; have := D₁.apply_comm z o; linarith
  have hΛv : Λ * v * 3 < Λ * m := by nlinarith
  have h1 : D₁.internal U z w = ENNReal.ofReal (D₁.1 (z, w)) :=
    D₁.internal_eq_of_ball_subset hC.isLength₁ (r := Λ * m - Λ * v) (fun y hy => hC.mem_U₁ (by
      have := D₁.apply_triangle o z y; linarith)) (by linarith)
  have hge : Λ * D₀.1 (z, w) ≤ D₁.1 (z, w) := by
    have h := hC.internal_eq z hzU w hwU
    rw [h1] at h
    have h' : ENNReal.ofReal (Λ * D₀.1 (z, w)) ≤ ENNReal.ofReal (D₁.1 (z, w)) := by
      rw [h, ENNReal.ofReal_mul hΛ.le]
      exact mul_le_mul_right (D₀.ofReal_le_internal U z w) _
    exact (ENNReal.ofReal_le_ofReal_iff (D₁.nonneg _ _)).1 h'
  exact le_antisymm hle hge

/-- **Hull-sphere diameters**: `diam_{D₁} Σ^{D₁}_{Λv}(o) = Λ diam_{D₀} Σ^{D₀}_v(o)` for `3 v < m`. -/
theorem dDiam_hullSphere_eq (hC : LocalComparison D₀ D₁ U o ρ Λ m) {v : ℝ} (hv : 3 * v < m) :
    dDiam D₁ (hullSphere D₁ o (Λ * v)) = Λ * dDiam D₀ (hullSphere D₀ o v) := by
  have hΛ := hC.lam_pos
  have hnonpos : ∀ (D : ContMetric d) {u : ℝ}, u ≤ 0 → dDiam D (hullSphere D o u) = 0 := by
    intro D u hu
    have hsub : ∀ z ∈ hullSphere D o u, z = o := fun z hz =>
      (D.eq_of_apply_eq_zero (le_antisymm ((mem_hullSphere.1 hz).2.le.trans hu) (D.nonneg o z))).symm
    refine le_antisymm (dDiam_le D le_rfl fun z hz w hw => ?_) (dDiam_nonneg D _)
    rw [hsub z hz, hsub w hw, D.apply_self]
  rcases le_or_gt v 0 with hv0 | hv0
  · rw [hnonpos D₁ (mul_nonpos_of_nonneg_of_nonpos hΛ.le hv0), hnonpos D₀ hv0, mul_zero]
  have hvm : v < m := by linarith
  rw [← hC.hullSphere_eq hvm]
  set S := hullSphere D₀ o v
  have hpair : ∀ z ∈ S, ∀ w ∈ S, D₁.1 (z, w) = Λ * D₀.1 (z, w) := fun z hz w hw =>
    hC.metric₁_eq_of_le hv (mem_hullSphere.1 hz).2.le (mem_hullSphere.1 hw).2.le
  have hS₀ : Bornology.IsBounded (D₀.pt '' S) := isBounded_image_hullSphere o v
  have hS₁ : Bornology.IsBounded (D₁.pt '' S) := by
    have h := isBounded_image_hullSphere (D := D₁) o (Λ * v)
    rwa [← hC.hullSphere_eq hvm] at h
  refine le_antisymm (dDiam_le D₁ (mul_nonneg hΛ.le (dDiam_nonneg D₀ S)) fun z hz w hw => ?_) ?_
  · rw [hpair z hz w hw]
    exact mul_le_mul_of_nonneg_left (metric_le_dDiam D₀ hS₀ hz hw) hΛ.le
  · rw [← le_div_iff₀' hΛ]
    refine dDiam_le D₀ (div_nonneg (dDiam_nonneg D₁ S) hΛ.le) fun z hz w hw => ?_
    rw [le_div_iff₀' hΛ, ← hpair z hz w hw]
    exact metric_le_dDiam D₁ hS₁ hz hw

/-! ### Scale bins -/

/-- **Bin comparison** (blueprint C §C.7.3.4 (iii)): if `λ ≤ Λ ≤ b λ` and `64 α^{j−1} < m/3`
(`= 1/T` for `m = 3/T`), then `v_j^{(1)}(D₀, o; 1) ≤ v_j^{(b)}(D₁, o; λ)`. -/
theorem vWeight_le_vWeight_bin (hC : LocalComparison D₀ D₁ U o ρ Λ m) (hd : 0 < d) [ProperSpace D₀.Space]
    [ProperSpace D₁.Space] {α ζ η b lam : ℝ} {j : ℤ} (hα : 0 < α) (hα1 : α ≤ 1) (hζ : 0 ≤ ζ) (hlam : 0 < lam)
    (hlo : lam ≤ Λ) (hhi : Λ ≤ b * lam) (hj : 64 * rScale α 1 (j - 1) < m / 3) :
    vWeight D₀ α ζ η 1 1 j o ≤ vWeight D₁ α ζ η lam b j o := by
  have hΛ := hC.lam_pos
  set r' := rScale α 1 (j - 1) with hr'def
  have hr'pos : 0 < r' := rScale_pos hα one_pos _
  have hrj : rScale α 1 j ≤ r' := by
    rw [rScale_eq hα]; exact mul_le_of_le_one_left hr'pos.le hα1
  have huj : uScale α ζ 1 j ≤ r' := by
    rw [uScale_eq hα]; exact mul_le_of_le_one_left hr'pos.le (Real.rpow_le_one hα.le hα1 hζ)
  have hrlam : rScale α lam j = lam * rScale α 1 j := by simp only [rScale, one_mul]
  have hulam : uScale α ζ lam j = lam * uScale α ζ 1 j := by simp only [uScale, one_mul]
  have hu0 : 0 ≤ uScale α ζ 1 j := (uScale_pos hα one_pos j).le
  have hr0 : 0 ≤ rScale α 1 j := (rScale_pos hα one_pos j).le
  have hmr : 192 * r' < m := by linarith
  refine vWeight_le_vWeight_of_subset hd hC.isLength₁ (uScale_pos hα hlam j) ?_ ?_ ?_
  · -- outer radius: `H•^{D₀}_{64 r_j} = H•^{D₁}_{64 Λ r_j} ⊆ H•^{D₁}_{64 b λ r_j}`
    rw [hC.hullClosed_eq (show 64 * 1 * rScale α 1 j < m by linarith)]
    refine hullClosed_mono ?_
    rw [hrlam]
    have := mul_le_mul_of_nonneg_right hhi (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) hr0)
    nlinarith
  · -- inner radius: `H°^{D₁}_{λ u_j/2} ⊆ H°^{D₁}_{Λ u_j/2} = H°^{D₀}_{u_j/2}`
    rw [hC.hullOpen_eq (show uScale α ζ 1 j / 2 ≤ m by linarith)]
    refine hullOpen_mono ?_
    rw [hulam]
    have := mul_le_mul_of_nonneg_right hlo hu0
    linarith
  · -- the boundary event, by contraposition and the diameter scaling
    intro h₁
    by_contra h₀
    refine not_fStarB_of_scaled (Λ := Λ) hα hΛ h₀ (by linarith) (by linarith) (fun v hv => ?_) h₁
    have hv3 : 3 * v < m := by
      have := hv.2; rw [← hr'def] at this; linarith
    exact (hC.dDiam_hullSphere_eq hv3).le

end LocalComparison

/-- `j ↦ r_{j−1} = R₀ α^{j−1}` is nonincreasing for `0 < α ≤ 1`, so the condition `64 r_{j₀−1} < m/3` of
`vWeight_le_vWeight_bin` at `j₀` holds for every `j ≥ j₀`. -/
theorem rScale_sub_one_le {α R₀ : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) (hR₀ : 0 ≤ R₀) {j₀ j : ℤ} (h : j₀ ≤ j) :
    rScale α R₀ (j - 1) ≤ rScale α R₀ (j₀ - 1) := by
  unfold rScale
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hα hα1 ?_) hR₀
  have : (j₀ : ℝ) ≤ j := Int.cast_le.2 h
  push_cast
  linarith

/-- **Scale bins**: every `Λ ∈ [Λ₋, Λ₊]` lies in some bin `[Λ₋ b^i, Λ₋ b^{i+1}]` with `i ≤ N`, once `b > 1`,
`Λ₋ > 0` and `Λ₊ ≤ Λ₋ b^{N+1}`. -/
theorem exists_bin {b Λm Λp Λ : ℝ} (hb : 1 < b) (hΛm : 0 < Λm) (hlo : Λm ≤ Λ) (hhi : Λ ≤ Λp) {N : ℕ}
    (hN : Λp ≤ Λm * b ^ (N + 1)) : ∃ i : ℕ, i ≤ N ∧ Λm * b ^ i ≤ Λ ∧ Λ ≤ Λm * b ^ (i + 1) := by
  have hx : 1 ≤ Λ / Λm := by rw [le_div_iff₀ hΛm, one_mul]; exact hlo
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near hx hb
  rw [le_div_iff₀ hΛm, mul_comm] at hi1
  rw [div_lt_iff₀ hΛm, mul_comm] at hi2
  rcases le_or_gt i N with hiN | hiN
  · exact ⟨i, hiN, hi1, hi2.le⟩
  · refine ⟨N, le_rfl, ?_, hhi.trans hN⟩
    have hb0 : 0 < b := one_pos.trans hb
    calc Λm * b ^ N ≤ Λm * b ^ i :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb.le hiN.le) hΛm.le
      _ ≤ Λ := hi1

end ConformalDimension.Rooting
