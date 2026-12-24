import ChargeContinuity.B9Def

/-!
# `StB9`, part 3: the band is compact and connected; chains with a bounded number of steps
-/

set_option autoImplicit false
noncomputable section
open TopologicalSpace Set Filter Topology
open PositiveQMetric StrongConfluence
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.B9

/-! ### Chains -/

section Chain
variable {X : Type*} [PseudoMetricSpace X] {S : Set X} {δ : ℝ}

/-- `p` and `q` are joined by a chain in `S` with `n` steps of length `≤ δ` -/
def Rch (S : Set X) (δ : ℝ) (n : ℕ) (p q : X) : Prop := ∃ x : ℕ → X, x 0 = p ∧ x n = q ∧ (∀ i ≤ n, x i ∈ S) ∧ ∀ i < n, dist (x (i + 1)) (x i) ≤ δ

theorem Rch.step {n : ℕ} {p q y : X} (h : Rch S δ n p q) (hy : y ∈ S) (hd : dist y q ≤ δ) : Rch S δ (n + 1) p y := by
  obtain ⟨x, h0, h1, h2, h3⟩ := h
  refine ⟨fun i => if i ≤ n then x i else y, by simp [h0], by simp, fun i hi => ?_, fun i hi => ?_⟩
  · dsimp only; split_ifs with h
    · exact h2 i h
    · exact hy
  · dsimp only
    rcases (Nat.lt_succ_iff.1 hi).lt_or_eq with h | rfl
    · rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact h3 i h
    · rw [ite_eq_right (by omega), ite_eq_left le_rfl, h1]; exact hd

theorem Rch.symm {n : ℕ} {p q : X} (h : Rch S δ n p q) : Rch S δ n q p := by
  obtain ⟨x, h0, h1, h2, h3⟩ := h
  refine ⟨fun i => x (n - i), by simp [h1], by simp [h0], fun i _ => h2 _ (by omega), fun i hi => ?_⟩
  have h4 := h3 (n - (i + 1)) (by omega)
  rw [show n - (i + 1) + 1 = n - i by omega] at h4
  rw [dist_comm]; exact h4

theorem Rch.trans {n m : ℕ} {p q r : X} (h : Rch S δ n p q) (h' : Rch S δ m q r) : Rch S δ (n + m) p r := by
  obtain ⟨x, h0, h1, h2, h3⟩ := h'
  suffices H : ∀ i ≤ m, Rch S δ (n + i) p (x i) by have := H m le_rfl; rwa [h1] at this
  intro i
  induction i with
  | zero => intro _; rw [h0]; exact h
  | succ i ih => intro hi; exact (ih (by omega)).step (h2 _ hi) (h3 i (by omega))

/-- **In a compact connected set any two points are joined by a chain with a bounded number of short steps.** -/
theorem exists_rch (hS : IsCompact S) (hc : IsPreconnected S) (hδ : 0 < δ) : ∃ N : ℕ, ∀ p ∈ S, ∀ q ∈ S, Rch S δ N p q := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact ⟨0, fun p hp => absurd hp (notMem_empty p)⟩
  let V : ℕ → Set X := fun n => ⋃ q ∈ {q | q ∈ S ∧ Rch S δ n p₀ q}, Metric.ball q δ
  have hV : ∀ n, IsOpen (V n) := fun n => isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hmono : Monotone V := monotone_nat_of_le_succ fun n => iUnion₂_subset fun q hq => subset_biUnion_of_mem (u := fun q => Metric.ball q δ) ⟨hq.1, hq.2.step hq.1 (by rw [dist_self]; exact hδ.le)⟩
  have h0 : Rch S δ 0 p₀ p₀ := ⟨fun _ => p₀, rfl, rfl, fun _ _ => hp₀, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  have hsub : S ⊆ ⋃ n, V n := by
    by_contra hn
    obtain ⟨y, hy, hyn⟩ := not_subset.1 hn
    let W : Set X := ⋃ q ∈ S \ ⋃ n, V n, Metric.ball q δ
    obtain ⟨z, hz, hz1, hz2⟩ := hc (⋃ n, V n) W (isOpen_iUnion hV) (isOpen_biUnion fun _ _ => Metric.isOpen_ball)
      (fun x hx => by
        by_cases h : x ∈ ⋃ n, V n
        · exact Or.inl h
        · exact Or.inr (mem_biUnion (show x ∈ S \ ⋃ n, V n from ⟨hx, h⟩) (Metric.mem_ball_self hδ)))
      ⟨p₀, hp₀, mem_iUnion.2 ⟨0, mem_biUnion (show p₀ ∈ {q | q ∈ S ∧ Rch S δ 0 p₀ q} from ⟨hp₀, h0⟩) (Metric.mem_ball_self hδ)⟩⟩
      ⟨y, hy, mem_biUnion (show y ∈ S \ ⋃ n, V n from ⟨hy, hyn⟩) (Metric.mem_ball_self hδ)⟩
    obtain ⟨n, hn'⟩ := mem_iUnion.1 hz1
    obtain ⟨q, hq, hzq⟩ := mem_iUnion₂.1 hn'
    obtain ⟨q', hq', hzq'⟩ := mem_iUnion₂.1 hz2
    exact hq'.2 (mem_iUnion.2 ⟨n + 1, mem_biUnion (show z ∈ {q | q ∈ S ∧ Rch S δ (n + 1) p₀ q} from ⟨hz, hq.2.step hz hzq.le⟩) (Metric.mem_ball_comm.1 hzq')⟩)
  obtain ⟨n, hn⟩ := hS.elim_directed_cover V hV hsub hmono.directed_le
  have h1 : ∀ p ∈ S, Rch S δ (n + 1) p₀ p := fun p hp => by
    obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (hn hp)
    exact hq.2.step hp hpq.le
  exact ⟨n + 1 + (n + 1), fun p hp q hq => (h1 p hp).symm.trans (h1 q hq)⟩

end Chain

/-! ### The band -/

variable {d : ℕ}

theorem gau_pos (σ : Sh) {x : Space d} (hx : x ≠ 0) : 0 < gau σ x := by
  cases σ
  · exact norm_pos_iff.2 hx
  · exact norm_pos_iff.2 fun h => hx (by ext i; exact congrFun h i)

theorem isPreconnected_cband (hd : 2 ≤ d) (σ : Sh) {b₁ b₂ : ℝ} (h1 : 0 < b₁) : IsPreconnected (cband σ (0 : Space d) 1 b₁ b₂) := by
  have hr : 1 < Module.rank ℝ (Space d) := by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; exact_mod_cast hd
  have hS : IsPreconnected (Icc b₁ b₂ ×ˢ Metric.sphere (0 : Space d) 1) := isPreconnected_Icc.prod (isPreconnected_sphere hr 0 1)
  have hne : ∀ x ∈ Metric.sphere (0 : Space d) 1, x ≠ 0 := fun x hx h => by rw [mem_sphere_zero_iff_norm, h, norm_zero] at hx; exact zero_ne_one hx
  have hg : Continuous fun x : Space d => gau σ x := by simpa using (B8.lipschitz_gau σ (0 : Space d)).continuous
  have hc : ContinuousOn (fun q : ℝ × Space d => (q.1 / gau σ q.2) • q.2) (Icc b₁ b₂ ×ˢ Metric.sphere (0 : Space d) 1) :=
    (continuousOn_fst.div (hg.comp continuous_snd).continuousOn fun q hq => (gau_pos σ (hne _ hq.2)).ne').smul continuousOn_snd
  convert hS.image _ hc using 1
  ext x
  simp only [cband, mem_ofPred_eq, one_mul, sub_zero, mem_image, mem_prod, Prod.exists]
  constructor
  · intro hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      have : gau σ (0 : Space d) = 0 := by simpa using gau_smul σ le_rfl (0 : Space d)
      rw [this] at hx; linarith [hx.1]
    have hn := norm_pos_iff.2 hx0
    have hgx := gau_pos σ hx0
    refine ⟨gau σ x, ‖x‖⁻¹ • x, ⟨hx, by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩, ?_⟩
    rw [gau_smul σ (inv_pos.2 hn).le, smul_smul]
    rw [show gau σ x / (‖x‖⁻¹ * gau σ x) * ‖x‖⁻¹ = 1 by field_simp, one_smul]
  · rintro ⟨s, y, ⟨hs, hy⟩, rfl⟩
    have hgy := gau_pos σ (hne y hy)
    rw [gau_smul σ (div_nonneg (h1.le.trans hs.1) hgy.le), div_mul_cancel₀ _ hgy.ne']
    exact hs

theorem isCompact_cband (σ : Sh) {b₁ b₂ : ℝ} (h1 : 0 < b₁) (h2 : b₁ ≤ b₂) : IsCompact (cband σ (0 : Space d) 1 b₁ b₂) := by
  cases σ
  · refine (isCompact_closedBall (0 : Space d) b₂).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le continuous_const (B8.lipschitz_gau .round 0).continuous).inter (isClosed_le (B8.lipschitz_gau .round 0).continuous continuous_const)
    · have h3 := hx.2
      rw [sub_zero, one_mul] at h3
      exact mem_closedBall_zero_iff.2 h3
  · rw [cband_cubic 0 (by linarith) (by linarith)]
    exact Nrm.isCompact_cshl 0 1 b₁ b₂

theorem ball_subset_cband (σ : Sh) {a₁ b₁ b₂ a₂ ρ : ℝ} (h1 : ρ ≤ b₁ - a₁) (h2 : ρ ≤ a₂ - b₂) {x : Space d} (hx : x ∈ cband σ 0 1 b₁ b₂) : Metric.closedBall x ρ ⊆ cband σ 0 1 a₁ a₂ := fun y hy => by
  have h3 := (B8.lipschitz_gau σ (0 : Space d)).dist_le_mul y x
  rw [NNReal.coe_one, one_mul, Real.dist_eq] at h3
  have h4 := abs_le.1 (h3.trans hy)
  have h5 := hx.1
  have h6 := hx.2
  constructor <;> linarith [h4.1, h4.2]

theorem cband_subset (σ : Sh) {a₁ b₁ b₂ a₂ : ℝ} (h1 : a₁ ≤ b₁) (h2 : b₂ ≤ a₂) : cband σ (0 : Space d) 1 b₁ b₂ ⊆ cband σ 0 1 a₁ a₂ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

theorem cband_subset_oband (σ : Sh) {a₁ b₁ b₂ a₂ : ℝ} (h1 : a₁ < b₁) (h2 : b₂ < a₂) : cband σ (0 : Space d) 1 b₁ b₂ ⊆ oband σ 0 1 a₁ a₂ := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

end ChargeContinuity.B9
