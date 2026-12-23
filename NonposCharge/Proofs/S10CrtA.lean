import NonposCharge.Proofs.S10CanG
import NonposCharge.Proofs.S11FinA

/-!
# Proposition 10.5 (`prop:canonsystem`), part `PartCert`: tools

`lab_up`: the upper bounds of `EpiLim` for the rescaled metrics at a label, along subsequences.
`exists_diag_seq`: a diagonal sequence. `recover`: points `X_k → x` with `limsup g_l[η_k](X_k) ≤ g_l[η](x)` for all `l` at the same time.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology TopologicalSpace
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox)
open scoped NNReal ENNReal

namespace NonposCharge.Proofs.S10Crt
open S10Can S10Loc

variable {d : ℕ}

/-- `EpiLim.up` for `s_k⁻¹ D_k(z + r ·, z + r ·)`, `s_k → s₀`, along a subsequence. -/
theorem lab_up {D : ℕ → ExtMetric (Space d)} {D₀ : ExtMetric (Space d)} (hD : EpiLim D D₀) {s : ℕ → PosReal} {s₀ : PosReal}
    (hs : Tendsto (fun k => (s k : ℝ)) atTop (𝓝 (s₀ : ℝ))) (r : PosReal) (z : Space d) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {V : Set (Space d)} (hV : IsCompact V) (hVc : IsConnected V) {x y : ℕ → Space d} {x₀ y₀ : Space d} {c : ℕ → ℝ≥0∞} {c₀ : ℝ≥0∞}
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀)) (hc : Tendsto c atTop (𝓝 c₀))
    (h : ∃ᶠ k in atTop, intDist (affMet (s (φ k))⁻¹ r z (D (φ k))) V (x k) (y k) ≤ c k) :
    intDist (affMet s₀⁻¹ r z D₀) V x₀ y₀ ≤ c₀ := by
  have hinv : ∀ t : PosReal, ENNReal.ofReal (t : ℝ) * ENNReal.ofReal ((t⁻¹ : PosReal) : ℝ) = 1 := fun t => by
    rw [← ENNReal.ofReal_mul t.2.le, Positive.coe_inv, mul_inv_cancel₀ t.2.ne', ENNReal.ofReal_one]
  have hcont := continuous_affE r z
  have hc' : Tendsto (fun k => ENNReal.ofReal (s (φ k) : ℝ) * c k) atTop (𝓝 (ENNReal.ofReal (s₀ : ℝ) * c₀)) :=
    ENNReal.Tendsto.mul (ENNReal.tendsto_ofReal (hs.comp hφ.tendsto_atTop)) (Or.inl (ENNReal.ofReal_pos.2 s₀.2).ne') hc (Or.inr ENNReal.ofReal_ne_top)
  have key := (hD.comp hφ).up (affE r z '' V) (hV.image hcont) (hVc.image _ hcont.continuousOn) _ _ _ _ _ _
    ((hcont.tendsto x₀).comp hx) ((hcont.tendsto y₀).comp hy) hc' (h.mono fun k hk => by
      rw [affMet_intDist] at hk
      have h1 := mul_le_mul' (le_refl (ENNReal.ofReal (s (φ k) : ℝ))) hk
      rwa [← mul_assoc, hinv, one_mul] at h1)
  rw [affMet_intDist]
  refine (mul_le_mul' le_rfl key).trans ?_
  rw [← mul_assoc, mul_comm (ENNReal.ofReal _) (ENNReal.ofReal (s₀ : ℝ)), hinv, one_mul]

/-- A diagonal sequence for conditions which become stronger with `m`. -/
theorem exists_diag_seq {X : Type*} [Nonempty X] {Q : ℕ → ℕ → X → Prop} (hQ : ∀ m m' k y, m ≤ m' → Q m' k y → Q m k y)
    (h : ∀ m, ∀ᶠ k in atTop, ∃ y, Q m k y) : ∃ y : ℕ → X, ∀ m, ∀ᶠ k in atTop, Q m k (y k) := by
  classical
  have h1 : ∀ k, ∃ y, ∀ m ≤ k, (∃ y', Q m k y') → Q m k y := fun k => by
    by_cases h2 : ∃ m ≤ k, ∃ y', Q m k y'
    · obtain ⟨m, hm, hy⟩ := h2
      obtain ⟨y, hy⟩ := Nat.findGreatest_spec (P := fun m => ∃ y', Q m k y') hm hy
      exact ⟨y, fun m' hm' h3 => hQ _ _ _ _ (Nat.le_findGreatest hm' h3) hy⟩
    · exact ⟨Classical.arbitrary X, fun m hm h3 => absurd ⟨m, hm, h3⟩ h2⟩
  choose y hy using h1
  refine ⟨y, fun m => ?_⟩
  filter_upwards [h m, eventually_ge_atTop m] with k h2 h3
  exact hy k m h3 h2

/-! ### The functions `g_ℓ` -/

theorem gFun_level_le (ξ q : ℝ) (η : ℕ → Space d → ℝ) (n : ℕ∞) (l : ℕ) (x : Space d) : gFun ξ q η n l x ≤ gFun ξ q η ⊤ l x := by
  refine ENNReal.tsum_le_tsum fun i => ?_
  by_cases h : l ≤ i ∧ (i : ℕ∞) ≤ n
  · rw [ite_eq_left h, ite_eq_left ⟨h.1, le_top⟩]
  · rw [ite_eq_right h]; exact zero_le

/-- The sum of the terms of `g_0` below the level `l`. -/
def lowSum (ξ q : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) (x : Space d) : ℝ :=
  ∑ i ∈ Finset.range l, (2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * Real.exp (ξ * η i x)

theorem gFun_split (ξ q : ℝ) (η : ℕ → Space d → ℝ) (l : ℕ) (x : Space d) :
    gFun ξ q η ⊤ 0 x = ENNReal.ofReal (lowSum ξ q η l x) + gFun ξ q η ⊤ l x := by
  classical
  set A : ℕ → ℝ≥0∞ := fun i => ENNReal.ofReal ((2 : ℝ) ^ ((-(ξ * q) + 1 / 20) * (i : ℝ)) * Real.exp (ξ * η i x)) with hA
  have h1 : ENNReal.ofReal (lowSum ξ q η l x) = ∑' i : ℕ, if i < l then A i else 0 := by
    rw [lowSum, ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity, tsum_eq_sum (s := Finset.range l) fun i hi => ite_eq_right fun h => hi (Finset.mem_range.2 h)]
    exact Finset.sum_congr rfl fun i hi => (ite_eq_left (Finset.mem_range.1 hi)).symm
  rw [h1, gFun, gFun, ← ENNReal.tsum_add]
  refine tsum_congr fun i => ?_
  rw [ite_eq_left ⟨Nat.zero_le _, le_top⟩]
  by_cases h : i < l
  · rw [ite_eq_left h, ite_eq_right fun h' => absurd h'.1 (not_le.2 h), add_zero]
  · rw [ite_eq_right h, ite_eq_left ⟨not_lt.1 h, le_top⟩, zero_add]

variable {f : ℕ → ℕ → C(Space d, ℝ)} {f₀ : ℕ → C(Space d, ℝ)}

theorem tendsto_lowSum (hf : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (f₀ i))) (ξ q : ℝ) (b l : ℕ) {X : ℕ → Space d} {x : Space d} (hX : Tendsto X atTop (𝓝 x)) :
    Tendsto (fun k => lowSum ξ q (labelEta (fun i => (f k i : Space d → ℝ)) 0 b) l (X k)) atTop (𝓝 (lowSum ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) l x)) :=
  tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ((Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul (tendsto_labelEta hf b i hX)))

/-- Recovery points for all functions `g_l` at the same time. -/
theorem recover (hf : ∀ i, Tendsto (fun k => f k i) atTop (𝓝 (f₀ i))) {ξ q : ℝ} {b : ℕ}
    (hg : GRec ξ q (fun k => labelEta (fun i => (f k i : Space d → ℝ)) 0 b) (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b)) (x : Space d) :
    ∃ (X : ℕ → Space d) (u : ℕ → ℕ → ℝ≥0∞), Tendsto X atTop (𝓝 x) ∧ ∀ l, Tendsto (u l) atTop (𝓝 (gFun ξ q (labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b) ⊤ l x)) ∧
      ∀ k (n : ℕ∞), gFun ξ q (labelEta (fun i => (f k i : Space d → ℝ)) 0 b) n l (X k) ≤ u l k := by
  set η : ℕ → ℕ → Space d → ℝ := fun k => labelEta (fun i => (f k i : Space d → ℝ)) 0 b with hη
  set η₀ : ℕ → Space d → ℝ := labelEta (fun i => (f₀ i : Space d → ℝ)) 0 b with hη₀
  rcases eq_or_ne (gFun ξ q η₀ ⊤ 0 x) ∞ with h0 | h0
  · refine ⟨fun _ => x, fun _ _ => ∞, tendsto_const_nhds, fun l => ⟨?_, fun _ _ => le_top⟩⟩
    have h1 := gFun_split ξ q η₀ l x
    rw [h0] at h1
    rw [(ENNReal.add_eq_top.1 h1.symm).resolve_left ENNReal.ofReal_ne_top]
    exact tendsto_const_nhds
  have hpos : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) := fun m => by positivity
  obtain ⟨X, hX⟩ := exists_diag_seq (X := Space d)
    (Q := fun m k y => y ∈ cbox x (1 / ((m : ℝ) + 1)) ∧ gFun ξ q (η k) ⊤ 0 y < gFun ξ q η₀ ⊤ 0 x + ENNReal.ofReal (1 / ((m : ℝ) + 1)))
    (fun m m' k y hm h => by
      have h1 : 1 / ((m' : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)
      exact ⟨fun i => (h.1 i).trans h1, h.2.trans_le (add_le_add le_rfl (ENNReal.ofReal_le_ofReal h1))⟩)
    fun m => (hg x _ (ENNReal.lt_add_right h0 (ENNReal.ofReal_pos.2 (hpos m)).ne') _ (hpos m)).mono fun k ⟨y, h1, h2⟩ => ⟨y, h1, h2⟩
  have hlim : Tendsto X atTop (𝓝 x) := by
    have h1 : ∀ i, Tendsto (fun k => X k i) atTop (𝓝 (x i)) := fun i => Metric.tendsto_nhds.2 fun ε hε => by
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      filter_upwards [hX m] with k hk
      rw [Real.dist_eq]
      exact (hk.1 i).trans_lt hm
    exact ((PiLp.continuous_toLp 2 _).tendsto (WithLp.ofLp x)).comp (tendsto_pi_nhds.2 h1)
  have h2 : ∀ c, gFun ξ q η₀ ⊤ 0 x < c → ∀ᶠ k in atTop, gFun ξ q (η k) ⊤ 0 (X k) < c := fun c hc => by
    have h3 : Tendsto (fun m : ℕ => gFun ξ q η₀ ⊤ 0 x + ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 (gFun ξ q η₀ ⊤ 0 x)) := by
      have := tendsto_const_nhds (x := gFun ξ q η₀ ⊤ 0 x) |>.add (ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat)
      rwa [ENNReal.ofReal_zero, add_zero] at this
    obtain ⟨m, hm⟩ := (h3.eventually (gt_mem_nhds hc)).exists
    exact (hX m).mono fun k hk => hk.2.trans hm
  refine ⟨X, fun l k => max (gFun ξ q (η k) ⊤ l (X k)) (gFun ξ q η₀ ⊤ l x), hlim, fun l => ⟨?_, fun k n => (gFun_level_le _ _ _ _ _ _).trans (le_max_left _ _)⟩⟩
  refine tendsto_order.2 ⟨fun c hc => Eventually.of_forall fun k => hc.trans_le (le_max_right _ _), fun c hc => ?_⟩
  have h4 : gFun ξ q η₀ ⊤ 0 x < ENNReal.ofReal (lowSum ξ q η₀ l x) + c := by
    rw [gFun_split ξ q η₀ l x]
    exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).2 hc
  obtain ⟨e, he1, he2⟩ := exists_between h4
  have h5 : Tendsto (fun k => ENNReal.ofReal (lowSum ξ q (η k) l (X k)) + c) atTop (𝓝 (ENNReal.ofReal (lowSum ξ q η₀ l x) + c)) :=
    (ENNReal.tendsto_ofReal (tendsto_lowSum hf ξ q b l hlim)).add tendsto_const_nhds
  filter_upwards [h2 e he1, h5.eventually (lt_mem_nhds he2)] with k h6 h7
  refine max_lt ?_ hc
  have h8 := h6.trans h7
  rw [gFun_split ξ q (η k) l (X k)] at h8
  exact (ENNReal.add_lt_add_iff_left ENNReal.ofReal_ne_top).1 h8

end NonposCharge.Proofs.S10Crt
