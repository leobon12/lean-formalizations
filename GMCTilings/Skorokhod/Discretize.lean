import GMCTilings.Skorokhod.Metric

/-!
# Discretization: separability and the Borel σ-algebra of the `J1` topology

`disc m x` is the step path with the values of `x` on the grid of mesh `1/(m+1)`. It is a continuous function of countably many coordinates of `x`,
and `disc m x → x` in `J1` (`tendsto_disc`; compare Billingsley, *Convergence of Probability Measures*, 2nd ed., proof of Theorem 12.5). Consequences:

* `D([0,∞), ℝ^d)` is separable, hence second countable;
* `measurable_of_forall_eval`: a map into `D` is measurable as soon as its coordinates are;
* `measurableSpace_eq_iSup_comap_eval`: the Borel σ-algebra of `J1` is the cylinder σ-algebra.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

open BouRabeeGwynne ParameterizedWalk

variable {d : ℕ}

namespace CadlagPath

/-- The step path with values `v_j` on `[j t₀, (j+1) t₀)`. -/
noncomputable def ofSeq {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (v : ℕ → Euc d) : CadlagPath d := ⟨stepFun t₀ v, isCadlag_stepFun ht₀ v⟩

/-- The mesh of the `m`-th grid. -/
noncomputable def mesh (m : ℕ) : ℝ≥0 := 1 / ((m : ℝ≥0) + 1)

lemma mesh_pos (m : ℕ) : 0 < mesh m := by
  unfold mesh
  positivity

lemma tendsto_mesh : Tendsto (fun m => (mesh m : ℝ)) atTop (𝓝 0) := by
  have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  refine this.congr fun m => ?_
  simp [mesh]

/-- The discretization of `x` on the `m`-th grid. -/
noncomputable def disc (m : ℕ) (x : CadlagPath d) : CadlagPath d :=
  ofSeq (mesh_pos m) fun j => x ((j : ℝ≥0) * mesh m)

lemma disc_apply (m : ℕ) (x : CadlagPath d) (t : ℝ≥0) :
    disc m x t = x ((⌊t / mesh m⌋₊ : ℝ≥0) * mesh m) := rfl

/-- The rounding identity behind `tendsto_disc`: `⌈f/t₀⌉ t₀ ≤ s` if and only if `f ≤ ⌊s/t₀⌋ t₀`. -/
lemma ceil_mul_le_iff {t₀ : ℝ≥0} (ht₀ : 0 < t₀) (f s : ℝ≥0) :
    (⌈f / t₀⌉₊ : ℝ≥0) * t₀ ≤ s ↔ f ≤ (⌊s / t₀⌋₊ : ℝ≥0) * t₀ := by
  rw [← le_div_iff₀ ht₀, ← div_le_iff₀ ht₀, ← Nat.le_floor_iff (zero_le : (0 : ℝ≥0) ≤ s / t₀), Nat.ceil_le]

/-- The choice of the parameters of `levelDist_le_of_close`. -/
lemma exists_eta (k : ℕ) (C ξ : ℝ) (hξ : 0 < ξ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ ξ ∧ Real.exp η * ((k : ℝ) + 1) ≤ (k : ℝ) + 2 ∧ Real.exp η * ((k : ℝ) + 2) ≤ (k : ℝ) + 3 ∧
      (Real.exp η - 1) * ((k : ℝ) + 2) * C ≤ ξ := by
  have h1 : Tendsto (fun η : ℝ => Real.exp η * ((k : ℝ) + 1)) (𝓝 0) (𝓝 ((k : ℝ) + 1)) := by
    have : Continuous fun η : ℝ => Real.exp η * ((k : ℝ) + 1) := by fun_prop
    simpa using this.tendsto 0
  have h2 : Tendsto (fun η : ℝ => Real.exp η * ((k : ℝ) + 2)) (𝓝 0) (𝓝 ((k : ℝ) + 2)) := by
    have : Continuous fun η : ℝ => Real.exp η * ((k : ℝ) + 2) := by fun_prop
    simpa using this.tendsto 0
  have h3 : Tendsto (fun η : ℝ => (Real.exp η - 1) * ((k : ℝ) + 2) * C) (𝓝 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => (Real.exp η - 1) * ((k : ℝ) + 2) * C := by fun_prop
    simpa using this.tendsto 0
  have hev := ((h1.eventually (gt_mem_nhds (by linarith : (k : ℝ) + 1 < (k : ℝ) + 2))).and
    ((h2.eventually (gt_mem_nhds (by linarith : (k : ℝ) + 2 < (k : ℝ) + 3))).and
    ((h3.eventually (gt_mem_nhds hξ)).and (gt_mem_nhds hξ)))).filter_mono (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  obtain ⟨η, ⟨h4, h5, h6, h7⟩, hη⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨η, hη, (show η < ξ from h7).le, le_of_lt h4, le_of_lt h5, le_of_lt h6⟩

/-- **The discretizations converge.** `disc m x → x` in the local `J1` metric. -/
theorem tendsto_disc (x : CadlagPath d) : Tendsto (fun m => disc m x) atTop (𝓝 x) := by
  rw [tendsto_iff_levelDist]
  intro k
  rw [ENNReal.tendsto_nhds_zero]
  intro ξ₀ hξ₀
  -- reduce to a real target
  obtain ⟨ξ, hξ, hξξ₀⟩ : ∃ ξ : ℝ, 0 < ξ ∧ ENNReal.ofReal (ξ + ξ) ≤ ξ₀ := by
    rcases eq_or_ne ξ₀ ⊤ with rfl | htop
    · exact ⟨1, one_pos, le_top⟩
    · refine ⟨ξ₀.toReal / 2, half_pos (ENNReal.toReal_pos hξ₀.ne' htop), ?_⟩
      rw [add_halves, ENNReal.ofReal_toReal htop]
  obtain ⟨B, hB0, hB⟩ := exists_bound x ((k : ℝ≥0) + 3)
  -- the parameters
  set ε := min (ξ / 4) 1 with hεdef
  have hε : 0 < ε := lt_min (by positivity) one_pos
  have hε1 : ε ≤ ξ / 4 := min_le_left _ _
  have hε2 : ε ≤ 1 := min_le_right _ _
  obtain ⟨η, hη, hηξ, hη1, hη2, hη3⟩ := exists_eta k (B + 1) ξ hξ
  obtain ⟨F, hF⟩ := exists_partition x ((k : ℝ≥0) + 3) hε
  classical
  obtain ⟨δ, hδ, hmove⟩ := exists_timeChange (F.filter (0 < ·)) (fun f hf => (Finset.mem_filter.1 hf).2) hη
  filter_upwards [tendsto_mesh.eventually (gt_mem_nhds hδ)] with m hm
  have ht₀ := mesh_pos m
  set t₀ := mesh m with ht₀def
  obtain ⟨l, hl, hlF⟩ := hmove (fun f => (⌈f / t₀⌉₊ : ℝ≥0) * t₀) (by
    intro f _
    have h1 : f / t₀ * t₀ = f := div_mul_cancel₀ _ ht₀.ne'
    have h2 : f / t₀ ≤ (⌈f / t₀⌉₊ : ℝ≥0) := Nat.le_ceil _
    have h3 : ((⌈f / t₀⌉₊ : ℝ≥0) : ℝ) < ((f / t₀ : ℝ≥0) : ℝ) + 1 := by
      have := Nat.ceil_lt_add_one (zero_le : (0 : ℝ≥0) ≤ f / t₀)
      exact_mod_cast this
    have h1' : ((f / t₀ : ℝ≥0) : ℝ) * t₀ = f := by exact_mod_cast h1
    have h2' : ((f / t₀ : ℝ≥0) : ℝ) ≤ ((⌈f / t₀⌉₊ : ℝ≥0) : ℝ) := by exact_mod_cast h2
    have ht₀' : (0 : ℝ) < t₀ := by exact_mod_cast ht₀
    have h4 : (((⌈f / t₀⌉₊ : ℝ≥0) * t₀ : ℝ≥0) : ℝ) = ((⌈f / t₀⌉₊ : ℝ≥0) : ℝ) * t₀ := by push_cast; ring
    rw [h4, abs_lt]
    constructor <;> nlinarith)
  have hclose : ∀ t : ℝ≥0, (t : ℝ) ≤ (k : ℝ) + 2 → ∃ u : ℝ≥0, ‖x u‖ ≤ B ∧ dist (x t) (x u) ≤ ε ∧
      dist (x u) (disc m x (l t)) ≤ ε := by
    intro t ht
    set w : ℝ≥0 := (⌊l t / t₀⌋₊ : ℝ≥0) * t₀ with hw
    have hwl : w ≤ l t := by
      rw [hw, ← le_div_iff₀ ht₀]
      exact Nat.floor_le zero_le
    have hltK : (l t : ℝ) ≤ (k : ℝ) + 3 := by
      have h1 := (apply_bounds hl hη.le t).2
      have h2 : Real.exp η * (t : ℝ) ≤ Real.exp η * ((k : ℝ) + 2) := mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      linarith
    have hwK : w ≤ (k : ℝ≥0) + 3 := by
      have : (w : ℝ) ≤ (k : ℝ) + 3 := le_trans (by exact_mod_cast hwl) hltK
      exact_mod_cast this
    have htK : t ≤ (k : ℝ≥0) + 3 := by
      have : (t : ℝ) ≤ (k : ℝ) + 3 := by linarith
      exact_mod_cast this
    refine ⟨w, hB w hwK, (hF t w htK hwK ?_).le, ?_⟩
    · intro f hf
      rcases eq_or_ne f 0 with rfl | hf0
      · simp
      · have hfpos : 0 < f := pos_iff_ne_zero.2 hf0
        rw [hw, ← ceil_mul_le_iff ht₀, ← hlF f (Finset.mem_filter.2 ⟨hf, hfpos⟩)]
        exact l.le_iff_le.symm
    · rw [disc_apply, dist_self]
      exact hε.le
  rw [levelDist_comm]
  refine (levelDist_le_of_close hη.le hε.le hl hη1 hclose).trans (le_trans ?_ hξξ₀)
  refine max_le (ENNReal.ofReal_le_ofReal (by linarith)) (ENNReal.ofReal_le_ofReal ?_)
  have h1 : 0 ≤ (Real.exp η - 1) * ((k : ℝ) + 2) :=
    mul_nonneg (by linarith [Real.one_le_exp hη.le]) (by positivity)
  have h2 : (Real.exp η - 1) * ((k : ℝ) + 2) * (B + ε) ≤ (Real.exp η - 1) * ((k : ℝ) + 2) * (B + 1) :=
    mul_le_mul_of_nonneg_left (by linarith) h1
  linarith

/-! ### Separability -/

/-- The step path is a continuous function of its values, for the product topology. -/
theorem continuous_ofSeq {t₀ : ℝ≥0} (ht₀ : 0 < t₀) : Continuous (ofSeq ht₀ : (ℕ → Euc d) → CadlagPath d) := by
  rw [continuous_iff_continuousAt]
  intro v
  refine tendsto_of_tendsto_luDist ?_
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε2 := ENNReal.half_pos hε.ne'
  obtain ⟨N, hN⟩ := ENNReal.exists_inv_two_pow_lt hε2.ne'
  have hev : ∀ᶠ v' in 𝓝 v, ∀ j ∈ Finset.range (⌊(N : ℝ≥0) / t₀⌋₊ + 1), edist (v' j) (v j) < ε / 2 :=
    (Finset.range _).eventually_all.2 fun j _ =>
      EMetric.tendsto_nhds.1 ((continuous_apply j).tendsto v) _ hε2
  filter_upwards [hev] with v' hv'
  refine (luDist_le_of_forall_le (N := N) (δ := ε / 2) fun t ht => ?_).trans ?_
  · refine (hv' ⌊t / t₀⌋₊ (Finset.mem_range.2 (Nat.lt_succ_of_le ?_))).le
    exact Nat.floor_le_floor (div_le_div_of_nonneg_right ht ht₀.le)
  · calc ε / 2 + 2⁻¹ ^ N ≤ ε / 2 + ε / 2 := add_le_add le_rfl hN.le
      _ = ε := ENNReal.add_halves ε

/-- **`D([0,∞), ℝ^d)` is separable for the local `J1` metric.** -/
instance : TopologicalSpace.SeparableSpace (CadlagPath d) := by
  have hS : TopologicalSpace.IsSeparable (⋃ m : ℕ, range (ofSeq (mesh_pos m) : (ℕ → Euc d) → CadlagPath d)) :=
    TopologicalSpace.isSeparable_iUnion.2 fun m => TopologicalSpace.isSeparable_range (continuous_ofSeq (mesh_pos m))
  refine TopologicalSpace.isSeparable_univ_iff.1 (hS.closure.mono fun x _ => ?_)
  exact mem_closure_of_tendsto (tendsto_disc x)
    (Eventually.of_forall fun m => mem_iUnion.2 ⟨m, mem_range_self _⟩)

instance : SecondCountableTopology (CadlagPath d) := UniformSpace.secondCountable_of_separable _

/-! ### Measurability -/

/-- **The evaluations are Borel for the `J1` topology.** -/
theorem measurable_eval (t : ℝ≥0) : Measurable fun x : CadlagPath d => x t := by
  refine measurable_of_isClosed fun C hC => ?_
  rcases C.eq_empty_or_nonempty with rfl | hne
  · simp
  -- the closed sets at scales `1/(m+1)`, on the time intervals `(t, t + 1/(n+1))`
  have hCm : ∀ m : ℕ, IsClosed {v : Euc d | Metric.infDist v C ≤ 1 / ((m : ℝ) + 1)} := fun m =>
    isClosed_le (Metric.continuous_infDist_pt C) continuous_const
  have hset : (fun x : CadlagPath d => x t) ⁻¹' C = ⋂ m : ℕ, ⋃ n : ℕ,
      {z : CadlagPath d | ∀ s, t < s → s < t + mesh n → z s ∈ {v : Euc d | Metric.infDist v C ≤ 1 / ((m : ℝ) + 1)}} := by
    ext x
    simp only [mem_preimage, mem_iInter, mem_iUnion, mem_ofPred_eq]
    constructor
    · intro hx m
      have hm : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have hR : ∀ᶠ s in 𝓝[>] t, dist (x s) (x t) < 1 / ((m : ℝ) + 1) :=
        (x.cadlag.isRightContinuous t).tendsto.eventually (Metric.ball_mem_nhds _ hm)
      obtain ⟨hi, hhi, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hR
      have hhi' : t < hi := hhi
      have hgap : (0 : ℝ) < (hi : ℝ) - t := by
        have : (t : ℝ) < hi := by exact_mod_cast hhi'
        linarith
      obtain ⟨n, hn⟩ := (tendsto_mesh.eventually (gt_mem_nhds hgap)).exists
      refine ⟨n, fun s hs1 hs2 => ?_⟩
      have hs3 : s < hi := by
        have h1 : (s : ℝ) < t + mesh n := by exact_mod_cast hs2
        have h2 : (s : ℝ) < hi := by linarith
        exact_mod_cast h2
      exact (Metric.infDist_le_dist_of_mem hx).trans (hsub ⟨hs1, hs3⟩ : dist (x s) (x t) < _).le
    · intro hx
      have hzero : Metric.infDist (x t) C = 0 := by
        refine le_antisymm (le_of_forall_pos_le_add fun ξ hξ => ?_) Metric.infDist_nonneg
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt hξ
        obtain ⟨n, hn⟩ := hx m
        have hev : ∀ᶠ s in 𝓝[>] t, Metric.infDist (x s) C ≤ 1 / ((m : ℝ) + 1) := by
          filter_upwards [Ioo_mem_nhdsGT (show t < t + mesh n from lt_add_of_pos_right _ (mesh_pos n))] with s hs
          exact hn s hs.1 hs.2
        have hlim : Tendsto (fun s => Metric.infDist (x s) C) (𝓝[>] t) (𝓝 (Metric.infDist (x t) C)) :=
          (Metric.continuous_infDist_pt C).continuousAt.tendsto.comp (x.cadlag.isRightContinuous t).tendsto
        have := le_of_tendsto hlim hev
        linarith
      exact (hC.mem_iff_infDist_zero hne).2 hzero
  rw [hset]
  exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n =>
    (isClosed_forall_Ioo t (t + mesh n) (hCm m)).measurableSet

/-- **A map into `D([0,∞), ℝ^d)` is measurable as soon as its coordinates are.** -/
theorem measurable_of_forall_eval {α : Type*} [MeasurableSpace α] {g : α → CadlagPath d}
    (h : ∀ t, Measurable fun a => g a t) : Measurable g := by
  refine measurable_of_tendsto_metrizable (f := fun m a => disc m (g a)) (fun m => ?_)
    (tendsto_pi_nhds.2 fun a => tendsto_disc (g a))
  exact (continuous_ofSeq (mesh_pos m)).measurable.comp (measurable_pi_iff.2 fun j => h _)

theorem measurable_iff_eval {α : Type*} [MeasurableSpace α] {g : α → CadlagPath d} :
    Measurable g ↔ ∀ t, Measurable fun a => g a t :=
  ⟨fun h t => (measurable_eval t).comp h, measurable_of_forall_eval⟩

/-- **The Borel σ-algebra of the local `J1` topology is the cylinder σ-algebra.** -/
theorem measurableSpace_eq_iSup_comap_eval :
    (CadlagPath.instMeasurableSpace : MeasurableSpace (CadlagPath d)) =
      ⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : CadlagPath d => x t) inferInstance := by
  refine le_antisymm ?_ (iSup_le fun t => (measurable_eval t).comap_le)
  intro s hs
  have h : @Measurable _ _ (⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : CadlagPath d => x t) inferInstance) _
      (id : CadlagPath d → CadlagPath d) :=
    @measurable_of_forall_eval d _ (⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : CadlagPath d => x t) inferInstance) id
      fun t => (comap_measurable (fun x : CadlagPath d => x t)).mono (le_iSup (fun t : ℝ≥0 =>
        MeasurableSpace.comap (fun x : CadlagPath d => x t) inferInstance) t) le_rfl
  exact h hs

/-- The step path of the walk is a measurable function of the trajectory. -/
theorem measurable_stepPath (t₀ : ℝ≥0) : Measurable (stepPath t₀ : (ℕ → Euc d) → CadlagPath d) :=
  measurable_of_forall_eval fun t => by
    by_cases h : 0 < t₀
    · simpa [stepPath, h, stepFun] using (measurable_pi_apply ⌊t / t₀⌋₊ : Measurable fun v : ℕ → Euc d => v _)
    · simpa [stepPath, h] using (measurable_pi_apply 0 : Measurable fun v : ℕ → Euc d => v 0)

/-- The inclusion of `C([0,∞), ℝ^d)` is measurable. -/
theorem measurable_toCadlag : Measurable (toCadlag : PathSpace d → CadlagPath d) :=
  continuous_toCadlag.measurable

end CadlagPath

end GMCTilings
