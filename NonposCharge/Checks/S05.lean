import NonposCharge.Defs.S05
import HigherDimLQGMetric.DGZ.Functionals

/-!
# Checks of the definitions for Section 5

Small proved statements which show that the notions of `Defs/S05.lean` are neither empty nor trivial. Nothing here is a result of the text. For proofs of Section 5 the lemmas
`MeshPoints.depth_le_iff`, `Setup.le_rho_mul` and `le_supOn` can be used.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Function
open PositiveQMetric HigherDimLQGMetric
open HigherDimLFPP.DGZ (cbox obox latPt)
open HigherDimLQGMetric.DGZ
open HigherDimLFPP.Perc (Zd LAdj WithinInf IsClosedCluster)
open HigherDimLFPP (e₁)
open scoped NNReal ENNReal

namespace NonposCharge

variable {d : ℕ}

/-- `supOn f A` is an upper bound of a continuous function on a bounded set. -/
theorem le_supOn {f : Space d → ℝ} (hf : Continuous f) {A : Set (Space d)} (hA : Bornology.IsBounded A) {x : Space d}
    (hx : x ∈ A) : f x ≤ supOn f A :=
  le_csSup ((hA.isCompact_closure.bddAbove_image hf.continuousOn).mono (image_mono subset_closure)) (mem_image_of_mem f hx)

theorem supOn_const (c : ℝ) {A : Set (Space d)} (hA : A.Nonempty) : supOn (fun _ => c) A = c := by
  rw [supOn, hA.image_const, csSup_singleton]

/-! ### Profiles and geometry -/

section Profile

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The constant of an upper profile is at least one. -/
theorem IsUpperProfile.one_le {S : Setup K P} {ξ : ℝ} {Θ : Set ℝ≥0} {K₀ : ℝ} {B : ℝ≥0 → ℝ} (h : IsUpperProfile S ξ Θ K₀ B) :
    1 ≤ K₀ := by
  have h0 : (0 : ℝ≥0) ∈ Θ := by
    rcases h.index with h | h <;> rw [h]
    · exact ⟨0, Nat.cast_zero⟩
    · exact mem_univ _
  have h1 := h.sub_le 0 h0 0 (by simp)
  have h2 := h.pos 0 h0
  rw [Nat.cast_zero, tsub_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h1
  exact le_of_mul_le_mul_right (by linarith) h2

theorem Setup.one_le_rho (S : Setup K P) (ξ : ℝ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) : 1 ≤ S.rho ξ B t := le_max_left _ _

/-- `𝔅_{t-k} ≤ ρ_t a_{t-k}` for integers `0 ≤ k ≤ t`. -/
theorem Setup.le_rho_mul (S : Setup K P) {ξ : ℝ} (hξ : 0 < ξ) (B : ℝ≥0 → ℝ) (t : ℝ≥0) {k : ℕ} (hk : (k : ℝ≥0) ≤ t) :
    B (t - k) ≤ S.rho ξ B t * S.a ξ (t - k) := by
  rw [← div_le_iff₀ (S.a_pos hξ _)]
  exact (Finset.le_sup' (fun k : ℕ => B (t - k) / S.a ξ (t - k))
    (Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor hk)))).trans (le_max_right _ _)

end Profile

/-- The geometry with `𝖪 = C_1`, `Ω = C°_2`, `ϱ = 1/2`. -/
def Geometry.cube (d : ℕ) : Geometry d where
  core := cbox 0 1
  dom := obox 0 2
  rad := 1 / 2
  isOpen_dom := HigherDimLFPP.DGZ.isOpen_obox 0 2
  isBounded_dom := isBounded_obox 0 2
  isConnected_dom := by
    refine ⟨⟨0, HigherDimLFPP.DGZ.mem_obox_self 0 two_pos⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab i
    have h1 := hx i; have h2 := hy i
    simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [abs_lt] at h1 h2 ⊢
    constructor <;> rcases ha.eq_or_lt with rfl | ha' <;> nlinarith
  core_eq := ⟨{((0 : Space d), (1 : ℝ))}, by simp, by simp⟩
  isConnected_core := by
    refine ⟨⟨0, fun i => by simp⟩, Convex.isPreconnected ?_⟩
    intro x hx y hy a b ha hb hab i
    have h1 := hx i; have h2 := hy i
    simp only [PiLp.zero_apply, sub_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    rw [abs_le] at h1 h2 ⊢
    constructor <;> nlinarith
  core_subset := fun x hx i => (hx i).trans_lt one_lt_two
  rad_pos := by norm_num
  rad_lt_one := by norm_num
  dist_core := fun x hx y hy => by
    have : ¬ ∀ i, |y i - (0 : Space d) i| < 2 := hy
    push Not at this
    obtain ⟨i, hi⟩ := this
    refine ⟨i, ?_⟩
    have h1 := hx i
    have h2 := abs_sub_abs_le_abs_sub (y i) (x i)
    rw [PiLp.zero_apply, sub_zero] at h1 hi
    rw [abs_sub_comm (x i)]
    linarith

/-- A geometry has `𝖪 ⊂ Ω ⊂ Ω⁺`. -/
theorem Geometry.dom_subset_domPlus (G : Geometry d) : G.dom ⊆ G.domPlus := fun x hx =>
  ⟨x, hx, fun i => by simp⟩

/-! ### Labels -/

namespace LabelData

/-- If all costs vanish, then all vertices are good and nice, and all events `𝓡_k` occur. -/
theorem of_zero (L : LabelData d) (h1 : ∀ k n n', L.level k n n' = 0) (h2 : ∀ k n, L.inter k n = 0) (k : ℕ) :
    L.good k = univ ∧ L.nice k = univ ∧ L.eventR k := by
  have hg : ∀ k, L.good k = univ := fun k => eq_univ_of_forall fun n _ n' _ => by rw [h1]; exact zero_le
  have hn : L.nice k = univ := eq_univ_of_forall fun n =>
    ⟨by rw [hg]; exact mem_univ _, fun _ => ⟨fun _ => by rw [h2]; exact zero_le, fun n' _ => by rw [hg]; exact mem_univ _⟩⟩
  have hc : ∀ C : Set (Zd d), ¬ IsClosedCluster univ C := fun C hC => by
    obtain ⟨x, hx⟩ := hC.1
    exact hC.2.1 hx (mem_univ x)
  exact ⟨hg k, hn, fun C hC => (hc C (hg k ▸ hC)).elim, fun C hC => (hc C (hn ▸ hC)).elim⟩

/-- If all costs are infinite and the thresholds are finite, then the good vertices are those outside `Ω`. -/
theorem good_of_top (hd : 0 < d) (L : LabelData d) (h1 : ∀ k n n', L.level k n n' = ∞) (h2 : ∀ k, L.thr k ≠ ∞) (k : ℕ) :
    L.good k = {n | vtx k n ∉ L.dom} := by
  ext n
  refine ⟨fun h hn => ?_, fun h hn => (h hn).elim⟩
  have hadj : LAdj n (n + Pi.single ⟨0, hd⟩ 1) := by
    unfold LAdj
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  have := h hn _ hadj
  rw [h1] at this
  exact h2 k (top_le_iff.1 this)

/-- A good vertex is joined to itself by a route. -/
theorem isRoute_singleton (L : LabelData d) {k : ℕ} {n : Zd d} (hn : n ∈ L.good k) :
    L.IsRoute k 1 (cbox (vtx k n) (rOne d * (2 : ℝ) ^ (-(k : ℝ)))) n n [n] :=
  ⟨List.isChain_singleton n, rfl, rfl, by simp, fun z hz => by
    obtain rfl : z = n := by simpa using hz
    exact ⟨hn, Subset.rfl⟩⟩

end LabelData

/-! ### The good depth -/

namespace MeshPoints

variable [NeZero d] {K : NoiseKernel d} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {S : Setup K P} {ξ : ℝ}

/-- `M_t ≤ m` if and only if `𝓡_k ∩ 𝓢_k ∩ 𝓞_k` occurs for all integers `m ≤ k ≤ t`, for integers `m₀ ≤ m ≤ t`. -/
theorem depth_le_iff (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (ω : Ω) {m : ℕ} (h0 : D.m₀ ≤ m) (hm : (m : ℝ≥0) ≤ t) :
    X.depth D t ω ≤ m ↔ ∀ k : ℕ, m ≤ k → (k : ℝ≥0) ≤ t → X.GoodLevel D t k ω := by
  constructor
  · intro h
    by_contra hcon
    have hlt : ((m + 1 : ℕ) : ℕ∞) ≤ X.depth D t ω := by
      refine le_iInf₂ fun m' hm' => ?_
      by_contra hc
      have h2 : m' ≤ m := by
        have : (m' : ℕ∞) < ((m + 1 : ℕ) : ℕ∞) := not_le.1 hc
        exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
      exact hcon fun k hk hkt => hm'.2.2 k (h2.trans hk) hkt
    have h3 : ((m + 1 : ℕ) : ℕ∞) ≤ m := hlt.trans h
    exact absurd (by exact_mod_cast h3 : m + 1 ≤ m) (Nat.not_succ_le_self m)
  · exact fun h => iInf₂_le m ⟨h0, hm, h⟩

/-- `M_t = ∞` if there is no integer in `[m₀,t]`. -/
theorem depth_eq_top (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (ω : Ω) (h : t < D.m₀) : X.depth D t ω = ⊤ := by
  refine top_le_iff.1 (le_iInf₂ fun m hm => ?_)
  exact absurd (hm.2.1.trans_lt h) (not_lt.2 (Nat.cast_le.2 hm.1))

/-- If `M_t < ∞`, then `m₀ ≤ M_t ≤ t`. -/
theorem depth_mem (X : MeshPoints S ξ) (D : DepthParam d) (t : ℝ≥0) (ω : Ω) (h : X.depth D t ω < ⊤) :
    ∃ m : ℕ, X.depth D t ω = m ∧ D.m₀ ≤ m ∧ (m : ℝ≥0) ≤ t := by
  classical
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 h.ne
  set A : Set ℕ := {m : ℕ | D.m₀ ≤ m ∧ (m : ℝ≥0) ≤ t ∧ ∀ k : ℕ, m ≤ k → (k : ℝ≥0) ≤ t → X.GoodLevel D t k ω} with hA
  have hne : ∃ m, m ∈ A := by
    by_contra hcon
    push Not at hcon
    exact h.ne (top_le_iff.1 (le_iInf₂ fun m' hm' => (hcon m' hm').elim))
  have h1 : X.depth D t ω = Nat.find hne :=
    le_antisymm (iInf₂_le _ (Nat.find_spec hne)) (le_iInf₂ fun m' hm' => Nat.cast_le.2 (Nat.find_min' hne hm'))
  exact ⟨_, h1, (Nat.find_spec hne).1, (Nat.find_spec hne).2.1⟩

end MeshPoints

/-! ### Sections -/

/-- `x(τ) = τ e₁` is a section of the segment `s ↦ 4 s e₁` over `[1,2]` for `φ(x) = x₁` and `ϱ = 1/2`. -/
theorem isSection_segment (hd : 0 < d) :
    IsSection (fun x : Space d => x ⟨0, hd⟩) (fun s => (4 * s) • e₁ d) (1 / 2) 1 2 (fun τ => τ • e₁ d) := by
  have he : ∀ s : ℝ, (s • e₁ d) ⟨0, hd⟩ = s := fun s => by simp [e₁]
  have hmem : ∀ τ : ℝ, 0 ≤ τ → τ ≤ 4 → τ • e₁ d ∈ (fun s : ℝ => (4 * s) • e₁ d) '' Icc 0 1 := fun τ h0 h4 =>
    ⟨τ / 4, ⟨by linarith, by linarith⟩, by simp only; congr 1; ring⟩
  refine ⟨fun u v r h => h _, one_le_two, fun τ hτ => ⟨τ • e₁ d, hmem τ ?_ ?_, he τ⟩, ?_, fun τ hτ => hmem τ ?_ ?_,
    fun τ _ => he τ⟩
  · linarith [hτ.1]
  · linarith [hτ.2]
  · exact (continuous_subtype_val.smul continuous_const).measurable
  · linarith [hτ.1]
  · linarith [hτ.2]

end NonposCharge
