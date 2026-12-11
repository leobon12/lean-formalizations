import ConformalDimension.Hull.Shells
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Shell estimates SH5–SH7: lower marks, covering of radii, the thin-band count (blueprint A §A2.4: (2.6); packet PA-1)

* `lowMark D c a b = Low_D(Sh) = inf {D(z, w) : a ≤ |z − c| ≤ b, |w − z| ≥ |z − c|}` for the shell
  `Sh = {a ≤ |· − c| ≤ b}`.
* **SH5 (i)**: `Σ_v(c)` meets every escape path from `c` (`exists_mem_hullSphere_of_escPath`); a set meeting every escape
  path from `c` and containing a point of `Sh` has a point at `D`-distance `≥ Low_D(Sh)` (`exists_lowMark_le_of_meets`);
  hence `diam_D Σ_v(c) ≥ Low_D(Sh)` when `Σ_v(c)` meets `Sh` (`lowMark_le_dDiam_hullSphere`).
* **SH5 (ii)**: covering `Sh` by balls `B̄^E_{εa}(c_i)` gives `Low_D(Sh) ≥ min_i Cross_D(c_i; εa, a/2)`
  (`inf'_cross_le_lowMark`); the centres can be taken `c + a f`, `f` in a finite set depending only on `ε` and `b/a`
  (`exists_scaled_shell_cover`).
* **SH6**: a chain of connected sets going from `c` to `∞` has escape levels covering `(0, ∞)`
  (`Ioi_subset_iUnion_image_escLevel`).
* **SH7 ((2.6))**: the thin-band count `(b₂ − b₁)R ≤ Σ_{k ∈ 𝒦} U_k 1{ℓ_k ≤ Δ}` (`thinBand_count`), with the
  hypothesis on `ℓ` supplied by SH5 (`le_dDiam_hullSphere_of_subset_shell`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Filter Topology MeasureTheory

namespace ConformalDimension.Hull

open HigherDimLQGMetric
open HigherDimLFPP (Rd)

variable {d : ℕ}

/-- `Low_D(Sh) = inf {D(z, w) : a ≤ |z − c| ≤ b, |w − z| ≥ |z − c|}` for the shell `Sh = {a ≤ |· − c| ≤ b}`. -/
def lowMark (D : ContMetric d) (c : Rd d) (a b : ℝ) : ℝ :=
  sInf {r | ∃ z w : Rd d, a ≤ ‖z - c‖ ∧ ‖z - c‖ ≤ b ∧ ‖z - c‖ ≤ ‖w - z‖ ∧ r = D.1 (z, w)}

variable {D : ContMetric d}

theorem lowMark_le {c z w : Rd d} {a b : ℝ} (hza : a ≤ ‖z - c‖) (hzb : ‖z - c‖ ≤ b) (hw : ‖z - c‖ ≤ ‖w - z‖) :
    lowMark D c a b ≤ D.1 (z, w) :=
  csInf_le ⟨0, by rintro _ ⟨z, w, -, -, -, rfl⟩; exact D.nonneg z w⟩ ⟨z, w, hza, hzb, hw, rfl⟩

theorem lowMark_nonneg (c : Rd d) (a b : ℝ) : 0 ≤ lowMark D c a b :=
  Real.sInf_nonneg (by rintro _ ⟨z, w, -, -, -, rfl⟩; exact D.nonneg z w)

/-! ### SH5 (i) -/

/-- **SH5 (i)**: for `v > 0`, `Σ_v(c)` meets every escape path from `c`. -/
theorem exists_mem_hullSphere_of_escPath (hL : D.IsLength) [ProperSpace D.Space] {c : Rd d} {v : ℝ} (hv : 0 < v)
    {γ : C(ℝ, Rd d)} (hγ : γ ∈ escPaths (cocompact (Rd d)) c) : ∃ t, 0 ≤ t ∧ γ t ∈ hullSphere D c v := by
  obtain ⟨R, hR⟩ := (isBounded_hullOpen (D := D) c v).subset_closedBall c
  have hfar := ((tendsto_cocompact_iff_norm c).1 hγ.2).eventually_gt_atTop R
  obtain ⟨T, hTR, hT0⟩ := (hfar.and (eventually_ge_atTop 0)).exists
  have hTH : γ T ∉ hullOpen D c v := fun h => by
    have := hR h
    rw [Metric.mem_closedBall, dist_eq_norm] at this
    linarith
  have h0H : γ 0 ∈ hullOpen D c v := by rw [hγ.1]; exact mem_hullOpen_self hv
  have hC : IsPreconnected (γ '' Icc 0 T) := isPreconnected_Icc.image _ γ.continuous.continuousOn
  obtain ⟨x, ⟨t, ht, rfl⟩, hfr⟩ := inter_frontier_nonempty_of_isPreconnected hC
    ⟨γ 0, mem_image_of_mem _ ⟨le_rfl, hT0⟩, h0H⟩ ⟨γ T, mem_image_of_mem _ ⟨hT0, le_rfl⟩, hTH⟩
  rw [frontier_hullOpen hL c hv] at hfr
  exact ⟨t, ht.1, hfr⟩

/-- **SH5 (i)**, general form: if `K` meets every escape path from `c` and `z` lies in the shell
`{a ≤ |· − c| ≤ b}` (`a > 0`), then some `w ∈ K` has `D(z, w) ≥ Low_D(Sh)` (via the ray from `c` opposite to `z`). -/
theorem exists_lowMark_le_of_meets {c z : Rd d} {a b : ℝ} {K : Set (Rd d)}
    (hK : ∀ γ ∈ escPaths (cocompact (Rd d)) c, ∃ t, 0 ≤ t ∧ γ t ∈ K) (ha : 0 < a)
    (hza : a ≤ ‖z - c‖) (hzb : ‖z - c‖ ≤ b) : ∃ w ∈ K, lowMark D c a b ≤ D.1 (z, w) := by
  have hpos : 0 < ‖z - c‖ := ha.trans_le hza
  let γ : C(ℝ, Rd d) := ⟨fun t => c - t • (z - c), by fun_prop⟩
  have hnorm : ∀ t : ℝ, ‖γ t - c‖ = |t| * ‖z - c‖ := fun t => by
    simp only [γ, ContinuousMap.coe_mk, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs]
  have hγ : γ ∈ escPaths (cocompact (Rd d)) c := by
    refine ⟨by simp [γ], ?_⟩
    rw [tendsto_cocompact_iff_norm c]
    simp only [hnorm]
    exact (tendsto_abs_atTop_atTop.comp tendsto_id).atTop_mul_const hpos
  obtain ⟨t, ht, htK⟩ := hK γ hγ
  refine ⟨γ t, htK, lowMark_le hza hzb ?_⟩
  have : γ t - z = -((1 + t) • (z - c)) := by
    simp only [γ, ContinuousMap.coe_mk]
    rw [add_smul, one_smul]
    abel
  rw [this, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  nlinarith

/-- **SH5 (i)**: a `D`-bounded set meeting every escape path from `c` and the shell has `D`-diameter `≥ Low_D(Sh)`. -/
theorem lowMark_le_dDiam_of_meets {c z : Rd d} {a b : ℝ} {K : Set (Rd d)}
    (hK : ∀ γ ∈ escPaths (cocompact (Rd d)) c, ∃ t, 0 ≤ t ∧ γ t ∈ K) (hKb : Bornology.IsBounded (D.pt '' K))
    (hz : z ∈ K) (ha : 0 < a) (hza : a ≤ ‖z - c‖) (hzb : ‖z - c‖ ≤ b) : lowMark D c a b ≤ dDiam D K := by
  obtain ⟨w, hw, hle⟩ := exists_lowMark_le_of_meets hK ha hza hzb
  exact hle.trans (metric_le_dDiam D hKb hz hw)

/-- **SH5 (i)**: if `Σ_v(c)` (`v > 0`) contains a point of the shell `{a ≤ |· − c| ≤ b}` (`a > 0`), then
`diam_D Σ_v(c) ≥ Low_D(Sh)`. -/
theorem lowMark_le_dDiam_hullSphere (hL : D.IsLength) [ProperSpace D.Space] {c z : Rd d} {a b v : ℝ}
    (hv : 0 < v) (hz : z ∈ hullSphere D c v) (ha : 0 < a) (hza : a ≤ ‖z - c‖) (hzb : ‖z - c‖ ≤ b) :
    lowMark D c a b ≤ dDiam D (hullSphere D c v) :=
  lowMark_le_dDiam_of_meets (fun _ hγ => exists_mem_hullSphere_of_escPath hL hv hγ)
    (isBounded_image_hullSphere c v) hz ha hza hzb

/-- The hypothesis of SH7 on the marks `ℓ` from SH5: if `K` lies in the shell `{a ≤ |· − c| ≤ b}` (`a > 0`) and
`ℓ ≤ Low_D(Sh)`, then `ℓ ≤ diam_D Σ_v(c)` whenever `Σ_v(c)` (`v > 0`) meets `K`. -/
theorem le_dDiam_hullSphere_of_subset_shell (hL : D.IsLength) [ProperSpace D.Space] {c : Rd d}
    {K : Set (Rd d)} {a b ℓ : ℝ} (ha : 0 < a) (hK : ∀ x ∈ K, a ≤ ‖x - c‖ ∧ ‖x - c‖ ≤ b)
    (hℓ : ℓ ≤ lowMark D c a b) {v : ℝ} (hv : 0 < v) (hne : (K ∩ hullSphere D c v).Nonempty) :
    ℓ ≤ dDiam D (hullSphere D c v) := by
  obtain ⟨z, hzK, hzS⟩ := hne
  exact hℓ.trans (lowMark_le_dDiam_hullSphere hL hv hzS ha (hK z hzK).1 (hK z hzK).2)

/-! ### SH5 (ii) -/

/-- **SH5 (ii)**, pointwise: if the shell is covered by the balls `B̄^E_{εa}(c_i)`, `c_i ∈ cs`, with `ε ≤ 1/2`, then every
pair `(z, w)` of the definition of `Low_D(Sh)` has `D(z, w) ≥ min_i Cross_D(c_i; εa, a/2)`. -/
theorem inf'_cross_le_of_cover {c : Rd d} {a b ε : ℝ} (hε : ε ≤ 1 / 2) {cs : Finset (Rd d)}
    (hcs : cs.Nonempty) (hcover : ∀ z, a ≤ ‖z - c‖ → ‖z - c‖ ≤ b → ∃ ci ∈ cs, ‖z - ci‖ ≤ ε * a)
    {z w : Rd d} (hza : a ≤ ‖z - c‖) (hzb : ‖z - c‖ ≤ b) (hw : ‖z - c‖ ≤ ‖w - z‖) :
    cs.inf' hcs (fun ci => cross D ci (ε * a) (a / 2)) ≤ D.1 (z, w) := by
  obtain ⟨ci, hci, hzci⟩ := hcover z hza hzb
  refine (Finset.inf'_le _ hci).trans (cross_le hzci ?_)
  have h1 : ‖w - z‖ ≤ ‖w - ci‖ + ‖z - ci‖ := by
    calc ‖w - z‖ = ‖(w - ci) - (z - ci)‖ := by congr 1; abel
      _ ≤ ‖w - ci‖ + ‖z - ci‖ := norm_sub_le _ _
  rcases le_or_gt a 0 with ha | ha
  · exact (by linarith : a / 2 ≤ 0).trans (norm_nonneg _)
  have hεa : ε * a ≤ a / 2 := by nlinarith
  linarith

/-- **SH5 (ii)**: for `d ≥ 1`, `0 < a ≤ b`, `ε ≤ 1/2` and a cover of the shell by the balls `B̄^E_{εa}(c_i)`:
`min_i Cross_D(c_i; εa, a/2) ≤ Low_D(Sh)`. -/
theorem inf'_cross_le_lowMark (hd : 0 < d) {c : Rd d} {a b ε : ℝ} (ha : 0 < a) (hab : a ≤ b) (hε : ε ≤ 1 / 2)
    {cs : Finset (Rd d)} (hcs : cs.Nonempty)
    (hcover : ∀ z, a ≤ ‖z - c‖ → ‖z - c‖ ≤ b → ∃ ci ∈ cs, ‖z - ci‖ ≤ ε * a) :
    cs.inf' hcs (fun ci => cross D ci (ε * a) (a / 2)) ≤ lowMark D c a b := by
  have := nontrivial_rd hd
  obtain ⟨x, hx⟩ := exists_norm_eq (Rd d) ha.le
  refine le_csInf ⟨_, c + x, c - x, by simp [hx], by simp [hx, hab], ?_, rfl⟩ ?_
  · have : c - x - (c + x) = -(2 : ℝ) • x := by rw [neg_smul, two_smul]; abel
    rw [this, norm_smul]
    simp [hx]
    linarith
  · rintro _ ⟨z, w, hza, hzb, hw, rfl⟩
    exact inf'_cross_le_of_cover hε hcs hcover hza hzb hw

/-- **SH5 (ii)**, the number of balls: for `ε > 0` and `β`, a finite set `F` (depending only on `ε`, `β` and `d`) such that
for every `a > 0` and centre `c` the shell `{a ≤ |· − c| ≤ βa}` is covered by the balls `B̄^E_{εa}(c + a f)`, `f ∈ F`. -/
theorem exists_scaled_shell_cover {ε : ℝ} (hε : 0 < ε) (β : ℝ) :
    ∃ F : Finset (Rd d), ∀ a : ℝ, 0 < a → ∀ c z : Rd d, a ≤ ‖z - c‖ → ‖z - c‖ ≤ β * a →
      ∃ f ∈ F, ‖z - (c + a • f)‖ ≤ ε * a := by
  set K : Set (Rd d) := {x | 1 ≤ ‖x‖ ∧ ‖x‖ ≤ β} with hKdef
  have hK : IsCompact K := by
    refine (isCompact_closedBall (0 : Rd d) β).of_isClosed_subset ?_ fun x hx => ?_
    · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
    · rw [Metric.mem_closedBall, dist_zero_right]; exact hx.2
  obtain ⟨t, -, htf, hcov⟩ := finite_cover_balls_of_compact hK hε
  refine ⟨htf.toFinset, fun a ha c z hza hzb => ?_⟩
  set x := a⁻¹ • (z - c) with hxdef
  have hxn : ‖x‖ = ‖z - c‖ / a := by
    rw [hxdef, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos ha]; ring
  have hxK : x ∈ K := by
    refine ⟨?_, ?_⟩
    · rw [hxn, le_div_iff₀ ha]; linarith
    · rw [hxn, div_le_iff₀ ha]; exact hzb
  obtain ⟨f, hf, hxf⟩ := mem_iUnion₂.1 (hcov hxK)
  refine ⟨f, htf.mem_toFinset.2 hf, ?_⟩
  have hz : z - (c + a • f) = a • (x - f) := by
    rw [hxdef, smul_sub, smul_smul, mul_inv_cancel₀ ha.ne', one_smul]; abel
  rw [hz, norm_smul, Real.norm_eq_abs, abs_of_pos ha, mul_comm]
  rw [Metric.mem_ball, dist_eq_norm] at hxf
  exact mul_le_mul_of_nonneg_right hxf.le ha.le

/-! ### SH6 -/

/-- **SH6**: let `(P k)_{k ∈ ℤ}` be preconnected with `P k ∩ P (k+1) ≠ ∅`, coming arbitrarily close to `c` and going
arbitrarily far. Then the escape levels `τ = e_c` of the `P k` cover `(0, ∞)`. -/
theorem Ioi_subset_iUnion_image_escLevel (hL : D.IsLength) [ProperSpace D.Space] {c : Rd d}
    {P : ℤ → Set (Rd d)} (hP : ∀ k, IsPreconnected (P k)) (hchain : ∀ k, (P k ∩ P (k + 1)).Nonempty)
    (hsmall : ∀ δ > 0, ∃ k, ∀ x ∈ P k, ‖x - c‖ < δ) (hlarge : ∀ R, ∃ k, ∀ x ∈ P k, R < ‖x - c‖) :
    Ioi 0 ⊆ ⋃ k, escLevel D (cocompact (Rd d)) c '' P k := by
  intro v hv
  set τ := escLevel D (cocompact (Rd d)) c with hτ
  have hU : IsPreconnected (⋃ k, P k) :=
    IsPreconnected.iUnion_of_chain hP fun k => by rw [Order.succ_eq_add_one]; exact hchain k
  have hI : IsPreconnected (τ '' ⋃ k, P k) := hU.image _ (continuous_escLevel hL _ c).continuousOn
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (eventually_metric_lt D c hv)
  obtain ⟨k₁, hk₁⟩ := hsmall δ hδ
  obtain ⟨x₁, hx₁, -⟩ := hchain k₁
  have h1 : τ x₁ < v :=
    (escLevel_le_metric D _ c x₁).trans_lt (hball (by rw [dist_eq_norm]; exact hk₁ x₁ hx₁))
  obtain ⟨R, hR⟩ := exists_lt_escLevel_of_norm_ge D c v
  obtain ⟨k₂, hk₂⟩ := hlarge R
  obtain ⟨x₂, hx₂, -⟩ := hchain k₂
  have h2 : v < τ x₂ := hR x₂ (hk₂ x₂ hx₂).le
  have hmem := hI.Icc_subset (mem_image_of_mem τ (mem_iUnion.2 ⟨k₁, hx₁⟩))
    (mem_image_of_mem τ (mem_iUnion.2 ⟨k₂, hx₂⟩)) ⟨h1.le, h2.le⟩
  rwa [image_iUnion] at hmem

/-! ### SH7: the thin-band count (2.6) -/

/-- **SH7 ((2.6))**: let `τ = e_c`, `0 ≤ b₁R`, and `(P k)` (countably many) preconnected sets of `D`-diameter `≤ U k`,
with marks `ℓ k ≤ diam_D Σ_v(c)` whenever `Σ_v(c)` (`v > 0`) meets `P k` (e.g. by SH5:
`le_dDiam_hullSphere_of_subset_shell`). If the `τ(P k)` cover `(b₁R, b₂R)` and `diam_D Σ_v(c) ≤ Δ` for a.e.
`v ∈ (b₁R, b₂R)`, then `(b₂ − b₁)R ≤ Σ_{k ∈ 𝒦} U_k 1{ℓ_k ≤ Δ}`, `𝒦 = {k : Leb(τ(P k) ∩ (b₁R, b₂R)) > 0}`. -/
theorem thinBand_count (hL : D.IsLength) [ProperSpace D.Space] {c : Rd d} {ι : Type*} [Countable ι]
    {P : ι → Set (Rd d)} {U ℓ : ι → ℝ} {b₁ b₂ R Δ : ℝ} (hb₁ : 0 ≤ b₁ * R)
    (hP : ∀ k, IsPreconnected (P k)) (hU : ∀ k, ∀ x ∈ P k, ∀ y ∈ P k, D.1 (x, y) ≤ U k)
    (hℓ : ∀ k v, 0 < v → (P k ∩ hullSphere D c v).Nonempty → ℓ k ≤ dDiam D (hullSphere D c v))
    (hcov : Ioo (b₁ * R) (b₂ * R) ⊆ ⋃ k, escLevel D (cocompact (Rd d)) c '' P k)
    (hΔ : ∀ᵐ v ∂volume, v ∈ Ioo (b₁ * R) (b₂ * R) → dDiam D (hullSphere D c v) ≤ Δ) :
    ENNReal.ofReal ((b₂ - b₁) * R) ≤
      ∑' k, (if 0 < volume (escLevel D (cocompact (Rd d)) c '' P k ∩ Ioo (b₁ * R) (b₂ * R)) ∧ ℓ k ≤ Δ
        then ENNReal.ofReal (U k) else 0) := by
  classical
  set τ := escLevel D (cocompact (Rd d)) c with hτ
  set I := Ioo (b₁ * R) (b₂ * R) with hI
  set A : ι → Set ℝ := fun k => τ '' P k ∩ I with hA
  set N : Set ℝ := {v | ¬(v ∈ I → dDiam D (hullSphere D c v) ≤ Δ)} with hN
  have hN0 : volume N = 0 := ae_iff.1 hΔ
  -- each term
  have hterm : ∀ k, volume (A k) ≤
      (if 0 < volume (A k) ∧ ℓ k ≤ Δ then ENNReal.ofReal (U k) else 0) := by
    intro k
    by_cases hpos : 0 < volume (A k)
    · -- `ℓ k ≤ Δ`
      have hℓΔ : ℓ k ≤ Δ := by
        have hpos' : 0 < volume (A k \ N) := by rwa [measure_sdiff_null hN0]
        have hns : ¬(A k \ N).Subsingleton := fun hs => (ne_of_gt hpos') (hs.measure_zero _)
        obtain ⟨v₁, hv₁, v₂, hv₂, hne⟩ := Set.not_subsingleton_iff.1 hns
        wlog hlt : v₁ < v₂ generalizing v₁ v₂
        · exact this v₂ hv₂ v₁ hv₁ hne.symm (lt_of_le_of_ne (not_lt.1 hlt) hne.symm)
        obtain ⟨⟨⟨x₁, hx₁, hτx₁⟩, -⟩, -⟩ := hv₁
        obtain ⟨⟨⟨x₂, hx₂, hτx₂⟩, hv₂I⟩, hv₂N⟩ := hv₂
        have hv₂pos : 0 < v₂ := lt_of_le_of_lt hb₁ hv₂I.1
        have hfr := inter_frontier_nonempty_of_isPreconnected (U := hullOpen D c v₂) (hP k)
          ⟨x₁, hx₁, by show τ x₁ < v₂; rw [hτx₁]; exact hlt⟩
          ⟨x₂, hx₂, by show ¬(τ x₂ < v₂); rw [hτx₂]; exact lt_irrefl _⟩
        rw [frontier_hullOpen hL c hv₂pos] at hfr
        have hdiam : dDiam D (hullSphere D c v₂) ≤ Δ := by
          have h' : v₂ ∈ I → dDiam D (hullSphere D c v₂) ≤ Δ := by
            by_contra h
            exact hv₂N h
          exact h' hv₂I
        exact (hℓ k v₂ hv₂pos hfr).trans hdiam
      rw [ite_eq_left ⟨hpos, hℓΔ⟩]
      refine (measure_mono inter_subset_left).trans ((Real.volume_le_diam _).trans ?_)
      refine Metric.ediam_le fun a ha b hb => ?_
      obtain ⟨x, hx, rfl⟩ := ha
      obtain ⟨y, hy, rfl⟩ := hb
      rw [edist_dist, Real.dist_eq]
      refine ENNReal.ofReal_le_ofReal ((abs_escLevel_sub_le hL _ c x y).trans (hU k x hx y hy))
    · rw [not_lt, nonpos_iff_eq_zero] at hpos
      rw [hpos]
      exact zero_le
  have hcover : I ⊆ ⋃ k, A k := fun v hv => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hcov hv)
    exact mem_iUnion.2 ⟨k, hk, hv⟩
  have hvol : volume I = ENNReal.ofReal ((b₂ - b₁) * R) := by
    rw [hI, Real.volume_Ioo]; congr 1; ring
  rw [← hvol]
  calc volume I ≤ volume (⋃ k, A k) := measure_mono hcover
    _ ≤ ∑' k, volume (A k) := measure_iUnion_le _
    _ ≤ _ := ENNReal.tsum_le_tsum hterm

end ConformalDimension.Hull
