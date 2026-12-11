import PositiveQMetric.S21.T21R5W2
import PositiveQMetric.S21.T21R5R4G

/-!
# R6-EnvGuard: T3's working field with the guarded environment, without the face input

QAUDIT-9 H′ (ruling Q44(5)): the transfer count reads no working label whose shells straddle a
face of `K = cappedConstraint 0 1`, so `S21UpperEnv`'s all-arm clause is guarded by the interior
band `1/4 + ρm ≤ ‖z‖_∞ ≤ 4 − ρm` (`S21UpperEnvG`, `S21/T21R5R4G.lean`) and T3's named input
`T21R5W2FaceShellInput` (Lemma 12.9 at face-straddling centres, Finding A of T3) is dropped.

About a band site `z` at level `j`, the all-arm annuli have outer radius `≤ ρm`, and the
Lemma 12.9 shell that certifies annulus `k` (level `j + 2(N−k) + 1`, `k < N`) has cubical
`13·64^{level}`-ball of radius `≤ 13ρm/192 < ρm`, hence inside `K`
(`t21r5w2g_interior_of_guard`). So every shell the environment reads at a band site is at an
interior centre, where `t21r5w2_localShell_interior` proves Lemma 12.9 from `0 < Q`.

* `t21r5w2g_envG` — copy of `t21r5w2_env` with `S21UpperEnvG` and the interior shell input;
* `t21r5w2g_workEnvG` — copy of `t21r5w2_workEnv` without `hface` (certificate slot `W₀` kept);
* **named target `t21r5w2_workEnv_bundleG`** — copy of `t21r5w2_workEnv_bundle` without `hface`.

Copies by `planning/drafts/R6-EnvGuard/gen_w2g.py` (exact-count replacements; diffs in
`planning/reports/R6-EnvGuard.md`).
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter
open HigherDimLQGMetric
open scoped ENNReal

namespace PositiveQMetric

open Assembly

/-- **The shells read at a band site are interior** (QAUDIT-9 H′). For `0 < ρm`, a centre `z` with
`1/4 + ρm ≤ ‖z‖_∞ ≤ 4 − ρm`, `N = ⌊log₄₀₉₆(ρm/(3·64^j))⌋₊ − 1` and `k < N`, the cubical ball of
radius `13·64^{j + 2(N−k) + 1}` about `z` lies in `cappedConstraint 0 1`: its radius is
`≤ 13·64·64^j·4096^{N} ≤ 13ρm/192 < ρm`. -/
theorem t21r5w2g_interior_of_guard {d : ℕ} {z : Space d} {ρm : ℝ} (hρm : 0 < ρm) (j : ℤ)
    (k : ℕ) (hg₁ : 1 / 4 + ρm ≤ cubicalRadius z) (hg₂ : cubicalRadius z ≤ 4 - ρm)
    (hk : k < ⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) :
    ∀ x : Space d, cubicalRadius (x - z) ≤
      13 * (64 : ℝ) ^ (t21r5w2Lev j (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) k) →
      x ∈ cappedConstraint (0 : Space d) 1 := by
  set N := ⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ with hN
  have hu : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
  have hy : 0 < ρm / (3 * (64 : ℝ) ^ j) := by positivity
  have hN0 : 0 < N := by omega
  have hlog : (N : ℝ) ≤ Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j)) := by
    apply Nat.floor_le
    have := Nat.floor_pos.1 hN0
    linarith
  have hpowN : (4096 : ℝ) ^ N ≤ ρm / (3 * (64 : ℝ) ^ j) := by
    rw [← Real.rpow_natCast]
    calc (4096 : ℝ) ^ (N : ℝ) ≤ (4096 : ℝ) ^ (Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hlog
      _ = ρm / (3 * (64 : ℝ) ^ j) := Real.rpow_logb (by norm_num) (by norm_num) hy
  have h3 : (64 : ℝ) ^ j * (4096 : ℝ) ^ N * 3 ≤ ρm := by
    have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 3 * (64 : ℝ) ^ j)).1 hpowN
    linarith [show (4096 : ℝ) ^ N * (3 * (64 : ℝ) ^ j) = (64 : ℝ) ^ j * (4096 : ℝ) ^ N * 3 by ring]
  have e : (64 : ℝ) ^ (t21r5w2Lev j (N - 1) k) =
      64 * ((64 : ℝ) ^ j * (4096 : ℝ) ^ (((N - 1 : ℕ) : ℤ) - k)) := by
    rw [t21r5w2_pow_eq]
    unfold t21r5w2Lev
    rw [zpow_add_one₀ (by norm_num)]
    ring
  have hm : (64 : ℝ) ^ j * (4096 : ℝ) ^ (((N - 1 : ℕ) : ℤ) - k) ≤
      (64 : ℝ) ^ j * (4096 : ℝ) ^ ((N - 1 : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by omega)) hu.le
  have e2 : (64 : ℝ) ^ j * (4096 : ℝ) ^ ((N - 1 : ℕ) : ℤ) * 4096 =
      (64 : ℝ) ^ j * (4096 : ℝ) ^ N := by
    rw [zpow_natCast, mul_assoc, ← pow_succ]
    congr 2
    omega
  have hlev : 13 * (64 : ℝ) ^ (t21r5w2Lev j (N - 1) k) < ρm := by
    rw [e]
    linarith
  intro x hx
  have e1 := PositiveQMetric.cubicalRadius_sub_le x z 0
  have e2' := PositiveQMetric.cubicalRadius_sub_le z x 0
  have e3 := PositiveQMetric.cubicalRadius_sub_comm z x
  simp only [sub_zero] at e1 e2'
  show 1 / 4 ≤ cubicalRadius (x - 0) ∧ cubicalRadius (x - 0) ≤ 4 * 1
  rw [sub_zero]
  constructor <;> linarith

open Classical Interfaces S15 in
/-- **Conjunct 4 with the guarded environment** (copy of `t21r5w2_env`, QAUDIT-9 H′): the same
statement with `S21UpperEnvG` (all-arm half only at sites of the band `1/4 + ρm ≤ ‖z‖_∞ ≤ 4 − ρm`)
and Lemma 12.9's local shell asked only at **interior** centres (cubical `13·64^j`-ball inside
`cappedConstraint 0 1`), the form `t21r5w2_localShell_interior` proves from `0 < Q`. The shell
failures `Fz z j'` are chosen at interior centres and empty elsewhere; at a band site every shell
the half-count reads (levels `j + 2(N−k) + 1 ≤ -2`, `k < N`) is interior
(`t21r5w2g_interior_of_guard`), so the proof of `t21r5w2_env` goes through unchanged otherwise. -/
theorem t21r5w2g_envG (p : Parameters) {Ecan : Rule p} (hcanE : Canonical p Ecan)
    (hE : Strong p Ecan)
    (hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric)
    (hshell : ∀ q : ℝ, 0 < q → ∃ C : ℝ, 0 ≤ C ∧ ∀ E' : Rule p, Canonical p E' → PreStrong p E' →
      ∀ (z : Space p.d) (j : ℤ), (64 : ℝ) ^ j ≤ 1 / 128 →
      (∀ x : Space p.d, cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j →
        x ∈ cappedConstraint (0 : Space p.d) 1) →
      ∃ F : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (HigherDimLQGMetric.ann z ((1 : ℝ) * (64 : ℝ) ^ j)
            ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j))] F ∧
        i11Law p F ≤ ENNReal.ofReal q ∧
        ∀ᵐ h ∂(i11Law p), h ∉ F → S15.zShell (i11Metric E' h) C z j)
    {C : ℝ} (hC : 0 < C) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (a : ℝ) (W₀ : Distribution p.d → Space p.d → ℤ → Prop) (ρm : ℝ),
      0 < ρm → ∀ Jf : ℝ → Set ℤ,
      (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1) →
      ∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
        {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C κ 4096 a ρm
          (Jf ε)} ≤ ENNReal.ofReal ηU := by
  have hd : 1 ≤ p.d := by have := p.dimension; omega
  obtain ⟨ℓ, hℓ, hsite⟩ := t21r5w2_site_bound hd
  set φ : ℝ := (4096 ^ (2 * p.d + 2) : ℝ)⁻¹ / 2 with hφ
  have hφ0 : 0 < φ := by positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφ]
    have : (4096 ^ (2 * p.d + 2) : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    linarith
  obtain ⟨C₁, hC₁, hsh⟩ := hshell (φ ^ (4 * ℓ)) (by positivity)
  refine ⟨C * (C₁ + 1), by positivity, ?_⟩
  intro a W₀ ρm hρm Jf hJf ηU hηU
  have hcoef : C₁ ≤ C * (C₁ + 1) / C := by
    rw [mul_div_cancel_left₀ _ hC.ne']; linarith
  set K : ℝ := 37 ^ p.d * (3 / ρm) ^ (2 * p.d + 2) / φ ^ 3 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min (1 / 64) (ηU / K), by positivity, ?_⟩
  rintro ε ⟨hε0, hεU⟩
  have hε64 : ε < 1 / 64 := lt_of_lt_of_le hεU (min_le_left _ _)
  have hεK : ε < ηU / K := lt_of_lt_of_le hεU (min_le_right _ _)
  have hε1 : ε ≤ 1 := by linarith
  have : IsProbabilityMeasure (i11Law p) := (normLGFLaw_spec_holds p.d (i11_two_le_dim p)).1
  have hid := (i11_isNormalizedLGF_id p).1
  have hsmall : ∀ j' : ℤ, j' ≤ -2 → (64 : ℝ) ^ j' ≤ 1 / 128 := by
    intro j' hj'
    calc (64 : ℝ) ^ j' ≤ 64 ^ (-2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hj'
      _ ≤ 1 / 128 := by norm_num
  -- the shell failure events
  let Fz : Space p.d → ℤ → Set (Distribution p.d) := fun z j' =>
    if hc : (64 : ℝ) ^ j' ≤ 1 / 128 ∧ (∀ x : Space p.d,
          cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' → x ∈ cappedConstraint (0 : Space p.d) 1) then
      Classical.choose (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2) else ∅
  have hFloc : ∀ z j', ∃ E : Set (Distribution p.d),
      MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
        (ann z ((1 : ℝ) * (64 : ℝ) ^ j') ((64 * (Real.sqrt p.d + 1)) * (64 : ℝ) ^ j'))] E ∧
        Fz z j' =ᵐ[i11Law p] E := by
    intro z j'
    by_cases hc : (64 : ℝ) ^ j' ≤ 1 / 128 ∧ (∀ x : Space p.d,
          cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' → x ∈ cappedConstraint (0 : Space p.d) 1)
    · refine ⟨Fz z j', ?_, EventuallyEq.rfl⟩
      simp only [Fz, dif_pos hc]
      exact (Classical.choose_spec (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2)).1
    · refine ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), ?_⟩
      simp only [Fz, dif_neg hc]
      exact EventuallyEq.rfl
  have hFmarg : ∀ z, cubicalRadius z ≤ 5 → ∀ j' : ℤ, j' ≤ -2 →
      i11Law p (Fz z j') ≤ ENNReal.ofReal (φ ^ (4 * ℓ)) := by
    intro z _ j' _
    by_cases hc : (64 : ℝ) ^ j' ≤ 1 / 128 ∧ (∀ x : Space p.d,
          cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' → x ∈ cappedConstraint (0 : Space p.d) 1)
    · simp only [Fz, dif_pos hc]
      exact (Classical.choose_spec (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2)).2.1
    · simp only [Fz, dif_neg hc, measure_empty]
      exact zero_le
  have hFae : ∀ z, ∀ j' : ℤ, j' ≤ -2 → (∀ x : Space p.d,
        cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' → x ∈ cappedConstraint (0 : Space p.d) 1) →
      ∀ᵐ g ∂i11Law p, g ∉ Fz z j' → zShell (i11Metric Ecan g) C₁ z j' := by
    intro z j' hj' hin
    have hc : (64 : ℝ) ^ j' ≤ 1 / 128 ∧ (∀ x : Space p.d,
          cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' → x ∈ cappedConstraint (0 : Space p.d) 1) :=
      ⟨hsmall j' hj', hin⟩
    have := (Classical.choose_spec (hsh Ecan hcanE hE.2.1 z j' hc.1 hc.2)).2.2
    simp only [Fz, dif_pos hc]
    exact this
  have hAE : ∀ᵐ g ∂i11Law p, (∀ j : ℤ, ∀ z ∈ t21r5wGrid p.d j, ∀ j' : ℤ,
      (∀ x : Space p.d, cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' →
          x ∈ cappedConstraint (0 : Space p.d) 1) →
      j' ≤ -2 → g ∉ Fz z j' → zShell (i11Metric Ecan g) C₁ z j') ∧
      (Ecan g).toExtMetric.IsLength ∧ MetricBallsBoundedInput (Ecan g).toExtMetric := by
    have h1 : ∀ᵐ g ∂i11Law p, ∀ j : ℤ, ∀ z ∈ t21r5wGrid p.d j, ∀ j' : ℤ,
        (∀ x : Space p.d, cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' →
          x ∈ cappedConstraint (0 : Space p.d) 1) →
        j' ≤ -2 → g ∉ Fz z j' → zShell (i11Metric Ecan g) C₁ z j' := by
      rw [ae_all_iff]
      intro j
      rw [Filter.eventually_all_finset]
      intro z _
      rw [ae_all_iff]
      intro j'
      by_cases hz : ∀ x : Space p.d, cubicalRadius (x - z) ≤ 13 * (64 : ℝ) ^ j' →
          x ∈ cappedConstraint (0 : Space p.d) 1
      · by_cases hj' : j' ≤ -2
        · exact (hFae z j' hj' hz).mono fun g hg _ _ => hg
        · exact Eventually.of_forall fun g _ hj'' => absurd hj'' hj'
      · exact Eventually.of_forall fun g hz' => absurd hz' hz
    filter_upwards [h1, hE.2.1.length (i11Law p) id hid.isLGFPlusCont, hballs] with g h1 h2 h3
    exact ⟨h1, h2, h3⟩
  -- the site failure events and the union
  let Bad : Space p.d → ℤ → Set (Distribution p.d) := fun z j =>
    {g | (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) / 2 ≤
      ((Finset.range (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1)).filter (fun k =>
        t21r5w2Lev j (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) k ≤ -2 ∧
        g ∈ Fz z (t21r5w2Lev j (⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1) k))).card}
  have hWfin := s4c_scaleWin_finite hε0 (one_pos : (0 : ℝ) < 1)
  set Wf := hWfin.toFinset with hWf
  let Gz : ℤ → Finset (Space p.d) := fun j =>
    (t21r5wGrid p.d j).filter (fun z => cubicalRadius z ≤ 5)
  have hcont : {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C
      (C * (C₁ + 1)) 4096 a ρm (Jf ε)} ≤ᵐ[i11Law p] (⋃ j ∈ Wf, ⋃ z ∈ Gz j, Bad z j) := by
    filter_upwards [hAE] with g hg hgs
    by_contra hnot
    refine hgs (fun j hj z hz5 hW => ?_)
    have hR : (0 : ℝ) < (64 : ℝ) ^ j := zpow_pos (by norm_num) j
    have hval : Continuous (Ecan g).toExtMetric.val := by
      apply LSCMetric.continuous_val_of_bounded_balls
      intro x
      refine (hg.2.2 x 1 ENNReal.one_lt_top).subset ?_
      intro y hy
      simp only [mem_setOf_eq] at hy ⊢
      rwa [(Ecan g).toExtMetric.comm]
    -- H′: off the interior band the all-arm half is not asked
    by_cases hguard : 1 / 4 + ρm ≤ cubicalRadius z ∧ cubicalRadius z ≤ 4 - ρm
    swap
    · refine ⟨fun _ => false, fun _ => univ, fun h1 h2 => absurd ⟨h1, h2⟩ hguard, ?_⟩
      intro x y hx hy
      exact t21r5w2_ownRegion_of_middleShell _ hg.2.1 hval z hR (not_not.1 hW.2.2) x y hx hy
    have hjW : j ∈ HigherDimLQGMetric.scaleWin ε 1 := hJf ε hε0 hε64 hj
    have hzg : z ∈ t21r5wGrid p.d j := hW.1
    have hnb : g ∉ Bad z j := fun hb => hnot (mem_iUnion₂.2 ⟨j, hWfin.mem_toFinset.2 hjW,
      mem_iUnion₂.2 ⟨z, Finset.mem_filter.2 ⟨hzg, hz5⟩, hb⟩⟩)
    simp only [Bad, mem_setOf_eq, not_le] at hnb
    set M := ⌊Real.logb 4096 (ρm / (3 * (64 : ℝ) ^ j))⌋₊ - 1 with hM
    have hle : ((Finset.range M).filter (fun k => t21r5w2Lev j M k ≤ -2 ∧
        ¬ zShell (i11Metric Ecan g) C₁ z (t21r5w2Lev j M k))).card ≤
        ((Finset.range M).filter (fun k => t21r5w2Lev j M k ≤ -2 ∧
          g ∈ Fz z (t21r5w2Lev j M k))).card := by
      apply Finset.card_le_card
      intro k hk
      simp only [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, hk.2.1, ?_⟩
      by_contra hF
      -- the shell of an annulus about a band site is interior (`t21r5w2g_interior_of_guard`)
      exact hk.2.2 (hg.1 j z hzg _ (t21r5w2g_interior_of_guard hρm j k hguard.1 hguard.2
        (Finset.mem_range.1 hk.1)) hk.2.1 hF)
    have hcount : 2 * ((Finset.range M).filter (fun k => t21r5w2Lev j M k ≤ -2 ∧
        ¬ zShell (i11Metric Ecan g) C₁ z (t21r5w2Lev j M k))).card + 2 ≤ M := by omega
    obtain ⟨good, hgood, hcnt⟩ := t21r5w2_env_annuli hz5 j M hcount
    refine ⟨good, fun _ => univ, fun _ _ =>
      ⟨fun k hk => t21r5w2_allArm_coef_mono (hgood k hk) hcoef, hcnt⟩, ?_⟩
    intro x y hx hy
    exact t21r5w2_ownRegion_of_middleShell _ hg.2.1 hval z hR (not_not.1 hW.2.2) x y hx hy
  -- the per-site bound
  set c : ℝ := (3 * ε / ρm) ^ (2 * p.d + 2) / φ ^ 3 with hc
  have hc0 : 0 ≤ c := by positivity
  have hsite' : ∀ j ∈ Wf, ∀ z ∈ Gz j, i11Law p (Bad z j) ≤ ENNReal.ofReal c := by
    intro j hj z hz
    have hjW : j ∈ HigherDimLQGMetric.scaleWin ε 1 := hWfin.mem_toFinset.1 hj
    have hz5 : cubicalRadius z ≤ 5 := (Finset.mem_filter.1 hz).2
    have hx : (0 : ℝ) < 64 ^ j := zpow_pos (by norm_num) j
    refine (hsite (i11Law p) id hid z (Fz z) (hFloc z) φ hφ0 hφ1 (hFmarg z hz5) j _).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (t21r5w2_site_real p.d hρm hx).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (by positivity)
    have : (64 : ℝ) ^ j ≤ ε * 1 := hjW.2
    rw [mul_one] at this
    exact div_le_div_of_nonneg_right (by linarith) hρm.le
  -- the grid and window counts
  have hGz : ∀ j ∈ Wf, ((Gz j).card : ℝ) ≤ (37 / ε ^ 2) ^ p.d := by
    intro j hj
    have hjW : j ∈ HigherDimLQGMetric.scaleWin ε 1 := hWfin.mem_toFinset.1 hj
    have hlow : ε ^ 2 ≤ (64 : ℝ) ^ j := by have := hjW.1; linarith
    have hx : (0 : ℝ) < 64 ^ j := zpow_pos (by norm_num) j
    have h1 : (Gz j).card ≤ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    have h2 := gridIndex_card p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)
    have h3 : (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ : ℝ) < 4 / ((64 : ℝ) ^ j / 4) + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h4 : 4 / ((64 : ℝ) ^ j / 4) ≤ 16 / ε ^ 2 := by
      rw [div_div_eq_mul_div, show (4 : ℝ) * 4 = 16 by norm_num]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hlow
    have h5 : (1 : ℝ) ≤ 1 / ε ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    calc ((Gz j).card : ℝ) ≤ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).card := by
          exact_mod_cast h1
      _ = (2 * ((⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1 : ℕ) : ℝ) + 1) ^ p.d := h2
      _ ≤ (37 / ε ^ 2) ^ p.d := by
          apply pow_le_pow_left₀ (by positivity)
          push_cast
          have e : 37 / ε ^ 2 = 2 * (16 / ε ^ 2) + 5 * (1 / ε ^ 2) := by ring
          rw [e]
          linarith
  have hWcard : (Wf.card : ℝ) ≤ ε⁻¹ := by
    have e : (Wf.card : ℝ) = ((HigherDimLQGMetric.scaleWin ε 1).ncard : ℝ) := by
      rw [Set.ncard_eq_toFinset_card _ hWfin]
    rw [e]
    refine (S15.ncard_scaleWin_le hε0 hε1 one_pos).trans ?_
    have hx : 1 ≤ ε⁻¹ := (one_le_inv₀ hε0).2 hε1
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.2 hε0)
    have hlog0 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg hx
    have hl64 : 1 ≤ Real.log 64 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      have := Real.exp_one_lt_d9
      linarith
    have : Real.logb 64 ε⁻¹ ≤ Real.log ε⁻¹ := by
      rw [Real.logb]; exact div_le_self hlog0 hl64
    linarith
  set A : ℝ := (37 / ε ^ 2) ^ p.d with hA
  have hAc : A * c = K * ε ^ 2 := by
    have e1 : (3 * ε / ρm) ^ (2 * p.d + 2) =
        (3 / ρm) ^ (2 * p.d + 2) * ((ε ^ 2) ^ p.d * ε ^ 2) := by
      rw [show 3 * ε / ρm = 3 / ρm * ε by ring, mul_pow]
      ring
    rw [hA, hc, hK, e1, div_pow]
    generalize (3 / ρm) ^ (2 * p.d + 2) = t
    have hε2 : (ε ^ 2) ^ p.d ≠ 0 := by positivity
    field_simp
  calc normLGFLaw p.d {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C
        (C * (C₁ + 1)) 4096 a ρm (Jf ε)}
      ≤ i11Law p (⋃ j ∈ Wf, ⋃ z ∈ Gz j, Bad z j) := measure_mono_ae hcont
    _ ≤ ∑ j ∈ Wf, i11Law p (⋃ z ∈ Gz j, Bad z j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Wf, ∑ z ∈ Gz j, i11Law p (Bad z j) :=
        Finset.sum_le_sum fun j _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ j ∈ Wf, ∑ z ∈ Gz j, ENNReal.ofReal c :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun z hz => hsite' j hj z hz
    _ = ∑ j ∈ Wf, ENNReal.ofReal ((Gz j).card * c) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ∑ j ∈ Wf, ENNReal.ofReal (A * c) := Finset.sum_le_sum fun j hj =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hGz j hj) hc0)
    _ = ENNReal.ofReal (Wf.card * (A * c)) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ηU := by
        apply ENNReal.ofReal_le_ofReal
        rw [hAc]
        calc (Wf.card : ℝ) * (K * ε ^ 2) ≤ ε⁻¹ * (K * ε ^ 2) :=
              mul_le_mul_of_nonneg_right hWcard (by positivity)
          _ = K * ε := by field_simp
          _ ≤ ηU := by
              rw [lt_div_iff₀ hK0] at hεK
              linarith

open Interfaces in
/-- **T3's working-field theorem with the guarded environment, unconditional (every `d`, from
`0 < Q`)**: `t21r5w2_workEnv` verbatim without its named input `T21R5W2FaceShellInput`, with
`S21UpperEnvG` (QAUDIT-9 H′) in place of `S21UpperEnv`. The shared labels are T3's
`t21r5w2Work p Ecan a W₀` (grid site ∧ certificate slot `W₀` ∧ own middle-shell crossing); the
environment comes from `t21r5w2g_envG` on `t21r5w2_localShell_interior`. -/
theorem t21r5w2g_workEnvG (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan)
    {C : ℝ} (hC : 0 < C) :
    ∃ q₀ : ℝ, 0 < q₀ ∧ ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧
      ∀ ρm : ℝ, 0 < ρm → ∀ W₀ : Distribution p.d → Space p.d → ℤ → Prop,
      (∀ (z : Space p.d) (j : ℤ), ∃ E : Set (Distribution p.d),
        MeasurableSet[restrictionSigma (id : Distribution p.d → Distribution p.d)
          (t21r5w2V p.d z ((64 : ℝ) ^ j) : Set (Space p.d))] E ∧
          {g | ¬ W₀ g z j} =ᵐ[i11Law p] E) →
      (∀ (j : ℤ), ∀ z ∈ t21r5wGrid p.d j, i11Law p {g | ¬ W₀ g z j} ≤ ENNReal.ofReal q₀) →
      ∀ Jf : ℝ → Set ℤ, (∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) →
      T21R5DenseWorkingAt (normLGFLaw p.d) (t21r5w2Work p Ecan a W₀) univ 1 ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧
          Jf ε ⊆ univ ∧ (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, t21r5w2Work p Ecan a W₀ g z j →
          z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
            (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (t21r5w2Work p Ecan a W₀ g) C κ lam a ρm
            (Jf ε)} ≤ ENNReal.ofReal ηU) := by
  have hQ : 0 < Q p := hE.1
  have hs := S11.t08vu_stdCappedInput hQ (s09_uniformEstimates_holds p hQ)
  have hballs : ∀ᵐ h ∂i11Law p, MetricBallsBoundedInput (Ecan h).toExtMetric :=
    I13CanonicalBoundedBallsInput_holdsA (S01.s09_xferS11InputsA_holds p hQ hs) Ecan hcanE
  obtain ⟨q₀, hq₀, a, ha, hdense⟩ := t21r5w2_dense2 p hE hballs
  obtain ⟨κ, hκ, henv⟩ := t21r5w2g_envG p hcanE hE hballs (t21r5w2_localShell_interior p hQ) hC
  refine ⟨q₀, hq₀, κ, 4096, a, hκ, by norm_num, ha, fun ρm hρm W₀ hW₀loc hW₀marg Jf hJf => ?_⟩
  refine ⟨hdense W₀ hW₀loc hW₀marg, fun ε hε hε64 => ⟨(hJf ε hε hε64).1, subset_univ _,
    (hJf ε hε hε64).2⟩, t21r5w2Work_grid p Ecan a W₀, ?_⟩
  exact henv a W₀ ρm hρm Jf (fun ε hε hε64 => (hJf ε hε hε64).1)

/-- **Named target (R6-EnvGuard): the four conjuncts in the bundle's own shape with the guarded
environment, every `d`, without the face input** (`t21r5w2_workEnv_bundle` verbatim minus
`hface`, `S21UpperEnvG` for `S21UpperEnv`; `W₀ ≡ True`, `G = univ`, `Jf ε = Win(ε, 1)`,
`εS = 1/64`). -/
theorem t21r5w2_workEnv_bundleG (p : Parameters) {Ecan : Rule p}
    (hcanE : Canonical p Ecan) (hE : Strong p Ecan)
    {C : ℝ} (hC : 0 < C) :
    ∃ κ lam a : ℝ, 0 < κ ∧ 1 < lam ∧ 0 < a ∧ ∀ ρm : ℝ, 0 < ρm →
      ∃ (Work : Distribution p.d → Space p.d → ℤ → Prop) (G : Set ℤ) (Jf : ℝ → Set ℤ) (εS : ℝ),
        0 < εS ∧ T21R5DenseWorkingAt (normLGFLaw p.d) Work G 1 ∧
        (∀ ε : ℝ, 0 < ε → ε < 1 / 64 → Jf ε ⊆ HigherDimLQGMetric.scaleWin ε 1 ∧ Jf ε ⊆ G ∧
          (1 / 4 : ℝ) * (HigherDimLQGMetric.scaleWin ε 1).ncard < (Jf ε).ncard) ∧
        (∀ g z j, Work g z j → z ∈ (gridIndex p.d (⌈4 / ((64 : ℝ) ^ j / 4)⌉₊ + 1)).image
          (gridPoint ((64 : ℝ) ^ j / 4))) ∧
        (∀ ηU : ℝ, 0 < ηU → ∃ εU : ℝ, 0 < εU ∧ ∀ ε ∈ Ioo 0 εU, normLGFLaw p.d
          {g | ¬ S21UpperEnvG p (Ecan g).toExtMetric g (Work g) C κ lam a ρm (Jf ε)} ≤
            ENNReal.ofReal ηU) := by
  obtain ⟨q₀, hq₀, κ, lam, a, hκ, hlam, ha, hmain⟩ := t21r5w2g_workEnvG p hcanE hE hC
  refine ⟨κ, lam, a, hκ, hlam, ha, fun ρm hρm => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hmain ρm hρm (fun _ _ _ => True)
    (fun z j => ⟨∅, @MeasurableSet.empty _ (restrictionSigma _ _), by simp⟩)
    (fun j z _ => by simp) (fun ε => HigherDimLQGMetric.scaleWin ε 1)
    (fun ε hε hε64 => ⟨subset_rfl, t21r5w2_win_quarter hε hε64⟩)
  exact ⟨t21r5w2Work p Ecan a (fun _ _ _ => True), univ, fun ε => HigherDimLQGMetric.scaleWin ε 1,
    1 / 64, by norm_num, h1, h2, h3, h4⟩

end PositiveQMetric

#print axioms PositiveQMetric.t21r5w2g_interior_of_guard
#print axioms PositiveQMetric.t21r5w2g_envG
#print axioms PositiveQMetric.t21r5w2g_workEnvG
#print axioms PositiveQMetric.t21r5w2_workEnv_bundleG
