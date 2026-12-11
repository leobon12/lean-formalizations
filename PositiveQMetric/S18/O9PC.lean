import PositiveQMetric.S18.O9Pt

/-!
# O9-PC: the per-centre chain bound with the site unit (ruling Q67's per-centre route)

QAUDIT-9 / ruling Q67 replace O9-Pt (`T18F4O9PtC7`, chains at a level-dependent lattice site) by the
per-centre route: the label's levels are read at one **fixed** finest-grid centre `y` near the path
point (pattern of `S15.cappedSpanEvent_of_chains`), and the label's own unit is reached by the dense
unit comparison of the chain data.

* `o9pcChainSum`: the discounted chain sum of `t18ChainEnv` (its left side);
  `o9pcEnvSite … y j₀ J`: that sum at `y` is at most `AH` times the unit `s_{64^J}(z)` at **every**
  `z` with `|z − y|_∞ < 64^J` (`o9pc_envSite_self`: it implies `t18ChainEnv` at `y`).
* `o9pc_envSite_mono_top`, `o9pc_event_anti`: the depth reduces to `d + 1` (O9-Nu's monotonicity).
* **`o9pc_perCentre`**: `o15ex_perCentre` ported — density `1/32` (re-split `1/96 = 1/384 + 1/128`:
  envelope at `1/384`, the data's dense unit clause at `1/128`; `n₂ ≤ 3|W|`), the site unit from the
  dense unit clause of `S15.AnnularDenseDataInput` (cell factor `1`, radius `64^{j+s}`), and a level
  shift `s` (`s = 0`: levels `J ∈ Win`; `s = 1`: label form, level `j + 1` for `j ∈ Win`).
* `o9pc_bound_of_perCentre`: the union over the grid `t18ChainGridD` (mesh `ε²R/2`, band
  `R ≤ |y|_∞ ≤ 2R`, which contains the band `11R/8 ≤ |y|_∞ ≤ 13R/8`).
* **`o9pc_holds : T18F4O9PCC7 p`** (levels `J ∈ Win`), **`o9pc_holds_label`** (label form `s = 1`),
  from `0 < Q p` alone, at the mesoscopic depth `c7Nν ε ν`.
* `o9pc_label_env`: the consumer form at a label: the chain sum at the nearby grid centre is at most
  `AH` times the label site's unit, and the label's box lies in the innermost hole
  (`o9pt_label_in_hole`). `o9pc_envSite_transfer`: to the record's profile (`AH ↦ Kc·AH`).

Report: `planning/reports/O9-PC.md`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

open Assembly Interfaces HigherDimLQGMetric

/-! ## The site-unit envelope -/

/-- **The discounted chain sum** of `t18ChainEnv` at `x'` from the top `j₀` down to level `j` (the left
side of `t18ChainEnv`). -/
def o9pcChainSum (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc R : ℝ) (h : Distribution p.d)
    (x' : Space p.d) (j₀ j : ℤ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (j₀ - j).toNat,
      ENNReal.ofReal ((εc / (1 + εc)) ^ ((j₀ - j).toNat - 1 - k) *
          i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h) *
        S15.localCoreExcess
          (S15.localRho (D h).toExtMetric
            (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k))))
          (S15.annulusBox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)) (4 * (64 : ℝ) ^ (j₀ - k)) ∩
            cappedConstraint 0 R)
          (HigherDimLFPP.DGZ.cbox x' (4 * (64 : ℝ) ^ (j₀ - k - 1)))
          (HigherDimLFPP.DGZ.obox x' (4 * (64 : ℝ) ^ (j₀ - k))) εc
          (i11RawUnit p c ((64 : ℝ) ^ (j₀ - k - 1)) x' h)

/-- `t18ChainEnv` is the chain sum against the centre's own unit. -/
theorem o9pc_chainEnv_iff {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AH R : ℝ)
    (h : Distribution p.d) (x' : Space p.d) (j₀ j : ℤ) :
    t18ChainEnv p D c εc AH R h x' j₀ j ↔
      o9pcChainSum p D c εc R h x' j₀ j ≤ ENNReal.ofReal (AH * i11RawUnit p c ((64 : ℝ) ^ j) x' h) :=
  Iff.rfl

/-- **The site-unit envelope at a fixed centre `y`**: the chain sum at `y` down to level `J` is at most
`AH` times the unit `s_{64^J}(z)` at every `z` with `|z − y|_∞ < 64^J`. -/
def o9pcEnvSite (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AH R : ℝ) (h : Distribution p.d)
    (y : Space p.d) (j₀ J : ℤ) : Prop :=
  ∀ z : Space p.d, cubicalRadius (z - y) < (64 : ℝ) ^ J →
    o9pcChainSum p D c εc R h y j₀ J ≤ ENNReal.ofReal (AH * i11RawUnit p c ((64 : ℝ) ^ J) z h)

/-- The site-unit envelope contains `t18ChainEnv` at the centre (`z = y`). -/
theorem o9pc_envSite_self {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {εc AH R : ℝ}
    {h : Distribution p.d} {y : Space p.d} {j₀ J : ℤ} (H : o9pcEnvSite p D c εc AH R h y j₀ J) :
    t18ChainEnv p D c εc AH R h y j₀ J := by
  refine H y ?_
  rw [sub_self]
  simp only [cubicalRadius, PiLp.zero_apply]
  rw [show (fun _ : Fin p.d => (0 : ℝ)) = 0 from rfl, norm_zero]
  exact zpow_pos (by norm_num) _

/-- **The site-unit envelope survives lowering the chain top** (as `o9nu_chainEnv_mono_top`). -/
theorem o9pc_envSite_mono_top {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AH R : ℝ)
    (h : Distribution p.d) (y : Space p.d) {j₀ j₀' : ℤ} (J : ℤ) (hj : j₀' ≤ j₀)
    (H : o9pcEnvSite p D c εc AH R h y j₀ J) : o9pcEnvSite p D c εc AH R h y j₀' J := by
  intro z hz
  refine le_trans ?_ (H z hz)
  unfold o9pcChainSum
  exact o9nu_sum_top_mono (fun e t =>
    ENNReal.ofReal ((εc / (1 + εc)) ^ e * i11RawUnit p c ((64 : ℝ) ^ (t - 1)) y h) *
      S15.localCoreExcess
        (S15.localRho (D h).toExtMetric
          (S15.annulusBox y (4 * (64 : ℝ) ^ (t - 1)) (4 * (64 : ℝ) ^ t)))
        (S15.annulusBox y (4 * (64 : ℝ) ^ (t - 1)) (4 * (64 : ℝ) ^ t) ∩ cappedConstraint 0 R)
        (HigherDimLFPP.DGZ.cbox y (4 * (64 : ℝ) ^ (t - 1)))
        (HigherDimLFPP.DGZ.obox y (4 * (64 : ℝ) ^ t)) εc
        (i11RawUnit p c ((64 : ℝ) ^ (t - 1)) y h)) hj

/-- **The per-centre failure event with the site unit**: some grid centre `y` of `t18ChainGridD`
(mesh `ε²R/2`, band `R ≤ |y|_∞ ≤ 2R`) has more than `1/32` of the window's levels `j` failing the
site-unit envelope at level `j + s` (chain top `t18MesoLevel R N`). -/
def o9pcEvent (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) (N s : ℕ) (ε R : ℝ) :
    Set (Distribution p.d) :=
  {h | ¬ ∀ y ∈ t18ChainGridD p ε R,
    32 * {j ∈ scaleWin ε R | ¬ o9pcEnvSite p D c εc AH R h y (t18MesoLevel R N) (j + s)}.ncard ≤
      (scaleWin ε R).ncard}

/-- **The event shrinks as the depth grows** (as `o9nu_exChainD_anti`). -/
theorem o9pc_event_anti {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) {N₁ N : ℕ}
    (hN : N₁ ≤ N) (s : ℕ) {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    o9pcEvent p D c εc AH N s ε R ⊆ o9pcEvent p D c εc AH N₁ s ε R := by
  intro h hh hgood
  apply hh
  intro y hy
  refine le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) (hgood y hy)
  intro j ⟨hj, hbad⟩
  exact ⟨hj, fun H => hbad (o9pc_envSite_mono_top D c εc AH R h y _ (o9nu_mesoLevel_anti R hN) H)⟩

/-! ## Counting helpers for density `1/32` -/

/-- `S15.window_bad_subset_chain_bad` at density `1/32`. -/
theorem o9pc_window_bad32 {Ω : Type*} {good : Ω → ℤ → Prop}
    {chainGood : Ω → ℕ → Prop} [∀ ω, DecidablePred (chainGood ω)] {W : Set ℤ}
    (kOf : ℤ → ℕ) (hinj : Set.InjOn kOf W) (n : ℕ) (hkn : ∀ j ∈ W, kOf j < n)
    (himp : ∀ ω j, j ∈ W → chainGood ω (kOf j) → good ω j) {δ : ℝ}
    (hn : 32 * δ * n ≤ (W.ncard : ℝ)) :
    {ω | ¬ 32 * {j ∈ W | ¬ good ω j}.ncard ≤ W.ncard} ⊆
      {ω | δ * n < (((Finset.range n).filter (fun k => ¬ chainGood ω k)).card : ℝ)} := by
  intro ω hω
  simp only [mem_ofPred_eq, not_le] at hω ⊢
  by_contra hle
  push Not at hle
  have hcount : {j ∈ W | ¬ good ω j}.ncard ≤
      ((Finset.range n).filter (fun k => ¬ chainGood ω k)).card := by
    rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard_of_injOn kOf (fun j hj => ?_) (hinj.mono fun j hj => hj.1)
      (Finset.finite_toSet _)
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
    exact ⟨hkn j hj.1, fun hc => hj.2 (himp ω j hj.1 hc)⟩
  have h1 : (32 : ℝ) * ({j ∈ W | ¬ good ω j}.ncard : ℝ) ≤ 32 * (δ * n) := by
    have : ({j ∈ W | ¬ good ω j}.ncard : ℝ) ≤
        (((Finset.range n).filter (fun k => ¬ chainGood ω k)).card : ℝ) := by
      exact_mod_cast hcount
    linarith
  have h2 : ((32 * {j ∈ W | ¬ good ω j}.ncard : ℕ) : ℝ) > (W.ncard : ℝ) := by exact_mod_cast hω
  push_cast at h2
  linarith

open Classical in
/-- Splitting a failure count asymmetrically: more than `(δ₁ + δ₂)n` failures of `f ≤ t ∧ Q` give
more than `δ₁ n` failures of the first or more than `δ₂ n` of the second. -/
theorem o9pc_split_count (n : ℕ) (f : ℕ → ℝ) (t : ℝ) (Q : ℕ → Prop) {δ₁ δ₂ δ' : ℝ}
    (hδ : δ' = δ₁ + δ₂)
    (h : δ' * n < (((Finset.range n).filter (fun k => ¬ (f k ≤ t ∧ Q k))).card : ℝ)) :
    δ₁ * n < (((Finset.range n).filter (fun k => t < f k)).card : ℝ) ∨
      δ₂ * n < (((Finset.range n).filter (fun k => ¬ Q k)).card : ℝ) := by
  have hcard : (((Finset.range n).filter (fun k => ¬ (f k ≤ t ∧ Q k))).card : ℝ) ≤
      (((Finset.range n).filter (fun k => t < f k)).card : ℝ) +
        (((Finset.range n).filter (fun k => ¬ Q k)).card : ℝ) := by
    rw [← Nat.cast_add]
    refine Nat.cast_le.mpr ((Finset.card_le_card ?_).trans (Finset.card_union_le _ _))
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_union] at hk ⊢
    obtain ⟨hkn, hk⟩ := hk
    by_cases h1 : f k ≤ t
    · exact Or.inr ⟨hkn, fun h2 => hk ⟨h1, h2⟩⟩
    · exact Or.inl ⟨hkn, lt_of_not_ge h1⟩
  subst hδ
  by_contra hno
  rw [not_or, not_lt, not_lt] at hno
  linarith [hno.1, hno.2]

/-! ## The per-centre bound (`o15ex_perCentre` ported) -/

set_option maxHeartbeats 1000000 in
open Classical in
/-- **The site-unit chain envelope at one middle-band centre, density `1/32`** (`o15ex_perCentre`
ported): from S15's chain data for `D`, there is `εc₀ > 0` such that for every `εc ∈ (0, εc₀]` there
is `AHc` such that for every depth `N ≥ d + 1` and level shift `s` there is `Cc` with: at every `R`,
`ε ∈ (0, 1/64)` and centre `R ≤ |x'|_∞ ≤ 2R`, more than `1/32` of the window's levels `j` fail the
site-unit envelope at level `j + s` with probability `≤ Cc e^{-(2d log 64 + 1)|Win(ε,R)|}`. -/
theorem o9pc_perCentre {p : Parameters} (D : Rule p) (c cd : ℝ → ℝ)
    (hcpos : ∀ r, 0 < r → 0 < c r) (hcd : ∀ r, 0 < r → cd r = c r)
    {S : Type*} [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S]
    (ev : S → Space p.d → Space p.d → ℝ≥0∞)
    (hev : LowerSemicontinuous (fun q : S × (Space p.d × Space p.d) => ev q.1 q.2.1 q.2.2))
    (hdata : S15.AnnularDenseDataInput 1 (i11Law p) id (i11Metric D) (i11RawUnit p cd) ev) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ N : ℕ, p.d + 1 ≤ N → ∀ s : ℕ, ∃ Cc : ℝ, ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
        ∀ x' : Space p.d, R ≤ cubicalRadius x' → cubicalRadius x' ≤ 2 * R →
        i11Law p {ω | ¬ 32 * {j ∈ scaleWin ε R |
            ¬ o9pcEnvSite p D c εc AHc R ω x' (t18MesoLevel R N) (j + s)}.ncard ≤
              (scaleWin ε R).ncard} ≤
          ENNReal.ofReal (Cc * Real.exp (-(2 * p.d * Real.log 64 + 1) * (scaleWin ε R).ncard)) := by
  have hprob := s19_normLGFLaw_prob p
  have h2 : 2 ≤ p.d := by have := p.dimension; omega
  have hh : HigherDimLQGMetric.IsWholeSpaceLGF (id : HigherDimLQGMetric.DistRd p.d → _)
      (i11Law p) := (HigherDimLQGMetric.normLGFLaw_spec_holds p.d h2).2.1.1
  obtain ⟨Ku, Cu, hKu, hCu, hdata⟩ := hdata
  have hinner : (0 : ℝ) < 1 / 128 := by norm_num
  have hs0 : 0 ≤ Real.sqrt (p.d : ℝ) := Real.sqrt_nonneg _
  have houter : (1 / 128 : ℝ) < 2 * (Real.sqrt p.d + 1) := by linarith
  obtain ⟨κc, hκc, Lb, hblk⟩ := S15.annular_residue_block (d := p.d) (by omega) hinner houter
    (by norm_num : (1 : ℝ) < 2)
  set ℓ : ℕ := Lb + 1 with hℓdef
  have hℓ : 0 < ℓ := Nat.succ_pos _
  obtain ⟨κV, hdata⟩ := hdata ℓ hℓ
  set B₀ : ℝ := 2 * p.d * Real.log 64 + 1 with hB₀
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  have hB₀pos : 0 < B₀ := by positivity
  set amin : ℝ := max 1 (384 * (B₀ + (κV + 1) / 3)) with hamin
  refine ⟨Real.exp (-amin) / 2, by positivity, fun εc hεc hεc0 => ?_⟩
  set a : ℝ := Real.log ((1 + εc) / εc) with ha_def
  have hqa : εc / (1 + εc) = Real.exp (-a) := by
    rw [ha_def, Real.exp_neg, Real.exp_log (by positivity), inv_div]
  have ha_ge : amin ≤ a := by
    have h1 : Real.exp (-a) ≤ Real.exp (-amin) := by
      rw [← hqa]
      calc εc / (1 + εc) ≤ εc := div_le_self hεc.le (by linarith)
        _ ≤ Real.exp (-amin) := hεc0.trans (by linarith [Real.exp_pos (-amin)])
    have := Real.exp_le_exp.mp h1
    linarith
  have ha : 0 < a := lt_of_lt_of_le one_pos ((le_max_left _ _).trans ha_ge)
  have hrate : B₀ ≤ a * (1 / 384) - (κV + 1) / 3 := by
    have := le_max_right 1 (384 * (B₀ + (κV + 1) / 3))
    rw [← hamin] at this
    linarith
  obtain ⟨ε₁, hε₁0, hε₁q, M₁, Mt, hM₁, hMt, hdata⟩ := hdata a ha
  have hε₁c : ε₁ ≤ εc := by
    rw [← hqa, div_le_div_iff₀ (by linarith) (by linarith)] at hε₁q
    nlinarith
  obtain ⟨b₀, hb₀, hcapb⟩ := S15.exists_uniform_log_core_cap (t := 2 * (ℓ : ℝ) * 3)
    (K := 2 * (ℓ : ℝ)) (by positivity) (by positivity) hMt
  set cap : ℝ := Real.exp (b₀ + a) - 1 with hcapdef
  have hcap0 : 0 ≤ cap := by
    have := Real.add_one_le_exp (b₀ + a); rw [hcapdef]; linarith
  have hbcap : ∀ Z : Distribution p.d → ℝ, Measurable Z → (∀ ω, 0 ≤ Z ω) →
      ∫⁻ ω, (ENNReal.ofReal |Z ω|) ^ ((2 : ℝ) * (ℓ : ℝ) * 3 + 1) ∂(i11Law p) ≤ Mt →
      ∫⁻ ω, ENNReal.ofReal (Real.exp
        ((2 : ℝ) * (ℓ : ℝ) * 3 * max (Real.log (2 * (1 + Z ω)) - b₀) 0)) ∂(i11Law p) ≤
          ENNReal.ofReal (Real.exp ((2 : ℝ) * (ℓ : ℝ))) :=
    fun Z hZ hZ0 hZM => hcapb (i11Law p) Z hZ hZ0 hZM
  refine ⟨Ku * cap, mul_nonneg hKu.le hcap0, fun N hN s => ?_⟩
  set ρm : ℝ := 8 * (Real.sqrt p.d + 1) / 64 ^ N with hρmdef
  have hρm : 0 < ρm := by positivity
  obtain ⟨Cinit, hCinit, hdata⟩ := hdata 0 ρm hρm
  have hCfin : Cinit ^ ((1 : ℝ) / 3) ≠ ∞ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hCinit.ne).ne
  set Cg : ℝ := (Cinit ^ ((1 : ℝ) / 3)).toReal * Real.exp a with hCg
  have hCg0 : 0 ≤ Cg := by positivity
  set ε₂ : ℝ := 1 / 64 ^ (N + 3 + s) with hε₂
  have hε₂pos : 0 < ε₂ := by positivity
  set N₀ : ℝ := (N : ℝ) + 4 + s with hN₀
  refine ⟨max (Cg + Cu) (Real.exp (B₀ * N₀)), fun R hR ε hε hε64 x' hx'1 hx'2 => ?_⟩
  set W := scaleWin ε R with hW
  have hWfin := HigherDimLQGMetric.s4c_scaleWin_finite hε hR
  have hWcount := HigherDimLQGMetric.s4c_scaleWin_count hε hε64 hR
  by_cases hsmall : ε < ε₂
  · -- small `ε`: the chain from the window level `j₀` down past the bottom of the window
    set j₀ : ℤ := t18MesoLevel R N with hj₀
    set ρc : ℕ → ℝ := fun k => 4 * (64 : ℝ) ^ (j₀ - (k : ℤ)) with hρcdef
    have hρc : ∀ k : ℕ, ρc k = 4 * (64 : ℝ) ^ (j₀ - (k : ℤ)) := fun k => rfl
    have hρpos : ∀ k, 0 < ρc k := fun k => by rw [hρc]; positivity
    have hρle : ∀ k, ρc k ≤ ρc 0 := fun k => by
      rw [hρc k, hρc 0]
      exact mul_le_mul_of_nonneg_left (zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega))
        (by norm_num)
    obtain ⟨hj₀le, hj₀lt⟩ := o15ex_j0_bounds hR N
    have hpowN := o15ex_pow_ge (d := p.d) hN
    have h64N : (0 : ℝ) < 64 ^ N := by positivity
    have hρ0 : ρc 0 = 4 * (64 : ℝ) ^ j₀ := by rw [hρc]; simp
    have hs1 : 0 < Real.sqrt p.d + 1 := by linarith
    have hmarg : Real.sqrt p.d * ρc 0 + ρc 0 ≤ ρm * R / 2 := by
      rw [hρ0, hρmdef]
      have h1 : (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) ≤
          (Real.sqrt p.d + 1) * (4 * (R / 64 ^ N)) := by gcongr
      calc Real.sqrt p.d * (4 * (64 : ℝ) ^ j₀) + 4 * (64 : ℝ) ^ j₀
          = (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) := by ring
        _ ≤ (Real.sqrt p.d + 1) * (4 * (R / 64 ^ N)) := h1
        _ = 8 * (Real.sqrt p.d + 1) / 64 ^ N * R / 2 := by field_simp; ring
    have hlow : ρm * R / 128 < Real.sqrt p.d * ρc 0 + ρc 0 := by
      rw [hρ0, hρmdef]
      have h1 : (Real.sqrt p.d + 1) * (4 * (R / 64 ^ (N + 1))) <
          (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) := by gcongr
      calc 8 * (Real.sqrt p.d + 1) / 64 ^ N * R / 128
          = (Real.sqrt p.d + 1) * (4 * (R / 64 ^ (N + 1))) := by rw [pow_succ]; field_simp; ring
        _ < (Real.sqrt p.d + 1) * (4 * (64 : ℝ) ^ j₀) := h1
        _ = _ := by ring
    have hρmR : ρm * R / 2 ≤ 3 * R / 4 := by
      rw [hρmdef]
      have h1 : 8 * (Real.sqrt p.d + 1) / 64 ^ N ≤ 1 / 4 := by
        rw [div_le_iff₀ h64N]; linarith
      nlinarith
    have hcl : ∀ y ∉ cappedConstraint (0 : Space p.d) R, ρm * R / 2 ≤ dist x' y :=
      fun y hy => hρmR.trans (o15ex_band_clearance hx'1 hx'2 y hy)
    obtain ⟨ξ, avg, c', U, Wb, F, Yret, Rr, A₀, v, hUK, hKU, hWann, hF, hloc, hc', hYretm, hdom,
      hret1, hretM, hRm, hR0, hVlocal, hgauss, hv0, hvu, hvR, hA₀, hA₀0, hinit, htop, hunit⟩ :=
      hdata R hR x' ρc j₀ hρc hmarg hlow hcl
    -- Lemma 2.3 on the annular σ-field buffers, colours `k mod ℓ`
    let color : ℕ → Fin ℓ := fun i => ⟨i % ℓ, Nat.mod_lt _ hℓ⟩
    have hblock : ∀ (I : Finset ℕ) (cc : Fin ℓ) (G : ℕ → Distribution p.d → ℝ≥0∞),
        (∀ i ∈ I.filter (fun i => color i = cc), Measurable[restrictionSigma id (Wb i)] (G i)) →
        (∫⁻ ω, ∏ i ∈ I.filter (fun i => color i = cc), G i ω ∂(i11Law p)) ≤
          ∏ i ∈ I.filter (fun i => color i = cc),
            (∫⁻ ω, (G i ω) ^ (2 : ℝ) ∂(i11Law p)) ^ (1 / (2 : ℝ)) := by
      intro I cc G hG
      have hfeq : I.filter (fun i => color i = cc) = I.filter (fun i => i % ℓ = (cc : ℕ)) :=
        Finset.filter_congr (fun i _ => by simp [color, Fin.ext_iff])
      rw [hfeq] at hG ⊢
      exact hblk (i11Law p) id hh x' (fun _ => x') ρc hρpos ℓ hℓ
        (fun cc i => S15.chain64_sep hρc (Nat.le_succ Lb) cc i)
        (fun i => by rw [sub_self, norm_zero]; exact mul_nonneg hκc.le (hρpos i).le) Wb hWann I cc
        G hG
    obtain ⟨Y, A, hY0, hA0, -, hYeq, -, hAs, hbound⟩ :=
      S15.capped_envelope_chain_density_intrinsic_of_cap (μ := i11Law p) (p := 2) (a := a)
        (δ := 1 / 384) (κV := κV) (Mt := Mt) (b := b₀) (Cinit := Cinit)
        (fun k => restrictionSigma id (Wb k))
        (fun k => restrictionSigma_le_ambient hh.measurable (Wb k)) hℓ color (by norm_num) ha
        hblock ev hev (i11Metric D) ξ ε₁ avg c' hc'
        (fun k => S15.annulusBox x' (ρc (k + 1)) (ρc k)) U
        (fun k => HigherDimLFPP.DGZ.cbox x' (ρc (k + 1)))
        (fun k => HigherDimLFPP.DGZ.obox x' (ρc k))
        (fun k => S15.isCompact_annulusBox x' (ρc (k + 1)) (ρc k))
        (fun k => HigherDimLFPP.DGZ.isClosed_cbox x' (ρc (k + 1)))
        (fun k => HigherDimLFPP.DGZ.isOpen_obox x' (ρc k)) F hF hloc Yret hdom hretM hb₀ hbcap
        Rr hRm hR0 hVlocal hgauss A₀ hA₀ hA₀0 hinit
    -- the retained cores are a.s. finite, so the cores are a.s. the `ofReal` of `Y`
    have hfin : ∀ k, ∀ᵐ ω ∂(i11Law p), Yret k ω < ∞ := by
      intro k
      refine ae_lt_top' (hYretm k) (ne_top_of_le_ne_top hM₁.ne ?_)
      simpa using hret1 k
    have hall : ∀ᵐ ω ∂(i11Law p), ∀ k, ENNReal.ofReal (Y (k + 1) ω) =
        S15.localCoreExcess (S15.localRho (i11Metric D ω) (U k))
          (S15.annulusBox x' (ρc (k + 1)) (ρc k))
          (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) (HigherDimLFPP.DGZ.obox x' (ρc k)) ε₁
          (c' k * Real.exp (ξ * avg k ω)) := by
      rw [ae_all_iff]
      intro k
      filter_upwards [hYeq k, hfin k] with ω h1 h2
      exact h1.resolve_right h2.ne
    -- the window lies below the window level, and the chain reaches its bottom
    set m : ℤ := ⌈Real.logb 64 (ε ^ 2 * R)⌉ with hm
    have hWIcc := HigherDimLQGMetric.s4c_scaleWin_eq_Icc hε hR
    have hWlt : ∀ j ∈ W, j + s < j₀ := by
      intro j hj
      have h1 : (64 : ℝ) ^ j ≤ ε * R := hj.2
      have h64s : (64 : ℝ) ^ (j + (s : ℤ)) = (64 : ℝ) ^ j * 64 ^ s := by
        rw [zpow_add₀ (by norm_num : (64 : ℝ) ≠ 0), zpow_natCast]
      have h2 : ε * R * 64 ^ s < (64 : ℝ) ^ j₀ := by
        calc ε * R * 64 ^ s < ε₂ * R * 64 ^ s :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hsmall hR) (by positivity)
          _ = R / 64 ^ (N + 3) := by
              rw [hε₂, pow_add]; field_simp
          _ ≤ R / 64 ^ (N + 1) := by
              exact div_le_div_of_nonneg_left hR.le (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by omega))
          _ < _ := hj₀lt
      have h3 : (64 : ℝ) ^ (j + (s : ℤ)) < (64 : ℝ) ^ j₀ := by
        rw [h64s]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right h1 (by positivity)) h2
      exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 64)).mp h3
    have hWge : ∀ j ∈ W, m ≤ j := by
      intro j hj
      have hj' : j ∈ scaleWin ε R := hj
      rw [hWIcc] at hj'
      exact hj'.1
    set n₂ : ℕ := (j₀ - m).toNat with hn₂
    set kOf : ℤ → ℕ := fun j => (j₀ - 1 - (s : ℤ) - j).toNat with hkOf
    have hinj : Set.InjOn kOf W := by
      intro j hj j' hj' hjj
      have h1 := hWlt j hj
      have h2 := hWlt j' hj'
      simp only [kOf] at hjj
      omega
    have hkn : ∀ j ∈ W, kOf j < n₂ := by
      intro j hj
      have h1 := hWlt j hj
      have h2 := hWge j hj
      simp only [kOf, n₂]
      omega
    -- counting: `|W| ≤ n₂ ≤ 4 |W|`
    have hWn₂ : W.ncard ≤ n₂ := by
      have hss : W ⊆ Set.Icc m (j₀ - 1) := fun j hj => ⟨hWge j hj, by have := hWlt j hj; omega⟩
      refine (Set.ncard_le_ncard hss (Set.finite_Icc _ _)).trans ?_
      rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
      simp only [n₂]
      omega
    set L : ℝ := Real.logb 64 ε⁻¹ with hL
    have hL3 : 3 < L := by
      have hi : (64 : ℝ) ^ 3 < ε⁻¹ := by
        rw [lt_inv_comm₀ (by positivity) hε]
        calc ε < ε₂ := hsmall
          _ ≤ 1 / 64 ^ 3 := by
              rw [hε₂]
              exact one_div_le_one_div_of_le (by positivity)
                (pow_le_pow_right₀ (by norm_num) (by omega))
          _ = ((64 : ℝ) ^ 3)⁻¹ := one_div _
      have := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 64) (by positivity) hi
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at this
      rw [hL]; push_cast at this; linarith
    have hn₂L : (n₂ : ℝ) ≤ 2 * L := by
      have hj₀r : (j₀ : ℝ) ≤ Real.logb 64 R - N := by
        rw [hj₀]; unfold t18MesoLevel; push_cast
        linarith [Int.floor_le (Real.logb 64 R)]
      have hmr : Real.logb 64 R - 2 * L ≤ (m : ℝ) := by
        have h1 : Real.logb 64 (ε ^ 2 * R) = Real.logb 64 R - 2 * L := by
          rw [Real.logb_mul (by positivity) hR.ne', Real.logb_pow, hL, Real.logb_inv]
          push_cast; ring
        rw [← h1, hm]
        exact Int.le_ceil _
      rcases le_or_gt (j₀ - m) 0 with h | h
      · have h0 : n₂ = 0 := by simp only [n₂]; omega
        rw [h0]; push_cast; linarith
      · have h1 : ((n₂ : ℤ) : ℝ) = ((j₀ - m : ℤ) : ℝ) := by
          rw [hn₂, Int.toNat_of_nonneg h.le]
        push_cast at h1
        have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
        linarith
    have hn : 32 * (1 / 96 : ℝ) * n₂ ≤ (W.ncard : ℝ) := by
      have := hWcount
      linarith
    -- the envelope at a window level from the chain at its index
    have hq0 : 0 ≤ εc / (1 + εc) := by positivity
    have hrad : ∀ k : ℕ, (4 : ℝ) * 64 ^ (j₀ - (k : ℤ) - 1) = ρc (k + 1) := fun k => by
      rw [hρc]; congr 2; push_cast; ring
    have hupos : ∀ (ω : Distribution p.d) (r : ℝ), 0 < r → 0 < i11RawUnit p c r x' ω :=
      fun ω r hr => mul_pos (hcpos r hr) (Real.exp_pos _)
    have hwpos : ∀ k ω, 0 < c' k * Real.exp (ξ * avg k ω) :=
      fun k ω => mul_pos (hc' k) (Real.exp_pos _)
    have himp : ∀ (ω : Distribution p.d) (j : ℤ), j ∈ W →
        (A (kOf j + 1) ω ≤ Real.exp (b₀ + a) - 1 ∧ ∀ z : Space p.d,
          cubicalRadius (z - x') < 1 * (ρc (kOf j + 1) / 4) →
            v (kOf j + 1) ω ≤ Ku * i11RawUnit p cd (ρc (kOf j + 1) / 4) z ω) →
        ((∀ k, ENNReal.ofReal (Y (k + 1) ω) =
          S15.localCoreExcess (S15.localRho (i11Metric D ω) (U k))
            (S15.annulusBox x' (ρc (k + 1)) (ρc k))
            (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) (HigherDimLFPP.DGZ.obox x' (ρc k)) ε₁
            (c' k * Real.exp (ξ * avg k ω))) →
          o9pcEnvSite p D c εc (Ku * cap) R ω x' j₀ (j + s)) := by
      intro ω j hjW hcg hωG
      unfold o9pcEnvSite
      intro z hz
      obtain ⟨hAcap, hug⟩ := hcg
      have hjlt := hWlt j hjW
      have hnk : (j₀ - (j + (s : ℤ))).toNat = kOf j + 1 := by simp only [kOf]; omega
      unfold o9pcChainSum
      rw [hnk]
      refine le_trans (Finset.sum_le_sum (g := fun k => ENNReal.ofReal ((εc / (1 + εc)) ^
        (kOf j + 1 - 1 - k) * ((c' k * Real.exp (ξ * avg k ω)) * Y (k + 1) ω))) fun k _ => ?_) ?_
      · rw [hrad k, ← hρc k]
        exact o15ex_term_le (i11Metric D ω) (o15ex_annulus_subset hρpos hρle hmarg hcl k) (hKU k)
          hε₁c _ hq0 (hupos ω _ (by positivity)) (hwpos k ω) (hωG k)
      have hsum := ENNReal.ofReal_sum_of_nonneg (s := Finset.range (kOf j + 1))
        (f := fun k => (εc / (1 + εc)) ^ (kOf j + 1 - 1 - k) *
          ((c' k * Real.exp (ξ * avg k ω)) * Y (k + 1) ω))
        (fun k _ => mul_nonneg (pow_nonneg hq0 _) (mul_nonneg (hwpos k ω).le (hY0 _ _)))
      rw [← hsum]
      refine ENNReal.ofReal_le_ofReal ((o15ex_env_sum_le hq0 hqa.le
        (fun k => c' k * Real.exp (ξ * avg k ω)) (fun k => v k ω) (fun k => Rr k ω)
        (fun k => Y k ω) (fun k => A k ω) (fun k => hvu k ω) (fun k => hv0 k ω) (fun k => hY0 k ω)
        (fun k => hA0 k ω) (fun k => hvR k ω) (fun k => hAs ω k) (kOf j + 1)).trans ?_)
      have hρn : ρc (kOf j + 1) / 4 = (64 : ℝ) ^ (j + (s : ℤ)) := by
        rw [hρc]
        have : j₀ - ((kOf j + 1 : ℕ) : ℤ) = j + (s : ℤ) := by simp only [kOf]; omega
        rw [this]; ring
      have hv := hug z (by rw [hρn, one_mul]; exact hz)
      rw [hρn] at hv
      have hsu : i11RawUnit p cd ((64 : ℝ) ^ (j + (s : ℤ))) z ω =
          i11RawUnit p c ((64 : ℝ) ^ (j + (s : ℤ))) z ω := by
        simp only [i11RawUnit]; rw [hcd _ (zpow_pos (by norm_num) _)]
      rw [hsu] at hv
      have hs0 : 0 ≤ i11RawUnit p c ((64 : ℝ) ^ (j + (s : ℤ))) z ω :=
        (mul_pos (hcpos _ (zpow_pos (by norm_num) _)) (Real.exp_pos _)).le
      calc v (kOf j + 1) ω * A (kOf j + 1) ω
          ≤ (Ku * i11RawUnit p c ((64 : ℝ) ^ (j + (s : ℤ))) z ω) * cap :=
            mul_le_mul hv hAcap (hA0 _ _) (mul_nonneg hKu.le hs0)
        _ = Ku * cap * i11RawUnit p c ((64 : ℝ) ^ (j + (s : ℤ))) z ω := by ring
    -- window failures → chain failures → envelope or unit failures
    have hsub2 := o9pc_window_bad32
      (good := fun ω j => (∀ k, ENNReal.ofReal (Y (k + 1) ω) =
          S15.localCoreExcess (S15.localRho (i11Metric D ω) (U k))
            (S15.annulusBox x' (ρc (k + 1)) (ρc k))
            (HigherDimLFPP.DGZ.cbox x' (ρc (k + 1))) (HigherDimLFPP.DGZ.obox x' (ρc k)) ε₁
            (c' k * Real.exp (ξ * avg k ω))) →
          o9pcEnvSite p D c εc (Ku * cap) R ω x' j₀ (j + s))
      (chainGood := fun ω k => A (k + 1) ω ≤ Real.exp (b₀ + a) - 1 ∧ ∀ z : Space p.d,
          cubicalRadius (z - x') < 1 * (ρc (k + 1) / 4) →
            v (k + 1) ω ≤ Ku * i11RawUnit p cd (ρc (k + 1) / 4) z ω)
      (W := W) kOf hinj n₂ hkn himp hn
    set S1 : Set (Distribution p.d) := {ω | (1 / 384 : ℝ) * n₂ < (((Finset.range n₂).filter
      (fun k => Real.exp (b₀ + a) - 1 < A (k + 1) ω)).card : ℝ)} with hS1
    set S2 : Set (Distribution p.d) := {ω | (1 / 128 : ℝ) * n₂ < (((Finset.range n₂).filter
      (fun k => ¬ ∀ z : Space p.d, cubicalRadius (z - x') < 1 * (ρc (k + 1) / 4) →
        v (k + 1) ω ≤ Ku * i11RawUnit p cd (ρc (k + 1) / 4) z ω)).card : ℝ)} with hS2
    refine le_trans (measure_mono_ae ?_) (le_trans (measure_mono
      ((hsub2.trans ?_ : _ ⊆ S1 ∪ S2))) ?_)
    · filter_upwards [hall] with ω hωG hω
      refine fun hle => hω (le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_ ?_)) hle)
      · intro j hj
        exact ⟨hj.1, fun h => hj.2 (h hωG)⟩
      · exact hWfin.subset fun j hj => hj.1
    · intro ω hω
      simp only [mem_ofPred_eq] at hω
      rcases o9pc_split_count n₂ (fun k => A (k + 1) ω) _ _ (δ₁ := 1 / 384) (δ₂ := 1 / 128)
        (by norm_num) hω with h | h
      · exact Or.inl h
      · exact Or.inr h
    · calc i11Law p (S1 ∪ S2) ≤ i11Law p S1 + i11Law p S2 := measure_union_le _ _
        _ ≤ ENNReal.ofReal (Cg * Real.exp (-B₀ * n₂)) +
            ENNReal.ofReal (Cu * Real.exp (-B₀ * n₂)) := by
          refine add_le_add ((hbound n₂).trans ?_) (hunit n₂)
          rw [hCg, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hCfin]
          have hle : -(a * (1 / 384) - (κV + 1) / 3) * (n₂ : ℝ) ≤ -B₀ * n₂ := by
            have := mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg n₂ : (0 : ℝ) ≤ n₂)
            linarith
          exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr hle))
            bot_le
        _ = ENNReal.ofReal ((Cg + Cu) * Real.exp (-B₀ * n₂)) := by
          rw [← ENNReal.ofReal_add (by positivity) (mul_nonneg hCu (Real.exp_pos _).le), add_mul]
        _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hWr : (W.ncard : ℝ) ≤ n₂ := by exact_mod_cast hWn₂
          have h1 : Real.exp (-B₀ * n₂) ≤ Real.exp (-B₀ * W.ncard) :=
            Real.exp_le_exp.mpr (by nlinarith)
          exact mul_le_mul (le_max_left _ _) h1 (Real.exp_pos _).le
            ((add_nonneg hCg0 hCu).trans (le_max_left _ _))
  · -- large `ε`: the window is short and the bound is trivial
    push Not at hsmall
    have hWle : (W.ncard : ℝ) ≤ N₀ := by
      have h1 := S15.ncard_scaleWin_le hε (by linarith) hR
      have h2 : Real.logb 64 ε⁻¹ ≤ N + 3 + s := by
        have hi : ε⁻¹ ≤ (64 : ℝ) ^ (N + 3 + s) := by
          rw [inv_le_comm₀ hε (by positivity)]
          simpa [hε₂, one_div] using hsmall
        calc Real.logb 64 ε⁻¹ ≤ Real.logb 64 ((64 : ℝ) ^ (N + 3 + s)) :=
              Real.logb_le_logb_of_le (by norm_num) (inv_pos.mpr hε) hi
          _ = N + 3 + s := by
              rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num)]; push_cast; ring
      rw [hN₀]; linarith
    calc i11Law p _ ≤ 1 := prob_le_one
      _ = ENNReal.ofReal (Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) *
            Real.exp (B₀ * (W.ncard - N₀))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          ring_nf
          simp
      _ ≤ ENNReal.ofReal (max (Cg + Cu) (Real.exp (B₀ * N₀)) * Real.exp (-B₀ * W.ncard)) := by
          apply ENNReal.ofReal_le_ofReal
          have h3 : Real.exp (B₀ * (W.ncard - N₀)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hB₀pos.le (by linarith))
          have h4 : 0 ≤ Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) := by positivity
          calc Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) * Real.exp (B₀ * (W.ncard - N₀))
              ≤ Real.exp (B₀ * N₀) * Real.exp (-B₀ * W.ncard) * 1 :=
                mul_le_mul_of_nonneg_left h3 h4
            _ ≤ _ := by
                rw [mul_one]
                exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le

/-! ## The union over the grid of centres -/

open Classical in
/-- **The event's bound from the per-centre bound** (`o15ex_chainBound_of_perCentre` ported): the
union over the `≤ 11^d ε^{−2d}` grid centres of `t18ChainGridD`. -/
theorem o9pc_bound_of_perCentre {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AHc : ℝ)
    (N s : ℕ) (Cc : ℝ)
    (hpc : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε < 1 / 64 →
      ∀ x' : Space p.d, R ≤ cubicalRadius x' → cubicalRadius x' ≤ 2 * R →
      i11Law p {ω | ¬ 32 * {j ∈ scaleWin ε R |
          ¬ o9pcEnvSite p D c εc AHc R ω x' (t18MesoLevel R N) (j + s)}.ncard ≤
            (scaleWin ε R).ncard} ≤
        ENNReal.ofReal (Cc * Real.exp (-(2 * p.d * Real.log 64 + 1) * (scaleWin ε R).ncard))) :
    ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
      (i11Law p).real (o9pcEvent p D c εc AHc N s ε R) ≤ pUp / 192 := by
  intro pUp hpUp
  set B : ℝ := 2 * p.d * Real.log 64 + 1 with hB
  have hlog64 : 0 < Real.log 64 := Real.log_pos (by norm_num)
  set K : ℝ := 11 ^ p.d * Real.exp (2 * p.d * Real.log 64) * max Cc 0 with hK
  have hK0 : 0 ≤ K := by positivity
  have h192 : 0 ≤ 192 * K / pUp := by positivity
  set T : ℝ := Real.log (192 * K / pUp + 1) with hT
  have hT0 : 0 ≤ T := Real.log_nonneg (by linarith)
  have hKT : K * Real.exp (-T) ≤ pUp / 192 := by
    rw [Real.exp_neg, hT, Real.exp_log (by linarith), ← div_eq_mul_inv,
      div_le_div_iff₀ (by linarith) (by norm_num)]
    have : (192 * K / pUp + 1) * pUp = 192 * K + pUp := by field_simp
    nlinarith
  refine ⟨Real.exp (-(T + 1) * Real.log 64), Real.exp_pos _, fun ε hε R hR => ?_⟩
  obtain ⟨hε0, hεlt⟩ := hε
  have hε64 : ε < 1 / 64 := by
    calc ε < Real.exp (-(T + 1) * Real.log 64) := hεlt
      _ ≤ Real.exp (-Real.log 64) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 / 64 := by rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]
  set W := scaleWin ε R with hW
  have hWT : T ≤ W.ncard := by
    have hcount := HigherDimLQGMetric.s4c_scaleWin_count hε0 hε64 hR
    have : T + 1 < Real.logb 64 ε⁻¹ := by
      rw [Real.logb, Real.log_inv, lt_div_iff₀ hlog64]
      have := Real.log_lt_log hε0 hεlt
      rw [Real.log_exp] at this
      linarith
    linarith
  set u : ℝ := ε ^ 2 * R / 2 with hu
  have hu0 : 0 < u := by positivity
  set M : ℕ := ⌈2 * R / u⌉₊ with hM
  set G := (gridIndex p.d M).filter (fun k => R ≤ cubicalRadius (gridPoint u k) ∧
    cubicalRadius (gridPoint u k) ≤ 2 * R) with hG
  have hsub : o9pcEvent p D c εc AHc N s ε R ⊆ ⋃ k ∈ G, {ω | ¬ 32 * {j ∈ W |
      ¬ o9pcEnvSite p D c εc AHc R ω (gridPoint u k) (t18MesoLevel R N) (j + s)}.ncard ≤
        W.ncard} := by
    intro ω hω
    simp only [o9pcEvent, mem_ofPred_eq, not_forall] at hω
    obtain ⟨x', hx', hbad⟩ := hω
    obtain ⟨⟨k, rfl⟩, h1, h2⟩ := hx'
    simp only [mem_iUnion]
    refine ⟨k, ?_, hbad⟩
    rw [hG, Finset.mem_filter]
    exact ⟨o15ex_gridIndex_mem hu0 h2, h1, h2⟩
  have hcard : (G.card : ℝ) ≤ 11 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
    have hGc : (G.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ p.d := by
      rw [← gridIndex_card]
      exact_mod_cast Finset.card_filter_le _ _
    have hε1' : 1 ≤ (ε⁻¹) ^ 2 := by
      have : 1 ≤ ε⁻¹ := by rw [one_le_inv₀ hε0]; linarith
      nlinarith
    have h2M : 2 * (M : ℝ) + 1 ≤ 11 * (ε⁻¹) ^ 2 := by
      have hM2 : (M : ℝ) ≤ 2 * R / u + 1 := by
        rw [hM]; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * R / u by positivity)]
      have hRu : 2 * R / u = 4 * (ε⁻¹) ^ 2 := by
        rw [hu]; field_simp; ring
      rw [hRu] at hM2
      linarith
    have hinv := inv_le_exp_scaleWin hε0 hε64 hR
    have hpow : ((ε⁻¹) ^ 2) ^ p.d ≤ Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
      have h1 : (ε⁻¹) ^ 2 ≤ Real.exp ((W.ncard + 1) * Real.log 64) ^ 2 :=
        pow_le_pow_left₀ (inv_pos.mpr hε0).le hinv 2
      have h2 := pow_le_pow_left₀ (by positivity) h1 p.d
      calc ((ε⁻¹) ^ 2) ^ p.d ≤ (Real.exp ((W.ncard + 1) * Real.log 64) ^ 2) ^ p.d := h2
        _ = Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) := by
            rw [← pow_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc (G.card : ℝ) ≤ (2 * (M : ℝ) + 1) ^ p.d := hGc
      _ ≤ (11 * (ε⁻¹) ^ 2) ^ p.d := pow_le_pow_left₀ (by positivity) h2M p.d
      _ = 11 ^ p.d * ((ε⁻¹) ^ 2) ^ p.d := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by positivity)
  have hmeas : i11Law p (o9pcEvent p D c εc AHc N s ε R) ≤
      ENNReal.ofReal (K * Real.exp (-(W.ncard : ℝ))) := by
    calc i11Law p (o9pcEvent p D c εc AHc N s ε R) ≤ i11Law p (⋃ k ∈ G, _) := measure_mono hsub
      _ ≤ ∑ k ∈ G, i11Law p _ := measure_biUnion_finset_le G _
      _ ≤ ∑ k ∈ G, ENNReal.ofReal (max Cc 0 * Real.exp (-B * W.ncard)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [hG, Finset.mem_filter] at hk
          refine (hpc R hR ε hε0 hε64 (gridPoint u k) hk.2.1 hk.2.2).trans ?_
          exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.exp_pos _).le)
      _ = ENNReal.ofReal (G.card * (max Cc 0 * Real.exp (-B * W.ncard))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          have hX : 0 ≤ max Cc 0 * Real.exp (-B * W.ncard) :=
            mul_nonneg (le_max_right _ _) (Real.exp_pos _).le
          calc (G.card : ℝ) * (max Cc 0 * Real.exp (-B * W.ncard))
              ≤ 11 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                  (max Cc 0 * Real.exp (-B * W.ncard)) := mul_le_mul_of_nonneg_right hcard hX
            _ = K * Real.exp (-(W.ncard : ℝ)) := by
                have : Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                    Real.exp (-B * W.ncard) =
                    Real.exp (2 * p.d * Real.log 64) * Real.exp (-(W.ncard : ℝ)) := by
                  rw [← Real.exp_add, ← Real.exp_add, hB]; congr 1; ring
                calc 11 ^ p.d * Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                      (max Cc 0 * Real.exp (-B * W.ncard))
                    = 11 ^ p.d * max Cc 0 * (Real.exp (2 * p.d * ((W.ncard + 1) * Real.log 64)) *
                      Real.exp (-B * W.ncard)) := by ring
                  _ = _ := by rw [this, hK]; ring
  have hfin : K * Real.exp (-(W.ncard : ℝ)) ≤ pUp / 192 :=
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK0).trans hKT
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hmeas.trans (ENNReal.ofReal_le_ofReal hfin))

/-! ## The bound from `0 < Q p`, at the mesoscopic depth -/

/-- **The site-unit chain bound at a fixed depth** (from O15-Ex's chain data `o15ex_denseData`). -/
theorem o9pc_chainBound (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {c : ℝ → ℝ} (hc : I11RescalingProfile p D c) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ N : ℕ, p.d + 1 ≤ N → ∀ s : ℕ, ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
          (i11Law p).real (o9pcEvent p D c εc AHc N s ε R) ≤ pUp / 192 := by
  obtain ⟨εc₀, hεc₀, H⟩ := o9pc_perCentre D c (o15exPos c) (fun r hr => (hc r hr).1)
    (fun r hr => o15exPos_eq hc hr) _ (s21_lscCode_ev_lsc p.d) (o15ex_denseData p hQ hD hDpre hc)
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨AHc, hAHc, fun N hN s => ?_⟩
  obtain ⟨Cc, hCc⟩ := H N hN s
  exact o9pc_bound_of_perCentre D c εc AHc N s Cc hCc

/-- **O9-PC with a level shift `s`** at §L2's mesoscopic depth `c7Nν ε ν`: `εc₀`, then `AHc`, then
`ε₀` (the minimum of the fixed-depth `ε₀` at depth `d + 1` and `64^{−(d+1)/ν}`). -/
theorem o9pc_holds_shift (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {cD : ℝ → ℝ} (hcD : I11RescalingProfile p D cD) (s : ℕ) {ν : ℝ}
    (hν : 0 < ν) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (o9pcEvent p D cD εc AHc (c7Nν ε ν) s ε R) ≤ pUp / 192 := by
  obtain ⟨εc₀, hεc₀, H⟩ := o9pc_chainBound p hQ hD hDpre hcD
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨AHc, hAHc, fun pUp hpUp => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H (p.d + 1) le_rfl s pUp hpUp
  set ε₁ : ℝ := Real.exp (-(((p.d + 1 : ℕ) : ℝ) / ν) * Real.log 64) with hε₁
  refine ⟨min ε₀ ε₁, lt_min hε₀ (Real.exp_pos _), fun ε hε R hR => ?_⟩
  have hN : p.d + 1 ≤ c7Nν ε ν :=
    o9nu_depth_ge hν (p.d + 1) hε.1 (lt_of_lt_of_le hε.2 (min_le_right _ _))
  exact le_trans (measureReal_mono (o9pc_event_anti D cD εc AHc hN s hε.1 hR))
    (H ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩ R hR)

/-- **O9-PC** (ruling Q67's per-centre route; QAUDIT-9 §K″2 item 5b replaced): with probability
`≥ 1 − pUp/192`, every finest-grid centre `y` of `t18ChainGridD p ε R` (band `R ≤ |y|_∞ ≤ 2R`, which
contains `11R/8 ≤ |y|_∞ ≤ 13R/8`) has at most `1/32` of the window's levels `J` at which the chain sum
at `y` (top `t18MesoLevel R (c7Nν ε ν)`) exceeds `AHc` times the unit `s_{64^J}(z)` at some `z` within
`64^J` of `y`. At `D`'s own profile, constants in `T18F4O9PtC7`'s order. -/
def T18F4O9PCC7 (p : Parameters) : Prop :=
  0 < Q p → ∀ {D : Rule p}, Canonical p D → PreStrong p D → ∀ cD : ℝ → ℝ,
    I11RescalingProfile p D cD → ∀ ν : ℝ, 0 < ν → ν < 1 →
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (o9pcEvent p D cD εc AHc (c7Nν ε ν) 0 ε R) ≤ pUp / 192

/-- **O9-PC PROVED** (`T18F4O9PCC7`), from `0 < Q p` alone. -/
theorem o9pc_holds (p : Parameters) : T18F4O9PCC7 p := by
  intro hQ D hD hDpre cD hcD ν hν _hν1
  exact o9pc_holds_shift p hQ hD hDpre hcD 0 hν

/-- **O9-PC, label form** (`s = 1`): at most `1/32` of the window's levels `j` fail the site-unit
envelope at the label level `j + 1`. -/
theorem o9pc_holds_label (p : Parameters) (hQ : 0 < Q p) {D : Rule p} (hD : Canonical p D)
    (hDpre : PreStrong p D) {cD : ℝ → ℝ} (hcD : I11RescalingProfile p D cD) {ν : ℝ} (hν : 0 < ν) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (o9pcEvent p D cD εc AHc (c7Nν ε ν) 1 ε R) ≤ pUp / 192 :=
  o9pc_holds_shift p hQ hD hDpre hcD 1 hν

/-! ## The consumer form at a label -/

/-- **The label's chain environment at the nearby grid centre** (deterministic): if the site-unit
envelope holds at the grid centre `y` at the label level `j + 1`, `y` is within `ε²R/4` of the path
point `x`, the label's site `g` is within `64^{j+1}/2` of `x`, and `ε²R ≤ 64^j`, then the chain sum
at `y` is at most `AH` times the label site's own unit `s_{64^{j+1}}(g)`, and the label's box
`|w − g|_∞ ≤ 3·64^{j+1}` lies in the innermost hole `obox y (4·64^{j+1})` (`o9pt_label_in_hole`). -/
theorem o9pc_label_env {p : Parameters} {D : Rule p} {c : ℝ → ℝ} {εc AH R ε : ℝ}
    {h : Distribution p.d} {x y g : Space p.d} {j₀ j : ℤ}
    (H : o9pcEnvSite p D c εc AH R h y j₀ (j + 1))
    (hxy : cubicalRadius (x - y) ≤ ε ^ 2 * R / 4)
    (hgx : cubicalRadius (g - x) < (64 : ℝ) ^ (j + 1) / 2) (hwin : ε ^ 2 * R ≤ (64 : ℝ) ^ j) :
    o9pcChainSum p D c εc R h y j₀ (j + 1) ≤
        ENNReal.ofReal (AH * i11RawUnit p c ((64 : ℝ) ^ (j + 1)) g h) ∧
      ∀ w : Space p.d, cubicalRadius (w - g) ≤ 3 * (64 : ℝ) ^ (j + 1) →
        cubicalRadius (w - y) < 4 * (64 : ℝ) ^ (j + 1) := by
  obtain ⟨hgy, hbox⟩ := o9pt_label_in_hole hxy hgx hwin
  exact ⟨H g hgy, hbox⟩

/-- **The site-unit envelope transfers between profiles** (as `c7r2_chainEnv_transfer`): the chain
sum does not depend on the profile, and the site unit grows by at most `Kc` when `cD ≤ Kc·c`. -/
theorem o9pc_envSite_transfer {p : Parameters} (D : Rule p) {c cD : ℝ → ℝ} {Kc : ℝ}
    (hc : ∀ r, 0 < r → 0 < c r) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hK : ∀ r, 0 < r → cD r ≤ Kc * c r) {εc AHc : ℝ} (hεc : 0 ≤ εc) (hAHc : 0 ≤ AHc)
    (R : ℝ) (h : Distribution p.d) (y : Space p.d) (j₀ J : ℤ)
    (H : o9pcEnvSite p D cD εc AHc R h y j₀ J) : o9pcEnvSite p D c εc (Kc * AHc) R h y j₀ J := by
  intro z hz
  have hsame : o9pcChainSum p D c εc R h y j₀ J = o9pcChainSum p D cD εc R h y j₀ J := by
    unfold o9pcChainSum
    refine Finset.sum_congr rfl fun k _ => ?_
    have hq : 0 ≤ (εc / (1 + εc)) ^ ((j₀ - J).toNat - 1 - k) := pow_nonneg (by positivity) _
    have hpow : (0 : ℝ) < (64 : ℝ) ^ (j₀ - k - 1) := zpow_pos (by norm_num) _
    rw [c7r2_chainTerm_eq _ _ _ _ _ hq (c7r2_unit_pos hc hpow y h),
      c7r2_chainTerm_eq _ _ _ _ _ hq (c7r2_unit_pos hcD hpow y h)]
  rw [hsame]
  refine (H z hz).trans (ENNReal.ofReal_le_ofReal ?_)
  have hpowJ : (0 : ℝ) < (64 : ℝ) ^ J := zpow_pos (by norm_num) _
  have hu : i11RawUnit p cD ((64 : ℝ) ^ J) z h ≤ Kc * i11RawUnit p c ((64 : ℝ) ^ J) z h := by
    unfold i11RawUnit
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK _ hpowJ) (Real.exp_pos _).le
  calc AHc * i11RawUnit p cD ((64 : ℝ) ^ J) z h
      ≤ AHc * (Kc * i11RawUnit p c ((64 : ℝ) ^ J) z h) := mul_le_mul_of_nonneg_left hu hAHc
    _ = Kc * AHc * i11RawUnit p c ((64 : ℝ) ^ J) z h := by ring

/-- **The per-centre event transfers between profiles** (failing at `c` with `Kc·AHc` implies failing
at `cD` with `AHc`). -/
theorem o9pc_event_transfer {p : Parameters} (D : Rule p) {c cD : ℝ → ℝ} {Kc : ℝ}
    (hc : ∀ r, 0 < r → 0 < c r) (hcD : ∀ r, 0 < r → 0 < cD r)
    (hK : ∀ r, 0 < r → cD r ≤ Kc * c r) {εc AHc : ℝ} (hεc : 0 ≤ εc) (hAHc : 0 ≤ AHc) (N s : ℕ)
    {ε R : ℝ} (hε : 0 < ε) (hR : 0 < R) :
    o9pcEvent p D c εc (Kc * AHc) N s ε R ⊆ o9pcEvent p D cD εc AHc N s ε R := by
  intro h hh hgood
  apply hh
  intro y hy
  refine le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_
    ((s4c_scaleWin_finite hε hR).subset fun j hj => hj.1))) (hgood y hy)
  intro j ⟨hj, hbad⟩
  exact ⟨hj, fun H => hbad (o9pc_envSite_transfer D hc hcD hK hεc hAHc R h y _ _ H)⟩

/-- **O9-PC at the record's profile** (`E`'s profile `c`, through the proved bridge
`c7r_profileBridge_holds`, `AHc ↦ Kc·AHc`), any level shift `s`. -/
theorem o9pc_holds_E (p : Parameters) (hQ : 0 < Q p) {D E : Rule p}
    (hD : Canonical p D) (hDpre : PreStrong p D) (hE : Canonical p E) (hEpre : PreStrong p E)
    {c : ℝ → ℝ} (hc : I11RescalingProfile p E c) (s : ℕ) {ν : ℝ} (hν : 0 < ν) :
    ∃ εc₀ : ℝ, 0 < εc₀ ∧ ∀ εc : ℝ, 0 < εc → εc ≤ εc₀ → ∃ AHc : ℝ, 0 ≤ AHc ∧
      ∀ pUp : ℝ, 0 < pUp → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε ∈ Ioo 0 ε₀, ∀ R : ℝ, 0 < R →
        (i11Law p).real (o9pcEvent p D c εc AHc (c7Nν ε ν) s ε R) ≤ pUp / 192 := by
  obtain ⟨cD, hcD, Kc, hKc1, hKc⟩ := c7r_profileBridge_holds p hQ hD hDpre hE hEpre c hc
  obtain ⟨εc₀, hεc₀, H⟩ := o9pc_holds_shift p hQ hD hDpre hcD s hν
  refine ⟨εc₀, hεc₀, fun εc hεc hεc₀' => ?_⟩
  obtain ⟨AHc, hAHc, H⟩ := H εc hεc hεc₀'
  refine ⟨Kc * AHc, mul_nonneg (by linarith) hAHc, fun pUp hpUp => ?_⟩
  obtain ⟨ε₀, hε₀, H⟩ := H pUp hpUp
  refine ⟨ε₀, hε₀, fun ε hε R hR => ?_⟩
  exact le_trans (measureReal_mono (o9pc_event_transfer D (fun r hr => (hc r hr).1)
    (fun r hr => (hcD r hr).1) (fun r hr => (hKc r hr).1) hεc.le hAHc _ s hε.1 hR))
    (H ε hε R hR)

/-- **The label's environment read at a nearby grid centre** (the `Env` of `c7r2_labelGeometryEnv` for
the per-centre route): for a site `g` in the band `9R/8 ≤ |g|_∞ ≤ 15R/8`, some grid centre `y` of
`t18ChainGridD` has `|g − y|_∞ < 64^J` (so the label's `3·64^J`-box lies in `obox y (4·64^J)`) and the
chain sum at `y` down to level `J` is at most `AH` times `g`'s own unit `s_{64^J}(g)`. Vacuous off the
band. -/
def o9pcLabelEnv (p : Parameters) (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) (N : ℕ) (ε R : ℝ)
    (h : Distribution p.d) (g : Space p.d) (J : ℤ) : Prop :=
  9 * R / 8 ≤ cubicalRadius g → cubicalRadius g ≤ 15 * R / 8 →
    ∃ y ∈ t18ChainGridD p ε R, cubicalRadius (g - y) < (64 : ℝ) ^ J ∧
      o9pcChainSum p D c εc R h y (t18MesoLevel R N) J ≤
        ENNReal.ofReal (AH * i11RawUnit p c ((64 : ℝ) ^ J) g h)

/-- **`c7r2_labelGeometryEnv`'s `hchainPt` off the O9-PC event** (deterministic): outside
`o9pcEvent … N 1 ε R`, for any working predicate whose label sites are within `64^j/2` of the working
site, every point `x` of `K_{0,R}` has at most `1/32` of the window's levels with a nearby working site
whose label site lacks `o9pcLabelEnv` at level `j + 1`. Points away from the band are vacuous; a point
near the band reads all its levels at one grid centre within `ε²R/4`. -/
theorem o9pc_hchainPt {p : Parameters} (D : Rule p) (c : ℝ → ℝ) (εc AH : ℝ) (N : ℕ) {ε R : ℝ}
    (hε : 0 < ε) (hε16 : ε ≤ 1 / 16) (hR : 0 < R) (h : Distribution p.d)
    (hgood : h ∉ o9pcEvent p D c εc AH N 1 ε R)
    (Work : Space p.d → ℤ → Prop) (gOf : ℤ → Space p.d → Space p.d)
    (hnear : ∀ z j, Work z j → cubicalRadius (z - gOf j z) ≤ (64 : ℝ) ^ j / 2) :
    ∀ x ∈ cappedConstraint (0 : Space p.d) R,
      32 * {j ∈ scaleWin ε R | ¬ ∀ z : Space p.d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 →
        Work z j → o9pcLabelEnv p D c εc AH N ε R h (gOf j z) (j + 1)}.ncard ≤
        (scaleWin ε R).ncard := by
  intro x hx
  have hWfin := s4c_scaleWin_finite hε hR
  have hcr : ∀ a : Space p.d, cubicalRadius (a - 0) = cubicalRadius a := fun a => by rw [sub_zero]
  have hεR : ε * R ≤ R / 16 := by nlinarith
  -- the label site is within `64^j` of `x`
  have hgx : ∀ j ∈ scaleWin ε R, ∀ z, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 → Work z j →
      cubicalRadius (gOf j z - x) < (64 : ℝ) ^ j := by
    intro j _ z hz hw
    have h1 := cubicalRadius_sub_le (gOf j z) z x
    have h2 := hnear z j hw
    have h3 : cubicalRadius (gOf j z - z) = cubicalRadius (z - gOf j z) := cubicalRadius_sub_comm _ _
    have h4 : cubicalRadius (z - x) = cubicalRadius (x - z) := cubicalRadius_sub_comm _ _
    linarith
  by_cases hband : 17 * R / 16 ≤ cubicalRadius x ∧ cubicalRadius x ≤ 31 * R / 16
  · -- one grid centre near `x`
    have hu0 : 0 < ε ^ 2 * R / 2 := by positivity
    obtain ⟨k, -, hxk⟩ := exists_gridPoint_near (B := cubicalRadius x) hu0 le_rfl
    set y := gridPoint (ε ^ 2 * R / 2) k with hy
    have hε2 : ε ^ 2 * R ≤ R / 256 := by
      have : ε ^ 2 ≤ 1 / 256 := by nlinarith
      nlinarith
    have hyG : y ∈ t18ChainGridD p ε R := by
      refine ⟨⟨k, rfl⟩, ?_, ?_⟩
      · have h1 := cubicalRadius_sub_le x y 0
        rw [hcr, hcr] at h1
        linarith [hband.1]
      · have h1 := cubicalRadius_sub_le y x 0
        rw [hcr, hcr, cubicalRadius_sub_comm] at h1
        linarith [hband.2]
    have hy32 := (by
      by_contra hc
      exact hgood (fun H => hc (H y hyG)) :
      32 * {j ∈ scaleWin ε R | ¬ o9pcEnvSite p D c εc AH R h y (t18MesoLevel R N)
        (j + ((1 : ℕ) : ℤ))}.ncard ≤ (scaleWin ε R).ncard)
    refine le_trans (Nat.mul_le_mul_left 32 (Set.ncard_le_ncard ?_
      (hWfin.subset fun j hj => hj.1))) hy32
    intro j ⟨hj, hbad⟩
    refine ⟨hj, fun Hy => hbad fun z hz hw _ _ => ⟨y, hyG, ?_, ?_⟩⟩
    · have h1 := cubicalRadius_sub_le (gOf j z) x y
      have h2 := hgx j hj z hz hw
      have h3 : ε ^ 2 * R ≤ (64 : ℝ) ^ j := hj.1
      have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
        rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
      rw [h64]
      linarith
    · have hgy : cubicalRadius (gOf j z - y) < (64 : ℝ) ^ (j + 1) := by
        have h1 := cubicalRadius_sub_le (gOf j z) x y
        have h2 := hgx j hj z hz hw
        have h3 : ε ^ 2 * R ≤ (64 : ℝ) ^ j := hj.1
        have h64 : (64 : ℝ) ^ (j + 1) = 64 * (64 : ℝ) ^ j := by
          rw [zpow_add_one₀ (by norm_num : (64 : ℝ) ≠ 0)]; ring
        rw [h64]
        linarith
      have := Hy (gOf j z) (by push_cast; exact hgy)
      push_cast at this
      exact this
  · -- away from the band every label site is off the band `[9R/8, 15R/8]`
    have hempty : {j ∈ scaleWin ε R | ¬ ∀ z : Space p.d, cubicalRadius (x - z) < (64 : ℝ) ^ j / 2 →
        Work z j → o9pcLabelEnv p D c εc AH N ε R h (gOf j z) (j + 1)} = ∅ := by
      ext j
      simp only [mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro hj z hz hw hg1 hg2
      exfalso
      have h2 := hgx j hj z hz hw
      have hjR : (64 : ℝ) ^ j ≤ R / 16 := hj.2.trans hεR
      have h5 := cubicalRadius_sub_le (gOf j z) x 0
      have h6 := cubicalRadius_sub_le x (gOf j z) 0
      rw [hcr, hcr] at h5 h6
      rw [cubicalRadius_sub_comm] at h6
      rcases not_and_or.mp hband with hb | hb <;> push Not at hb <;> linarith
    rw [hempty, Set.ncard_empty]
    exact Nat.zero_le _

end PositiveQMetric

end

#print axioms PositiveQMetric.o9pc_envSite_self
#print axioms PositiveQMetric.o9pc_envSite_mono_top
#print axioms PositiveQMetric.o9pc_event_anti
#print axioms PositiveQMetric.o9pc_window_bad32
#print axioms PositiveQMetric.o9pc_split_count
#print axioms PositiveQMetric.o9pc_perCentre
#print axioms PositiveQMetric.o9pc_bound_of_perCentre
#print axioms PositiveQMetric.o9pc_chainBound
#print axioms PositiveQMetric.o9pc_holds_shift
#print axioms PositiveQMetric.o9pc_holds
#print axioms PositiveQMetric.o9pc_holds_label
#print axioms PositiveQMetric.o9pc_label_env
#print axioms PositiveQMetric.o9pc_envSite_transfer
#print axioms PositiveQMetric.o9pc_event_transfer
#print axioms PositiveQMetric.o9pc_holds_E
#print axioms PositiveQMetric.o9pc_hchainPt
