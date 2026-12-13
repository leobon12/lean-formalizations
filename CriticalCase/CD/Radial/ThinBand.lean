import CriticalCase.CD.Radial.Interfaces
import CriticalCase.CD.Radial.BuffersPlug
import CriticalCase.CD.Radial.OccupationPlug
import CriticalCase.CD.Radial.Stationary
import ConformalDimension.Radial.PB11Main

/-!
# R10: Proposition 4.6 at `a = 0` — absence of many thin bands (packet P-CD-R10)

Source: CD = `source/conformal-dimension-2026-11-23.txt`, Proposition 4.6 (statement l. 689–700, proof l. 701–746);
blueprint `blueprint/CD-R.md` §R10; plan `planning/PACKETS-CD.md`, card R10; subcritical template ConformalDimension
`Radial/PB11Main`, `PB11Events`, `PB11Asymp` (twins) and `PB11Core`, `PB11Scale`, `PB11Tools` (reused verbatim).

**Early start** (plan rule D-6, ruling CR16). The headline is delivered under the distinct name `thinBand_crit_of`;
no node is marked closed and `thinBand_crit` itself is not stated. The predecessors the proof consumes have landed
and are used directly (ruling CR17): R6's `measure_short_buffers_le_crit` (`BuffersPlug.lean`), R7's
`lintegral_exp_occupation_le_crit` (`OccupationPlug.lean`) and R12a's interface twins (`Interfaces.lean`). So
`thinBand_crit_of` carries no hypothesis beyond those of the plan headline (verbatim). R8b and R9 enter only through
the headline's own hypotheses `hMB`, `hEnv`. CR-A and R12a's headline are not used. R1's `ae_critGood_critLaw` and
R2d's clock lemmas `Stationary.*` are used directly.

**Abstract marks (ruling CR21).** The probabilistic core (`scale_occupation_ge`, `cover_occ`, the failure bounds,
`thinBand_obstruction_core`, `thinBand_core`) does not mention any interface definition. It is stated for an
abstract mark process `mk : ℝ → envSpace d → ℝ≥0∞` and an abstract envelope `Renv : envSpace d → ℝ → ℝ≥0∞`; it uses
`mk` only through the (M3) link and Lemma 4.3, and `Renv` only through Prop 4.4. The interface forms at the end
instantiate `mk = Marks.envMark L 0 γ ξ`, `Renv = envR L 0 γ ξ`. When R12a restates the twins with `critMark`
(CR21), re-instantiate with the new mark and envelope; the core is unchanged.

**One obstruction for all perturbations.** `thinBand_obstruction_core` gives, for each `n` and `R₀`, one measurable
set of environments with `P_*`-probability `≤ Cα^{Bn}`. Almost surely it contains the thin-band event of every proper
length metric `M` that is `Λ`-comparable to `J₀⁻¹D'`, hence of `D_{F+f}` for every (possibly random) `|f| ≤ L_f`.

**Route** (CD-R R10: PB11 with three changes). Scales `R_j = R₀α^j` at `u`-times `û_j = c₀ − jh`
(`c₀ = ξ⁻¹ log R₀`, `h = K/ξ`, `K = log(1/α)`), points `uPt c₀ h s j = û_j + sh`, `ε = min(ζ/12, 1/12)`. A scale is
*good* if (i) `R(u_j^±) ≤ e^{εK}` (envelope), (ii) both paddings `[u^{−−}, u^−]`, `[u^+, u^{++}]` have physical
duration `≥ c_E + 8`, (iii) the marks are `≤ e^{εK}` on `t(I_j)`, `I_j = [u_j^{−−}, u_j^{++}]`. At a good scale a thin
band forces the occupation bound (4.12) (`scale_occupation_ge`, new, deterministic):
`∫_{I_j} 1{Y_u ≤ r_K} du ≥ c e^{−4εK}`, `r_K = (ΛC₀/ξ²) e^{−(ζ−4ε)K}`, `c = (b₂ − b₁)/(Λξ)`: every contributing thin
cell has `Y ≤ r_K` on its `u`-image and cost `U_k ≤ ΛEξ e^{ξu^{++}} · |u(cell)|` (mean value theorem for `J` and
`1 − x⁻¹ ≤ log x`), and the cells' `u`-images are disjoint inside `I_j`. If `≥ δn` scales are thin, then `≥ δn/8`
envelope failures at `u^−` or at `u^+`, or `≥ δn/8` short left or right paddings, or `≥ δn/4` mark exceedances, or
`≥ δn/4` occupation events (`cover_occ`). Rates: envelope by Prop 4.4(a) (`hEnv.1`), paddings by R6 (no range
event: (4.2') has a linear rate for every `B'`), marks by Lemma 4.3 (`hMB`), occupation by R7 and the exponential
Markov inequality with `v = 1/(2β)`, `β = C' r_K (1 + log(1/r_K))` (instead of the paper's `v = r_K^{−1/2}`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped ENNReal NNReal

/-! ### The deterministic heart: a thin band at a good scale forces occupation near zero -/

namespace CriticalCase.CD.Radial.ThinBand

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Radial.PB11 (uPt uPt_le_uPt uPt_succ_le isBounded_pt_thinSet lowMark_le_mul)

variable {d : ℕ}

/-- The cell `(k − 1 + Θ, k + Θ]` of physical times with `⌈t − Θ⌉ = k`. -/
theorem ceil_eq_of_mem_cell {Θ t : ℝ} {k : ℤ} (h1 : (k : ℝ) - 1 + Θ < t) (h2 : t ≤ k + Θ) : ⌈t - Θ⌉ = k := by
  rw [Int.ceil_eq_iff]
  constructor <;> linarith

/-- **`J`-increments against `u`-increments** on `critGood`: `J_b − J_a ≤ ξ J_b (u(b) − u(a))` for `a ≤ b`
(`u(b) − u(a) = ξ⁻¹ log(J_b/J_a)` and `1 − x⁻¹ ≤ log x`). -/
theorem jInt_sub_le {ξ : ℝ} (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (a b : ℝ) :
    jInt ξ ω b - jInt ξ ω a ≤ ξ * jInt ξ ω b * (uClock ξ 0 ω b - uClock ξ 0 ω a) := by
  have hJa := jInt_pos_crit hω a
  have hJb := jInt_pos_crit hω b
  have hJ0 := jInt_pos_crit hω 0
  have hu : uClock ξ 0 ω b - uClock ξ 0 ω a = ξ⁻¹ * Real.log (jInt ξ ω b / jInt ξ ω a) := by
    rw [uClock_of_mem hω.1.1, uClock_of_mem hω.1.1, ← mul_sub, Real.log_div hJb.ne' hJ0.ne',
      Real.log_div hJa.ne' hJ0.ne', Real.log_div hJb.ne' hJa.ne']
    ring
  rw [hu]
  have hlog := Real.one_sub_inv_le_log_of_pos (div_pos hJb hJa)
  rw [inv_div] at hlog
  have e : ξ * jInt ξ ω b * (ξ⁻¹ * Real.log (jInt ξ ω b / jInt ξ ω a)) =
      jInt ξ ω b * Real.log (jInt ξ ω b / jInt ξ ω a) := by
    field_simp
  rw [e]
  have h2 : jInt ξ ω b * (1 - jInt ξ ω a / jInt ξ ω b) = jInt ξ ω b - jInt ξ ω a := by
    field_simp
  rw [← h2]
  exact mul_le_mul_of_nonneg_left hlog hJb.le

/-- `e^{ξ u(t)} = J_t / J_0` on `critGood`. -/
theorem exp_uClock {ξ : ℝ} (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) (t : ℝ) :
    Real.exp (ξ * uClock ξ 0 ω t) * jInt ξ ω 0 = jInt ξ ω t := by
  have h := Stationary.jInt_tClock hξ hω (uClock ξ 0 ω t)
  rw [Stationary.tClock_uClock hξ hω] at h
  rw [h]

/-- **A thin band at a good scale forces occupation near zero** (deterministic core of (4.12), cell-counting form;
twin of PB11's `thinBand_window_bound`, CD l. 713–725). Let `ω ∈ critGood`, `J₀ = J(0)`, `M` a proper length metric
with `J₀ M ∈ [Λ⁻¹, Λ] · D''` and `D''` carrying the (M3) link to the marks `mk`. If the hull spheres of `M` with radii
in `(b₁R, b₂R)` lie in the annulus `e^{t₁ − c_E} ≤ |x| < e^{t₂ + c_E}`, the physical window `[t(v₁), t(v₂)]` contains
`[t₁ − c_E − 8, t₂ + c_E + 8]`, the marks are `≤ E` on it, `EΛΔ ≤ ξ² e^{ξv₁} r`, and `M` has a thin band at scale `R`
(`diam_M Σ_v ≤ Δ` for a.e. `v ∈ [b₁R, b₂R]`), then `(b₂ − b₁)R ≤ ΛEξ e^{ξv₂} ∫_{v₁}^{v₂} 1{Y_v ≤ r} dv`.
Proof: PA-1's (2.6) (`Hull.thinBand_count`) with the thin sets of the cells; a contributing thin cell `k` (anchor
`k + Θ` in the window) has `e^{ξ w(t)} ≤ EΛJ₀Δ` on the cell (`M3_lowMark`), hence `Y ≤ r` on its `u`-image
`(u(k − 1 + Θ), u(k + Θ)]`, and cost `U_k ≤ (ΛE/J₀) e^{ξ w(t_*)} = (ΛE/J₀)(J_{k+Θ} − J_{k−1+Θ}) ≤ ΛEξ e^{ξ v₂}
|u-image|` (`M3_thin`, mean value theorem, `jInt_sub_le`); the `u`-images of distinct cells are disjoint and lie in
`(v₁, v₂]`. -/
theorem thinBand_window_occ (hd : 2 ≤ d) {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space]
    (hD'' : D''.IsLength) {ξ : ℝ} (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hw1 : ∀ x y, jInt ξ ω 0 * M.1 (x, y) ≤ Λ * D''.1 (x, y))
    (hw2 : ∀ x y, D''.1 (x, y) ≤ Λ * (jInt ξ ω 0 * M.1 (x, y)))
    {Θ : ℝ} {mk : ℝ → ℝ≥0∞} (hmk : ∀ t, mk t = Marks.cellMark D'' Θ ⌈t - Θ⌉ (-ξ * ω.1 t))
    {R b₁ b₂ Δ E cE t₁ t₂ v₁ v₂ r : ℝ} (hR : 0 < R) (hb₁ : 0 < b₁) (hb : b₁ < b₂) (hE : 0 ≤ E)
    (hlow : ∀ x : Rd d, b₁ * R < Hull.escLevel M (cocompact (Rd d)) 0 x → Real.exp (t₁ - cE) ≤ ‖x‖)
    (hhigh : ∀ x : Rd d, Hull.escLevel M (cocompact (Rd d)) 0 x < b₂ * R → ‖x‖ < Real.exp (t₂ + cE))
    (hv₁ : tClock ξ 0 ω v₁ ≤ t₁ - (cE + 8)) (hv₂ : t₂ + (cE + 8) ≤ tClock ξ 0 ω v₂)
    (hmark : ∀ t, tClock ξ 0 ω v₁ ≤ t → t ≤ tClock ξ 0 ω v₂ → mk t ≤ ENNReal.ofReal E)
    (hr : E * Λ * Δ ≤ ξ ^ 2 * Real.exp (ξ * v₁) * r)
    (hthin : volume (Icc (b₁ * R) (b₂ * R) ∩ Hull.bigSphereRadii M 0 Δ) = 0) :
    (b₂ - b₁) * R ≤ Λ * E * ξ * Real.exp (ξ * v₂) *
      ∫ v in v₁..v₂, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω v) := by
  classical
  set J₀ := jInt ξ ω 0 with hJ₀
  have hJ0 : 0 < J₀ := jInt_pos_crit hω 0
  set P : ℤ → Set (Rd d) := fun k => Marks.thinSet D'' Θ k with hPdef
  set U : ℤ → ℝ := fun k => Hull.dDiam M (P k) with hUdef
  set ℓ : ℤ → ℝ := fun k => Hull.lowMark M 0 (Marks.physR Θ k / 2) (2 * Marks.physR Θ (k + 2)) with hℓdef
  have hsub : ∀ k, ∀ x ∈ P k, Marks.physR Θ k / 2 ≤ ‖x‖ ∧ ‖x‖ ≤ 2 * Marks.physR Θ (k + 2) := by
    intro k x hx
    have h := Marks.thinSet_subset hd hD'' Θ k hx
    have h1 : Marks.physR Θ k / 2 ≤ ‖x - 0‖ := h.1
    have h2 : ‖x - 0‖ ≤ 2 * Marks.physR Θ (k + 2) := h.2
    rw [sub_zero] at h1 h2
    exact ⟨h1, h2⟩
  have hP : ∀ k, IsPreconnected (P k) := Marks.isPreconnected_thinSet hd hD'' Θ
  have hU : ∀ k, ∀ x ∈ P k, ∀ y ∈ P k, M.1 (x, y) ≤ U k := fun k x hx y hy =>
    Hull.metric_le_dDiam M (isBounded_pt_thinSet hd M hD'' Θ k) hx hy
  have hℓ : ∀ k v, 0 < v → (P k ∩ Hull.hullSphere M 0 v).Nonempty →
      ℓ k ≤ Hull.dDiam M (Hull.hullSphere M 0 v) := by
    intro k v hv hne
    exact Hull.le_dDiam_hullSphere_of_subset_shell hM (by have := Marks.physR_pos Θ k; positivity)
      (fun x hx => by rw [sub_zero]; exact hsub k x hx) le_rfl hv hne
  have he1 : (2 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have hsmall : ∀ δ > 0, ∃ k, ∀ x ∈ P k, ‖x - 0‖ < δ := by
    intro δ hδ
    refine ⟨⌊Real.log (δ / 2) - Θ⌋ - 7, fun x hx => ?_⟩
    rw [sub_zero]
    refine (hsub _ x hx).2.trans_lt ?_
    rw [Marks.physR]
    have hk : (((⌊Real.log (δ / 2) - Θ⌋ - 7 + 2 : ℤ)) : ℝ) + (Θ + 4) < Real.log (δ / 2) := by
      push_cast; linarith [Int.floor_le (Real.log (δ / 2) - Θ)]
    have := Real.exp_lt_exp.2 hk
    rw [Real.exp_log (by positivity)] at this
    linarith
  have hlarge : ∀ R', ∃ k, ∀ x ∈ P k, R' < ‖x - 0‖ := by
    intro R'
    refine ⟨⌈Real.log (2 * (|R'| + 1)) - Θ⌉, fun x hx => ?_⟩
    rw [sub_zero]
    refine lt_of_lt_of_le ?_ (hsub _ x hx).1
    rw [Marks.physR]
    have hk : Real.log (2 * (|R'| + 1)) < ((⌈Real.log (2 * (|R'| + 1)) - Θ⌉ : ℤ) : ℝ) + (Θ + 4) := by
      linarith [Int.le_ceil (Real.log (2 * (|R'| + 1)) - Θ)]
    have := Real.exp_lt_exp.2 hk
    rw [Real.exp_log (by positivity)] at this
    linarith [le_abs_self R']
  have hcov : Ioo (b₁ * R) (b₂ * R) ⊆ ⋃ k, Hull.escLevel M (cocompact (Rd d)) 0 '' P k := by
    refine Subset.trans ?_ (Hull.Ioi_subset_iUnion_image_escLevel hM hP
      (Marks.thinSet_inter_succ_nonempty hd hD'' Θ) hsmall hlarge)
    intro v hv
    exact (mul_pos hb₁ hR).trans hv.1
  have hΔ' : ∀ᵐ v ∂volume, v ∈ Ioo (b₁ * R) (b₂ * R) → Hull.dDiam M (Hull.hullSphere M 0 v) ≤ Δ := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hthin] with v hv hvI
    by_contra hcon
    exact hv ⟨Ioo_subset_Icc_self hvI, lt_of_not_ge hcon⟩
  have key := Hull.thinBand_count hM (c := 0) (P := P) (U := U) (ℓ := ℓ) (mul_pos hb₁ hR).le hP hU hℓ hcov hΔ'
  -- the window of relevant cells
  set Pc := cE + 7 with hPc
  set W : Finset ℤ := Finset.Icc ⌈t₁ - Pc - Θ⌉ ⌊t₂ + Pc - Θ⌋ with hW
  -- a contributing cell lies in the window
  have hwin : ∀ k : ℤ, 0 < volume (Hull.escLevel M (cocompact (Rd d)) 0 '' P k ∩ Ioo (b₁ * R) (b₂ * R)) →
      t₁ - Pc < (k : ℝ) + Θ ∧ (k : ℝ) + Θ < t₂ + Pc := by
    intro k hc
    obtain ⟨v, ⟨x, hxP, hxv⟩, hvI⟩ := nonempty_of_measure_ne_zero hc.ne'
    have hx1 : Real.exp (t₁ - cE) ≤ ‖x‖ := hlow x (hxv ▸ hvI.1)
    have hx2 : ‖x‖ < Real.exp (t₂ + cE) := hhigh x (hxv ▸ hvI.2)
    obtain ⟨hxa, hxb⟩ := hsub k x hxP
    constructor
    · have h3 : Real.exp (t₁ - cE) < Real.exp ((k : ℝ) + Θ + 7) := by
        calc Real.exp (t₁ - cE) ≤ ‖x‖ := hx1
          _ ≤ 2 * Marks.physR Θ (k + 2) := hxb
          _ < Real.exp 1 * Marks.physR Θ (k + 2) := mul_lt_mul_of_pos_right he1 (Marks.physR_pos Θ _)
          _ = Real.exp ((k : ℝ) + Θ + 7) := by rw [Marks.physR, ← Real.exp_add]; push_cast; ring_nf
      have := Real.exp_lt_exp.1 h3
      linarith
    · have h3 : Real.exp ((k : ℝ) + Θ + 4) < Real.exp (t₂ + cE + 1) := by
        calc Real.exp ((k : ℝ) + Θ + 4) = Marks.physR Θ k := by rw [Marks.physR]; ring_nf
          _ ≤ 2 * ‖x‖ := by linarith
          _ < 2 * Real.exp (t₂ + cE) := by linarith
          _ < Real.exp 1 * Real.exp (t₂ + cE) := mul_lt_mul_of_pos_right he1 (Real.exp_pos _)
          _ = Real.exp (t₂ + cE + 1) := by rw [← Real.exp_add]; ring_nf
      have := Real.exp_lt_exp.1 h3
      linarith
  -- the cells of the window lie in the physical window `[t(v₁), t(v₂)]`
  have hWcell : ∀ k ∈ W, tClock ξ 0 ω v₁ ≤ (k : ℝ) - 1 + Θ ∧ (k : ℝ) + Θ ≤ tClock ξ 0 ω v₂ := by
    intro k hk
    rw [hW, Finset.mem_Icc, Int.ceil_le, Int.le_floor] at hk
    constructor <;> linarith [hk.1, hk.2]
  -- `u`-time objects
  set uc := uClock ξ 0 ω with huc
  have hmono : Monotone uc := (strictMono_uClock_crit hξ hω).monotone
  have hut1 : uc (tClock ξ 0 ω v₁) = v₁ := Stationary.uClock_tClock hξ hω v₁
  have hut2 : uc (tClock ξ 0 ω v₂) = v₂ := Stationary.uClock_tClock hξ hω v₂
  set f : ℝ → ℝ := fun v => (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω v) with hf
  have hfm : Measurable f :=
    (measurable_const.indicator measurableSet_Iic).comp (Stationary.continuous_yProc hξ hω).measurable
  have hf0 : ∀ v, 0 ≤ f v := fun v => Occupation.indR_nonneg r _
  have hfint : ∀ a b : ℝ, IntegrableOn f (Ioc a b) := fun a b =>
    (Occupation.intervalIntegrable_of_bdd hfm (K := 1) (fun s => Occupation.abs_indR_le r _) a b).1
  set I : ℤ → Set ℝ := fun k => Ioc (uc ((k : ℝ) - 1 + Θ)) (uc ((k : ℝ) + Θ)) with hI
  set g : ℤ → ℝ := fun k => ∫ v in I k, f v with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => setIntegral_nonneg measurableSet_Ioc (fun v _ => hf0 v)
  set C := Λ * E * ξ * Real.exp (ξ * v₂) with hC
  have hC0 : 0 ≤ C := by positivity
  -- the per-cell bound
  have hterm : ∀ k : ℤ,
      (if 0 < volume (Hull.escLevel M (cocompact (Rd d)) 0 '' P k ∩ Ioo (b₁ * R) (b₂ * R)) ∧ ℓ k ≤ Δ
        then ENNReal.ofReal (U k) else 0) ≤ if k ∈ W then ENNReal.ofReal (C * g k) else 0 := by
    intro k
    split_ifs with hc hkW hkW
    · refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨hka, hkb⟩ := hWcell k hkW
      set a := (k : ℝ) - 1 + Θ with ha
      set b := (k : ℝ) + Θ with hb'
      have hab : a < b := by rw [ha, hb']; linarith
      have hΔ0 : 0 ≤ Δ := (Hull.lowMark_nonneg (D := M) 0 _ _).trans hc.2
      have hmkc : ∀ t, a < t → t ≤ b → mk t = Marks.cellMark D'' Θ k (-ξ * ω.1 t) := fun t h1 h2 => by
        rw [hmk t, ceil_eq_of_mem_cell h1 h2]
      have hmkE : ∀ t, a < t → t ≤ b → mk t ≤ ENNReal.ofReal E := fun t h1 h2 =>
        hmark t (by linarith) (by linarith)
      -- the lower mark of `D''` on the cell's shell
      have hlow'' : Hull.lowMark D'' 0 (Marks.physR Θ k / 2) (2 * Marks.physR Θ (k + 2)) ≤ Λ * J₀ * Δ := by
        have h1 := lowMark_le_mul (C := Λ * J₀) (by positivity) (fun x y => by rw [mul_assoc]; exact hw2 x y) 0
          (Marks.physR Θ k / 2) (2 * Marks.physR Θ (k + 2))
        exact h1.trans (mul_le_mul_of_nonneg_left hc.2 (by positivity))
      -- `e^{ξ w(t)} ≤ E Λ J₀ Δ` on the cell
      have hZ : ∀ t, a < t → t ≤ b → Real.exp (ξ * ω.1 t) ≤ E * (Λ * J₀ * Δ) := by
        intro t h1 h2
        have h3 := Marks.M3_lowMark (ξ := ξ) hd hD'' (hmkc t h1 h2)
        have h4 : mk t * ENNReal.ofReal (Hull.lowMark D'' 0 (Marks.physR Θ k / 2) (2 * Marks.physR Θ (k + 2))) ≤
            ENNReal.ofReal (E * (Λ * J₀ * Δ)) := by
          rw [ENNReal.ofReal_mul hE]
          exact mul_le_mul' (hmkE t h1 h2) (ENNReal.ofReal_le_ofReal hlow'')
        have h0 : 0 ≤ E * (Λ * J₀ * Δ) := by positivity
        exact (ENNReal.ofReal_le_ofReal_iff h0).1 (h3.trans h4)
      have hr0 : 0 ≤ r := by
        have h1 : 0 ≤ E * Λ * Δ := by positivity
        have h2 : 0 < ξ ^ 2 * Real.exp (ξ * v₁) := by positivity
        by_contra hneg
        push Not at hneg
        nlinarith
      -- `Y ≤ r` on the cell's `u`-image
      have hYr : ∀ v ∈ I k, f v = 1 := by
        intro v hv
        have htv1 : a < tClock ξ 0 ω v := by
          by_contra h
          push Not at h
          exact absurd hv.1 (not_lt.2 ((Stationary.tClock_le_iff hξ hω).1 h))
        have htv2 : tClock ξ 0 ω v ≤ b := (Stationary.tClock_le_iff hξ hω).2 hv.2
        have hv1 : v₁ ≤ v := le_trans (by rw [← hut1]; exact hmono hka) hv.1.le
        have hY : yProc ξ 0 ω v ≤ r := by
          have hZv := hZ _ htv1 htv2
          have hev : Real.exp (ξ * v₁) ≤ Real.exp (ξ * v) := Real.exp_le_exp.2 (by nlinarith)
          rw [yProc, qProc, Stationary.jInt_tClock hξ hω v, div_div, div_le_iff₀ (by positivity)]
          calc Real.exp (ξ * ω.1 (tClock ξ 0 ω v)) ≤ E * (Λ * J₀ * Δ) := hZv
            _ = (E * Λ * Δ) * J₀ := by ring
            _ ≤ (ξ ^ 2 * Real.exp (ξ * v₁) * r) * J₀ := mul_le_mul_of_nonneg_right hr hJ0.le
            _ ≤ r * (Real.exp (ξ * v) * J₀ * ξ ^ 2) := by
                have : ξ ^ 2 * Real.exp (ξ * v₁) * r * J₀ ≤ ξ ^ 2 * Real.exp (ξ * v) * r * J₀ := by
                  gcongr
                linarith
        simp only [hf, Set.indicator_of_mem (show yProc ξ 0 ω v ∈ Iic r from hY), Pi.one_apply]
      have hgk : g k = uc b - uc a := by
        rw [hg]
        simp only
        rw [setIntegral_congr_fun measurableSet_Ioc hYr, setIntegral_const, smul_eq_mul, mul_one,
          Real.volume_real_Ioc_of_le (hmono hab.le)]
      -- the cost of the cell: mean value theorem for `J`
      obtain ⟨tm, htm, hderiv⟩ := exists_hasDerivAt_eq_slope (jInt ξ ω) (fun t => Real.exp (ξ * ω.1 t)) hab
        (Stationary.continuous_jInt hω).continuousOn (fun t _ => Stationary.hasDerivAt_jInt hω t)
      have hba : b - a = 1 := by rw [ha, hb']; ring
      rw [hba, div_one] at hderiv
      have hU' : U k ≤ Λ * E / J₀ * Real.exp (ξ * ω.1 tm) := by
        refine Hull.dDiam_le M (by positivity) fun z hz w hw => ?_
        have h1 := Marks.M3_thin (ξ := ξ) hd hD'' (hmkc tm htm.1 htm.2.le) hz hw
        have h2 : ENNReal.ofReal (Real.exp (ξ * ω.1 tm)) * mk tm ≤
            ENNReal.ofReal (Real.exp (ξ * ω.1 tm) * E) := by
          rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
          exact mul_le_mul' le_rfl (hmkE tm htm.1 htm.2.le)
        have hD : D''.1 (z, w) ≤ Real.exp (ξ * ω.1 tm) * E :=
          (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le hE)).1 (h1.trans h2)
        have h3 : J₀ * M.1 (z, w) ≤ J₀ * (Λ * E / J₀ * Real.exp (ξ * ω.1 tm)) := by
          calc J₀ * M.1 (z, w) ≤ Λ * D''.1 (z, w) := hw1 z w
            _ ≤ Λ * (Real.exp (ξ * ω.1 tm) * E) := mul_le_mul_of_nonneg_left hD hΛ.le
            _ = J₀ * (Λ * E / J₀ * Real.exp (ξ * ω.1 tm)) := by field_simp
        exact le_of_mul_le_mul_left h3 hJ0
      have hJb : jInt ξ ω b ≤ J₀ * Real.exp (ξ * v₂) := by
        rw [← exp_uClock hξ hω b, mul_comm]
        have : uc b ≤ v₂ := by rw [← hut2]; exact hmono hkb
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) hJ0.le
      have hub : 0 ≤ uc b - uc a := sub_nonneg.2 (hmono hab.le)
      calc U k ≤ Λ * E / J₀ * Real.exp (ξ * ω.1 tm) := hU'
        _ = Λ * E / J₀ * (jInt ξ ω b - jInt ξ ω a) := by rw [hderiv]
        _ ≤ Λ * E / J₀ * (ξ * jInt ξ ω b * (uc b - uc a)) :=
            mul_le_mul_of_nonneg_left (jInt_sub_le hξ hω a b) (by positivity)
        _ ≤ Λ * E / J₀ * (ξ * (J₀ * Real.exp (ξ * v₂)) * (uc b - uc a)) := by gcongr
        _ = C * g k := by rw [hgk, hC]; field_simp
    · -- a contributing cell outside the window: impossible
      exfalso
      obtain ⟨hk1, hk2⟩ := hwin k hc.1
      apply hkW
      rw [hW, Finset.mem_Icc, Int.ceil_le, Int.le_floor]
      constructor <;> linarith
    · exact bot_le
    · exact bot_le
  -- summing over the window: the `u`-images are disjoint and lie in `(v₁, v₂]`
  have hsumW : ∑' k : ℤ, (if k ∈ W then ENNReal.ofReal (C * g k) else 0) = ∑ k ∈ W, ENNReal.ofReal (C * g k) := by
    rw [tsum_eq_sum (s := W) (fun k hk => by simp [hk])]
    exact Finset.sum_congr rfl (fun k hk => by simp [hk])
  have hsum_le : ∑ k ∈ W, g k ≤ ∫ v in Ioc v₁ v₂, f v := by
    have hdisj : Set.Pairwise (↑W : Set ℤ) (Function.onFun Disjoint I) := by
      intro k _ k' _ hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 : (k : ℝ) + 1 ≤ k' := by exact_mod_cast h
        exact Set.Ioc_disjoint_Ioc_of_le (hmono (by linarith))
      · have h1 : (k' : ℝ) + 1 ≤ k := by exact_mod_cast h
        exact (Set.Ioc_disjoint_Ioc_of_le (hmono (by linarith))).symm
    rw [← integral_biUnion_finset W (fun k _ => measurableSet_Ioc) hdisj (fun k _ => hfint _ _)]
    refine setIntegral_mono_set (hfint v₁ v₂) (Eventually.of_forall fun v => hf0 v) (Eventually.of_forall ?_)
    intro v hv
    simp only [mem_iUnion] at hv
    obtain ⟨k, hk, hvk⟩ := hv
    obtain ⟨hka, hkb⟩ := hWcell k hk
    exact ⟨lt_of_le_of_lt (by rw [← hut1]; exact hmono hka) hvk.1,
      le_trans hvk.2 (by rw [← hut2]; exact hmono hkb)⟩
  have hmain : ENNReal.ofReal ((b₂ - b₁) * R) ≤ ENNReal.ofReal (C * ∫ v in Ioc v₁ v₂, f v) := by
    refine key.trans ((ENNReal.tsum_le_tsum hterm).trans ?_)
    rw [hsumW, ← ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hC0 (hg0 k)), ← Finset.mul_sum]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsum_le hC0)
  have hpos : 0 < (b₂ - b₁) * R := mul_pos (sub_pos.2 hb) hR
  have hreal : (b₂ - b₁) * R ≤ C * ∫ v in Ioc v₁ v₂, f v :=
    (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg hC0 (setIntegral_nonneg measurableSet_Ioc fun v _ => hf0 v))).1 hmain
  rcases le_or_gt v₁ v₂ with h12 | h12
  · rw [intervalIntegral.integral_of_le h12]
    exact hreal
  · exfalso
    rw [Ioc_eq_empty (not_lt.2 h12.le), Measure.restrict_empty, integral_zero_measure, mul_zero] at hreal
    linarith

/-- **The annulus of the contributing hull spheres** ((H1)/(H2) of the shell localization, CD l. 701–711): with
`e^{ξu₋} E_ε² = R`, `e^{ξu₊} = R E_ε²`, `Λ ≤ b₁E_ε`, `Λb₂ ≤ E_ε` and the envelopes `R(u_±) ≤ E_ε` of the perturbed
metric `M` (`hpert`), points of escape level `> b₁R` lie outside `B(0, e^{t(u₋) − c_E})` and points of escape level
`< b₂R` lie inside `B(0, e^{t(u₊) + c_E})`; i.e. the hull spheres with radii in `(b₁R, b₂R)` lie in the annulus
`e^{t(u₋) − c_E} ≤ |x| < e^{t(u₊) + c_E}` (the paper's `S(t(u⁻)) < b₁R`, `A(t(u⁺)) > b₂R` via (2.5)). -/
theorem shell_annulus_crit {M : ContMetric d} {ξ : ℝ} {ω : envSpace d} {Λ : ℝ} (hΛ : 0 < Λ)
    {Renv : ℝ → ℝ≥0∞} {cE : ℝ}
    (hpert : ∀ u, (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤ ENNReal.ofReal Λ * Renv u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * Renv u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {R b₁ b₂ Eε um up : ℝ} (hR : 0 < R) (hEε : 0 < Eε) (hum : Real.exp (ξ * um) * Eε ^ 2 = R)
    (hup : Real.exp (ξ * up) = R * Eε ^ 2) (hK1 : Λ ≤ b₁ * Eε) (hK2 : Λ * b₂ ≤ Eε)
    (henvm : Renv um ≤ ENNReal.ofReal Eε) (henvp : Renv up ≤ ENNReal.ofReal Eε) :
    (∀ x : Rd d, b₁ * R < Hull.escLevel M (cocompact (Rd d)) 0 x → Real.exp (tClock ξ 0 ω um - cE) ≤ ‖x‖) ∧
      (∀ x : Rd d, Hull.escLevel M (cocompact (Rd d)) 0 x < b₂ * R → ‖x‖ < Real.exp (tClock ξ 0 ω up + cE)) := by
  refine ⟨?_, ?_⟩
  · -- (H1) points with escape level above `b₁R` lie outside `B(0, e^{t(um) − c_E})`
    intro x hx
    by_contra hcon
    push Not at hcon
    set ρ := Λ * Real.exp (ξ * um) * Eε with hρ
    have hρle : ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * um)) * Renv um ≤ ENNReal.ofReal ρ := by
      rw [hρ, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hΛ.le]
      exact mul_le_mul' le_rfl henvm
    have hball := (hpert um).2 ρ hρle
    have hxb : x ∈ Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω um - cE)) := by
      rw [mem_ball_zero_iff]; exact hcon
    have hlev : Hull.escLevel M (cocompact (Rd d)) 0 x ≤ ρ := Hull.mem_hullClosed.1 (hball hxb)
    have hρb : ρ ≤ b₁ * R := by
      have e1 : ρ * Eε = Λ * R := by rw [hρ, ← hum]; ring
      have e2 : Λ * R ≤ b₁ * R * Eε := by nlinarith
      nlinarith
    linarith
  · -- (H2) points with escape level below `b₂R` lie inside `B(0, e^{t(up) + c_E})`
    intro x hx
    by_contra hcon
    push Not at hcon
    have hq : ∀ q : Rd d, ‖x - 0‖ ≤ ‖q - 0‖ → b₂ * R ≤ M.1 (0, q) := by
      intro q hq
      rw [sub_zero, sub_zero] at hq
      have h1 := (hpert up).1 q (hcon.trans hq)
      have h2 : ENNReal.ofReal Λ * Renv up * ENNReal.ofReal (M.1 (0, q)) ≤
          ENNReal.ofReal (Λ * Eε * M.1 (0, q)) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hΛ.le]
        exact mul_le_mul' (mul_le_mul' le_rfl henvp) le_rfl
      have h3 : Real.exp (ξ * up) ≤ Λ * Eε * M.1 (0, q) :=
        (ENNReal.ofReal_le_ofReal_iff (by have := M.nonneg 0 q; positivity)).1 (h1.trans h2)
      rw [hup] at h3
      have h4 : R * Eε ≤ Λ * M.1 (0, q) := by
        have : Eε * (R * Eε) ≤ Eε * (Λ * M.1 (0, q)) := by nlinarith
        exact le_of_mul_le_mul_left this hEε
      have h5 : Λ * (b₂ * R) ≤ Λ * M.1 (0, q) := by nlinarith
      exact le_of_mul_le_mul_left h5 hΛ
    have := Hull.le_escLevel_cocompact M (y := 0) (p := x) (m := b₂ * R) hq
    linarith

/-- **The scale bound, occupation form** (deterministic step of (4.12) at one scale; twin of PB11's
`thinBand_scale_bound`, CD l. 701–725). At a scale `R` with envelope points `u₋ < u₊` (`e^{ξu₋} = R E_ε^{−2}`,
`e^{ξu₊} = R E_ε²`), if (i) `R(u_±) ≤ E_ε`, `Λ ≤ b₁E_ε`, `Λb₂ ≤ E_ε`, (ii) the paddings `[u₋₋, u₋]`, `[u₊, u₊₊]` have
physical durations `≥ c_E + 8`, (iii) the marks are `≤ E_ε` on `t([u₋₋, u₊₊])`, `E_εΛΔ ≤ ξ² e^{ξu₋₋} r`, and `M` has a
thin band at scale `R`, then `(b₂ − b₁)R ≤ ΛE_εξ e^{ξu₊₊} ∫_{u₋₋}^{u₊₊} 1{Y ≤ r}`. (i) places the hull spheres with
radii in `(b₁R, b₂R)` in the annulus `e^{t(u₋) − c_E} ≤ |x| < e^{t(u₊) + c_E}`
(node `cd.prop.4.6#shell-localization`). -/
theorem thinBand_scale_occ (hd : 2 ≤ d) {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space]
    (hD'' : D''.IsLength) {ξ : ℝ} (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hw1 : ∀ x y, jInt ξ ω 0 * M.1 (x, y) ≤ Λ * D''.1 (x, y))
    (hw2 : ∀ x y, D''.1 (x, y) ≤ Λ * (jInt ξ ω 0 * M.1 (x, y)))
    {Θ : ℝ} {mk : ℝ → ℝ≥0∞} (hmk : ∀ t, mk t = Marks.cellMark D'' Θ ⌈t - Θ⌉ (-ξ * ω.1 t))
    {Renv : ℝ → ℝ≥0∞} {cE : ℝ}
    (hpert : ∀ u, (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤ ENNReal.ofReal Λ * Renv u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * Renv u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {R b₁ b₂ Δ Eε um2 um up up2 r : ℝ} (hR : 0 < R) (hb₁ : 0 < b₁) (hb : b₁ < b₂)
    (hEε : 0 < Eε) (hum : Real.exp (ξ * um) * Eε ^ 2 = R) (hup : Real.exp (ξ * up) = R * Eε ^ 2)
    (hK1 : Λ ≤ b₁ * Eε) (hK2 : Λ * b₂ ≤ Eε)
    (henvm : Renv um ≤ ENNReal.ofReal Eε) (henvp : Renv up ≤ ENNReal.ofReal Eε)
    (hpadL : tClock ξ 0 ω um2 ≤ tClock ξ 0 ω um - (cE + 8))
    (hpadR : tClock ξ 0 ω up + (cE + 8) ≤ tClock ξ 0 ω up2)
    (hmarks : ∀ u, um2 ≤ u → u ≤ up2 → mk (tClock ξ 0 ω u) ≤ ENNReal.ofReal Eε)
    (hr : Eε * Λ * Δ ≤ ξ ^ 2 * Real.exp (ξ * um2) * r)
    (hthin : volume (Icc (b₁ * R) (b₂ * R) ∩ Hull.bigSphereRadii M 0 Δ) = 0) :
    (b₂ - b₁) * R ≤ Λ * Eε * ξ * Real.exp (ξ * up2) *
      ∫ v in um2..up2, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω v) := by
  obtain ⟨hlow, hhigh⟩ := shell_annulus_crit hΛ hpert hR hEε hum hup hK1 hK2 henvm henvp
  refine thinBand_window_occ hd hM hD'' hξ hω hΛ hw1 hw2 hmk hR hb₁ hb hEε.le hlow hhigh hpadL hpadR ?_ hr hthin
  -- (H3) the marks on the physical window `[t(um2), t(up2)]`
  intro t ht1 ht2
  have h1 : um2 ≤ uClock ξ 0 ω t := (Stationary.tClock_le_iff hξ hω).1 ht1
  have h2 : uClock ξ 0 ω t ≤ up2 := by
    have := (strictMono_uClock_crit hξ hω).monotone ht2
    rwa [Stationary.uClock_tClock hξ hω] at this
  have := hmarks (uClock ξ 0 ω t) h1 h2
  rwa [Stationary.tClock_uClock hξ hω] at this

/-- **`scale_occupation_ge`: one good thin scale has occupation near zero** (CD (4.12), l. 713–725; node
`cd.prop.4.6#eq4.12`; replaces PB11's `scale_duration_ge`, whose duration route fails at `a = 0`). Per environment
`ω ∈ critGood` with the almost-sure data ((M3) link, Weyl comparison with `Λ`, envelope geometry), if scale `j` is
good (envelopes at `u_j^±`, paddings `≥ c_E + 8`, marks `≤ e^{εK}` on `t(I_j)`) and `M` has a thin band there, then
`∫_{I_j} 1{Y_u ≤ r_K} du ≥ c e^{−4εK}` with `r_K = (ΛC₀/ξ²) e^{−(ζ − 4ε)K}`, `c = (b₂ − b₁)/(Λξ)`,
`I_j = [u_j^{−−}, u_j^{++}]`. -/
theorem scale_occupation_ge [NeZero d] {ξ : ℝ}
    {mk : ℝ → envSpace d → ℝ≥0∞} {Renv : envSpace d → ℝ → ℝ≥0∞} (hd : 2 ≤ d) (hξ : 0 < ξ)
    {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space] (hD'' : D''.IsLength)
    {ω : envSpace d} (hω : ω ∈ critGood d ξ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hw : ∀ x y, jInt ξ ω 0 * M.1 (x, y) ≤ Λ * D''.1 (x, y) ∧ D''.1 (x, y) ≤ Λ * (jInt ξ ω 0 * M.1 (x, y)))
    (hmk : ∀ t, mk t ω =
      Marks.cellMark D'' (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t))
    {cE : ℝ}
    (hpert : ∀ u : ℝ, (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤
            ENNReal.ofReal Λ * Renv ω u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * Renv ω u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {α K ε ζ b₁ b₂ C₀ R₀ : ℝ} (hα : 0 < α) (hαK : α = Real.exp (-K)) (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hC₀ : 0 < C₀) (hR₀ : 0 < R₀)
    (hK1 : Λ ≤ b₁ * Real.exp (ε * K)) (hK2 : Λ * b₂ ≤ Real.exp (ε * K)) {j : ℕ}
    (henvm : ¬ ENNReal.ofReal (Real.exp (ε * K)) <
      Renv ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(2 * ε)) j))
    (henvp : ¬ ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j))
    (hpadL : ¬ tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε) + ε) j) -
      tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) < cE + 8)
    (hpadR : ¬ tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε + ε) j) -
      tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j) < cE + 8)
    (hmarks : ¬ ∃ u ∈ Icc (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) j),
      ENNReal.ofReal (Real.exp (ε * K)) < mk (tClock ξ 0 ω u) ω)
    (hthin : IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)) :
    (b₂ - b₁) / (Λ * ξ) * Real.exp (-(4 * ε * K)) ≤
      ∫ u in (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j)..(uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) j),
        (Iic (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)))).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u) := by
  set c₀ := Real.log R₀ / ξ with hc₀
  set h := K / ξ with hh
  set R := Hull.rScale α R₀ (j : ℤ) with hRdef
  set Eε := Real.exp (ε * K) with hEε
  set r := Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)) with hrdef
  have hR : 0 < R := Hull.rScale_pos hα hR₀ _
  have hRexp : R = Real.exp (Real.log R₀ - j * K) := by
    rw [hRdef, Hull.rScale, Real.exp_sub, Real.exp_log hR₀, hαK, ← Real.exp_mul, Int.cast_natCast,
      div_eq_mul_inv, ← Real.exp_neg]
    ring_nf
  have hξu : ∀ s : ℝ, ξ * uPt c₀ h s j = Real.log R₀ - j * K + s * K := by
    intro s; simp only [uPt, hc₀, hh]; field_simp
  have hexpu : ∀ s : ℝ, Real.exp (ξ * uPt c₀ h s j) = R * Real.exp (s * K) := by
    intro s; rw [hξu, hRexp, ← Real.exp_add]
  have hum : Real.exp (ξ * uPt c₀ h (-(2 * ε)) j) * Eε ^ 2 = R := by
    rw [hexpu, hEε, sq, mul_assoc, ← Real.exp_add, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
  have hup : Real.exp (ξ * uPt c₀ h (2 * ε) j) = R * Eε ^ 2 := by
    rw [hexpu, hEε, sq, ← Real.exp_add]; ring_nf
  have e1 : uPt c₀ h (-(3 * ε) + ε) j = uPt c₀ h (-(2 * ε)) j := by simp only [uPt]; ring
  have e2 : uPt c₀ h (2 * ε + ε) j = uPt c₀ h (3 * ε) j := by simp only [uPt]; ring
  rw [e1] at hpadL
  rw [e2] at hpadR
  have hαζ : α ^ ζ = Real.exp (-(ζ * K)) := by rw [hαK, ← Real.exp_mul]; ring_nf
  have hr : Eε * Λ * (C₀ * α ^ ζ * R) ≤ ξ ^ 2 * Real.exp (ξ * uPt c₀ h (-(3 * ε)) j) * r := by
    refine le_of_eq ?_
    rw [hexpu, hrdef, hαζ, hEε]
    field_simp
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  have hmain := thinBand_scale_occ hd hM hD'' hξ hω hΛ (fun x y => (hw x y).1) (fun x y => (hw x y).2) hmk
    (Renv := Renv ω) hpert (R := R) (Δ := C₀ * α ^ ζ * R) (Eε := Eε)
    (um2 := uPt c₀ h (-(3 * ε)) j) (um := uPt c₀ h (-(2 * ε)) j) (up := uPt c₀ h (2 * ε) j)
    (up2 := uPt c₀ h (3 * ε) j) (r := r) hR hb₁ hb (Real.exp_pos _) hum hup hK1 hK2
    (not_lt.1 henvm) (not_lt.1 henvp) (by linarith [not_lt.1 hpadL]) (by linarith [not_lt.1 hpadR])
    (fun u h1 h2 => not_lt.1 fun hlt => hmarks ⟨u, ⟨h1, h2⟩, hlt⟩) hr hthin
  -- from `(b₂ − b₁)R ≤ ΛE_εξ R e^{3εK} · occ` to the occupation bound
  set X := ∫ u in (uPt c₀ h (-(3 * ε)) j)..(uPt c₀ h (3 * ε) j),
    (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u) with hX
  rw [hexpu] at hmain
  have hpos : 0 < Λ * ξ * Real.exp (4 * ε * K) := by positivity
  have h1 : (b₂ - b₁) * R ≤ (Λ * ξ * Real.exp (4 * ε * K) * X) * R := by
    calc (b₂ - b₁) * R ≤ Λ * Eε * ξ * (R * Real.exp (3 * ε * K)) * X := hmain
      _ = (Λ * ξ * (Eε * Real.exp (3 * ε * K)) * X) * R := by ring
      _ = (Λ * ξ * Real.exp (4 * ε * K) * X) * R := by rw [hEε, ← Real.exp_add]; ring_nf
  have h2 : b₂ - b₁ ≤ Λ * ξ * Real.exp (4 * ε * K) * X := le_of_mul_le_mul_right h1 hR
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < Λ * ξ)]
  have h3 : (b₂ - b₁) * Real.exp (-(4 * ε * K)) ≤ X * (Λ * ξ) := by
    have := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (-(4 * ε * K))).le
    calc (b₂ - b₁) * Real.exp (-(4 * ε * K)) ≤ Λ * ξ * Real.exp (4 * ε * K) * X * Real.exp (-(4 * ε * K)) := this
      _ = X * (Λ * ξ) * (Real.exp (4 * ε * K) * Real.exp (-(4 * ε * K))) := by ring
      _ = X * (Λ * ξ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  exact h3

open Classical in
/-- **The covering at `a = 0`** (per environment `ω ∈ critGood` with the almost-sure data; twin of PB11's
`cover_of_good`, CD l. 740–742; part of node `cd.prop.4.6#f-zero`): if at least `δn` of the scales `j < n` carry a thin
band of `M`, then `≥ δn/8` envelope failures at `u^−` (resp. `u^+`), or `≥ δn/8` short left (resp. right) paddings,
or `≥ δn/4` mark exceedances, or `≥ δn/4` occupation events (4.12). Otherwise more than `δn/4` scales are good and
thin, and each of them satisfies (4.12) (`scale_occupation_ge`). No range event is needed (contrast PB11). -/
theorem cover_occ [NeZero d] {ξ : ℝ}
    {mk : ℝ → envSpace d → ℝ≥0∞} {Renv : envSpace d → ℝ → ℝ≥0∞} (hd : 2 ≤ d) (hξ : 0 < ξ)
    {M D'' : ContMetric d} (hM : M.IsLength) [ProperSpace M.Space] (hD'' : D''.IsLength)
    {ω : envSpace d} (hω : ω ∈ critGood d ξ) {Λ : ℝ} (hΛ : 0 < Λ)
    (hw : ∀ x y, jInt ξ ω 0 * M.1 (x, y) ≤ Λ * D''.1 (x, y) ∧ D''.1 (x, y) ≤ Λ * (jInt ξ ω 0 * M.1 (x, y)))
    (hmk : ∀ t, mk t ω =
      Marks.cellMark D'' (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t))
    {cE : ℝ}
    (hpert : ∀ u : ℝ, (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤
            ENNReal.ofReal Λ * Renv ω u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * Renv ω u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {α K ε ζ b₁ b₂ C₀ R₀ δ : ℝ} (hα : 0 < α) (hαK : α = Real.exp (-K)) (hb₁ : 0 < b₁)
    (hb : b₁ < b₂) (hC₀ : 0 < C₀) (hR₀ : 0 < R₀)
    (hK1 : Λ ≤ b₁ * Real.exp (ε * K)) (hK2 : Λ * b₂ ≤ Real.exp (ε * K)) {n : ℕ}
    (hthin : δ * n ≤ ((Finset.range n).filter fun j : ℕ => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card) :
    δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(2 * ε)) j)).card ∨
      δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j)).card ∨
      δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε) + ε) j) -
            tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) < cE + 8).card ∨
      δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε + ε) j) -
            tClock ξ 0 ω (uPt (Real.log R₀ / ξ) (K / ξ) (2 * ε) j) < cE + 8).card ∨
      δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        ∃ u ∈ Icc (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j) (uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) j),
          ENNReal.ofReal (Real.exp (ε * K)) < mk (tClock ξ 0 ω u) ω).card ∨
      δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
        (b₂ - b₁) / (Λ * ξ) * Real.exp (-(4 * ε * K)) ≤
          ∫ u in (uPt (Real.log R₀ / ξ) (K / ξ) (-(3 * ε)) j)..(uPt (Real.log R₀ / ξ) (K / ξ) (3 * ε) j),
            (Iic (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)))).indicator (1 : ℝ → ℝ)
              (yProc ξ 0 ω u)).card := by
  set c₀ := Real.log R₀ / ξ with hc₀
  set h := K / ξ with hh
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨he1, he2, hs1, hs2, hm, ho⟩ := hcon
  set pE1 : ℕ → Prop := fun j => ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt c₀ h (-(2 * ε)) j)
    with hpE1
  set pE2 : ℕ → Prop := fun j => ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt c₀ h (2 * ε) j)
    with hpE2
  set pL : ℕ → Prop := fun j =>
    tClock ξ 0 ω (uPt c₀ h (-(3 * ε) + ε) j) - tClock ξ 0 ω (uPt c₀ h (-(3 * ε)) j) < cE + 8 with hpL
  set pR : ℕ → Prop := fun j =>
    tClock ξ 0 ω (uPt c₀ h (2 * ε + ε) j) - tClock ξ 0 ω (uPt c₀ h (2 * ε) j) < cE + 8 with hpR
  set pM : ℕ → Prop := fun j => ∃ u ∈ Icc (uPt c₀ h (-(3 * ε)) j) (uPt c₀ h (3 * ε) j),
    ENNReal.ofReal (Real.exp (ε * K)) < mk (tClock ξ 0 ω u) ω with hpM
  set pO : ℕ → Prop := fun j => (b₂ - b₁) / (Λ * ξ) * Real.exp (-(4 * ε * K)) ≤
    ∫ u in (uPt c₀ h (-(3 * ε)) j)..(uPt c₀ h (3 * ε) j),
      (Iic (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)))).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u) with hpO
  set pT : ℕ → Prop := fun j => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ) with hpT
  set gT := (Finset.range n).filter fun j => ¬ pE1 j ∧ ¬ pE2 j ∧ ¬ pL j ∧ ¬ pR j ∧ ¬ pM j ∧ pT j with hgT
  have hsub : (Finset.range n).filter pT ⊆ (Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL ∪ (Finset.range n).filter pR ∪ (Finset.range n).filter pM ∪ gT := by
    intro j hj
    rw [Finset.mem_filter] at hj
    simp only [Finset.mem_union, Finset.mem_filter, hgT]
    by_cases a1 : pE1 j
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨hj.1, a1⟩))))
    by_cases a2 : pE2 j
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨hj.1, a2⟩))))
    by_cases a3 : pL j
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hj.1, a3⟩)))
    by_cases a4 : pR j
    · exact Or.inl (Or.inl (Or.inr ⟨hj.1, a4⟩))
    by_cases a5 : pM j
    · exact Or.inl (Or.inr ⟨hj.1, a5⟩)
    exact Or.inr ⟨hj.1, a1, a2, a3, a4, a5, hj.2⟩
  have hcard : ((Finset.range n).filter pT).card ≤ ((Finset.range n).filter pE1).card +
      ((Finset.range n).filter pE2).card + ((Finset.range n).filter pL).card +
      ((Finset.range n).filter pR).card + ((Finset.range n).filter pM).card + gT.card := by
    have c1 := Finset.card_le_card hsub
    have c2 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL ∪ (Finset.range n).filter pR ∪ (Finset.range n).filter pM) gT
    have c3 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL ∪ (Finset.range n).filter pR) ((Finset.range n).filter pM)
    have c4 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2 ∪
      (Finset.range n).filter pL) ((Finset.range n).filter pR)
    have c5 := Finset.card_union_le ((Finset.range n).filter pE1 ∪ (Finset.range n).filter pE2)
      ((Finset.range n).filter pL)
    have c6 := Finset.card_union_le ((Finset.range n).filter pE1) ((Finset.range n).filter pE2)
    omega
  -- every good thin scale satisfies (4.12)
  have hgO : gT ⊆ (Finset.range n).filter pO := by
    intro j hj
    simp only [hgT, Finset.mem_filter] at hj ⊢
    obtain ⟨hjn, a1, a2, a3, a4, a5, a6⟩ := hj
    exact ⟨hjn, scale_occupation_ge hd hξ hM hD'' hω hΛ hw hmk hpert hα hαK hb₁ hb hC₀ hR₀ hK1 hK2
      a1 a2 a3 a4 a5 a6⟩
  have hgOc := Finset.card_le_card hgO
  have hcardR : (((Finset.range n).filter pT).card : ℝ) ≤ ((Finset.range n).filter pE1).card +
      ((Finset.range n).filter pE2).card + ((Finset.range n).filter pL).card +
      ((Finset.range n).filter pR).card + ((Finset.range n).filter pM).card + gT.card := by
    exact_mod_cast hcard
  have hgOR : (gT.card : ℝ) ≤ ((Finset.range n).filter pO).card := by exact_mod_cast hgOc
  linarith

/-! ### The four failure bounds under `P_* = critLaw` (node `cd.prop.4.6#failure-bounds`, `#occupation-deviation`) -/

open ConformalDimension.Radial.PB11 (measure_real_le_card_filter_le two_pow_mul_pow_le_exp)

open Classical in
/-- **Envelope exceedances** (cause (i); twin of PB11's `measure_env_le` under `critLaw`): Prop 4.4(a) at the points
`v₀ + j'h`, `v₀ = c₀ − nh + sh`, `j' = n − j`, gives `P_*[#{j < n : R(c₀ − jh + sh) > e^{εK}} ≥ δn/8] ≤ C e^{−BnK}`. -/
theorem measure_env_le_crit [NeZero d] {ξ : ℝ} {Renv : envSpace d → ℝ → ℝ≥0∞} (hξ : 0 < ξ) {ε δ B L₀ Cenv : ℝ}
    (hcount : ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
      critLaw d ξ (Field.residualLaw d)
          {ω | δ / 8 * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * ξ * ℓ)) < Renv ω (v₀ + j * ℓ)).card} ≤
        ENNReal.ofReal (Cenv * Real.exp (-(B * ξ * n * ℓ))))
    {K c₀ s : ℝ} (hK : L₀ ≤ K / ξ) {n : ℕ} (hn : 1 ≤ n) :
    critLaw d ξ (Field.residualLaw d)
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt c₀ (K / ξ) s j)).card} ≤
      ENNReal.ofReal (Cenv * Real.exp (-(B * n * K))) := by
  set h := K / ξ with hh
  set v₀ := c₀ - n * h + s * h with hv₀
  have hεK : ε * ξ * h = ε * K := by rw [hh]; field_simp
  have hBK : B * ξ * n * h = B * n * K := by rw [hh]; field_simp
  rw [← hBK]
  refine (measure_mono ?_).trans (hcount h hK n hn v₀)
  intro ω hω
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  have hcard : ((Finset.range n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt c₀ h s j)).card ≤
      ((Finset.Icc 1 n).filter fun j : ℕ =>
        ENNReal.ofReal (Real.exp (ε * ξ * h)) < Renv ω (v₀ + j * h)).card := by
    refine Finset.card_le_card_of_injOn (fun j => n - j) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, Finset.mem_Icc] at hj ⊢
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      have e2 : v₀ + ((n - j : ℕ) : ℝ) * h = uPt c₀ h s j := by
        rw [Nat.cast_sub (by omega), hv₀, uPt]; ring
      rw [hεK, e2]
      exact hj.2
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hj₁ hj₂
      simp only at heq
      omega
  exact_mod_cast hcard

open Classical in
/-- **Mark exceedances** (cause (iii); twin of PB11's `measure_marks_le` under `critLaw`): Lemma 4.3 at `a = 0`
(`A_j = K`, `|I_j| = 6εh`, buffers `h/4`, range `[c₀ − nh, c₀ + h]`, `C₂ = max(1, 8/(δξ))`, exponent
`B' = (4/δ)(B + 1)`) and the union over the `⌈δn/4⌉`-subsets of `[0, n)`. -/
theorem measure_marks_le_crit [NeZero d] {ξ : ℝ} {mk : ℝ → envSpace d → ℝ≥0∞} (hξ : 0 < ξ)
    {ε δ B A₀ Cmk : ℝ} (hε : 0 < ε) (hε12 : ε ≤ 1 / 12) (hδ : 0 < δ) (hB : 0 < B) (hCmk : 0 ≤ Cmk)
    (hmarks : ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
        (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ 6 * ε / ξ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
          c i + 1 / (4 * ξ) * A i ≤ b j - 1 / (4 * ξ) * A j ∨ c j + 1 / (4 * ξ) * A j ≤ b i - 1 / (4 * ξ) * A i) →
        (∀ i ∈ S, u₀ ≤ b i - 1 / (4 * ξ) * A i ∧ c i + 1 / (4 * ξ) * A i ≤ u₀ + U) →
        U ≤ max 1 (8 / (δ * ξ)) * ∑ i ∈ S, A i →
        critLaw d ξ (Field.residualLaw d)
            {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
              ENNReal.ofReal (Real.exp (ε * A i)) < mk (tClock ξ 0 ω u) ω} ≤
          ENNReal.ofReal (Cmk ^ S.card * Real.exp (-(4 / δ * (B + 1) * ∑ i ∈ S, A i))))
    {K c₀ : ℝ} (hK0 : 0 < K) (hKA : A₀ ≤ K)
    (hKC : Cmk * Real.exp (-(4 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)))
    {n : ℕ} (hn : 1 ≤ n) :
    critLaw d ξ (Field.residualLaw d)
        {ω | δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ∃ u ∈ Icc (uPt c₀ (K / ξ) (-(3 * ε)) j) (uPt c₀ (K / ξ) (3 * ε) j),
            ENNReal.ofReal (Real.exp (ε * K)) < mk (tClock ξ 0 ω u) ω).card} ≤
      ENNReal.ofReal (Real.exp (-(B * n * K))) := by
  set h := K / ξ with hh
  have hh0 : 0 < h := div_pos hK0 hξ
  have hq : 1 / (4 * ξ) * K = h / 4 := by rw [hh]; field_simp
  set m := ⌈δ / 4 * n⌉₊ with hmdef
  have hm : δ / 4 * n ≤ m := Nat.le_ceil _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set Q := Cmk * Real.exp (-(4 / δ * (B + 1) * K)) with hQdef
  have hQ : 0 ≤ Q := by positivity
  refine (measure_real_le_card_filter_le _ (Finset.range n) _ (δ / 4 * n) (Q := Q) ?_).trans ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hSn, hScard⟩ := hS
    have hSlt : ∀ i ∈ S, (i : ℝ) + 1 ≤ n := fun i hi => by
      have := Finset.mem_range.1 (hSn hi); exact_mod_cast this
    have key := hmarks S (fun j => uPt c₀ h (-(3 * ε)) j) (fun j => uPt c₀ h (3 * ε) j) (fun _ => K)
      (c₀ - n * h) ((n + 1) * h) ?_ ?_ ?_ ?_ ?_ ?_
    · refine key.trans (le_of_eq ?_)
      rw [Finset.sum_const, hScard, nsmul_eq_mul, hQdef, mul_pow, ← Real.exp_nat_mul]
      congr 2
      ring_nf
    · intro i _
      simp only [uPt]
      nlinarith
    · intro i _
      refine le_of_eq ?_
      simp only [uPt]
      rw [hh]; field_simp; ring
    · intro i _; exact hKA
    · intro i hi j hj hij
      simp only [hq]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · right
        have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        have h1 : ((j : ℝ) - i) * h ≥ h := by nlinarith
        have h2 : ε * h ≤ h / 12 := by nlinarith
        simp only [uPt]
        nlinarith
      · left
        have hij' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        have h1 : ((i : ℝ) - j) * h ≥ h := by nlinarith
        have h2 : ε * h ≤ h / 12 := by nlinarith
        simp only [uPt]
        nlinarith
    · intro i hi
      simp only [hq]
      have hi' := hSlt i hi
      have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have h1 : ((n : ℝ) - i) * h ≥ h := by nlinarith
      have h2 : ε * h ≤ h / 12 := by nlinarith
      have h3 : (0 : ℝ) ≤ i * h := by positivity
      simp only [uPt]
      constructor <;> nlinarith
    · rw [Finset.sum_const, hScard, nsmul_eq_mul]
      have hm' : δ / 4 * n * K ≤ m * K := mul_le_mul_of_nonneg_right hm hK0.le
      calc ((n : ℝ) + 1) * h ≤ 2 * n * h := by nlinarith
        _ = 8 / (δ * ξ) * (δ / 4 * n * K) := by rw [hh]; field_simp; ring
        _ ≤ 8 / (δ * ξ) * (m * K) := mul_le_mul_of_nonneg_left hm' (by positivity)
        _ ≤ max 1 (8 / (δ * ξ)) * (m * K) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
  · rw [Finset.card_range]
    refine ENNReal.ofReal_le_ofReal ((two_pow_mul_pow_le_exp hQ (by positivity) (by positivity) hKC hm).trans
      (le_of_eq ?_))
    congr 1; ring

open Classical in
/-- **Short paddings** (cause (ii); replaces PB11's `measure_short_le`, which needed B3.8 and a range event): R6's
(4.2') with `c₁ = 1`, `A_j = εh`, threshold `P_c`, rate `B' = (8/δ)(B + 1)ξ/ε`, and the union over the
`⌈δn/8⌉`-subsets: `P_*[#{j < n : t(u_j + εh) − t(u_j) < P_c} ≥ δn/8] ≤ e^{−BnK}` for the paddings
`[u_j, u_j + εh]`, `u_j = c₀ − jh + sh`. No range condition. -/
theorem measure_short_le_crit [NeZero d] {ξ : ℝ} (hξ : 0 < ξ) {ε δ B Pc A₀ C₁ : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hB : 0 < B)
    (hshort : ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + 1 * A i ≤ c j ∨ c j + 1 * A j ≤ c i) →
      critLaw d ξ (Field.residualLaw d) {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + 1 * A i) - tClock ξ 0 ω (c i) < Pc} ≤
        ENNReal.ofReal (C₁ * Real.exp (-(8 / δ * (B + 1) * ξ / ε * ∑ i ∈ S, A i))))
    {K c₀ s : ℝ} (hK0 : 0 < K) (hKA : A₀ ≤ ε * (K / ξ))
    (hKC : max C₁ 1 * Real.exp (-(8 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 8)))
    {n : ℕ} (hn : 1 ≤ n) :
    critLaw d ξ (Field.residualLaw d)
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
            tClock ξ 0 ω (uPt c₀ (K / ξ) (s + ε) j) - tClock ξ 0 ω (uPt c₀ (K / ξ) s j) < Pc).card} ≤
      ENNReal.ofReal (Real.exp (-(B * n * K))) := by
  set h := K / ξ with hh
  have hh0 : 0 < h := div_pos hK0 hξ
  set m := ⌈δ / 8 * n⌉₊ with hmdef
  have hm : δ / 8 * n ≤ m := Nat.le_ceil _
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.2 fun h0 => by
    have : δ / 8 * n ≤ 0 := by rw [← Nat.cast_zero, ← h0]; exact hm
    nlinarith
  set e := Real.exp (-(8 / δ * (B + 1) * K)) with he
  set Q := max C₁ 1 * e with hQdef
  have hQ : 0 ≤ Q := by positivity
  refine (measure_real_le_card_filter_le _ (Finset.range n) _ (δ / 8 * n) (Q := Q) ?_).trans ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨hSn, hScard⟩ := hS
    have hsub : {ω : envSpace d | ∀ i ∈ S,
          tClock ξ 0 ω (uPt c₀ h (s + ε) i) - tClock ξ 0 ω (uPt c₀ h s i) < Pc} ⊆
        {ω | ∀ i ∈ S, tClock ξ 0 ω (uPt c₀ h s i + 1 * (ε * h)) - tClock ξ 0 ω (uPt c₀ h s i) < Pc} := by
      intro ω hω i hi
      have e1 : uPt c₀ h s i + 1 * (ε * h) = uPt c₀ h (s + ε) i := by simp only [uPt]; ring
      rw [e1]; exact hω i hi
    refine (measure_mono hsub).trans ?_
    have key := hshort S (fun j => uPt c₀ h s j) (fun _ => ε * h) (fun i _ => hKA) ?_
    · refine key.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Finset.sum_const, hScard, nsmul_eq_mul]
      have hexp : Real.exp (-(8 / δ * (B + 1) * ξ / ε * (m * (ε * h)))) = e ^ m := by
        rw [he, ← Real.exp_nat_mul, hh]; congr 1; field_simp
      rw [hexp, hQdef, mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      calc C₁ ≤ max C₁ 1 := le_max_left _ _
        _ = max C₁ 1 ^ 1 := (pow_one _).symm
        _ ≤ max C₁ 1 ^ m := pow_le_pow_right₀ (le_max_right _ _) hm1
    · intro i _ j _ hij
      simp only [uPt]
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · right
        have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        nlinarith
      · left
        have hij' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
        nlinarith
  · rw [Finset.card_range]
    refine ENNReal.ofReal_le_ofReal ((two_pow_mul_pow_le_exp hQ (by positivity) (by positivity) hKC hm).trans
      (le_of_eq ?_))
    congr 1; ring

open Classical in
/-- **Simultaneous occupation on specified intervals** (the exponential Markov step of node
`cd.prop.4.6#occupation-deviation`, CD l. 727–737): if R7's (4.10) holds at `(r, v)` with factor `2` per unit length,
then for every set `S` of indices, `P_*[∫_{I_j} 1{Y ≤ r} ≥ c for all j ∈ S] ≤ (e^{−vc} 2^{⌈6εh⌉})^{|S|}`, where
`I_j = [u_j^{−−}, u_j^{++}]` (length `6εh`, `h = K/ξ`; disjoint for distinct `j` as `6ε ≤ 1`). -/
theorem measure_occ_subset_le_crit [NeZero d] {ξ : ℝ} (hξ : 0 < ξ) {r v c ε : ℝ} (hv : 0 < v) (hε : 0 < ε)
    (hocc : ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
          ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ (Field.residualLaw d)) ≤
        ENNReal.ofReal (2 ^ (∑ i ∈ S, ⌈c i - b i⌉₊)))
    {K c₀ : ℝ} (hK0 : 0 < K) (hε6 : ε ≤ 1 / 6) (S : Finset ℕ) :
    critLaw d ξ (Field.residualLaw d)
        {ω | ∀ i ∈ S, c ≤ ∫ u in (uPt c₀ (K / ξ) (-(3 * ε)) i)..(uPt c₀ (K / ξ) (3 * ε) i),
          (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u)} ≤
      ENNReal.ofReal ((Real.exp (-(v * c)) * 2 ^ ⌈6 * ε * (K / ξ)⌉₊) ^ S.card) := by
  set h := K / ξ with hh
  have hh0 : 0 < h := div_pos hK0 hξ
  set μ := critLaw d ξ (Field.residualLaw d) with hμ
  obtain ⟨hP, hgood⟩ := ae_critGood_critLaw (d := d) (μG := Field.residualLaw d) hξ
  set m := S.card with hmdef
  set N₁ := ⌈6 * ε * h⌉₊ with hN₁
  set b : ℕ → ℝ := fun j => uPt c₀ h (-(3 * ε)) j with hbdef
  set c' : ℕ → ℝ := fun j => uPt c₀ h (3 * ε) j with hcdef
  set occ : envSpace d → ℕ → ℝ := fun ω j =>
    ∫ u in b j..c' j, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u) with hocc_def
  set F : envSpace d → ℝ≥0∞ := fun ω => ENNReal.ofReal (Real.exp (v * ∑ i ∈ S, occ ω i)) with hF
  -- `F` is a.e. measurable: on `critGood` it is R7's measurable `sumP`
  have hFm : AEMeasurable F μ := by
    refine (ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
      ((Occupation.measurable_sumP hξ r S b c').const_mul v))).aemeasurable.congr ?_
    filter_upwards [hgood] with ω hω
    simp only [Function.comp_apply, hF, Occupation.sumP]
    congr 3
    refine Finset.sum_congr rfl fun i _ => intervalIntegral.integral_congr fun u _ => ?_
    show Occupation.indR r (FreshStart.yR ξ ω u) = (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u)
    rw [FreshStart.yR_of_mem hω]
  have hthr : ENNReal.ofReal (Real.exp (v * (m * c))) ≠ 0 := (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hsub : {ω | ∀ i ∈ S, c ≤ occ ω i} ⊆ {ω | ENNReal.ofReal (Real.exp (v * (m * c))) ≤ F ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hv.le))
    have := Finset.card_nsmul_le_sum S (occ ω) c hω
    rw [nsmul_eq_mul] at this
    exact this
  have hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c' i ≤ b j ∨ c' j ≤ b i := by
    intro i _ j _ hij
    simp only [hbdef, hcdef, uPt]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · right
      have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      nlinarith
    · left
      have hij' : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      nlinarith
  have hbc : ∀ i ∈ S, b i ≤ c' i := fun i _ => by
    simp only [hbdef, hcdef, uPt]; nlinarith
  have hlen : ∑ i ∈ S, ⌈c' i - b i⌉₊ = m * N₁ := by
    rw [Finset.sum_congr rfl (fun i _ => show ⌈c' i - b i⌉₊ = N₁ by
      rw [hN₁]; congr 1; simp only [hbdef, hcdef, uPt]; ring), Finset.sum_const, smul_eq_mul]
  have hint := hocc S b c' hbc hdisj
  rw [hlen] at hint
  calc μ {ω | ∀ i ∈ S, c ≤ occ ω i}
      ≤ μ {ω | ENNReal.ofReal (Real.exp (v * (m * c))) ≤ F ω} := measure_mono hsub
    _ ≤ (∫⁻ ω, F ω ∂μ) / ENNReal.ofReal (Real.exp (v * (m * c))) :=
        meas_ge_le_lintegral_div hFm hthr ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (2 ^ (m * N₁)) / ENNReal.ofReal (Real.exp (v * (m * c))) :=
        ENNReal.div_le_div_right hint _
    _ = ENNReal.ofReal (2 ^ (m * N₁) / Real.exp (v * (m * c))) :=
        (ENNReal.ofReal_div_of_pos (Real.exp_pos _)).symm
    _ = ENNReal.ofReal ((Real.exp (-(v * c)) * 2 ^ N₁) ^ m) := by
        congr 1
        rw [mul_pow, ← Real.exp_nat_mul, ← pow_mul, div_eq_mul_inv, ← Real.exp_neg, mul_comm m N₁]
        ring_nf

open Classical in
/-- **Occupation events** (CD l. 727–737; node `cd.prop.4.6#occupation-deviation`): if the exponential moment of the
occupation of `(−∞, r]` over disjoint deterministic intervals is at most `2^{Σ⌈|I_i|⌉}` (R7 with `θ = vα(r) ≤ 1/2`),
then simultaneous (4.12) on `m` specified intervals `I_j` has probability `≤ (e^{−vc} 2^{⌈6εh⌉})^m` (exponential
Markov), and `P_*[#{j < n : ∫_{I_j} 1{Y ≤ r} ≥ c} ≥ δn/4] ≤ e^{−BnK}` after the union over subsets. -/
theorem measure_occ_le_crit [NeZero d] {ξ : ℝ} (hξ : 0 < ξ) {r v c δ B ε : ℝ} (hv : 0 < v) (hδ : 0 < δ)
    (hB : 0 < B) (hε : 0 < ε) (hε6 : ε ≤ 1 / 6)
    (hocc : ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
      ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
          ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ (Field.residualLaw d)) ≤
        ENNReal.ofReal (2 ^ (∑ i ∈ S, ⌈c i - b i⌉₊)))
    {K c₀ : ℝ} (hK0 : 0 < K)
    (hKC : Real.exp (-(v * c)) * 2 ^ ⌈6 * ε * (K / ξ)⌉₊ ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)))
    {n : ℕ} :
    critLaw d ξ (Field.residualLaw d)
        {ω | δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          c ≤ ∫ u in (uPt c₀ (K / ξ) (-(3 * ε)) j)..(uPt c₀ (K / ξ) (3 * ε) j),
            (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u)).card} ≤
      ENNReal.ofReal (Real.exp (-(B * n * K))) := by
  set h := K / ξ with hh
  set m := ⌈δ / 4 * n⌉₊ with hmdef
  have hm : δ / 4 * n ≤ m := Nat.le_ceil _
  set N₁ := ⌈6 * ε * h⌉₊ with hN₁
  set Q := Real.exp (-(v * c)) * 2 ^ N₁ with hQdef
  have hQ : 0 ≤ Q := by positivity
  refine (measure_real_le_card_filter_le _ (Finset.range n) _ (δ / 4 * n) (Q := Q) ?_).trans ?_
  · intro S hS
    rw [Finset.mem_powersetCard] at hS
    obtain ⟨-, hScard⟩ := hS
    rw [← hScard]
    exact measure_occ_subset_le_crit hξ hv hε hocc hK0 hε6 S
  · rw [Finset.card_range]
    refine ENNReal.ofReal_le_ofReal ((two_pow_mul_pow_le_exp hQ (by positivity) (by positivity) hKC hm).trans
      (le_of_eq ?_))
    congr 1; ring

/-! ### The "`K = log(1/α)` large" conditions at `a = 0` (twins of `PB11Asymp`) -/

/-- Exponential growth beats quadratic: eventually `c (1 + K)² ≤ A e^{sK}` (`A, s > 0`). -/
theorem eventually_mul_sq_le_exp {A s : ℝ} (hA : 0 < A) (hs : 0 < s) (c : ℝ) :
    ∀ᶠ K in atTop, c * (1 + K) ^ 2 ≤ A * Real.exp (s * K) := by
  filter_upwards [eventually_ge_atTop (max 1 (24 * |c| / (A * s ^ 3)))] with K hK
  have hK1 : 1 ≤ K := le_trans (le_max_left _ _) hK
  have hK0 : 0 < K := by linarith
  have hKc : 24 * |c| ≤ A * s ^ 3 * K := by
    have := le_trans (le_max_right _ _) hK
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have hexp : (s * K) ^ 3 / 6 ≤ Real.exp (s * K) := by
    have := Real.pow_div_factorial_le_exp (x := s * K) (by positivity) 3
    simpa [Nat.factorial] using this
  have h1 : c * (1 + K) ^ 2 ≤ |c| * (4 * K ^ 2) := by
    have h2 : (1 + K) ^ 2 ≤ 4 * K ^ 2 := by nlinarith
    calc c * (1 + K) ^ 2 ≤ |c| * (1 + K) ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self c) (by positivity)
      _ ≤ |c| * (4 * K ^ 2) := mul_le_mul_of_nonneg_left h2 (abs_nonneg c)
  have h3 : |c| * (4 * K ^ 2) ≤ A * ((s * K) ^ 3 / 6) := by
    have : |c| * (4 * K ^ 2) * 6 ≤ A * (s * K) ^ 3 := by
      have h4 : 24 * |c| * K ^ 2 ≤ A * s ^ 3 * K * K ^ 2 := mul_le_mul_of_nonneg_right hKc (by positivity)
      nlinarith
    linarith
  calc c * (1 + K) ^ 2 ≤ |c| * (4 * K ^ 2) := h1
    _ ≤ A * ((s * K) ^ 3 / 6) := h3
    _ ≤ A * Real.exp (s * K) := mul_le_mul_of_nonneg_left hexp hA.le

/-- Eventually `C e^{−(8/δ)(B+1)K} ≤ e^{−(BK + log 2)/(δ/8)}` (short paddings; `δ > 0`). -/
theorem eventually_const_mul_exp_neg_le_eight (C B : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ K in atTop, C * Real.exp (-(8 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 8)) := by
  have h : Tendsto (fun K : ℝ => Real.exp (8 / δ * (K - Real.log 2))) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop (by positivity))
  filter_upwards [h.eventually_ge_atTop C] with K hK
  calc C * Real.exp (-(8 / δ * (B + 1) * K))
      ≤ Real.exp (8 / δ * (K - Real.log 2)) * Real.exp (-(8 / δ * (B + 1) * K)) :=
        mul_le_mul_of_nonneg_right hK (Real.exp_pos _).le
    _ = Real.exp (-(B * K + Real.log 2) / (δ / 8)) := by
        rw [← Real.exp_add]
        congr 1
        field_simp
        ring

/-- **The occupation rate, exponential form** (CD l. 729–737): for `c_K = A e^{−μK}`, `r_K = ρ e^{−κK}` with
`μ ≥ 0`, `s ≥ 0`, `μ + s < κ`, `β_K = C' r_K (1 + log(1/r_K))`: eventually `r_K ≤ 1` and
`P (1 + K) e^{sK} ≤ c_K/(2β_K)`. (At `κ = ζ − 4ε`, `μ = 4ε`, `s = ζ/2 − 6ε` this is the paper's rate
`v c e^{−4εK} ≳ e^{(ζ/2 − 6ε)K}`, here with `v = 1/(2β_K)`.) -/
theorem eventually_occ_rate_exp {A ρ κ μ s C' P : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hs : 0 ≤ s)
    (hκμ : μ + s < κ) (hC' : 0 < C') (hP : 0 ≤ P) :
    ∀ᶠ K in atTop, ρ * Real.exp (-(κ * K)) ≤ 1 ∧
      P * (1 + K) * Real.exp (s * K) ≤ 1 / (2 * (C' * (ρ * Real.exp (-(κ * K))) *
        (1 + Real.log (1 / (ρ * Real.exp (-(κ * K))))))) * (A * Real.exp (-(μ * K))) := by
  have hκ : 0 < κ := by linarith
  set lam := Real.log ρ with hlam
  set c := 2 * C' * P * (1 + κ + |lam|) * ρ with hc
  have hr : Tendsto (fun K : ℝ => ρ * Real.exp (-(κ * K))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun K : ℝ => -(κ * K)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hκ)
    have := (Real.tendsto_exp_atBot.comp h1).const_mul ρ
    simpa using this
  filter_upwards [hr.eventually (ge_mem_nhds one_pos), eventually_ge_atTop 0,
    eventually_mul_sq_le_exp hA (by linarith : 0 < κ - μ - s) c] with K hr1 hK0 hgrow
  refine ⟨hr1, ?_⟩
  set rK := ρ * Real.exp (-(κ * K)) with hrK
  have hrK0 : 0 < rK := by positivity
  have hlog : Real.log (1 / rK) = κ * K - lam := by
    rw [one_div, Real.log_inv, hrK, Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
  set D := 1 + Real.log (1 / rK) with hD
  have hD1 : 1 ≤ D := by
    have : 0 ≤ Real.log (1 / rK) := Real.log_nonneg (by rw [le_div_iff₀ hrK0]; linarith)
    linarith
  have hDle : D ≤ (1 + κ + |lam|) * (1 + K) := by
    rw [hD, hlog]
    nlinarith [neg_abs_le lam, abs_nonneg lam]
  have hden : 0 < 2 * (C' * rK * D) := by positivity
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hden]
  have hee : Real.exp ((κ - μ - s) * K) * Real.exp (s * K) * Real.exp (-(κ * K)) = Real.exp (-(μ * K)) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hgrow' : c * (1 + K) ^ 2 * Real.exp (s * K) * Real.exp (-(κ * K)) ≤ A * Real.exp (-(μ * K)) := by
    calc c * (1 + K) ^ 2 * Real.exp (s * K) * Real.exp (-(κ * K))
        ≤ A * Real.exp ((κ - μ - s) * K) * Real.exp (s * K) * Real.exp (-(κ * K)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hgrow (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = A * (Real.exp ((κ - μ - s) * K) * Real.exp (s * K) * Real.exp (-(κ * K))) := by ring
      _ = A * Real.exp (-(μ * K)) := by rw [hee]
  refine le_trans ?_ hgrow'
  have hPK : 0 ≤ P * (1 + K) * Real.exp (s * K) := by positivity
  calc P * (1 + K) * Real.exp (s * K) * (2 * (C' * rK * D))
      ≤ P * (1 + K) * Real.exp (s * K) * (2 * (C' * rK * ((1 + κ + |lam|) * (1 + K)))) := by gcongr
    _ = c * (1 + K) ^ 2 * Real.exp (s * K) * Real.exp (-(κ * K)) := by rw [hc, hrK]; ring

/-- **The occupation rate** (CD l. 729–737, with `v = 1/(2β)`, `β = C' r_K (1 + log(1/r_K))`): for
`c_K = A e^{−μK}`, `r_K = ρ e^{−κK}` with `κ > μ ≥ 0` (`κ = ζ − 4ε`, `μ = 4ε`, `κ − μ = ζ − 8ε > 0`), eventually
`r_K ≤ 1` and `c_K/(2β_K) ≥ P (1 + K)`. -/
theorem eventually_occ_rate {A ρ κ μ C' P : ℝ} (hA : 0 < A) (hρ : 0 < ρ) (hμ : 0 ≤ μ) (hκμ : μ < κ)
    (hC' : 0 < C') (hP : 0 ≤ P) :
    ∀ᶠ K in atTop, ρ * Real.exp (-(κ * K)) ≤ 1 ∧
      P * (1 + K) ≤ 1 / (2 * (C' * (ρ * Real.exp (-(κ * K))) *
        (1 + Real.log (1 / (ρ * Real.exp (-(κ * K))))))) * (A * Real.exp (-(μ * K))) := by
  filter_upwards [eventually_occ_rate_exp (s := 0) (κ := κ) hA hρ hμ le_rfl (by linarith) hC' hP] with K hK
  refine ⟨hK.1, ?_⟩
  have h := hK.2
  rwa [zero_mul, Real.exp_zero, mul_one] at h

/-! ### Envelopes for the perturbed metric at `a = 0` (twin of `EnvelopeGeometryStatement.pert`) -/

/-- **Envelopes for the perturbed metric, pointwise** (twin of CDL `EnvelopeGeometryStatement.pert` at one
environment; part of node `cd.prop.4.6#general-f`, CD l. 743–746): for `ω ∈ critGood`, the envelope geometry of
Prop 4.4(b) for `D''` (constant `c_E`, envelope `R(u)`) and the Weyl comparison `J₀M ≤ e^{ξc} D''`,
`D'' ≤ e^{ξc} J₀M` give, for every `u`, with `J_{t(u)} = e^{ξu} J₀` (`Stationary.jInt_tClock`):
`e^{ξu} ≤ e^{ξc} R(u) M(0, q)` for `|q| ≥ e^{t(u) + c_E}`, and `B(0, e^{t(u) − c_E}) ⊆ H•_ρ(0; M)` whenever
`e^{ξc} e^{ξu} R(u) ≤ ρ` (the hull envelopes of `M` with `ΛS`, `Λ⁻¹A`, `Λ = e^{ξc}`). -/
theorem envGeom_pert_pointwise {ξ : ℝ} (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    {D'' M : ContMetric d} {Renv : ℝ → ℝ≥0∞} {cE c : ℝ}
    (hG : ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ Renv u * ENNReal.ofReal (D''.1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * Renv u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed D'' 0 ρ))
    (hw : ∀ x y : Rd d, jInt ξ ω 0 * M.1 (x, y) ≤ Real.exp (ξ * c) * D''.1 (x, y) ∧
      D''.1 (x, y) ≤ Real.exp (ξ * c) * (jInt ξ ω 0 * M.1 (x, y))) (u : ℝ) :
    (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (Real.exp (ξ * u)) ≤ ENNReal.ofReal (Real.exp (ξ * c)) * Renv u * ENNReal.ofReal (M.1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * c)) * ENNReal.ofReal (Real.exp (ξ * u)) * Renv u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed M 0 ρ) := by
  have hJ0 : 0 < jInt ξ ω 0 := jInt_pos_crit hω 0
  have hJt : jInt ξ ω (tClock ξ 0 ω u) = Real.exp (ξ * u) * jInt ξ ω 0 := Stationary.jInt_tClock hξ hω u
  have hJ0ne : ENNReal.ofReal (jInt ξ ω 0) ≠ 0 := (ENNReal.ofReal_pos.2 hJ0).ne'
  set R := Renv u with hR
  set E := ENNReal.ofReal (Real.exp (ξ * c)) with hE
  obtain ⟨hb1, hb2⟩ := hG u
  refine ⟨fun q hq => ?_, fun ρ hρ => ?_⟩
  · have key := hb1 q hq
    rw [hJt, ENNReal.ofReal_mul (Real.exp_pos _).le] at key
    have hD'le : ENNReal.ofReal (D''.1 (0, q)) ≤
        ENNReal.ofReal (jInt ξ ω 0) * (E * ENNReal.ofReal (M.1 (0, q))) := by
      rw [hE, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hJ0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have := (hw 0 q).2
      nlinarith
    have h3 : ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u)) ≤
        ENNReal.ofReal (jInt ξ ω 0) * (E * R * ENNReal.ofReal (M.1 (0, q))) := by
      calc ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u))
          = ENNReal.ofReal (Real.exp (ξ * u)) * ENNReal.ofReal (jInt ξ ω 0) := mul_comm _ _
        _ ≤ R * ENNReal.ofReal (D''.1 (0, q)) := key
        _ ≤ R * (ENNReal.ofReal (jInt ξ ω 0) * (E * ENNReal.ofReal (M.1 (0, q)))) :=
          mul_le_mul_right hD'le R
        _ = ENNReal.ofReal (jInt ξ ω 0) * (E * R * ENNReal.ofReal (M.1 (0, q))) := by ring
    exact (ENNReal.mul_le_mul_iff_right hJ0ne ENNReal.ofReal_ne_top).1 h3
  · set ρ' := jInt ξ ω 0 * Real.exp (-(ξ * c)) * ρ with hρ'
    have hpos : 0 ≤ jInt ξ ω 0 * Real.exp (-(ξ * c)) := mul_nonneg hJ0.le (Real.exp_pos _).le
    have hJR : ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * R ≤ ENNReal.ofReal ρ' := by
      have hEE : ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * E = ENNReal.ofReal (jInt ξ ω 0) := by
        rw [hE, ← ENNReal.ofReal_mul hpos, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
      calc ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * R
          = ENNReal.ofReal (jInt ξ ω 0) * ENNReal.ofReal (Real.exp (ξ * u)) * R := by
            rw [hJt, mul_comm (Real.exp (ξ * u)), ENNReal.ofReal_mul hJ0.le]
        _ = ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * (E * ENNReal.ofReal (Real.exp (ξ * u)) * R) := by
            rw [← hEE]; ring
        _ ≤ ENNReal.ofReal (jInt ξ ω 0 * Real.exp (-(ξ * c))) * ENNReal.ofReal ρ := mul_le_mul_right hρ _
        _ = ENNReal.ofReal ρ' := by rw [hρ', ← ENNReal.ofReal_mul hpos]
    refine (hb2 ρ' hJR).trans ?_
    have hle : ∀ x z, M.1 (x, z) ≤ (Real.exp (ξ * c) / jInt ξ ω 0) * D''.1 (x, z) := fun x z => by
      rw [div_mul_eq_mul_div, le_div_iff₀ hJ0]
      have := (hw x z).1
      linarith
    have hsub := Hull.hullClosed_subset_of_le_mul (div_nonneg (Real.exp_pos _).le hJ0.le) hle 0 ρ'
    have hρρ : Real.exp (ξ * c) / jInt ξ ω 0 * ρ' = ρ := by
      rw [hρ']
      field_simp
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rwa [hρρ] at hsub

/-- The rate arithmetic of the occupation bound: if `P(1 + K) ≤ v c` with `P = 4(B + log 2)/δ + (6ε/ξ + 1) log 2`,
then `e^{−vc} 2^{⌈6εK/ξ⌉} ≤ e^{−(BK + log 2)/(δ/4)}`. -/
theorem occ_rate_arith {B δ ε ξ K v c : ℝ} (hB : 0 < B) (hδ : 0 < δ) (hε : 0 < ε) (hξ : 0 < ξ) (hK0 : 0 < K)
    (hrate : (4 * (B + Real.log 2) / δ + (6 * ε / ξ + 1) * Real.log 2) * (1 + K) ≤ v * c) :
    Real.exp (-(v * c)) * 2 ^ ⌈6 * ε * (K / ξ)⌉₊ ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)) := by
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set x := 6 * ε * (K / ξ) with hx
  have hx0 : 0 ≤ x := by positivity
  have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
  have h2pow : (2 : ℝ) ^ ⌈x⌉₊ ≤ Real.exp ((x + 1) * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
    exact Real.exp_le_exp.2 (by nlinarith)
  have h1 : 4 * (B * K + Real.log 2) / δ ≤ 4 * (B + Real.log 2) / δ * (1 + K) := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hδ]
    nlinarith [mul_nonneg hK0.le hl2.le]
  have h2 : (x + 1) * Real.log 2 ≤ (6 * ε / ξ + 1) * Real.log 2 * (1 + K) := by
    have e : x = 6 * ε / ξ * K := by rw [hx]; ring
    rw [e]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * ε / ξ) hl2.le, mul_nonneg hK0.le hl2.le]
  calc Real.exp (-(v * c)) * 2 ^ ⌈x⌉₊ ≤ Real.exp (-(v * c)) * Real.exp ((x + 1) * Real.log 2) :=
        mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le
    _ = Real.exp (-(v * c) + (x + 1) * Real.log 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)) := by
        refine Real.exp_le_exp.2 ?_
        have e : -(B * K + Real.log 2) / (δ / 4) = -(4 * (B * K + Real.log 2) / δ) := by
          field_simp
        rw [e]
        linarith

/-- **R7 at `v = 1/(2β)`** (CD l. 727–729 with the choice of `v` changed, see the module docstring): for
`r ∈ (0, 1]`, `β = C' r (1 + log(1/r))`, `C' = max C 1`, one has `vα(r) ≤ 1/2`, hence (4.10) with the factor
`(1 − vα(r))^{−1} ≤ 2` per unit length. -/
theorem occ_two_bound [NeZero d] {ξ : ℝ} {αo : ℝ → ℝ} {Co : ℝ}
    (hCo : ∀ r ∈ Ioc (0 : ℝ) 1, αo r ≤ Co * r * (1 + Real.log (1 / r)))
    (hocc : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v → v * αo r < 1 →
      ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
            ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ (Field.residualLaw d)) ≤
          ENNReal.ofReal ((1 - v * αo r)⁻¹ ^ (∑ i ∈ S, ⌈c i - b i⌉₊)))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    0 < 1 / (2 * (max Co 1 * r * (1 + Real.log (1 / r)))) ∧
      ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (1 / (2 * (max Co 1 * r * (1 + Real.log (1 / r)))) * ∑ i ∈ S,
            ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ (Field.residualLaw d)) ≤
          ENNReal.ofReal (2 ^ (∑ i ∈ S, ⌈c i - b i⌉₊)) := by
  have hlog : 0 ≤ Real.log (1 / r) := Real.log_nonneg (by rw [le_div_iff₀ hr0]; linarith)
  have hC' : 0 < max Co 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  set β := max Co 1 * r * (1 + Real.log (1 / r)) with hβdef
  have hβ : 0 < β := by positivity
  set v := 1 / (2 * β) with hvdef
  have hv : 0 < v := by positivity
  have hαo : αo r ≤ β := by
    refine (hCo r ⟨hr0, hr1⟩).trans ?_
    rw [hβdef]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hr0.le) (by linarith)
  have hvα : v * αo r ≤ 1 / 2 := by
    calc v * αo r ≤ v * β := mul_le_mul_of_nonneg_left hαo hv.le
      _ = 1 / 2 := by rw [hvdef]; field_simp
  have hθ : v * αo r < 1 := by linarith
  have hinv : (1 - v * αo r)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) two_pos]; linarith
  have hinv0 : 0 ≤ (1 - v * αo r)⁻¹ := inv_nonneg.2 (by linarith)
  refine ⟨hv, fun S b c' hbc hdisj => ?_⟩
  refine (hocc r ⟨hr0, hr1⟩ v hv hθ S b c' hbc hdisj).trans (ENNReal.ofReal_le_ofReal ?_)
  exact pow_le_pow_left₀ hinv0 hinv _

/-- **Occupation failures from R7** (cause (iv), node `cd.prop.4.6#occupation-deviation`; CD l. 729–737): R7's (4.10)
at `r = r_K ∈ (0, 1]` with `v = 1/(2β)`, `β = C' r (1 + log(1/r))`, `C' = max C 1` (so `vα(r) ≤ 1/2` and
`(1 − vα(r))^{−N} ≤ 2^N`), the exponential Markov inequality and the union over subsets (`measure_occ_le_crit`):
if `P(1 + K) ≤ v c` then `P_*[#{j < n : ∫_{I_j} 1{Y ≤ r} ≥ c} ≥ δn/4] ≤ e^{−BnK}`. -/
theorem measure_occ_le_crit_R7 [NeZero d] {ξ : ℝ} (hξ : 0 < ξ) {αo : ℝ → ℝ} {Co : ℝ}
    (hCo : ∀ r ∈ Ioc (0 : ℝ) 1, αo r ≤ Co * r * (1 + Real.log (1 / r)))
    (hocc : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v → v * αo r < 1 →
      ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
        ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
            ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ (Field.residualLaw d)) ≤
          ENNReal.ofReal ((1 - v * αo r)⁻¹ ^ (∑ i ∈ S, ⌈c i - b i⌉₊)))
    {r c δ B ε K c₀ : ℝ} {n : ℕ} (hr0 : 0 < r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hB : 0 < B) (hε : 0 < ε)
    (hε6 : ε ≤ 1 / 6) (hK0 : 0 < K)
    (hrate : (4 * (B + Real.log 2) / δ + (6 * ε / ξ + 1) * Real.log 2) * (1 + K) ≤
      1 / (2 * (max Co 1 * r * (1 + Real.log (1 / r)))) * c) :
    critLaw d ξ (Field.residualLaw d)
        {ω | δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          c ≤ ∫ u in (uPt c₀ (K / ξ) (-(3 * ε)) j)..(uPt c₀ (K / ξ) (3 * ε) j),
            (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u)).card} ≤
      ENNReal.ofReal (Real.exp (-(B * n * K))) := by
  obtain ⟨hv, hocc2⟩ := occ_two_bound hCo hocc hr0 hr1
  exact measure_occ_le_crit hξ hv hδ hB hε hε6 hocc2 hK0 (occ_rate_arith hB hδ hε hξ hK0 hrate)

/-- **Envelopes for the perturbed normalized metric at `a = 0`** (twin of CDL `EnvelopeGeometryStatement.pert` under
`critLaw`; part of node `cd.prop.4.6#general-f`, CD l. 745–746): Prop 4.4(b) for `D'` (constant `c_E`) and the Weyl
comparison `|f| ≤ c` give, almost surely for every `u`, with `J_{t(u)} = e^{ξu} J₀` (`Stationary.jInt_tClock`):
`e^{ξu} ≤ e^{ξc} R(u) Dm_f(0, q)` for `|q| ≥ e^{t(u) + c_E}`, and `B(0, e^{t(u) − c_E}) ⊆ H•_ρ(0; Dm_f)` whenever
`e^{ξc} e^{ξu} R(u) ≤ ρ`. Definition-free: the geometry statement for `D'` is taken unfolded. -/
theorem envGeom_pert_crit [NeZero d] {ξ : ℝ} {Renv : envSpace d → ℝ → ℝ≥0∞} (hξ : 0 < ξ)
    {D' : envSpace d → ContMetric d} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {cE : ℝ}
    (hG : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ Renv ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * Renv ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ))
    {f : C(Rd d, ℝ)} {c : ℝ}
    (hweyl : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ x y : Rd d,
      jInt ξ ω 0 * (Dm ω f).1 (x, y) ≤ Real.exp (ξ * c) * (D' ω).1 (x, y) ∧
        (D' ω).1 (x, y) ≤ Real.exp (ξ * c) * (jInt ξ ω 0 * (Dm ω f).1 (x, y))) :
    ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (Real.exp (ξ * u)) ≤
          ENNReal.ofReal (Real.exp (ξ * c)) * Renv ω u * ENNReal.ofReal ((Dm ω f).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (Real.exp (ξ * c)) * ENNReal.ofReal (Real.exp (ξ * u)) * Renv ω u ≤
          ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (Dm ω f) 0 ρ) := by
  obtain ⟨-, hgood⟩ := ae_critGood_critLaw (d := d) (μG := Field.residualLaw d) hξ
  filter_upwards [hG, hweyl, hgood] with ω h1 h2 hω u
  exact envGeom_pert_pointwise hξ hω h1 h2 u

/-! ### The probabilistic assembly (definition-free core) -/

open ConformalDimension.Radial.PB11 (measure_union6_le eventually_le_const_mul_exp eventually_const_mul_exp_neg_le)

open Classical in
/-- **Core of Proposition 4.6 at `a = 0`, one obstruction for all perturbations** (CD l. 701–746; definition-free;
twin of the main proof of CDL `PB11.thinBand`; nodes `cd.prop.4.6#f-zero`, `cd.prop.4.6#general-f`). Inputs, all
under `P_* = critLaw`, unfolded, for an abstract mark process `mk` and envelope `Renv` (ruling CR21): Prop 4.4(a)
(`hCount`), Lemma 4.3 (`hMB`), R6's (4.2') (`hR6`) and R7's (4.10) (`hR7`) at `μ_G =` the residual law; for the
base metric `D'`: the (M3) link `hmark`, length `hlen`, and the
geometry of Prop 4.4(b) with `c_E ≥ 0` (`hG`). Conclusion: for every `n ≥ 1` and `R₀ > 0` there is one measurable set
`O` of environments with `P_*(O) ≤ C α^{Bn}` (`C = 2C_env + 4`) such that almost surely, for **every** metric `M`
with `J₀M ≤ ΛD'`, `D' ≤ ΛJ₀M` (`Λ = e^{ξL_f}`; e.g. `M = D_{F+f}` for any, possibly random, continuous `|f| ≤ L_f`)
that is a proper length metric, `≥ δn` thin bands of `M` among the scales `j < n` force `ω ∈ O`. `O` is the
measurable hull of the union of the six failure events of `cover_occ` (envelopes at `u^±`, short paddings left and
right, marks, occupation (4.12)), with `ε = min(ζ/12, 1/12)`, bounded by `measure_env_le_crit` (twice),
`measure_short_le_crit` (twice; R6 with `D = c_E + 8`, `c₁ = 1`, `B' = (8/δ)(B+1)ξ/ε`), `measure_marks_le_crit` and
`measure_occ_le_crit_R7` (R7 at `r = r_K`, `v = 1/(2β_K)`). -/
theorem thinBand_obstruction_core [NeZero d] {ξ : ℝ}
    {mk : ℝ → envSpace d → ℝ≥0∞} {Renv : envSpace d → ℝ → ℝ≥0∞} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hCount : ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
      ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
        critLaw d ξ (Field.residualLaw d)
            {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
              ENNReal.ofReal (Real.exp (ε * ℓ)) < Renv ω (v₀ + j * ℓ)).card} ≤
          ENNReal.ofReal (C * Real.exp (-(B * n * ℓ))))
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ (Field.residualLaw d)
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < mk (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))))
    (hR6 : ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ (Field.residualLaw d) {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))))
    (hR7 : ∃ α : ℝ → ℝ, (∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, α r ≤ C * r * (1 + Real.log (1 / r))) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v → v * α r < 1 →
        ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
              ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ (Field.residualLaw d)) ≤
            ENNReal.ofReal ((1 - v * α r)⁻¹ ^ (∑ i ∈ S, ⌈c i - b i⌉₊)))
    {D' : envSpace d → ContMetric d} {cE : ℝ} (hcE : 0 ≤ cE)
    (hmark : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
      mk t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t))
    (hlen : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (D' ω).IsLength)
    (hG : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ Renv ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * Renv ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ)) :
    ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∃ O : Set (envSpace d), MeasurableSet O ∧
          critLaw d ξ (Field.residualLaw d) O ≤ ENNReal.ofReal (C * α ^ (B * n)) ∧
          ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ M : ContMetric d,
            (∀ x y : Rd d, jInt ξ ω 0 * M.1 (x, y) ≤ Real.exp (ξ * Lf) * (D' ω).1 (x, y) ∧
              (D' ω).1 (x, y) ≤ Real.exp (ξ * Lf) * (jInt ξ ω 0 * M.1 (x, y))) →
            M.IsLength → ProperSpace M.Space →
            δ * n ≤ ((Finset.range n).filter fun j : ℕ => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card →
            ω ∈ O := by
  intro b₁ b₂ C₀ ζ Lf δ B hb₁ hb hC₀ hζ hLf hδ hB
  obtain ⟨-, hgood⟩ := ae_critGood_critLaw (d := d) (μG := Field.residualLaw d) hξ
  set Λ := Real.exp (ξ * Lf) with hΛdef
  have hΛ : 0 < Λ := Real.exp_pos _
  set ε := min (ζ / 12) (1 / 12) with hεdef
  have hε : 0 < ε := lt_min (by positivity) (by norm_num)
  have hε12 : ε ≤ 1 / 12 := min_le_right _ _
  have hεζ : ε ≤ ζ / 12 := min_le_left _ _
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  -- the four input rates
  obtain ⟨L₀, Cenv, -, hCenv, hcount⟩ :=
    hCount (ε * ξ) (δ / 8) (B * ξ) (by positivity) (by positivity) (by positivity)
  obtain ⟨A₀, Cmk, -, hCmk, hmarks⟩ := hMB (6 * ε / ξ) (1 / (4 * ξ)) ε (max 1 (8 / (δ * ξ))) (4 / δ * (B + 1))
    (by positivity) (by positivity) hε (le_max_left _ _) (by positivity)
  obtain ⟨As, C₁, -, -, hshort⟩ := hR6 (D := cE + 8) (c₁ := 1) (B' := 8 / δ * (B + 1) * ξ / ε)
    (by linarith) one_pos (by positivity)
  obtain ⟨αo, ⟨Co, hCo⟩, hocc⟩ := hR7
  have hC' : 0 < max Co 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hP0 : 0 ≤ 4 * (B + Real.log 2) / δ + (6 * ε / ξ + 1) * Real.log 2 := by
    have h1 : 0 ≤ 6 * ε / ξ := by positivity
    have h2 : 0 ≤ 4 * (B + Real.log 2) / δ := div_nonneg (by linarith) hδ.le
    exact add_nonneg h2 (mul_nonneg (by linarith) hl2.le)
  have hκμ : 4 * ε < ζ - 4 * ε := by linarith
  -- the threshold for `K = log(1/α)`
  have hev : ∀ᶠ K in atTop, 1 ≤ K ∧ Λ ≤ b₁ * Real.exp (ε * K) ∧ Λ * b₂ ≤ Real.exp (ε * K) ∧ L₀ ≤ K / ξ ∧
      A₀ ≤ K ∧ Cmk * Real.exp (-(4 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 4)) ∧
      As ≤ ε * (K / ξ) ∧
      max C₁ 1 * Real.exp (-(8 / δ * (B + 1) * K)) ≤ Real.exp (-(B * K + Real.log 2) / (δ / 8)) ∧
      (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)) ≤ 1 ∧
        (4 * (B + Real.log 2) / δ + (6 * ε / ξ + 1) * Real.log 2) * (1 + K) ≤
          1 / (2 * (max Co 1 * (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K))) *
          (1 + Real.log (1 / (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K))))))) *
            ((b₂ - b₁) / (Λ * ξ) * Real.exp (-(4 * ε * K)))) := by
    have e2 := (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hε)).eventually_ge_atTop (Λ * b₂)
    have e3 := (tendsto_id.atTop_div_const hξ).eventually_ge_atTop L₀
    have e7 := ((tendsto_id.atTop_div_const hξ).const_mul_atTop hε).eventually_ge_atTop As
    filter_upwards [eventually_ge_atTop 1, eventually_le_const_mul_exp Λ hb₁ hε, e2, e3,
      eventually_ge_atTop A₀, eventually_const_mul_exp_neg_le Cmk B hδ, e7,
      eventually_const_mul_exp_neg_le_eight (max C₁ 1) B hδ,
      eventually_occ_rate (A := (b₂ - b₁) / (Λ * ξ)) (ρ := Λ * C₀ / ξ ^ 2) (κ := ζ - 4 * ε) (μ := 4 * ε)
        (div_pos (sub_pos.2 hb) (by positivity)) (by positivity) (by positivity) hκμ hC' hP0]
      with K h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨Kmin, hKmin⟩ := Filter.eventually_atTop.1 hev
  refine ⟨Real.exp (-(max Kmin 1)), Real.exp_pos _, fun α hα hαle => ?_⟩
  set K := -Real.log α with hKdef
  have hKge : Kmin ≤ K := by
    have := Real.log_le_log hα hαle
    rw [Real.log_exp] at this
    linarith [le_max_left Kmin 1]
  obtain ⟨hK1, hKa, hKb, hKL₀, hKA₀, hKC, hKAs, hKCs, hrK1, hrate⟩ := hKmin K hKge
  have hK0 : 0 < K := by linarith
  have hαK : α = Real.exp (-K) := by rw [hKdef, neg_neg, Real.exp_log hα]
  refine ⟨2 * Cenv + 4, by positivity, fun n hn R₀ hR₀ => ?_⟩
  set c₀ := Real.log R₀ / ξ with hc₀
  -- the obstruction: the six failure events of `cover_occ`; none of them involves the perturbation
  set U : Set (envSpace d) :=
    ({ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt c₀ (K / ξ) (-(2 * ε)) j)).card} ∪
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ENNReal.ofReal (Real.exp (ε * K)) < Renv ω (uPt c₀ (K / ξ) (2 * ε) j)).card} ∪
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
            tClock ξ 0 ω (uPt c₀ (K / ξ) (-(3 * ε) + ε) j) - tClock ξ 0 ω (uPt c₀ (K / ξ) (-(3 * ε)) j) <
              cE + 8).card} ∪
        {ω | δ / 8 * n ≤ ((Finset.range n).filter fun j : ℕ =>
            tClock ξ 0 ω (uPt c₀ (K / ξ) (2 * ε + ε) j) - tClock ξ 0 ω (uPt c₀ (K / ξ) (2 * ε) j) <
              cE + 8).card} ∪
        {ω | δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          ∃ u ∈ Icc (uPt c₀ (K / ξ) (-(3 * ε)) j) (uPt c₀ (K / ξ) (3 * ε) j),
            ENNReal.ofReal (Real.exp (ε * K)) < mk (tClock ξ 0 ω u) ω).card} ∪
        {ω | δ / 4 * n ≤ ((Finset.range n).filter fun j : ℕ =>
          (b₂ - b₁) / (Λ * ξ) * Real.exp (-(4 * ε * K)) ≤
            ∫ u in (uPt c₀ (K / ξ) (-(3 * ε)) j)..(uPt c₀ (K / ξ) (3 * ε) j),
              (Iic (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)))).indicator (1 : ℝ → ℝ)
                (yProc ξ 0 ω u)).card}) with hU
  -- the occupation bound
  have hO := measure_occ_le_crit_R7 (d := d) hξ hCo hocc (c₀ := c₀) (n := n) (by positivity) hrK1 hδ hB hε
    (by linarith) hK0 hrate
  -- the bounds
  have he1 := measure_env_le_crit (Renv := Renv) hξ hcount (c₀ := c₀) (s := -(2 * ε)) hKL₀ hn
  have he2 := measure_env_le_crit (Renv := Renv) hξ hcount (c₀ := c₀) (s := 2 * ε) hKL₀ hn
  have hs1 := measure_short_le_crit (d := d) hξ hε (by linarith) hδ hB hshort (c₀ := c₀) (s := -(3 * ε))
    hK0 hKAs hKCs hn
  have hs2 := measure_short_le_crit (d := d) hξ hε (by linarith) hδ hB hshort (c₀ := c₀) (s := 2 * ε)
    hK0 hKAs hKCs hn
  have hm := measure_marks_le_crit hξ hε hε12 hδ hB hCmk hmarks (c₀ := c₀) hK0 hKA₀ hKC hn
  set e := Real.exp (-(B * n * K)) with he
  have he0 : 0 ≤ e := (Real.exp_pos _).le
  have hαe : α ^ (B * n) = e := by
    rw [he, Real.rpow_def_of_pos hα, hKdef]; congr 1; ring
  refine ⟨toMeasurable (critLaw d ξ (Field.residualLaw d)) U, measurableSet_toMeasurable _ _, ?_, ?_⟩
  · rw [measure_toMeasurable]
    refine (measure_union6_le _ _ _ _ _ _ _).trans ?_
    calc _ ≤ ENNReal.ofReal (Cenv * e) + ENNReal.ofReal (Cenv * e) + ENNReal.ofReal e + ENNReal.ofReal e +
          ENNReal.ofReal e + ENNReal.ofReal e := by
          gcongr
      _ = ENNReal.ofReal ((2 * Cenv + 4) * α ^ (B * n)) := by
          rw [hαe, ← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) he0, ← ENNReal.ofReal_add (by positivity) he0,
            ← ENNReal.ofReal_add (by positivity) he0, ← ENNReal.ofReal_add (by positivity) he0]
          congr 1; ring
  · -- the covering, simultaneously for all metrics `M` comparable to `J₀⁻¹ D'` (in particular all `D_{F+f}`)
    filter_upwards [hgood, hmark, hlen, hG] with ω hgs hmk hD'L hGω M hw hML hMP hE
    refine subset_toMeasurable _ _ ?_
    have := hMP
    have hpω := envGeom_pert_pointwise (c := Lf) hξ hgs hGω hw
    rcases cover_occ hd hξ hML hD'L hgs hΛ hw hmk hpω hα hαK hb₁ hb hC₀ hR₀ hKa hKb hE with
      h1 | h1 | h1 | h1 | h1 | h1
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
    · exact Or.inl (Or.inl (Or.inr h1))
    · exact Or.inl (Or.inr h1)
    · exact Or.inr h1

open Classical in
/-- **Core of Proposition 4.6 at `a = 0`, per perturbation** (definition-free form of `thinBand_crit_of`): the
body of `ThinBandStatementCrit` for a metric family `(D', Dm)`, from `thinBand_obstruction_core` and the per-`f`
almost-sure data (Weyl comparison, length, properness of `Dm ω f`). The constant `C` does not depend on `f`. -/
theorem thinBand_core [NeZero d] {ξ : ℝ}
    {mk : ℝ → envSpace d → ℝ≥0∞} {Renv : envSpace d → ℝ → ℝ≥0∞} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hCount : ∀ ε δ B : ℝ, 0 < ε → 0 < δ → 0 < B →
      ∃ L₀ C : ℝ, 0 < L₀ ∧ 0 ≤ C ∧ ∀ ℓ : ℝ, L₀ ≤ ℓ → ∀ n : ℕ, 1 ≤ n → ∀ v₀ : ℝ,
        critLaw d ξ (Field.residualLaw d)
            {ω | δ * n ≤ ((Finset.Icc 1 n).filter fun j : ℕ =>
              ENNReal.ofReal (Real.exp (ε * ℓ)) < Renv ω (v₀ + j * ℓ)).card} ≤
          ENNReal.ofReal (C * Real.exp (-(B * n * ℓ))))
    (hMB : ∀ c₀ c₁ v C₂ B : ℝ, 0 < c₀ → 0 < c₁ → 0 < v → 1 ≤ C₂ → 0 < B →
      ∃ A₀ C : ℝ, 0 < A₀ ∧ 0 ≤ C ∧
        ∀ (S : Finset ℕ) (b c A : ℕ → ℝ) (u₀ U : ℝ),
          (∀ i ∈ S, b i ≤ c i) → (∀ i ∈ S, c i - b i ≤ c₀ * A i) → (∀ i ∈ S, A₀ ≤ A i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
            c i + c₁ * A i ≤ b j - c₁ * A j ∨ c j + c₁ * A j ≤ b i - c₁ * A i) →
          (∀ i ∈ S, u₀ ≤ b i - c₁ * A i ∧ c i + c₁ * A i ≤ u₀ + U) →
          U ≤ C₂ * ∑ i ∈ S, A i →
          critLaw d ξ (Field.residualLaw d)
              {ω | ∀ i ∈ S, ∃ u ∈ Icc (b i) (c i),
                ENNReal.ofReal (Real.exp (v * A i)) < mk (tClock ξ 0 ω u) ω} ≤
            ENNReal.ofReal (C ^ S.card * Real.exp (-(B * ∑ i ∈ S, A i))))
    (hR6 : ∀ {D c₁ B' : ℝ}, 1 ≤ D → 0 < c₁ → 0 < B' →
      ∃ A₀ C₁ : ℝ, 0 < A₀ ∧ 0 ≤ C₁ ∧ ∀ (S : Finset ℕ) (c A : ℕ → ℝ), (∀ i ∈ S, A₀ ≤ A i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i + c₁ * A i ≤ c j ∨ c j + c₁ * A j ≤ c i) →
        critLaw d ξ (Field.residualLaw d) {ω | ∀ i ∈ S, tClock ξ 0 ω (c i + c₁ * A i) - tClock ξ 0 ω (c i) < D} ≤
          ENNReal.ofReal (C₁ * Real.exp (-(B' * ∑ i ∈ S, A i))))
    (hR7 : ∃ α : ℝ → ℝ, (∃ C : ℝ, ∀ r ∈ Ioc (0 : ℝ) 1, α r ≤ C * r * (1 + Real.log (1 / r))) ∧
      ∀ r ∈ Ioc (0 : ℝ) 1, ∀ v : ℝ, 0 < v → v * α r < 1 →
        ∀ (S : Finset ℕ) (b c : ℕ → ℝ), (∀ i ∈ S, b i ≤ c i) →
          (∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i ≤ b j ∨ c j ≤ b i) →
          ∫⁻ ω, ENNReal.ofReal (Real.exp (v * ∑ i ∈ S,
              ∫ u in b i..c i, (Iic r).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u))) ∂(critLaw d ξ (Field.residualLaw d)) ≤
            ENNReal.ofReal ((1 - v * α r)⁻¹ ^ (∑ i ∈ S, ⌈c i - b i⌉₊)))
    {D' : envSpace d → ContMetric d} {Dm : envSpace d → C(Rd d, ℝ) → ContMetric d} {cE : ℝ} (hcE : 0 ≤ cE)
    (hmark : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ t : ℝ,
      mk t ω = Marks.cellMark (D' ω) (Marks.envPhase ω) ⌈t - Marks.envPhase ω⌉ (-ξ * ω.1 t))
    (hlen : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (D' ω).IsLength)
    (hG : ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ u : ℝ,
      (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
        ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) ≤ Renv ω u * ENNReal.ofReal ((D' ω).1 (0, q))) ∧
      (∀ ρ : ℝ, ENNReal.ofReal (jInt ξ ω (tClock ξ 0 ω u)) * Renv ω u ≤ ENNReal.ofReal ρ →
        Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed (D' ω) 0 ρ))
    (hweyl : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ x y : Rd d,
        jInt ξ ω 0 * (Dm ω f).1 (x, y) ≤ Real.exp (ξ * c) * (D' ω).1 (x, y) ∧
          (D' ω).1 (x, y) ≤ Real.exp (ξ * c) * (jInt ξ ω 0 * (Dm ω f).1 (x, y)))
    (hlenP : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), (Dm ω f).IsLength)
    (hpropP : ∀ (f : C(Rd d, ℝ)) (c : ℝ), (∀ z, |f z| ≤ c) →
      ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ProperSpace (Dm ω f).Space) :
    ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∀ f : C(Rd d, ℝ), (∀ z, |f z| ≤ Lf) →
          critLaw d ξ (Field.residualLaw d)
              {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
                IsThinBand (Dm ω f) α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card} ≤
            ENNReal.ofReal (C * α ^ (B * n)) := by
  intro b₁ b₂ C₀ ζ Lf δ B hb₁ hb hC₀ hζ hLf hδ hB
  obtain ⟨α₁, hα₁, h⟩ := thinBand_obstruction_core hd hξ hCount hMB hR6 hR7 hcE hmark hlen hG
    b₁ b₂ C₀ ζ Lf δ B hb₁ hb hC₀ hζ hLf hδ hB
  refine ⟨α₁, hα₁, fun α hα hαle => ?_⟩
  obtain ⟨C, hC, h'⟩ := h α hα hαle
  refine ⟨C, hC, fun n hn R₀ hR₀ f hf => ?_⟩
  obtain ⟨O, -, hO, hinc⟩ := h' n hn R₀ hR₀
  refine le_trans (measure_mono_ae ?_) hO
  filter_upwards [hinc, hweyl f Lf hf, hlenP f Lf hf, hpropP f Lf hf] with ω h1 h2 h3 h4 hE
  exact h1 (Dm ω f) h2 h3 h4 hE

/-! ### Node theorems that need no predecessor (deterministic) -/

/-- **Shell localization at `a = 0`** (node `cd.prop.4.6#shell-localization`, contract `crit-1`; CD l. 701–711;
deterministic, per environment `ω ∈ critGood`). Setting: `E_ε = e^{εK}`, scale `R` with
`e^{ξu^{−−}} E_ε³ = e^{ξu^−} E_ε² = R`, `e^{ξu^+} = R E_ε²`, `e^{ξu^{++}} = R E_ε³` (`u^{±} = u₀ ± 2εK/ξ`,
`u^{±±} = u₀ ± 3εK/ξ`, `R = e^{ξu₀}`), `K` large in the sense `Λ ≤ b₁E_ε`, `Λb₂ ≤ E_ε`, and the envelope bounds
`R(u^±) ≤ E_ε` for the metric `M` (`hpert`: the perturbed envelope geometry, `Λ = e^{ξL_f}`, `Λ = 1` for `f = 0`).
Conclusion: (i) points of escape level `> b₁R` lie outside `B(0, e^{t(u^−) − c_E})` and (ii) points of escape level
`< b₂R` lie inside `B(0, e^{t(u^+) + c_E})` — so every hull sphere with radius in `(b₁R, b₂R)`, hence every shell
contributing to (2.6), lies in the physical window `[t(u^−) − c_E, t(u^+) + c_E]` (the paper's
`S(t(u^−)) < b₁R`, `A(t(u^+)) > b₂R`); (iii) `R e^{−3εK} ≤ J(t(u))/J(0) ≤ R e^{3εK}` on `I_R = [u^{−−}, u^{++}]`
(the paper absorbs `J(0)` into `W`). The containment of the contributing cells in `t(I_R)` uses in addition the
padding durations `≥ c_E + 8` (`thinBand_window_occ`, `hv₁`, `hv₂`). -/
theorem shell_localization_crit {M : ContMetric d} {ξ : ℝ} (hξ : 0 < ξ) {ω : envSpace d} (hω : ω ∈ critGood d ξ)
    {Λ : ℝ} (hΛ : 0 < Λ) {Renv : ℝ → ℝ≥0∞} {cE : ℝ}
    (hpert : ∀ u, (∀ q : Rd d, Real.exp (tClock ξ 0 ω u + cE) ≤ ‖q‖ →
          ENNReal.ofReal (Real.exp (ξ * u)) ≤ ENNReal.ofReal Λ * Renv u * ENNReal.ofReal (M.1 (0, q))) ∧
        (∀ ρ : ℝ, ENNReal.ofReal Λ * ENNReal.ofReal (Real.exp (ξ * u)) * Renv u ≤ ENNReal.ofReal ρ →
          Metric.ball (0 : Rd d) (Real.exp (tClock ξ 0 ω u - cE)) ⊆ Hull.hullClosed M 0 ρ))
    {R b₁ b₂ Eε um2 um up up2 : ℝ} (hR : 0 < R) (hEε : 0 < Eε)
    (hum2 : Real.exp (ξ * um2) * Eε ^ 3 = R) (hum : Real.exp (ξ * um) * Eε ^ 2 = R)
    (hup : Real.exp (ξ * up) = R * Eε ^ 2) (hup2 : Real.exp (ξ * up2) = R * Eε ^ 3)
    (hK1 : Λ ≤ b₁ * Eε) (hK2 : Λ * b₂ ≤ Eε)
    (henvm : Renv um ≤ ENNReal.ofReal Eε) (henvp : Renv up ≤ ENNReal.ofReal Eε) :
    (∀ x : Rd d, b₁ * R < Hull.escLevel M (cocompact (Rd d)) 0 x → Real.exp (tClock ξ 0 ω um - cE) ≤ ‖x‖) ∧
      (∀ x : Rd d, Hull.escLevel M (cocompact (Rd d)) 0 x < b₂ * R → ‖x‖ < Real.exp (tClock ξ 0 ω up + cE)) ∧
      (∀ u ∈ Icc um2 up2, R * jInt ξ ω 0 ≤ Eε ^ 3 * jInt ξ ω (tClock ξ 0 ω u) ∧
        jInt ξ ω (tClock ξ 0 ω u) ≤ R * Eε ^ 3 * jInt ξ ω 0) := by
  obtain ⟨h1, h2⟩ := shell_annulus_crit hΛ hpert hR hEε hum hup hK1 hK2 henvm henvp
  refine ⟨h1, h2, fun u hu => ?_⟩
  have hJ0 := jInt_pos_crit hω 0
  rw [Stationary.jInt_tClock hξ hω u]
  have e1 : Real.exp (ξ * um2) ≤ Real.exp (ξ * u) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.1 hξ.le)
  have e2 : Real.exp (ξ * u) ≤ Real.exp (ξ * up2) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hu.2 hξ.le)
  constructor
  · rw [← hum2]
    have := mul_le_mul_of_nonneg_right e1 (by positivity : (0 : ℝ) ≤ Eε ^ 3 * jInt ξ ω 0)
    linarith
  · rw [← hup2]
    exact mul_le_mul_of_nonneg_right e2 hJ0.le

end CriticalCase.CD.Radial.ThinBand

/-! ### Interface forms: the headline (under the name `thinBand_crit_of`) and the node theorems

Instantiation of the core at `mk = Marks.envMark L 0 γ ξ`, `Renv = envR L 0 γ ξ`, with R12a's interface twins
(`Interfaces.lean`), R6 = `measure_short_buffers_le_crit` and R7 = `lintegral_exp_occupation_le_crit` (landed plugs,
ruling CR17). The names keep the suffix `_of` of the early-start convention (rule D-6); none of these theorems has a
hypothesis beyond its stated contract. -/

namespace CriticalCase.CD.Radial

open ConformalDimension ConformalDimension.Radial HigherDimLQGMetric
open HigherDimLFPP (Rd)
open ConformalDimension.Radial.PB11 (uPt eventually_const_mul_exp_neg_le)

variable {d : ℕ}

namespace ThinBand

open Classical in
/-- **One obstruction for all perturbations** (node `cd.prop.4.6#general-f`, contract `crit-1`; CD l. 689–700 and
743–746). For a cell-mark metric `D'` (the base metric `J(0) D_F` of the stationary rooted
field): for every `δ, B > 0` and all small `α` there is `C` (independent of `n`, `R₀` and of the perturbation) such
that for every `n ≥ 1` and every deterministic `R₀ > 0` one measurable set `O` of base environments has
`P_*(O) ≤ C α^{Bn}` and, almost surely, contains the event `#{j < n : E_j} ≥ δn` for **every** proper length metric
`M` with `J₀M ≤ ΛD'`, `D' ≤ ΛJ₀M`, `Λ = e^{ξL_f}` — in particular for `M = D_{F+f}` for every continuous, possibly
random, `|f| ≤ L_f` (the shell costs of `M` are `≤ Λ` times, the separator bounds `≥ Λ⁻¹` times those of `D_F`, and the
hull envelopes hold with `ΛS`, `Λ⁻¹A`: `envGeom_pert_pointwise`). From `thinBand_obstruction_core`. -/
theorem thinBand_obstruction_crit_of [NeZero d] {ξ γ : ℝ} {L : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hMB : MarksBufferedStatementCrit d ξ γ L) (hEnv : EnvelopeStatementCrit d ξ γ L)
    {D' : envSpace d → ContMetric d} (hD' : IsCellMarkMetricCrit d ξ γ L D') :
    ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∃ O : Set (envSpace d), MeasurableSet O ∧
          critLaw d ξ (Field.residualLaw d) O ≤ ENNReal.ofReal (C * α ^ (B * n)) ∧
          ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ M : ContMetric d,
            (∀ x y : Rd d, jInt ξ ω 0 * M.1 (x, y) ≤ Real.exp (ξ * Lf) * (D' ω).1 (x, y) ∧
              (D' ω).1 (x, y) ≤ Real.exp (ξ * Lf) * (jInt ξ ω 0 * M.1 (x, y))) →
            M.IsLength → ProperSpace M.Space →
            δ * n ≤ ((Finset.range n).filter fun j : ℕ => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card →
            ω ∈ O := by
  obtain ⟨hCount, cE, hcE, hG⟩ := hEnv
  exact thinBand_obstruction_core (mk := Marks.envMark L 0 γ ξ) (Renv := envR L 0 γ ξ) hd hξ hCount hMB
    (measure_short_buffers_le_crit hξ Field.isDilationInvariant_residualLaw)
    (lintegral_exp_occupation_le_crit hξ Field.isDilationInvariant_residualLaw) hcE hD'.mark_eq hD'.isLength (hG D' hD')

/-- **`ThinBandStatementCrit` for every `γ`**: Proposition 4.6 at `a = 0` in the interface
form (4.11), per perturbation `f`, from `thinBand_core`. -/
theorem thinBandStatementCrit_of [NeZero d] {ξ γ : ℝ} {L : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hMB : MarksBufferedStatementCrit d ξ γ L) (hEnv : EnvelopeStatementCrit d ξ γ L) :
    ThinBandStatementCrit d ξ γ L := by
  intro D' Dm hF
  obtain ⟨hCount, cE, hcE, hG⟩ := hEnv
  exact thinBand_core (mk := Marks.envMark L 0 γ ξ) (Renv := envR L 0 γ ξ) hd hξ hCount hMB
    (measure_short_buffers_le_crit hξ Field.isDilationInvariant_residualLaw)
    (lintegral_exp_occupation_le_crit hξ Field.isDilationInvariant_residualLaw) hcE hF.mark_eq hF.isLength
    (hG D' hF.toIsCellMarkMetricCrit)
    hF.weyl hF.isLength_pert hF.proper_pert

open Classical in
/-- **Proposition 4.6 at `a = 0`** (node `cd.prop.4.6`, contract `crit-1`; CD l. 689–746):
(4.11) `P_*[#{0 ≤ j < n : E_j^f} ≥ δn] ≤ C α^{Bn}` uniformly in deterministic `R₀ > 0` and in perturbations
`|f| ≤ L_f` (`ThinBandStatementCrit`), together with one measurable base-environment obstruction containing these
events for all, possibly random, perturbations simultaneously (`thinBand_obstruction_crit_of`). -/
theorem prop46_crit_of [NeZero d] {ξ : ℝ} {D L : DistRd d → ContMetric d}
    (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    (hMB : MarksBufferedStatementCrit d ξ (Real.sqrt (2 * d)) L)
    (hEnv : EnvelopeStatementCrit d ξ (Real.sqrt (2 * d)) L) :
    ThinBandStatementCrit d ξ (Real.sqrt (2 * d)) L ∧
      ∀ D' : envSpace d → ContMetric d, IsCellMarkMetricCrit d ξ (Real.sqrt (2 * d)) L D' →
        ∀ b₁ b₂ C₀ ζ Lf δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 ≤ Lf → 0 < δ → 0 < B →
          ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
            ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∃ O : Set (envSpace d), MeasurableSet O ∧
              critLaw d ξ (Field.residualLaw d) O ≤ ENNReal.ofReal (C * α ^ (B * n)) ∧
              ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ M : ContMetric d,
                (∀ x y : Rd d, jInt ξ ω 0 * M.1 (x, y) ≤ Real.exp (ξ * Lf) * (D' ω).1 (x, y) ∧
                  (D' ω).1 (x, y) ≤ Real.exp (ξ * Lf) * (jInt ξ ω 0 * M.1 (x, y))) →
                M.IsLength → ProperSpace M.Space →
                δ * n ≤ ((Finset.range n).filter fun j : ℕ => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card →
                ω ∈ O := by
  have _ := hD
  have _ := hL
  exact ⟨thinBandStatementCrit_of hd hξ hMB hEnv,
    fun D' hD' => thinBand_obstruction_crit_of hd hξ hMB hEnv hD'⟩

open Classical in
/-- **The case `f = 0`** (node `cd.prop.4.6#f-zero`, contract `crit-1`; CD l. 689–742): for
the normalized metric `M = J(0)⁻¹ D'` of the stationary rooted field (`J₀ M = D'`), for every `δ, B > 0` and all
small `α` there is `C` such that for every `n ≥ 1` and every deterministic `R₀ > 0` the event
`#{j < n : E_j^0} ≥ δn` lies (a.s.) in one measurable base-environment event of probability `≤ C α^{Bn}`: the hull of
the union of the envelope, padding, mark and occupation failure events at a positive fraction of the scales
(`cover_occ`, sum over the subcollections in `measure_*_le_crit`). Specialization `L_f = 0` of
`thinBand_obstruction_crit_of`. -/
theorem f_zero_crit_of [NeZero d] {ξ γ : ℝ} {L : DistRd d → ContMetric d} (hd : 2 ≤ d) (hξ : 0 < ξ)
    (hMB : MarksBufferedStatementCrit d ξ γ L) (hEnv : EnvelopeStatementCrit d ξ γ L)
    {D' : envSpace d → ContMetric d} (hD' : IsCellMarkMetricCrit d ξ γ L D') :
    ∀ b₁ b₂ C₀ ζ δ B : ℝ, 0 < b₁ → b₁ < b₂ → 0 < C₀ → 0 < ζ → 0 < δ → 0 < B →
      ∃ α₁ : ℝ, 0 < α₁ ∧ ∀ α : ℝ, 0 < α → α ≤ α₁ → ∃ C : ℝ, 0 ≤ C ∧
        ∀ n : ℕ, 1 ≤ n → ∀ R₀ : ℝ, 0 < R₀ → ∃ O : Set (envSpace d), MeasurableSet O ∧
          critLaw d ξ (Field.residualLaw d) O ≤ ENNReal.ofReal (C * α ^ (B * n)) ∧
          ∀ᵐ ω ∂(critLaw d ξ (Field.residualLaw d)), ∀ M : ContMetric d,
            (∀ x y : Rd d, jInt ξ ω 0 * M.1 (x, y) = (D' ω).1 (x, y)) → M.IsLength → ProperSpace M.Space →
            δ * n ≤ ((Finset.range n).filter fun j : ℕ => IsThinBand M α ζ R₀ b₁ b₂ C₀ (j : ℤ)).card →
            ω ∈ O := by
  intro b₁ b₂ C₀ ζ δ B hb₁ hb hC₀ hζ hδ hB
  obtain ⟨α₁, hα₁, h⟩ := thinBand_obstruction_crit_of hd hξ hMB hEnv hD' b₁ b₂ C₀ ζ 0 δ B hb₁ hb hC₀ hζ
    le_rfl hδ hB
  refine ⟨α₁, hα₁, fun α hα hαle => ?_⟩
  obtain ⟨C, hC, h'⟩ := h α hα hαle
  refine ⟨C, hC, fun n hn R₀ hR₀ => ?_⟩
  obtain ⟨O, hOm, hO, hinc⟩ := h' n hn R₀ hR₀
  refine ⟨O, hOm, hO, ?_⟩
  filter_upwards [hinc] with ω hω M hM hML hMP hE
  refine hω M (fun x y => ?_) hML hMP hE
  rw [mul_zero, Real.exp_zero, one_mul, one_mul, hM x y]
  exact ⟨le_rfl, le_rfl⟩

open Classical in
/-- **The failure bounds** (node `cd.prop.4.6#failure-bounds`, contract `crit-1`; CD l. 738–740; R6 from its plug;
Lemma 4.3 and Proposition 4.4(a) enter as the interface statements `hMB`, `hCount`): for every fraction `δ > 0`,
`B > 0`, `ε ∈ (0, 1/12]` and padding threshold `P_c ≥ 1` (we use `P_c = c_E + 8`), for all large `K = log(1/α)`,
every `n ≥ 1`, every `c₀` (i.e. every deterministic `R₀ = e^{ξc₀}`) and every offset `s`: envelope exceedances
`R(u_j) > e^{εK}` at the progression `u_j = c₀ − jK/ξ + sK/ξ` at a fraction `δ` of the scales have probability
`≤ C e^{−BnK}` (Prop 4.4(a)); short paddings `t(u_j + εK/ξ) − t(u_j) < P_c` at a fraction `δ` have probability
`≤ e^{−BnK}` (R6's (4.2'), linear rate); mark exceedances `sup_{I_j} M(t(u)) > e^{εK}` at a fraction `δ` have
probability `≤ e^{−BnK}` (Lemma 4.3 with `A_i = K`, buffers `K/(4ξ)`). (The union over the subcollections is
included; `e^{−BnK} = α^{Bn}`.) -/
theorem failure_bounds_crit_of [NeZero d] {ξ γ : ℝ} {L : DistRd d → ContMetric d} (hξ : 0 < ξ)
    (hMB : MarksBufferedStatementCrit d ξ γ L) (hCount : EnvelopeCountStatementCrit d ξ γ L)
    {ε δ B Pc : ℝ} (hε : 0 < ε) (hε12 : ε ≤ 1 / 12) (hδ : 0 < δ) (hB : 0 < B) (hPc : 1 ≤ Pc) :
    ∃ Cenv : ℝ, 0 ≤ Cenv ∧ ∀ᶠ K in atTop, ∀ n : ℕ, 1 ≤ n → ∀ c₀ s : ℝ,
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
            ENNReal.ofReal (Real.exp (ε * K)) < envR L 0 γ ξ ω (uPt c₀ (K / ξ) s j)).card} ≤
        ENNReal.ofReal (Cenv * Real.exp (-(B * n * K))) ∧
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
            tClock ξ 0 ω (uPt c₀ (K / ξ) (s + ε) j) - tClock ξ 0 ω (uPt c₀ (K / ξ) s j) < Pc).card} ≤
        ENNReal.ofReal (Real.exp (-(B * n * K))) ∧
      critLaw d ξ (Field.residualLaw d)
          {ω | δ * n ≤ ((Finset.range n).filter fun j : ℕ =>
            ∃ u ∈ Icc (uPt c₀ (K / ξ) (-(3 * ε)) j) (uPt c₀ (K / ξ) (3 * ε) j),
              ENNReal.ofReal (Real.exp (ε * K)) < Marks.envMark L 0 γ ξ (tClock ξ 0 ω u) ω).card} ≤
        ENNReal.ofReal (Real.exp (-(B * n * K))) := by
  obtain ⟨L₀, Cenv, -, hCenv, hcount⟩ :=
    hCount (ε * ξ) (8 * δ / 8) (B * ξ) (by positivity) (by positivity) (by positivity)
  obtain ⟨A₀, Cmk, -, hCmk, hmarks⟩ := hMB (6 * ε / ξ) (1 / (4 * ξ)) ε (max 1 (8 / (4 * δ * ξ)))
    (4 / (4 * δ) * (B + 1)) (by positivity) (by positivity) hε (le_max_left _ _) (by positivity)
  obtain ⟨As, C₁, -, -, hshort⟩ := measure_short_buffers_le_crit hξ (Field.isDilationInvariant_residualLaw (d := d))
    (D := Pc) (c₁ := 1)
    (B' := 8 / (8 * δ) * (B + 1) * ξ / ε) hPc one_pos (by positivity)
  refine ⟨Cenv, hCenv, ?_⟩
  have e3 := (tendsto_id.atTop_div_const hξ).eventually_ge_atTop L₀
  have e7 := ((tendsto_id.atTop_div_const hξ).const_mul_atTop hε).eventually_ge_atTop As
  filter_upwards [eventually_gt_atTop 0, e3, e7, eventually_ge_atTop A₀,
    eventually_const_mul_exp_neg_le Cmk B (by positivity : (0 : ℝ) < 4 * δ),
    eventually_const_mul_exp_neg_le_eight (max C₁ 1) B (by positivity : (0 : ℝ) < 8 * δ)]
    with K hK0 hKL₀ hKAs hKA₀ hKC hKCs
  intro n hn c₀ s
  have e8 : 8 * δ / 8 = δ := by ring
  have e4 : 4 * δ / 4 = δ := by ring
  refine ⟨?_, ?_, ?_⟩
  · have h := measure_env_le_crit (Renv := envR L 0 γ ξ) (δ := 8 * δ) hξ hcount (c₀ := c₀) (s := s) hKL₀ hn
    rwa [e8] at h
  · have h := measure_short_le_crit (d := d) (δ := 8 * δ) hξ hε (by linarith) (by positivity) hB hshort
      (c₀ := c₀) (s := s) hK0 hKAs hKCs hn
    rwa [e8] at h
  · have h := measure_marks_le_crit (mk := Marks.envMark L 0 γ ξ) (δ := 4 * δ) hξ hε hε12 (by positivity) hB hCmk
      hmarks (c₀ := c₀) hK0
      hKA₀ hKC hn
    rwa [e4] at h

/-- **The occupation deviation** (node `cd.prop.4.6#occupation-deviation`, contract `crit-1`; CD l. 727–737;
R7 from its plug): for `ε ∈ (0, ζ/12]`, `ε ≤ 1/12`, `r_K = (ΛC₀/ξ²) e^{−(ζ−4ε)K}` and `c_K = (b₂ − b₁)/(Λξ) ·
e^{−4εK}`, for all large `K`, every `c₀` (every deterministic `R₀`) and every specified set `S` of `m = |S|` indices,
`P_*[(4.12) holds on I_j for all j ∈ S] ≤ exp(−m e^{(ζ/2 − 6ε)K})`, where `I_j = [u_j^{−−}, u_j^{++}]` (disjoint,
length `6εK/ξ`). Proof: R7 at `r_K` with `v = 1/(2β_K)`, `β_K = C' r_K (1 + log(1/r_K))` (so `θ = vα(r_K) ≤ 1/2`;
the paper takes `v = r_K^{−1/2}`), exponential Markov (`measure_occ_subset_le_crit`) and the rate
`v c_K ≥ e^{(ζ/2−6ε)K} + (6εK/ξ + 1) log 2` (`eventually_occ_rate_exp`). -/
theorem occupation_deviation_crit_of [NeZero d] {ξ : ℝ} (hξ : 0 < ξ) {b₁ b₂ C₀ ζ Λ ε : ℝ} (hb : b₁ < b₂)
    (hC₀ : 0 < C₀) (hΛ : 0 < Λ) (hε : 0 < ε) (hεζ : ε ≤ ζ / 12) (hε12 : ε ≤ 1 / 12) :
    ∀ᶠ K in atTop, ∀ (c₀ : ℝ) (S : Finset ℕ),
      critLaw d ξ (Field.residualLaw d)
          {ω | ∀ j ∈ S, (b₂ - b₁) / (Λ * ξ) * Real.exp (-(4 * ε * K)) ≤
            ∫ u in (uPt c₀ (K / ξ) (-(3 * ε)) j)..(uPt c₀ (K / ξ) (3 * ε) j),
              (Iic (Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)))).indicator (1 : ℝ → ℝ) (yProc ξ 0 ω u)} ≤
        ENNReal.ofReal (Real.exp (-(S.card * Real.exp ((ζ / 2 - 6 * ε) * K)))) := by
  obtain ⟨αo, ⟨Co, hCo⟩, hocc⟩ := lintegral_exp_occupation_le_crit hξ (Field.isDilationInvariant_residualLaw (d := d))
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC' : 0 < max Co 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hs0 : 0 ≤ ζ / 2 - 6 * ε := by linarith
  have ha : 0 ≤ 6 * ε / ξ := by positivity
  have hP0 : 0 ≤ 1 + (6 * ε / ξ + 1) * Real.log 2 := by positivity
  filter_upwards [eventually_gt_atTop 0,
    eventually_occ_rate_exp (A := (b₂ - b₁) / (Λ * ξ)) (ρ := Λ * C₀ / ξ ^ 2) (κ := ζ - 4 * ε) (μ := 4 * ε)
      (s := ζ / 2 - 6 * ε) (C' := max Co 1) (P := 1 + (6 * ε / ξ + 1) * Real.log 2)
      (div_pos (sub_pos.2 hb) (by positivity)) (by positivity) (by positivity) hs0 (by linarith) hC' hP0]
    with K hK0 hK
  intro c₀ S
  obtain ⟨hr1, hrate⟩ := hK
  obtain ⟨r, hr⟩ : ∃ r, r = Λ * C₀ / ξ ^ 2 * Real.exp (-((ζ - 4 * ε) * K)) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = (b₂ - b₁) / (Λ * ξ) * Real.exp (-(4 * ε * K)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hr]; positivity
  rw [← hr] at hr1 hrate ⊢
  rw [← hc] at hrate ⊢
  obtain ⟨hv, hocc2⟩ := occ_two_bound hCo hocc hr0 hr1
  set v := 1 / (2 * (max Co 1 * r * (1 + Real.log (1 / r)))) with hvdef
  set E := Real.exp ((ζ / 2 - 6 * ε) * K) with hE
  refine (measure_occ_subset_le_crit hξ hv hε hocc2 hK0 (by linarith) S).trans (ENNReal.ofReal_le_ofReal ?_)
  have hbase : Real.exp (-(v * c)) * 2 ^ ⌈6 * ε * (K / ξ)⌉₊ ≤ Real.exp (-E) := by
    set x := 6 * ε * (K / ξ) with hx
    have hx0 : 0 ≤ x := by positivity
    have hceil : (⌈x⌉₊ : ℝ) ≤ x + 1 := (Nat.ceil_lt_add_one hx0).le
    have h2pow : (2 : ℝ) ^ ⌈x⌉₊ ≤ Real.exp ((x + 1) * Real.log 2) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos two_pos]
      exact Real.exp_le_exp.2 (by nlinarith)
    have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
    have hkey : E + (x + 1) * Real.log 2 ≤ v * c := by
      refine le_trans ?_ hrate
      have e : x = 6 * ε / ξ * K := by rw [hx]; ring
      rw [e]
      have h1 : (6 * ε / ξ + 1) * (1 + K) ≤ (6 * ε / ξ + 1) * (1 + K) * E :=
        le_mul_of_one_le_right (by positivity) hE1
      have h2 : 0 ≤ K * E := by positivity
      have h3 : 0 ≤ Real.log 2 * ((6 * ε / ξ + 1) * (1 + K) * E - 6 * ε / ξ * K - 1) :=
        mul_nonneg hl2.le (by nlinarith)
      nlinarith
    calc Real.exp (-(v * c)) * 2 ^ ⌈x⌉₊ ≤ Real.exp (-(v * c)) * Real.exp ((x + 1) * Real.log 2) :=
          mul_le_mul_of_nonneg_left h2pow (Real.exp_pos _).le
      _ = Real.exp (-(v * c) + (x + 1) * Real.log 2) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-E) := Real.exp_le_exp.2 (by linarith)
  calc (Real.exp (-(v * c)) * 2 ^ ⌈6 * ε * (K / ξ)⌉₊) ^ S.card ≤ Real.exp (-E) ^ S.card :=
        pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp (-(S.card * E)) := by rw [← Real.exp_nat_mul]; congr 1; ring

end ThinBand

/-- **R10 headline** (plan card R10, statement verbatim, under the early-start name `thinBand_crit_of`; node
`cd.prop.4.6`): Proposition 4.6 at `a = 0`, (4.11), in the interface form `ThinBandStatementCrit`. No hypothesis
beyond the plan headline's (R6, R7 and R12a have landed and are used directly, ruling CR17). The proof does not need
`hD`, `hL`. -/
theorem thinBand_crit_of [NeZero d] {ξ : ℝ} {D L : DistRd d → ContMetric d}
    (hd : 2 ≤ d) (hξ : 0 < ξ) (hD : IsStrongExpMetric d ξ (Real.sqrt (2 * d)) D)
    (hL : Covariant.IsCovariantVersion d ξ (Real.sqrt (2 * d)) D L)
    (hMB : MarksBufferedStatementCrit d ξ (Real.sqrt (2 * d)) L)
    (hEnv : EnvelopeStatementCrit d ξ (Real.sqrt (2 * d)) L) :
    ThinBandStatementCrit d ξ (Real.sqrt (2 * d)) L := by
  have _ := hD
  have _ := hL
  exact ThinBand.thinBandStatementCrit_of hd hξ hMB hEnv

end CriticalCase.CD.Radial
