import HigherDimLQGMetric.Metric.Internal
import HigherDimLQGMetric.Core.Defs
import LQGMetric.Metric.WeylConcat

/-!
# The improvement step of the conformal input: the deterministic core (packet C14, part 1)

Source: `source/inputs/refC-website-higher-dimensional-conformal-covariance.pdf` ([C]), §4.3, Lemma 4.5 (local
geodesics, p. 13) and the proof of Proposition 4.6 (p. 14, displays (4.15)–(4.20)); blueprint `blueprint/C.md`, entries
"Lemma 4.5" and "Proposition 4.6"; packet C14 of `planning/reports/SV-C.md` §3. Planar model:
`SmallGammaGeodesics.CC.local_improve_det`, `exists_geod_confine`, `exists_contMetric_modulus`
(`SmallGammaGeodesics/CC/ImproveDet.lean`) and `SmallGammaGeodesics.CC.le_mul_internal_of_local`
(`SmallGammaGeodesics/CC/LocalGlobal.lean`). The planar model follows Gwynne–Miller's telescoping (GM (3.18)–(3.24),
unique geodesics between rational points, a modulus `ω_ε` and "disconnecting loops"); here we follow [C]'s shorter
inner-sphere argument (4.16), which needs neither uniqueness of geodesics nor loops nor continuity of the transported
metric.

Everything is deterministic: one continuous length metric `D₀` (proper, so that geodesics exist) and one function
`E : ℝ^d → ℝ^d → [0, ∞]` with the triangle inequality (in the application `E = D^ϕ = mobMetric D ϕ V h̄ f`), with the
current bound `E ≤ C · D₀(·,·;V)` on `V`.

* `IsUnitGeod`, `exists_isUnitGeod`: geodesics parametrized by `D₀`-length (`ContMetric.exists_geodesic`).
* `IsUnitGeod.mapsTo_cthickening` (**[C] Lemma 4.5**, in the form of `C-F9 SIMPLER`): geodesics between points of a
  compact `K` at Euclidean distance `≤ ρ` stay in the closed `κ`-thickening of `K`; since they are geodesics of the
  whole-space metric lying in `V`, internal distances in `V` along them are their subarc lengths.
* `exists_contMetric_modulus`: the modulus `ω_ε` of (4.19).
* `step_bound` (**(4.16)–(4.18)**): one step along a geodesic `P` from a time `τ` with `P τ ∈ B_{r/2}(w)`, for a good
  ball `(w, r)` whose outer ball contains neither endpoint, to the first exit time `t′` from `B_r(w)`:
  `E(P τ, P t′) ≤ C′ (t′ − τ)`, `C′ = (M C + 1 + δ)/(M + 1) = 1 + δ + M/(M+1) (C − 1 − δ)`.
* `pair_bound` (**(4.20)**): `E(x, y) ≤ C′ D₀(x, y) + 3 C ω` along one geodesic. Instead of [C]'s finite sequence of
  steps (whose termination needs the finiteness of the covering family), we use a supremum argument: the set of times
  `τ ∈ (ω, T]` at which `E(P τ, y) ≤ C′ (T − τ) + C ω` fails has no supremum, because a good ball around the point
  at the supremum gives a step from a nearby bad time to a time beyond the supremum. So only "every point of the
  thickening lies in the half-ball of a good ball of radius `≤ ε`" is used (no uniformity, no finiteness).
* `local_improve_det`: the local improvement on one compact set (letting `ω → 0`).
* `le_mul_internal_of_local` (local to global, [C] p. 14 last paragraph): a local bound `E ≤ C′ D₀` between close points
  of every compact subset of `V` gives `E ≤ C′ D₀(·,·;V)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric Filter Topology
open scoped ENNReal

namespace SmallParameterAllDim.Mob

open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open LQGMetric.MetricGeometry

variable {d : ℕ}

/-! ## 1. Geodesics parametrized by length -/

/-- **A geodesic of `D₀` parametrized by `D₀`-length on `[0, T]`**: `D₀(P s, P t) = |t − s|` and the `D₀`-length of
`P|_{[s,t]}` is `t − s`. -/
structure IsUnitGeod (D₀ : ContMetric d) (P : ℝ → Rd d) (T : ℝ) : Prop where
  nonneg : 0 ≤ T
  dist_eq : ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, D₀.1 (P s, P t) = |t - s|
  len_eq : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → D₀.len P s t = ENNReal.ofReal (t - s)

/-- a proper length metric joins any two points by a geodesic parametrized by length (`ContMetric.exists_geodesic`) -/
theorem exists_isUnitGeod (D₀ : ContMetric d) (hD : D₀.IsLength) [ProperSpace D₀.Space] (x y : Rd d) :
    ∃ P : ℝ → Rd d, P 0 = x ∧ P (D₀.1 (x, y)) = y ∧ IsUnitGeod D₀ P (D₀.1 (x, y)) := by
  obtain ⟨P, h0, h1, -, hu, hdist⟩ := D₀.exists_geodesic hD x y
  refine ⟨P, h0, h1, ⟨D₀.nonneg x y, hdist, fun s t hs hst ht => ?_⟩⟩
  rw [ContMetric.len_def]
  exact (hasUnitSpeedOn_Icc_iff'.1 hu) s t hs hst ht

theorem IsUnitGeod.continuousOn {D₀ : ContMetric d} {P : ℝ → Rd d} {T : ℝ} (hP : IsUnitGeod D₀ P T) :
    ContinuousOn P (Icc 0 T) := by
  have hL : LipschitzOnWith 1 (D₀.pt ∘ P) (Icc 0 T) := LipschitzOnWith.of_dist_le_mul fun s hs t ht => by
    rw [Function.comp_apply, Function.comp_apply, D₀.dist_pt, hP.dist_eq s hs t ht, Real.dist_eq, abs_sub_comm,
      NNReal.coe_one, one_mul]
  exact D₀.continuous_unpt.comp_continuousOn hL.continuousOn

/-- internal distances along a geodesic parametrized by length are at most the elapsed time -/
theorem IsUnitGeod.internal_le {D₀ : ContMetric d} {P : ℝ → Rd d} {T : ℝ} (hP : IsUnitGeod D₀ P T)
    {S : Set (Rd d)} {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ T) (hS : ∀ u ∈ Icc s t, P u ∈ S) :
    D₀.internal S (P s) (P t) ≤ ENNReal.ofReal (t - s) :=
  (D₀.internal_le_len hst (hP.continuousOn.mono (Icc_subset_Icc hs ht)) fun u hu => hS u hu).trans
    (hP.len_eq s t hs hst ht).le

/-! ## 2. Confinement ([C] Lemma 4.5) and the modulus `ω_ε` ((4.19)) -/

/-- **Confinement of short geodesics** ([C] Lemma 4.5; planar model `SmallGammaGeodesics.CC.exists_geod_confine`):
for a compact `K` and `κ > 0` there is `ρ > 0` such that every geodesic (parametrized by length) between points of `K`
at Euclidean distance `≤ ρ` stays in the closed `κ`-thickening of `K`. Properness is not needed here; with properness
(`ConformalDimension.strong_proper_geodesic`) such geodesics exist (`exists_isUnitGeod`), which replaces [C]'s
Arzelà–Ascoli step (blueprint flaw C-F9, SIMPLER). -/
theorem IsUnitGeod.mapsTo_cthickening (D₀ : ContMetric d) {K : Set (Rd d)} (hK : IsCompact K) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ ρ → ∀ (P : ℝ → Rd d) (T : ℝ), P 0 = x → P T = y →
      IsUnitGeod D₀ P T → ∀ t ∈ Icc (0 : ℝ) T, P t ∈ cthickening κ K := by
  have hK₁ : IsCompact (cthickening κ K) := hK.cthickening
  obtain ⟨δ, hδ, Hδ⟩ := Metric.uniformContinuousOn_iff.1
    ((hK₁.image D₀.continuous_pt).uniformContinuousOn_of_continuous D₀.continuous_unpt.continuousOn) κ hκ
  obtain ⟨ρ, hρ, Hρ⟩ := Metric.uniformContinuousOn_iff.1
    (hK₁.uniformContinuousOn_of_continuous D₀.continuous_pt.continuousOn) δ hδ
  refine ⟨ρ / 2, half_pos hρ, fun x hx y hy hxy P T hP0 hPT hP t ht => ?_⟩
  have hx1 : x ∈ cthickening κ K := self_subset_cthickening K hx
  have hy1 : y ∈ cthickening κ K := self_subset_cthickening K hy
  have hDxy : dist (D₀.pt x) (D₀.pt y) < δ := Hρ x hx1 y hy1 (by rw [dist_eq_norm]; linarith)
  by_contra hnt
  have hcont : ContinuousOn (fun τ => infEDist (P τ) K) (Icc 0 t) :=
    continuous_infEDist.comp_continuousOn (hP.continuousOn.mono (Icc_subset_Icc le_rfl ht.2))
  have h0 : infEDist (P 0) K ≤ ENNReal.ofReal κ := by
    rw [hP0, infEDist_zero_of_mem hx]; exact bot_le
  have h1 : ENNReal.ofReal κ ≤ infEDist (P t) K := by
    rw [mem_cthickening_iff, not_le] at hnt
    exact hnt.le
  obtain ⟨τ, hτ, hτeq'⟩ := intermediate_value_Icc ht.1 hcont ⟨h0, h1⟩
  have hτeq : infEDist (P τ) K = ENNReal.ofReal κ := hτeq'
  have hτT : τ ∈ Icc (0 : ℝ) T := ⟨hτ.1, hτ.2.trans ht.2⟩
  have huK₁ : P τ ∈ cthickening κ K := mem_cthickening_iff.2 (le_of_eq hτeq)
  have hDxu : dist (D₀.pt x) (D₀.pt (P τ)) < δ := by
    rw [D₀.dist_pt, ← hP0, hP.dist_eq 0 ⟨le_rfl, hP.nonneg⟩ τ hτT, sub_zero, abs_of_nonneg hτ.1]
    have hT : T = D₀.1 (x, y) := by
      rw [← hP0, ← hPT, hP.dist_eq 0 ⟨le_rfl, hP.nonneg⟩ T ⟨hP.nonneg, le_rfl⟩, sub_zero, abs_of_nonneg hP.nonneg]
    have : D₀.1 (x, y) < δ := hDxy
    linarith [hτT.2]
  have hxu : dist x (P τ) < κ := Hδ (D₀.pt x) ⟨x, hx1, rfl⟩ (D₀.pt (P τ)) ⟨P τ, huK₁, rfl⟩ hDxu
  have htri : infEDist (P τ) K ≤ infEDist x K + edist (P τ) x := infEDist_le_infEDist_add_edist
  rw [infEDist_zero_of_mem hx, zero_add, hτeq, edist_dist, dist_comm] at htri
  rw [ENNReal.ofReal_le_ofReal_iff dist_nonneg] at htri
  linarith

/-- **A uniform modulus of continuity** of a continuous metric on a compact set ((4.19); planar model
`SmallGammaGeodesics.CC.exists_contMetric_modulus`). -/
theorem exists_contMetric_modulus (D₀ : ContMetric d) {S : Set (Rd d)} (hS : IsCompact S) {η : ℝ} (hη : 0 < η) :
    ∃ e : ℝ, 0 < e ∧ ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ e → D₀.1 (x, y) ≤ η := by
  obtain ⟨e, he, H⟩ := Metric.uniformContinuousOn_iff.1
    (hS.uniformContinuousOn_of_continuous D₀.continuous_pt.continuousOn) η hη
  refine ⟨e / 2, half_pos he, fun x hx y hy hxy => ?_⟩
  have h1 : dist (D₀.pt x) (D₀.pt y) < η := H x hx y hy (by rw [dist_eq_norm]; linarith)
  exact h1.le

/-! ## 3. One step: (4.16)–(4.18) -/

/-- the improved constant `C′ = 1 + δ + M/(M+1) (C − 1 − δ) = (M C + 1 + δ)/(M + 1)` of [C] (4.15) -/
def improveConst (M δ C : ℝ) : ℝ := 1 + δ + M / (M + 1) * (C - 1 - δ)

theorem improveConst_eq {M δ C : ℝ} (hM : 0 ≤ M) : improveConst M δ C = (M * C + 1 + δ) / (M + 1) := by
  unfold improveConst
  field_simp
  ring

theorem one_add_le_improveConst {M δ C : ℝ} (hM : 0 ≤ M) (hC : 1 + δ ≤ C) : 1 + δ ≤ improveConst M δ C := by
  unfold improveConst
  have : 0 ≤ M / (M + 1) * (C - 1 - δ) := mul_nonneg (div_nonneg hM (by linarith)) (by linarith)
  linarith

theorem improveConst_le {M δ C : ℝ} (hM : 0 ≤ M) (hC : 1 + δ ≤ C) : improveConst M δ C ≤ C := by
  unfold improveConst
  have h1 : M / (M + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have : M / (M + 1) * (C - 1 - δ) ≤ 1 * (C - 1 - δ) := mul_le_mul_of_nonneg_right h1 (by linarith)
  linarith

/-- **One step of the improvement** ([C] (4.16)–(4.18)). Let `P` be a geodesic of `D₀` parametrized by length on
`[0, T]` inside `V`, `(w, r)` a ball with the two good-annulus properties
* (4.12) in pairwise form: `D₀(u, u′) ≤ M · D₀(v, v′; Ā)` for `u, u′, v ∈ ∂B_{αr}(w)`, `v′ ∈ ∂B_r(w)`,
* (4.13) in multiplicative form: `E(u, v) ≤ (1 + δ) · D₀(u, v; Ā)` for `u ∈ ∂B_{αr}(w)`, `v ∈ ∂B_r(w)`,

where `Ā = annCl w (αr) r` is the closed annulus, and let `τ` be a time with `P τ ∈ B_{r/2}(w)` while neither endpoint
lies in `B_r(w)`. Then the first exit time `t′ > τ` from `B_r(w)` satisfies `|P t′ − w| = r` and
`E(P τ, P t′) ≤ C′ (t′ − τ)`. Proof as in [C]: `s` = last visit of `∂B_{αr}` before `t′`, `a < τ` an earlier visit;
`s − τ ≤ s − a = D₀(P a, P s) ≤ M ℓ ≤ M (t′ − s)` (4.16), `E(P s, P t′) ≤ (1 + δ)(t′ − s)` (4.17), and the current bound
on `[τ, s]`; the ratio `(C a + (1 + δ) b)/(a + b)` with `a ≤ M b` is at most `C′` (4.18). -/
theorem step_bound (D₀ : ContMetric d) {E : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, E x z ≤ E x y + E y z)
    {V : Set (Rd d)} {α M δ C : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hC : 1 + δ ≤ C)
    (hratio : ∀ x ∈ V, ∀ y ∈ V, E x y ≤ ENNReal.ofReal C * D₀.internal V x y)
    {P : ℝ → Rd d} {T : ℝ} (hP : IsUnitGeod D₀ P T) (hPV : ∀ t ∈ Icc (0 : ℝ) T, P t ∈ V)
    {w : Rd d} {r : ℝ} (hr : 0 < r)
    (hG2 : ∀ u ∈ sphere w (α * r), ∀ u' ∈ sphere w (α * r), ∀ v ∈ sphere w (α * r), ∀ v' ∈ sphere w r,
      ENNReal.ofReal (D₀.1 (u, u')) ≤ ENNReal.ofReal M * D₀.internal (annCl w (α * r) r) v v')
    (hG3 : ∀ u ∈ sphere w (α * r), ∀ v ∈ sphere w r,
      E u v ≤ ENNReal.ofReal (1 + δ) * D₀.internal (annCl w (α * r) r) u v)
    {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) T) (hτw : dist (P τ) w < r / 2) (hx : r ≤ dist (P 0) w)
    (hy : r ≤ dist (P T) w) :
    ∃ t' : ℝ, τ < t' ∧ t' ≤ T ∧ dist (P t') w = r ∧
      E (P τ) (P t') ≤ ENNReal.ofReal (improveConst M δ C * (t' - τ)) := by
  have hPc := hP.continuousOn
  have hg : ContinuousOn (fun u => dist (P u) w) (Icc 0 T) := (continuous_id.dist continuous_const).comp_continuousOn hPc
  have hαr : r / 2 < α * r := by nlinarith
  have hαr1 : α * r < r := by nlinarith
  -- the first exit time `t′` from `B_r(w)` after `τ`
  set X : Set ℝ := Icc τ T ∩ (fun u => dist (P u) w) ⁻¹' Ici r with hXdef
  have hXc : IsClosed X :=
    (hg.mono (Icc_subset_Icc hτ.1 le_rfl)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hTX : T ∈ X := ⟨⟨hτ.2, le_rfl⟩, hy⟩
  have hXb : BddBelow X := ⟨τ, fun u hu => hu.1.1⟩
  set t' := sInf X with ht'def
  have ht'X : t' ∈ X := hXc.csInf_mem ⟨T, hTX⟩ hXb
  have ht'r : r ≤ dist (P t') w := ht'X.2
  have hτt'le : τ ≤ t' := ht'X.1.1
  have ht'T : t' ≤ T := ht'X.1.2
  have hbefore : ∀ u, τ ≤ u → u < t' → dist (P u) w < r := fun u hu1 hu2 => by
    by_contra hcon
    push Not at hcon
    exact absurd (csInf_le hXb ⟨⟨hu1, hu2.le.trans ht'T⟩, hcon⟩) (not_le.2 hu2)
  have hτt' : τ < t' := lt_of_le_of_ne hτt'le fun heq => by
    rw [← heq] at ht'r
    linarith
  have ht'eq : dist (P t') w = r := by
    refine le_antisymm ?_ ht'r
    have hcl : t' ∈ closure (Ico τ t') := by rw [closure_Ico hτt'.ne]; exact ⟨hτt'le, le_rfl⟩
    have hcw : ContinuousWithinAt (fun u => dist (P u) w) (Ico τ t') t' :=
      (hg t' ⟨hτ.1.trans hτt'le, ht'T⟩).mono fun u hu => ⟨hτ.1.trans hu.1, hu.2.le.trans ht'T⟩
    exact hcw.closure_le hcl continuousWithinAt_const fun u hu => (hbefore u hu.1 hu.2).le
  -- an earlier visit `a ≤ τ` of the inner sphere
  obtain ⟨a, ha, hga⟩ : ∃ a ∈ Icc (0 : ℝ) τ, dist (P a) w = α * r :=
    intermediate_value_Icc' hτ.1 (hg.mono (Icc_subset_Icc le_rfl hτ.2)) ⟨by linarith, by linarith⟩
  -- the last visit `s` of the inner sphere before `t′`
  set Y : Set ℝ := Icc τ t' ∩ (fun u => dist (P u) w) ⁻¹' Iic (α * r) with hYdef
  have hYc : IsClosed Y :=
    (hg.mono (Icc_subset_Icc hτ.1 ht'T)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hτY : τ ∈ Y := ⟨⟨le_rfl, hτt'le⟩, show dist (P τ) w ≤ α * r by linarith⟩
  have hYb : BddAbove Y := ⟨t', fun u hu => hu.1.2⟩
  set s := sSup Y with hsdef
  have hsY : s ∈ Y := hYc.csSup_mem ⟨τ, hτY⟩ hYb
  have hτs : τ ≤ s := hsY.1.1
  have hst'le : s ≤ t' := hsY.1.2
  have hgsle : dist (P s) w ≤ α * r := hsY.2
  have hafter : ∀ u, s < u → u ≤ t' → α * r < dist (P u) w := fun u hu1 hu2 => by
    by_contra hcon
    push Not at hcon
    exact absurd (le_csSup hYb ⟨⟨hτs.trans hu1.le, hu2⟩, hcon⟩) (not_le.2 hu1)
  have hst' : s < t' := lt_of_le_of_ne hst'le fun heq => by
    rw [heq, ht'eq] at hgsle
    linarith
  have hgs : dist (P s) w = α * r := by
    refine le_antisymm hgsle ?_
    have hcl : s ∈ closure (Ioc s t') := by rw [closure_Ioc hst'.ne]; exact ⟨le_rfl, hst'le⟩
    have hcw : ContinuousWithinAt (fun u => dist (P u) w) (Ioc s t') s :=
      (hg s ⟨hτ.1.trans hτs, hst'le.trans ht'T⟩).mono fun u hu =>
        ⟨hτ.1.trans (hτs.trans hu.1.le), hu.2.trans ht'T⟩
    exact continuousWithinAt_const.closure_le hcl hcw fun u hu => (hafter u hu.1 hu.2).le
  -- `P([s, t′])` lies in the closed annulus
  have hseg : ∀ u ∈ Icc s t', P u ∈ annCl w (α * r) r := by
    intro u hu
    have hgu : α * r ≤ dist (P u) w ∧ dist (P u) w ≤ r := by
      rcases eq_or_lt_of_le hu.1 with h | h
      · rw [← h, hgs]; exact ⟨le_rfl, hαr1.le⟩
      · refine ⟨(hafter u h hu.2).le, ?_⟩
        rcases eq_or_lt_of_le hu.2 with h' | h'
        · rw [h', ht'eq]
        · exact (hbefore u (hτs.trans h.le) h').le
    rw [dist_eq_norm] at hgu
    exact hgu
  have hs0 : 0 ≤ s := hτ.1.trans hτs
  have hsT : s ≤ T := hst'le.trans ht'T
  have hIa : D₀.internal (annCl w (α * r) r) (P s) (P t') ≤ ENNReal.ofReal (t' - s) :=
    hP.internal_le hs0 hst'.le ht'T hseg
  have hIV : D₀.internal V (P τ) (P s) ≤ ENNReal.ofReal (s - τ) :=
    hP.internal_le hτ.1 hτs hsT fun u hu => hPV u ⟨hτ.1.trans hu.1, hu.2.trans hsT⟩
  have hdas : D₀.1 (P a, P s) = s - a := by
    rw [hP.dist_eq a ⟨ha.1, ha.2.trans hτ.2⟩ s ⟨hs0, hsT⟩, abs_of_nonneg (by linarith [ha.2])]
  -- (4.16)
  have h416 : s - a ≤ M * (t' - s) := by
    have h1 := hG2 (P a) (mem_sphere.2 hga) (P s) (mem_sphere.2 hgs) (P s) (mem_sphere.2 hgs) (P t')
      (mem_sphere.2 ht'eq)
    rw [hdas] at h1
    have h2 : ENNReal.ofReal (s - a) ≤ ENNReal.ofReal (M * (t' - s)) :=
      calc ENNReal.ofReal (s - a)
          ≤ ENNReal.ofReal M * D₀.internal (annCl w (α * r) r) (P s) (P t') := h1
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (t' - s) := by gcongr
        _ = ENNReal.ofReal (M * (t' - s)) := (ENNReal.ofReal_mul hM).symm
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hM (by linarith))).1 h2
  -- (4.17)
  have h417 : E (P s) (P t') ≤ ENNReal.ofReal ((1 + δ) * (t' - s)) :=
    calc E (P s) (P t')
        ≤ ENNReal.ofReal (1 + δ) * D₀.internal (annCl w (α * r) r) (P s) (P t') :=
          hG3 _ (mem_sphere.2 hgs) _ (mem_sphere.2 ht'eq)
      _ ≤ ENNReal.ofReal (1 + δ) * ENNReal.ofReal (t' - s) := by gcongr
      _ = ENNReal.ofReal ((1 + δ) * (t' - s)) := (ENNReal.ofReal_mul (by linarith)).symm
  -- the current bound on `[τ, s]`
  have hEτs : E (P τ) (P s) ≤ ENNReal.ofReal (C * (s - τ)) :=
    calc E (P τ) (P s) ≤ ENNReal.ofReal C * D₀.internal V (P τ) (P s) :=
          hratio _ (hPV τ hτ) _ (hPV s ⟨hs0, hsT⟩)
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (s - τ) := by gcongr
      _ = ENNReal.ofReal (C * (s - τ)) := (ENNReal.ofReal_mul (by linarith)).symm
  refine ⟨t', hτt', ht'T, ht'eq, ?_⟩
  -- (4.18)
  have hM1 : 0 < M + 1 := by linarith
  have hAB : s - τ ≤ M * (t' - s) := by linarith [ha.2]
  have halg : improveConst M δ C * (t' - τ) - (C * (s - τ) + (1 + δ) * (t' - s)) =
      (C - 1 - δ) * (M * (t' - s) - (s - τ)) / (M + 1) := by
    unfold improveConst
    field_simp
    ring
  have hnn : 0 ≤ (C - 1 - δ) * (M * (t' - s) - (s - τ)) / (M + 1) :=
    div_nonneg (mul_nonneg (by linarith) (by linarith)) hM1.le
  calc E (P τ) (P t') ≤ E (P τ) (P s) + E (P s) (P t') := htri _ _ _
    _ ≤ ENNReal.ofReal (C * (s - τ)) + ENNReal.ofReal ((1 + δ) * (t' - s)) := add_le_add hEτs h417
    _ = ENNReal.ofReal (C * (s - τ) + (1 + δ) * (t' - s)) :=
        (ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith))
          (mul_nonneg (by linarith) (by linarith))).symm
    _ ≤ ENNReal.ofReal (improveConst M δ C * (t' - τ)) := ENNReal.ofReal_le_ofReal (by linarith)

/-! ## 4. One pair: (4.20) by a supremum argument -/

/-- **The bound along one geodesic** ([C] (4.20)): for a geodesic `P` parametrized by length from `x = P 0` to
`y = P T` inside a set `K′ ⊆ V`, a modulus `D₀(u, v) ≤ ω` for `u, v ∈ K′` with `|u − v| ≤ e`, and good balls of radius
`≤ e/2` around every point of `K′`: `E(x, y) ≤ C′ T + 3 C ω`. -/
theorem pair_bound (D₀ : ContMetric d) {E : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, E x z ≤ E x y + E y z)
    {V : Set (Rd d)} {α M δ C : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hC : 1 + δ ≤ C)
    (hratio : ∀ x ∈ V, ∀ y ∈ V, E x y ≤ ENNReal.ofReal C * D₀.internal V x y)
    {K' : Set (Rd d)} (hK'V : K' ⊆ V)
    {P : ℝ → Rd d} {T : ℝ} (hP : IsUnitGeod D₀ P T) (hPK : ∀ t ∈ Icc (0 : ℝ) T, P t ∈ K')
    {e ω : ℝ} (hω : 0 < ω) (hmod : ∀ u ∈ K', ∀ v ∈ K', ‖u - v‖ ≤ e → D₀.1 (u, v) ≤ ω)
    (Good : Rd d → ℝ → Prop) (hGr : ∀ w r, Good w r → 0 < r)
    (hG2 : ∀ w r, Good w r → ∀ u ∈ sphere w (α * r), ∀ u' ∈ sphere w (α * r), ∀ v ∈ sphere w (α * r),
      ∀ v' ∈ sphere w r, ENNReal.ofReal (D₀.1 (u, u')) ≤ ENNReal.ofReal M * D₀.internal (annCl w (α * r) r) v v')
    (hG3 : ∀ w r, Good w r → ∀ u ∈ sphere w (α * r), ∀ v ∈ sphere w r,
      E u v ≤ ENNReal.ofReal (1 + δ) * D₀.internal (annCl w (α * r) r) u v)
    (hcov : ∀ z ∈ K', ∃ w r, Good w r ∧ 2 * r ≤ e ∧ dist z w < r / 2) :
    E (P 0) (P T) ≤ ENNReal.ofReal (improveConst M δ C * T + 3 * C * ω) := by
  set Cp := improveConst M δ C with hCp
  have hCp1 : 1 + δ ≤ Cp := one_add_le_improveConst hM hC
  have hC0 : 0 ≤ C := by linarith
  have hT0 := hP.nonneg
  have hPV : ∀ t ∈ Icc (0 : ℝ) T, P t ∈ V := fun t ht => hK'V (hPK t ht)
  -- the direct bound `E(P s, P t) ≤ C (t − s)`
  have hdirect : ∀ s t, 0 ≤ s → s ≤ t → t ≤ T → E (P s) (P t) ≤ ENNReal.ofReal (C * (t - s)) := by
    intro s t hs hst ht
    calc E (P s) (P t) ≤ ENNReal.ofReal C * D₀.internal V (P s) (P t) :=
          hratio _ (hPV s ⟨hs, hst.trans ht⟩) _ (hPV t ⟨hs.trans hst, ht⟩)
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal (t - s) := by
          gcongr
          exact hP.internal_le hs hst ht fun u hu => hPV u ⟨hs.trans hu.1, hu.2.trans ht⟩
      _ = ENNReal.ofReal (C * (t - s)) := (ENNReal.ofReal_mul hC0).symm
  -- the claim at every time of `(ω, T]`
  have hclaim : ∀ τ ∈ Ioc ω T, E (P τ) (P T) ≤ ENNReal.ofReal (Cp * (T - τ) + C * ω) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨τ₀, hτ₀, hτ₀bad⟩ := hcon
    set B : Set ℝ := {τ | τ ∈ Ioc ω T ∧ ¬ E (P τ) (P T) ≤ ENNReal.ofReal (Cp * (T - τ) + C * ω)} with hBdef
    have hτ₀B : τ₀ ∈ B := ⟨hτ₀, not_le.2 hτ₀bad⟩
    have hBb : BddAbove B := ⟨T, fun u hu => hu.1.2⟩
    set s := sSup B with hsdef
    have hsT : s ≤ T := csSup_le ⟨τ₀, hτ₀B⟩ fun u hu => hu.1.2
    have hωs : ω < s := lt_of_lt_of_le hτ₀.1 (le_csSup hBb hτ₀B)
    have hsI : s ∈ Icc (0 : ℝ) T := ⟨by linarith, hsT⟩
    obtain ⟨w, r, hG, hr2, hsw⟩ := hcov (P s) (hPK s hsI)
    have hr := hGr w r hG
    -- `P` stays in `B_{r/2}(w)` near `s`
    have hball : P ⁻¹' ball w (r / 2) ∈ 𝓝[Icc 0 T] s :=
      hP.continuousOn s hsI (isOpen_ball.mem_nhds (mem_ball.2 hsw))
    obtain ⟨θ, hθ, hθball⟩ := Metric.mem_nhdsWithin_iff.1 hball
    have hnear : ∀ u ∈ Icc (0 : ℝ) T, |u - s| < θ → dist (P u) w < r / 2 := fun u hu hus =>
      mem_ball.1 (hθball ⟨by rw [mem_ball, Real.dist_eq]; exact hus, hu⟩)
    obtain ⟨τ, hτB, hτs⟩ := exists_lt_of_lt_csSup ⟨τ₀, hτ₀B⟩ (show s - θ < s by linarith)
    have hτs' : τ ≤ s := le_csSup hBb hτB
    have hωτ : ω < τ := hτB.1.1
    have hτI : τ ∈ Icc (0 : ℝ) T := ⟨by linarith, hτB.1.2⟩
    apply hτB.2
    by_cases hTτ : T - τ ≤ ω
    · refine (hdirect τ T hτI.1 hτI.2 le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      have h1 : C * (T - τ) ≤ C * ω := mul_le_mul_of_nonneg_left hTτ hC0
      have h2 : 0 ≤ Cp * (T - τ) := mul_nonneg (by linarith) (by linarith [hτI.2])
      linarith
    push Not at hTτ
    have hτw : dist (P τ) w < r / 2 := hnear τ hτI (by rw [abs_lt]; constructor <;> linarith)
    have hx : r ≤ dist (P 0) w := by
      by_contra hcon
      push Not at hcon
      have h1 : ‖P 0 - P τ‖ ≤ e := by
        rw [← dist_eq_norm]
        have := dist_triangle (P 0) w (P τ)
        rw [dist_comm w] at this
        linarith
      have h2 := hmod (P 0) (hPK 0 ⟨le_rfl, hT0⟩) (P τ) (hPK τ hτI) h1
      rw [hP.dist_eq 0 ⟨le_rfl, hT0⟩ τ hτI, sub_zero, abs_of_nonneg hτI.1] at h2
      linarith
    have hy : r ≤ dist (P T) w := by
      by_contra hcon
      push Not at hcon
      have h1 : ‖P τ - P T‖ ≤ e := by
        rw [← dist_eq_norm]
        have := dist_triangle (P τ) w (P T)
        rw [dist_comm w] at this
        linarith
      have h2 := hmod (P τ) (hPK τ hτI) (P T) (hPK T ⟨hT0, le_rfl⟩) h1
      rw [hP.dist_eq τ hτI T ⟨hT0, le_rfl⟩, abs_of_nonneg (by linarith [hτI.2])] at h2
      linarith
    obtain ⟨t', hτt', ht'T, ht'w, hstep⟩ := step_bound D₀ htri hα hα1 hM hδ hC hratio hP hPV hr
      (hG2 w r hG) (hG3 w r hG) hτI hτw hx hy
    have hst' : s < t' := by
      by_contra hcon
      push Not at hcon
      have := hnear t' ⟨by linarith, ht'T⟩ (by rw [abs_lt]; constructor <;> linarith)
      rw [ht'w] at this
      linarith
    have ht'B : t' ∉ B := fun h => absurd (le_csSup hBb h) (not_le.2 hst')
    have ht'cl : E (P t') (P T) ≤ ENNReal.ofReal (Cp * (T - t') + C * ω) := by
      by_contra hc
      exact ht'B ⟨⟨by linarith, ht'T⟩, hc⟩
    calc E (P τ) (P T) ≤ E (P τ) (P t') + E (P t') (P T) := htri _ _ _
      _ ≤ ENNReal.ofReal (Cp * (t' - τ)) + ENNReal.ofReal (Cp * (T - t') + C * ω) := add_le_add hstep ht'cl
      _ = ENNReal.ofReal (Cp * (t' - τ) + (Cp * (T - t') + C * ω)) :=
          (ENNReal.ofReal_add (mul_nonneg (by linarith) (by linarith))
            (add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hC0 hω.le))).symm
      _ = ENNReal.ofReal (Cp * (T - τ) + C * ω) := by congr 1; ring
  -- the initial interval `[0, 2ω]`
  by_cases hT : T ≤ 2 * ω
  · refine (hdirect 0 T le_rfl hT0 le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : C * (T - 0) ≤ C * (2 * ω) := mul_le_mul_of_nonneg_left (by linarith) hC0
    have h2 : 0 ≤ Cp * T := mul_nonneg (by linarith) hT0
    nlinarith
  push Not at hT
  have h2ω : 2 * ω ∈ Ioc ω T := ⟨by linarith, hT.le⟩
  calc E (P 0) (P T) ≤ E (P 0) (P (2 * ω)) + E (P (2 * ω)) (P T) := htri _ _ _
    _ ≤ ENNReal.ofReal (C * (2 * ω - 0)) + ENNReal.ofReal (Cp * (T - 2 * ω) + C * ω) :=
        add_le_add (hdirect 0 (2 * ω) le_rfl (by linarith) hT.le) (hclaim _ h2ω)
    _ = ENNReal.ofReal (C * (2 * ω - 0) + (Cp * (T - 2 * ω) + C * ω)) :=
        (ENNReal.ofReal_add (mul_nonneg hC0 (by linarith))
          (add_nonneg (mul_nonneg (by linarith) (by linarith)) (mul_nonneg hC0 hω.le))).symm
    _ ≤ ENNReal.ofReal (Cp * T + 3 * C * ω) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ Cp * (2 * ω) := mul_nonneg (by linarith) (by linarith)
        nlinarith

/-! ## 5. The local improvement on one compact set -/

/-- `d ≤ ofReal (a + c η)` for every `η > 0` (with `c ≥ 0`) gives `d ≤ ofReal a` (verbatim port of
`SmallGammaGeodesics.CC.le_ofReal_of_forall_pos_add`). -/
theorem le_ofReal_of_forall_pos_add {x : ℝ≥0∞} {a c : ℝ} (hc : 0 ≤ c)
    (h : ∀ η : ℝ, 0 < η → x ≤ ENNReal.ofReal (a + c * η)) : x ≤ ENNReal.ofReal a := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε' : (0 : ℝ) < ε := NNReal.coe_pos.2 hε
  have hη : (0 : ℝ) < ε / (c + 1) := div_pos hε' (by linarith)
  refine (h _ hη).trans (ENNReal.ofReal_add_le.trans (add_le_add le_rfl ?_))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [mul_div_assoc', div_le_iff₀ (by linarith)]
  nlinarith

/-- **The local improvement on one compact set** ([C] proof of Prop 4.6, with the current bound `C` in place of the
optimal `C*`; planar model `SmallGammaGeodesics.CC.local_improve_det`). Let `D₀` be a proper continuous length metric,
`E` satisfy the triangle inequality and the current bound `E ≤ C · D₀(·,·;V)` on `V`, `K` compact with
`cthickening κ K ⊆ V`, and suppose every point of `cthickening κ K` lies, at every scale `ε > 0`, in the half-ball
`B_{r/2}(w)` of a good ball `(w, r)` with `r ≤ ε` (good = the two properties of `step_bound`). Then close points
`x, y ∈ K` satisfy `E(x, y) ≤ C′ D₀(x, y)`, `C′ = improveConst M δ C`. -/
theorem local_improve_det (D₀ : ContMetric d) (hD : D₀.IsLength) [ProperSpace D₀.Space]
    {E : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, E x z ≤ E x y + E y z)
    {V : Set (Rd d)} {α M δ C : ℝ} (hα : 1 / 2 < α) (hα1 : α < 1) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hC : 1 + δ ≤ C)
    (hratio : ∀ x ∈ V, ∀ y ∈ V, E x y ≤ ENNReal.ofReal C * D₀.internal V x y)
    {K : Set (Rd d)} (hK : IsCompact K) {κ : ℝ} (hκ : 0 < κ) (hKV : cthickening κ K ⊆ V)
    (Good : Rd d → ℝ → Prop) (hGr : ∀ w r, Good w r → 0 < r)
    (hG2 : ∀ w r, Good w r → ∀ u ∈ sphere w (α * r), ∀ u' ∈ sphere w (α * r), ∀ v ∈ sphere w (α * r),
      ∀ v' ∈ sphere w r, ENNReal.ofReal (D₀.1 (u, u')) ≤ ENNReal.ofReal M * D₀.internal (annCl w (α * r) r) v v')
    (hG3 : ∀ w r, Good w r → ∀ u ∈ sphere w (α * r), ∀ v ∈ sphere w r,
      E u v ≤ ENNReal.ofReal (1 + δ) * D₀.internal (annCl w (α * r) r) u v)
    (hcov : ∀ ε : ℝ, 0 < ε → ∀ z ∈ cthickening κ K, ∃ w r, Good w r ∧ r ≤ ε ∧ dist z w < r / 2) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K, ‖x - y‖ ≤ ρ →
      E x y ≤ ENNReal.ofReal (improveConst M δ C * D₀.1 (x, y)) := by
  obtain ⟨ρ, hρ, hconf⟩ := IsUnitGeod.mapsTo_cthickening D₀ hK hκ
  refine ⟨ρ, hρ, fun x hx y hy hxy => ?_⟩
  obtain ⟨P, hP0, hPT, hP⟩ := exists_isUnitGeod D₀ hD x y
  have hPK := hconf x hx y hy hxy P _ hP0 hPT hP
  have hC0 : 0 ≤ 3 * C := by linarith
  refine le_ofReal_of_forall_pos_add hC0 fun η hη => ?_
  obtain ⟨e, he, hmod⟩ := exists_contMetric_modulus D₀ (hK.cthickening (r := κ)) hη
  have hcov' : ∀ z ∈ cthickening κ K, ∃ w r, Good w r ∧ 2 * r ≤ e ∧ dist z w < r / 2 := fun z hz => by
    obtain ⟨w, r, hG, hre, hzw⟩ := hcov (e / 2) (half_pos he) z hz
    exact ⟨w, r, hG, by linarith, hzw⟩
  have h := pair_bound D₀ htri hα hα1 hM hδ hC hratio hKV hP hPK hη hmod Good hGr hG2 hG3 hcov'
  rw [hP0, hPT] at h
  refine h.trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
  ring

/-! ## 6. Local to global -/

/-- `ofReal (C · D(P s, P t)) ≤ ofReal C · len(P|_{[s,t]}; D)` -/
theorem ofReal_mul_dist_le_len (D : ContMetric d) {C : ℝ} (hC : 0 ≤ C) (P : ℝ → Rd d) {s t : ℝ} (hst : s ≤ t) :
    ENNReal.ofReal (C * D.1 (P s, P t)) ≤ ENNReal.ofReal C * D.len P s t := by
  rw [ENNReal.ofReal_mul hC]
  gcongr
  exact D.ofReal_le_len P hst

/-- **Local to global along a curve** (port of `SmallGammaGeodesics.CC.le_mul_curveLength_of_local`): if `E ≤ C·D`
for points of `P([a,b])` at Euclidean distance `≤ ρ`, then `E(P a, P b) ≤ C · len(P|_{[a,b]}; D)`. Only the triangle
inequality of `E` is used. -/
theorem le_mul_len_of_local (D : ContMetric d) {E : Rd d → Rd d → ℝ≥0∞} (htri : ∀ x y z, E x z ≤ E x y + E y z)
    {C ρ : ℝ} (hC : 0 ≤ C) (hρ : 0 < ρ) {P : ℝ → Rd d} {a b : ℝ} (hab : a ≤ b) (hP : ContinuousOn P (Icc a b))
    (hloc : ∀ x ∈ P '' Icc a b, ∀ y ∈ P '' Icc a b, ‖x - y‖ ≤ ρ → E x y ≤ ENNReal.ofReal (C * D.1 (x, y))) :
    E (P a) (P b) ≤ ENNReal.ofReal C * D.len P a b := by
  obtain ⟨δ, hδ, hPδ⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous hP) ρ hρ
  have hloc' : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, s ≤ t → t - s < δ →
      E (P s) (P t) ≤ ENNReal.ofReal C * D.len P s t := by
    intro s hs t ht hst hts
    have hd : dist s t < δ := by
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; exact hts
    have hn : ‖P s - P t‖ ≤ ρ := by
      have := hPδ s hs t ht hd
      rw [dist_eq_norm] at this
      exact this.le
    exact (hloc _ (mem_image_of_mem P hs) _ (mem_image_of_mem P ht) hn).trans (ofReal_mul_dist_le_len D hC P hst)
  have main : ∀ n : ℕ, ∀ t ∈ Icc a b, t - a ≤ n * (δ / 2) →
      E (P a) (P t) ≤ ENNReal.ofReal C * D.len P a t := by
    intro n
    induction n with
    | zero =>
      intro t ht hn
      have hta : t = a := le_antisymm (by simp only [CharP.cast_eq_zero, zero_mul] at hn; linarith) ht.1
      rw [hta]
      exact hloc' a ⟨le_rfl, hab⟩ a ⟨le_rfl, hab⟩ le_rfl (by linarith)
    | succ n ih =>
      intro t ht hn
      set s := max a (t - δ / 2) with hs
      have has : a ≤ s := le_max_left _ _
      have hst : s ≤ t := max_le ht.1 (by linarith)
      have hsI : s ∈ Icc a b := ⟨has, hst.trans ht.2⟩
      have hts : t - s < δ := by
        have : t - δ / 2 ≤ s := le_max_right _ _
        linarith
      have hsn : s - a ≤ n * (δ / 2) := by
        rcases le_total a (t - δ / 2) with h | h
        · rw [hs, max_eq_right h]; push_cast at hn; linarith
        · rw [hs, max_eq_left h, sub_self]; positivity
      calc E (P a) (P t) ≤ E (P a) (P s) + E (P s) (P t) := htri _ _ _
        _ ≤ ENNReal.ofReal C * D.len P a s + ENNReal.ofReal C * D.len P s t :=
          add_le_add (ih s hsI hsn) (hloc' s hsI t ht hst hts)
        _ = ENNReal.ofReal C * D.len P a t := by rw [← mul_add, D.len_add P has hst]
  obtain ⟨n, hn⟩ := exists_nat_ge ((b - a) / (δ / 2))
  exact main n b ⟨hab, le_rfl⟩ (by rwa [div_le_iff₀ (by linarith)] at hn)

/-- **Local to global** ([C] p. 14, last paragraph of the proof of Prop 4.6; port of
`SmallGammaGeodesics.CC.le_mul_internal_of_local`): for `E` with the triangle inequality, a continuous metric `D` and
`C > 0`, if for every compact `K ⊆ V` there is `ρ > 0` with `E(x,y) ≤ C·D(x,y)` for `x, y ∈ K`, `|x − y| ≤ ρ`, then
`E(x,y) ≤ C · D(x,y;V)` for all `x, y`. -/
theorem le_mul_internal_of_local (D : ContMetric d) {E : Rd d → Rd d → ℝ≥0∞}
    (htri : ∀ x y z, E x z ≤ E x y + E y z) {V : Set (Rd d)} {C : ℝ} (hC : 0 < C)
    (hloc : ∀ K : Set (Rd d), IsCompact K → K ⊆ V → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, ∀ y ∈ K,
      ‖x - y‖ ≤ ρ → E x y ≤ ENNReal.ofReal (C * D.1 (x, y)))
    (x y : Rd d) : E x y ≤ ENNReal.ofReal C * D.internal V x y := by
  have hC' : ENNReal.ofReal C ≠ 0 := by simpa using hC
  rw [ContMetric.internal_eq_iInf_len, ENNReal.mul_iInf_of_ne hC' ENNReal.ofReal_ne_top]
  refine le_iInf fun P => ?_
  rw [ENNReal.mul_iInf_of_ne hC' ENNReal.ofReal_ne_top]
  refine le_iInf fun hP => ?_
  rw [ENNReal.mul_iInf_of_ne hC' ENNReal.ofReal_ne_top]
  refine le_iInf fun h0 => ?_
  rw [ENNReal.mul_iInf_of_ne hC' ENNReal.ofReal_ne_top]
  refine le_iInf fun h1 => ?_
  rw [ENNReal.mul_iInf_of_ne hC' ENNReal.ofReal_ne_top]
  refine le_iInf fun hPV => ?_
  subst h0 h1
  have hKc : IsCompact (P '' Icc 0 1) := isCompact_Icc.image_of_continuousOn hP
  have hKV : P '' Icc 0 1 ⊆ V := by
    rintro _ ⟨t, ht, rfl⟩
    exact hPV ht
  obtain ⟨ρ, hρ, hloc'⟩ := hloc _ hKc hKV
  exact le_mul_len_of_local D htri hC.le hρ zero_le_one hP hloc'

end SmallParameterAllDim.Mob

end
