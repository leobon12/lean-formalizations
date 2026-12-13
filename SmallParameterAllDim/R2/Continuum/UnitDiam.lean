import SmallParameterAllDim.R2.Continuum.Canonical
import HigherDimLQGContinuity.SiteEvents.UnitsGeom
import HigherDimLQGMetric.Metric.Internal
import HigherDimLQGMetric.B3.Interfaces
import GaussianLQG.Uniform.Limit.Basic
import GaussianLQG.LQG.Scaling.Measurability

/-!
# A unit-scale internal-diameter bound from a Hölder constant and a separated infimum (packet RB-FAT2, part 4)

* `internal_le_chain` (every `d`, deterministic): for a length metric `G`, if `G(u, v) ≤ a √|u - v|` and
  `G(u, v) ≥ i` for `|u - v| ≥ δ` on a set `K` containing the `δ`-neighbourhood of the segment `[x, y]`, whose open
  `δ`-neighbourhood lies in `U`, then `G(x, y; U) ≤ 2a²|x - y|/i + 2a√|x - y|`. (Chain of `N ≈ a²|x - y|/i²` equal steps;
  each step is shorter than `i`, so by `internal_eq_of_ball_subset` its internal distance in `U` is its distance.)
* `unitV G = 4 A(G)² I(G)⁻¹ + 3 A(G)` with GaussianLQG's `holderConst`/`sepInf` of `G` read on `ℂ` (`toC`), `K = B̄₂`,
  `δ = 1/4`; measurable in `G`, `1`-homogeneous (`unitV_le_of_eq_mul`), and for `‖z‖ ≤ 1/8`, `s ∈ (1/2, 1]`:
  `internalDiamRd G (ball z s) (ball z (2s)) ≤ unitV G` (`internalDiam_le_unitV`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

namespace SmallParameterAllDim.R2.Continuum

open HigherDimLFPP (Rd e₁ cToR2)
open HigherDimLQGMetric (DistRd ContMetric internalDiamRd)

/-! ## The deterministic chain -/

theorem sqrt_add_le (u v : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) : Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv, Real.sqrt_nonneg u, Real.sqrt_nonneg v,
    mul_nonneg (Real.sqrt_nonneg u) (Real.sqrt_nonneg v)]

/-- **The chain bound** (deterministic, every `d`). -/
theorem internal_le_chain {d : ℕ} (G : ContMetric d) (hG : G.IsLength) {K U : Set (Rd d)} {x y : Rd d}
    {δ a i : ℝ} (hδ : 0 < δ) (ha : 0 ≤ a) (hi : 0 < i)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (x + t • (y - x)) δ ⊆ K)
    (hU : ∀ t ∈ Icc (0 : ℝ) 1, ball (x + t • (y - x)) δ ⊆ U)
    (hHol : ∀ u ∈ K, ∀ v ∈ K, G.1 (u, v) ≤ a * Real.sqrt ‖u - v‖)
    (hSep : ∀ u ∈ K, ∀ v ∈ K, δ ≤ ‖u - v‖ → i ≤ G.1 (u, v)) :
    G.internal U x y ≤ ENNReal.ofReal (2 * a ^ 2 * ‖x - y‖ / i + 2 * a * Real.sqrt ‖x - y‖) := by
  set L := ‖x - y‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  set N : ℕ := ⌈a ^ 2 * L / i ^ 2⌉₊ + 1 with hN
  have hN1 : (1 : ℝ) ≤ N := by rw [hN]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌈a ^ 2 * L / i ^ 2⌉₊]
  have hNpos : (0 : ℝ) < N := by linarith
  have hNgt : a ^ 2 * L / i ^ 2 < N := by
    rw [hN]; push_cast; linarith [Nat.le_ceil (a ^ 2 * L / i ^ 2)]
  have hNle : (N : ℝ) ≤ a ^ 2 * L / i ^ 2 + 2 := by
    rw [hN]; push_cast
    have := Nat.ceil_lt_add_one (show 0 ≤ a ^ 2 * L / i ^ 2 by positivity)
    linarith
  set p : ℕ → Rd d := fun j => x + ((j : ℝ) / N) • (y - x) with hp
  have hp0 : p 0 = x := by simp [hp]
  have hpN : p N = y := by simp [hp, div_self hNpos.ne']
  have ht : ∀ j, j ≤ N → ((j : ℝ) / N) ∈ Icc (0 : ℝ) 1 := fun j hj =>
    ⟨by positivity, (div_le_one hNpos).2 (by exact_mod_cast hj)⟩
  have hstep : ∀ j, ‖p j - p (j + 1)‖ = L / N := by
    intro j
    have e : p j - p (j + 1) = (-(1 / (N : ℝ))) • (y - x) := by
      simp only [hp]; push_cast
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; field_simp; ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity), norm_sub_rev, ← hL]
    field_simp
  -- one step: its internal distance is its distance, bounded by `a √(L/N)`
  have hsmall : a * Real.sqrt (L / N) < i := by
    have h1 : a ^ 2 * (L / N) < i ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hNgt
      rw [mul_div_assoc', div_lt_iff₀ hNpos]; linarith
    have h2 : a * Real.sqrt (L / N) = Real.sqrt (a ^ 2 * (L / N)) := by
      rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
    rw [h2, Real.sqrt_lt' hi]; exact h1
  have hone : ∀ j, j < N → G.internal U (p j) (p (j + 1)) ≤ ENNReal.ofReal (a * Real.sqrt (L / N)) := by
    intro j hj
    have hpjK : p j ∈ K := hK _ (ht j hj.le) (mem_closedBall_self hδ.le)
    have hpj1K : p (j + 1) ∈ K := hK _ (ht (j + 1) hj) (mem_closedBall_self hδ.le)
    have hG1 : G.1 (p j, p (j + 1)) ≤ a * Real.sqrt (L / N) := by
      have := hHol _ hpjK _ hpj1K; rwa [hstep] at this
    have hball : ∀ y', G.1 (p j, y') < i → y' ∈ U := by
      intro y' hy'
      by_contra hnot
      have hfar : δ ≤ ‖y' - p j‖ := by
        by_contra hlt
        exact hnot (hU _ (ht j hj.le) (by rw [mem_ball, dist_eq_norm]; linarith))
      have hcross := HigherDimLQGContinuity.q10_across_le_point G hG (z := p j) (x := p j) (y := y')
        (a := 0) (b := δ) hδ.le (by simp) hfar
      have hlow : ENNReal.ofReal i ≤ HigherDimLQGMetric.acrossDist G (p j) 0 δ := by
        unfold HigherDimLQGMetric.acrossDist
        refine le_iInf₂ fun u hu => le_iInf₂ fun v hv => ENNReal.ofReal_le_ofReal ?_
        rw [mem_sphere, dist_eq_norm, norm_eq_zero, sub_eq_zero] at hu
        rw [mem_sphere, dist_eq_norm] at hv
        subst hu
        exact hSep _ hpjK _ (hK _ (ht j hj.le) (by rw [mem_closedBall, dist_eq_norm, hv]))
          (by rw [norm_sub_rev, hv])
      have := (hlow.trans hcross)
      rw [ENNReal.ofReal_le_ofReal_iff (G.nonneg _ _)] at this
      linarith
    rw [G.internal_eq_of_ball_subset hG hball (hG1.trans_lt hsmall)]
    exact ENNReal.ofReal_le_ofReal hG1
  -- telescoping
  have hsum : ∀ n, n ≤ N → G.internal U x (p n) ≤ n * ENNReal.ofReal (a * Real.sqrt (L / N)) := by
    intro n hn
    induction n with
    | zero =>
      rw [hp0, G.internal_self (hU 0 ⟨le_rfl, zero_le_one⟩ (by simpa using (mem_ball_self hδ : x ∈ ball x δ)))]
      simp
    | succ n ih =>
      calc G.internal U x (p (n + 1)) ≤ G.internal U x (p n) + G.internal U (p n) (p (n + 1)) :=
            G.internal_triangle U _ _ _
        _ ≤ n * ENNReal.ofReal (a * Real.sqrt (L / N)) + ENNReal.ofReal (a * Real.sqrt (L / N)) :=
            add_le_add (ih (by omega)) (hone n (by omega))
        _ = ((n + 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (a * Real.sqrt (L / N)) := by
            push_cast; ring
  have hfin := hsum N le_rfl
  rw [hpN] at hfin
  refine hfin.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  -- `N a √(L/N) = a √(N L) ≤ a (a L / i + √(2L))`
  have e1 : (N : ℝ) * (a * Real.sqrt (L / N)) = a * Real.sqrt (N * L) := by
    have : Real.sqrt (N * L) = Real.sqrt (N * N * (L / N)) := by congr 1; field_simp
    rw [this, Real.sqrt_mul (by positivity), Real.sqrt_mul_self hNpos.le]; ring
  rw [e1]
  have e2 : Real.sqrt (N * L) ≤ a * L / i + Real.sqrt 2 * Real.sqrt L := by
    calc Real.sqrt (N * L) ≤ Real.sqrt ((a * L / i) ^ 2 + 2 * L) := by
          refine Real.sqrt_le_sqrt ?_
          have : (a * L / i) ^ 2 = a ^ 2 * L / i ^ 2 * L := by field_simp
          rw [this]; nlinarith
      _ ≤ Real.sqrt ((a * L / i) ^ 2) + Real.sqrt (2 * L) := sqrt_add_le _ _ (sq_nonneg _) (by positivity)
      _ = a * L / i + Real.sqrt 2 * Real.sqrt L := by
          rw [Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num)]
  have hs2 : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  calc a * Real.sqrt (N * L) ≤ a * (a * L / i + Real.sqrt 2 * Real.sqrt L) := mul_le_mul_of_nonneg_left e2 ha
    _ ≤ 2 * a ^ 2 * L / i + 2 * a * Real.sqrt L := by
        have h1 : a * (a * L / i) ≤ 2 * a ^ 2 * L / i := by
          rw [show a * (a * L / i) = a ^ 2 * L / i by ring]
          exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) hi.le
        have h2 : a * (Real.sqrt 2 * Real.sqrt L) ≤ 2 * a * Real.sqrt L := by
          nlinarith [Real.sqrt_nonneg L, mul_nonneg ha (Real.sqrt_nonneg L)]
        linarith

/-! ## The unit functional -/

/-- `e × e : ℂ × ℂ → ℝ² × ℝ²`. -/
def pairC : C(ℂ × ℂ, Rd 2 × Rd 2) := ⟨fun p => (cToR2 p.1, cToR2 p.2), by fun_prop⟩

/-- A metric on `ℝ²` read on `ℂ`: `(z, w) ↦ G(e z, e w)`. -/
def toC (G : ContMetric 2) : C(ℂ × ℂ, ℝ) := G.1.comp pairC

theorem toC_apply (G : ContMetric 2) (z w : ℂ) : toC G (z, w) = G.1 (cToR2 z, cToR2 w) := rfl

theorem measurable_toC : Measurable toC :=
  (ContinuousMap.continuous_precomp pairC).measurable.comp measurable_subtype_coe

theorem toC_toR2Metric (D : LQGMetric.ContMetric) : toC (ConformalDimension.Planar.toR2Metric D) = D.1 := by
  ext p
  rw [show p = (p.1, p.2) from rfl, toC_apply, ConformalDimension.Planar.toR2Metric_apply,
    LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]

/-- The Hölder constant on `B̄₂`. -/
def holdA (G : ContMetric 2) : ℝ≥0∞ := GaussianLQG.holderConst (toC G) (closedBall 0 2)

/-- The separated infimum on `B̄₂` at separation `1/4`. -/
def sepI (G : ContMetric 2) : ℝ≥0∞ := GaussianLQG.sepInf (toC G) (closedBall 0 2) (1 / 4)

/-- **The unit functional** `4 A² I⁻¹ + 3 A`. -/
def unitV (G : ContMetric 2) : ℝ≥0∞ := 4 * holdA G ^ 2 * (sepI G)⁻¹ + 3 * holdA G

theorem measurable_holdA : Measurable holdA :=
  (GaussianLQG.measurable_holderConst_cont _).comp measurable_toC

theorem measurable_sepI : Measurable sepI :=
  (GaussianLQG.measurable_sepInf_cont _ _).comp measurable_toC

theorem measurable_unitV : Measurable unitV :=
  ((measurable_const.mul (measurable_holdA.pow_const 2)).mul measurable_sepI.inv).add
    (measurable_const.mul measurable_holdA)

theorem norm_cToR2_symm_sub' (x y : Rd 2) : ‖cToR2.symm x - cToR2.symm y‖ = ‖x - y‖ := by
  rw [← map_sub, LinearIsometryEquiv.norm_map]

theorem mem_closedBall_two {u : Rd 2} (hu : u ∈ closedBall (0 : Rd 2) 2) :
    cToR2.symm u ∈ closedBall (0 : ℂ) 2 := by
  rw [mem_closedBall, dist_zero_right] at hu ⊢
  rwa [LinearIsometryEquiv.norm_map]

theorem toC_symm (G : ContMetric 2) (u v : Rd 2) : toC G (cToR2.symm u, cToR2.symm v) = G.1 (u, v) := by
  rw [toC_apply, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

/-- The Hölder bound in `ℝ²` form. -/
theorem le_holdA (G : ContMetric 2) {u v : Rd 2} (hu : u ∈ closedBall (0 : Rd 2) 2)
    (hv : v ∈ closedBall (0 : Rd 2) 2) :
    ENNReal.ofReal (G.1 (u, v)) ≤ holdA G * ENNReal.ofReal (Real.sqrt ‖u - v‖) := by
  by_cases huv : u = v
  · subst huv; rw [G.apply_self]; simp
  have hpos : 0 < Real.sqrt ‖u - v‖ := Real.sqrt_pos.2 (norm_pos_iff.2 (sub_ne_zero.2 huv))
  have h1 : ENNReal.ofReal (G.1 (u, v) / Real.sqrt ‖u - v‖) ≤ holdA G := by
    unfold holdA GaussianLQG.holderConst
    refine le_iSup₂_of_le (cToR2.symm u) (mem_closedBall_two hu)
      (le_iSup₂_of_le (cToR2.symm v) (mem_closedBall_two hv)
        (le_iSup_of_le (fun h => huv (cToR2.symm.injective h)) ?_))
    rw [toC_symm, norm_cToR2_symm_sub', Real.sqrt_eq_rpow]
  calc ENNReal.ofReal (G.1 (u, v)) = ENNReal.ofReal (G.1 (u, v) / Real.sqrt ‖u - v‖) *
        ENNReal.ofReal (Real.sqrt ‖u - v‖) := by
        rw [← ENNReal.ofReal_mul (div_nonneg (G.nonneg _ _) hpos.le), div_mul_cancel₀ _ hpos.ne']
    _ ≤ _ := by gcongr

/-- The separation bound in `ℝ²` form. -/
theorem sepI_le (G : ContMetric 2) {u v : Rd 2} (hu : u ∈ closedBall (0 : Rd 2) 2)
    (hv : v ∈ closedBall (0 : Rd 2) 2) (huv : 1 / 4 ≤ ‖u - v‖) :
    sepI G ≤ ENNReal.ofReal (G.1 (u, v)) := by
  have hsep : 1 / 4 ≤ ‖cToR2.symm u - cToR2.symm v‖ := by rw [norm_cToR2_symm_sub']; exact huv
  have := GaussianLQG.UniformLimit.sepInf_le_ofReal (d := toC G) (mem_closedBall_two hu) (mem_closedBall_two hv)
    hsep
  rw [toC_symm] at this
  exact this

theorem e₁_mem : (e₁ 2 : Rd 2) ∈ closedBall (0 : Rd 2) 2 := by
  rw [mem_closedBall, dist_zero_right, ← HigherDimLFPP.cToR2_one, LinearIsometryEquiv.norm_map]; norm_num

theorem norm_e₁_two : ‖(e₁ 2 : Rd 2)‖ = 1 := by
  rw [← HigherDimLFPP.cToR2_one, LinearIsometryEquiv.norm_map]; norm_num

theorem holdA_pos (G : ContMetric 2) : 0 < holdA G := by
  have h0 : (0 : Rd 2) ∈ closedBall (0 : Rd 2) 2 := mem_closedBall_self (by norm_num)
  have h := le_holdA G h0 e₁_mem
  have hpos : 0 < G.1 (0, e₁ 2) := G.apply_pos (HigherDimLQGContinuity.p2_zero_ne_e₁ (by norm_num))
  rw [pos_iff_ne_zero]
  intro hA
  rw [hA, zero_mul, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero] at h
  linarith

theorem sepI_lt_top (G : ContMetric 2) : sepI G < ⊤ := by
  have h0 : (0 : Rd 2) ∈ closedBall (0 : Rd 2) 2 := mem_closedBall_self (by norm_num)
  exact (sepI_le G h0 e₁_mem (by rw [zero_sub, norm_neg, norm_e₁_two]; norm_num)).trans_lt
    ENNReal.ofReal_lt_top

/-- **The unit-scale bound.** For a length metric `G` on `ℝ²`, `‖z‖ ≤ 1/8`, `1/2 ≤ s ≤ 1`:
`internalDiamRd G (ball z s) (ball z (2s)) ≤ unitV G`. -/
theorem internalDiam_le_unitV (G : ContMetric 2) (hG : G.IsLength) {z : Rd 2} {s : ℝ} (hz : ‖z‖ ≤ 1 / 8)
    (hs : 1 / 2 ≤ s) (hs1 : s ≤ 1) :
    internalDiamRd G (ball z s) (ball z (2 * s)) ≤ unitV G := by
  unfold internalDiamRd
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  by_cases hAtop : holdA G = ⊤
  · rw [unitV, hAtop]; simp
  by_cases hI0 : sepI G = 0
  · have : 4 * holdA G ^ 2 * (sepI G)⁻¹ = ⊤ := by
      rw [hI0, ENNReal.inv_zero]
      exact ENNReal.mul_eq_top.2 (Or.inl ⟨mul_ne_zero (by norm_num)
        (pow_ne_zero _ (holdA_pos G).ne'), rfl⟩)
    rw [unitV, this, top_add]; exact le_top
  set a := (holdA G).toReal
  set i := (sepI G).toReal
  have ha : 0 ≤ a := ENNReal.toReal_nonneg
  have hi : 0 < i := ENNReal.toReal_pos hI0 (sepI_lt_top G).ne
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ ball z s := fun t ht =>
    (convex_ball z s).add_smul_sub_mem hx hy ht
  have hK : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (x + t • (y - x)) (1 / 4) ⊆ closedBall (0 : Rd 2) 2 := by
    intro t ht w hw
    have h1 := hseg t ht
    rw [mem_ball, dist_eq_norm] at h1
    rw [mem_closedBall, dist_eq_norm] at hw
    rw [mem_closedBall, dist_zero_right]
    have e1 := norm_sub_le_norm_sub_add_norm_sub w (x + t • (y - x)) 0
    have e2 := norm_sub_le_norm_sub_add_norm_sub (x + t • (y - x)) z 0
    simp only [sub_zero] at e1 e2
    linarith
  have hU : ∀ t ∈ Icc (0 : ℝ) 1, ball (x + t • (y - x)) (1 / 4) ⊆ ball z (2 * s) := by
    intro t ht w hw
    have h1 := hseg t ht
    rw [mem_ball, dist_eq_norm] at h1 hw ⊢
    calc ‖w - z‖ ≤ ‖w - (x + t • (y - x))‖ + ‖(x + t • (y - x)) - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 2 * s := by linarith
  have hHol : ∀ u ∈ closedBall (0 : Rd 2) 2, ∀ v ∈ closedBall (0 : Rd 2) 2,
      G.1 (u, v) ≤ a * Real.sqrt ‖u - v‖ := by
    intro u hu v hv
    have h := le_holdA G hu hv
    rw [← ENNReal.ofReal_toReal hAtop, ← ENNReal.ofReal_mul ha] at h
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
  have hSep : ∀ u ∈ closedBall (0 : Rd 2) 2, ∀ v ∈ closedBall (0 : Rd 2) 2,
      1 / 4 ≤ ‖u - v‖ → i ≤ G.1 (u, v) := by
    intro u hu v hv huv
    have h := sepI_le G hu hv huv
    rw [← ENNReal.ofReal_toReal (sepI_lt_top G).ne] at h
    exact (ENNReal.ofReal_le_ofReal_iff (G.nonneg _ _)).1 h
  have hchain := internal_le_chain G hG (by norm_num : (0 : ℝ) < 1 / 4) ha hi hK hU hHol hSep
  refine hchain.trans ?_
  have hxy : ‖x - y‖ ≤ 2 := by
    rw [mem_ball, dist_eq_norm] at hx hy
    calc ‖x - y‖ ≤ ‖x - z‖ + ‖y - z‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _ |>.trans
          (by rw [norm_sub_rev y z])
      _ ≤ 2 := by linarith
  have hsq : Real.sqrt ‖x - y‖ ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hreal : 2 * a ^ 2 * ‖x - y‖ / i + 2 * a * Real.sqrt ‖x - y‖ ≤ 4 * a ^ 2 / i + 3 * a := by
    have h1 : 2 * a ^ 2 * ‖x - y‖ / i ≤ 4 * a ^ 2 / i :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg a]) hi.le
    have h2 : 2 * a * Real.sqrt ‖x - y‖ ≤ 3 * a := by nlinarith
    linarith
  refine (ENNReal.ofReal_le_ofReal hreal).trans (le_of_eq ?_)
  rw [unitV, ENNReal.ofReal_add (by positivity) (by positivity), div_eq_mul_inv,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow ha, ENNReal.ofReal_inv_of_pos hi, ENNReal.ofReal_toReal hAtop,
    ENNReal.ofReal_toReal (sepI_lt_top G).ne]
  norm_num

/-- **Homogeneity.** If `G = c G₀` pointwise (`c > 0`), then `unitV G ≤ c · unitV G₀`. -/
theorem unitV_le_of_eq_mul {G G₀ : ContMetric 2} {c : ℝ} (hc : 0 < c)
    (h : ∀ u v : Rd 2, G.1 (u, v) = c * G₀.1 (u, v)) :
    unitV G ≤ ENNReal.ofReal c * unitV G₀ := by
  have hA : holdA G ≤ ENNReal.ofReal c * holdA G₀ :=
    GaussianLQG.UniformLimit.holderConst_le_ofReal_mul hc.le fun z _ w _ => by
      rw [toC_apply, toC_apply, h]
  have hI : (sepI G)⁻¹ ≤ ENNReal.ofReal c⁻¹ * (sepI G₀)⁻¹ :=
    GaussianLQG.UniformLimit.sepInf_inv_le_ofReal_mul (inv_pos.2 hc) fun z _ w _ _ => by
      rw [toC_apply, toC_apply, h, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have hcc : ENNReal.ofReal c ^ 2 * ENNReal.ofReal c⁻¹ = ENNReal.ofReal c := by
    rw [← ENNReal.ofReal_pow hc.le, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  calc unitV G = 4 * holdA G ^ 2 * (sepI G)⁻¹ + 3 * holdA G := rfl
    _ ≤ 4 * (ENNReal.ofReal c * holdA G₀) ^ 2 * (ENNReal.ofReal c⁻¹ * (sepI G₀)⁻¹) +
          3 * (ENNReal.ofReal c * holdA G₀) := by gcongr
    _ = 4 * (ENNReal.ofReal c ^ 2 * ENNReal.ofReal c⁻¹) * holdA G₀ ^ 2 * (sepI G₀)⁻¹ +
          3 * ENNReal.ofReal c * holdA G₀ := by ring
    _ = ENNReal.ofReal c * unitV G₀ := by rw [hcc, unitV]; ring

end SmallParameterAllDim.R2.Continuum
