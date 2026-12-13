import SmallParameterAllDim.R2.Win.Prop37
import SmallParameterAllDim.R2.Inputs.Strong
import SmallParameterAllDim.Frozen.F.Defs.SegLenPairing
import HigherDimLQGContinuity.Endpoint.Events
import HigherDimLQGContinuity.Endpoint.Chain

/-!
# F §7.2: the nested grids — the slab bound (packet PF-SLAB of PLAN-F)

F = `source/first-order-every-dimension-2026-10-26.pdf`, pp. 17–18, §7.1–§7.2, (7.2)–(7.8). For every `d ≥ 2`, on a
small parameter window `(0, ξ₀)` with Proposition 3.7 (`Prop37ShapeSmall d ξ₀`, packet RB-WIN) and the continuous
version `X` (`PosVersionStmtSmall d ξ₀ X`), and for a functional `N` of a function of a pair (seminorm-like, dominated
by the sup on `B̄_R × B̄_R`, monotone under pointwise domination there), the slab bound

  `P(∃ ξ ∈ [a, 2a], N(X ξ - |x - y| - ξ L) > C a^{1+β}) ≤ C a^m`  for all small `a`, every `m > 0`,

holds as soon as the base values have all moments at rate `a^{(1+θ)p}`, the increments under the radius-ten pin have
rate `a^{1+θ₁}` (`θ₁ > β`; PF-INC, F (7.6)) and the sup of the length pairing `L` on `B̄_R × B̄_R` has all moments
(F Lemma 2.1, PF-SP3). Main theorem: `slab_bound_mono`.

Proof (F §7.2, with HigherDimLQGContinuity's `Endpoint/` grid as template). On the dyadic slab `[a, 2a]`, `a = 2^{-k}`,
put `ε = a^{1+β}`; base grid of level `L k`, fine levels `q_j = 2^{D(k+j)}` (`D = 3⌈B⌉ + 1`, `L = D + 2⌈M⌉ + 5`):
* base nodes: Markov with the base moment at `p = (L + m)/(θ - β) + 1` (`2^{Lk} + 1` nodes);
* bridge (level 0 against base parents, tolerance `ε/8`): Proposition 3.7 with the seed (S), the seed coming from the
  pin-10 increments by Markov (F (7.4), (7.8));
* fine levels (tolerance `ε 2^{-j-6}`): Proposition 3.7 with the exponential-spacing branch (G) (F (7.7));
* `|L| ≤ a⁻¹` on `B̄_R × B̄_R` off probability `O(a^m)` (Markov with the pairing moments).
On the good event the chain of logarithmic profiles from any node to its base ancestor is `≤ ε/4`; the inversion of
`log(1 + ·)` (`endpt_abs_sub_le_of_abs_log_sub_le`), monotonicity of `N` and `|L| ≤ a⁻¹` give `N(Y) ≤ (R + 4) ε` at
every node (`slab_good`), and the a.s. continuity of the version extends it to the whole slab. The asymptotic
conditions (`slab_fine_cond`, `slab_bridge_cond`) hold for large `k`; real `a` is covered by two dyadic slabs.

Correction to PLAN-F's planned statement `slab_bound` (see `planning/reports/PF-SLAB.md`): two hypotheses are added.
`hNmono` (monotonicity of `N` under pointwise domination on `B̄_R × B̄_R`): the inversion of `log(1 + ·)` bounds
`|X t − X s| ≤ 2η(1 + X s)` pointwise, and without monotonicity nothing in the planned hypotheses bounds `N` of the
right side (it needs `sup_{B̄_R} X s`, controlled by no hypothesis when `N` sees only part of the ball). `hLmeas`
(a.e. measurability of the sup of `L` on `B̄_R × B̄_R`): Markov's inequality needs it (the moment of a non-measurable
function is a lower integral). Both consumers satisfy them: `evalN`, `supN` below (algebraic clauses), and
`hLmeas` follows from the a.s. continuity of `L` in PF-SP3's `lemma21`. The planned conclusion is unchanged.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.F

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal
open HigherDimLQGMetric HigherDimLQGContinuity
open HigherDimLFPP (Rd e₁)
open SmallParameterAllDim.R2.Win (Prop37ShapeSmall PosVersionStmtSmall Prop37At winSet)

/-- The growth exponent of the fine levels: `D = 3⌈B⌉ + 1`. -/
def slabD (B : ℝ) : ℕ := 3 * ⌈B⌉₊ + 1

theorem one_le_slabD (B : ℝ) : 1 ≤ slabD B := by unfold slabD; omega

/-- The base exponent: `L = D + 2⌈M⌉ + 5`. -/
def slabL (B M : ℝ) : ℕ := slabD B + 2 * ⌈M⌉₊ + 5

/-- A polynomial in `u` is eventually below `2^u`. -/
theorem slab_ev_poly (K : ℝ) (P : ℕ) : ∀ᶠ u : ℕ in atTop, K * (u : ℝ) ^ P ≤ 2 ^ u := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt P (by norm_num : (1 : ℝ) < 2)
  have hK : (0 : ℝ) < 1 / (|K| + 1) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hK)] with u hu
  have h2 : (0 : ℝ) < 2 ^ u := by positivity
  rw [div_lt_iff₀ h2] at hu
  have huP : (0 : ℝ) ≤ (u : ℝ) ^ P := by positivity
  have hK1 : 0 < |K| + 1 := by positivity
  calc K * (u : ℝ) ^ P ≤ (|K| + 1) * (u : ℝ) ^ P := by
        gcongr
        linarith [le_abs_self K]
    _ ≤ (|K| + 1) * (1 / (|K| + 1) * 2 ^ u) := by gcongr
    _ = 2 ^ u := by field_simp

/-- `2^{(2N+6)P} ≤ 2^{6P} u^{2P}` when `2^N ≤ u`. -/
theorem slab_two_pow_le {N u : ℕ} (h : 2 ^ N ≤ u) (P : ℕ) :
    (2 : ℝ) ^ ((2 * N + 6) * P) ≤ 2 ^ (6 * P) * (u : ℝ) ^ (2 * P) := by
  have e : (2 : ℝ) ^ ((2 * N + 6) * P) = 2 ^ (6 * P) * ((2 : ℝ) ^ N) ^ (2 * P) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [e]
  have h' : (2 : ℝ) ^ N ≤ u := by exact_mod_cast h
  gcongr

theorem slab_endLevel_ge {D : ℕ} (hD : 1 ≤ D) (k j : ℕ) : 2 ^ (k + j) ≤ endLevel D k j := by
  unfold endLevel
  exact Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hD)

/-- `endA (k + u) ≤ (1/2)^u`. -/
theorem slab_endA_add_le (k u : ℕ) : endA (k + u) ≤ (1 / 2) ^ u := by
  rw [endA_add]
  calc endA k * endA u ≤ 1 * endA u :=
        mul_le_mul_of_nonneg_right (endA_le_one k) (endA_pos u).le
    _ = (1 / 2) ^ u := one_mul _

/-- `c δ 2^u ≤ c δ / endA (k + u)`. -/
theorem slab_div_endA_ge {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 ≤ δ) (k u : ℕ) :
    c * δ * 2 ^ u ≤ c * δ / endA (k + u) := by
  have hA : 0 < endA (k + u) := endA_pos _
  rw [le_div_iff₀ hA]
  have h1 : (2 : ℝ) ^ u * endA (k + u) ≤ 1 := by
    calc (2 : ℝ) ^ u * endA (k + u) ≤ 2 ^ u * (1 / 2) ^ u := by
          gcongr; exact slab_endA_add_le k u
      _ = 1 := by rw [← mul_pow]; norm_num
  calc c * δ * 2 ^ u * endA (k + u) = c * δ * (2 ^ u * endA (k + u)) := by ring
    _ ≤ c * δ * 1 := by gcongr
    _ = c * δ := mul_one _

/-- **The three conditions at fine level `j` of block `k`** (exponential spacing (G), depth, failure), for every
tolerance `δ ∈ [2^{-(2k+j+6)}, 1]`, once `k + j` is large. Target failure `2^{-(tk+j+1)}`. -/
theorem slab_fine_cond {B M C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (t : ℕ) :
    ∃ N₀ : ℕ, ∀ k j : ℕ, N₀ ≤ k + j → ∀ δ : ℝ, (1 / 2 : ℝ) ^ (2 * k + j + 6) ≤ δ → δ ≤ 1 →
      endA (k + endLevel (slabD B) k j) ≤ Real.exp (-(C * endA k ^ (-B) * δ ^ (-B))) ∧
      C * δ ^ (-M) * Real.log (C / δ) ≤ c * δ / endA (k + endLevel (slabD B) k j) ∧
      ((2 : ℝ) ^ endLevel (slabD B) k (j + 1) + 1) *
        (C * δ ^ (-M) * Real.exp (-(c * δ ^ M * (c * δ / endA (k + endLevel (slabD B) k j))))) ≤
        (1 / 2) ^ (t * k + j + 1) := by
  set B' := ⌈B⌉₊
  set M' := ⌈M⌉₊
  set D := slabD B with hDdef
  have hD1 : 1 ≤ D := one_le_slabD B
  have hC0 : 0 < C := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  set K₁ : ℝ := 2 ^ D + 3 + 8 * M' + t with hK₁
  obtain ⟨N₁, hN₁⟩ := (endpt_eventually_le_two_pow (C * 2 ^ (6 * B') / Real.log 2)).exists_forall_of_atTop
  obtain ⟨U₂, hU₂⟩ := (slab_ev_poly (C ^ 2 * 2 ^ (6 * (M' + 2)) / c) (2 * (M' + 2))).exists_forall_of_atTop
  obtain ⟨U₃, hU₃⟩ := (slab_ev_poly ((C + K₁) * 2 ^ (6 * (M' + 1)) / c ^ 2)
    (2 * (M' + 1) + 1)).exists_forall_of_atTop
  refine ⟨max N₁ (max U₂ U₃), fun k j hkj δ hδn hδ1 => ?_⟩
  set N := k + j with hNdef
  set u := endLevel D k j with hudef
  set e := 2 * N + 6 with hedef
  have hδe : (1 / 2 : ℝ) ^ e ≤ δ :=
    le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) hδn
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδe
  have h2N : 2 ^ N ≤ u := slab_endLevel_ge hD1 k j
  have hNu : N ≤ u := le_trans (Nat.lt_two_pow_self).le h2N
  have hu1 : (1 : ℝ) ≤ u := by
    have : 1 ≤ u := le_trans Nat.one_le_two_pow h2N
    exact_mod_cast this
  have hu0 : (0 : ℝ) < u := by linarith
  have hNu' : (N : ℝ) ≤ u := by exact_mod_cast hNu
  have hneg : δ ^ (-M) ≤ 2 ^ (e * M') := endpt_rpow_neg_le hδ0 hδ1 hδe
  have hpos : (1 / 2 : ℝ) ^ (e * M') ≤ δ ^ M := endpt_pow_le_rpow hδ0 hδ1 hδe
  have hlogδ : Real.log (C / δ) ≤ C * 2 ^ e := endpt_log_div_le hδ0 hC hδe
  have hw := slab_div_endA_ge hc.le hδ0.le k u
  refine ⟨?_, ?_, ?_⟩
  · -- (G)
    have hx0 : 0 < endA k * δ := mul_pos (endA_pos k) hδ0
    have hx1 : endA k * δ ≤ 1 := by
      calc endA k * δ ≤ 1 * 1 := mul_le_mul (endA_le_one k) hδ1 hδ0.le zero_le_one
        _ = 1 := one_mul 1
    have hxn : (1 / 2 : ℝ) ^ (3 * N + 6) ≤ endA k * δ := by
      calc (1 / 2 : ℝ) ^ (3 * N + 6) ≤ (1 / 2) ^ (k + (2 * k + j + 6)) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
        _ = endA k * (1 / 2) ^ (2 * k + j + 6) := by rw [pow_add]; rfl
        _ ≤ endA k * δ := by gcongr; exact (endA_pos k).le
    have hrw : endA k ^ (-B) * δ ^ (-B) = (endA k * δ) ^ (-B) :=
      (Real.mul_rpow (endA_pos k).le hδ0.le).symm
    have hcrude : (endA k * δ) ^ (-B) ≤ (2 : ℝ) ^ ((3 * N + 6) * B') := endpt_rpow_neg_le hx0 hx1 hxn
    have hN := hN₁ N (le_trans (le_max_left _ _) hkj)
    have hu : (2 : ℝ) ^ (N + 3 * B' * N) ≤ u := by
      have h1 : N + 3 * B' * N = D * N := by simp only [hDdef, slabD, B']; ring
      rw [h1]
      have : (2 : ℝ) ^ (D * N) = (u : ℝ) := by
        simp only [hudef, endLevel, hNdef]; push_cast; ring_nf
      rw [this]
    have hkey : C * (2 : ℝ) ^ ((3 * N + 6) * B') ≤ u * Real.log 2 := by
      have e1 : (2 : ℝ) ^ ((3 * N + 6) * B') = 2 ^ (6 * B') * 2 ^ (3 * B' * N) := by
        rw [← pow_add]; congr 1; ring
      rw [e1]
      calc C * (2 ^ (6 * B') * 2 ^ (3 * B' * N))
          = (C * 2 ^ (6 * B') / Real.log 2) * 2 ^ (3 * B' * N) * Real.log 2 := by field_simp
        _ ≤ 2 ^ N * 2 ^ (3 * B' * N) * Real.log 2 := by gcongr
        _ = 2 ^ (N + 3 * B' * N) * Real.log 2 := by rw [← pow_add]
        _ ≤ u * Real.log 2 := by gcongr
    calc endA (k + u) ≤ endA u := endA_anti (by omega)
      _ = Real.exp (-(u * Real.log 2)) := endpt_half_pow_eq_exp u
      _ ≤ Real.exp (-(C * endA k ^ (-B) * δ ^ (-B))) := by
          rw [Real.exp_le_exp, neg_le_neg_iff, mul_assoc, hrw]
          calc C * (endA k * δ) ^ (-B) ≤ C * 2 ^ ((3 * N + 6) * B') := by gcongr
            _ ≤ u * Real.log 2 := hkey
  · -- depth
    have hU := hU₂ u (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hkj hNu))
    have hP := slab_two_pow_le h2N (M' + 2)
    have h1 : C * δ ^ (-M) * Real.log (C / δ) ≤ C ^ 2 * 2 ^ (e * (M' + 1)) := by
      calc C * δ ^ (-M) * Real.log (C / δ) ≤ C * 2 ^ (e * M') * (C * 2 ^ e) := by
            have : 0 ≤ Real.log (C / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
            gcongr
        _ = C ^ 2 * 2 ^ (e * (M' + 1)) := by rw [mul_add, mul_one, pow_add]; ring
    have h2 : C ^ 2 * 2 ^ (e * (M' + 1)) ≤ c * δ * 2 ^ u := by
      have h3 : C ^ 2 * 2 ^ (e * (M' + 2)) ≤ c * 2 ^ u := by
        have h5 : C ^ 2 * 2 ^ (6 * (M' + 2)) / c * (u : ℝ) ^ (2 * (M' + 2)) * c =
            C ^ 2 * (2 ^ (6 * (M' + 2)) * (u : ℝ) ^ (2 * (M' + 2))) := by field_simp
        calc C ^ 2 * 2 ^ (e * (M' + 2)) ≤ C ^ 2 * (2 ^ (6 * (M' + 2)) * (u : ℝ) ^ (2 * (M' + 2))) := by
              gcongr
          _ = C ^ 2 * 2 ^ (6 * (M' + 2)) / c * (u : ℝ) ^ (2 * (M' + 2)) * c := h5.symm
          _ ≤ 2 ^ u * c := by gcongr
          _ = c * 2 ^ u := mul_comm _ _
      have e2 : (2 : ℝ) ^ (e * (M' + 2)) = 2 ^ (e * (M' + 1)) * 2 ^ e := by
        rw [← pow_add, show e * (M' + 2) = e * (M' + 1) + e by ring]
      have h6 : (2 : ℝ) ^ e * δ ≥ 1 := by
        calc (1 : ℝ) = 2 ^ e * (1 / 2) ^ e := by rw [← mul_pow]; norm_num
          _ ≤ 2 ^ e * δ := by gcongr
      rw [e2] at h3
      have h7 : 0 ≤ C ^ 2 * 2 ^ (e * (M' + 1)) := by positivity
      nlinarith
    exact h1.trans (h2.trans hw)
  · -- failure
    set Y := c * δ ^ M * (c * δ / endA (k + u)) with hYdef
    set γ : ℝ := c ^ 2 * (1 / 2) ^ (e * (M' + 1)) * 2 ^ u with hγdef
    have hY : γ ≤ Y := by
      have h1 : c * (1 / 2) ^ (e * M') * (c * (1 / 2) ^ e * 2 ^ u) ≤ Y := by
        rw [hYdef]
        have : c * (1 / 2) ^ e * 2 ^ u ≤ c * δ / endA (k + u) :=
          le_trans (by gcongr) hw
        gcongr
      have e1 : c * (1 / 2 : ℝ) ^ (e * M') * (c * (1 / 2) ^ e * 2 ^ u) = γ := by
        rw [hγdef, mul_add, mul_one, pow_add]; ring
      linarith
    set a : ℕ := 2 ^ D * u + 1 + e * M' with hadef
    have hlogC : Real.log C ≤ C := by
      have := Real.log_le_sub_one_of_pos hC0; linarith
    have hE : Real.log C + ((a + (t * k + j + 1) : ℕ) : ℝ) * Real.log 2 ≤ (C + K₁) * u := by
      have hcast : ((a + (t * k + j + 1) : ℕ) : ℝ) =
          2 ^ D * (u : ℝ) + 1 + (2 * (N : ℝ) + 6) * M' + (t * k + j + 1) := by
        rw [hadef, hedef]; push_cast; ring
      have hM'0 : (0 : ℝ) ≤ M' := Nat.cast_nonneg _
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      have hku : (k : ℝ) ≤ u := by exact_mod_cast (show k ≤ u by omega)
      have hju : (j : ℝ) ≤ u := by exact_mod_cast (show j ≤ u by omega)
      have htk : (t : ℝ) * k ≤ t * u := mul_le_mul_of_nonneg_left hku ht0
      have he8 : (2 * (N : ℝ) + 6) * M' ≤ (8 * u) * M' :=
        mul_le_mul_of_nonneg_right (by linarith) hM'0
      have hsum : 2 ^ D * (u : ℝ) + 1 + (2 * (N : ℝ) + 6) * M' + (t * k + j + 1) ≤ K₁ * u := by
        rw [hK₁]
        have : (2 ^ D + 3 + 8 * (M' : ℝ) + t) * u = 2 ^ D * u + 3 * u + (8 * u) * M' + t * u := by ring
        rw [this]
        linarith
      have hpos' : 0 ≤ 2 ^ D * (u : ℝ) + 1 + (2 * (N : ℝ) + 6) * M' + (t * k + j + 1) := by positivity
      rw [hcast]
      have h1 : (2 ^ D * (u : ℝ) + 1 + (2 * (N : ℝ) + 6) * M' + (t * k + j + 1)) * Real.log 2 ≤ K₁ * u :=
        (mul_le_of_le_one_right hpos' hlog2').trans hsum
      have h2 : C ≤ C * u := le_mul_of_one_le_right hC0.le hu1
      have h3 : (C + K₁) * (u : ℝ) = C * u + K₁ * u := by ring
      rw [h3]
      linarith
    have hasymp : (C + K₁) * u ≤ γ := by
      have hU := hU₃ u (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_trans hkj hNu))
      have hP := slab_two_pow_le h2N (M' + 1)
      have hK0 : 0 ≤ C + K₁ := by positivity
      have hc2 : 0 < c ^ 2 := by positivity
      -- `(C + K₁) u 2^{e(M'+1)} ≤ c² 2^u`
      have h1 : (C + K₁) * u * 2 ^ (e * (M' + 1)) ≤ c ^ 2 * 2 ^ u := by
        have h5 : (C + K₁) * 2 ^ (6 * (M' + 1)) / c ^ 2 * (u : ℝ) ^ (2 * (M' + 1) + 1) * c ^ 2 =
            (C + K₁) * u * (2 ^ (6 * (M' + 1)) * (u : ℝ) ^ (2 * (M' + 1))) := by
          field_simp; ring
        calc (C + K₁) * u * 2 ^ (e * (M' + 1)) ≤
              (C + K₁) * u * (2 ^ (6 * (M' + 1)) * (u : ℝ) ^ (2 * (M' + 1))) := by gcongr
          _ = (C + K₁) * 2 ^ (6 * (M' + 1)) / c ^ 2 * (u : ℝ) ^ (2 * (M' + 1) + 1) * c ^ 2 := h5.symm
          _ ≤ 2 ^ u * c ^ 2 := by gcongr
          _ = c ^ 2 * 2 ^ u := mul_comm _ _
      have hhalf : (1 / 2 : ℝ) ^ (e * (M' + 1)) * 2 ^ (e * (M' + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      rw [hγdef]
      calc (C + K₁) * u = (C + K₁) * u * 2 ^ (e * (M' + 1)) * (1 / 2) ^ (e * (M' + 1)) := by
            rw [mul_assoc ((C + K₁) * u), mul_comm (2 ^ _), hhalf, mul_one]
        _ ≤ c ^ 2 * 2 ^ u * (1 / 2) ^ (e * (M' + 1)) := by gcongr
        _ = c ^ 2 * (1 / 2) ^ (e * (M' + 1)) * 2 ^ u := by ring
    have hlev : endLevel D k (j + 1) = 2 ^ D * u := endLevel_succ D k j
    have hpre : ((2 : ℝ) ^ endLevel D k (j + 1) + 1) ≤ 2 ^ (2 ^ D * u + 1) := by
      rw [hlev, pow_succ]
      have : (1 : ℝ) ≤ 2 ^ (2 ^ D * u) := one_le_pow₀ (by norm_num)
      linarith
    calc ((2 : ℝ) ^ endLevel D k (j + 1) + 1) * (C * δ ^ (-M) * Real.exp (-Y))
        ≤ 2 ^ (2 ^ D * u + 1) * (C * 2 ^ (e * M') * Real.exp (-Y)) := by gcongr
      _ = (2 : ℝ) ^ a * C * Real.exp (-Y) := by rw [hadef, pow_add (2 : ℝ) (2 ^ D * u + 1)]; ring
      _ ≤ (1 / 2) ^ (t * k + j + 1) := endpt_mul_exp_le hC0 (hE.trans (hasymp.trans hY))

/-- **The two conditions of the bridge of block `k`** (depth and failure; the seed replaces (G)), for every tolerance
`δ ∈ [2^{-(2k+3)}, 1]`, once `k` is large. Target failure `2^{-tk}`. -/
theorem slab_bridge_cond {B M C c : ℝ} (hC : 1 ≤ C) (hc : 0 < c) (t : ℕ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ δ : ℝ, (1 / 2 : ℝ) ^ (2 * k + 3) ≤ δ → δ ≤ 1 →
      C * δ ^ (-M) * Real.log (C / δ) ≤ c * δ / endA (k + slabL B M * k) ∧
      ((2 : ℝ) ^ endLevel (slabD B) k 0 + 1) *
        (C * δ ^ (-M) * Real.exp (-(c * δ ^ M * (c * δ / endA (k + slabL B M * k))))) ≤
        (1 / 2) ^ (t * k) := by
  set M' := ⌈M⌉₊
  set D := slabD B with hDdef
  set L := slabL B M with hLdef
  have hD1 : 1 ≤ D := one_le_slabD B
  have hC0 : 0 < C := by linarith
  have hlog2' : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
  set K : ℝ := C + 2 + 5 * M' + t with hK
  obtain ⟨k₁, hk₁⟩ := (endpt_eventually_le_two_pow (C ^ 2 * 2 ^ (3 * (M' + 2)) / c)).exists_forall_of_atTop
  obtain ⟨k₂, hk₂⟩ := (endpt_eventually_le_two_pow (K * 2 ^ (3 * (M' + 1)) / c ^ 2)).exists_forall_of_atTop
  refine ⟨max k₁ k₂, fun k hk δ hδe hδ1 => ?_⟩
  set e := 2 * k + 3 with hedef
  set u := endLevel D k 0 with hudef
  have hδ0 : 0 < δ := lt_of_lt_of_le (by positivity) hδe
  have hneg : δ ^ (-M) ≤ 2 ^ (e * M') := endpt_rpow_neg_le hδ0 hδ1 hδe
  have hpos : (1 / 2 : ℝ) ^ (e * M') ≤ δ ^ M := endpt_pow_le_rpow hδ0 hδ1 hδe
  have hlogδ : Real.log (C / δ) ≤ C * 2 ^ e := endpt_log_div_le hδ0 hC hδe
  have hw := slab_div_endA_ge hc.le hδ0.le k (L * k)
  have hLk : L * k = 2 * k * (M' + 2) + (D + 1) * k := by
    simp only [hLdef, slabL, M', hDdef]; ring
  have hLk' : L * k = 2 * k * (M' + 1) + D * k + 3 * k := by
    simp only [hLdef, slabL, M', hDdef]; ring
  have h2e : (2 : ℝ) ^ e * δ ≥ 1 := by
    calc (1 : ℝ) = 2 ^ e * (1 / 2) ^ e := by rw [← mul_pow]; norm_num
      _ ≤ 2 ^ e * δ := by gcongr
  have hku : 2 ^ k ≤ u := by
    have := slab_endLevel_ge hD1 k 0
    simpa using this
  have hu1 : (1 : ℝ) ≤ u := by
    have : 1 ≤ u := le_trans Nat.one_le_two_pow hku
    exact_mod_cast this
  have hku' : (k : ℝ) ≤ u := by
    have : k ≤ u := le_trans (Nat.lt_two_pow_self).le hku
    exact_mod_cast this
  have huD : (u : ℝ) = 2 ^ (D * k) := by
    simp only [hudef, endLevel, add_zero]; push_cast; ring
  refine ⟨?_, ?_⟩
  · -- depth
    have h1 : C * δ ^ (-M) * Real.log (C / δ) ≤ C ^ 2 * 2 ^ (e * (M' + 1)) := by
      calc C * δ ^ (-M) * Real.log (C / δ) ≤ C * 2 ^ (e * M') * (C * 2 ^ e) := by
            have : 0 ≤ Real.log (C / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
            gcongr
        _ = C ^ 2 * 2 ^ (e * (M' + 1)) := by
            rw [show e * (M' + 1) = e * M' + e by ring, pow_add]; ring
    have h3 : C ^ 2 * 2 ^ (e * (M' + 2)) ≤ c * 2 ^ (L * k) := by
      have hk1 := hk₁ k (le_trans (le_max_left _ _) hk)
      have e1 : (2 : ℝ) ^ (e * (M' + 2)) = 2 ^ (3 * (M' + 2)) * 2 ^ (2 * k * (M' + 2)) := by
        rw [← pow_add, hedef]; congr 1; ring
      have e2 : (2 : ℝ) ^ (L * k) = 2 ^ (2 * k * (M' + 2)) * (2 ^ k * 2 ^ (D * k)) := by
        rw [hLk, ← pow_add, ← pow_add]; congr 1; ring
      have hDk : (1 : ℝ) ≤ 2 ^ (D * k) := one_le_pow₀ (by norm_num)
      rw [e1, e2]
      have hq : (0 : ℝ) < 2 ^ (2 * k * (M' + 2)) := by positivity
      have h4 : C ^ 2 * 2 ^ (3 * (M' + 2)) ≤ c * 2 ^ k := by
        have := (div_le_iff₀ hc).1 hk1
        linarith
      calc C ^ 2 * (2 ^ (3 * (M' + 2)) * 2 ^ (2 * k * (M' + 2)))
          = (C ^ 2 * 2 ^ (3 * (M' + 2))) * 2 ^ (2 * k * (M' + 2)) := by ring
        _ ≤ (c * 2 ^ k) * 2 ^ (2 * k * (M' + 2)) := by gcongr
        _ ≤ (c * 2 ^ k) * 2 ^ (2 * k * (M' + 2)) * 2 ^ (D * k) :=
            le_mul_of_one_le_right (by positivity) hDk
        _ = c * (2 ^ (2 * k * (M' + 2)) * (2 ^ k * 2 ^ (D * k))) := by ring
    have h2 : C ^ 2 * 2 ^ (e * (M' + 1)) ≤ c * δ * 2 ^ (L * k) := by
      have e2 : (2 : ℝ) ^ (e * (M' + 2)) = 2 ^ (e * (M' + 1)) * 2 ^ e := by
        rw [← pow_add, show e * (M' + 2) = e * (M' + 1) + e by ring]
      rw [e2] at h3
      have h7 : 0 ≤ C ^ 2 * 2 ^ (e * (M' + 1)) := by positivity
      calc C ^ 2 * 2 ^ (e * (M' + 1)) ≤ C ^ 2 * 2 ^ (e * (M' + 1)) * (2 ^ e * δ) :=
            le_mul_of_one_le_right h7 h2e
        _ = C ^ 2 * (2 ^ (e * (M' + 1)) * 2 ^ e) * δ := by ring
        _ ≤ c * 2 ^ (L * k) * δ := by gcongr
        _ = c * δ * 2 ^ (L * k) := by ring
    exact h1.trans (h2.trans hw)
  · -- failure
    set Y := c * δ ^ M * (c * δ / endA (k + L * k)) with hYdef
    set γ : ℝ := c ^ 2 * (1 / 2) ^ (e * (M' + 1)) * 2 ^ (L * k) with hγdef
    have hY : γ ≤ Y := by
      have h1 : c * (1 / 2) ^ (e * M') * (c * (1 / 2) ^ e * 2 ^ (L * k)) ≤ Y := by
        rw [hYdef]
        have : c * (1 / 2) ^ e * 2 ^ (L * k) ≤ c * δ / endA (k + L * k) :=
          le_trans (by gcongr) hw
        gcongr
      have e1 : c * (1 / 2 : ℝ) ^ (e * M') * (c * (1 / 2) ^ e * 2 ^ (L * k)) = γ := by
        rw [hγdef, show e * (M' + 1) = e * M' + e by ring, pow_add]; ring
      linarith
    set a : ℕ := u + 1 + e * M' with hadef
    have hlogC : Real.log C ≤ C := by
      have := Real.log_le_sub_one_of_pos hC0; linarith
    have hE : Real.log C + ((a + t * k : ℕ) : ℝ) * Real.log 2 ≤ K * u := by
      have hcast : ((a + t * k : ℕ) : ℝ) = (u : ℝ) + 1 + (2 * (k : ℝ) + 3) * M' + t * k := by
        rw [hadef, hedef]; push_cast; ring
      have hM'0 : (0 : ℝ) ≤ M' := Nat.cast_nonneg _
      have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
      have htk : (t : ℝ) * k ≤ t * u := mul_le_mul_of_nonneg_left hku' ht0
      have he5 : (2 * (k : ℝ) + 3) * M' ≤ (5 * u) * M' :=
        mul_le_mul_of_nonneg_right (by linarith) hM'0
      have hsum : (u : ℝ) + 1 + (2 * (k : ℝ) + 3) * M' + t * k ≤ (2 + 5 * M' + t) * u := by
        have : (2 + 5 * (M' : ℝ) + t) * u = 2 * u + (5 * u) * M' + t * u := by ring
        rw [this]
        linarith
      have hpos' : 0 ≤ (u : ℝ) + 1 + (2 * (k : ℝ) + 3) * M' + t * k := by positivity
      rw [hcast]
      have h1 : ((u : ℝ) + 1 + (2 * (k : ℝ) + 3) * M' + t * k) * Real.log 2 ≤ (2 + 5 * M' + t) * u :=
        (mul_le_of_le_one_right hpos' hlog2').trans hsum
      have h2 : C ≤ C * u := le_mul_of_one_le_right hC0.le hu1
      have h3 : K * (u : ℝ) = C * u + (2 + 5 * M' + t) * u := by rw [hK]; ring
      rw [h3]
      linarith
    have hasymp : K * u ≤ γ := by
      have hk2 := hk₂ k (le_trans (le_max_right _ _) hk)
      have hK0 : 0 ≤ K := by positivity
      have hc2 : 0 < c ^ 2 := by positivity
      have hγ' : γ = c ^ 2 * (1 / 2) ^ (3 * (M' + 1)) * 2 ^ (3 * k) * u := by
        rw [hγdef, huD, hLk']
        have e1 : (1 / 2 : ℝ) ^ (e * (M' + 1)) = (1 / 2) ^ (3 * (M' + 1)) * (1 / 2) ^ (2 * k * (M' + 1)) := by
          rw [← pow_add, hedef]; congr 1; ring
        rw [e1, pow_add, pow_add]
        have e3 : (1 / 2 : ℝ) ^ (2 * k * (M' + 1)) * 2 ^ (2 * k * (M' + 1)) = 1 := by
          rw [← mul_pow]; norm_num
        calc c ^ 2 * ((1 / 2) ^ (3 * (M' + 1)) * (1 / 2) ^ (2 * k * (M' + 1))) *
              (2 ^ (2 * k * (M' + 1)) * 2 ^ (D * k) * 2 ^ (3 * k))
            = c ^ 2 * (1 / 2) ^ (3 * (M' + 1)) * 2 ^ (3 * k) * 2 ^ (D * k) *
              ((1 / 2) ^ (2 * k * (M' + 1)) * 2 ^ (2 * k * (M' + 1))) := by ring
          _ = _ := by rw [e3, mul_one]
      rw [hγ']
      have h4 : K ≤ c ^ 2 * (1 / 2) ^ (3 * (M' + 1)) * 2 ^ (3 * k) := by
        have h5 := (div_le_iff₀ hc2).1 hk2
        have h6 : (2 : ℝ) ^ k ≤ 2 ^ (3 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
        have h7 : (1 / 2 : ℝ) ^ (3 * (M' + 1)) * 2 ^ (3 * (M' + 1)) = 1 := by
          rw [← mul_pow]; norm_num
        calc K = K * 2 ^ (3 * (M' + 1)) * (1 / 2) ^ (3 * (M' + 1)) := by
              rw [mul_assoc, mul_comm (2 ^ _), h7, mul_one]
          _ ≤ 2 ^ k * c ^ 2 * (1 / 2) ^ (3 * (M' + 1)) := by gcongr
          _ ≤ 2 ^ (3 * k) * c ^ 2 * (1 / 2) ^ (3 * (M' + 1)) := by gcongr
          _ = c ^ 2 * (1 / 2) ^ (3 * (M' + 1)) * 2 ^ (3 * k) := by ring
      exact mul_le_mul_of_nonneg_right h4 (by positivity)
    have hpre : ((2 : ℝ) ^ u + 1) ≤ 2 ^ (u + 1) := by
      rw [pow_succ]
      have : (1 : ℝ) ≤ 2 ^ u := one_le_pow₀ (by norm_num)
      linarith
    calc ((2 : ℝ) ^ u + 1) * (C * δ ^ (-M) * Real.exp (-Y))
        ≤ 2 ^ (u + 1) * (C * 2 ^ (e * M') * Real.exp (-Y)) := by gcongr
      _ = (2 : ℝ) ^ a * C * Real.exp (-Y) := by rw [hadef, pow_add (2 : ℝ) (u + 1)]; ring
      _ ≤ (1 / 2) ^ (t * k) := endpt_mul_exp_le hC0 (hE.trans (hasymp.trans hY))

/-! ## The deterministic part: chains to the base grid and the good event of a slab -/

section Deterministic

variable {d : ℕ}

/-- **The chain to the base grid.** If every level-`0` node is within `ε/8` of its base parent and every
level-`(j+1)` node within `ε 2^{-j-6}` of its level-`j` parent (in `supd_R` of the logarithmic profiles), then every
node of level `j` has a base ancestor within `ε(1/8 + (1 - 2^{-j})/32)` (profiles) and within
`a 2^{-q_b} (2 - 2^{-j})` (parameters). -/
theorem slab_chain_aux {F : ℝ → C(Rd d × Rd d, ℝ)} {R ε : ℝ} {k qb : ℕ} {q : ℕ → ℕ} (hε : 0 ≤ ε)
    (hq : ∀ j, qb + j + 1 ≤ q j)
    (hbridge : ∀ m ≤ 2 ^ q 0, supDistLU d R (logProfile (F (endNode k qb (endPar (q 0) qb m))))
      (logProfile (F (endNode k (q 0) m))) ≤ ENNReal.ofReal (ε / 8))
    (hfine : ∀ j, ∀ m ≤ 2 ^ q (j + 1),
      supDistLU d R (logProfile (F (endNode k (q j) (endPar (q (j + 1)) (q j) m))))
        (logProfile (F (endNode k (q (j + 1)) m))) ≤ ENNReal.ofReal (ε * (1 / 2) ^ (j + 6))) :
    ∀ j, ∀ m ≤ 2 ^ q j, ∃ i ≤ 2 ^ qb,
      supDistLU d R (logProfile (F (endNode k (q j) m))) (logProfile (F (endNode k qb i))) ≤
        ENNReal.ofReal (ε * (1 / 8 + 1 / 32 * (1 - (1 / 2) ^ j))) ∧
      |endNode k (q j) m - endNode k qb i| ≤ endA (k + qb) * (2 - (1 / 2) ^ j) := by
  intro j
  induction j with
  | zero =>
    intro m hm
    refine ⟨endPar (q 0) qb m, endPar_le hm, ?_, ?_⟩
    · rw [endpt_supDistLU_comm]
      refine (hbridge m hm).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      ring
    · rw [abs_sub_comm]
      refine (abs_endNode_sub_par_le k (q 0) qb m).trans (le_of_eq ?_)
      ring
  | succ j ih =>
    intro m hm
    obtain ⟨i, hi, h1, h2⟩ := ih _ (endPar_le hm)
    refine ⟨i, hi, ?_, ?_⟩
    · have h3 := hfine j m hm
      have hj : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h4 : (0 : ℝ) ≤ ε * (1 / 8 + 1 / 32 * (1 - (1 / 2) ^ j)) :=
        mul_nonneg hε (by linarith)
      calc supDistLU d R (logProfile (F (endNode k (q (j + 1)) m))) (logProfile (F (endNode k qb i)))
          ≤ supDistLU d R (logProfile (F (endNode k (q (j + 1)) m)))
              (logProfile (F (endNode k (q j) (endPar (q (j + 1)) (q j) m)))) +
            supDistLU d R (logProfile (F (endNode k (q j) (endPar (q (j + 1)) (q j) m))))
              (logProfile (F (endNode k qb i))) := endpt_supDistLU_triangle
        _ ≤ ENNReal.ofReal (ε * (1 / 2) ^ (j + 6)) +
              ENNReal.ofReal (ε * (1 / 8 + 1 / 32 * (1 - (1 / 2) ^ j))) := by
            rw [endpt_supDistLU_comm]
            exact add_le_add h3 h1
        _ = ENNReal.ofReal (ε * (1 / 8 + 1 / 32 * (1 - (1 / 2) ^ (j + 1)))) := by
            rw [← ENNReal.ofReal_add (by positivity) h4]
            congr 1
            rw [pow_add, pow_succ]
            ring
    · have h3 := abs_endNode_sub_par_le k (q (j + 1)) (q j) m
      have h5 : endA (k + q j) ≤ endA (k + qb) * (1 / 2) ^ (j + 1) := by
        calc endA (k + q j) ≤ endA (k + qb + (j + 1)) := endA_anti (by have := hq j; omega)
          _ = endA (k + qb) * (1 / 2) ^ (j + 1) := by rw [endA_add]; rfl
      calc |endNode k (q (j + 1)) m - endNode k qb i|
          ≤ |endNode k (q (j + 1)) m - endNode k (q j) (endPar (q (j + 1)) (q j) m)| +
            |endNode k (q j) (endPar (q (j + 1)) (q j) m) - endNode k qb i| := abs_sub_le _ _ _
        _ ≤ endA (k + qb) * (1 / 2) ^ (j + 1) + endA (k + qb) * (2 - (1 / 2) ^ j) := by
            rw [abs_sub_comm]
            exact add_le_add (h3.trans h5) h2
        _ = endA (k + qb) * (2 - (1 / 2) ^ (j + 1)) := by rw [pow_succ]; ring

/-- `N F ≤ c` as soon as `|F| ≤ c` on `B̄_R × B̄_R`, for a functional dominated by the sup on `B̄_R × B̄_R`. -/
theorem slab_N_le_of_bound {R : ℝ} {N : (Rd d × Rd d → ℝ) → ℝ≥0∞}
    (hNsup : ∀ F, N F ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)|)
    (F : Rd d × Rd d → ℝ) {c : ℝ}
    (h : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R, |F (x, y)| ≤ c) :
    N F ≤ ENNReal.ofReal c :=
  (hNsup F).trans (iSup₂_le fun x hx => iSup₂_le fun y hy => ENNReal.ofReal_le_ofReal (h x hx y hy))

/-- The iterated supremum over `B̄_R`, `B̄_R` is at most the supremum over `B̄_R × B̄_R`. -/
theorem slab_iSup_le_pairSup {R : ℝ} (F : Rd d × Rd d → ℝ) :
    (⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
      ENNReal.ofReal |F (x, y)|) ≤
    ⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R), ENNReal.ofReal |F q| :=
  iSup₂_le fun x hx => iSup₂_le fun y hy =>
    le_iSup₂_of_le (f := fun (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) =>
      ENNReal.ofReal |F q|) (x, y) ⟨hx, hy⟩ le_rfl

/-- Pointwise bound from the pair supremum. -/
theorem slab_abs_le_of_pairSup_le {R c : ℝ} (hc : 0 ≤ c) {F : Rd d × Rd d → ℝ}
    (h : (⨆ (q : Rd d × Rd d) (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
      ENNReal.ofReal |F q|) ≤ ENNReal.ofReal c) :
    ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R, |F (x, y)| ≤ c := by
  intro x hx y hy
  have h1 := (le_iSup₂_of_le (f := fun (q : Rd d × Rd d)
    (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) => ENNReal.ofReal |F q|) (x, y) ⟨hx, hy⟩
      le_rfl).trans h
  exact (ENNReal.ofReal_le_ofReal_iff hc).1 h1

/-- `‖x - y‖ ≤ 2R` on `B̄_R × B̄_R`. -/
theorem slab_norm_sub_le {R : ℝ} {x y : Rd d} (hx : x ∈ closedBall (0 : Rd d) R)
    (hy : y ∈ closedBall (0 : Rd d) R) : ‖x - y‖ ≤ 2 * R := by
  rw [mem_closedBall, dist_zero_right] at hx hy
  calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
    _ ≤ 2 * R := by linarith

theorem slab_N_add_le {N : (Rd d × Rd d → ℝ) → ℝ≥0∞} (hNadd : ∀ F G, N (F + G) ≤ N F + N G)
    {F G : Rd d × Rd d → ℝ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hF : N F ≤ ENNReal.ofReal x) (hG : N G ≤ ENNReal.ofReal y) : N (F + G) ≤ ENNReal.ofReal (x + y) := by
  rw [ENNReal.ofReal_add hx hy]
  exact (hNadd F G).trans (add_le_add hF hG)

theorem slab_N_smul_le {N : (Rd d × Rd d → ℝ) → ℝ≥0∞}
    (hNsmul : ∀ (c : ℝ) F, N (c • F) = ENNReal.ofReal |c| * N F)
    {F : Rd d × Rd d → ℝ} {c x : ℝ} (hF : N F ≤ ENNReal.ofReal x) :
    N (c • F) ≤ ENNReal.ofReal (|c| * x) := by
  rw [hNsmul, ENNReal.ofReal_mul (abs_nonneg c)]
  gcongr

/-- **The good event controls the whole slab** (deterministic; F §7.2, last paragraph). `F ξ` is one realization of
the version, `Lf` of the length pairing; `Y ξ = F ξ - |x - y| - ξ Lf`. Hypotheses: `|Lf| ≤ 1/a` on `B̄_R × B̄_R`;
`N(Y) ≤ ε` at the base nodes; the bridge and fine chains (profiles); nonnegativity at the nodes; continuity on the
slab; `2 a 2^{-q_b} ≤ a ε`. Conclusion: `N(Y ξ) ≤ (R + 4) ε` for every `ξ` of the slab. -/
theorem slab_good {R ε : ℝ} {k qb : ℕ} {q : ℕ → ℕ} {N : (Rd d × Rd d → ℝ) → ℝ≥0∞} (hR : 0 ≤ R)
    (hNadd : ∀ F G, N (F + G) ≤ N F + N G)
    (hNsmul : ∀ (c : ℝ) F, N (c • F) = ENNReal.ofReal |c| * N F)
    (hNsup : ∀ F, N F ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)|)
    (hNmono : ∀ F G, (∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
      |F (x, y)| ≤ |G (x, y)|) → N F ≤ N G)
    {F : ℝ → C(Rd d × Rd d, ℝ)} {Lf : Rd d × Rd d → ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hq : ∀ j, qb + j + 1 ≤ q j)
    (hwb : 2 * endA (k + qb) ≤ endA k * ε)
    (hS : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R, |Lf (x, y)| ≤ 1 / endA k)
    (hcont : ContinuousOn F (Icc (endA k) (2 * endA k)))
    (hnn : ∀ q' m : ℕ, m ≤ 2 ^ q' → ∀ p, 0 ≤ F (endNode k q' m) p)
    (hbase : ∀ i ≤ 2 ^ qb,
      N (fun p => F (endNode k qb i) p - ‖p.1 - p.2‖ - endNode k qb i * Lf p) ≤ ENNReal.ofReal ε)
    (hbridge : ∀ m ≤ 2 ^ q 0, supDistLU d R (logProfile (F (endNode k qb (endPar (q 0) qb m))))
      (logProfile (F (endNode k (q 0) m))) ≤ ENNReal.ofReal (ε / 8))
    (hfine : ∀ j, ∀ m ≤ 2 ^ q (j + 1),
      supDistLU d R (logProfile (F (endNode k (q j) (endPar (q (j + 1)) (q j) m))))
        (logProfile (F (endNode k (q (j + 1)) m))) ≤ ENNReal.ofReal (ε * (1 / 2) ^ (j + 6))) :
    ∀ ξ ∈ Icc (endA k) (2 * endA k),
      N (fun p => F ξ p - ‖p.1 - p.2‖ - ξ * Lf p) ≤ ENNReal.ofReal ((R + 4) * ε) := by
  set a := endA k with hadef
  have ha : 0 < a := endA_pos k
  have hNL : N Lf ≤ ENNReal.ofReal (1 / a) := slab_N_le_of_bound hNsup Lf hS
  have hchain := slab_chain_aux hε0 hq hbridge hfine
  -- the bound at the nodes
  have hnode : ∀ j, ∀ m ≤ 2 ^ q j,
      N (fun p => F (endNode k (q j) m) p - ‖p.1 - p.2‖ - endNode k (q j) m * Lf p) ≤
        ENNReal.ofReal ((R + 4) * ε) := by
    intro j m hm
    obtain ⟨i, hi, h1, h2⟩ := hchain j m hm
    set t := endNode k (q j) m with htdef
    set s := endNode k qb i with hsdef
    have hs := endNode_mem (k := k) hi
    have hj : (1 / 2 : ℝ) ^ j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hj0 : (0 : ℝ) ≤ (1 / 2) ^ j := by positivity
    have h1' : supDistLU d R (logProfile (F t)) (logProfile (F s)) ≤ ENNReal.ofReal (ε / 4) :=
      h1.trans (ENNReal.ofReal_le_ofReal (by nlinarith))
    have hts : |t - s| ≤ a * ε := by
      calc |t - s| ≤ endA (k + qb) * (2 - (1 / 2) ^ j) := h2
        _ ≤ endA (k + qb) * 2 := mul_le_mul_of_nonneg_left (by linarith) (endA_pos _).le
        _ ≤ a * ε := by linarith
    -- pointwise inversion of the logarithm
    have hpt : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
        |F t (x, y) - F s (x, y)| ≤ |(((ε / 2 : ℝ)) • (fun p : Rd d × Rd d => 1 + F s p)) (x, y)| := by
      intro x hx y hy
      have hp : (x, y) ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R := ⟨hx, hy⟩
      have h3 := endpt_abs_sub_le_of_supDistLU_le (by positivity) h1' hp
      rw [endpt_logProfile_apply, endpt_logProfile_apply,
        abs_of_nonneg (hnn _ _ hm (x, y)), abs_of_nonneg (hnn _ _ hi (x, y))] at h3
      have h4 : |F t (x, y) - F s (x, y)| ≤ 2 * (1 + F s (x, y)) * (ε / 4) :=
        endpt_abs_sub_le_of_abs_log_sub_le (hnn _ _ hm (x, y)) (hnn _ _ hi (x, y)) (by linarith) h3
      calc |F t (x, y) - F s (x, y)| ≤ 2 * (1 + F s (x, y)) * (ε / 4) := h4
        _ = ε / 2 * (1 + F s (x, y)) := by ring
        _ ≤ |ε / 2 * (1 + F s (x, y))| := le_abs_self _
        _ = |(((ε / 2 : ℝ)) • (fun p : Rd d × Rd d => 1 + F s p)) (x, y)| := rfl
    have hdiff : N (fun p => F t p - F s p) ≤ ENNReal.ofReal (ε / 2 * (4 + 2 * R)) := by
      refine (hNmono _ _ hpt).trans ?_
      have hsum : N (fun p => 1 + F s p) ≤ ENNReal.ofReal (4 + 2 * R) := by
        have heq : (fun p : Rd d × Rd d => 1 + F s p) =
            ((fun _ => (1 : ℝ)) + fun p : Rd d × Rd d => ‖p.1 - p.2‖) +
              (s • Lf + fun p => F s p - ‖p.1 - p.2‖ - s * Lf p) := by
          funext p
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        have hN1 : N (fun _ => (1 : ℝ)) ≤ ENNReal.ofReal 1 :=
          slab_N_le_of_bound hNsup _ fun _ _ _ _ => by simp
        have hNe : N (fun p : Rd d × Rd d => ‖p.1 - p.2‖) ≤ ENNReal.ofReal (2 * R) :=
          slab_N_le_of_bound hNsup _ fun x hx y hy => by
            rw [abs_of_nonneg (norm_nonneg _)]; exact slab_norm_sub_le hx hy
        have hNs : N (s • Lf) ≤ ENNReal.ofReal (|s| * (1 / a)) := slab_N_smul_le hNsmul hNL
        have hs2 : |s| * (1 / a) ≤ 2 := by
          rw [abs_of_pos (ha.trans_le hs.1), mul_one_div, div_le_iff₀ ha]
          linarith [hs.2]
        have hNY := hbase i hi
        rw [heq]
        refine (slab_N_add_le hNadd (by linarith) (by positivity) (slab_N_add_le hNadd (by norm_num)
          (by linarith) hN1 hNe) (slab_N_add_le hNadd (by positivity) hε0 hNs hNY)).trans
          (ENNReal.ofReal_le_ofReal ?_)
        linarith
      rw [hNsmul, abs_of_nonneg (by positivity), ENNReal.ofReal_mul (by positivity)]
      gcongr
    have heq : (fun p : Rd d × Rd d => F t p - ‖p.1 - p.2‖ - t * Lf p) =
        ((fun p => F s p - ‖p.1 - p.2‖ - s * Lf p) + fun p => F t p - F s p) + (-(t - s)) • Lf := by
      funext p
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hNL' : N ((-(t - s)) • Lf) ≤ ENNReal.ofReal (|-(t - s)| * (1 / a)) := slab_N_smul_le hNsmul hNL
    have hlin : |-(t - s)| * (1 / a) ≤ ε := by
      rw [abs_neg, mul_one_div, div_le_iff₀ ha]
      linarith
    rw [heq]
    refine (slab_N_add_le hNadd (by positivity) (by positivity)
      (slab_N_add_le hNadd hε0 (by positivity) (hbase i hi) hdiff) hNL').trans
      (ENNReal.ofReal_le_ofReal ?_)
    nlinarith
  -- continuity extends the bound from the nodes to the slab
  intro ξ hξ
  have hK : IsCompact (closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) :=
    (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  choose m hm hclose using fun j => exists_endNode_near hξ (q j)
  set t : ℕ → ℝ := fun j => endNode k (q j) (m j) with htdef
  have hA0 : Tendsto (fun j : ℕ => endA (k + q j)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun j : ℕ => endA (k + j)) atTop (𝓝 0) := by
      have := (tendsto_add_atTop_iff_nat k).2 tendsto_endA
      simpa only [add_comm] using this
    refine squeeze_zero (fun j => (endA_pos _).le) (fun j => endA_anti ?_) h1
    have := hq j
    omega
  have ht0 : Tendsto t atTop (𝓝 ξ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun j => norm_nonneg _) (fun j => ?_) hA0
    rw [Real.norm_eq_abs]
    exact hclose j
  have ht : Tendsto t atTop (𝓝[Icc (endA k) (2 * endA k)] ξ) :=
    tendsto_nhdsWithin_iff.2 ⟨ht0, Eventually.of_forall fun j => endNode_mem (hm j)⟩
  have hFt : Tendsto (fun j => F (t j)) atTop (𝓝 (F ξ)) := (hcont ξ hξ).tendsto.comp ht
  have hunif := (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.1 hFt) _ hK
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  refine ENNReal.le_of_forall_pos_le_add fun r hr _ => ?_
  have hr' : (0 : ℝ) < r := hr
  have hev1 := hunif (r / 2) (by positivity)
  have hev2 : ∀ᶠ j in atTop, endA (k + q j) * (1 / a) < r / 2 := by
    have h0 : Tendsto (fun j => endA (k + q j) * (1 / a)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hA0.mul_const (1 / a)
    exact h0.eventually (gt_mem_nhds (by positivity))
  obtain ⟨j, hj1, hj2⟩ := (hev1.and hev2).exists
  have heq : (fun p : Rd d × Rd d => F ξ p - ‖p.1 - p.2‖ - ξ * Lf p) =
      ((fun p => F (t j) p - ‖p.1 - p.2‖ - t j * Lf p) + fun p => F ξ p - F (t j) p) +
        (-(ξ - t j)) • Lf := by
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hN2 : N (fun p => F ξ p - F (t j) p) ≤ ENNReal.ofReal (r / 2) :=
    slab_N_le_of_bound hNsup _ fun x hx y hy => by
      have := hj1 (x, y) ⟨hx, hy⟩
      rw [Real.dist_eq] at this
      exact this.le
  have hN3 : N ((-(ξ - t j)) • Lf) ≤ ENNReal.ofReal (|-(ξ - t j)| * (1 / a)) := slab_N_smul_le hNsmul hNL
  have h3 : |-(ξ - t j)| * (1 / a) ≤ r / 2 := by
    rw [abs_neg, abs_sub_comm]
    exact le_trans (mul_le_mul_of_nonneg_right (hclose j) (by positivity)) hj2.le
  rw [heq]
  refine (slab_N_add_le hNadd (by positivity) (by positivity)
    (slab_N_add_le hNadd (by positivity) (by positivity) (hnode j (m j) (hm j)) hN2) hN3).trans ?_
  rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    add_assoc]
  gcongr
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Deterministic

/-! ## The events of a slab and their probabilities -/

section Events

variable {d : ℕ}

/-- The bridge event of slab `k` (tolerance `ε/8`): some level-`0` node against its base parent. -/
def slabBridge (Dt : ℝ → DistRd d → ContMetric d) (R ε : ℝ) (k qb q0 : ℕ) : Set (DistRd d) :=
  ⋃ m ∈ Finset.range (2 ^ q0 + 1),
    {g | ENNReal.ofReal (ε / 8) <
      supDistLU d R (logProfile (rho (Dt (endNode k qb (endPar q0 qb m))) g).1)
        (logProfile (rho (Dt (endNode k q0 m)) g).1)}

/-- The fine event of slab `k` (tolerance `ε 2^{-j-6}` at level `j`): some level-`(j+1)` node against its parent. -/
def slabFine (Dt : ℝ → DistRd d → ContMetric d) (R ε : ℝ) (k : ℕ) (q : ℕ → ℕ) : Set (DistRd d) :=
  ⋃ j : ℕ, ⋃ m ∈ Finset.range (2 ^ q (j + 1) + 1),
    {g | ENNReal.ofReal (ε * (1 / 2) ^ (j + 6)) <
      supDistLU d R (logProfile (rho (Dt (endNode k (q j) (endPar (q (j + 1)) (q j) m))) g).1)
        (logProfile (rho (Dt (endNode k (q (j + 1)) m)) g).1)}

/-- **The bridge** (F (7.8)): Proposition 3.7 with the seed (S) for each level-`0` node and its base parent, at
`δ = ε/8`, depth `n = c δ / (a 2^{-q_b})`, and a union bound. -/
theorem measure_slabBridge_le {Dt : ℝ → DistRd d → ContMetric d} {ξbar ps c' R B M C c ε : ℝ}
    (h37 : EndP37 d ξbar ps c' R B M C c) (hc : 0 < c) {k qb q0 : ℕ} {T : ℝ}
    (hε : 0 < ε) (hε1 : ε < 1) (hk : 2 * endA k ≤ ξbar)
    (hDt : ∀ t ∈ Icc (endA k) (2 * endA k), IsStrongExpMetric d t (distExp d t) (Dt t))
    (hseed : ∀ s ∈ Icc (endA k) (2 * endA k), ∀ t ∈ Icc (endA k) (2 * endA k), |s - t| ≤ endA (k + qb) →
      pinLaw d 10 {g | ENNReal.ofReal (c' * (ε / 8)) <
        supDistLU d 1 (rho (Dt s) g).1 (rho (Dt t) g).1} ≤ ENNReal.ofReal ps)
    (hdepth : C * (ε / 8) ^ (-M) * Real.log (C / (ε / 8)) ≤ c * (ε / 8) / endA (k + qb))
    (hfail : ((2 : ℝ) ^ q0 + 1) *
        (C * (ε / 8) ^ (-M) * Real.exp (-(c * (ε / 8) ^ M * (c * (ε / 8) / endA (k + qb))))) ≤ T) :
    normLGFLaw d (slabBridge Dt R ε k qb q0) ≤ ENNReal.ofReal T := by
  set δ := ε / 8 with hδdef
  set w := endA (k + qb) with hwdef
  set n := c * δ / w with hndef
  set b := C * δ ^ (-M) * Real.exp (-(c * δ ^ M * n)) with hbdef
  have hδ0 : 0 < δ := by positivity
  have hδ8 : δ < 1 / 8 := by rw [hδdef]; linarith
  have hw : 0 < w := endA_pos _
  have hA := endA_pos k
  have hnode : ∀ m ≤ 2 ^ q0, normLGFLaw d
      {g | ENNReal.ofReal δ < supDistLU d R
        (logProfile (rho (Dt (endNode k qb (endPar q0 qb m))) g).1)
        (logProfile (rho (Dt (endNode k q0 m)) g).1)} ≤ ENNReal.ofReal b := by
    intro m hm
    have ht := endNode_mem (k := k) (q := q0) hm
    have htb := endNode_mem (k := k) (q := qb) (endPar_le (q' := qb) hm)
    have hclose := abs_endNode_sub_par_le k q0 qb m
    have hdrift : |endNode k qb (endPar q0 qb m) - endNode k q0 m| * n ≤ c * δ := by
      calc |endNode k qb (endPar q0 qb m) - endNode k q0 m| * n ≤ w * n := by
            gcongr
        _ = c * δ := by rw [hndef]; field_simp
    exact h37 (endA k) ⟨hA, by linarith⟩ _ ⟨htb.1, htb.2.trans hk⟩ _ ⟨ht.1, ht.2.trans hk⟩ _ _
      (hDt _ htb) (hDt _ ht) δ hδ0 hδ8 n hdepth hdrift (Or.inr (hseed _ htb _ ht hclose))
  have hU := endpt_measure_biUnion_range_le (normLGFLaw d) (2 ^ q0) _ hnode
  refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
  push_cast
  exact hfail

/-- **The fine levels** (F (7.7)): Proposition 3.7 with (G) for each level-`(j+1)` node and its level-`j` parent,
at `δ_j = ε 2^{-j-6}`, depth `n = c δ_j / (a 2^{-q_j})`, union bounds over the nodes and the levels. -/
theorem measure_slabFine_le {Dt : ℝ → DistRd d → ContMetric d} {ξbar ps c' R B M C c ε : ℝ}
    (h37 : EndP37 d ξbar ps c' R B M C c) (hc : 0 < c) {k : ℕ} {q : ℕ → ℕ} {T : ℕ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hk : 2 * endA k ≤ ξbar)
    (hDt : ∀ t ∈ Icc (endA k) (2 * endA k), IsStrongExpMetric d t (distExp d t) (Dt t))
    (hcond : ∀ j : ℕ,
      endA (k + q j) ≤ Real.exp (-(C * endA k ^ (-B) * (ε * (1 / 2) ^ (j + 6)) ^ (-B))) ∧
      C * (ε * (1 / 2) ^ (j + 6)) ^ (-M) * Real.log (C / (ε * (1 / 2) ^ (j + 6))) ≤
        c * (ε * (1 / 2) ^ (j + 6)) / endA (k + q j) ∧
      ((2 : ℝ) ^ q (j + 1) + 1) *
        (C * (ε * (1 / 2) ^ (j + 6)) ^ (-M) * Real.exp (-(c * (ε * (1 / 2) ^ (j + 6)) ^ M *
          (c * (ε * (1 / 2) ^ (j + 6)) / endA (k + q j))))) ≤ (1 / 2) ^ (T + j + 1)) :
    normLGFLaw d (slabFine Dt R ε k q) ≤ ENNReal.ofReal ((1 / 2) ^ T) := by
  have hA := endA_pos k
  have hlevel : ∀ j : ℕ, normLGFLaw d (⋃ m ∈ Finset.range (2 ^ q (j + 1) + 1),
      {g | ENNReal.ofReal (ε * (1 / 2) ^ (j + 6)) <
        supDistLU d R
          (logProfile (rho (Dt (endNode k (q j) (endPar (q (j + 1)) (q j) m))) g).1)
          (logProfile (rho (Dt (endNode k (q (j + 1)) m)) g).1)}) ≤
      ENNReal.ofReal ((1 / 2) ^ (T + j + 1)) := by
    intro j
    obtain ⟨hG, hdepth, hfail⟩ := hcond j
    set δ := ε * (1 / 2) ^ (j + 6) with hδdef
    set w := endA (k + q j) with hwdef
    set n := c * δ / w with hndef
    set b := C * δ ^ (-M) * Real.exp (-(c * δ ^ M * n)) with hbdef
    have hδ0 : 0 < δ := by positivity
    have hδ8 : δ < 1 / 8 := by
      have h1 : (1 / 2 : ℝ) ^ (j + 6) ≤ (1 / 2) ^ 6 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h2 : δ ≤ 1 * (1 / 2) ^ 6 := by
        rw [hδdef]; exact mul_le_mul hε1 h1 (by positivity) zero_le_one
      linarith
    have hw : 0 < w := endA_pos _
    have hnode : ∀ m ≤ 2 ^ q (j + 1), normLGFLaw d
        {g | ENNReal.ofReal δ < supDistLU d R
          (logProfile (rho (Dt (endNode k (q j) (endPar (q (j + 1)) (q j) m))) g).1)
          (logProfile (rho (Dt (endNode k (q (j + 1)) m)) g).1)} ≤ ENNReal.ofReal b := by
      intro m hm
      have ht := endNode_mem (k := k) (q := q (j + 1)) hm
      have htp := endNode_mem (k := k) (q := q j) (endPar_le (q' := q j) hm)
      have hclose := abs_endNode_sub_par_le k (q (j + 1)) (q j) m
      have hdrift : |endNode k (q j) (endPar (q (j + 1)) (q j) m) - endNode k (q (j + 1)) m| * n ≤ c * δ := by
        calc |endNode k (q j) (endPar (q (j + 1)) (q j) m) - endNode k (q (j + 1)) m| * n ≤ w * n := by
              gcongr
          _ = c * δ := by rw [hndef]; field_simp
      exact h37 (endA k) ⟨hA, by linarith⟩ _ ⟨htp.1, htp.2.trans hk⟩ _ ⟨ht.1, ht.2.trans hk⟩ _ _
        (hDt _ htp) (hDt _ ht) δ hδ0 hδ8 n hdepth hdrift (Or.inl (hclose.trans hG))
    have hU := endpt_measure_biUnion_range_le (normLGFLaw d) (2 ^ q (j + 1)) _ hnode
    refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
    push_cast
    exact hfail
  have hsum : HasSum (fun j : ℕ => (1 / 2 : ℝ) ^ (T + j + 1)) ((1 / 2) ^ T) := by
    have h := (hasSum_geometric_two).mul_left ((1 / 2 : ℝ) ^ (T + 1))
    have e1 : (fun j : ℕ => (1 / 2 : ℝ) ^ (T + j + 1)) = fun j => (1 / 2 : ℝ) ^ (T + 1) * (1 / 2) ^ j := by
      funext j
      rw [← pow_add]
      congr 1
      ring
    have e2 : (1 / 2 : ℝ) ^ (T + 1) * 2 = (1 / 2) ^ T := by rw [pow_succ]; ring
    rw [e1, ← e2]
    exact h
  calc normLGFLaw d (slabFine Dt R ε k q) ≤ ∑' j : ℕ, normLGFLaw d (⋃ m ∈ Finset.range
        (2 ^ q (j + 1) + 1), {g | ENNReal.ofReal (ε * (1 / 2) ^ (j + 6)) <
          supDistLU d R
            (logProfile (rho (Dt (endNode k (q j) (endPar (q (j + 1)) (q j) m))) g).1)
            (logProfile (rho (Dt (endNode k (q (j + 1)) m)) g).1)}) :=
        measure_iUnion_le _
    _ ≤ ∑' j : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (T + j + 1)) := ENNReal.tsum_le_tsum hlevel
    _ = ENNReal.ofReal ((1 / 2) ^ T) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum.summable, hsum.tsum_eq]

/-- `supDistLU` is monotone in the radius. -/
theorem slab_supDistLU_mono {R R' : ℝ} (h : R ≤ R') (F G : C(Rd d × Rd d, ℝ)) :
    supDistLU d R F G ≤ supDistLU d R' F G :=
  endpt_supDistLU_le_iff.2 fun _ hp => endpt_edist_le_supDistLU
    ⟨closedBall_subset_closedBall h hp.1, closedBall_subset_closedBall h hp.2⟩

end Events

/-! ## One dyadic slab -/

section Dyadic

variable {d : ℕ}

/-- **F §7.2 on one dyadic slab `[2^{-k}, 2^{1-k}]`**: for every `m > 0` there are `k₀`, `K ≥ 0` such that for every
`k ≥ k₀` an event of probability `≤ K a^m` (`a = 2^{-k}`) carries the bound
`N(X ξ - |x - y| - ξ L) ≤ (R + 4) a^{1+β}` simultaneously for all `ξ` in the slab. -/
theorem slab_dyadic (hd : 2 ≤ d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d)
    (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) {R : ℝ} (hR : 1 ≤ R)
    (N : (Rd d × Rd d → ℝ) → ℝ≥0∞) (hNadd : ∀ F G, N (F + G) ≤ N F + N G)
    (hNsmul : ∀ (c : ℝ) F, N (c • F) = ENNReal.ofReal |c| * N F)
    (hNsup : ∀ F, N F ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)|)
    (hNmono : ∀ F G, (∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
      |F (x, y)| ≤ |G (x, y)|) → N F ≤ N G)
    (hNmeas : ∀ ξ, Measurable fun g : DistRd d =>
      N (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2))
    {θ β : ℝ} (hβ : 0 < β) (hβθ : β < θ) (hθ : θ ≤ 1 / 16)
    (hbase : ∀ p : ℝ, 1 ≤ p → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ ξ ∈ Ioc (0 : ℝ) a₀,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, N (fun p => (rho D g).1 p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + θ) * p)))
    (hinc : ∃ θ₁ : ℝ, β < θ₁ ∧ θ₁ < θ ∧ ∀ p : ℝ, 1 ≤ p → ∃ a₀ C : ℝ, 0 < a₀ ∧
      ∀ a ∈ Ioc (0 : ℝ) a₀, ∀ ξ ∈ Icc a (2 * a), ∀ η ∈ Icc a (2 * a),
      |ξ - η| ≤ a ^ (1 + 1 / 16 : ℝ) → ∀ D E : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → IsStrongExpMetric d η (distExp d η) E →
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(normLGFLaw d) ≤
          ENNReal.ofReal (C * a ^ ((1 + θ₁) * p))) ∧
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(pinLaw d 10) ≤
          ENNReal.ofReal (C * a ^ ((1 + θ₁) * p))))
    (hLmeas : AEMeasurable (fun g : DistRd d => ⨆ (q : Rd d × Rd d)
      (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |segLenPairing g q.1 q.2|) (normLGFLaw d))
    (hL : ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∫⁻ g, (⨆ (q : Rd d × Rd d)
      (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |segLenPairing g q.1 q.2|) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C) :
    ∀ m : ℝ, 0 < m → ∃ (k₀ : ℕ) (K : ℝ), 0 ≤ K ∧ ∀ k : ℕ, k₀ ≤ k → ∃ Bad : Set (DistRd d),
      normLGFLaw d Bad ≤ ENNReal.ofReal (K * endA k ^ m) ∧
      ∀ g ∉ Bad, ∀ ξ ∈ Icc (endA k) (2 * endA k),
        N (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) ≤
          ENNReal.ofReal ((R + 4) * endA k ^ (1 + β)) := by
  intro m hm
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hβ1 : β ≤ 1 := by linarith
  -- the window end `ξ̄ = ξ₀/2`
  set ξb := ξ₀ / 2 with hξbdef
  have hξb0 : 0 < ξb := by positivity
  have hξbξ₀ : ξb < ξ₀ := by linarith
  have hξbc : ξb < xiCrit d := hξbξ₀.trans hc
  have hsubc : ∀ t, 0 < t → t ≤ ξb → Real.sqrt (2 * d) < distExp d t := by
    intro t ht0 ht
    have h1 : t ∈ subcritSet d := by
      rw [subcritSet_eq_Ioo hd]; exact ⟨ht0, ht.trans_lt hξbc⟩
    exact h1.2
  obtain ⟨ps, c', hps, -, hc', h37R⟩ := hP ξb hξb0 hξbξ₀.le (hsubc ξb hξb0 le_rfl)
  obtain ⟨B, M, C, c, -, -, hc0, -, hC, h37⟩ := h37R R hR
  have h37' : EndP37 d ξb ps c' R B M C c := h37
  -- strong metrics at every parameter of `(0, ξ̄]`
  have hex : ∀ t : ℝ, ∃ D : DistRd d → ContMetric d,
      t ∈ Ioc 0 ξb → IsStrongExpMetric d t (distExp d t) D := by
    intro t
    by_cases ht : t ∈ Ioc 0 ξb
    · obtain ⟨D, hD⟩ := SmallParameterAllDim.R2.Inputs.strongAt_window hd hξbc t ht
      exact ⟨D, fun _ => hD⟩
    · obtain ⟨D, -⟩ := SmallParameterAllDim.R2.Inputs.strongAt_window hd hξbc ξb ⟨hξb0, le_rfl⟩
      exact ⟨D, fun h => absurd h ht⟩
  choose Dt hDt using hex
  -- the version at the nodes and the continuity, almost surely
  have hver1 : ∀ t ∈ Ioc 0 ξb, ∀ᵐ g ∂(normLGFLaw d), X t g = (rho (Dt t) g).1 := fun t ht =>
    hX.2.1 t ht.1 (ht.2.trans_lt hξbξ₀) (hsubc t ht.1 ht.2) (Dt t) (hDt t ht)
  have hver : ∀ᵐ g ∂(normLGFLaw d), ∀ k q m : ℕ, endNode k q m ∈ Ioc 0 ξb →
      X (endNode k q m) g = (rho (Dt (endNode k q m)) g).1 := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro q
    rw [ae_all_iff]; intro m
    by_cases ht : endNode k q m ∈ Ioc 0 ξb
    · filter_upwards [hver1 _ ht] with g hg _ using hg
    · exact Eventually.of_forall fun g h => absurd h ht
  set G0 : Set (DistRd d) := {g | (∀ k q m : ℕ, endNode k q m ∈ Ioc 0 ξb →
      X (endNode k q m) g = (rho (Dt (endNode k q m)) g).1) ∧
      ContinuousOn (fun ξ => X ξ g) (winSet d ξ₀)} with hG0def
  have hG0 : normLGFLaw d G0ᶜ = 0 := mem_ae_iff.1 (hver.and hX.2.2)
  -- constants
  set t : ℕ := ⌈m⌉₊ with htdef
  set D := slabD B with hDdef
  set L := slabL B M with hLdef
  have hL6 : 6 ≤ L := by simp only [hLdef, slabL, slabD]; omega
  obtain ⟨N₀, hN₀⟩ := slab_fine_cond (B := B) (M := M) hC hc0 t
  obtain ⟨k₁, hk₁⟩ := slab_bridge_cond (B := B) (M := M) hC hc0 t
  set p : ℝ := (L + m) / (θ - β) + 1 with hpdef
  have hθβ : 0 < θ - β := by linarith
  have hp1 : 1 ≤ p := by
    have : 0 ≤ (L + m) / (θ - β) := by positivity
    linarith
  have hp0 : 0 < p := by linarith
  have hpθ : (L : ℝ) + m ≤ (θ - β) * p := by
    rw [hpdef, mul_add, mul_div_cancel₀ _ hθβ.ne', mul_one]
    linarith
  obtain ⟨a₁, Cb, ha₁, hb⟩ := hbase p hp1
  obtain ⟨θ₁, hβθ₁, -, hinc'⟩ := hinc
  obtain ⟨a₂, C₁, ha₂, hi⟩ := hinc' 1 le_rfl
  set pL : ℝ := max m 1 with hpLdef
  obtain ⟨CL, hCL⟩ := hL pL (le_max_right _ _)
  -- the eventual conditions on `k`
  have ev1 : ∀ᶠ k : ℕ in atTop, 2 * endA k ≤ min ξb a₁ ∧ endA k ≤ a₂ := by
    have h1 : Tendsto (fun k => 2 * endA k) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_endA.const_mul 2
    exact (h1.eventually (ge_mem_nhds (lt_min hξb0 ha₁))).and
      (tendsto_endA.eventually (ge_mem_nhds ha₂))
  have ev2 : ∀ᶠ k : ℕ in atTop, 8 * max C₁ 0 / c' * endA k ^ (θ₁ - β) ≤ ps := by
    have h1 : Tendsto (fun k => endA k ^ (θ₁ - β)) atTop (𝓝 0) := by
      have := tendsto_endA.rpow_const (p := θ₁ - β) (Or.inr (by linarith))
      rwa [Real.zero_rpow (by linarith)] at this
    have h2 : Tendsto (fun k => 8 * max C₁ 0 / c' * endA k ^ (θ₁ - β)) atTop (𝓝 0) := by
      simpa only [mul_zero] using h1.const_mul (8 * max C₁ 0 / c')
    exact h2.eventually (ge_mem_nhds hps)
  have ev3 := slab_ev_poly ((L : ℝ) + 1) 1
  obtain ⟨k₂, hk₂⟩ := (ev1.and (ev2.and ev3)).exists_forall_of_atTop
  set K : ℝ := max CL 0 + 2 * max Cb 0 * 2 ^ ((1 + θ) * p) + 2 with hKdef
  refine ⟨max (max k₂ 1) (max N₀ k₁), K, by positivity, fun k hk => ?_⟩
  obtain ⟨⟨hk2a, hk2b⟩, hk2c, hk2d⟩ := hk₂ k (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk)
  have hk1 : 1 ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk
  have hkN₀ : N₀ ≤ k := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk
  have hkk₁ : k₁ ≤ k := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk
  set a := endA k with hadef
  have ha : 0 < a := endA_pos k
  have ha1 : a ≤ 1 := endA_le_one k
  have hahalf : a ≤ 1 / 2 := by
    calc a = (1 / 2) ^ k := rfl
      _ ≤ (1 / 2) ^ 1 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk1
      _ = 1 / 2 := pow_one _
  have hak : a ^ 2 = (1 / 2 : ℝ) ^ (2 * k) := by
    rw [hadef, show endA k = (1 / 2) ^ k from rfl, ← pow_mul, mul_comm]
  set ε := a ^ (1 + β) with hεdef
  have hε0 : 0 < ε := Real.rpow_pos_of_pos ha _
  have hεa : ε ≤ a := by
    calc ε ≤ a ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
      _ = a := Real.rpow_one a
  have hε1 : ε < 1 := by linarith
  have hε2 : (1 / 2 : ℝ) ^ (2 * k) ≤ ε := by
    rw [← hak]
    calc a ^ 2 = a ^ (2 : ℝ) := (Real.rpow_natCast a 2).symm
      _ ≤ ε := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by linarith)
  -- the slab lies in the window
  have hslab : ∀ s ∈ Icc a (2 * a), s ∈ Ioc 0 ξb := fun s hs =>
    ⟨ha.trans_le hs.1, hs.2.trans (hk2a.trans (min_le_left _ _))⟩
  have hslabW : Icc a (2 * a) ⊆ winSet d ξ₀ := fun s hs =>
    ⟨(hslab s hs).1, (hslab s hs).2.trans_lt hξbξ₀, hsubc s (hslab s hs).1 (hslab s hs).2⟩
  have hDtk : ∀ s ∈ Icc a (2 * a), IsStrongExpMetric d s (distExp d s) (Dt s) := fun s hs =>
    hDt s (hslab s hs)
  have hk2 : 2 * a ≤ ξb := hk2a.trans (min_le_left _ _)
  -- the base spacing
  have hwb0 : endA (k + L * k) ≤ (1 / 2) ^ (2 * k + 1) :=
    (slab_endA_add_le k (L * k)).trans
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith))
  have hwb : 2 * endA (k + L * k) ≤ a * ε := by
    have h1 : 2 * endA (k + L * k) = 2 * (a * (1 / 2) ^ (L * k)) := by rw [endA_add]; rfl
    have h2 : (1 / 2 : ℝ) ^ (L * k) ≤ (1 / 2) ^ (2 * k + 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    rw [h1]
    calc 2 * (a * (1 / 2) ^ (L * k)) ≤ 2 * (a * (1 / 2) ^ (2 * k + 1)) := by gcongr
      _ = a * (1 / 2) ^ (2 * k) := by rw [pow_succ]; ring
      _ ≤ a * ε := by gcongr
  have hwb2 : endA (k + L * k) ≤ a ^ (1 + 1 / 16 : ℝ) := by
    have h1 : a ^ (2 : ℝ) ≤ a ^ (1 + 1 / 16 : ℝ) := Real.rpow_le_rpow_of_exponent_ge ha ha1 (by norm_num)
    rw [Real.rpow_two, hak] at h1
    refine le_trans ?_ h1
    exact hwb0.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega))
  have hq : ∀ j, L * k + j + 1 ≤ endLevel D k j := by
    intro j
    have h1 : ((L : ℝ) + 1) * (k : ℝ) ^ 1 ≤ 2 ^ k := hk2d
    have h2 : L * k + 1 ≤ 2 ^ k := by
      have h3 : ((L * k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
        push_cast
        have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        have h5 : ((L : ℝ) + 1) * (k : ℝ) ^ 1 = L * k + k := by ring
        linarith
      exact_mod_cast h3
    have h4 : j + 1 ≤ 2 ^ j := Nat.lt_two_pow_self
    have h6 : j ≤ (L * k + 1) * j := Nat.le_mul_of_pos_left j (Nat.succ_pos _)
    calc L * k + j + 1 ≤ (L * k + 1) * (j + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ 2 ^ k * 2 ^ j := Nat.mul_le_mul h2 h4
      _ = 2 ^ (k + j) := (pow_add 2 k j).symm
      _ ≤ endLevel D k j := slab_endLevel_ge (one_le_slabD B) k j
  -- the events
  set S : DistRd d → ℝ≥0∞ := fun g => ⨆ (q : Rd d × Rd d)
    (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
      ENNReal.ofReal |segLenPairing g q.1 q.2| with hSdef
  set EL : Set (DistRd d) := {g | ENNReal.ofReal (1 / a) < S g} with hELdef
  set EB : Set (DistRd d) := ⋃ i ∈ Finset.range (2 ^ (L * k) + 1),
    {g | ENNReal.ofReal ε < N (fun p => X (endNode k (L * k) i) g p - ‖p.1 - p.2‖ -
      endNode k (L * k) i * segLenPairing g p.1 p.2)} with hEBdef
  set EBr := slabBridge Dt R ε k (L * k) (endLevel D k 0) with hEBrdef
  set EF := slabFine Dt R ε k (endLevel D k) with hEFdef
  refine ⟨EL ∪ EB ∪ EBr ∪ EF ∪ G0ᶜ, ?_, ?_⟩
  · -- (a) the pairing is large somewhere on `B̄_R × B̄_R`
    have hPL : normLGFLaw d EL ≤ ENNReal.ofReal (max CL 0 * a ^ m) := by
      have h1 := endpt_meas_lt_le hLmeas (x := 1 / a) (p := pL) (by positivity) (by positivity) hCL
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      have h2 : (1 / a) ^ pL = 1 / a ^ pL := by rw [Real.div_rpow zero_le_one ha.le, Real.one_rpow]
      have h3 : a ^ pL ≤ a ^ m := Real.rpow_le_rpow_of_exponent_ge ha ha1 (le_max_left _ _)
      rw [h2, div_div_eq_mul_div, div_one]
      calc CL * a ^ pL ≤ max CL 0 * a ^ pL :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ max CL 0 * a ^ m := mul_le_mul_of_nonneg_left h3 (le_max_right _ _)
    -- (b) the base nodes (Markov with the base moments)
    have hPB : normLGFLaw d EB ≤ ENNReal.ofReal (2 * max Cb 0 * 2 ^ ((1 + θ) * p) * a ^ m) := by
      set b : ℝ := max Cb 0 * 2 ^ ((1 + θ) * p) * a ^ ((θ - β) * p) with hbdef
      have hnode : ∀ i ≤ 2 ^ (L * k), normLGFLaw d {g | ENNReal.ofReal ε <
          N (fun p => X (endNode k (L * k) i) g p - ‖p.1 - p.2‖ -
            endNode k (L * k) i * segLenPairing g p.1 p.2)} ≤ ENNReal.ofReal b := by
        intro i hi
        set s := endNode k (L * k) i with hsdef
        have hs : s ∈ Icc a (2 * a) := endNode_mem hi
        have hs0 : 0 < s := ha.trans_le hs.1
        have hsa₁ : s ≤ a₁ := hs.2.trans (hk2a.trans (min_le_right _ _))
        have hint : ∫⁻ g, N (fun p => X s g p - ‖p.1 - p.2‖ - s * segLenPairing g p.1 p.2) ^ p
            ∂(normLGFLaw d) ≤ ENNReal.ofReal (Cb * s ^ ((1 + θ) * p)) := by
          have hae : (fun g => N (fun p => X s g p - ‖p.1 - p.2‖ - s * segLenPairing g p.1 p.2) ^ p) =ᵐ[normLGFLaw d]
              fun g => N (fun p => (rho (Dt s) g).1 p - ‖p.1 - p.2‖ - s * segLenPairing g p.1 p.2) ^ p := by
            filter_upwards [hver1 s (hslab s hs)] with g hg
            rw [hg]
          rw [lintegral_congr_ae hae]
          exact hb s ⟨hs0, hsa₁⟩ (Dt s) (hDtk s hs)
        refine (endpt_meas_lt_le (hNmeas s).aemeasurable hε0 hp0 hint).trans (ENNReal.ofReal_le_ofReal ?_)
        have h1 : s ^ ((1 + θ) * p) ≤ (2 * a) ^ ((1 + θ) * p) :=
          Real.rpow_le_rpow hs0.le hs.2 (mul_nonneg (by linarith) hp0.le)
        have h2 : (2 * a) ^ ((1 + θ) * p) = 2 ^ ((1 + θ) * p) * a ^ ((1 + θ) * p) :=
          Real.mul_rpow (by norm_num) ha.le
        have h3 : ε ^ p = a ^ ((1 + β) * p) := by rw [hεdef, ← Real.rpow_mul ha.le]
        have h4 : a ^ ((1 + θ) * p) / a ^ ((1 + β) * p) = a ^ ((θ - β) * p) := by
          rw [← Real.rpow_sub ha]; congr 1; ring
        have hεp : 0 < ε ^ p := Real.rpow_pos_of_pos hε0 p
        have hz : a ^ ((1 + β) * p) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
        rw [div_le_iff₀ hεp]
        calc Cb * s ^ ((1 + θ) * p) ≤ max Cb 0 * s ^ ((1 + θ) * p) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
          _ ≤ max Cb 0 * (2 ^ ((1 + θ) * p) * a ^ ((1 + θ) * p)) := by
              rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
          _ = b * ε ^ p := by
              rw [hbdef, h3, ← h4, mul_assoc (max Cb 0 * 2 ^ ((1 + θ) * p)), div_mul_cancel₀ _ hz]
              ring
      have hU := endpt_measure_biUnion_range_le (normLGFLaw d) (2 ^ (L * k)) _ hnode
      refine hU.trans (ENNReal.ofReal_le_ofReal ?_)
      have h5 : a ^ ((θ - β) * p) ≤ a ^ ((L : ℝ) + m) := Real.rpow_le_rpow_of_exponent_ge ha ha1 hpθ
      have h6 : a ^ ((L : ℝ) + m) = a ^ L * a ^ m := by rw [Real.rpow_add ha, Real.rpow_natCast]
      have h7 : (2 : ℝ) ^ (L * k) * a ^ L = 1 := by
        rw [hadef, show endA k = (1 / 2) ^ k from rfl, ← pow_mul, mul_comm k L, ← mul_pow]
        norm_num
      have hb0 : 0 ≤ b := by positivity
      push_cast
      have h8 : (2 : ℝ) ^ (L * k) + 1 ≤ 2 * 2 ^ (L * k) := by
        have : (1 : ℝ) ≤ 2 ^ (L * k) := one_le_pow₀ (by norm_num)
        linarith
      calc ((2 : ℝ) ^ (L * k) + 1) * b ≤ 2 * 2 ^ (L * k) * b := by gcongr
        _ ≤ 2 * 2 ^ (L * k) * (max Cb 0 * 2 ^ ((1 + θ) * p) * (a ^ L * a ^ m)) := by
            rw [hbdef, ← h6]; gcongr
        _ = 2 * max Cb 0 * 2 ^ ((1 + θ) * p) * a ^ m * (2 ^ (L * k) * a ^ L) := by ring
        _ = 2 * max Cb 0 * 2 ^ ((1 + θ) * p) * a ^ m := by rw [h7, mul_one]
    -- (c) the bridge, with the seed from the increments under the radius-ten pin
    have hPBr : normLGFLaw d EBr ≤ ENNReal.ofReal ((1 / 2) ^ (t * k)) := by
      have hδ1 : (1 / 2 : ℝ) ^ (2 * k + 3) ≤ ε / 8 := by
        rw [pow_add]
        have : (1 / 2 : ℝ) ^ 3 = 1 / 8 := by norm_num
        rw [this]
        linarith
      have hδ2 : ε / 8 ≤ 1 := by linarith
      obtain ⟨hdepth, hfail⟩ := hk₁ k hkk₁ (ε / 8) hδ1 hδ2
      refine measure_slabBridge_le h37' hc0 hε0 hε1 hk2 hDtk ?_ hdepth hfail
      intro s hs u hu hsu
      have hsu' : |s - u| ≤ a ^ (1 + 1 / 16 : ℝ) := hsu.trans hwb2
      obtain ⟨-, hpin⟩ := hi a ⟨ha, hk2b⟩ s hs u hu hsu' (Dt s) (Dt u) (hDtk s hs) (hDtk u hu)
      have hmeas : Measurable fun g => supDistLU d R (rho (Dt s) g).1 (rho (Dt u) g).1 :=
        endpt_measurable_supDistLU
          (fun q => p2_measurable_contMetric_apply (measurable_rho (hDtk s hs).measurable) q)
          (fun q => p2_measurable_contMetric_apply (measurable_rho (hDtk u hu).measurable) q) R
      have hx : 0 < c' * (ε / 8) := by positivity
      have h1 := endpt_meas_lt_le (μ := pinLaw d 10) hmeas.aemeasurable hx one_pos hpin
      have hsub : {g | ENNReal.ofReal (c' * (ε / 8)) < supDistLU d 1 (rho (Dt s) g).1 (rho (Dt u) g).1} ⊆
          {g | ENNReal.ofReal (c' * (ε / 8)) < supDistLU d R (rho (Dt s) g).1 (rho (Dt u) g).1} :=
        fun g hg => lt_of_lt_of_le hg (slab_supDistLU_mono hR _ _)
      refine (measure_mono hsub).trans (h1.trans (ENNReal.ofReal_le_ofReal ?_))
      rw [Real.rpow_one, mul_one]
      have hεne : ε ≠ 0 := hε0.ne'
      have hc'ne : c' ≠ 0 := hc'.ne'
      calc C₁ * a ^ (1 + θ₁) / (c' * (ε / 8)) ≤ max C₁ 0 * a ^ (1 + θ₁) / (c' * (ε / 8)) := by
            gcongr; exact le_max_left _ _
        _ = 8 * max C₁ 0 / c' * (a ^ (1 + θ₁) / ε) := by field_simp
        _ = 8 * max C₁ 0 / c' * a ^ (θ₁ - β) := by
            rw [hεdef, ← Real.rpow_sub ha]; congr 2; ring
        _ ≤ ps := hk2c
    -- (d) the fine levels
    have hPF : normLGFLaw d EF ≤ ENNReal.ofReal ((1 / 2) ^ (t * k)) := by
      refine measure_slabFine_le h37' hc0 (T := t * k) hε0 hε1.le hk2 hDtk fun j => ?_
      have hδ1 : (1 / 2 : ℝ) ^ (2 * k + j + 6) ≤ ε * (1 / 2) ^ (j + 6) := by
        rw [show 2 * k + j + 6 = 2 * k + (j + 6) by ring, pow_add]
        exact mul_le_mul_of_nonneg_right hε2 (by positivity)
      have hδ2 : ε * (1 / 2) ^ (j + 6) ≤ 1 := by
        have : (1 / 2 : ℝ) ^ (j + 6) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        calc ε * (1 / 2) ^ (j + 6) ≤ 1 * 1 := mul_le_mul hε1.le this (by positivity) zero_le_one
          _ = 1 := one_mul 1
      exact hN₀ k j (le_trans hkN₀ (Nat.le_add_right k j)) _ hδ1 hδ2
    -- the total
    have hat : (1 / 2 : ℝ) ^ (t * k) ≤ a ^ m := by
      have e1 : (1 / 2 : ℝ) ^ (t * k) = a ^ (t : ℝ) := by
        rw [Real.rpow_natCast, hadef, show endA k = (1 / 2) ^ k from rfl, ← pow_mul, mul_comm]
      rw [e1]
      exact Real.rpow_le_rpow_of_exponent_ge ha ha1 (Nat.le_ceil m)
    have hsum : normLGFLaw d (EL ∪ EB ∪ EBr ∪ EF ∪ G0ᶜ) ≤
        normLGFLaw d EL + normLGFLaw d EB + normLGFLaw d EBr + normLGFLaw d EF + normLGFLaw d G0ᶜ := by
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      refine (measure_union_le _ _).trans (add_le_add ?_ le_rfl)
      exact measure_union_le _ _
    refine hsum.trans ?_
    rw [hG0, add_zero]
    have hq1 := hPBr.trans (ENNReal.ofReal_le_ofReal hat)
    have hq2 := hPF.trans (ENNReal.ofReal_le_ofReal hat)
    refine (add_le_add (add_le_add (add_le_add hPL hPB) hq1) hq2).trans (le_of_eq ?_)
    have ham : 0 ≤ a ^ m := (Real.rpow_pos_of_pos ha m).le
    have hx1 : 0 ≤ max CL 0 * a ^ m := mul_nonneg (le_max_right _ _) ham
    have hx2 : 0 ≤ 2 * max Cb 0 * 2 ^ ((1 + θ) * p) * a ^ m :=
      mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (le_max_right _ _)) (Real.rpow_pos_of_pos two_pos _).le) ham
    have hK' : K * a ^ m = max CL 0 * a ^ m + 2 * max Cb 0 * 2 ^ ((1 + θ) * p) * a ^ m + a ^ m + a ^ m := by
      rw [hKdef]; ring
    rw [hK', ENNReal.ofReal_add (add_nonneg (add_nonneg hx1 hx2) ham) ham,
      ENNReal.ofReal_add (add_nonneg hx1 hx2) ham, ENNReal.ofReal_add hx1 hx2]
  · -- the good event
    intro g hg ξ hξ
    simp only [mem_union, not_or] at hg
    obtain ⟨⟨⟨⟨hgL, hgB⟩, hgBr⟩, hgF⟩, hgG⟩ := hg
    obtain ⟨hgver, hgcont⟩ := Set.notMem_compl_iff.1 hgG
    have hnode : ∀ q m : ℕ, m ≤ 2 ^ q →
        X (endNode k q m) g = (rho (Dt (endNode k q m)) g).1 := fun q m hm =>
      hgver k q m (hslab _ (endNode_mem hm))
    simp only [hEBdef, mem_iUnion, not_exists, mem_ofPred_eq, not_lt, Finset.mem_range] at hgB
    simp only [hEBrdef, slabBridge, mem_iUnion, not_exists, mem_ofPred_eq, not_lt, Finset.mem_range] at hgBr
    simp only [hEFdef, slabFine, mem_iUnion, not_exists, mem_ofPred_eq, not_lt, Finset.mem_range] at hgF
    refine slab_good (F := fun ξ => X ξ g) (Lf := fun p => segLenPairing g p.1 p.2) (q := endLevel D k)
      (qb := L * k) hR0 hNadd hNsmul hNsup hNmono hε0.le hε1.le hq hwb ?_ (hgcont.mono hslabW) ?_ ?_ ?_ ?_ ξ hξ
    · have h1 : S g ≤ ENNReal.ofReal (1 / a) := not_lt.1 hgL
      exact slab_abs_le_of_pairSup_le (by positivity) h1
    · intro q' m hm p
      show 0 ≤ X (endNode k q' m) g p
      rw [hnode q' m hm]
      exact ContMetric.nonneg _ p.1 p.2
    · intro i hi
      exact hgB i (Nat.lt_succ_of_le hi)
    · intro m hm
      have h := hgBr m (Nat.lt_succ_of_le hm)
      simp only [hnode _ _ (endPar_le (q' := L * k) hm), hnode _ _ hm]
      exact h
    · intro j m hm
      have h := hgF j m (Nat.lt_succ_of_le hm)
      simp only [hnode _ _ (endPar_le (q' := endLevel D k j) hm), hnode _ _ hm]
      exact h

end Dyadic

/-! ## The slab bound for every small real `a` -/

section Main

variable {d : ℕ}

/-- **F §7.2, (7.7)–(7.8): the nested-grid slab bound** (packet PF-SLAB; PLAN-F's `slab_bound` with the two added
hypotheses `hNmono`, `hLmeas`, see the module docstring). `N` is a seminorm-like functional on functions of a pair, dominated by
the sup on `B̄_R × B̄_R` and monotone under pointwise domination there; `ξ ↦ X ξ` is the window version. Base moments
(rate `a^{(1+θ)p}`), the increments under the radius-ten pin (PF-INC, rate `a^{1+θ₁}`, `θ₁ > β`) and moments of the
sup of the length pairing on `B̄_R × B̄_R` are hypotheses; Proposition 3.7 on the window (`Prop37ShapeSmall`) and the
version (`PosVersionStmtSmall`) do the rest. Conclusion: for every `m > 0` and all small `a`,
`P(∃ ξ ∈ [a, 2a], N(X ξ - |x - y| - ξ L) > C a^{1+β}) ≤ C a^m`. -/
theorem slab_bound_mono (hd : 2 ≤ d) {ξ₀ : ℝ} (h0 : 0 < ξ₀) (hc : ξ₀ < xiCrit d)
    (hP : Prop37ShapeSmall d ξ₀)
    {X : ℝ → DistRd d → C(Rd d × Rd d, ℝ)} (hX : PosVersionStmtSmall d ξ₀ X) {R : ℝ} (hR : 1 ≤ R)
    (N : (Rd d × Rd d → ℝ) → ℝ≥0∞) (hNadd : ∀ F G, N (F + G) ≤ N F + N G)
    (hNsmul : ∀ (c : ℝ) F, N (c • F) = ENNReal.ofReal |c| * N F)
    (hNsup : ∀ F, N F ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)|)
    (hNmono : ∀ F G, (∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R,
      |F (x, y)| ≤ |G (x, y)|) → N F ≤ N G)
    (hNmeas : ∀ ξ, Measurable fun g : DistRd d =>
      N (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2))
    {θ β : ℝ} (hβ : 0 < β) (hβθ : β < θ) (hθ : θ ≤ 1 / 16)
    (hbase : ∀ p : ℝ, 1 ≤ p → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ ξ ∈ Ioc (0 : ℝ) a₀,
      ∀ D : DistRd d → ContMetric d, IsStrongExpMetric d ξ (distExp d ξ) D →
        ∫⁻ g, N (fun p => (rho D g).1 p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2) ^ p
          ∂(normLGFLaw d) ≤ ENNReal.ofReal (C * ξ ^ ((1 + θ) * p)))
    (hinc : ∃ θ₁ : ℝ, β < θ₁ ∧ θ₁ < θ ∧ ∀ p : ℝ, 1 ≤ p → ∃ a₀ C : ℝ, 0 < a₀ ∧
      ∀ a ∈ Ioc (0 : ℝ) a₀, ∀ ξ ∈ Icc a (2 * a), ∀ η ∈ Icc a (2 * a),
      |ξ - η| ≤ a ^ (1 + 1 / 16 : ℝ) → ∀ D E : DistRd d → ContMetric d,
      IsStrongExpMetric d ξ (distExp d ξ) D → IsStrongExpMetric d η (distExp d η) E →
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(normLGFLaw d) ≤
          ENNReal.ofReal (C * a ^ ((1 + θ₁) * p))) ∧
        (∫⁻ g, supDistLU d R (rho D g).1 (rho E g).1 ^ p ∂(pinLaw d 10) ≤
          ENNReal.ofReal (C * a ^ ((1 + θ₁) * p))))
    (hLmeas : AEMeasurable (fun g : DistRd d => ⨆ (q : Rd d × Rd d)
      (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |segLenPairing g q.1 q.2|) (normLGFLaw d))
    (hL : ∀ p : ℝ, 1 ≤ p → ∃ C : ℝ, ∫⁻ g, (⨆ (q : Rd d × Rd d)
      (_ : q ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R),
        ENNReal.ofReal |segLenPairing g q.1 q.2|) ^ p ∂(normLGFLaw d) ≤ ENNReal.ofReal C) :
    ∀ m : ℝ, 0 < m → ∃ a₀ C : ℝ, 0 < a₀ ∧ ∀ a ∈ Ioc (0 : ℝ) a₀,
      normLGFLaw d {g | ∃ ξ ∈ Icc a (2 * a), ENNReal.ofReal (C * a ^ (1 + β)) <
        N (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2)} ≤
        ENNReal.ofReal (C * a ^ m) := by
  intro m hm
  obtain ⟨k₀, K, hK0, hK⟩ := slab_dyadic hd h0 hc hP hX hR N hNadd hNsmul hNsup hNmono hNmeas hβ hβθ hθ
    hbase hinc hLmeas hL m hm
  have hR0 : (0 : ℝ) ≤ R := by linarith
  have hβ1 : β ≤ 1 := by linarith
  set Cf : ℝ := max (4 * (R + 4)) (K * (2 ^ m + 1)) with hCfdef
  refine ⟨endA k₀, Cf, endA_pos k₀, fun a ha => ?_⟩
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one ha.1 (ha.2.trans (endA_le_one _))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  -- `2^{-(n+1)} < a ≤ 2^{-n}`
  have hk : k₀ ≤ n := by
    have h1 : (1 / 2 : ℝ) ^ (n + 1) < (1 / 2) ^ k₀ := hn1.trans_le ha.2
    have h2 := (pow_lt_pow_iff_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).1 h1
    omega
  obtain ⟨Bad₁, hB1, hG1⟩ := hK n hk
  obtain ⟨Bad₂, hB2, hG2⟩ := hK (n + 1) (by omega)
  have hAn : endA n = (1 / 2) ^ n := rfl
  have hAn1 : endA (n + 1) = endA n / 2 := endA_succ n
  have ha0 : 0 < a := ha.1
  have hAn1a : endA (n + 1) < a := hn1
  have hAna : endA n ≤ 2 * a := by rw [hAn1] at hAn1a; linarith
  have hAn_le : endA n ≥ a := by rw [hAn]; exact hn2
  have h2b : (2 : ℝ) ^ (1 + β) ≤ 4 := by
    calc (2 : ℝ) ^ (1 + β) ≤ 2 ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 4 := by norm_num
  have hsub : {g | ∃ ξ ∈ Icc a (2 * a), ENNReal.ofReal (Cf * a ^ (1 + β)) <
      N (fun p => X ξ g p - ‖p.1 - p.2‖ - ξ * segLenPairing g p.1 p.2)} ⊆ Bad₁ ∪ Bad₂ := by
    rintro g ⟨ξ, hξ, hlt⟩
    by_contra hcon
    simp only [mem_union, not_or] at hcon
    have hab : 0 ≤ a ^ (1 + β) := (Real.rpow_pos_of_pos ha0 _).le
    have hCf : 4 * (R + 4) ≤ Cf := le_max_left _ _
    rcases le_or_gt ξ (endA n) with hξn | hξn
    · -- `ξ` lies in the slab `n + 1`
      have hξ' : ξ ∈ Icc (endA (n + 1)) (2 * endA (n + 1)) :=
        ⟨hAn1a.le.trans hξ.1, by rw [hAn1]; linarith⟩
      have h1 := hG2 g hcon.2 ξ hξ'
      have h2 : endA (n + 1) ^ (1 + β) ≤ a ^ (1 + β) :=
        Real.rpow_le_rpow (endA_pos _).le hAn1a.le (by linarith)
      have h3 : (R + 4) * endA (n + 1) ^ (1 + β) ≤ Cf * a ^ (1 + β) := by
        calc (R + 4) * endA (n + 1) ^ (1 + β) ≤ (R + 4) * a ^ (1 + β) := by gcongr
          _ ≤ (4 * (R + 4)) * a ^ (1 + β) := by nlinarith
          _ ≤ Cf * a ^ (1 + β) := by gcongr
      exact absurd (h1.trans (ENNReal.ofReal_le_ofReal h3)) (not_le.2 hlt)
    · -- `ξ` lies in the slab `n`
      have hξ' : ξ ∈ Icc (endA n) (2 * endA n) := ⟨hξn.le, by linarith [hξ.2]⟩
      have h1 := hG1 g hcon.1 ξ hξ'
      have h2 : endA n ^ (1 + β) ≤ (2 * a) ^ (1 + β) :=
        Real.rpow_le_rpow (endA_pos _).le hAna (by linarith)
      have h4 : (2 * a) ^ (1 + β) = 2 ^ (1 + β) * a ^ (1 + β) := Real.mul_rpow (by norm_num) ha0.le
      have h3 : (R + 4) * endA n ^ (1 + β) ≤ Cf * a ^ (1 + β) := by
        calc (R + 4) * endA n ^ (1 + β) ≤ (R + 4) * (2 ^ (1 + β) * a ^ (1 + β)) := by rw [← h4]; gcongr
          _ ≤ (R + 4) * (4 * a ^ (1 + β)) := by gcongr
          _ = (4 * (R + 4)) * a ^ (1 + β) := by ring
          _ ≤ Cf * a ^ (1 + β) := by gcongr
      exact absurd (h1.trans (ENNReal.ofReal_le_ofReal h3)) (not_le.2 hlt)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  have ham : 0 ≤ a ^ m := (Real.rpow_pos_of_pos ha0 m).le
  have hm1 : endA n ^ m ≤ 2 ^ m * a ^ m := by
    rw [← Real.mul_rpow (by norm_num) ha0.le]
    exact Real.rpow_le_rpow (endA_pos _).le hAna hm.le
  have hm2 : endA (n + 1) ^ m ≤ a ^ m := Real.rpow_le_rpow (endA_pos _).le hAn1a.le hm.le
  have h2m : 0 ≤ (2 : ℝ) ^ m := (Real.rpow_pos_of_pos two_pos m).le
  calc normLGFLaw d Bad₁ + normLGFLaw d Bad₂
      ≤ ENNReal.ofReal (K * endA n ^ m) + ENNReal.ofReal (K * endA (n + 1) ^ m) := add_le_add hB1 hB2
    _ ≤ ENNReal.ofReal (K * (2 ^ m * a ^ m)) + ENNReal.ofReal (K * a ^ m) := by
        gcongr
    _ = ENNReal.ofReal (K * (2 ^ m + 1) * a ^ m) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
    _ ≤ ENNReal.ofReal (Cf * a ^ m) := by
        gcongr
        exact le_max_right _ _

end Main

/-! ## The two functionals used by F: evaluation at a pair (Prop 7.1) and the sup on `B̄_R × B̄_R` (Prop 6.1′) -/

section Instances

variable {d : ℕ}

/-- Evaluation at a pair: `N F = |F p₀|` (PF-71 uses `p₀ = (0, e₁)`). -/
def evalN (p₀ : Rd d × Rd d) (F : Rd d × Rd d → ℝ) : ℝ≥0∞ := ENNReal.ofReal |F p₀|

/-- The sup on `B̄_R × B̄_R`: `N F = sup_{x, y ∈ B̄_R} |F (x, y)|` (PF-61S). -/
def supN (d : ℕ) (R : ℝ) (F : Rd d × Rd d → ℝ) : ℝ≥0∞ :=
  ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R),
    ENNReal.ofReal |F (x, y)|

theorem evalN_add (p₀ : Rd d × Rd d) (F G : Rd d × Rd d → ℝ) : evalN p₀ (F + G) ≤ evalN p₀ F + evalN p₀ G := by
  unfold evalN
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)

theorem evalN_smul (p₀ : Rd d × Rd d) (c : ℝ) (F : Rd d × Rd d → ℝ) :
    evalN p₀ (c • F) = ENNReal.ofReal |c| * evalN p₀ F := by
  unfold evalN
  rw [← ENNReal.ofReal_mul (abs_nonneg c), Pi.smul_apply, smul_eq_mul, abs_mul]

theorem evalN_le_sup {R : ℝ} {p₀ : Rd d × Rd d}
    (hp₀ : p₀ ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) (F : Rd d × Rd d → ℝ) :
    evalN p₀ F ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)| :=
  le_iSup₂_of_le (f := fun (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) =>
    ⨆ (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)|) p₀.1 hp₀.1
    (le_iSup₂_of_le (f := fun (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R) =>
      ENNReal.ofReal |F (p₀.1, y)|) p₀.2 hp₀.2 le_rfl)

theorem evalN_mono {R : ℝ} {p₀ : Rd d × Rd d}
    (hp₀ : p₀ ∈ closedBall (0 : Rd d) R ×ˢ closedBall (0 : Rd d) R) (F G : Rd d × Rd d → ℝ)
    (h : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R, |F (x, y)| ≤ |G (x, y)|) :
    evalN p₀ F ≤ evalN p₀ G :=
  ENNReal.ofReal_le_ofReal (h p₀.1 hp₀.1 p₀.2 hp₀.2)

theorem supN_add (R : ℝ) (F G : Rd d × Rd d → ℝ) : supN d R (F + G) ≤ supN d R F + supN d R G := by
  unfold supN
  refine iSup₂_le fun x hx => iSup₂_le fun y hy => ?_
  calc ENNReal.ofReal |(F + G) (x, y)| ≤ ENNReal.ofReal |F (x, y)| + ENNReal.ofReal |G (x, y)| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_add_le _ _)
    _ ≤ _ := add_le_add
        (le_iSup₂_of_le (f := fun (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) =>
          ⨆ (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)|) x hx
          (le_iSup₂_of_le (f := fun (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R) =>
            ENNReal.ofReal |F (x, y)|) y hy le_rfl))
        (le_iSup₂_of_le (f := fun (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) =>
          ⨆ (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |G (x, y)|) x hx
          (le_iSup₂_of_le (f := fun (y : Rd d) (_ : y ∈ closedBall (0 : Rd d) R) =>
            ENNReal.ofReal |G (x, y)|) y hy le_rfl))

theorem supN_smul (R : ℝ) (c : ℝ) (F : Rd d × Rd d → ℝ) :
    supN d R (c • F) = ENNReal.ofReal |c| * supN d R F := by
  unfold supN
  simp only [ENNReal.mul_iSup, Pi.smul_apply, smul_eq_mul, abs_mul,
    ENNReal.ofReal_mul (abs_nonneg c)]

theorem supN_le_sup (R : ℝ) (F : Rd d × Rd d → ℝ) :
    supN d R F ≤ ⨆ (x : Rd d) (_ : x ∈ closedBall (0 : Rd d) R) (y : Rd d)
      (_ : y ∈ closedBall (0 : Rd d) R), ENNReal.ofReal |F (x, y)| := le_rfl

theorem supN_mono (R : ℝ) (F G : Rd d × Rd d → ℝ)
    (h : ∀ x ∈ closedBall (0 : Rd d) R, ∀ y ∈ closedBall (0 : Rd d) R, |F (x, y)| ≤ |G (x, y)|) :
    supN d R F ≤ supN d R G :=
  iSup₂_mono fun x hx => iSup₂_mono fun y hy => ENNReal.ofReal_le_ofReal (h x hx y hy)

end Instances

end SmallParameterAllDim.F
