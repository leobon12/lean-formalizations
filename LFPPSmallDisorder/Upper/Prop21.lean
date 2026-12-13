import LFPPSmallDisorder.Defs.Action
import LFPPSmallDisorder.Defs.Periodic
import LFPPSmallDisorder.Defs.Profile
import LFPPSmallDisorder.Profile.PSD
import LFPPSmallDisorder.Profile.Mixture
import HigherDimLFPP.Field.ExpectedSupDrift
import HigherDimLFPP.Var.Blocks
import HigherDimLFPP.Var.EnergyBall
import LQGDimension.LFPP.SegCombLaw

/-!
# U10 — SD Proposition 2.1 for `m` transverse coordinates

Packet P-LS-U10 of `planning/PACKETS-LS.md`; nodes `SD:eq2.15`, `SD:prop2.1`, `SD:prop2.1#finite-T`,
`SD:prop2.1#finite-family-limit`, `SD:prop2.1#sup-form`, `L2:S1-SUPER`, `SD:s2.6-m-gain#finite-T`
(SD Prop 2.1 l. 234–240; §2.4 l. 401–420; §2.6 l. 463–472).

Main statement `P_U10_prop21_of` (early start: U9's headlines `P_U9_periodic_ground_state` and `P_U9_ET_le`
as hypotheses, verbatim from the probe):
`K_a^{(m)}(B(|·|²)) ≤ m ((8a)⁻¹ ∫ H⁻² + 2 ∫ H(z) · m B''(2mz) dz)`.

* **Pinned dyadic paths** (`U10.Pieces`, `U10.pieces_mono`, `U10.continuous_of_mem`): refinement of the
  dyadic level and continuity on `ℝ`.
* **SD (2.15)** (`U10.integral_sq_deriv_eq_sum`, `U10.neg_kinetic_le_perDrift`): sampled at the vertices of a
  dyadic mesh `h = T/2^N` finer than the path, the kinetic term is exactly `(a/2h) Σ|u_{j+1} − u_j|²`, and with
  `a_T = a − T⁻¹`, `µ = T⁻³` the periodic energy is at most `(a/2)∫|f'|²` (discrete Cauchy–Schwarz for the
  zero mode, `h Σ|u_j|² ≤ T² ∫|f'|²`).
* **Finite-family limit** (`U10.tendsto_perCov_sample`, `U10.gEM_pathCov_le_of`): the sampled covariance
  `Σ_j h B(|f(jh) − g(jh)|²) = perCov m M h B̂ (B̂(s) = m⁻¹B(ms))` converges to `pathCov` (Riemann sums);
  the expected maxima converge (`HigherDimLFPP.tendsto_gEM`), and U9 bounds every sampled one
  (`SD:prop2.1#finite-T`, `SD:s2.6-m-gain#finite-T`).
* **Superadditivity** (`L2:S1-SUPER`; `U10.cat`, `U10.gEM_cat_eq`): `2^k` concatenated copies of a finite family
  on `[0,T]` give a family on `[0, 2^k T]` with exactly `2^k` times the expected maximum
  (`HigherDimLFPP.Var.vecEM_pi_eq`).
* **Sup form** (`SD:prop2.1#sup-form`, `SD:prop2.1`): `T → ∞` along `2^k T`, then `η ↓ 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory Filter Topology Set

namespace LFPPSmallDisorder

open HigherDimLFPP (Rd)
open LQGDimension (gaussianExpectedMax PSDOn)

namespace U10

/-! ## Pinned dyadic paths -/

/-- Affine on every closed dyadic piece of level `n` of `[0, T]` (the piece condition of `DyPath`). -/
def Pieces (m : ℕ) (T : ℝ) (n : ℕ) (f : ℝ → Rd m) : Prop :=
  ∀ k : ℕ, k < 2 ^ n → ∃ α β : Rd m,
    ∀ t ∈ Icc ((k : ℝ) * T / 2 ^ n) (((k : ℝ) + 1) * T / 2 ^ n), f t = t • α + β

/-- Refinement of the dyadic level. -/
theorem pieces_mono {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {n N : ℕ} (hnN : n ≤ N) {f : ℝ → Rd m}
    (hf : Pieces m T n f) : Pieces m T N f := by
  intro k hk
  set d : ℕ := 2 ^ (N - n) with hd
  have hd0 : 0 < d := by positivity
  have hN : (2 : ℕ) ^ N = 2 ^ n * d := by rw [hd, ← pow_add, Nat.add_sub_cancel' hnN]
  have hNr : (2 : ℝ) ^ N = 2 ^ n * d := by exact_mod_cast hN
  set q := k / d with hq
  have hq_lt : q < 2 ^ n := by
    rw [hq, Nat.div_lt_iff_lt_mul hd0, ← hN]
    exact hk
  obtain ⟨α, β, h⟩ := hf q hq_lt
  have h1 : q * d ≤ k := Nat.div_mul_le_self k d
  have h2 : k + 1 ≤ (q + 1) * d := by
    have := Nat.lt_mul_div_succ k hd0
    rw [mul_comm]
    exact this
  have h1' : (q : ℝ) * d ≤ k := by exact_mod_cast h1
  have h2' : (k : ℝ) + 1 ≤ ((q : ℝ) + 1) * d := by exact_mod_cast h2
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  refine ⟨α, β, fun t ht => h t ⟨?_, ?_⟩⟩
  · calc (q : ℝ) * T / 2 ^ n = ((q : ℝ) * d) * T / (2 ^ n * d) := by field_simp
      _ ≤ (k : ℝ) * T / (2 ^ n * d) := by gcongr
      _ = (k : ℝ) * T / 2 ^ N := by rw [hNr]
      _ ≤ t := ht.1
  · calc t ≤ ((k : ℝ) + 1) * T / 2 ^ N := ht.2
      _ = ((k : ℝ) + 1) * T / (2 ^ n * d) := by rw [hNr]
      _ ≤ (((q : ℝ) + 1) * d) * T / (2 ^ n * d) := by gcongr
      _ = ((q : ℝ) + 1) * T / 2 ^ n := by field_simp

/-- A function with the piece property is continuous on `[0, j T / 2ⁿ]` for every `j ≤ 2ⁿ`. -/
theorem continuousOn_of_pieces_aux {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {f : ℝ → Rd m}
    (hf : Pieces m T n f) :
    ∀ j : ℕ, j ≤ 2 ^ n → ContinuousOn f (Icc 0 ((j : ℝ) * T / 2 ^ n)) := by
  intro j
  induction j with
  | zero => intro _; simp
  | succ j ih =>
    intro hj
    have h1 : (0 : ℝ) ≤ (j : ℝ) * T / 2 ^ n := by positivity
    have h2 : (j : ℝ) * T / 2 ^ n ≤ ((j : ℝ) + 1) * T / 2 ^ n := by gcongr; linarith
    rw [Nat.cast_succ, ← Icc_union_Icc_eq_Icc h1 h2]
    refine (ih (by omega)).union_of_isClosed ?_ isClosed_Icc isClosed_Icc
    obtain ⟨α, β, h⟩ := hf j (by omega)
    exact ((continuous_id.smul continuous_const).add continuous_const).continuousOn.congr
      (fun x hx => h x hx)

/-- A pinned dyadic path is continuous on `ℝ`. -/
theorem continuous_of_mem {m : ℕ} {T : ℝ} (hT : 0 ≤ T) {f : ℝ → Rd m} (hf : f ∈ DyPath m T) :
    Continuous f := by
  obtain ⟨h0, hT', hout, n, hp⟩ := hf
  have hc : ContinuousOn f (Icc 0 T) := by
    have := continuousOn_of_pieces_aux hT hp (2 ^ n) le_rfl
    have hL : (0 : ℝ) < 2 ^ n := by positivity
    rwa [Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_div_cancel₀ T hL.ne'] at this
  have hz1 : EqOn f (fun _ => (0 : Rd m)) (Iic 0) := fun t ht => by
    rcases lt_or_eq_of_le (show t ≤ 0 from ht) with h | h
    · exact hout t (fun h' => by linarith [h'.1])
    · rw [h]; exact h0
  have hz2 : EqOn f (fun _ => (0 : Rd m)) (Ici T) := fun t ht => by
    rcases lt_or_eq_of_le (show T ≤ t from ht) with h | h
    · exact hout t (fun h' => by linarith [h'.2])
    · rw [← h]; exact hT'
  have hU : Iic (0 : ℝ) ∪ Icc 0 T ∪ Ici T = univ := by
    ext t
    simp only [mem_union, mem_Iic, mem_Icc, mem_Ici, mem_univ, iff_true]
    by_cases h1 : t ≤ 0
    · exact Or.inl (Or.inl h1)
    by_cases h2 : T ≤ t
    · exact Or.inr h2
    exact Or.inl (Or.inr ⟨by linarith, by linarith⟩)
  rw [← continuousOn_univ, ← hU]
  refine ((continuousOn_const.congr hz1).union_of_isClosed hc isClosed_Iic
    isClosed_Icc).union_of_isClosed (continuousOn_const.congr hz2) (isClosed_Iic.union isClosed_Icc)
    isClosed_Ici

/-- A pinned path vanishes off the open interval `(0, T)`. -/
theorem eq_zero_of_mem {m : ℕ} {T : ℝ} {f : ℝ → Rd m} (hf : f ∈ DyPath m T) {s : ℝ}
    (hs : s ≤ 0 ∨ T ≤ s) : f s = 0 := by
  obtain ⟨h0, hT', hout, -⟩ := hf
  rcases hs with hs | hs
  · rcases lt_or_eq_of_le hs with h | h
    · exact hout s (fun h' => by linarith [h'.1])
    · rw [h]; exact h0
  · rcases lt_or_eq_of_le hs with h | h
    · exact hout s (fun h' => by linarith [h'.2])
    · rw [← h]; exact hT'

/-! ## Interval integrals that agree on the open interval -/

/-- Two functions that agree on `(s, u)`: integrability and the interval integral transfer. -/
theorem intervalIntegral_congr_Ioo {s u : ℝ} (hsu : s ≤ u) {φ ψ : ℝ → ℝ}
    (h : ∀ t ∈ Ioo s u, φ t = ψ t) (hψ : IntervalIntegrable ψ volume s u) :
    IntervalIntegrable φ volume s u ∧ ∫ t in s..u, φ t = ∫ t in s..u, ψ t := by
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsu, integrableOn_Ioc_iff_integrableOn_Ioo]
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsu, integrableOn_Ioc_iff_integrableOn_Ioo] at hψ
    exact hψ.congr_fun (fun t ht => (h t ht).symm) measurableSet_Ioo
  · rw [intervalIntegral.integral_of_le hsu, intervalIntegral.integral_of_le hsu,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo h

/-- The derivative of a function that is affine on `[s, u]`, at interior points. -/
theorem deriv_eq_of_affine {m : ℕ} {s u : ℝ} {f : ℝ → Rd m} {α β : Rd m}
    (h : ∀ t ∈ Icc s u, f t = t • α + β) {t : ℝ} (ht : t ∈ Ioo s u) : deriv f t = α := by
  have hev : f =ᶠ[𝓝 t] fun t => t • α + β := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
    exact h x (Ioo_subset_Icc_self hx)
  have hd : HasDerivAt (fun t : ℝ => t • α + β) α t := by
    simpa using ((hasDerivAt_id t).smul_const α).add_const β
  exact (hd.congr_of_eventuallyEq hev).deriv

/-- The kinetic integrand on one affine piece. -/
theorem piece_integral {m : ℕ} {s u : ℝ} (hsu : s ≤ u) {f : ℝ → Rd m} {α β : Rd m}
    (h : ∀ t ∈ Icc s u, f t = t • α + β) :
    IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume s u ∧
      ∫ t in s..u, ‖deriv f t‖ ^ 2 = (u - s) * ‖α‖ ^ 2 := by
  have := intervalIntegral_congr_Ioo hsu (φ := fun t => ‖deriv f t‖ ^ 2) (ψ := fun _ => ‖α‖ ^ 2)
    (fun t ht => by simp only [deriv_eq_of_affine h ht]) intervalIntegrable_const
  refine ⟨this.1, ?_⟩
  rw [this.2, intervalIntegral.integral_const, smul_eq_mul]

/-- **The kinetic term on a dyadic mesh finer than the path** (SD (2.15), exact form):
`∫₀^T |f'|² = Σ_{j<2^N} (2^N/T) |f((j+1)T/2^N) − f(jT/2^N)|²`, and `|f'|²` is integrable on `[0, T]`. -/
theorem integral_sq_deriv_eq_sum {m : ℕ} {T : ℝ} (hT : 0 < T) {N : ℕ} {f : ℝ → Rd m}
    (hf : Pieces m T N f) :
    IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume 0 T ∧
    ∫ t in (0 : ℝ)..T, ‖deriv f t‖ ^ 2 =
      ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N / T *
        ‖f (((j : ℝ) + 1) * T / 2 ^ N) - f ((j : ℝ) * T / 2 ^ N)‖ ^ 2 := by
  set a : ℕ → ℝ := fun j => (j : ℝ) * T / 2 ^ N with ha
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have hstep : ∀ j : ℕ, a (j + 1) = ((j : ℝ) + 1) * T / 2 ^ N := fun j => by
    simp only [ha, Nat.cast_succ]
  have hle : ∀ j : ℕ, a j ≤ a (j + 1) := fun j => by
    rw [hstep]; simp only [ha]; gcongr; linarith
  have hpiece : ∀ j < 2 ^ N, IntervalIntegrable (fun t => ‖deriv f t‖ ^ 2) volume (a j) (a (j + 1)) ∧
      ∫ t in a j..a (j + 1), ‖deriv f t‖ ^ 2 = (2 : ℝ) ^ N / T *
        ‖f (((j : ℝ) + 1) * T / 2 ^ N) - f ((j : ℝ) * T / 2 ^ N)‖ ^ 2 := by
    intro j hj
    obtain ⟨α, β, h⟩ := hf j hj
    have h' : ∀ t ∈ Icc (a j) (a (j + 1)), f t = t • α + β := by
      rw [hstep]; exact h
    obtain ⟨hi, hv⟩ := piece_integral (hle j) h'
    refine ⟨hi, ?_⟩
    rw [hv, ← hstep, show (j : ℝ) * T / 2 ^ N = a j from rfl,
      h' (a (j + 1)) ⟨hle j, le_rfl⟩, h' (a j) ⟨le_rfl, hle j⟩]
    have e : a (j + 1) • α + β - (a j • α + β) = (a (j + 1) - a j) • α := by
      rw [sub_smul]; abel
    rw [e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 (hle j))]
    have hd : a (j + 1) - a j = T / 2 ^ N := by rw [hstep]; simp only [ha]; ring
    rw [hd]
    field_simp
  have h0 : a 0 = 0 := by simp [ha]
  have hn : a (2 ^ N) = T := by simp only [ha]; push_cast; field_simp
  refine ⟨?_, ?_⟩
  · have := IntervalIntegrable.trans_iterate (fun k hk => (hpiece k hk).1)
    rwa [h0, hn] at this
  · have := intervalIntegral.sum_integral_adjacent_intervals (fun k hk => (hpiece k hk).1)
    rw [h0, hn] at this
    rw [← this]
    exact Finset.sum_congr rfl fun j hj => (hpiece j (Finset.mem_range.1 hj)).2

/-! ## SD (2.15): the periodic energy of the sampled path -/

/-- **SD (2.15), discrete form.** For a sequence `g` with `g 0 = g M = 0`, mesh `h`, `T = M h`,
`a_T = a − T⁻¹` and `µ = T⁻³`: `−(a/2h) Σ_{j<M} |g_{j+1} − g_j|² ≤ perDrift_{a_T, µ}(g)`. -/
theorem neg_kinetic_le_perDrift {m M : ℕ} (hM : 0 < M) (g : ℕ → Rd m) (hg0 : g 0 = 0)
    (hgM : g M = 0) {a h T : ℝ} (hh : 0 < h) (hT : T = M * h) :
    -(a / (2 * h)) * ∑ j ∈ Finset.range M, ‖g (j + 1) - g j‖ ^ 2 ≤
      perDrift m M h (a - T⁻¹) ((T⁻¹) ^ 3) (fun j => g j) := by
  obtain ⟨n, rfl⟩ : ∃ n, M = n + 1 := ⟨M - 1, by omega⟩
  set D := ∑ j ∈ Finset.range (n + 1), ‖g (j + 1) - g j‖ ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrot : ∑ j : Fin (n + 1), ‖g ((finRotate (n + 1) j : ℕ)) - g j‖ ^ 2 = D := by
    rw [hD, ← Fin.sum_univ_eq_sum_range (fun j => ‖g (j + 1) - g j‖ ^ 2) (n + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coe_finRotate]
    split_ifs with hj
    · subst hj
      simp [Fin.val_last, hg0, hgM]
    · rfl
  have hpt : ∀ j ≤ n + 1, ‖g j‖ ^ 2 ≤ ((n : ℝ) + 1) * D := by
    intro j hj
    have htel : g j = ∑ i ∈ Finset.range j, (g (i + 1) - g i) := by
      rw [Finset.sum_range_sub (fun i => g i) j, hg0, sub_zero]
    have h1 : ‖g j‖ ≤ ∑ i ∈ Finset.range j, ‖g (i + 1) - g i‖ := by
      rw [htel]; exact norm_sum_le _ _
    have h2 : (∑ i ∈ Finset.range j, ‖g (i + 1) - g i‖) ^ 2 ≤
        j * ∑ i ∈ Finset.range j, ‖g (i + 1) - g i‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.range j) (f := fun i => ‖g (i + 1) - g i‖)
      simpa using this
    have h3 : ∑ i ∈ Finset.range j, ‖g (i + 1) - g i‖ ^ 2 ≤ D :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj) (fun _ _ _ => sq_nonneg _)
    have hj' : (j : ℝ) ≤ n + 1 := by exact_mod_cast hj
    calc ‖g j‖ ^ 2 ≤ (∑ i ∈ Finset.range j, ‖g (i + 1) - g i‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ ≤ j * ∑ i ∈ Finset.range j, ‖g (i + 1) - g i‖ ^ 2 := h2
      _ ≤ ((n : ℝ) + 1) * D :=
          mul_le_mul hj' h3 (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
  have hsum : ∑ j : Fin (n + 1), ‖g j‖ ^ 2 ≤ ((n : ℝ) + 1) * (((n : ℝ) + 1) * D) := by
    calc ∑ j : Fin (n + 1), ‖g j‖ ^ 2 ≤ ∑ _j : Fin (n + 1), ((n : ℝ) + 1) * D :=
          Finset.sum_le_sum fun j _ => hpt j (by omega)
      _ = ((n : ℝ) + 1) * (((n : ℝ) + 1) * D) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
  unfold perDrift
  simp only []
  rw [hrot]
  have hT0 : 0 < T := by rw [hT]; positivity
  have key : (T⁻¹) ^ 3 * h / 2 * (((n : ℝ) + 1) * (((n : ℝ) + 1) * D)) = T⁻¹ / (2 * h) * D := by
    rw [hT]; push_cast; field_simp
  have hc : 0 ≤ (T⁻¹) ^ 3 * h / 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left hsum hc
  have e : -((a - T⁻¹) / (2 * h)) * D = -(a / (2 * h)) * D + T⁻¹ / (2 * h) * D := by ring
  linarith

/-! ## Riemann sums of the sampled covariance -/

/-- **Finite-family covariance convergence** (SD l. 416–418): the sampled covariance
`perCov m 2^N (T/2^N) B̂` with `B̂(s) = m⁻¹ B(ms)`, i.e. `Σ_j h B(|f(jh) − g(jh)|²)`, converges to
`pathCov m (B(|·|²)) T f g` for continuous paths. -/
theorem tendsto_perCov_sample {m : ℕ} (hm : 1 ≤ m) {B : ℝ → ℝ} (hB : Continuous B) {T : ℝ}
    (hT : 0 < T) {f g : ℝ → Rd m} (hf : Continuous f) (hg : Continuous g) :
    Tendsto (fun N : ℕ => perCov m (2 ^ N) (T / 2 ^ N) (fun s => (m : ℝ)⁻¹ * B (m * s))
        (fun j => f (((j : ℕ) : ℝ) * T / 2 ^ N)) (fun j => g (((j : ℕ) : ℝ) * T / 2 ^ N)))
      atTop (𝓝 (pathCov m (fun x => B (‖x‖ ^ 2)) T f g)) := by
  set G : ℝ → ℝ := fun s => T * B (‖f (T * s) - g (T * s)‖ ^ 2) with hG
  have hGc : Continuous G := by
    refine continuous_const.mul (hB.comp ?_)
    exact ((hf.comp (continuous_const.mul continuous_id)).sub
      (hg.comp (continuous_const.mul continuous_id))).norm.pow 2
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hlim := (LQGDimension.SegLaw.tendsto_riemannSum hGc).comp
    (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1 : ℕ) < 2))
  have hint : ∫ s in (0 : ℝ)..1, G s = pathCov m (fun x => B (‖x‖ ^ 2)) T f g := by
    simp only [hG, pathCov]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun t => B (‖f t - g t‖ ^ 2)) hT.ne', mul_zero,
      mul_one, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]
  rw [hint] at hlim
  refine hlim.congr fun N => ?_
  simp only [Function.comp_apply, LQGDimension.SegLaw.riemannSum, perCov]
  rw [← Fin.sum_univ_eq_sum_range (fun k => G ((k : ℝ) / ((2 ^ N : ℕ) : ℝ))) (2 ^ N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [hG]
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  have e1 : T * (((j : ℕ) : ℝ) / ((2 ^ N : ℕ) : ℝ)) = ((j : ℕ) : ℝ) * T / 2 ^ N := by
    push_cast; ring
  rw [e1, mul_div_cancel₀ _ hm0]
  push_cast
  field_simp

/-! ## Product families: superadditivity over blocks (`L2:S1-SUPER`) -/

/-- **Product equality** at the level of `gaussianExpectedMax`: over `F^K`, the covariance
`Σ_j C(σ_j, τ_j)` (independent copies) and the drift `Σ_j b(σ_j)` give `K` times the expected maximum
over `F` (`HigherDimLFPP.Var.vecEM_pi_eq` through a Gram representation). -/
theorem gEM_piFinset_sum {ι : Type} (F : Finset ι) (C : ι → ι → ℝ) (hC : PSDOn F C) (b : ι → ℝ)
    {K : ℕ} (hK : 1 ≤ K) :
    gaussianExpectedMax (Fintype.piFinset fun _ : Fin K => F)
        (fun σ τ => ∑ j, C (σ j) (τ j)) (fun σ => ∑ j, b (σ j)) =
      K * gaussianExpectedMax F C b := by
  classical
  rcases F.eq_empty_or_nonempty with rfl | hF
  · have : (Fintype.piFinset fun _ : Fin K => (∅ : Finset ι)) = ∅ :=
      Fintype.piFinset_eq_empty.2 ⟨⟨0, hK⟩, rfl⟩
    rw [this, HigherDimLFPP.Var.gEM_empty, HigherDimLFPP.Var.gEM_empty, mul_zero]
  obtain ⟨v, hv⟩ := LQGDimension.exists_gram_of_psdOn F C hC
  have h1 : gaussianExpectedMax (Fintype.piFinset fun _ : Fin K => F)
      (fun σ τ => ∑ j, C (σ j) (τ j)) (fun σ => ∑ j, b (σ j)) =
      gaussianExpectedMax (Fintype.piFinset fun _ : Fin K => F)
      (fun σ τ => inner ℝ (WithLp.toLp 2 (fun j => v (σ j)) : PiLp 2 (fun _ : Fin K => _))
        (WithLp.toLp 2 (fun j => v (τ j)) : PiLp 2 (fun _ : Fin K => _))) (fun σ => ∑ j, b (σ j)) := by
    apply LQGDimension.gaussianExpectedMax_congr
    intro σ hσ τ hτ
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (hv _ (Fintype.mem_piFinset.1 hσ j) _ (Fintype.mem_piFinset.1 hτ j)).symm
  rw [h1, LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax
    (E := PiLp 2 (fun _ : Fin K => EuclideanSpace ℝ F)) (Fintype.piFinset fun _ : Fin K => F)
    (fun σ => WithLp.toLp 2 (fun j => v (σ j))) _,
    HigherDimLFPP.Var.vecEM_pi_eq F hF v b, ← LQGDimension.gaussianExpectedMax_gram_eq_vecExpectedMax]
  congr 1
  exact LQGDimension.gaussianExpectedMax_congr F b (fun i hi j hj => hv i hi j hj)

/-- `K` paths on `[0, T]` placed side by side on `[0, K T]`. -/
def cat {m : ℕ} (K : ℕ) (T : ℝ) (σ : Fin K → ℝ → Rd m) : ℝ → Rd m :=
  fun t => ∑ j : Fin K, σ j (t - ((j : ℕ) : ℝ) * T)

/-- On the `i`-th block the concatenation is the `i`-th path, shifted. -/
theorem cat_eq {m K : ℕ} {T : ℝ} (hT : 0 < T) {σ : Fin K → ℝ → Rd m}
    (hσ : ∀ j, σ j ∈ DyPath m T) (i : Fin K) {t : ℝ}
    (ht : t ∈ Icc (((i : ℕ) : ℝ) * T) ((((i : ℕ) : ℝ) + 1) * T)) :
    cat K T σ t = σ i (t - ((i : ℕ) : ℝ) * T) := by
  unfold cat
  refine Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)
  apply eq_zero_of_mem (hσ j)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hji) with h | h
  · right
    have h' : ((j : ℕ) : ℝ) + 1 ≤ (i : ℕ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' hT.le
    nlinarith [ht.1]
  · left
    have h' : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
    have := mul_le_mul_of_nonneg_right h' hT.le
    nlinarith [ht.2]

/-- A shifted pinned path is affine on every dyadic piece `[iT/2ⁿ, (i+1)T/2ⁿ]` of `ℝ₊`. -/
theorem shift_pieces {m : ℕ} {T : ℝ} (hT : 0 < T) {f : ℝ → Rd m} (hf : f ∈ DyPath m T) {n : ℕ}
    (hp : Pieces m T n f) (j i : ℕ) :
    ∃ α β : Rd m, ∀ t ∈ Icc ((i : ℝ) * T / 2 ^ n) (((i : ℝ) + 1) * T / 2 ^ n),
      f (t - (j : ℝ) * T) = t • α + β := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  by_cases h1 : i + 1 ≤ j * 2 ^ n
  · refine ⟨0, 0, fun t ht => ?_⟩
    have h1' : ((i : ℝ) + 1) ≤ (j : ℝ) * 2 ^ n := by exact_mod_cast h1
    have h3 : ((i : ℝ) + 1) * T / 2 ^ n ≤ (j : ℝ) * T := by
      rw [div_le_iff₀ h2n]
      nlinarith
    have hz : t - (j : ℝ) * T ≤ 0 := by linarith [ht.2]
    rw [eq_zero_of_mem hf (Or.inl hz)]
    simp
  by_cases h2 : (j + 1) * 2 ^ n ≤ i
  · refine ⟨0, 0, fun t ht => ?_⟩
    have h2' : ((j : ℝ) + 1) * 2 ^ n ≤ i := by exact_mod_cast h2
    have h3 : ((j : ℝ) + 1) * T ≤ (i : ℝ) * T / 2 ^ n := by
      rw [le_div_iff₀ h2n]
      nlinarith
    have hz : T ≤ t - (j : ℝ) * T := by linarith [ht.1]
    rw [eq_zero_of_mem hf (Or.inr hz)]
    simp
  push Not at h1 h2
  have hsplit : (j + 1) * 2 ^ n = j * 2 ^ n + 2 ^ n := by ring
  obtain ⟨r, hri⟩ : ∃ r, i = r + j * 2 ^ n := ⟨i - j * 2 ^ n, by omega⟩
  have hr_lt : r < 2 ^ n := by omega
  obtain ⟨α, β, h⟩ := hp r hr_lt
  refine ⟨α, β - ((j : ℝ) * T) • α, fun t ht => ?_⟩
  have hiR : (i : ℝ) = r + j * 2 ^ n := by exact_mod_cast hri
  have hmem : t - (j : ℝ) * T ∈ Icc ((r : ℝ) * T / 2 ^ n) (((r : ℝ) + 1) * T / 2 ^ n) := by
    rw [hiR] at ht
    have e1 : ((r : ℝ) + j * 2 ^ n) * T / 2 ^ n = (r : ℝ) * T / 2 ^ n + j * T := by
      field_simp
    have e2 : ((r : ℝ) + j * 2 ^ n + 1) * T / 2 ^ n = ((r : ℝ) + 1) * T / 2 ^ n + j * T := by
      field_simp
      ring
    constructor
    · linarith [ht.1]
    · linarith [ht.2]
  rw [h _ hmem, sub_smul]
  abel

/-- **The concatenation of `2^k` pinned dyadic paths on `[0, T]` is a pinned dyadic path on `[0, 2^k T]`.** -/
theorem cat_mem {m : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ) {σ : Fin (2 ^ k) → ℝ → Rd m}
    (hσ : ∀ j, σ j ∈ DyPath m T) : cat (2 ^ k) T σ ∈ DyPath m ((2 : ℝ) ^ k * T) := by
  have hj : ∀ j : Fin (2 ^ k), ((j : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ k := fun j => by
    have : (j : ℕ) + 1 ≤ 2 ^ k := j.2
    exact_mod_cast this
  refine ⟨?_, ?_, fun t ht => ?_, ?_⟩
  · unfold cat
    refine Finset.sum_eq_zero fun j _ => eq_zero_of_mem (hσ j) (Or.inl ?_)
    have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) * T := by positivity
    linarith
  · unfold cat
    refine Finset.sum_eq_zero fun j _ => eq_zero_of_mem (hσ j) (Or.inr ?_)
    have := mul_le_mul_of_nonneg_right (hj j) hT.le
    nlinarith
  · unfold cat
    refine Finset.sum_eq_zero fun j _ => eq_zero_of_mem (hσ j) ?_
    simp only [mem_Icc, not_and_or, not_le] at ht
    rcases ht with ht | ht
    · left
      have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) * T := by positivity
      linarith
    · right
      have := mul_le_mul_of_nonneg_right (hj j) hT.le
      nlinarith
  · have hlev : ∀ j, ∃ n, Pieces m T n (σ j) := fun j => by
      obtain ⟨-, -, -, n, hn⟩ := hσ j
      exact ⟨n, hn⟩
    choose lev hlev using hlev
    refine ⟨k + Finset.univ.sup lev, fun i hi => ?_⟩
    have hp : ∀ j, Pieces m T (Finset.univ.sup lev) (σ j) := fun j =>
      pieces_mono hT.le (Finset.le_sup (Finset.mem_univ j)) (hlev j)
    choose α β hαβ using fun j : Fin (2 ^ k) => shift_pieces hT (hσ j) (hp j) (j : ℕ) i
    refine ⟨∑ j, α j, ∑ j, β j, fun t ht => ?_⟩
    have e : ∀ x : ℝ, x * ((2 : ℝ) ^ k * T) / 2 ^ (k + Finset.univ.sup lev) =
        x * T / 2 ^ (Finset.univ.sup lev) := fun x => by
      rw [pow_add]
      field_simp
    rw [e, e] at ht
    unfold cat
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => hαβ j t ht

/-- **The path covariance is additive over the blocks of a concatenation.** -/
theorem pathCov_cat {m : ℕ} {T : ℝ} (hT : 0 < T) (K : ℕ) {C : Rd m → ℝ} (hC : Continuous C)
    {σ τ : Fin K → ℝ → Rd m} (hσ : ∀ j, σ j ∈ DyPath m T) (hτ : ∀ j, τ j ∈ DyPath m T)
    {T' : ℝ} (hT' : T' = (K : ℝ) * T) :
    pathCov m C T' (cat K T σ) (cat K T τ) = ∑ j, pathCov m C T (σ j) (τ j) := by
  subst hT'
  have hcs : Continuous (cat K T σ) := continuous_finsetSum _ fun j _ =>
    (continuous_of_mem hT.le (hσ j)).comp (continuous_id.sub continuous_const)
  have hct : Continuous (cat K T τ) := continuous_finsetSum _ fun j _ =>
    (continuous_of_mem hT.le (hτ j)).comp (continuous_id.sub continuous_const)
  have hint : Continuous fun t => C (cat K T σ t - cat K T τ t) := hC.comp (hcs.sub hct)
  set p : ℕ → ℝ := fun i => (i : ℝ) * T with hp
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := p) (n := K)
    (fun k _ => hint.intervalIntegrable (p k) (p (k + 1)))
  have h0 : p 0 = 0 := by simp [hp]
  have hK : p K = (K : ℝ) * T := rfl
  rw [h0, hK] at hsplit
  unfold pathCov
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range
    (fun i => ∫ t in p i..p (i + 1), C (cat K T σ t - cat K T τ t)) K]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hle : p i ≤ p (i + 1) := by
    simp only [hp]; push_cast; nlinarith
  have hEq : ∀ t ∈ uIcc (p i) (p (i + 1)), C (cat K T σ t - cat K T τ t) =
      (fun s => C (σ i s - τ i s)) (t - ((i : ℕ) : ℝ) * T) := by
    intro t ht
    rw [uIcc_of_le hle] at ht
    have ht' : t ∈ Icc (((i : ℕ) : ℝ) * T) ((((i : ℕ) : ℝ) + 1) * T) := by
      simpa [hp] using ht
    simp only [cat_eq hT hσ i ht', cat_eq hT hτ i ht']
  rw [intervalIntegral.integral_congr hEq,
    intervalIntegral.integral_comp_sub_right (fun s => C (σ i s - τ i s))]
  have e1 : p i - ((i : ℕ) : ℝ) * T = 0 := by simp only [hp]; ring
  have e2 : p (i + 1) - ((i : ℕ) : ℝ) * T = T := by simp only [hp]; push_cast; ring
  rw [e1, e2]

/-- **The kinetic term is additive over the blocks of a concatenation.** -/
theorem kinetic_cat {m : ℕ} {T : ℝ} (hT : 0 < T) (K : ℕ) (a : ℝ)
    {σ : Fin K → ℝ → Rd m} (hσ : ∀ j, σ j ∈ DyPath m T) {T' : ℝ} (hT' : T' = (K : ℝ) * T) :
    kinetic m a T' (cat K T σ) = ∑ j, kinetic m a T (σ j) := by
  subst hT'
  set p : ℕ → ℝ := fun i => (i : ℝ) * T with hp
  have hI : ∀ j, IntervalIntegrable (fun t => ‖deriv (σ j) t‖ ^ 2) volume 0 T := fun j => by
    obtain ⟨-, -, -, n, hn⟩ := hσ j
    exact (integral_sq_deriv_eq_sum hT hn).1
  have hpiece : ∀ i : Fin K,
      IntervalIntegrable (fun t => ‖deriv (cat K T σ) t‖ ^ 2) volume (p i) (p (i + 1)) ∧
      ∫ t in p i..p (i + 1), ‖deriv (cat K T σ) t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖deriv (σ i) t‖ ^ 2 := by
    intro i
    have hle : p i ≤ p (i + 1) := by
      simp only [hp]; push_cast; nlinarith
    have hshift : IntervalIntegrable (fun t => ‖deriv (σ i) (t - p i)‖ ^ 2) volume (p i) (p (i + 1)) := by
      have := (hI i).comp_sub_right (p i)
      have e1 : 0 + p i = p i := zero_add _
      have e2 : T + p i = p (i + 1) := by simp only [hp]; push_cast; ring
      rwa [e1, e2] at this
    have hder : ∀ t ∈ Ioo (p i) (p (i + 1)),
        ‖deriv (cat K T σ) t‖ ^ 2 = ‖deriv (σ i) (t - p i)‖ ^ 2 := by
      intro t ht
      have hev : cat K T σ =ᶠ[𝓝 t] fun s => σ i (s - p i) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with x hx
        apply cat_eq hT hσ i
        have := Ioo_subset_Icc_self hx
        simpa [hp] using this
      rw [hev.deriv_eq, deriv_comp_sub_const]
    obtain ⟨hi1, hi2⟩ := intervalIntegral_congr_Ioo hle hder hshift
    refine ⟨hi1, ?_⟩
    rw [hi2, intervalIntegral.integral_comp_sub_right (fun s => ‖deriv (σ i) s‖ ^ 2)]
    have e1 : p i - p i = 0 := sub_self _
    have e2 : p (i + 1) - p i = T := by simp only [hp]; push_cast; ring
    rw [e1, e2]
  have hsplit := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := p) (n := K)
    (f := fun t => ‖deriv (cat K T σ) t‖ ^ 2) (fun k hk => (hpiece ⟨k, hk⟩).1)
  have h0 : p 0 = 0 := by simp [hp]
  have hK : p K = (K : ℝ) * T := rfl
  rw [h0, hK] at hsplit
  unfold kinetic
  rw [← hsplit, ← Fin.sum_univ_eq_sum_range
    (fun i => ∫ t in p i..p (i + 1), ‖deriv (cat K T σ) t‖ ^ 2) K, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [(hpiece i).2]

/-- **Superadditivity** (`L2:S1-SUPER`): `2^k` concatenated copies of a finite family on `[0, T]` form a
finite family on `[0, 2^k T]` whose expected maximum is exactly `2^k` times that of the family. -/
theorem gEM_cat_eq {m : ℕ} {B : ℝ → ℝ} (hB : IsCompactMixture B) {T : ℝ} (hT : 0 < T) (a : ℝ)
    (k : ℕ) (F : Finset (DyPath m T)) :
    ∃ F' : Finset (DyPath m ((2 : ℝ) ^ k * T)),
      gaussianExpectedMax F'
          (fun f g => pathCov m (fun x => B (‖x‖ ^ 2)) ((2 : ℝ) ^ k * T) (f : ℝ → Rd m) g)
          (fun f => -kinetic m a ((2 : ℝ) ^ k * T) (f : ℝ → Rd m)) =
        (2 : ℝ) ^ k * gaussianExpectedMax F
          (fun f g => pathCov m (fun x => B (‖x‖ ^ 2)) T (f : ℝ → Rd m) g)
          (fun f => -kinetic m a T (f : ℝ → Rd m)) := by
  classical
  have hKR : (2 : ℝ) ^ k * T = ((2 ^ k : ℕ) : ℝ) * T := by push_cast; ring
  let Φ : (Fin (2 ^ k) → DyPath m T) → DyPath m ((2 : ℝ) ^ k * T) := fun σ =>
    ⟨cat (2 ^ k) T (fun j => (σ j : ℝ → Rd m)), cat_mem hT k (fun j => (σ j).2)⟩
  refine ⟨(Fintype.piFinset fun _ : Fin (2 ^ k) => F).image Φ, ?_⟩
  have hCc : Continuous fun x : Rd m => B (‖x‖ ^ 2) := hB.continuous.comp (continuous_norm.pow 2)
  have hT2 : 0 ≤ (2 : ℝ) ^ k * T := by positivity
  have hpsd' : PSDOn ((Fintype.piFinset fun _ : Fin (2 ^ k) => F).image Φ)
      (fun f g : DyPath m ((2 : ℝ) ^ k * T) =>
        pathCov m (fun x => B (‖x‖ ^ 2)) ((2 : ℝ) ^ k * T) (f : ℝ → Rd m) g) :=
    pathCov_psdOn_of_continuousOn m hB hT2 _ (fun f : DyPath m ((2 : ℝ) ^ k * T) => (f : ℝ → Rd m))
      (fun f _ => (continuous_of_mem hT2 f.2).continuousOn)
  have hpsd : PSDOn F (fun f g : DyPath m T => pathCov m (fun x => B (‖x‖ ^ 2)) T (f : ℝ → Rd m) g) :=
    pathCov_psdOn_of_continuousOn m hB hT.le _ (fun f : DyPath m T => (f : ℝ → Rd m))
      (fun f _ => (continuous_of_mem hT.le f.2).continuousOn)
  rw [HigherDimLFPP.Var.gEM_image _ Φ _ _ hpsd']
  have hcov : (fun σ τ : Fin (2 ^ k) → DyPath m T =>
      pathCov m (fun x => B (‖x‖ ^ 2)) ((2 : ℝ) ^ k * T) ((Φ σ : DyPath m _) : ℝ → Rd m) (Φ τ)) =
      fun σ τ => ∑ j, pathCov m (fun x => B (‖x‖ ^ 2)) T (σ j : ℝ → Rd m) (τ j) := by
    funext σ τ
    exact pathCov_cat hT (2 ^ k) hCc (fun j => (σ j).2) (fun j => (τ j).2) hKR
  have hdrift : (fun σ : Fin (2 ^ k) → DyPath m T =>
      -kinetic m a ((2 : ℝ) ^ k * T) ((Φ σ : DyPath m _) : ℝ → Rd m)) =
      fun σ => ∑ j, -kinetic m a T (σ j : ℝ → Rd m) := by
    funext σ
    rw [Finset.sum_neg_distrib]
    congr 1
    exact kinetic_cat hT (2 ^ k) a (fun j => (σ j).2) hKR
  rw [hcov, hdrift]
  have := gEM_piFinset_sum F (fun f g : DyPath m T => pathCov m (fun x => B (‖x‖ ^ 2)) T (f : ℝ → Rd m) g)
    hpsd (fun f => -kinetic m a T (f : ℝ → Rd m)) (K := 2 ^ k) Nat.one_le_two_pow
  rw [Nat.cast_pow, Nat.cast_ofNat] at this
  exact this

/-! ## The two U9 inputs (early start: probe statements verbatim) -/

/-- The statement of U9's `P_U9_periodic_ground_state` (probe, verbatim). -/
def GroundStateHyp : Prop :=
  ∀ (m M : ℕ) (_hm : 1 ≤ m) (_hM : 3 ≤ M) (B : ℝ → ℝ) (_hB : IsCompactMixture B)
    {h a μ η : ℝ} (_hh : 0 < h) (_ha : 0 < a) (_hμ : 0 < μ) (_hη : 0 < η) (H : ℝ → ℝ) (_hH : IsTrialH H)
    (E : ℝ)
    (_hE : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (1 + η⁻¹) / (2 * (M * h)) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ E)
    (_hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    (_hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
    (F : Finset (Fin M → Rd m)),
    gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
      ≤ m * (M * h) * ((1 + η) / (8 * a) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + E)

/-- The statement of U9's `P_U9_ET_le` (probe, verbatim). -/
def ETHyp : Prop :=
  ∀ (H : ℝ → ℝ) (_hH : IsTrialH H) {η : ℝ} (_hη : 0 < η),
    ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ q : ℝ, 0 ≤ q →
      -(T⁻¹) ^ 3 * q / 2 + (1 + η⁻¹) / (2 * T) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ C * (1 + Real.log T) / T

/-! ## Finite horizon: SD (2.13) for the pinned problem (`SD:prop2.1#finite-T`) -/

/-- **The pinned problem at a finite horizon** (`SD:prop2.1#finite-T`, `SD:prop2.1#finite-family-limit`,
`SD:s2.6-m-gain#finite-T`): for `T > 1/a` (`T > 0`, `T⁻¹ < a`), every finite family of pinned dyadic paths satisfies
`E max (X_{T,C} − (a/2)∫|f'|²) ≤ m T ((1+η)/(8 a_T) ∫H⁻² + 2∫ H(z) m B''(2mz) dz + E)`, `a_T = a − T⁻¹`,
where `E` bounds `E_{T,T⁻³,η}(H)`.  Sampling at the dyadic mesh `h = T/2^N` (SD (2.15)), U9 for
`B̂(s) = m⁻¹B(ms)` at mass `T⁻³`, and the covariance limit `N → ∞`. -/
theorem gEM_pathCov_le_of (hgs : GroundStateHyp) {m : ℕ} (hm : 1 ≤ m) {B : ℝ → ℝ}
    (hB : IsCompactMixture B) {a : ℝ} {H : ℝ → ℝ} (hH : IsTrialH H)
    (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (m * (2 * z))) (Set.Ioi 0))
    {T η E : ℝ} (hT : 0 < T) (haT : T⁻¹ < a) (hη : 0 < η)
    (hE : ∀ q : ℝ, 0 ≤ q → -(T⁻¹) ^ 3 * q / 2 + (1 + η⁻¹) / (2 * T) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ E)
    (F : Finset (DyPath m T)) :
    gaussianExpectedMax F (fun f g => pathCov m (fun x => B (‖x‖ ^ 2)) T (f : ℝ → Rd m) g)
        (fun f => -kinetic m a T (f : ℝ → Rd m))
      ≤ m * T * ((1 + η) / (8 * (a - T⁻¹)) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z)))) + E) := by
  classical
  have haT' : 0 < a - T⁻¹ := by linarith
  have hμ : 0 < (T⁻¹) ^ 3 := by positivity
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  set Bh : ℝ → ℝ := fun s => (m : ℝ)⁻¹ * B (m * s) with hBh_def
  have hBh : IsCompactMixture Bh := P_U2_Bhat m hm B hB
  have hd2 : ∀ x, iteratedDeriv 2 Bh x = m * iteratedDeriv 2 B (m * x) := by
    intro x
    have hc2 : ContDiff ℝ 2 B := hB.contDiff.of_le (WithTop.coe_le_coe.2 le_top)
    have h1 : iteratedDeriv 2 (fun x => B (m * x)) = fun x => (m : ℝ) ^ 2 * iteratedDeriv 2 B (m * x) :=
      iteratedDeriv_comp_const_mul hc2 m
    have hc2' : ContDiff ℝ 2 fun x => B (m * x) := hc2.comp (contDiff_const.mul contDiff_id)
    have h2 : iteratedDeriv 2 Bh x = (m : ℝ)⁻¹ * iteratedDeriv 2 (fun x => B (m * x)) x :=
      iteratedDeriv_const_mul _ hc2'.contDiffAt
    rw [h2, h1]
    field_simp
  have hI2h : IntegrableOn (fun z => H z * iteratedDeriv 2 Bh (2 * z)) (Set.Ioi 0) := by
    have := Integrable.const_mul hI2 (m : ℝ)
    refine IntegrableOn.congr_fun this (fun z _ => ?_) measurableSet_Ioi
    simp only [hd2]
    ring
  have hInt_eq : (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 Bh (2 * z)) =
      ∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z))) := by
    congr 1
    funext z
    rw [hd2]
  have hlev : ∀ f : DyPath m T, ∃ n, Pieces m T n (f : ℝ → Rd m) := fun f => by
    obtain ⟨-, -, -, n, hn⟩ := f.2
    exact ⟨n, hn⟩
  choose lev hlev using hlev
  -- the sampled problems
  have hbound : ∀ N : ℕ, max 2 (F.sup lev) ≤ N →
      gaussianExpectedMax F (fun f g => perCov m (2 ^ N) (T / 2 ^ N) Bh
          (fun j => (f : ℝ → Rd m) (((j : ℕ) : ℝ) * T / 2 ^ N))
          (fun j => (g : ℝ → Rd m) (((j : ℕ) : ℝ) * T / 2 ^ N)))
        (fun f => -kinetic m a T (f : ℝ → Rd m))
      ≤ m * T * ((1 + η) / (8 * (a - T⁻¹)) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z)))) + E) := by
    intro N hN
    have h2N : (0 : ℝ) < 2 ^ N := by positivity
    have hh : 0 < T / 2 ^ N := by positivity
    have hM3 : 3 ≤ 2 ^ N := by
      have : 2 ≤ N := le_trans (le_max_left _ _) hN
      calc 3 ≤ 2 ^ 2 := by norm_num
        _ ≤ 2 ^ N := Nat.pow_le_pow_right (by norm_num) this
    have hMh : ((2 ^ N : ℕ) : ℝ) * (T / 2 ^ N) = T := by push_cast; field_simp
    let S : DyPath m T → (Fin (2 ^ N) → Rd m) := fun f j => (f : ℝ → Rd m) (((j : ℕ) : ℝ) * T / 2 ^ N)
    have hpsdI : PSDOn (F.image S) (perCov m (2 ^ N) (T / 2 ^ N) Bh) :=
      P_U2_perCov_psd m (2 ^ N) hm hh.le Bh hBh _
    have hpsdF : PSDOn F (fun f g => perCov m (2 ^ N) (T / 2 ^ N) Bh (S f) (S g)) :=
      HigherDimLFPP.psdOn_comp S hpsdI
    have hdrift : ∀ f ∈ F, -kinetic m a T (f : ℝ → Rd m) ≤
        perDrift m (2 ^ N) (T / 2 ^ N) (a - T⁻¹) ((T⁻¹) ^ 3) (S f) + 0 := by
      intro f hf
      rw [add_zero]
      have hp : Pieces m T N (f : ℝ → Rd m) :=
        pieces_mono hT.le (((Finset.le_sup hf).trans (le_max_right _ _)).trans hN) (hlev f)
      obtain ⟨-, hsum⟩ := integral_sq_deriv_eq_sum hT hp
      obtain ⟨hf0, hfT, -, -⟩ := f.2
      let g : ℕ → Rd m := fun j => (f : ℝ → Rd m) ((j : ℝ) * T / 2 ^ N)
      have hg0 : g 0 = 0 := by simp [g, hf0]
      have hgM : g (2 ^ N) = 0 := by
        show (f : ℝ → Rd m) (((2 ^ N : ℕ) : ℝ) * T / 2 ^ N) = 0
        rw [show ((2 ^ N : ℕ) : ℝ) * T / 2 ^ N = T by push_cast; field_simp]
        exact hfT
      have hsum' : ∫ t in (0 : ℝ)..T, ‖deriv (f : ℝ → Rd m) t‖ ^ 2 =
          ∑ j ∈ Finset.range (2 ^ N), (2 : ℝ) ^ N / T * ‖g (j + 1) - g j‖ ^ 2 := by
        rw [hsum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [g, Nat.cast_succ]
      have hkin : -kinetic m a T (f : ℝ → Rd m) =
          -(a / (2 * (T / 2 ^ N))) * ∑ j ∈ Finset.range (2 ^ N), ‖g (j + 1) - g j‖ ^ 2 := by
        unfold kinetic
        rw [hsum', ← Finset.mul_sum]
        field_simp
      rw [hkin]
      exact neg_kinetic_le_perDrift (by positivity) g hg0 hgM hh hMh.symm
    have hE' : ∀ q : ℝ, 0 ≤ q → -(T⁻¹) ^ 3 * q / 2 +
        (1 + η⁻¹) / (2 * (((2 ^ N : ℕ) : ℝ) * (T / 2 ^ N))) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ E := by
      rw [hMh]; exact hE
    calc gaussianExpectedMax F (fun f g => perCov m (2 ^ N) (T / 2 ^ N) Bh (S f) (S g))
          (fun f => -kinetic m a T (f : ℝ → Rd m))
        ≤ gaussianExpectedMax F (fun f g => perCov m (2 ^ N) (T / 2 ^ N) Bh (S f) (S g))
            (fun f => perDrift m (2 ^ N) (T / 2 ^ N) (a - T⁻¹) ((T⁻¹) ^ 3) (S f)) + 0 :=
          HigherDimLFPP.Var.gEM_le_add_of_le F _ hpsdF le_rfl hdrift
      _ = gaussianExpectedMax (F.image S) (perCov m (2 ^ N) (T / 2 ^ N) Bh)
            (perDrift m (2 ^ N) (T / 2 ^ N) (a - T⁻¹) ((T⁻¹) ^ 3)) := by
          rw [add_zero, HigherDimLFPP.Var.gEM_image F S _ _ hpsdI]
      _ ≤ m * (((2 ^ N : ℕ) : ℝ) * (T / 2 ^ N)) *
            ((1 + η) / (8 * (a - T⁻¹)) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
              + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 Bh (2 * z)) + E) :=
          hgs m (2 ^ N) hm hM3 Bh hBh hh haT' hμ hη H hH E hE' hI1 hI2h (F.image S)
      _ = _ := by rw [hMh, hInt_eq]
  -- the covariance limit
  have hpsdP : PSDOn F (fun f g : DyPath m T =>
      pathCov m (fun x => B (‖x‖ ^ 2)) T (f : ℝ → Rd m) g) :=
    pathCov_psdOn_of_continuousOn m hB hT.le _ (fun f : DyPath m T => (f : ℝ → Rd m))
      (fun f _ => (continuous_of_mem hT.le f.2).continuousOn)
  have hlim := HigherDimLFPP.tendsto_gEM F (l := atTop)
    (Cl := fun (N : ℕ) (f g : DyPath m T) => perCov m (2 ^ N) (T / 2 ^ N) Bh
      (fun j => (f : ℝ → Rd m) (((j : ℕ) : ℝ) * T / 2 ^ N))
      (fun j => (g : ℝ → Rd m) (((j : ℕ) : ℝ) * T / 2 ^ N)))
    (bl := fun _ f => -kinetic m a T (f : ℝ → Rd m))
    (Eventually.of_forall fun N => HigherDimLFPP.psdOn_comp
      (fun (f : DyPath m T) (j : Fin (2 ^ N)) => (f : ℝ → Rd m) (((j : ℕ) : ℝ) * T / 2 ^ N))
      (P_U2_perCov_psd m (2 ^ N) hm (by positivity) Bh hBh _))
    hpsdP
    (fun f _ g _ => tendsto_perCov_sample hm hB.continuous hT (continuous_of_mem hT.le f.2)
      (continuous_of_mem hT.le g.2))
    (fun f _ => tendsto_const_nhds)
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨max 2 (F.sup lev), hbound⟩)

/-! ## The sup form: `T → ∞` along `2^k T`, then `η ↓ 0` (`SD:prop2.1#sup-form`) -/

/-- **Every horizon, every finite family** (`SD:prop2.1#sup-form`): superadditivity reduces a horizon `T₀`
to the horizons `2^k T₀ → ∞`, where `gEM_pathCov_le_of` applies with `E = C_η (1 + log T)/T`; then `η ↓ 0`. -/
theorem gEM_le_mul_of (hgs : GroundStateHyp) (het : ETHyp) {m : ℕ} (hm : 1 ≤ m) {B : ℝ → ℝ}
    (hB : IsCompactMixture B) {a : ℝ} (ha : 0 < a) {H : ℝ → ℝ} (hH : IsTrialH H)
    (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (m * (2 * z))) (Set.Ioi 0))
    {T0 : ℝ} (hT0 : 0 < T0) (F : Finset (DyPath m T0)) :
    gaussianExpectedMax F (fun f g => pathCov m (fun x => B (‖x‖ ^ 2)) T0 (f : ℝ → Rd m) g)
        (fun f => -kinetic m a T0 (f : ℝ → Rd m))
      ≤ T0 * (m * ((8 * a)⁻¹ * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z)))))) := by
  set I1 := ∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2 with hI1def
  set I2 := ∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z))) with hI2def
  have step : ∀ η : ℝ, 0 < η →
      gaussianExpectedMax F (fun f g => pathCov m (fun x => B (‖x‖ ^ 2)) T0 (f : ℝ → Rd m) g)
        (fun f => -kinetic m a T0 (f : ℝ → Rd m)) ≤ m * T0 * ((1 + η) / (8 * a) * I1 + 2 * I2) := by
    intro η hη
    obtain ⟨Cη, hCη⟩ := het H hH hη
    have hTk : Tendsto (fun k : ℕ => (2 : ℝ) ^ k * T0) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const hT0
    have hinv : Tendsto (fun k : ℕ => ((2 : ℝ) ^ k * T0)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hTk
    have hlog : Tendsto (fun k : ℕ => (1 + Real.log ((2 : ℝ) ^ k * T0)) / ((2 : ℝ) ^ k * T0)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
        have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
        simpa using this
      have h2 : Tendsto (fun x : ℝ => (1 + Real.log x) / x) atTop (𝓝 0) := by
        have := tendsto_inv_atTop_zero.add h1
        rw [add_zero] at this
        exact this.congr fun x => by rw [add_div, one_div]
      exact h2.comp hTk
    have hA : Tendsto (fun k : ℕ => (1 + η) / (8 * (a - ((2 : ℝ) ^ k * T0)⁻¹))) atTop
        (𝓝 ((1 + η) / (8 * a))) := by
      have h1 := (tendsto_const_nhds (x := a)).sub hinv
      rw [sub_zero] at h1
      exact tendsto_const_nhds.div (tendsto_const_nhds.mul h1) (mul_pos (by norm_num) ha).ne'
    have hg : Tendsto (fun k : ℕ => m * T0 * ((1 + η) / (8 * (a - ((2 : ℝ) ^ k * T0)⁻¹)) * I1 + 2 * I2
        + Cη * ((1 + Real.log ((2 : ℝ) ^ k * T0)) / ((2 : ℝ) ^ k * T0)))) atTop
        (𝓝 (m * T0 * ((1 + η) / (8 * a) * I1 + 2 * I2 + Cη * 0))) :=
      tendsto_const_nhds.mul (((hA.mul_const I1).add_const (2 * I2)).add (hlog.const_mul Cη))
    rw [mul_zero, add_zero] at hg
    refine ge_of_tendsto hg ?_
    filter_upwards [hTk.eventually_ge_atTop (max 1 (2 / a))] with k hk
    have hT1 : 1 ≤ (2 : ℝ) ^ k * T0 := le_trans (le_max_left _ _) hk
    have hT2 : 2 / a ≤ (2 : ℝ) ^ k * T0 := le_trans (le_max_right _ _) hk
    have hTpos : 0 < (2 : ℝ) ^ k * T0 := by linarith
    have haT : ((2 : ℝ) ^ k * T0)⁻¹ < a := by
      rw [inv_lt_comm₀ hTpos ha]
      calc a⁻¹ < 2 / a := by
            rw [div_eq_mul_inv]
            linarith [inv_pos.2 ha]
        _ ≤ _ := hT2
    obtain ⟨F', hF'⟩ := gEM_cat_eq hB hT0 a k F
    have hbd := gEM_pathCov_le_of hgs hm hB hH hI1 hI2 hTpos haT hη
      (E := Cη * (1 + Real.log ((2 : ℝ) ^ k * T0)) / ((2 : ℝ) ^ k * T0)) (hCη _ hT1) F'
    rw [hF', ← hI1def, ← hI2def] at hbd
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    refine le_of_mul_le_mul_left (hbd.trans (le_of_eq ?_)) h2k
    ring
  have hcont : Tendsto (fun η : ℝ => m * T0 * ((1 + η) / (8 * a) * I1 + 2 * I2)) (𝓝[>] 0)
      (𝓝 (m * T0 * ((1 + 0) / (8 * a) * I1 + 2 * I2))) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    exact (by fun_prop : Continuous fun η : ℝ => m * T0 * ((1 + η) / (8 * a) * I1 + 2 * I2)).tendsto 0
  refine (ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun η hη => step η hη)).trans
    (le_of_eq ?_)
  ring

end U10

/-- **U10 = SD Proposition 2.1 for `m` transverse coordinates** (early start: U9's headlines
`P_U9_periodic_ground_state` and `P_U9_ET_le` as hypotheses, verbatim from the probe).
`K_a^{(m)}(B(|·|²)) ≤ m ((8a)⁻¹ ∫₀^∞ H⁻² + 2 ∫₀^∞ H(z) · m B''(2mz) dz)`, i.e. `m` times the trial expression of
SD (2.1) for `B̂(s) = m⁻¹ B(ms)` (`B̂''(s) = m B''(ms)`). -/
theorem P_U10_prop21_of
    (hU9gs : ∀ (m M : ℕ) (hm : 1 ≤ m) (hM : 3 ≤ M) (B : ℝ → ℝ) (hB : IsCompactMixture B)
      {h a μ η : ℝ} (hh : 0 < h) (ha : 0 < a) (hμ : 0 < μ) (hη : 0 < η) (H : ℝ → ℝ) (hH : IsTrialH H)
      (E : ℝ)
      (hE : ∀ q : ℝ, 0 ≤ q → -μ * q / 2 + (1 + η⁻¹) / (2 * (M * h)) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ E)
      (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
      (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (2 * z)) (Set.Ioi 0))
      (F : Finset (Fin M → Rd m)),
      gaussianExpectedMax F (perCov m M h B) (perDrift m M h a μ)
        ≤ m * (M * h) * ((1 + η) / (8 * a) * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
            + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * iteratedDeriv 2 B (2 * z)) + E))
    (hU9et : ∀ (H : ℝ → ℝ) (hH : IsTrialH H) {η : ℝ} (hη : 0 < η),
      ∃ C : ℝ, ∀ T : ℝ, 1 ≤ T → ∀ q : ℝ, 0 ≤ q →
        -(T⁻¹) ^ 3 * q / 2 + (1 + η⁻¹) / (2 * T) * ∫ z in (0 : ℝ)..q, (H z)⁻¹ ≤ C * (1 + Real.log T) / T)
    (m : ℕ) (hm : 1 ≤ m) (B : ℝ → ℝ) (hB : IsCompactMixture B) {a : ℝ} (ha : 0 < a)
    (H : ℝ → ℝ) (hH : IsTrialH H)
    (hI1 : IntegrableOn (fun z => ((H z)⁻¹) ^ 2) (Set.Ioi 0))
    (hI2 : IntegrableOn (fun z => H z * iteratedDeriv 2 B (m * (2 * z))) (Set.Ioi 0)) :
    meanMaxAction m a (fun x => B (‖x‖ ^ 2))
      ≤ ((m * ((8 * a)⁻¹ * (∫ z in Set.Ioi (0 : ℝ), ((H z)⁻¹) ^ 2)
          + 2 * (∫ z in Set.Ioi (0 : ℝ), H z * (m * iteratedDeriv 2 B (m * (2 * z))))) : ℝ) : EReal) := by
  refine iSup₂_le fun T hT => ?_
  rw [EReal.div_le_iff_le_mul (EReal.coe_pos.2 hT) (EReal.coe_ne_top T)]
  refine iSup_le fun F => ?_
  rw [← EReal.coe_mul, EReal.coe_le_coe_iff]
  exact U10.gEM_le_mul_of hU9gs hU9et hm hB ha hH hI1 hI2 hT F

end LFPPSmallDisorder
