import PositiveQMetric.S10.B2_LocalMenu
import PositiveQMetric.S05.B_CellOscillation

/-!
# SV-10.4's localized arms: first exits, slab arms on a subpath, barrier shift

Packet PR-SV-10-B2, round 2. Deterministic and probabilistic helpers for the cheap arms of
SV-10.4 at the localized geometry:

* `s10b2_first_exit`: a path from `obox c r` leaving it has a first exit time `t₀`, with the
  path in `cbox c r` up to `t₀` and some coordinate at distance exactly `r` at `t₀`;
* `s10b2_slab_arm`: §6's `s06_slab_arm` on an arbitrary parameter interval `[s,t]` (the good event
  of Lemma 5.4 already applies to every subinterval);
* `s10b2_barrier_le_shift`: the barrier (5.9) at depth `m` is at most the barrier at depth
  `m + k` plus the first `k+1` terms, `|H_{m+j}(x) - H_m(z)|`, `j ≤ k`;
* `s10b2_eventually_count_gauss`: `C 2^{dm} · 2e^{-(cm-A)²/(2σ²)} → 0`.
-/

set_option autoImplicit false

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (cbox obox latPt)
open scoped ENNReal NNReal

namespace PositiveQMetric

variable {d : ℕ}

/-! ### First exit -/

/-- **First exit from an open cube.** -/
theorem s10b2_first_exit {γ : ℝ → Space d} (hγ : ContinuousOn γ (Icc 0 1)) {c : Space d}
    {r : ℝ} (h0 : γ 0 ∈ obox c r) (h1 : γ 1 ∉ obox c r) :
    ∃ t₀ ∈ Icc (0 : ℝ) 1, (∀ τ ∈ Icc 0 t₀, γ τ ∈ cbox c r) ∧ ∃ k, |γ t₀ k - c k| = r := by
  set S := Icc (0 : ℝ) 1 ∩ γ ⁻¹' (obox c r)ᶜ with hS
  have hSc : IsClosed S :=
    hγ.preimage_isClosed_of_isClosed isClosed_Icc (HigherDimLFPP.DGZ.isOpen_obox c r).isClosed_compl
  have h1S : (1 : ℝ) ∈ S := ⟨right_mem_Icc.mpr zero_le_one, h1⟩
  have hne : S.Nonempty := ⟨1, h1S⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1.1⟩
  set t₀ := sInf S with ht₀
  have ht₀S : t₀ ∈ S := hSc.csInf_mem hne hbdd
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ht₀S.1
  have hbefore : ∀ τ ∈ Ico (0 : ℝ) t₀, γ τ ∈ obox c r := by
    intro τ hτ
    by_contra hno
    have : τ ∈ S := ⟨⟨hτ.1, hτ.2.le.trans ht₀I.2⟩, hno⟩
    have := csInf_le hbdd this
    linarith [hτ.2]
  have ht₀pos : 0 < t₀ := by
    rcases eq_or_lt_of_le ht₀I.1 with h | h
    · exfalso
      have := ht₀S.2
      rw [← h] at this
      exact this h0
    · exact h
  have hobox_sub : obox c r ⊆ cbox c r := HigherDimLFPP.DGZ.obox_subset_cbox c r
  have hcl : γ t₀ ∈ cbox c r := by
    have hcw : ContinuousWithinAt γ (Ico 0 t₀) t₀ :=
      (hγ t₀ ht₀I).mono (fun τ hτ => ⟨hτ.1, hτ.2.le.trans ht₀I.2⟩)
    have hmem : t₀ ∈ closure (Ico (0 : ℝ) t₀) := by
      rw [closure_Ico ht₀pos.ne]; exact right_mem_Icc.mpr ht₀pos.le
    have h2 := hcw.mem_closure_image hmem
    have h3 : γ '' Ico 0 t₀ ⊆ cbox c r := fun y ⟨τ, hτ, hy⟩ => hy ▸ hobox_sub (hbefore τ hτ)
    exact (closure_minimal h3 (HigherDimLQGMetric.DGZ.isCompact_cbox c r).isClosed) h2
  refine ⟨t₀, ht₀I, fun τ hτ => ?_, ?_⟩
  · rcases eq_or_lt_of_le hτ.2 with h | h
    · rw [h]; exact hcl
    · exact hobox_sub (hbefore τ ⟨hτ.1, h⟩)
  · have hnot : γ t₀ ∉ obox c r := ht₀S.2
    simp only [HigherDimLFPP.DGZ.obox, Set.mem_ofPred_eq, not_forall, not_lt] at hnot
    obtain ⟨k, hk⟩ := hnot
    exact ⟨k, le_antisymm (hcl k) hk⟩

/-! ### Slab arms on a subinterval -/

/-- **§6's `s06_slab_arm` on any parameter interval** (no subpath selection): on the good
event of Lemma 5.4, a path on `[s,t]` in `cbox 0 2` crossing the slab `{x_j ∈ [a,b]}` with cost
at most `L C_n` has a full arm `Pp([u,v])`, `s ≤ u < v ≤ t`, near a mesh center, with a buffered
grid interval and small averaged barriers. -/
theorem s10b2_slab_arm {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → C(Space d, ℝ)} {H : ℕ → Space d → Ω → ℝ} {xi Qa p₀ : ℝ} {R : ℕ}
    {j : Fin d} {a b alpha L eps : ℝ} {σ : ℕ → ℝ} {N : ℕ → ℕ} {zeta eta : ℝ} {m n : ℕ} {ω : Ω}
    (hgood : S05Lemma54Good P X H xi Qa p₀ R 2 j a b alpha L eps σ N zeta eta m n ω)
    {Pp : ℝ → Space d} {s t : ℝ} (hst : s ≤ t) (hPc : ContinuousOn Pp (Icc s t))
    (hPmap : MapsTo Pp (Icc s t) (cbox (0 : Space d) 2)) (h0 : Pp s j ≤ a) (h1 : b ≤ Pp t j)
    (hcost : HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp s t ≤
        ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
          (1 - xi * Qa - eta) n)) :
    ∃ z ∈ boxF (0 : Zd d) (N m), ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
      MapsTo Pp (Icc u v) (Metric.ball (latPt (σ m) z) (2 * rscale m)) ∧
      dist (Pp u) (latPt (σ m) z) ≤ rscale m / 4 ∧
      ∃ (j' : Fin d) (g : ℤ),
        latPt (σ m) z j' - 2 * rscale m ≤ (g : ℝ) * (rscale m / (100 * (d : ℝ))) ∧
        (g : ℝ) * (rscale m / (100 * (d : ℝ))) ≤ latPt (σ m) z j' + 2 * rscale m ∧
        (∀ y ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
            (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))), ∃ τ ∈ Icc u v, Pp τ j' = y) ∧
        ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
            ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
            (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
          (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
              (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
            sec τ ∈ Pp '' Icc u v ∧ sec τ j' = τ) →
          (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
              (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
              barrier alpha m n (fun k x => H k x ω) (latPt (σ m) z) (sec τ)) /
            (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
              (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m := by
  obtain ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, harm, -, hbar⟩ :=
    hgood Pp s t hst hPc hPmap h0 h1 hcost
  obtain ⟨hdist, hball, -, -, j', g, hg1, hg2, hcov, hw1, hw2⟩ := harm
  have hcomp := S.completed k hk
  have htk : S.time k ∈ Icc u v := S.time_mem k
  have htk1 : S.time (k + 1) ∈ Icc u v := S.time_mem (k + 1)
  refine ⟨z, hz, S.time k, S.time (k + 1), hsu.trans htk.1, hcomp.1, htk1.2.trans hvt, hball,
    hdist, j', g, hw1, hw2, hcov, ?_⟩
  exact hbar j' g hg1 hg2

/-! ### The barrier at two depths -/

/-- **Barrier shift.** If every one of the first `k+1` barrier increments at `x` and the coarse
increment at `z` are at most `O`, then `Z_{m,n,z}(x) ≤ Z_{m+k,n,z}(x) + O`. -/
theorem s10b2_barrier_le_shift {alpha : ℝ} (halpha : 0 ≤ alpha) {m k n : ℕ} (hmn : m + k ≤ n)
    (H : ℕ → Space d → ℝ) (z x : Space d) {O : ℝ} (hO0 : 0 ≤ O)
    (hO : ∀ j ≤ k, |H (m + j) x - H m z| ≤ O) (hOz : |H (m + k) z - H m z| ≤ O) :
    barrier alpha m n H z x ≤ barrier alpha (m + k) n H z x + O := by
  have hb0 : 0 ≤ barrier alpha (m + k) n H z x :=
    (le_max_left _ _).trans (barrier_term_le alpha (m + k) n H z x (j := 0) (by omega))
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  apply Finset.sup'_le
  intro j hj
  have hjn : j ≤ n - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  by_cases hjk : j ≤ k
  · have h1 := hO j hjk
    have h2 : H (m + j) x - H m z - alpha * j * Real.log 2 ≤ O := by
      have := le_abs_self (H (m + j) x - H m z)
      have : 0 ≤ alpha * j * Real.log 2 := by positivity
      linarith
    exact (max_le (by linarith) (by linarith))
  · push Not at hjk
    obtain ⟨j', rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
    have hterm := barrier_term_le alpha (m + k) n H z x (j := j') (by omega)
    have hidx : m + (k + j') = m + k + j' := by ring
    have hk0 : 0 ≤ alpha * k * Real.log 2 := by positivity
    have hOz' := le_abs_self (H (m + k) z - H m z)
    have hcast : alpha * ((k + j' : ℕ) : ℝ) * Real.log 2 =
        alpha * k * Real.log 2 + alpha * j' * Real.log 2 := by push_cast; ring
    rw [hidx, hcast]
    apply max_le
    · linarith
    · have := le_max_right 0 (H (m + k + j') x - H (m + k) z - alpha * j' * Real.log 2)
      linarith

/-! ### Exponential count against a Gaussian tail -/

/-- `C 2^{dm} · 2 e^{-(cm - A)²/(2σ²)}` is eventually below any `a > 0`, and `cm - A ≥ 0`. -/
theorem s10b2_eventually_count_gauss (d : ℕ) {C c A σ a : ℝ} (hC : 0 ≤ C) (hc : 0 < c)
    (hσ : 0 < σ) (ha : 0 < a) :
    ∀ᶠ m : ℕ in atTop, 0 ≤ c * m - A ∧
      C * (2 : ℝ) ^ (d * m) * (2 * Real.exp (-(c * m - A) ^ 2 / (2 * σ ^ 2))) ≤ a := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- `exp(-m) → 0`
  have htend : Tendsto (fun m : ℕ => 2 * C * Real.exp (-(m : ℝ))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 * C)
    simpa using this
  have hsmall := htend.eventually (ge_mem_nhds ha)
  obtain ⟨M₁, hM₁⟩ := exists_nat_ge (2 * |A| / c)
  obtain ⟨M₂, hM₂⟩ := exists_nat_ge (8 * σ ^ 2 * ((d : ℝ) * Real.log 2 + 1) / c ^ 2)
  filter_upwards [hsmall, eventually_ge_atTop M₁, eventually_ge_atTop M₂] with m hm hm1 hm2
  have hmR1 : 2 * |A| / c ≤ m := hM₁.trans (by exact_mod_cast hm1)
  have hmR2 : 8 * σ ^ 2 * ((d : ℝ) * Real.log 2 + 1) / c ^ 2 ≤ m :=
    hM₂.trans (by exact_mod_cast hm2)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hcm : 2 * |A| ≤ c * m := by
    rw [div_le_iff₀ hc] at hmR1; linarith
  have hA := le_abs_self A
  have hpos : 0 ≤ c * m - A := by linarith [abs_nonneg A]
  have hhalf : c * m / 2 ≤ c * m - A := by linarith
  refine ⟨hpos, ?_⟩
  have hsq : (c * m / 2) ^ 2 ≤ (c * m - A) ^ 2 := pow_le_pow_left₀ (by positivity) hhalf 2
  have hexp : (d : ℝ) * m * Real.log 2 - (c * m - A) ^ 2 / (2 * σ ^ 2) ≤ -(m : ℝ) := by
    have h1 : (c * m / 2) ^ 2 / (2 * σ ^ 2) ≤ (c * m - A) ^ 2 / (2 * σ ^ 2) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have h2 : ((d : ℝ) * Real.log 2 + 1) * m ≤ (c * m / 2) ^ 2 / (2 * σ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hmR2
      nlinarith
    nlinarith
  have h2pow : (2 : ℝ) ^ (d * m) = Real.exp ((d : ℝ) * m * Real.log 2) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]
    congr 1; push_cast; ring
  calc C * (2 : ℝ) ^ (d * m) * (2 * Real.exp (-(c * m - A) ^ 2 / (2 * σ ^ 2)))
      = 2 * C * Real.exp ((d : ℝ) * m * Real.log 2 - (c * m - A) ^ 2 / (2 * σ ^ 2)) := by
        rw [h2pow, Real.exp_sub, neg_div, Real.exp_neg]; field_simp
    _ ≤ 2 * C * Real.exp (-(m : ℝ)) := by gcongr
    _ ≤ a := hm

end PositiveQMetric

#print axioms PositiveQMetric.s10b2_first_exit
#print axioms PositiveQMetric.s10b2_slab_arm
#print axioms PositiveQMetric.s10b2_barrier_le_shift
#print axioms PositiveQMetric.s10b2_eventually_count_gauss
