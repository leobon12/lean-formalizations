import PositiveQMetric.S09.T092iiCharge

/-!
# T09-2ii (4): Lemma 9.1's level tail for one core (SV-09.3 + SV-09.5, deterministic)

`t092ii_level_tail_det`: for a field `φ` (density `e^{ξφ}`) and fields `H_k`, if the depth-`k` shell
charges `C 2^{-(ξQ+δ)k} e^{ξH_k(x)}` hold for every `M ≤ k ≤ N` about every point of `Kc`, and
`H_k ≤ z` on a set `B` for `k < M`, then every connected polygonal core `A ⊆ Kc ∩ B` whose
coordinate-`i` projection covers the window `J = Ioo (c₀-r) (c₀+r)` and whose mass is at most `L`
carries a section `s` of `J` (along one path in `A`) with
`|{t ∈ J : v < max_{j ≤ N} (H_j(s t) - αj log 2)^+}| ≤ |J| min(1, A e^{-cv})`, where
`A = crossingBarrierAmplitude C0 c (L/C) z = (1 + C0 L/C) e^{cz}` and `C0` depends only on
`a₂, r, γ = 1 + ξα - ξQ - δ`.

This is the paper's argument (Lemma 9.1, text lines 1779–1806) with the network replaced by a single
path through the core: the shell charging of the path bounds every level set at every depth from the first
good depth on (`t092ii_level_fraction`), the early depths are bounded by `z`, and SV-09.5
(`crossing_barrier_tail_of_sum_bound`) sums them.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Topology
open HigherDimLFPP.DGZ (cbox obox)
open scoped ENNReal

namespace PositiveQMetric

theorem t092ii_rscale_le_one (m : ℕ) : rscale m ≤ 1 := by
  unfold rscale
  exact pow_le_one₀ (by norm_num) (by norm_num)

theorem t092ii_exp_eq_shellCoareaWeight (γ : ℝ) (j : ℕ) :
    Real.exp (-γ * j * Real.log 2) = shellCoareaWeight 0 γ j := by
  unfold shellCoareaWeight
  rw [pow_zero, one_mul, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
  congr 1
  ring

/-- **Lemma 9.1's level tail for one core** (deterministic). -/
theorem t092ii_level_tail_det {d : ℕ} {xi alpha Qa delta a₁ a₂ r c : ℝ}
    (hxi : 0 < xi) (hα : 0 ≤ alpha) (hγ : 0 < 1 + xi * alpha - xi * Qa - delta)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 < a₂) (hr : a₂ < r) (hc : 0 < c) (hcξ : c ≤ xi) :
    ∃ C0 : ℝ, 1 ≤ C0 ∧ ∀ (φ : C(Space d, ℝ)) (Hk : ℕ → Space d → ℝ) (Kc B : Set (Space d))
      (N M : ℕ) (z Cn Lm : ℝ) (A : PolygonalTrace (Space d)) (i : Fin d) (c₀ : ℝ),
      0 ≤ z → 0 < Cn → 0 ≤ Lm →
      (∀ k, M ≤ k → k ≤ N → ShellChargeBound (weightedDistanceIn xi φ univ) Kc a₁ a₂ k
        (fun x => Cn * Real.exp (-(xi * Qa + delta) * k * Real.log 2) * Real.exp (xi * Hk k x))) →
      (∀ k, k < M → ∀ x ∈ B, Hk k x ≤ z) →
      IsPreconnected A.trace → A.trace ⊆ Kc → A.trace ⊆ B →
      A.mass (fun x => ENNReal.ofReal (Real.exp (xi * φ x))) ≤ ENNReal.ofReal Lm →
      Ioo (c₀ - r) (c₀ + r) ⊆ (fun x : Space d => x i) '' A.trace →
      ∃ s : ℝ → Space d, (∀ t ∈ Ioo (c₀ - r) (c₀ + r), s t ∈ A.trace ∧ s t i = t) ∧
        ∀ v : ℝ, 0 ≤ v →
          volume.real {t | t ∈ Ioo (c₀ - r) (c₀ + r) ∧
              v < finiteBarrier N (fun j t => Hk j (s t) - alpha * j * Real.log 2) t} ≤
            volume.real (Ioo (c₀ - r) (c₀ + r)) *
              min 1 (crossingBarrierAmplitude C0 c (Lm / Cn) z * Real.exp (-c * v)) := by
  set γ : ℝ := 1 + xi * alpha - xi * Qa - delta with hγdef
  obtain ⟨Cw, hCw, hsum⟩ := shellCoareaWeight_sum_bound 0 hγ
  have hr0 : 0 < r := ha₂.trans hr
  set Nc : ℝ := ((⌈2 * a₂⌉₊ + 2 : ℕ) : ℝ) with hNc
  have hNc0 : 0 ≤ Nc := Nat.cast_nonneg _
  set κ : ℝ := Nc / (2 * r) with hκ
  have hκ0 : 0 ≤ κ := div_nonneg hNc0 (by linarith)
  refine ⟨1 + κ * Cw, by nlinarith [mul_nonneg hκ0 (le_trans zero_le_one hCw)], ?_⟩
  intro φ Hk Kc B N M z Cn Lm A i c₀ hz hCn hLm hshell hearly hpre hAK hAB hmass hcov
  obtain ⟨P, s, hPc, hPA, hlen, hfar, hs⟩ := t092ii_core_path A hpre xi φ i hr0 hcov
  set J : Set ℝ := Ioo (c₀ - r) (c₀ + r) with hJ
  have hJfin : volume J < ⊤ := measure_Ioo_lt_top
  have hJreal : volume.real J = 2 * r := by
    rw [hJ, Real.volume_real_Ioo_of_le (by linarith)]
    ring
  have hJpos : 0 < volume.real J := by rw [hJreal]; linarith
  have hsJ : ∀ t ∈ J, s t ∈ A.trace ∧ s t i = t := by
    intro t ht
    obtain ⟨⟨τ, hτ, hτt⟩, hti⟩ := hs t (Ioo_subset_Icc_self ht)
    exact ⟨hτt ▸ hPA hτ, hti⟩
  refine ⟨s, hsJ, ?_⟩
  set L := HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi φ univ) P 0 1 with hL
  have hLle : L ≤ ENNReal.ofReal Lm := hlen.trans hmass
  have hfin : L ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hLle
  have hLr : L.toReal ≤ Lm := ENNReal.toReal_le_of_le_ofReal hLm hLle
  set w : ℕ → ℝ := fun j => κ * shellCoareaWeight 0 γ j with hw
  have hw0 : ∀ j, 0 ≤ w j := by
    intro j
    simp only [hw, shellCoareaWeight]
    positivity
  have hwsum : ∑ j ∈ Finset.range (N + 1), w j ≤ 1 + κ * Cw := by
    simp only [hw]
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (hsum N) hκ0
    linarith
  have htail := crossing_barrier_tail_of_sum_bound (Path := Unit) hJfin hJpos
    (f := fun _ j t => Hk j (s t) - alpha * j * Real.log 2) (r := fun _ => Lm / Cn) (w := w)
    (M := M) (N := N) (C0 := 1 + κ * Cw) (c := c) (ξ := xi) (z := z)
    (by nlinarith [mul_nonneg hκ0 (le_trans zero_le_one hCw)]) hc hcξ hz
    (fun _ => div_nonneg hLm hCn.le) hw0 hwsum
    (by
      intro _ j hj t ht
      have h1 := hearly j hj (s t) (hAB (hsJ t ht).1)
      have h2 : 0 ≤ alpha * j * Real.log 2 := by
        have := Real.log_pos one_lt_two
        positivity
      linarith)
    (by
      intro _ j hMj hjN v hv
      have hbuf : a₂ * rscale j < r :=
        lt_of_le_of_lt (mul_le_of_le_one_right ha₂.le (t092ii_rscale_le_one j)) hr
      have hfrac := t092ii_level_fraction (weightedDistanceIn xi φ univ) Kc hPc
        (fun τ hτ => hAK (hPA hτ)) hfin i (t₀ := c₀ - r) (t₁ := c₀ + r) (by linarith) hfar s hs
        ha₁ ha₂ hbuf (Hk j) (alpha := alpha) (v := v) hxi.le hCn (hshell j hMj hjN)
      have hsub : {t | t ∈ J ∧ v < Hk j (s t) - alpha * j * Real.log 2} ⊆
          {t ∈ Icc (c₀ - r) (c₀ + r) | v < Hk j (s t) - alpha * j * Real.log 2} :=
        fun t ht => ⟨Ioo_subset_Icc_self ht.1, ht.2⟩
      have hfinI : volume {t ∈ Icc (c₀ - r) (c₀ + r) |
          v < Hk j (s t) - alpha * j * Real.log 2} ≠ ⊤ :=
        ((measure_mono (fun t ht => ht.1)).trans_lt measure_Icc_lt_top).ne
      refine (measureReal_mono hsub hfinI).trans (hfrac.trans ?_)
      rw [← hγdef, t092ii_exp_eq_shellCoareaWeight, hJreal]
      have hsw : 0 ≤ shellCoareaWeight 0 γ j := by unfold shellCoareaWeight; positivity
      have he : 0 ≤ Real.exp (-xi * v) := (Real.exp_pos _).le
      have hLC : L.toReal / Cn ≤ Lm / Cn := div_le_div_of_nonneg_right hLr hCn.le
      calc Nc * (L.toReal / Cn) * shellCoareaWeight 0 γ j * Real.exp (-xi * v)
          ≤ Nc * (Lm / Cn) * shellCoareaWeight 0 γ j * Real.exp (-xi * v) := by
            gcongr
        _ = 2 * r * (Lm / Cn) * w j * Real.exp (-xi * v) := by
            simp only [hw, hκ]
            field_simp)
  intro v hv
  have h := htail () v hv
  rw [div_le_iff₀ hJpos] at h
  simpa only [mul_comm] using h

end PositiveQMetric

#print axioms PositiveQMetric.t092ii_level_tail_det
