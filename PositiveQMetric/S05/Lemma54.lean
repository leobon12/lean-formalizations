import PositiveQMetric.S05.ShortArms
import PositiveQMetric.S05.AveragedBarrierEvents

/-!
# Lemma 5.4 as stated in the source: cheap arms with small averaged barriers

SV-05.13 (the source Lemma 5.4, paper text lines 1301–1333), assembled from
SV-05.9 (`weighted_short_arms`, the existence of cheap arms on predetermined
meshes) and the averaged-barrier event of SV-05.13 (`averaged_barrier_cheap_arms`).
On one event of probability at least `1 - tolerance`: every crossing of the
fixed slab with `D_n`-cost at most `L C_n` has a full arm at a mesh center `z`
with the cost bound (5.7), and for **every** buffered grid interval `I` of that
arm (the SV-05.8 grid of spacing `r/(100d)`) and every measurable section `s`,
`|I|⁻¹ ∫_I Z_(m,n,z)(s(t)) dt ≤ εm`.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter Topology
open HigherDimLFPP HigherDimLFPP.Perc HigherDimLQGMetric.DGZ
open HigherDimLFPP.DGZ (latPt cbox obox)
open scoped ENNReal

namespace PositiveQMetric

theorem rscale_inv_pow (d m : ℕ) : ((rscale m)⁻¹) ^ d = (2 : ℝ) ^ (d * m) := by
  rw [rscale, inv_pow (2 : ℝ) m, inv_inv, ← pow_mul, mul_comm]

/-- **Lemma 5.4 (source form).** -/
theorem lemma54_cheap_arms_averaged_barrier {d : ℕ} (hd : 0 < d) {Ω : Type}
    [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {W : HigherDimLFPP.WN d → Ω → ℝ} (hW : IsWhiteNoise P W)
    -- the chosen cutoff model, defining `D_n` and `C_n`
    (X : ℕ → Ω → C(Space d, ℝ)) (hX : ∀ n, Measurable (X n))
    (G F : ℕ → ℕ → Ω → C(Space d, ℝ)) {B : ℝ}
    (hsplit : FineSplitInput P W X G F B) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + B)⌉₊ + 1) ^ d))
    {M : ℕ} (hM : 1 ≤ M) (hcoarse : CoarseInfimumTailInput P X G (obox (0 : Space d) M))
    {a₁ a₂ κ : ℝ} (ha₁ : 0 ≤ a₁) (hκ : 0 < κ) (hgap : a₁ + κ < a₂ - κ)
    (hA : cbox (0 : Space d) (a₂ - κ) ⊆ obox (0 : Space d) M)
    -- the sharp model of SV-05.9
    (Xsh : ℕ → Ω → C(Space d, ℝ)) (hXsh : ∀ n, Measurable (Xsh n))
    (Gsh Fsh : ℕ → ℕ → Ω → C(Space d, ℝ)) {Bsh : ℝ}
    (hsplitsh : FineSplitInput P W Xsh Gsh Fsh Bsh)
    (hsmallsh : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + Bsh)⌉₊ + 1) ^ d))
    {Msh : ℕ} (hMsh : 1 ≤ Msh)
    (hcoarsesh : CoarseInfimumTailInput P Xsh Gsh (obox (0 : Space d) Msh))
    {Qa : ℝ} (hrate : AnnularQuantileRateInput (lowCrossingQuantile P Xsh xi p₀ R) (1 - xi * Qa))
    (H : ℕ → Space d → Ω → ℝ) (hHX : ∀ m ω x, Xsh m ω x = H m x ω)
    (hHc : ∀ k ω, Continuous (fun x => H k x ω))
    {RW : ℝ} (hRW : 0 ≤ RW) {aT : ℝ} (Tsh : ℕ → Space d → Set (Space d))
    (hoscsh : CoarseShellOscillationInput P H Gsh (cbox (0 : Space d) RW) aT Tsh)
    (hTsh : ∀ k, ∀ x ∈ cbox (0 : Space d) RW, Metric.ball x (3 * rscale k) ⊆ Tsh k x)
    (i₀ : Fin d) {a b : ℝ} (hab : a < b)
    (hboxsh : cbox (0 : Space d) (RW + (b - a) / 2) ⊆ obox (0 : Space d) Msh)
    -- the shell oscillation for the chosen model, and the initial-scale cells
    (Tpoly : ℕ → Space d → Set (Space d))
    (hshellosc : CoarseShellOscillationInput P H G (cbox (0 : Space d) RW) a₂ Tpoly)
    {C0 : ℕ} (hcell : CellOscillationTailAllInput P H (cbox (0 : Space d) (RW + 1)) 2 C0)
    (hC0 : a₂ * rscale C0 < 1 / (100 * (d : ℝ)))
    {alpha L eps : ℝ} (halpha : 0 ≤ alpha) (hβ₀ : 0 < 1 + xi * alpha - xi * Qa)
    (hL : 0 < L) (heps : 0 < eps) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ℕ → ℝ, ∃ N : ℕ → ℕ,
      (∀ m, 0 < σ m ∧ ((boxF (0 : Zd d) (N m)).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m)) ∧
      ∃ delta : ℝ, 0 < delta ∧ ∃ zeta : ℝ, 0 < zeta ∧ ∃ eta0 : ℝ, 0 < eta0 ∧
      ∀ eta : ℝ, 0 < eta → eta ≤ eta0 → ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∀ n : ℕ, m ≤ n → ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
            MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) → Pp s i₀ ≤ a → b ≤ Pp t i₀ →
            HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp s t ≤
              ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
                (1 - xi * Qa - eta) n) →
            ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
              ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N m), SlabArmDataAt S (σ m) k z ∧
                  HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp
                      (S.time k) (S.time (k + 1)) ≤
                    ENNReal.ofReal (L * crossingEnvelope (lowCrossingQuantile P X xi p₀ R)
                        (1 - xi * Qa - eta) n *
                      Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m (latPt (σ m) z) ω) *
                      Real.exp (zeta * m)) ∧
                  ∀ (j : Fin d) (g : ℤ),
                    min (Pp (S.time k) j) (Pp (S.time (k + 1)) j) + rscale m / (100 * (d : ℝ)) ≤
                        (g : ℝ) * (rscale m / (100 * (d : ℝ))) →
                    ((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) ≤
                        max (Pp (S.time k) j) (Pp (S.time (k + 1)) j) - rscale m / (100 * (d : ℝ)) →
                    ∀ sec : ℝ → Space d, AEMeasurable sec (volume.restrict (Icc
                        ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))))) →
                      (∀ τ ∈ Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                        sec τ ∈ Pp '' Icc (S.time k) (S.time (k + 1)) ∧ sec τ j = τ) →
                      (∫ τ in Icc ((g : ℝ) * (rscale m / (100 * (d : ℝ))))
                          (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ)))),
                          barrier alpha m n (fun k x => H k x ω) (latPt (σ m) z) (sec τ)) /
                        (((g : ℝ) + 1) * (rscale m / (100 * (d : ℝ))) -
                          (g : ℝ) * (rscale m / (100 * (d : ℝ)))) ≤ eps * m := by
  classical
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  -- SV-05.9: the predetermined meshes
  obtain ⟨Cmesh, hCmesh, σ, N, hmeshp, h9⟩ := weighted_short_arms hd P hW Xsh hXsh Gsh Fsh
    hsplitsh hbridge hxi hR hp₀ hp₁ htheta hcount hsmallsh hMsh hcoarsesh hrate H hHX hRW Tsh
    hoscsh hTsh i₀ hab hboxsh
  -- the target mesh of SV-05.12: centers near the working cube
  set mesh : ℕ → Finset (Space d) := fun m =>
    ((boxF (0 : Zd d) (N m)).image (latPt (σ m))).filter (· ∈ cbox (0 : Space d) (RW + 1))
    with hmeshdef
  have hmeshK : ∀ m, ∀ z ∈ mesh m, z ∈ cbox (0 : Space d) (RW + 1) := fun m z hz =>
    (Finset.mem_filter.mp hz).2
  have hmeshcard : ∀ m : ℕ, ((mesh m).card : ℝ) ≤ Cmesh * (2 : ℝ) ^ (d * m) := by
    intro m
    have h1 : (mesh m).card ≤ (boxF (0 : Zd d) (N m)).card :=
      (Finset.card_filter_le _ _).trans Finset.card_image_le
    exact (Nat.cast_le.mpr h1).trans ((hmeshp m).2.trans (le_of_eq (by rw [rscale_inv_pow])))
  have hcell' := cellOscillationTail_of_all hcell mesh hmeshK
  -- SV-05.13
  have hcI : (0 : ℝ) < 1 / (100 * (d : ℝ)) := by positivity
  obtain ⟨delta, hdelta, zeta, hzeta, eta0, heta0, h13⟩ := averaged_barrier_cheap_arms hd P hW X hX
    G F hsplit hbridge hxi hR hp₀ hp₁ htheta hcount hsmall hM hcoarse ha₁ hκ hgap hA H hHc
    (cbox (0 : Space d) RW) hRW subset_rfl Tpoly hshellosc hcell' hmeshcard hcI hC0
    halpha hβ₀ hL.le heps
  refine ⟨Cmesh, hCmesh, σ, N, fun m => ⟨(hmeshp m).1, (hmeshp m).2.trans
    (le_of_eq (by rw [rscale_inv_pow]))⟩, delta, hdelta, zeta, hzeta, eta0, heta0,
    fun eta heta heta1 pe hpe => ?_⟩
  obtain ⟨M13, hM13⟩ := h13 eta heta heta1 (pe / 2) (by positivity)
  obtain ⟨M9, hM9⟩ := h9 L hL zeta hzeta (pe / 2) (by positivity)
  refine ⟨max M13 M9, fun m hm n hmn => ?_⟩
  obtain ⟨E13, hE13m, hE13P, hE13⟩ := hM13 m (le_of_max_le_left hm) n hmn
  obtain ⟨E9, hE9m, hE9P, hE9⟩ := hM9 m (le_of_max_le_right hm)
  refine ⟨E13 ∩ E9, hE13m.inter hE9m, ?_, ?_⟩
  · have hc : (E13 ∩ E9)ᶜ = E13ᶜ ∪ E9ᶜ := compl_inter _ _
    have hle : P.real (E13 ∩ E9)ᶜ ≤ P.real E13ᶜ + P.real E9ᶜ := hc ▸ measureReal_union_le _ _
    rw [probReal_compl_eq_one_sub (hE13m.inter hE9m), probReal_compl_eq_one_sub hE13m,
      probReal_compl_eq_one_sub hE9m] at hle
    linarith
  · rintro ω ⟨hω13, hω9⟩ Pp s t hst hPp hbox hstart hstop hcost
    set Cn := crossingEnvelope (lowCrossingQuantile P X xi p₀ R) (1 - xi * Qa - eta) n
    have hCn : 0 < Cn := crossingEnvelope_pos
      (fun n => lowCrossingQuantile_pos hd P X hX xi hp₀ hp₁ hR n) _ n
    obtain ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, hdata, hlen⟩ :=
      hE9 ω hω9 (weightedDistanceIn xi (X n ω) univ) Cn hCn.le Pp s t hst hPp hbox hstart
        hstop hcost
    refine ⟨u, v, hsu, huv, hvt, S, k, hk, z, hz, hdata, hlen, ?_⟩
    intro j g hg₁ hg₂ sec hsecm hsec
    set h := rscale m / (100 * (d : ℝ)) with hh
    have hhpos : 0 < h := div_pos (rscale_pos m) (by positivity)
    set ta := S.time k
    set tb := S.time (k + 1)
    have hab' : ta ≤ tb := (S.completed k hk).1.le
    have hsub : Icc ta tb ⊆ Icc s t :=
      Icc_subset_Icc (hsu.trans (S.time_mem k).1) ((S.time_mem (k + 1)).2.trans hvt)
    have hzK : latPt (σ m) z ∈ mesh m := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hz, fun l => ?_⟩
      have hd1 := hdata.1
      have hc := HigherDimLFPP.DGZ.abs_apply_le_norm (Pp ta - latPt (σ m) z) l
      rw [PiLp.sub_apply, ← dist_eq_norm] at hc
      have hPa := hbox (hsub ⟨le_rfl, hab'⟩) l
      have hr1 : rscale m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [PiLp.zero_apply, sub_zero] at hPa ⊢
      have := abs_sub_abs_le_abs_sub (latPt (σ m) z l) (Pp ta l)
      rw [abs_sub_comm] at hc
      linarith
    have hfinite : HigherDimLQGMetric.curveLengthWith (weightedDistanceIn xi (X n ω) univ) Pp
        ta tb ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen
    have hcheap := ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg (mul_nonneg (mul_nonneg hL.le hCn.le) (Real.exp_pos _).le) (Real.exp_pos _).le) hlen
    -- the two coordinate buffers from the grid interval
    have hbuf₁ : ∃ τ ∈ Icc ta tb, Pp τ j ≤ (g : ℝ) * h - 1 / (100 * (d : ℝ)) * rscale m := by
      have e : 1 / (100 * (d : ℝ)) * rscale m = h := by rw [hh]; ring
      rw [e]
      rcases le_total (Pp ta j) (Pp tb j) with hle | hle
      · exact ⟨ta, ⟨le_rfl, hab'⟩, by rw [min_eq_left hle] at hg₁; linarith⟩
      · exact ⟨tb, ⟨hab', le_rfl⟩, by rw [min_eq_right hle] at hg₁; linarith⟩
    have hbuf₂ : ∃ τ ∈ Icc ta tb, ((g : ℝ) + 1) * h + 1 / (100 * (d : ℝ)) * rscale m ≤ Pp τ j := by
      have e : 1 / (100 * (d : ℝ)) * rscale m = h := by rw [hh]; ring
      rw [e]
      rcases le_total (Pp ta j) (Pp tb j) with hle | hle
      · exact ⟨tb, ⟨hab', le_rfl⟩, by rw [max_eq_right hle] at hg₂; linarith⟩
      · exact ⟨ta, ⟨le_rfl, hab'⟩, by rw [max_eq_left hle] at hg₂; linarith⟩
    exact hE13 ω hω13 (latPt (σ m) z) hzK Pp ta tb (hPp.mono hsub) (hbox.mono_left hsub)
      (by
        have hmaps := hdata.2.1
        intro τ hτ
        have := hmaps hτ
        simpa [Metric.mem_ball] using this)
      hfinite hcheap j ((g : ℝ) * h) (((g : ℝ) + 1) * h)
      (le_of_eq (by rw [hh]; ring)) hbuf₁ hbuf₂ sec hsecm hsec

end PositiveQMetric

#print axioms PositiveQMetric.lemma54_cheap_arms_averaged_barrier

namespace PositiveQMetric

/-- **Lemma 5.3 for a finite family of slabs** (the source uses two separated
slabs): the per-slab events of `weighted_short_arms` are intersected; each slab
has its own predetermined mesh. -/
theorem weighted_short_arms_slabs {d : ℕ} (hd : 0 < d) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {W : HigherDimLFPP.WN d → Ω → ℝ}
    (hW : IsWhiteNoise P W) (Xsh : ℕ → Ω → C(Space d, ℝ)) (hXsh : ∀ n, Measurable (Xsh n))
    (Gsh Fsh : ℕ → ℕ → Ω → C(Space d, ℝ)) {Bsh : ℝ}
    (hsplit : FineSplitInput P W Xsh Gsh Fsh Bsh) (hbridge : FiniteCutoffDistanceInput d)
    {xi : ℝ} (hxi : 0 < xi) {R : ℕ} (hR : 0 < R) {p₀ : ℝ} (hp₀ : 0 < p₀) (hp₁ : p₀ < 1)
    {theta : ℝ≥0∞} (htheta : theta ≤ 1) (hcount : (3 : ℝ≥0∞) ^ d * theta ≤ 2⁻¹)
    (hsmall : ENNReal.ofReal p₀ ≤ theta ^ ((⌈2 * (2 * (R : ℝ) + Bsh)⌉₊ + 1) ^ d))
    {Msh : ℕ} (hMsh : 1 ≤ Msh) (hcoarse : CoarseInfimumTailInput P Xsh Gsh (obox (0 : Space d) Msh))
    {Qa : ℝ} (hrate : AnnularQuantileRateInput (lowCrossingQuantile P Xsh xi p₀ R) (1 - xi * Qa))
    (H : ℕ → Space d → Ω → ℝ) (hHX : ∀ m ω x, Xsh m ω x = H m x ω)
    {RW : ℝ} (hRW : 0 ≤ RW) {aT : ℝ} (Tpoly : ℕ → Space d → Set (Space d))
    (hosc : CoarseShellOscillationInput P H Gsh (cbox (0 : Space d) RW) aT Tpoly)
    (hT : ∀ k, ∀ x ∈ cbox (0 : Space d) RW, Metric.ball x (3 * rscale k) ⊆ Tpoly k x)
    {ι : Type} [Fintype ι] (coord : ι → Fin d) (lo hi : ι → ℝ) (hlohi : ∀ l, lo l < hi l)
    (hbox : ∀ l, cbox (0 : Space d) (RW + (hi l - lo l) / 2) ⊆ obox (0 : Space d) Msh) :
    ∃ Cmesh : ℝ, 0 < Cmesh ∧ ∃ σ : ι → ℕ → ℝ, ∃ N : ι → ℕ → ℕ,
      (∀ l m, 0 < σ l m ∧ ((boxF (0 : Zd d) (N l m)).card : ℝ) ≤ Cmesh * ((rscale m)⁻¹) ^ d) ∧
      ∀ L : ℝ, 0 < L → ∀ zeta : ℝ, 0 < zeta →
      ∀ pe : ℝ, 0 < pe → ∃ Mm : ℕ, ∀ m : ℕ, Mm ≤ m →
        ∃ E : Set Ω, MeasurableSet E ∧ 1 - pe ≤ P.real E ∧
          ∀ ω ∈ E, ∀ (D : Space d → Space d → ℝ≥0∞) (Cn : ℝ), 0 ≤ Cn →
            ∀ (Pp : ℝ → Space d) (s t : ℝ), s ≤ t → ContinuousOn Pp (Icc s t) →
              MapsTo Pp (Icc s t) (cbox (0 : Space d) RW) →
              HigherDimLQGMetric.curveLengthWith D Pp s t ≤ ENNReal.ofReal (L * Cn) →
              ∀ l : ι, Pp s (coord l) ≤ lo l → hi l ≤ Pp t (coord l) →
              ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧
                ∃ S : FiniteExitDecomposition Pp u v (rscale m),
                  ∃ k < S.count, ∃ z ∈ boxF (0 : Zd d) (N l m), SlabArmDataAt S (σ l m) k z ∧
                    HigherDimLQGMetric.curveLengthWith D Pp (S.time k) (S.time (k + 1)) ≤
                      ENNReal.ofReal (L * Cn *
                        Real.exp (-(xi * Qa) * m * Real.log 2 + xi * H m (latPt (σ l m) z) ω) *
                        Real.exp (zeta * m)) := by
  classical
  have hslab := fun l => weighted_short_arms hd P hW Xsh hXsh Gsh Fsh hsplit hbridge hxi hR hp₀
    hp₁ htheta hcount hsmall hMsh hcoarse hrate H hHX hRW Tpoly hosc hT (coord l) (hlohi l)
    (hbox l)
  choose Cm hCm σ N hmesh hprob using hslab
  have hsum0 : 0 ≤ ∑ l, Cm l := Finset.sum_nonneg fun l _ => (hCm l).le
  refine ⟨∑ l, Cm l + 1, by linarith, σ, N, fun l m => ⟨(hmesh l m).1, (hmesh l m).2.trans ?_⟩, ?_⟩
  · exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun l _ => (hCm l).le)
      (Finset.mem_univ l)).trans (by linarith)) (by have := rscale_pos m; positivity)
  intro L hL zeta hzeta pe hpe
  set pe' := pe / ((Fintype.card ι : ℝ) + 1) with hpe'
  have hpe'0 : 0 < pe' := by positivity
  have hM := fun l => hprob l L hL zeta hzeta pe' hpe'0
  choose Ml hMl using hM
  refine ⟨Finset.univ.sup Ml, fun m hm => ?_⟩
  have hml : ∀ l, Ml l ≤ m := fun l => (Finset.le_sup (Finset.mem_univ l)).trans hm
  have hE := fun l => hMl l m (hml l)
  choose E hEm hEP hEgood using hE
  refine ⟨⋂ l, E l, MeasurableSet.iInter hEm, ?_, ?_⟩
  · have hc : (⋂ l, E l)ᶜ = ⋃ l, (E l)ᶜ := compl_iInter _
    have hle : P.real (⋂ l, E l)ᶜ ≤ ∑ l, P.real (E l)ᶜ := by
      rw [hc]
      have := measureReal_biUnion_finset_le (μ := P) (Finset.univ : Finset ι) (fun l => (E l)ᶜ)
      simpa using this
    have hsum : ∑ l, P.real (E l)ᶜ ≤ (Fintype.card ι : ℝ) * pe' := by
      calc ∑ l, P.real (E l)ᶜ ≤ ∑ _l : ι, pe' := Finset.sum_le_sum fun l _ => by
            rw [probReal_compl_eq_one_sub (hEm l)]; linarith [hEP l]
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card ι : ℝ) * pe' ≤ pe := by
      rw [hpe', mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [probReal_compl_eq_one_sub (MeasurableSet.iInter hEm)] at hle
    linarith
  · intro ω hω D Cn hCn Pp s t hst hPp hboxP hcost l hstart hstop
    exact hEgood l ω (mem_iInter.mp hω l) D Cn hCn Pp s t hst hPp hboxP hstart hstop hcost

end PositiveQMetric

#print axioms PositiveQMetric.weighted_short_arms_slabs
