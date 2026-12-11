import GMCTilings.Skorokhod.TimeChange

/-!
# Finite partitions of càdlàg paths

On a compact interval, a càdlàg path oscillates by less than `ε` between consecutive points of a finite set (Billingsley, *Convergence of
Probability Measures*, 2nd ed., §12, Lemma 1), and it is bounded.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace GMCTilings

variable {d : ℕ}

namespace CadlagPath

/-- The local form of the càdlàg property at `c`. -/
lemma exists_local (x : CadlagPath d) (c : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 c, ∃ hi, c < hi ∧ (∀ u ∈ U, c ≤ u → u < hi) ∧
      ∀ u v, u ∈ U → u ≤ v → (v < c ∨ (c ≤ u ∧ v < hi)) → dist (x u) (x v) < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  -- the right side
  have hR : ∀ᶠ u in 𝓝[>] c, dist (x u) (x c) < ε / 2 :=
    (x.cadlag.isRightContinuous c).tendsto.eventually (Metric.ball_mem_nhds _ hε2)
  obtain ⟨hi, hhi, hRsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hR
  have hhi' : c < hi := hhi
  have hR' : ∀ u, c ≤ u → u < hi → dist (x u) (x c) < ε / 2 := by
    intro u hcu hu
    rcases hcu.eq_or_lt with rfl | hlt
    · simpa using hε2
    · exact hRsub ⟨hlt, hu⟩
  have hclose : ∀ u v, c ≤ u → u < hi → c ≤ v → v < hi → dist (x u) (x v) < ε := by
    intro u v h1 h2 h3 h4
    have h5 := hR' u h1 h2
    have h6 := hR' v h3 h4
    calc dist (x u) (x v) ≤ dist (x u) (x c) + dist (x c) (x v) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h5 (by rwa [dist_comm])
      _ = ε := add_halves ε
  rcases eq_or_ne c 0 with rfl | hc
  · refine ⟨Iio hi, Iio_mem_nhds hhi', hi, hhi', fun u hu _ => hu, ?_⟩
    intro u v _ huv h
    rcases h with h | ⟨h1, h2⟩
    · exact absurd h (not_lt.2 zero_le)
    · exact hclose u v h1 (huv.trans_lt h2) zero_le h2
  · have hcpos : 0 < c := pos_iff_ne_zero.2 hc
    obtain ⟨l, hl⟩ := x.cadlag.tendsto_nhdsLT c
    have hL : ∀ᶠ u in 𝓝[<] c, dist (x u) l < ε / 2 := hl.eventually (Metric.ball_mem_nhds _ hε2)
    obtain ⟨lo, hlo, hLsub⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' hcpos).1 hL
    have hlo' : lo < c := hlo
    refine ⟨Ioo lo hi, Ioo_mem_nhds hlo' hhi', hi, hhi', fun u hu _ => hu.2, ?_⟩
    intro u v hu huv h
    rcases h with h | ⟨h1, h2⟩
    · have h5 : dist (x u) l < ε / 2 := hLsub ⟨hu.1, huv.trans_lt h⟩
      have h6 : dist (x v) l < ε / 2 := hLsub ⟨hu.1.trans_le huv, h⟩
      calc dist (x u) (x v) ≤ dist (x u) l + dist l (x v) := dist_triangle _ _ _
        _ < ε / 2 + ε / 2 := add_lt_add h5 (by rwa [dist_comm])
        _ = ε := add_halves ε
    · exact hclose u v h1 (huv.trans_lt h2) (h1.trans huv) h2

/-- **The partition.** A càdlàg path varies by less than `ε` between two times of `[0,K]` that are not separated by a finite set `F`. -/
theorem exists_partition (x : CadlagPath d) (K : ℝ≥0) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : Finset ℝ≥0, ∀ u v, u ≤ K → v ≤ K → (∀ f ∈ F, f ≤ u ↔ f ≤ v) → dist (x u) (x v) < ε := by
  classical
  choose U hU hi hhi h1 h2 using fun c => exists_local x c hε
  obtain ⟨t, -, ht⟩ := (isCompact_Icc : IsCompact (Icc (0 : ℝ≥0) K)).elim_nhds_subcover U fun c _ => hU c
  have aux : ∀ u v, u ≤ K → u ≤ v → (∀ f ∈ t ∪ t.image hi, f ≤ u ↔ f ≤ v) → dist (x u) (x v) < ε := by
    intro u v huK huv hsep
    obtain ⟨c, hc, huc⟩ := mem_iUnion₂.1 (ht ⟨zero_le, huK⟩)
    by_cases hcu : c ≤ u
    · have hhiF : hi c ∈ t ∪ t.image hi := Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc)
      have huhi := h1 c u huc hcu
      have hvhi : v < hi c := not_le.1 fun h => absurd ((hsep _ hhiF).2 h) (not_le.2 huhi)
      exact h2 c u v huc huv (Or.inr ⟨hcu, hvhi⟩)
    · have hcF : c ∈ t ∪ t.image hi := Finset.mem_union_left _ hc
      have hvc : v < c := not_le.1 fun h => hcu ((hsep _ hcF).2 h)
      exact h2 c u v huc huv (Or.inl hvc)
  refine ⟨t ∪ t.image hi, fun u v hu hv hsep => ?_⟩
  rcases le_total u v with huv | hvu
  · exact aux u v hu huv hsep
  · rw [dist_comm]
    exact aux v u hv hvu fun f hf => (hsep f hf).symm

/-- A càdlàg path is bounded on compact intervals. -/
theorem exists_bound (x : CadlagPath d) (K : ℝ≥0) : ∃ B : ℝ, 0 ≤ B ∧ ∀ u ≤ K, ‖x u‖ ≤ B := by
  classical
  obtain ⟨F, hF⟩ := exists_partition x K (one_pos : (0 : ℝ) < 1)
  set F' := insert 0 F with hF'
  refine ⟨∑ f ∈ F', ‖x f‖ + 1, by positivity, fun u hu => ?_⟩
  have hne : (F'.filter (· ≤ u)).Nonempty := ⟨0, by simp [hF']⟩
  set m := (F'.filter (· ≤ u)).max' hne with hm
  have hmmem := Finset.max'_mem _ hne
  have hmF' : m ∈ F' := (Finset.mem_filter.1 hmmem).1
  have hmu : m ≤ u := (Finset.mem_filter.1 hmmem).2
  have hsep : ∀ f ∈ F, f ≤ u ↔ f ≤ m := fun f hf =>
    ⟨fun h => Finset.le_max' _ _ (Finset.mem_filter.2 ⟨Finset.mem_insert_of_mem hf, h⟩), fun h => h.trans hmu⟩
  have hd := hF u m hu (hmu.trans hu) hsep
  have hsum : ‖x m‖ ≤ ∑ f ∈ F', ‖x f‖ :=
    Finset.single_le_sum (f := fun f => ‖x f‖) (fun _ _ => norm_nonneg _) hmF'
  have htri : ‖x u‖ ≤ dist (x u) (x m) + ‖x m‖ := by
    rw [dist_eq_norm]
    exact norm_le_norm_sub_add _ _
  linarith

end CadlagPath

end GMCTilings
