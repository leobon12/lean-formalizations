import PositiveQMetric.S09.BridgedConvFx

/-!
# From the active-cell increment bound to the block-data clause (bridged)

`conv_active_increment_s08` bounds the positive part of the increment by
`log(1 + (band + core + B₀ + B₁)/F) + λ(d₀ + d₁) + log(1 + ε/2C)`, with
`band = 3C·rr·2^{-cL}·e^{ξ(X+G)}/e^{ξ(X-G)}·I` and `core = 2^{-K} e^{ξ(X+G)} b Y`.
`increment_to_clause` turns it into the shape of `S09ConvBlockDataActiveSel`'s last clause:
`u + (R 2^{-cL}) e^{C'G} θ + (B₀ + B₁)/F + λ(d₀ + d₁) + log(1 + ε/2C)`, from
`log(1+x) ≤ x`, `(a+b).toReal ≤ a.toReal + b.toReal`, `rr ≤ R`, `2ξ ≤ C'`, `G ≥ 0`,
`3C·I/F ≤ θ` (`conv_theta_clauses` with `C_c = 3C`) and `core/F ≤ u` (`conv_u_clauses`).
-/

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal

namespace PositiveQMetric

theorem log_one_add_le_self' {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + x)
  linarith

/-- `e^{ξ(X+G)} / e^{ξ(X-G)} = e^{2ξG}`. -/
theorem exp_add_div_exp_sub (ξ X G : ℝ) :
    Real.exp (ξ * (X + G)) * (Real.exp (ξ * (X - G)))⁻¹ = Real.exp (2 * ξ * G) := by
  rw [← Real.exp_neg, ← Real.exp_add]
  congr 1
  ring

/-- **The band term against `θ`.** -/
theorem band_term_le {F C rr Rn c ξ C' G X θv : ℝ} {L : ℕ} {I : ℝ≥0∞} (hF : 0 < F) (hC : 0 ≤ C)
    (hrr0 : 0 ≤ rr) (hrr : rr ≤ Rn) (hξC : 2 * ξ ≤ C') (hG : 0 ≤ G)
    (hθ : 3 * C * I.toReal / F ≤ θv) :
    (ENNReal.ofReal (3 * C * rr * Real.exp (-(c * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal (Real.exp (ξ * (X - G))))⁻¹ *
        I).toReal / F ≤
      (Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C' * G) * θv := by
  have h2 : Real.exp (-(c * Real.log 2) * L) = (2 : ℝ) ^ (-c * (L : ℝ)) := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  have hpos : 0 ≤ 3 * C * rr * Real.exp (-(c * Real.log 2) * L) := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_inv,
    ENNReal.toReal_ofReal hpos, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (Real.exp_pos _).le, mul_assoc (3 * C * rr * _),
    exp_add_div_exp_sub, h2, mul_assoc (3 * C * rr * _)]
  have hI : 0 ≤ 3 * C * I.toReal / F := by positivity
  have hRn : 0 ≤ Rn := hrr0.trans hrr
  have hθ0 : 0 ≤ θv := hI.trans hθ
  have h2p : 0 < (2 : ℝ) ^ (-c * (L : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
  have heq : 3 * C * rr * (2 : ℝ) ^ (-c * (L : ℝ)) * (Real.exp (2 * ξ * G) * I.toReal) / F =
      (rr * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (2 * ξ * G) * (3 * C * I.toReal / F) := by
    field_simp
  rw [heq]
  have he : Real.exp (2 * ξ * G) ≤ Real.exp (C' * G) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hξC hG)
  have hrr' : rr * (2 : ℝ) ^ (-c * (L : ℝ)) ≤ Rn * (2 : ℝ) ^ (-c * (L : ℝ)) :=
    mul_le_mul_of_nonneg_right hrr h2p.le
  calc (rr * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (2 * ξ * G) * (3 * C * I.toReal / F)
      ≤ (Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C' * G) * θv := by
        apply mul_le_mul (mul_le_mul hrr' he (Real.exp_pos _).le (by positivity)) hθ hI
        positivity

/-- **The increment bound in block-data form.** The only extra term is `(B₀ + B₁)/F`, the
mark-surgery cost (to be absorbed in `u` or `θ`). -/
theorem increment_to_clause {Δ F lamv D E C rr Rn c ξ C' G X θv uv r bB : ℝ} {L : ℕ}
    {I Y B0 B1 : ℝ≥0∞} (hF : 0 < F) (hC : 0 ≤ C) (hrr0 : 0 ≤ rr) (hrr : rr ≤ Rn)
    (hξC : 2 * ξ ≤ C') (hG : 0 ≤ G)
    (hinc : Δ ≤ Real.log (1 + ((ENNReal.ofReal (3 * C * rr * Real.exp (-(c * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal (Real.exp (ξ * (X - G))))⁻¹ * I +
        ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal bB * Y))) +
          (B0 + B1)).toReal / F) + lamv * D + E)
    (hθ : 3 * C * I.toReal / F ≤ θv)
    (hu : (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + G))) *
      (ENNReal.ofReal bB * Y))).toReal / F ≤ uv) :
    Δ ≤ uv + (Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C' * G) * θv + (B0 + B1).toReal / F +
      lamv * D + E := by
  set a : ℝ≥0∞ := ENNReal.ofReal (3 * C * rr * Real.exp (-(c * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + G))) * (ENNReal.ofReal (Real.exp (ξ * (X - G))))⁻¹ * I
  set b : ℝ≥0∞ := ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + G))) *
      (ENNReal.ofReal bB * Y))
  have ha := band_term_le (I := I) (X := X) (L := L) (c := c) hF hC hrr0 hrr hξC hG hθ
  have hsum : (a + b + (B0 + B1)).toReal ≤ a.toReal + b.toReal + (B0 + B1).toReal :=
    (ENNReal.toReal_add_le).trans (add_le_add_left ENNReal.toReal_add_le _)
  have hx0 : 0 ≤ (a + b + (B0 + B1)).toReal / F := by positivity
  have hlog := log_one_add_le_self' hx0
  have hdiv : (a + b + (B0 + B1)).toReal / F ≤
      a.toReal / F + b.toReal / F + (B0 + B1).toReal / F := by
    rw [← add_div, ← add_div]
    exact div_le_div_of_nonneg_right hsum hF.le
  linarith

end PositiveQMetric

namespace PositiveQMetric

open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges

variable {d : ℕ} [NeZero d]

theorem convOldFields_eq_convOld {Kn : NoiseKernel d} {ρ : Mollifier d} {Mb n K : ℕ}
    {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hp : p ∈ convActiveGood Kn ρ K Mb) :
    convOldFields Kn ρ Mb n K p = convOld Kn ρ Mb n K p :=
  convRcR_of_mem _ hp.2.1

theorem convRcR_update_eq_convNew {Kn : NoiseKernel d} {ρ : Mollifier d} {Mb n K : ℕ}
    {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hp : p ∈ convActiveGood Kn ρ K Mb)
    (S : CellIdx d K Mb) :
    convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb)
      (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2))) = convNew Kn ρ Mb n K S p :=
  convRcR_of_mem _ (hp.2.2 S)

/-- **The cell clause from the increment bound** (at a good point of the copy space): the
increment of `conv_active_increment_s08`, written for the regularized realization of
`S09ConvBlockDataActiveSel`, with the band term against `θ` and the core term against `u`; the only
extra term is the mark-surgery cost `(B₀ + B₁)/F`. -/
theorem conv_cell_clause (Kn : NoiseKernel d) (ρ : Mollifier d) {Mb n K m : ℕ}
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter)
    {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hp : p ∈ convActiveGood Kn ρ K Mb)
    (S : CellIdx d K Mb) {C rr Rn c C' Gv X θv uv r bB D E : ℝ} {L : ℕ} {I Y B0 B1 : ℝ≥0∞}
    (hC : 0 ≤ C) (hrr0 : 0 ≤ rr) (hrr : rr ≤ Rn) (hξC : 2 * ξ ≤ C') (hG : 0 ≤ Gv)
    (hinc : max (s06_logRatioF T ξ α m n Cs lam (convNew Kn ρ Mb n K S p) -
        s06_logRatioF T ξ α m n Cs lam (convOld Kn ρ Mb n K p)) 0 ≤
      Real.log (1 + ((ENNReal.ofReal (3 * C * rr * Real.exp (-(c * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + Gv))) * (ENNReal.ofReal (Real.exp (ξ * (X - Gv))))⁻¹ * I +
        ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + Gv))) * (ENNReal.ofReal bB * Y))) +
          (B0 + B1)).toReal /
        networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam) +
        lam.val * D + E)
    (hθ : 3 * C * I.toReal / networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤ θv)
    (hu : (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + Gv))) *
      (ENNReal.ofReal bB * Y))).toReal / networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤ uv) :
    max (s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K
        (p.1, blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2))))
      - s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K
        (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)))) 0 ≤
      uv + (Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C' * Gv) * θv +
        (B0 + B1).toReal / networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam +
        lam.val * D + E := by
  have e1 := convOldFields_eq_convOld (n := n) hp
  have e2 := convRcR_update_eq_convNew (n := n) hp S
  have e3 : convRcR Kn ρ Mb n K (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)) =
      convOld Kn ρ Mb n K p := e1
  rw [e2, e3]
  rw [e1] at hθ hu ⊢
  exact increment_to_clause (networkF_pos _ _ _ _ _) hC hrr0 hrr hξC hG hinc hθ hu

end PositiveQMetric

namespace PositiveQMetric

open GaussianLQG GaussianLQG.GaussLp
open PositiveQMetric.Bridges

variable {d : ℕ} [NeZero d]

/-- **The mark-surgery cost absorbed.** If each mark is operated on with the cell's own §8 net
(`surgeryOut_of_netAttaches`: `B_i = coef·(mark band mass) + Kmass`, and a mark lies in the graph, so
`B_i ≤ band + core`), the increment is at most `3u + 3(R 2^{-cL}) e^{C'G} θ + λ D + E`. -/
theorem conv_cell_clause_marks (Kn : NoiseKernel d) (ρ : Mollifier d) {Mb n K m : ℕ}
    (T : NetworkGeometry d) (ξ α : ℝ) (Cs : Scale) (lam : NetworkPenaltyParameter)
    {p : Coord × CopySpace (fun _ : CellIdx d K Mb => Coord)} (hp : p ∈ convActiveGood Kn ρ K Mb)
    (S : CellIdx d K Mb) {C rr Rn c C' Gv X θv uv r bB D E : ℝ} {L : ℕ} {I Y : ℝ≥0∞}
    {B : Fin 2 → ℝ≥0∞}
    (hC : 0 ≤ C) (hrr0 : 0 ≤ rr) (hrr : rr ≤ Rn) (hξC : 2 * ξ ≤ C') (hG : 0 ≤ Gv)
    (hinc : max (s06_logRatioF T ξ α m n Cs lam (convNew Kn ρ Mb n K S p) -
        s06_logRatioF T ξ α m n Cs lam (convOld Kn ρ Mb n K p)) 0 ≤
      Real.log (1 + ((ENNReal.ofReal (3 * C * rr * Real.exp (-(c * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + Gv))) * (ENNReal.ofReal (Real.exp (ξ * (X - Gv))))⁻¹ * I +
        ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + Gv))) * (ENNReal.ofReal bB * Y))) +
          (B 0 + B 1)).toReal /
        networkF T (s06_fieldDensity ξ (convOld Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOld Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam) +
        lam.val * D + E)
    (hB : ∀ i, B i ≤ ENNReal.ofReal (3 * C * rr * Real.exp (-(c * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + Gv))) * (ENNReal.ofReal (Real.exp (ξ * (X - Gv))))⁻¹ * I +
        ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + Gv))) * (ENNReal.ofReal bB * Y)))
    (hI : I ≠ ⊤) (hY : Y ≠ ⊤)
    (hθ : 3 * C * I.toReal / networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤ θv)
    (hu : (ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + Gv))) *
      (ENNReal.ofReal bB * Y))).toReal / networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
          (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam ≤ uv) :
    max (s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K
        (p.1, blockMerge (cellEnum d K Mb) (Function.update (fun j => copyZ j p.2) S (copyZ' S p.2))))
      - s06_logRatioF T ξ α m n Cs lam (convRcR Kn ρ Mb n K
        (p.1, blockMerge (cellEnum d K Mb) (fun j => copyZ j p.2)))) 0 ≤
      3 * uv + 3 * ((Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C' * Gv) * θv) +
        lam.val * D + E := by
  have h0 := conv_cell_clause Kn ρ T ξ α Cs lam hp S hC hrr0 hrr hξC hG hinc hθ hu
  set F := networkF T (s06_fieldDensity ξ (convOldFields Kn ρ Mb n K p).2)
    (fun i => s06_fieldBarrier (convOldFields Kn ρ Mb n K p).1 m n (T.center i) α) Cs lam with hF
  have hFpos : 0 < F := networkF_pos _ _ _ _ _
  set a : ℝ≥0∞ := ENNReal.ofReal (3 * C * rr * Real.exp (-(c * Real.log 2) * L)) *
        ENNReal.ofReal (Real.exp (ξ * (X + Gv))) * (ENNReal.ofReal (Real.exp (ξ * (X - Gv))))⁻¹ * I
    with ha_def
  set b : ℝ≥0∞ := ENNReal.ofReal r * (ENNReal.ofReal (Real.exp (ξ * (X + Gv))) *
      (ENNReal.ofReal bB * Y)) with hb_def
  have ha_ne : a ≠ ⊤ := by
    rw [ha_def]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top) ?_) hI
    exact ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hb_ne : b ≠ ⊤ := by
    rw [hb_def]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hY))
  have hab : (a + b).toReal = a.toReal + b.toReal := ENNReal.toReal_add ha_ne hb_ne
  have hBi : ∀ i, (B i).toReal ≤ a.toReal + b.toReal := fun i =>
    (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha_ne, hb_ne⟩) (hB i)).trans_eq hab
  have hBsum : (B 0 + B 1).toReal ≤ 2 * (a.toReal + b.toReal) :=
    ENNReal.toReal_add_le.trans (by linarith [hBi 0, hBi 1])
  have hband := band_term_le (I := I) (X := X) (L := L) (c := c) hFpos hC hrr0 hrr hξC hG hθ
  have hdiv : (B 0 + B 1).toReal / F ≤
      2 * ((Rn * (2 : ℝ) ^ (-c * (L : ℝ))) * Real.exp (C' * Gv) * θv) + 2 * uv := by
    calc (B 0 + B 1).toReal / F ≤ 2 * (a.toReal + b.toReal) / F :=
          div_le_div_of_nonneg_right hBsum hFpos.le
      _ = 2 * (a.toReal / F) + 2 * (b.toReal / F) := by ring
      _ ≤ _ := by linarith
  linarith

end PositiveQMetric

namespace PositiveQMetric

open HigherDimLFPP.DGZ (cbox obox)

/-- **Mark surgery from the cell's net** (SV-09.8, the `SurgeryOut` and budget part): a mark is connected
and lies in the graph, so the §8 net of the cell operates on it with budget
`coef·(mark band mass) + Kmass ≤ coef·(graph band mass) + Kmass`. What SV-09.8 still needs beyond this:
the net region inside `T.target i` and the coordinate window covered by the core. -/
theorem mark_surgery_of_net {d : ℕ} {T : NetworkGeometry d} (G : MarkedPolygonalNetwork T) (i : Fin 2)
    (v : Space d) {r₀ r₁ : ℝ} (hr : r₀ < r₁) (w : Space d → ℝ≥0∞) {A : Set (Space d)}
    {Kc : PolygonalTrace (Space d)} {coef Kmass : ℝ≥0∞}
    (hnet : NetAttaches w v r₀ r₁ A Kc coef Kmass) :
    SurgeryOut (G.mark i) v r₀ r₁ A Kc.trace w
        (coef * ∫⁻ x in (G.mark i).trace ∩ (cbox v r₁ \ obox v r₀), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass) ∧
      coef * ∫⁻ x in (G.mark i).trace ∩ (cbox v r₁ \ obox v r₀), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass ≤
        coef * ∫⁻ x in G.graph.trace ∩ (cbox v r₁ \ obox v r₀), w x
          ∂(Measure.hausdorffMeasure 1) + Kmass :=
  ⟨surgeryOut_of_netAttaches _ (G.mark_connected i) v hr w hnet,
    add_le_add (mul_le_mul' le_rfl (lintegral_mono_set
      (Set.inter_subset_inter_left _ (G.mark_subset_graph i)))) le_rfl⟩

end PositiveQMetric

#print axioms PositiveQMetric.band_term_le
#print axioms PositiveQMetric.increment_to_clause
#print axioms PositiveQMetric.conv_cell_clause
#print axioms PositiveQMetric.conv_cell_clause_marks
#print axioms PositiveQMetric.mark_surgery_of_net
