import ParameterizedWalk.Frozen.VolumeCondition
import ParameterizedWalk.Frozen.MeshTendsToZero
import BouRabeeGwynne.LocalGeometry

/-!
# Glue: the frozen `VolumeCondition` is the paper's (1.15) (PW-GLUE1, request Q60)

(1.15) reads `lim_n -ε_n^α log(min_v Vol_d(P_v)) = 0` for some `α ∈ (0,1)`. `VolumeLimitCondition` states it with the
infimum of the volumes (in `ℝ≥0∞`; it is the minimum on finite tilings), and with `log 0 = -∞` written out: `Real.log 0 = 0` is a
junk value, so the infimum is required to be positive eventually. An infimum `0` violates (1.15) for `ε_n > 0`.

* `VolumeLimitCondition.volumeCondition`: (1.15) implies `VolumeCondition`, with `q_n = -log(min_v Vol_d(P_v))`;
* `VolumeCondition.volumeLimitCondition`: the converse, for `ε_n → 0`, since then the volumes are at most `1`, so that the
  logarithm has a sign and the limit follows by squeezing;
* `volumeCondition_iff_volumeLimitCondition`: **`VolumeCondition ⇔ (1.15)` when `ε_n → 0`**.
-/

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace ParameterizedWalk

open BouRabeeGwynne

variable {d : ℕ}

/-- The infimum `min_v Vol_d(P_v)` of the volumes of the cells. -/
noncomputable def minCellVolume (T : OrthogonalTiling d) : ℝ≥0∞ := ⨅ v, volume (T.cell v).carrier

/-- **(1.15)**: `lim_n -ε_n^α log(min_v Vol_d(P_v)) = 0` for some `α ∈ (0,1)`, with `log 0 = -∞` written out: the minimum is
eventually positive. -/
def VolumeLimitCondition (G : ℕ → OrthogonalTiling d) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ (∀ᶠ n in atTop, 0 < minCellVolume (G n)) ∧
    Tendsto (fun n => -(((G n).mesh.toReal) ^ α * Real.log (minCellVolume (G n)).toReal)) atTop (𝓝 0)

/-- (1.15) implies the frozen `VolumeCondition`. -/
theorem VolumeLimitCondition.volumeCondition {G : ℕ → OrthogonalTiling d} (h : VolumeLimitCondition G) :
    VolumeCondition G := by
  obtain ⟨α, hα0, hα1, hpos, hlim⟩ := h
  refine ⟨α, hα0, hα1, fun n => -Real.log (minCellVolume (G n)).toReal, ?_, ?_⟩
  · refine hlim.congr fun n => ?_
    ring
  · filter_upwards [hpos] with n hn v
    have hle : minCellVolume (G n) ≤ volume ((G n).cell v).carrier := iInf_le _ v
    have hfin : minCellVolume (G n) ≠ ⊤ :=
      ne_top_of_le_ne_top ((G n).cell v).compact.measure_lt_top.ne hle
    have hreal : 0 < (minCellVolume (G n)).toReal := ENNReal.toReal_pos hn.ne' hfin
    rw [neg_neg, Real.exp_log hreal, ENNReal.ofReal_toReal hfin]
    exact hle

/-- For small mesh, every cell has volume at most `1`. -/
lemma eventually_volume_cell_le_one {G : ℕ → OrthogonalTiling d} (hd : 1 ≤ d) (hmesh : MeshTendsToZero G) :
    ∀ᶠ n in atTop, ∀ v : (G n).V, volume ((G n).cell v).carrier ≤ 1 := by
  set V : ℝ≥0∞ := volume (Metric.ball (0 : Euc d) 1) with hV
  have hVfin : V ≠ ⊤ := measure_ball_lt_top.ne
  set c : ℝ := V.toReal with hc
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  set η : ℝ := min 1 (1 / (c + 1)) with hη
  have hη0 : 0 < η := lt_min one_pos (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hηc : η * c ≤ 1 := by
    calc η * c ≤ 1 / (c + 1) * c := mul_le_mul_of_nonneg_right (min_le_right _ _) hc0
      _ ≤ 1 := by
        rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
        linarith
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal η := ENNReal.ofReal_pos.mpr hη0
  filter_upwards [hmesh.eventually_lt_const hpos] with n hn v
  have hfin : (G n).mesh ≠ ⊤ := (hn.trans ENNReal.ofReal_lt_top).ne
  set r : ℝ := (G n).mesh.toReal with hr
  have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
  have hrη : r ≤ η := ENNReal.toReal_le_of_le_ofReal hη0.le hn.le
  have hsub : ((G n).cell v).carrier ⊆ Metric.closedBall ((G n).pos v) r := fun x hx =>
    Metric.mem_closedBall.2 ((G n).toTilingData.dist_le_mesh hx (interior_subset ((G n).pos_mem_interior v)) hfin)
  have hrd : r ^ d ≤ η := by
    calc r ^ d ≤ η ^ d := pow_le_pow_left₀ hr0 hrη d
      _ ≤ η ^ 1 := pow_le_pow_of_le_one hη0.le hη1 hd
      _ = η := pow_one η
  have hfr : Module.finrank ℝ (Euc d) = d := finrank_euclideanSpace_fin
  calc volume ((G n).cell v).carrier ≤ volume (Metric.closedBall ((G n).pos v) r) := measure_mono hsub
    _ = ENNReal.ofReal (r ^ d) * V := by
      rw [Measure.addHaar_closedBall _ _ hr0, hfr]
    _ ≤ ENNReal.ofReal η * ENNReal.ofReal c := by
      rw [hc, ENNReal.ofReal_toReal hVfin]
      gcongr
    _ = ENNReal.ofReal (η * c) := (ENNReal.ofReal_mul hη0.le).symm
    _ ≤ 1 := by simpa using ENNReal.ofReal_le_ofReal hηc

/-- The frozen `VolumeCondition` implies (1.15), when `ε_n → 0`. -/
theorem VolumeCondition.volumeLimitCondition {G : ℕ → OrthogonalTiling d} (h : VolumeCondition G) (hd : 1 ≤ d)
    (hmesh : MeshTendsToZero G) : VolumeLimitCondition G := by
  obtain ⟨α, hα0, hα1, q, hq, hev⟩ := h
  have hlow : ∀ᶠ n in atTop, ENNReal.ofReal (Real.exp (-q n)) ≤ minCellVolume (G n) :=
    hev.mono fun n hn => le_iInf hn
  refine ⟨α, hα0, hα1, hlow.mono fun n hn => lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) hn, ?_⟩
  have hq' : Tendsto (fun n => |((G n).mesh.toReal) ^ α * q n|) atTop (𝓝 0) := by
    simpa using hq.abs
  refine squeeze_zero_norm' ?_ hq'
  filter_upwards [hlow, eventually_volume_cell_le_one hd hmesh] with n hn hone
  have hnn : 0 ≤ ((G n).mesh.toReal) ^ α := Real.rpow_nonneg ENNReal.toReal_nonneg α
  by_cases hfin : minCellVolume (G n) = ⊤
  · simp only [hfin, ENNReal.toReal_top, Real.log_zero, mul_zero, neg_zero, norm_zero]
    exact abs_nonneg _
  have hm : 0 < (minCellVolume (G n)).toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (Real.exp_pos _)) hn).ne' hfin
  have hle1 : (minCellVolume (G n)).toReal ≤ 1 := by
    have hne : Nonempty (G n).V := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hfin (by simp [minCellVolume])
    obtain ⟨v⟩ := hne
    have hle : minCellVolume (G n) ≤ 1 := (iInf_le (fun v => volume ((G n).cell v).carrier) v).trans (hone v)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle)
  have hlog0 : Real.log (minCellVolume (G n)).toReal ≤ 0 := Real.log_nonpos hm.le hle1
  have hlogq : -q n ≤ Real.log (minCellVolume (G n)).toReal :=
    (Real.le_log_iff_exp_le hm).2 ((ENNReal.ofReal_le_iff_le_toReal hfin).1 hn)
  have hterm : 0 ≤ -(((G n).mesh.toReal) ^ α * Real.log (minCellVolume (G n)).toReal) := by
    nlinarith [mul_nonneg hnn (neg_nonneg.2 hlog0)]
  rw [Real.norm_eq_abs, abs_of_nonneg hterm]
  calc -(((G n).mesh.toReal) ^ α * Real.log (minCellVolume (G n)).toReal)
      ≤ ((G n).mesh.toReal) ^ α * q n := by nlinarith [mul_le_mul_of_nonneg_left hlogq hnn]
    _ ≤ _ := le_abs_self _

/-- **`VolumeCondition ⇔ (1.15)`** when the mesh tends to zero (request Q60; PW-ARCH Details (4)). -/
theorem volumeCondition_iff_volumeLimitCondition {G : ℕ → OrthogonalTiling d} (hd : 1 ≤ d)
    (hmesh : MeshTendsToZero G) : VolumeCondition G ↔ VolumeLimitCondition G :=
  ⟨fun h => h.volumeLimitCondition hd hmesh, VolumeLimitCondition.volumeCondition⟩

end ParameterizedWalk
