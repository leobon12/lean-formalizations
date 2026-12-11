import PositiveQMetric.S05.ArmMesh

/-!
# Full first-exit arms of a slab crossing on a predetermined mesh

SV-05.8, the geometric half of Lemma 5.3, paper text lines 1269–1283
(PDF p. 24). This file assembles the checked pieces of `ExitArms` and
`ArmMesh` into the source-facing statement: the mesh and grid are fixed
before the path (they depend only on `d`, the working cube radius `M` and
`r`), and every crossing of a slab of width `b-a > 8r` inside the working
cube has a decomposition whose full pieces satisfy all listed properties.

Everything here is deterministic; no stochastic assertion enters the
structure `FiniteExitDecomposition`.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open HigherDimLFPP HigherDimLFPP.Perc
open HigherDimLFPP.DGZ (cbox latPt)
open scoped ENNReal BigOperators

namespace PositiveQMetric

/-- The per-arm conclusions of SV-05.8 for the full piece `k` of `S`,
relative to the fixed mesh `latPt σ '' boxF 0 N` and the coordinate grid of
spacing `r/(100d)`. -/
def SlabArmDataAt {d : ℕ} {P : ℝ → Space d} {u v r : ℝ}
    (S : FiniteExitDecomposition P u v r) (σ : ℝ) (k : ℕ) (z : Zd d) : Prop :=
    dist (P (S.time k)) (latPt σ z) ≤ r / 4 ∧
    MapsTo P (Icc (S.time k) (S.time (k + 1))) (ball (latPt σ z) (2 * r)) ∧
    dist (P (S.time (k + 1))) (P (S.time k)) = r ∧
    (∃ j : Fin d, r / Real.sqrt d ≤ |P (S.time (k + 1)) j - P (S.time k) j|) ∧
    ∃ (j : Fin d) (g : ℤ),
      -- the buffered grid interval `[g h, (g+1) h]`, `h = r/(100 d)`
      min (P (S.time k) j) (P (S.time (k + 1)) j) + r / (100 * (d : ℝ)) ≤
          (g : ℝ) * (r / (100 * (d : ℝ))) ∧
      ((g : ℝ) + 1) * (r / (100 * (d : ℝ))) ≤
          max (P (S.time k) j) (P (S.time (k + 1)) j) - r / (100 * (d : ℝ)) ∧
      -- it lies in the coordinate projection of the arm
      (∀ y ∈ Icc ((g : ℝ) * (r / (100 * (d : ℝ)))) (((g : ℝ) + 1) * (r / (100 * (d : ℝ)))),
        ∃ τ ∈ Icc (S.time k) (S.time (k + 1)), P τ j = y) ∧
      -- and in the coordinate window of the rounded center (finitely many choices)
      latPt σ z j - 2 * r ≤ (g : ℝ) * (r / (100 * (d : ℝ))) ∧
      (g : ℝ) * (r / (100 * (d : ℝ))) ≤ latPt σ z j + 2 * r

/-- `SlabArmDataAt` for some center of the predetermined mesh `latPt σ '' boxF 0 N`. -/
def SlabArmData {d : ℕ} {P : ℝ → Space d} {u v r : ℝ}
    (S : FiniteExitDecomposition P u v r) (σ : ℝ) (N : ℕ) (k : ℕ) : Prop :=
  ∃ z ∈ boxF (0 : Zd d) N, SlabArmDataAt S σ k z

/-- The coordinate grid interval of one full arm lies in the coordinate
projection of the arm and in the window of radius `2r` about its rounded
center. -/
theorem FiniteExitDecomposition.slabArmData {d : ℕ} (hd : 0 < d)
    {P : ℝ → Space d} {u v r : ℝ} (S : FiniteExitDecomposition P u v r)
    (hr : 0 < r) (hP : ContinuousOn P (Icc u v)) {σ : ℝ} {N : ℕ} {k : ℕ}
    (hk : k < S.count) {z : Zd d} (hzN : z ∈ boxF (0 : Zd d) N)
    (hz : dist (P (S.time k)) (latPt σ z) ≤ r / 4) :
    SlabArmData S σ N k := by
  have hcomp := S.completed k hk
  have hmono : S.time k ≤ S.time (k + 1) := hcomp.1.le
  refine ⟨z, hzN, hz, S.arm_contained hr hk (by linarith), hcomp.2.1,
    S.large_coordinate hd hk, ?_⟩
  obtain ⟨j, g, hg₁, hg₂⟩ := S.buffered_coordinate_interval hd hr hk
  set h := r / (100 * (d : ℝ)) with hh
  have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hhpos : 0 < h := div_pos hr (by positivity)
  -- coordinates of both endpoints are within `5r/4` of the center
  have hp : |P (S.time k) j - latPt σ z j| ≤ r / 4 := by
    have := HigherDimLFPP.DGZ.abs_apply_le_norm (P (S.time k) - latPt σ z) j
    rw [PiLp.sub_apply, ← dist_eq_norm] at this
    exact this.trans hz
  have hq : |P (S.time (k + 1)) j - latPt σ z j| ≤ 5 * r / 4 := by
    have h1 := HigherDimLFPP.DGZ.abs_apply_le_norm (P (S.time (k + 1)) - P (S.time k)) j
    rw [PiLp.sub_apply, ← dist_eq_norm, hcomp.2.1] at h1
    have h2 := abs_sub_le (P (S.time (k + 1)) j) (P (S.time k) j) (latPt σ z j)
    linarith
  have hmin : latPt σ z j - 5 * r / 4 ≤ min (P (S.time k) j) (P (S.time (k + 1)) j) :=
    le_min (by linarith [(abs_le.mp hp).1]) (by linarith [(abs_le.mp hq).1])
  have hmax : max (P (S.time k) j) (P (S.time (k + 1)) j) ≤ latPt σ z j + 5 * r / 4 :=
    max_le (by linarith [(abs_le.mp hp).2]) (by linarith [(abs_le.mp hq).2])
  refine ⟨j, g, hg₁, hg₂, ?_, by linarith, by linarith⟩
  intro y hy
  have hcj : ContinuousOn (fun τ => P τ j) (uIcc (S.time k) (S.time (k + 1))) := by
    rw [uIcc_of_le hmono]
    exact (PiLp.continuous_apply 2 _ j).comp_continuousOn
      (hP.mono (Icc_subset_Icc (S.time_mem k).1 (S.time_mem (k + 1)).2))
  have hyI : y ∈ uIcc (P (S.time k) j) (P (S.time (k + 1)) j) := by
    rw [uIcc]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨τ, hτ, hτy⟩ := intermediate_value_uIcc hcj hyI
  rw [uIcc_of_le hmono] at hτ
  exact ⟨τ, hτ, hτy⟩

/-- **SV-05.8.** A deterministic finite mesh of cardinality `O(r⁻ᵈ)`, fixed
before the path, such that every crossing of a coordinate slab `a ≤ xᵢ ≤ b`
of width `> 8r` inside the working cube `cbox 0 M` has: a subpath between
its last lower-face hit before its first upper-face hit, contained in the
slab; a finite first-exit decomposition of that subpath into full pieces of
Euclidean displacement exactly `r` plus one incomplete piece; for every
full piece a rounded mesh center, containment in the ball of radius `2r`,
a coordinate displacement at least `r/√d`, and a buffered grid interval in
its coordinate projection; concatenated chords crossing the middle half of
the slab; and the sum of piece lengths at most the old length, for every
distance function. -/
theorem slab_full_exit_arms {d : ℕ} (hd : 0 < d) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ∃ σ : ℝ, 0 < σ ∧ ∃ N : ℕ, ((boxF (0 : Zd d) N).card : ℝ) ≤ C * (r⁻¹) ^ d ∧
      ∀ (P : ℝ → Space d) (s t a b : ℝ) (i : Fin d), s ≤ t → a < b →
        r < (b - a) / 8 → ContinuousOn P (Icc s t) →
        MapsTo P (Icc s t) (cbox (0 : Space d) M) → P s i ≤ a → b ≤ P t i →
        ∃ u v : ℝ, s ≤ u ∧ u < v ∧ v ≤ t ∧ P u i = a ∧ P v i = b ∧
          (∀ w ∈ Icc u v, P w i ∈ Icc a b) ∧
          ∃ S : FiniteExitDecomposition P u v r,
            (∀ k < S.count, SlabArmData S σ N k) ∧
            (∀ y ∈ Icc (a + (b - a) / 4) (b - (b - a) / 4),
              ∃ τ ∈ Icc (0 : ℝ) 1,
                HigherDimLFPP.polygonPath (fun j => P (S.time j)) S.count τ i = y) ∧
            ∀ D : Space d → Space d → ℝ≥0∞,
              (∑ k ∈ Finset.range S.count,
                HigherDimLQGMetric.curveLengthWith D P (S.time k) (S.time (k + 1))) ≤
                  HigherDimLQGMetric.curveLengthWith D P s t := by
  obtain ⟨C, hC, hmesh⟩ := exists_arm_mesh_card_bound hd hM
  refine ⟨C, hC, fun r hr hr1 => ?_⟩
  obtain ⟨σ, hσ, N, hcover, hcard⟩ := hmesh r hr hr1
  refine ⟨σ, hσ, N, hcard, ?_⟩
  intro P s t a b i hst hab hrsmall hP hbox hstart hstop
  obtain ⟨u, v, hsu, huv, hvt, hPu, hPv, hslab⟩ :=
    exists_slab_subpath hst hab hP i hstart hstop
  have hPuv : ContinuousOn P (Icc u v) := hP.mono (Icc_subset_Icc hsu hvt)
  obtain ⟨S, hchords, hsum⟩ :=
    exists_full_exit_arms hr huv.le hab hrsmall hPuv i hPu hPv
  refine ⟨u, v, hsu, huv, hvt, hPu, hPv, hslab, S, ?_, hchords, fun D => ?_⟩
  · intro k hk
    have hmem : S.time k ∈ Icc s t :=
      ⟨hsu.trans (S.time_mem k).1, (S.time_mem k).2.trans hvt⟩
    obtain ⟨z, hzN, hz⟩ := hcover _ (hbox hmem)
    exact S.slabArmData hd hr hPuv hk hzN hz
  · exact (hsum D).trans
      (HigherDimLQGMetric.curveLengthWith_mono_interval hsu huv.le hvt)

end PositiveQMetric

#print axioms PositiveQMetric.FiniteExitDecomposition.slabArmData
#print axioms PositiveQMetric.slab_full_exit_arms
