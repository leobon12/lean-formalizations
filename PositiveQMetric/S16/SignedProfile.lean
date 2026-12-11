import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# The smooth signed profile (SV-16.11)

This module formalizes the smooth construction in Proposition 13.19, source
lines 3638–3657: `w = λχ + (1-χ)w₀`, `f = -log(w)/ξ`.  The inputs are the
compact walls, access set, tree, tube and holes constructed in SV-16.9–10.
The ambient finite-dimensional real normed space specializes to the shared
Euclidean carrier `HigherDimLFPP.Rd d`. No metric-continuity instance is used.
-/

open Set
open scoped Topology

namespace PositiveQMetric

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X]

/-- Smooth Urysohn with an open one-neighborhood and compact support strictly
inside the prescribed open set; the cutoff ingredient of SV-16.11. -/
theorem s16_exists_smooth_cutoff_near_compact {K U : Set X}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (χ : X → ℝ) (G : Set X), ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ IsOpen G ∧ K ⊆ G ∧
      (∀ x ∈ G, χ x = 1) ∧ ∀ x, 0 ≤ χ x ∧ χ x ≤ 1 := by
  obtain ⟨G, hGo, hKG, hGU, hGc⟩ :=
    exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨H, hHo, hGH, hHU, hHc⟩ :=
    exists_open_between_and_isCompact_closure hGc hU hGU
  obtain ⟨χ, hχd, hχr, hχs, hχ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hHo isClosed_closure hGH
  have hs : tsupport χ = closure H := by rw [tsupport, hχs]
  refine ⟨χ, G, hχd, ?_, ?_, hGo, hKG, ?_, ?_⟩
  · change IsCompact (tsupport χ)
    rwa [hs]
  · rwa [hs]
  · intro x hx
    exact (hχ1 x).mp (subset_closure hx)
  · intro x
    exact hχr (mem_range_self x)

/-- SV-16.11, Proposition 13.19 (source lines 3638–3657): the complete smooth
signed-weight construction from the compact geometric sets. `S` is the union
of wall slabs, `F` is the access set, `T` is the tree, `N` its open tube,
`H` the union of holes, and `C` the body together with the leaf holes.
The condition `N ∩ S ⊆ H` is precisely the tube's wall clearance.
-/
theorem s16_exists_signed_profile {O F S T N H C : Set X} {ξ lam B : ℝ}
    (hO : IsOpen O) (hF : IsClosed F) (hS : IsCompact S)
    (hSO : S ⊆ O) (hSF : Disjoint S F)
    (hT : IsCompact T) (hN : IsOpen N) (hTN : T ⊆ N)
    (hNO : N ⊆ O) (hNC : N ⊆ C) (hholes : N ∩ S ⊆ H)
    (hξ : 0 < ξ) (hlam : 0 < lam) (hlam1 : lam < 1) (hB : 1 ≤ B) :
    ∃ (w₀ χ f : X → ℝ) (G J K : Set X),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₀ ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ ∧
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      HasCompactSupport (fun x => w₀ x - 1) ∧
      tsupport (fun x => w₀ x - 1) ⊆ O ∧
      HasCompactSupport χ ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧
      IsOpen G ∧ T ⊆ G ∧ IsOpen J ∧ F ⊆ J ∧
      K = tsupport χ ∧ IsCompact K ∧ K ⊆ N ∧ K ⊆ C ∧ K ⊆ O ∧
      (∀ x, 1 ≤ w₀ x ∧ w₀ x ≤ B) ∧
      (∀ x ∈ S, w₀ x = B) ∧ (∀ x ∈ J, w₀ x = 1) ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x ∈ G, χ x = 1) ∧
      (∀ x, f x = -Real.log (lam * χ x + (1 - χ x) * w₀ x) / ξ) ∧
      (∀ x, Real.exp (-ξ * f x) = lam * χ x + (1 - χ x) * w₀ x) ∧
      (∀ x, lam ≤ Real.exp (-ξ * f x) ∧ Real.exp (-ξ * f x) ≤ B) ∧
      (∀ x ∈ G, Real.exp (-ξ * f x) = lam) ∧
      (∀ x ∈ F, Real.exp (-ξ * f x) ≤ 1) ∧
      (∀ x ∉ O, Real.exp (-ξ * f x) = 1) ∧
      (∀ x ∈ S \ H, Real.exp (-ξ * f x) = B) ∧
      {x | 0 < f x} ⊆ K := by
  have hSF' : S ⊆ O \ F := by
    intro x hx
    exact ⟨hSO hx, fun hxF => Set.disjoint_left.mp hSF hx hxF⟩
  obtain ⟨ψ, A, hψd, hψc, hψs, hAo, hSA, hψ1, hψb⟩ :=
    s16_exists_smooth_cutoff_near_compact hS (hO.sdiff hF) hSF'
  obtain ⟨χ, G, hχd, hχc, hχs, hGo, hTG, hχ1, hχb⟩ :=
    s16_exists_smooth_cutoff_near_compact hT hN hTN
  let w₀ : X → ℝ := fun x => 1 + (B - 1) * ψ x
  let w : X → ℝ := fun x => lam * χ x + (1 - χ x) * w₀ x
  let f : X → ℝ := fun x => -Real.log (w x) / ξ
  have hw₀d : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w₀ := by
    exact contDiff_const.add (contDiff_const.mul hψd)
  have hw₀b (x : X) : 1 ≤ w₀ x ∧ w₀ x ≤ B := by
    dsimp [w₀]
    have := hψb x
    constructor <;> nlinarith
  have hwb (x : X) : lam ≤ w x ∧ w x ≤ B := by
    dsimp [w]
    have hc := hχb x
    have hw := hw₀b x
    constructor
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr (le_trans hlam1.le hw.1))]
    · nlinarith [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr hw.2)]
  have hwpos (x : X) : 0 < w x := lt_of_lt_of_le hlam (hwb x).1
  have hwd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) w :=
    (contDiff_const.mul hχd).add ((contDiff_const.sub hχd).mul hw₀d)
  have hfd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f :=
    (hwd.log (fun x => (hwpos x).ne')).neg.div_const ξ
  have hexp (x : X) : Real.exp (-ξ * f x) = w x := by
    have he : -ξ * f x = Real.log (w x) := by dsimp [f]; field_simp
    rw [he, Real.exp_log (hwpos x)]
  have hw₀zero (x : X) (hx : x ∉ tsupport ψ) : w₀ x = 1 := by
    have hz := image_eq_zero_of_notMem_tsupport hx
    simp [w₀, hz]
  have hχzero (x : X) (hx : x ∉ tsupport χ) : χ x = 0 :=
    image_eq_zero_of_notMem_tsupport hx
  have hw₀s : tsupport (fun x => w₀ x - 1) ⊆ tsupport ψ := by
    apply closure_minimal _ isClosed_closure
    intro x hx
    by_contra hxp
    exact hx (by simp [hw₀zero x hxp])
  have hfs : tsupport f ⊆ tsupport ψ ∪ tsupport χ := by
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x hx
    by_contra hx'
    have hp : x ∉ tsupport ψ := fun ht => hx' (Or.inl ht)
    have hc : x ∉ tsupport χ := fun ht => hx' (Or.inr ht)
    have hw1 : w x = 1 := by simp [w, hχzero x hc, hw₀zero x hp]
    exact hx (by simp [f, hw1])
  have hsupportO : tsupport ψ ∪ tsupport χ ⊆ O := by
    intro x hx
    rcases hx with hx | hx
    · exact (hψs hx).1
    · exact hNO (hχs hx)
  have hfc : HasCompactSupport f :=
    (hψc.union hχc).of_isClosed_subset isClosed_closure hfs
  have hw₀c : HasCompactSupport (fun x => w₀ x - 1) :=
    hψc.of_isClosed_subset isClosed_closure hw₀s
  refine ⟨w₀, χ, f, G, (tsupport ψ)ᶜ, tsupport χ,
    hw₀d, hχd, hfd, hw₀c, ?_, hχc, hfc, hfs.trans hsupportO,
    hGo, hTG, isClosed_closure.isOpen_compl, ?_, rfl, hχc, hχs,
    hχs.trans hNC, hχs.trans hNO, hw₀b, ?_, ?_, hχb, hχ1,
    (fun x => rfl), hexp, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hw₀s.trans (fun x hx => (hψs hx).1)
  · intro x hxF hxψ
    exact (hψs hxψ).2 hxF
  · intro x hx
    simp [w₀, hψ1 x (hSA hx)]
  · intro x hx
    exact hw₀zero x hx
  · intro x
    rw [hexp]
    exact hwb x
  · intro x hx
    rw [hexp]
    simp [w, hχ1 x hx]
  · intro x hx
    rw [hexp]
    have hw₀1 : w₀ x = 1 := hw₀zero x (fun ht => (hψs ht).2 hx)
    dsimp [w]
    rw [hw₀1]
    have := hχb x
    nlinarith
  · intro x hx
    rw [hexp]
    have hp : x ∉ tsupport ψ := fun ht => hx (hψs ht).1
    have hc : x ∉ tsupport χ := fun ht => hx (hNO (hχs ht))
    simp [w, hχzero x hc, hw₀zero x hp]
  · intro x hx
    rw [hexp]
    have hc : x ∉ tsupport χ := fun ht => hx.2 (hholes ⟨hχs ht, hx.1⟩)
    simp [w, hχzero x hc, w₀, hψ1 x (hSA hx.1)]
  · intro x hx
    by_contra hc
    have hw1 : 1 ≤ w x := by
      simpa [w, hχzero x hc] using (hw₀b x).1
    have hlog : 0 ≤ Real.log (w x) := Real.log_nonneg hw1
    have hfnonpos : f x ≤ 0 := by
      dsimp [f]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlog) hξ.le
    exact (not_lt_of_ge hfnonpos) hx

end PositiveQMetric
