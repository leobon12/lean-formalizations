import HigherDimLQGContinuity.Improve.CatalogueFromCover
import HigherDimLQGContinuity.Improve.CatalogueProb
import HigherDimLQGContinuity.Improve.CapGrid
import HigherDimLQGContinuity.Improve.SiteFixed
import HigherDimLQGContinuity.Improve.SourceGood

/-!
# Part B fork, every `d ≥ 2`: the improvement lemmas of Proposition 3.5 (packet Q11)

Packet RB-GEN (route R2, `blueprint/RB.md` §6). Verbatim copies, with `hd : 3 ≤ d` replaced by `hd : 2 ≤ d`, of HDLC's
`siteUnit_bounds` (`SiteEvents/UnitsGeom.lean`), `q11_site_unit_window` (`Improve/SiteWindow.lean`),
`q11_supplied_site_eligible` (`Improve/SiteEligibility.lean`), `q11_catalogue_of_cover` (`Improve/CatalogueFromCover.lean`),
`q11_catalogue_prob` (`Improve/CatalogueProb.lean`), `q11_primary_cap_grid` (`Improve/CapGrid.lean`),
`q11_site_fixed_exists` (`Improve/SiteFixed.lean`), `q11_barrier_prob` (`Improve/Barrier.lean`) and
`q11_source_good_prob` (`Improve/SourceGood.lean`). In each proof `hd` was used only as `1 ≤ d` or `2 ≤ d`
(`by omega`) or passed to another declaration of this list; the uniform estimates enter as the hypothesis `hU`, as in
the library.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace SmallParameterAllDim.R2.Gen

open HigherDimLQGContinuity

/-! ### Fork of `HigherDimLQGContinuity/SiteEvents/UnitsGeom.lean` -/

section

open Set Metric
open scoped ENNReal
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)

/-- Equation (4.23): a referenced site unit is polynomially bounded on the inspected scales. -/
theorem siteUnit_bounds {d : ℕ} (hd : 2 ≤ d) (G : ContMetric d) (hG : G.IsLength)
    {z : Rd d} {s S R H σ β Hup σup Hlo b mc A0 : ℝ}
    (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hS : 0 < S) (hR : 16 ≤ R)
    (hH : 0 < H) (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hβ : 1 ≤ β)
    (hmc : 0 < mc) (hA0 : 0 < A0) (hz : z ∈ ball (0 : Rd d) 3)
    (hglobUp : ∀ w ∈ closedBall (0 : Rd d) R, ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      diamIn G (ball w (2 * r)) (ball w r) ≤ ENNReal.ofReal (H * r ^ σ))
    (hglobLow : ∀ u ∈ closedBall (0 : Rd d) R, ∀ v ∈ closedBall (0 : Rd d) R,
      H⁻¹ * ‖u - v‖ ^ β ≤ G.1 (u, v))
    (hRefs : SiteRefs Hup σup Hlo b mc A0
      ((G.affine s hs.ne' z).smul S⁻¹ (inv_pos.mpr hS))) :
    (H⁻¹ * (4 * s) ^ β / A0 ≤ S ∧ S ≤ H * (4 * s) ^ σ / mc) ∧
      ∀ Δ : ℝ, 0 < Δ → Δ ≤ min (1 / 4) (min (4 ^ β / (H * A0)) (mc / H)) →
        Δ ^ (2 : ℕ) ≤ s → s ≤ Δ →
          Δ ^ (2 * β + 1) ≤ S ∧ S ≤ Δ ^ (-(2 * β + 1)) := by
  have hR4 : 4 ≤ R := by linarith
  have hlow := q10_site_unit_lower (by omega : 1 ≤ d) G hs hs4 hS hR4 hH hA0 hz hglobLow hRefs
  have hmcS := q10_site_unit_upper (by omega : 1 ≤ d) G hG hs hs4 hS hR4 hH hmc hz hglobUp hRefs
  have hup : S ≤ H * (4 * s) ^ σ / mc :=
    (le_div_iff₀ hmc).2 (by nlinarith only [hmcS])
  refine ⟨⟨hlow, hup⟩, ?_⟩
  intro Δ hΔ hΔmax hΔs hsΔ
  have hΔq : Δ ≤ 1 / 4 := hΔmax.trans (min_le_left _ _)
  have hΔlo : Δ ≤ 4 ^ β / (H * A0) :=
    hΔmax.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hΔhi : Δ ≤ mc / H :=
    hΔmax.trans ((min_le_right _ _).trans (min_le_right _ _))
  exact site_unit_window hH hA0 hmc hβ hσ hσ1 hΔ hΔq hΔs hsΔ hΔlo hΔhi hlow hup

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/SiteWindow.lean` -/

section

open Set Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- For a covered site, the fixed global source event and the local site
references put its primary normalization in a polynomial mesh window. -/
theorem q11_site_unit_window {d : ℕ} (hd : 2 ≤ d)
    {G : ContMetric d} (hLength : G.IsLength)
    {U0 R H σ β Hup σup Hlo b mc A0 : ℝ}
    (hGood : Q11SourceGood G U0 R H σ β)
    (hR : 16 ≤ R) (hH : 1 ≤ H) (hσ : 0 < σ) (hσ1 : σ ≤ 1)
    (hβ : 1 ≤ β) (hmc : 0 < mc) (hA0 : 0 < A0)
    {z : Rd d} (hz : z ∈ ball (0 : Rd d) 3)
    {s S Δ : ℝ} (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hS : 0 < S)
    (hRefs : SiteRefs Hup σup Hlo b mc A0
      ((G.affine s hs.ne' z).smul S⁻¹ (inv_pos.mpr hS)))
    (hΔ : 0 < Δ)
    (hΔmax : Δ ≤ min (1 / 4) (min (4 ^ β / (H * A0)) (mc / H)))
    (hscale : Δ ^ (2 : ℕ) ≤ s ∧ s ≤ Δ) :
    Δ ^ (2 * β + 1) ≤ S ∧ S ≤ Δ ^ (-(2 * β + 1)) := by
  have hR' : 16 ≤ R + 1 := by linarith
  exact (siteUnit_bounds hd G hLength hs hs4 hS hR' (by linarith) hσ hσ1
    hβ hmc hA0 hz hGood.2.2.1 hGood.2.2.2 hRefs).2
      Δ hΔ hΔmax hscale.1 hscale.2

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/SiteEligibility.lean` -/

section

open Set Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The two pointwise eligibility conditions at a supplied site, after the
finite almost-sure scaling identities and pin-ratio cap are imposed. -/
theorem q11_supplied_site_eligible {d : ℕ} (hd : 2 ≤ d)
    (K : CountData d) {ξbar L Kpin v τ H₀ σ₀ β₀ m M Hsd σsd
      Hup sR Hlo b mc A0 U0 R Hgl σgl βgl Δ : ℝ}
    (hξ : 0 < K.ξ) (hξbar : K.ξ ≤ ξbar)
    (hη : 0 < K.η) (hηbar : K.η ≤ ξbar)
    (hL : 0 < L) (hKpin : 0 ≤ Kpin) (Ntr : ℕ)
    {Edge : Type} [Fintype Edge] (centre : Edge → Rd d)
    (H : DistRd d) {s : ℝ} (hs : 0 < s) (z : Rd d)
    (hsite : recentre 1 s z H ∈
      siteEvent K.D K.E (Finset.univ : Finset Edge) centre L Ntr v
        H₀ σ₀ β₀ m M Hsd σsd Hup sR Hlo b mc A0 Kpin)
    (hprimary :
      countSiteD K s z H = rho K.D (recentre 1 s z H) ∧
      ∃ hc : 0 < scaleS d K.η 1 s z H / scaleS d K.ξ 1 s z H,
        countSiteE K s z H =
          (rho K.E (recentre 1 s z H)).smul
            (scaleS d K.η 1 s z H / scaleS d K.ξ 1 s z H) hc)
    (hlength : (countSiteD K s z H).IsLength ∧
      (countSiteE K s z H).IsLength)
    (hseed : ∀ e : Edge, ∀ j : Fin Ntr,
      siteNorm K.ξ K.D (centre e) (seedTrialRadius_pos hL j)
          (recentre 1 s z H) =
        rho K.D (recentre 1 (seedTrialRadius L j) (centre e)
          (recentre 1 s z H)) ∧
      siteNorm K.η K.E (centre e) (seedTrialRadius_pos hL j)
          (recentre 1 s z H) =
        rho K.E (recentre 1 (seedTrialRadius L j) (centre e)
          (recentre 1 s z H)))
    (hprimaryRatio :
      |Real.log (scaleS d K.η 1 s z H / scaleS d K.ξ 1 s z H)| ≤ v / 20)
    (hτ : |K.η - K.ξ| ≤ τ)
    (hτtrial :
      τ ≤ v / (20 * (Real.sqrt (2 * d) + Kpin) *
        (1 + ∑ i ∈ Finset.range Ntr, |Real.log (seedTrialRadius L i)| + 3)))
    (hv : v ≤ 1)
    (hGLength : (rho K.D H).IsLength)
    (hsource : Q11SourceGood (rho K.D H) U0 R Hgl σgl βgl)
    (hR : 16 ≤ R) (hHgl : 1 ≤ Hgl)
    (hσgl : 0 < σgl) (hσgl1 : σgl ≤ 1)
    (hβgl : 1 ≤ βgl) (hmc : 0 < mc) (hA0 : 0 < A0)
    (hz : z ∈ ball (0 : Rd d) 3) (hs4 : s ≤ 1 / 4)
    (hΔ : 0 < Δ)
    (hΔmax : Δ ≤ min (1 / 4) (min (4 ^ βgl / (Hgl * A0)) (mc / Hgl)))
    (hscale : Δ ^ (2 : ℕ) ≤ s ∧ s ≤ Δ)
    (hexhaust : ∀ D' E' : ContMetric d,
      D'.IsLength → E'.IsLength → SiteRefs Hup sR Hlo b mc A0 D' →
      (∀ e : Edge, ∃ j : Fin Ntr,
        SeedFav H₀ σ₀ β₀ m M Hsd σsd
          (Real.exp 1 * q11TrialLambda d ξbar L Kpin Ntr) v
          D' E' (centre e) (L / 4 * (8 : ℝ)⁻¹ ^ ((j : ℕ) + 1))) →
      ∃ ℓ : K.cat.Label, K.cat.Source ℓ D' E') :
    (Δ ^ (2 * βgl + 1) ≤ countUnit K s z H ∧
      countUnit K s z H ≤ Δ ^ (-(2 * βgl + 1))) ∧
    ∃ ℓ : K.cat.Label,
      K.cat.Source ℓ (countSiteD K s z H) (countSiteE K s z H) := by
  have hS : 0 < countUnit K s z H := scaleS_pos d K.ξ 1 hs z H
  have hsiteRefs : SiteRefs Hup sR Hlo b mc A0
      (((rho K.D H).affine s hs.ne' z).smul (countUnit K s z H)⁻¹
        (inv_pos.mpr hS)) := by
    have href : SiteRefs Hup sR Hlo b mc A0 (countSiteD K s z H) := by
      simpa only [hprimary.1] using hsite.1
    have hmetric : countSiteD K s z H =
        ((rho K.D H).affine s hs.ne' z).smul (countUnit K s z H)⁻¹
          (inv_pos.mpr hS) := by
      rw [q11_countSiteD_eq_siteNorm K hs z H]
      rfl
    rw [hmetric] at href
    exact href
  have hunit := q11_site_unit_window hd hGLength hsource hR hHgl
    hσgl hσgl1 hβgl hmc (by linarith [hA0]) hz hs hs4 hS
    hsiteRefs hΔ hΔmax hscale
  refine ⟨hunit, ?_⟩
  apply q11_site_label_of_event (by omega : 2 ≤ d) K hξ hξbar hη hηbar hL hKpin Ntr
    centre H hs z hsite hprimary hlength hseed hprimaryRatio ?_ hv hexhaust
  intro e j
  exact q11_trial_ratio_bound (by omega : 2 ≤ d) hξ.le hη.le hL hKpin
    Ntr hτ hτtrial j (centre e) (recentre 1 s z H)
    (hsite.2.2 e (Finset.mem_univ e) j (Finset.mem_range.mpr j.isLt))

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/CatalogueFromCover.lean` -/

section

open Set Metric
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open HigherDimLFPP.DGZ (latPt)

open Classical in
theorem q11_catalogue_of_cover {d : ℕ} (hd : 2 ≤ d)
    (K : CountData d)
    {ξbar L Kpin v τ H₀ σ₀ β₀ m M Hsd σsd
      Hup sR Hlo b mc A0 U0 R Hgl σgl βgl Δ V w : ℝ}
    (hξ : 0 < K.ξ) (hξbar : K.ξ ≤ ξbar)
    (hη : 0 < K.η) (hηbar : K.η ≤ ξbar)
    (hL : 0 < L) (hKpin : 0 ≤ Kpin) (Ntr : ℕ)
    {Edge : Type} [Fintype Edge] (centre : Edge → Rd d)
    (H : DistRd d)
    (hGLength : (rho K.D H).IsLength)
    (hgeod : ∃ γ, IsConstSpeedGeod (rho K.D H) K.x K.y γ)
    (hsource : Q11SourceGood (rho K.D H) U0 R Hgl σgl βgl)
    (hR : 16 ≤ R) (hHgl : 1 ≤ Hgl)
    (hσgl : 0 < σgl) (hσgl1 : σgl ≤ 1)
    (hβgl : 1 ≤ βgl) (hmc : 0 < mc) (hA0 : 0 < A0)
    (hv : v ≤ 1)
    (hτ : |K.η - K.ξ| ≤ τ)
    (hτtrial :
      τ ≤ v / (20 * (Real.sqrt (2 * d) + Kpin) *
        (1 + ∑ i ∈ Finset.range Ntr, |Real.log (seedTrialRadius L i)| + 3)))
    (hΔ : 0 < Δ) (hΔ1 : Δ ≤ 1 / 4)
    (hΔw : Δ ≤ w / 1000) (hw : 0 < w) (hw1 : w ≤ 1)
    (hΔmax : Δ ≤ min (1 / 4)
      (min (4 ^ βgl / (Hgl * A0)) (mc / Hgl)))
    (hV : 0 ≤ V)
    (hT : ∀ k ∈ p4_fullScales V,
      Δ ^ (2 : ℕ) ≤ p4_radius k ∧ p4_radius k ≤ Δ)
    {ncap : ℕ} (hncap : 2 * V ≤ (ncap : ℝ))
    {nsite : ℕ} (hnsite : 0 < nsite)
    (hm : 0 < Nat.floor (w / (80 * Δ)))
    (hcount :
      (q11ClassSet d V Δ (2 * βgl + 1)).card * nsite ≤
        Nat.floor (w / (80 * Δ)))
    (hx : K.x ∈ closedBall (0 : Rd d) 2)
    (hy : K.y ∈ closedBall (0 : Rd d) 2)
    (hxy : w / 2 ≤ ‖K.x - K.y‖)
    (hcover : ∀ q ∈ closedBall (0 : Rd d) 3,
      ∃ k ∈ p4_fullScales V, ∃ j : Fin d → ℤ,
        ‖q - latPt ((1 / (20 * Real.sqrt d)) * p4_radius k) j‖ <
          p4_radius k / 10 ∧
        recentre 1 (p4_radius k)
          (latPt ((1 / (20 * Real.sqrt d)) * p4_radius k) j) H ∈
          siteEvent K.D K.E (Finset.univ : Finset Edge) centre L Ntr v
            H₀ σ₀ β₀ m M Hsd σsd Hup sR Hlo b mc A0 Kpin)
    (hscaling : ∀ p ∈ gridPairs d 2 (1 / (20 * Real.sqrt d)) ncap 4,
        (countSiteD K p.1 p.2 H = rho K.D (recentre 1 p.1 p.2 H) ∧
         (∃ hratio : 0 < scaleS d K.η 1 p.1 p.2 H /
             scaleS d K.ξ 1 p.1 p.2 H,
           countSiteE K p.1 p.2 H =
             (rho K.E (recentre 1 p.1 p.2 H)).smul
               (scaleS d K.η 1 p.1 p.2 H / scaleS d K.ξ 1 p.1 p.2 H)
               hratio) ∧
         (countSiteD K p.1 p.2 H).IsLength ∧
         (countSiteE K p.1 p.2 H).IsLength) ∧
        ∀ e : Edge, ∀ j : Fin Ntr,
          siteNorm K.ξ K.D (centre e) (seedTrialRadius_pos hL j)
              (recentre 1 p.1 p.2 H) =
            rho K.D (recentre 1 (seedTrialRadius L j) (centre e)
              (recentre 1 p.1 p.2 H)) ∧
          siteNorm K.η K.E (centre e) (seedTrialRadius_pos hL j)
              (recentre 1 p.1 p.2 H) =
            rho K.E (recentre 1 (seedTrialRadius L j) (centre e)
              (recentre 1 p.1 p.2 H)))
    (hprimaryRatio : ∀ p ∈ gridPairs d 2 (1 / (20 * Real.sqrt d)) ncap 4,
      |Real.log (scaleS d K.η 1 p.1 p.2 H /
        scaleS d K.ξ 1 p.1 p.2 H)| ≤ v / 20)
    (hexhaust : ∀ D' E' : ContMetric d,
      D'.IsLength → E'.IsLength → SiteRefs Hup sR Hlo b mc A0 D' →
      (∀ e : Edge, ∃ j : Fin Ntr,
        SeedFav H₀ σ₀ β₀ m M Hsd σsd
          (Real.exp 1 * q11TrialLambda d ξbar L Kpin Ntr) v
          D' E' (centre e) (L / 4 * (8 : ℝ)⁻¹ ^ ((j : ℕ) + 1))) →
      ∃ ℓ : K.cat.Label, K.cat.Source ℓ D' E') :
    ∃ cl ∈ q11ClassSet d V Δ (2 * βgl + 1),
      let 𝔆 := q11Catalogue d (p4_radius cl.1) cl.2.1 cl.2.2 K.x K.y
      𝔆.Valid K.x K.y ∧
      nsite ≤ (𝔆.Z.filter fun z => IsEligible K 𝔆 z H).card ∧
      (𝔆.Z.card : ℝ) ≤
        (160 * Real.sqrt d + 5) ^ d * Δ ^ (-(2 * (d : ℝ))) := by
  classical
  let P : ℝ → Rd d := q9Path K.D K.x K.y H
  have hP : ContinuousOn P (Icc (0 : ℝ) 1) :=
    (continuous_q9Path K.D K.x K.y H).continuousOn
  obtain ⟨hP0, hP1, -⟩ := q9Path_spec hgeod
  obtain ⟨c, r, k, j, t, hinj, hsupply⟩ :=
    q11_supplied_sites_near (by omega : 2 ≤ d) P hP hP0 hP1
      hw hw1 hΔ hΔw hx hy hxy (p4_fullScales V) hT H _ hcover
  have hki (i : Fin (Nat.floor (w / (80 * Δ)))) : k i ∈ p4_fullScales V := by
    rcases hsupply i with ⟨_, _, _, hki, _, _, _, _, _, _⟩
    exact hki
  have hri (i : Fin (Nat.floor (w / (80 * Δ)))) : r i = p4_radius (k i) := by
    rcases hsupply i with ⟨_, _, hri, _, _, _, _, _, _, _⟩
    exact hri
  have hci (i : Fin (Nat.floor (w / (80 * Δ)))) :
      c i = latPt (r i / (20 * Real.sqrt d)) (j i) := by
    rcases hsupply i with ⟨_, _, _, _, hci, _, _, _, _, _⟩
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hci
  have hgeom (i : Fin (Nat.floor (w / (80 * Δ)))) :
      closedBall (c i) (4 * r i) ⊆ ball (0 : Rd d) 4 ∧
      K.x ∉ closedBall (c i) (4 * r i) ∧
      K.y ∉ closedBall (c i) (4 * r i) := by
    rcases hsupply i with ⟨_, _, _, _, _, _, _, hbox, hxavoid, hyavoid⟩
    exact ⟨hbox, hxavoid, hyavoid⟩
  have hrange (i : Fin (Nat.floor (w / (80 * Δ)))) :
      Δ ^ (2 : ℕ) ≤ r i ∧ r i ≤ Δ := by
    rw [hri i]
    exact hT (k i) (hki i)
  have helig (i : Fin (Nat.floor (w / (80 * Δ)))) :
      (Δ ^ (2 * βgl + 1) ≤ countUnit K (r i) (c i) H ∧
        countUnit K (r i) (c i) H ≤ Δ ^ (-(2 * βgl + 1))) ∧
      ∃ ℓ : K.cat.Label,
        K.cat.Source ℓ (countSiteD K (r i) (c i) H)
          (countSiteE K (r i) (c i) H) := by
    obtain ⟨_, _, _, _, _, hsite, hz3, _, _, _⟩ := hsupply i
    have hrpos : 0 < r i := lt_of_lt_of_le (pow_pos hΔ _) (hrange i).1
    have hpgrid : (r i, c i) ∈
        gridPairs d 2 (1 / (20 * Real.sqrt d)) ncap 4 := by
      have hcraw : c i = latPt ((1 / (20 * Real.sqrt d)) * p4_radius (k i)) (j i) := by
        rw [← hri i]
        simpa only [one_div, div_eq_mul_inv, one_mul, mul_comm] using hci i
      have hnorm : ‖c i‖ ≤ 4 := by
        have hh : ‖c i‖ < 3 := by simpa only [mem_ball, dist_zero_right] using hz3
        linarith
      rw [hri i]
      exact q11_primary_grid_mem hV hncap (hki i) hcraw hnorm
    obtain ⟨⟨hD, hE, hLd, hLe⟩, hseed⟩ := hscaling (r i, c i) hpgrid
    have hprimary : countSiteD K (r i) (c i) H =
        rho K.D (recentre 1 (r i) (c i) H) ∧
        ∃ hc : 0 < scaleS d K.η 1 (r i) (c i) H /
            scaleS d K.ξ 1 (r i) (c i) H,
          countSiteE K (r i) (c i) H =
            (rho K.E (recentre 1 (r i) (c i) H)).smul
              (scaleS d K.η 1 (r i) (c i) H /
                scaleS d K.ξ 1 (r i) (c i) H) hc := by
      simpa only using And.intro hD hE
    have hseed' : ∀ e : Edge, ∀ j : Fin Ntr,
        siteNorm K.ξ K.D (centre e) (seedTrialRadius_pos hL j)
            (recentre 1 (r i) (c i) H) =
          rho K.D (recentre 1 (seedTrialRadius L j) (centre e)
            (recentre 1 (r i) (c i) H)) ∧
        siteNorm K.η K.E (centre e) (seedTrialRadius_pos hL j)
            (recentre 1 (r i) (c i) H) =
          rho K.E (recentre 1 (seedTrialRadius L j) (centre e)
            (recentre 1 (r i) (c i) H)) := by
      simpa only using hseed
    have hs4 : r i ≤ 1 / 4 := (hrange i).2.trans hΔ1
    exact q11_supplied_site_eligible hd K hξ hξbar hη hηbar hL hKpin
      Ntr centre H hrpos (c i) hsite hprimary ⟨hLd, hLe⟩ hseed'
      (hprimaryRatio (r i, c i) hpgrid) hτ hτtrial hv hGLength hsource
      hR hHgl hσgl hσgl1 hβgl hmc hA0 hz3 hs4 hΔ hΔmax (hrange i)
      hexhaust
  have hvisit (i : Fin (Nat.floor (w / (80 * Δ)))) :
      ∃ u ∈ Icc (0 : ℝ) 1,
        q9Path K.D K.x K.y H u ∈ ball (c i) (r i / 10) := by
    rcases hsupply i with ⟨hti, hq, _, _, _, _, _, _, _, _⟩
    exact ⟨t i, hti, hq⟩
  exact q11_sites_to_catalogue (by omega : 1 ≤ d) hm hΔ (by linarith)
    hnsite hcount K H c r k j hinj hki hri hci hgeom hrange
    (fun i => (helig i).1) (fun i => (helig i).2) hvisit

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/CatalogueProb.lean` -/

section

open Set Metric MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

theorem q11_catalogue_prob {d : ℕ} (hd : 2 ≤ d)
    {ξbar a v V Δ θ d0 Cb μ U0 Rsrc mc Hlo dsep A45 k45 : ℝ}
    (hξbar : 0 < ξbar) (hQbar : Real.sqrt (2 * d) < distExp d ξbar)
    (ha : 0 < a) (haξ : a ≤ ξbar)
    (hv : 0 < v)
    (hU0 : 0 < U0) (hdsep : 0 < dsep)
    (hΔ : 0 < Δ) (hΔ1 : Δ < 1)
    (hT : ∀ k ∈ p4_fullScales V,
      Δ ^ (2 : ℕ) ≤ p4_radius k ∧ p4_radius k ≤ Δ)
    (hdepth : polyB A45 k45 a⁻¹ v⁻¹ ≤ Real.log Δ⁻¹)
    (cat : SiteCatalogue d)
    (hP : Prop45Concl cat θ mc Hlo d0 Cb μ U0 Rsrc
      ((160 * Real.sqrt d + 5) ^ d) (2 * (d : ℝ)) 4
      (4 * min (1 / 4) (dsep / (8 * U0))) A45 k45 v)
    {ξ η : ℝ} (hξ : ξ ∈ Icc a ξbar) (hη : η ∈ Icc a ξbar)
    (hdrift : |η - ξ| * (ξ⁻¹ * Real.log θ⁻¹) ≤ v / 100)
    {D E : DistRd d → ContMetric d}
    (hD : IsStrongExpMetric d ξ (distExp d ξ) D)
    (hE : IsStrongExpMetric d η (distExp d η) E)
    {c : ℝ} (hc : c ∈ Icc (1 + 20 * v) Cb)
    {x y : Rd d} (hxy : x ≠ y)
    (hx : x ∈ closedBall (0 : Rd d) 2)
    (hy : y ∈ closedBall (0 : Rd d) 2)
    {K0 cseed εloc : ℝ} (hcseed : 0 ≤ cseed)
    (hcseedCert : cseed ≤ θ * d0 / 2)
    (hεloc : 0 ≤ εloc)
    (hεsmall : εloc ≤ q11Error v cseed Δ K0 U0 dsep)
    {cl : ℕ × (Fin d → ℤ) × ℤ}
    (hcl : cl ∈ q11ClassSet d V Δ K0) :
    let gΔ := q11GainDelta v cseed Δ K0 U0
    let K := prop45Data cat D E ξ η θ mc Hlo x y c gΔ εloc U0 Rsrc Δ
    let 𝔆 := q11Catalogue d (p4_radius cl.1) cl.2.1 cl.2.2 x y
    pinLaw d 10 (countEventB K 𝔆) ≤ ENNReal.ofReal (Δ ^ (2 * μ + 2)) := by
  let gΔ : ℝ := q11GainDelta v cseed Δ K0 U0
  let K : CountData d := prop45Data cat D E ξ η θ mc Hlo x y c gΔ εloc U0 Rsrc Δ
  let 𝔆 : Catalogue d := q11Catalogue d (p4_radius cl.1) cl.2.1 cl.2.2 x y
  have hk : cl.1 ∈ p4_fullScales V := (Finset.mem_product.mp hcl).1
  have hrange := hT cl.1 hk
  have hr : 0 < p4_radius cl.1 := lt_of_lt_of_le (pow_pos hΔ _) hrange.1
  have hvalid : 𝔆.Valid x y :=
    q11_catalogue_valid (by omega : 1 ≤ d) hr (hrange.2.trans hΔ1.le)
      cl.2.1 cl.2.2 x y
  have hcard : (𝔆.Z.card : ℝ) ≤
      (160 * Real.sqrt d + 5) ^ d * Δ ^ (-(2 * (d : ℝ))) :=
    q11_catalogue_card_for_prop45 (by omega : 1 ≤ d) hΔ hΔ1.le
      hrange.1 cl.2.1 cl.2.2 x y
  have hbud := q11_catalogue_budget (d := d) (V := V) (K0 := K0)
    hΔ hv.le hcseed hU0 hdsep hcl
  have hQ : 0 ≤ 𝔆.Q := by dsimp [𝔆, q11Catalogue]; positivity
  have hgainCert : gΔ * U0 ≤ 4 * v * (θ * d0 / 2) * 𝔆.Q := by
    have hh := mul_le_mul_of_nonneg_right hcseedCert (by positivity : 0 ≤ 4 * v * 𝔆.Q)
    have heq1 : 4 * v * cseed * 𝔆.Q = cseed * (4 * v * 𝔆.Q) := by ring
    have heq2 : 4 * v * (θ * d0 / 2) * 𝔆.Q =
        (θ * d0 / 2) * (4 * v * 𝔆.Q) := by ring
    rw [← heq1, ← heq2] at hh
    exact hbud.1.trans hh
  have herrCert : εloc ≤
      (4 * min (1 / 4) (dsep / (8 * U0))) * v * (θ * d0 / 2) * 𝔆.Q := by
    have hh := mul_le_mul_of_nonneg_right hcseedCert
      (by positivity : 0 ≤ (4 * min (1 / 4) (dsep / (8 * U0))) * v * 𝔆.Q)
    have heq1 : (4 * min (1 / 4) (dsep / (8 * U0))) * v * cseed * 𝔆.Q =
        cseed * ((4 * min (1 / 4) (dsep / (8 * U0))) * v * 𝔆.Q) := by ring
    have heq2 : (4 * min (1 / 4) (dsep / (8 * U0))) * v * (θ * d0 / 2) * 𝔆.Q =
        (θ * d0 / 2) * ((4 * min (1 / 4) (dsep / (8 * U0))) * v * 𝔆.Q) := by ring
    rw [← heq1, ← heq2] at hh
    exact (hεsmall.trans hbud.2.1).trans hh
  change pinLaw d 10 (countEventB K 𝔆) ≤ ENNReal.ofReal (Δ ^ (2 * μ + 2))
  exact hP ξbar a hξbar hQbar ha haξ ξ η D E hξ hη hdrift hD hE
    c Δ gΔ εloc hc ⟨hΔ, hΔ1⟩ hdepth
    (by dsimp [gΔ, q11GainDelta]; positivity)
    hεloc x y hxy hx hy 𝔆 hvalid hcard hgainCert herrCert

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/CapGrid.lean` -/

section

open MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- The standard grid cap specializes to every possible full-scale primary
site, with a depth index at most `3V+4`. -/
theorem q11_primary_cap_grid {d : ℕ} (hd : 2 ≤ d) :
    ∃ Ccap C c : ℝ, 0 < Ccap ∧ 0 < C ∧ 0 < c ∧
      ∀ V : ℝ, 1 ≤ V →
        let n := ⌈3 * V⌉₊ + 3
        2 * V ≤ (n : ℝ) ∧ (n : ℝ) ≤ 3 * V + 4 ∧
        pinLaw d 10 {g | ∃ p ∈ gridPairs d 2 (1 / (20 * Real.sqrt d)) n 4,
          Ccap * n < |sphereAvg g p.1 p.2|} ≤
          ENNReal.ofReal (C * Real.exp (-c * n)) ∧
        (∀ g : DistRd d,
          (∀ p ∈ gridPairs d 2 (1 / (20 * Real.sqrt d)) n 4,
            |sphereAvg g p.1 p.2| ≤ Ccap * n) →
          ∀ ξ η : ℝ, 0 ≤ ξ → 0 ≤ η →
          ∀ p ∈ gridPairs d 2 (1 / (20 * Real.sqrt d)) n 4,
            |Real.log (scaleS d η 1 p.1 p.2 g /
              scaleS d ξ 1 p.1 p.2 g)| ≤
              (Real.sqrt (2 * d) + Ccap) * |η - ξ| * n) := by
  have hd0 : (0 : ℝ) < d := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (by omega : 1 ≤ d))
  have hκ : 0 < 1 / (20 * Real.sqrt d) := by positivity
  obtain ⟨Ccap, C, c, hcap, hC, hc, hgrid⟩ :=
    lemma22 (by omega : 2 ≤ d)
      (lam := 2) (κ := 1 / (20 * Real.sqrt d)) (c₀ := 1)
      (s := 1) (s₀ := 10)
      (by norm_num) hκ (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  refine ⟨Ccap, C, c, hcap, hC, hc, fun V hV => ?_⟩
  let n : ℕ := ⌈3 * V⌉₊ + 3
  have hV0 : 0 ≤ 3 * V := by linarith
  have hnlo : 3 * V + 3 ≤ (n : ℝ) := by
    dsimp [n]
    have hceil : 3 * V ≤ (⌈3 * V⌉₊ : ℝ) := Nat.le_ceil (3 * V)
    push_cast
    linarith
  have hnhi : (n : ℝ) ≤ 3 * V + 4 := by
    dsimp [n]
    have := (Nat.ceil_lt_add_one hV0).le
    push_cast
    linarith
  have hn1 : 1 ≤ n := by dsimp [n]; omega
  have hlog : Real.log (1 + (4 : ℝ)) ≤ (n : ℝ) := by
    have hh : Real.log (5 : ℝ) ≤ 5 := Real.log_le_self (by norm_num)
    have hn : (6 : ℝ) ≤ n := by linarith [hnlo, hV]
    norm_num at ⊢
    linarith
  have hmain := hgrid (n := n) (W := 4) hn1 (by norm_num) (by simpa using hlog)
  simp only [one_mul] at hmain
  exact ⟨by linarith, hnhi, hmain.1, hmain.2⟩

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/SiteFixed.lean` -/

section

open Set Metric MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd)

/-- Select the site references and trial-base constants before any edge
geometry is fixed; only the finite trial count and cap are selected later. -/
theorem q11_site_fixed_exists {d : ℕ} (hd : 2 ≤ d) {ξbar p : ℝ}
    (hU : ∀ s ∈ Icc (1 : ℝ) 10, UniformEstimates d ξbar s)
    (hp : 0 < p) : Nonempty (Q11SiteFixed d ξbar p) := by
  let p4 : ℝ := p / 4
  have hp4 : 0 < p4 := by dsimp [p4]; positivity
  obtain ⟨Hup, sR, Hlo, b, mc, A0,
    hHup, hsR, hsR1, hHlo, hb, hmc, hA0, href⟩ :=
    siteRefs_prob (by omega : 2 ≤ d) (hU 1 (by norm_num)) hp4
  obtain ⟨pstar, vbase, C4, c4, H0, σ0, β0, m, M, Hsd, σsd, K,
    hpstar, hpstar1, hvbase, hvbase1, hC4, hc4, hσ0, hσ01,
    hβ0, hm, hmM, hH0, hHsd, hσsd, hσsd1, hK, htrials⟩ :=
    seedTrials_prob (by omega : 2 ≤ d) hU
  refine ⟨{
    Hup := Hup, sR := sR, Hlo := Hlo, b := b, mc := mc, A0 := A0,
    H0 := H0, σ0 := σ0, β0 := β0, m := m, M := M,
    Hsd := Hsd, σsd := σsd, vbase := vbase, C4 := C4, c4 := c4,
    hHup := hHup, hsR := hsR, hsR1 := hsR1, hHlo := hHlo,
    hb := hb, hmc := hmc, hA0 := hA0, hH0 := hH0,
    hσ0 := hσ0, hσ01 := hσ01, hβ0 := hβ0, hm := hm,
    hmM := hmM, hHsd := hHsd, hσsd := hσsd,
    hσsd1 := hσsd1, hvbase := hvbase, hvbase1 := hvbase1,
    hC4 := hC4, hc4 := hc4, select := ?_ }⟩
  intro Edge instEdge centre L hL hbox
  obtain ⟨Ntr, htrial⟩ := htrials (Finset.univ : Finset Edge) centre hp4 hL
  obtain ⟨Kpin, hKpin, hpin⟩ :=
    sitePinCap_trials_prob (by omega : 2 ≤ d)
      (Finset.univ : Finset Edge) centre hL Ntr hp4
  refine ⟨Ntr, Kpin, hKpin, ?_⟩
  intro ξ hξ η hη D E hD hE v hv hvbase' hτ
  have href' := (href ξ hξ D hD).1
  have htrial' := htrial ξ hξ η hη D E hD hE v hv hvbase' hτ
  have hprob := siteEvent_prob_of_bounds D E (Finset.univ : Finset Edge)
    centre L Ntr v H0 σ0 β0 m M Hsd σsd Hup sR Hlo b mc A0 Kpin p
    hp.le href' htrial' hpin
  have hlocal := siteEvent_aeEventIn
    (v := v) (H₀ := H0) (σ₀ := σ0) (β₀ := β0) (m := m) (M := M)
    (Hsd := Hsd) (σsd := σsd) (Hup := Hup) (σ := sR)
    (Hlo := Hlo) (β := b) (mc := mc) (A0 := A0) (Kpin := Kpin)
    (by omega : 2 ≤ d)
    hξ.1 hη.1 hD hE (Finset.univ : Finset Edge) centre hL
    (fun e _ => hbox e) Ntr (show 0 ≤ Hsd by linarith) hσsd.le
    (show 0 ≤ Hup by linarith) hsR.le
  exact ⟨hprob, hlocal⟩

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/Barrier.lean` -/

section

open Set Metric MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd e₁)
open scoped ENNReal

/-- The uniform inverse crossing moment and relative escape estimate give an
absolute barrier beyond a deterministic radius. -/
theorem q11_barrier_prob {d : ℕ} (hd : 2 ≤ d) {ξbar s M ε : ℝ}
    (hs : 0 < s) (hM : 0 < M) (hε : 0 < ε)
    (hU : UniformEstimates d ξbar s) :
    ∃ S : ℝ, 4 ≤ S ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξbar, ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
          pinLaw d s {g | ¬ ENNReal.ofReal (8 * M) <
            setDistIn (rho D g) univ (sphere 0 8) (sphere 0 (4 * S))} ≤
              ENNReal.ofReal ε := by
  obtain ⟨Kinv, hKinv, hsmall⟩ := q11_small_distance_prob (by omega) hs hU
  let u : ℝ := ε / (2 * Kinv)
  have hu : 0 < u := by dsimp [u]; positivity
  let K : ℝ := max 1 (8 * M / u)
  have hK : 1 ≤ K := le_max_left _ _
  have hK' : 8 * M / u ≤ K := le_max_right _ _
  obtain ⟨pesc, hpesc, hesc⟩ := hU.escape
  obtain ⟨CK, hCK⟩ := hesc K hK
  let C' : ℝ := max CK 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let S : ℝ := max 4 ((2 * C' / ε) ^ pesc⁻¹)
  have hS4 : 4 ≤ S := le_max_left _ _
  have hS : 0 < S := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) hS4
  have hCS : CK * S ^ (-pesc) ≤ ε / 2 := by
    have hpow : 2 * C' / ε ≤ S ^ pesc := by
      calc 2 * C' / ε = ((2 * C' / ε) ^ pesc⁻¹) ^ pesc :=
            (Real.rpow_inv_rpow (by positivity) hpesc.ne').symm
        _ ≤ S ^ pesc := Real.rpow_le_rpow (by positivity) (le_max_right _ _) hpesc.le
    have hpoly : C' / S ^ pesc ≤ ε / 2 := by
      rw [div_le_iff₀ (Real.rpow_pos_of_pos hS pesc)]
      rw [div_le_iff₀ hε] at hpow
      nlinarith only [hpow]
    calc CK * S ^ (-pesc) ≤ C' * S ^ (-pesc) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hS.le _)
      _ = C' / S ^ pesc := by rw [Real.rpow_neg hS.le]; ring
      _ ≤ ε / 2 := hpoly
  refine ⟨S, hS4, ?_⟩
  intro ξ hξ D hD
  let Bsmall : Set (DistRd d) := {g | (rho D g).1 (0, e₁ d) < u}
  let Besc : Set (DistRd d) := {g | ¬ ENNReal.ofReal K *
    diamIn (rho D g) (ball 0 8) (ball 0 4) <
      setDistIn (rho D g) univ (sphere 0 8) (sphere 0 (4 * S))}
  have hsub : {g | ¬ ENNReal.ofReal (8 * M) <
      setDistIn (rho D g) univ (sphere 0 8) (sphere 0 (4 * S))} ⊆
      Bsmall ∪ Besc := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hunit : u ≤ (rho D g).1 (0, e₁ d) := le_of_not_gt hnot.1
    exact hg (q11_escape_barrier (by omega) (rho D g) hu hM.le hK' hunit
      (not_not.mp hnot.2))
  have hsmall' : pinLaw d s Bsmall ≤ ENNReal.ofReal (ε / 2) := by
    have h := hsmall ξ hξ D hD u hu
    convert h using 1
    dsimp [u]
    field_simp
  have hesc' : pinLaw d s Besc ≤ ENNReal.ofReal (ε / 2) := by
    have h := (hCK ξ hξ D hD 4 S (by norm_num) hS4).trans
      (ENNReal.ofReal_le_ofReal hCS)
    simpa only [Besc, show (2 : ℝ) * 4 = 8 by norm_num, mul_comm S 4] using h
  calc
    pinLaw d s {g | ¬ ENNReal.ofReal (8 * M) <
      setDistIn (rho D g) univ (sphere 0 8) (sphere 0 (4 * S))}
        ≤ pinLaw d s (Bsmall ∪ Besc) := measure_mono hsub
    _ ≤ pinLaw d s Bsmall + pinLaw d s Besc := measure_union_le _ _
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := add_le_add hsmall' hesc'
    _ = ENNReal.ofReal ε := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end

/-! ### Fork of `HigherDimLQGContinuity/Improve/SourceGood.lean` -/

section

open Set Metric MeasureTheory
open HigherDimLQGMetric
open HigherDimLFPP (Rd)
open scoped ENNReal

/-- Lemma 2.1 supplies all fixed source geometry with uniformly small
failure probability. -/
theorem q11_source_good_prob {d : ℕ} (hd : 2 ≤ d) {ξbar : ℝ}
    (hU : UniformEstimates d ξbar 10) {pt : ℝ} (hpt : 0 < pt) :
    ∃ U0 R H σ β : ℝ,
      1 ≤ U0 ∧ 16 ≤ R ∧ 1 ≤ H ∧ 0 < σ ∧ σ < 1 ∧ 1 < β ∧
      ∀ ξ ∈ Ioc (0 : ℝ) ξbar, ∀ D : DistRd d → ContMetric d,
        IsStrongExpMetric d ξ (distExp d ξ) D →
          pinLaw d 10 {g | ¬ Q11SourceGood (rho D g) U0 R H σ β} ≤
            ENNReal.ofReal (pt / 8) := by
  let δ : ℝ := pt / 32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨M, hM, hdiam⟩ := q11_diameter_prob (by omega : 2 ≤ d)
    (by norm_num : (0 : ℝ) < 10) hδ hU
  let U0 : ℝ := max 1 (4 * M)
  have hU01 : 1 ≤ U0 := le_max_left _ _
  have hU0 : 0 < U0 := lt_of_lt_of_le one_pos hU01
  have hMU : M ≤ U0 / 4 := by
    have h := le_max_right (1 : ℝ) (4 * M)
    dsimp [U0]
    linarith
  obtain ⟨S, hS, hbarrier⟩ := q11_barrier_prob hd
    (by norm_num : (0 : ℝ) < 10) (show 0 < U0 / 4 by positivity) hδ hU
  let R : ℝ := 4 * S
  have hR : 16 ≤ R := by dsimp [R]; linarith
  have hR1 : 1 ≤ R + 1 := by linarith
  obtain ⟨H, σ, β, hH, hσ, hσ1, hβ, henv⟩ :=
    q11_envelope_prob hR1 hδ hU
  refine ⟨U0, R, H, σ, β, hU01, hR, hH, hσ, hσ1, hβ, ?_⟩
  intro ξ hξ D hD
  let Bdiam : Set (DistRd d) := {g | ¬ diamIn (rho D g) (ball 0 9)
    (closedBall (0 : Rd d) 8) ≤ ENNReal.ofReal M}
  let Bbarrier : Set (DistRd d) := {g | ¬ ENNReal.ofReal (2 * U0) <
    setDistIn (rho D g) univ (sphere 0 8) (sphere 0 R)}
  let Benv : Set (DistRd d) := {g | ¬ ((∀ z ∈ closedBall (0 : Rd d) (R + 1),
      ∀ r ∈ Ioc (0 : ℝ) 1,
        diamIn (rho D g) (ball z (2 * r)) (ball z r) ≤ ENNReal.ofReal (H * r ^ σ)) ∧
    (∀ x ∈ closedBall (0 : Rd d) (R + 1), ∀ y ∈ closedBall (0 : Rd d) (R + 1),
      H⁻¹ * ‖x - y‖ ^ β ≤ (rho D g).1 (x, y)))}
  have hsub : {g | ¬ Q11SourceGood (rho D g) U0 R H σ β} ⊆
      Bdiam ∪ Bbarrier ∪ Benv := by
    intro g hg
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    obtain ⟨⟨hBd, hBb⟩, hBe⟩ := hnot
    apply hg
    refine ⟨?_, not_not.mp hBb, ?_, ?_⟩
    · exact (not_not.mp hBd).trans (ENNReal.ofReal_le_ofReal hMU)
    · exact (not_not.mp hBe).1
    · exact (not_not.mp hBe).2
  have hdiam' : pinLaw d 10 Bdiam ≤ ENNReal.ofReal δ := hdiam ξ hξ D hD
  have hbarrier' : pinLaw d 10 Bbarrier ≤ ENNReal.ofReal δ := by
    have h := hbarrier ξ hξ D hD
    simpa only [Bbarrier, R, show (8 : ℝ) * (U0 / 4) = 2 * U0 by ring,
      mul_comm S 4] using h
  have henv' : pinLaw d 10 Benv ≤ ENNReal.ofReal δ := henv ξ hξ D hD
  calc
    pinLaw d 10 {g | ¬ Q11SourceGood (rho D g) U0 R H σ β}
        ≤ pinLaw d 10 (Bdiam ∪ Bbarrier ∪ Benv) := measure_mono hsub
    _ ≤ pinLaw d 10 Bdiam + pinLaw d 10 Bbarrier + pinLaw d 10 Benv := by
          exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ ≤ ENNReal.ofReal δ + ENNReal.ofReal δ + ENNReal.ofReal δ := by
          exact add_le_add (add_le_add hdiam' hbarrier') henv'
    _ ≤ ENNReal.ofReal (pt / 8) := by
      rw [← ENNReal.ofReal_add hδ.le hδ.le, ← ENNReal.ofReal_add (by positivity) hδ.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp [δ]
      linarith

end

end SmallParameterAllDim.R2.Gen
