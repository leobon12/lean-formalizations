import ChargeContinuity.R4Core
import ChargeContinuity.R4Pin

/-!
# Deletion, (7.7)

`main : Skel.StR4 d`, for `2 ≤ d`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Topology MeasureTheory PositiveQMetric StrongConfluence
open NonposCharge (Setup intDist weylMet)
open ChargeContinuity.Skel
open scoped ENNReal

namespace ChargeContinuity.R4

/-- **`StR4`** -/
theorem main {d : ℕ} [NeZero d] (hd : 2 ≤ d) : Skel.StR4 d := by
  intro K
  refine ⟨1, 1, one_pos, one_pos, fun χ a b => ⟨0, fun D β θ R hW wB Pw pw η _ _ φ => ?_⟩⟩
  obtain ⟨b₁, hb₁, H⟩ := ae_env hd hW.fam b hW.pos
  refine ⟨b₁, fun w₀ p hp hw t ht s _ Ω _ μ S => ?_⟩
  filter_upwards [H t ht S] with ω ⟨hreg, ⟨m, hm, hlow⟩, hweyl⟩
  intro F v bv lam M ρ r u 𝓛 P u₁ u₂ 𝒮 lab _ _ hbv hlam hL hA hg hr hrρ hρ hu hP hc hU hLeg hS
  have hsit : Sit r 𝒮 lab :=
    { pos := hr
      small := by linarith
      shell := fun z hz => by obtain ⟨σ, -, -, h1, -⟩ := (hS z hz).2; exact h1.shell
      apart := fun z hz z' hz' hne => by linarith [(hLeg z hz z' hz' hne).1]
      support := fun z hz => hL.support _ (hS z hz).1 }
  have h : Env (dm D t (S.h ω)) (dm D s (S.h ω)) w₀ p b₁ m t F v bv lam ρ r u P u₁ u₂ 𝒮 lab :=
    { sit := hsit
      weight := hw
      reg := by rw [dm_zero]; exact hreg
      weyl := fun Z hZ => by rw [dm_zero]; exact hweyl _ fun x hx => hsit.supp hZ hx
      b_nonneg := hb₁.le
      b_lt := hp
      m_pos := hm
      low := by rw [dm_zero]; exact hlow
      t_nonneg := (hW.pos.trans_le ht.1).le
      bv_nonneg := hbv
      lam_pos := hlam
      lower := fun z hz x => hL.lower _ (hS z hz).1 t ht x
      upper := fun z hz x => hL.upper _ (hS z hz).1 t ht x
      A_nonneg := hA
      g_pos := hg
      rho_ge := hrρ
      rho_le := hρ
      u_pos := hu
      geo := by rw [dm_zero]; exact hP
      coll := hc
      cost := by rw [dm_zero]; exact hU
      legal := hLeg
      sup := fun z hz => (hS z hz).2 }
  have h1 := core h
  rw [dm_zero] at h1
  exact h1

end ChargeContinuity.R4
