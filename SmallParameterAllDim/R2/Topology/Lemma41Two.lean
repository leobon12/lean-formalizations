import HigherDimLQGContinuity.Topology.Polygonal
import QuantumZipper.Proofs.Complex.TopoJaniszewski

/-!
# Planar Lemma 4.1′ (packet RB-L41, route R2, ruling D14)

HigherDimLQGContinuity's Lemma 4.1′ (`HigherDimLQGContinuity.Topology.lemma41_clearance_explicit`,
`Topology/Clearance.lean`, and its polygonal box form `lemma41_polygonal_explicit`,
`Topology/Polygonal.lean`) is stated and proved there for `d ≥ 3`: the bisection step uses that
loops in a convex set minus a closed ball are contractible, which is false in `ℝ²`
(`blueprint/RB.md` §2 item 5). This file proves the same conclusions for `d = 2`.

**Route.** The bisection over the junction sets `S_J = junctionSet γ m r ρ J` (dimension-free,
`Topology/Junction.lean`) is run in the **whole plane**: `x, y` are joined in `S_Jᶜ` for every
dyadic `J` of level `k ≤ m` (`joinedIn_compl_junctionSet_two`). Leaves: `S_J` lies in a closed ball
avoided by `x, y`, whose complement is path connected (`joinedIn_convex_diff_closedBall` with
`Ω = univ`, `2 ≤ d`). Step: `S_{[a,t]} ∩ S_{[t,b]} = B̄(γ t, ρ)` (`junctionSet_inter`) is connected,
so Janiszewski's theorem (`QuantumZipper.CA.Topo.janiszewski`, on `ℂ`, transported to `ℝ²` by the
isometry `Complex.orthonormalBasisOneI.repr`; `janiszewski_two`) joins `x, y` in
`(S_{[a,t]} ∪ S_{[t,b]})ᶜ ⊆ S_{[a,b]}ᶜ`. At the end the path in `S_{[0,1]}ᶜ` is pushed into
`Ω ∖ S_{[0,1]}` (`joinedIn_diff_of_joinedIn_compl`) by the nearest-point projection onto the closed
convex set `C = {w : B(w, ε) ⊆ Ω}`, which contains `x`, `y` and an `ε`-neighbourhood of the compact
set `S_{[0,1]} ⊆ Ω`; the projection is `1`-Lipschitz, fixes `C`, and sends `C`'s complement to the
boundary of `C`, hence never into `S_{[0,1]}`. The polygonal form is HDLC's proof verbatim.

**Main statements.**
* `lemma41_two` — HDLC's `lemma41_polygonal_explicit` at `d = 2` (same hypotheses minus `hd`, same
  conclusion with `d = 2`).
* `lemma41_clearance_explicit_two`, `lemma41_clearance_two`, `lemma41_polygonal_two` — the other
  three HDLC forms at `d = 2`.
* `lemma41_clearance_explicit_two_le`, `lemma41_polygonal_explicit_two_le`,
  `lemma41_polygonal_two_le` — drop-in replacements of the HDLC forms with `hd : 2 ≤ d` in place of
  `hd : 3 ≤ d` (dispatching to HDLC for `d ≥ 3`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Set Metric
open HigherDimLFPP (Rd)
open HigherDimLQGContinuity.Topology

namespace SmallParameterAllDim.R2.Topology

/-! ### Joined points and connected components of open sets -/

lemma mem_connectedComponentIn_of_joinedIn {X : Type*} [TopologicalSpace X] {F : Set X}
    {x y : X} (h : JoinedIn F x y) : y ∈ connectedComponentIn F x := by
  obtain ⟨γ, hγ⟩ := h
  have hc : IsPreconnected (range γ) := (isConnected_range γ.continuous).isPreconnected
  have hsub : range γ ⊆ F := by
    rintro _ ⟨t, rfl⟩
    exact hγ t
  exact hc.subset_connectedComponentIn ⟨0, γ.source⟩ hsub ⟨1, γ.target⟩

lemma joinedIn_of_mem_connectedComponentIn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {x y : E} (hx : x ∈ U) (h : y ∈ connectedComponentIn U x) :
    JoinedIn U x y := by
  have hO : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  have hC : IsConnected (connectedComponentIn U x) := isConnected_connectedComponentIn_iff.2 hx
  have hP := hO.isConnected_iff_isPathConnected.1 hC
  exact (hP.joinedIn x (mem_connectedComponentIn hx) y h).mono (connectedComponentIn_subset U x)

/-! ### Janiszewski's theorem in `ℝ²` -/

/-- The isometry `ℝ² ≃ ℂ`, `v ↦ v 0 + v 1 i`. -/
def toC : Rd 2 ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

/-- **Janiszewski's theorem in `ℝ²`** (path form): if `x, y` are joined in the complements of the
compact sets `A` and `B` and `A ∩ B` is preconnected, they are joined in the complement of
`A ∪ B`. Transport of `QuantumZipper.CA.Topo.janiszewski` along `toC`. -/
theorem janiszewski_two {A B : Set (Rd 2)} (hA : IsCompact A) (hB : IsCompact B)
    (hAB : IsPreconnected (A ∩ B)) {x y : Rd 2} (h₁ : JoinedIn Aᶜ x y) (h₂ : JoinedIn Bᶜ x y) :
    JoinedIn (A ∪ B)ᶜ x y := by
  set e : Rd 2 ≃ₜ ℂ := toC.toHomeomorph with he
  have himc : ∀ S : Set (Rd 2), e '' Sᶜ = (e '' S)ᶜ := fun S => e.image_compl S
  have hA' : IsCompact (e '' A) := hA.image e.continuous
  have hB' : IsCompact (e '' B) := hB.image e.continuous
  have hAB' : IsPreconnected (e '' A ∩ e '' B) := by
    rw [← image_inter e.injective]
    exact hAB.image _ e.continuous.continuousOn
  have hnot : ∀ z : Rd 2, z ∉ A ∪ B → e z ∉ e '' A ∪ e '' B := by
    intro z hz hez
    rw [← image_union] at hez
    obtain ⟨w, hw, hwz⟩ := hez
    exact hz (e.injective hwz ▸ hw)
  have hx : x ∉ A ∪ B := fun h => h.elim h₁.source_mem h₂.source_mem
  have hy : y ∉ A ∪ B := fun h => h.elim h₁.target_mem h₂.target_mem
  have k₁ : e y ∈ connectedComponentIn (e '' A)ᶜ (e x) := by
    have := h₁.map e.continuous.continuousOn
    rw [himc] at this
    exact mem_connectedComponentIn_of_joinedIn this
  have k₂ : e y ∈ connectedComponentIn (e '' B)ᶜ (e x) := by
    have := h₂.map e.continuous.continuousOn
    rw [himc] at this
    exact mem_connectedComponentIn_of_joinedIn this
  have hJ := QuantumZipper.CA.Topo.janiszewski hA' hB' hAB' (hnot x hx) (hnot y hy) k₁ k₂
  have hJ' : JoinedIn (e '' A ∪ e '' B)ᶜ (e x) (e y) :=
    joinedIn_of_mem_connectedComponentIn (hA'.isClosed.union hB'.isClosed).isOpen_compl
      (hnot x hx) hJ
  have := hJ'.map e.symm.continuous.continuousOn
  rw [← image_union, ← himc] at this
  simpa only [image_image, Homeomorph.symm_apply_apply, image_id'] using this

/-! ### From the plane back into a convex domain: nearest-point projection -/

section Proj

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- The nearest-point projection onto a nonempty closed convex set: a continuous retraction `p`
onto `C` with the variational inequality `⟪z - p z, w - p z⟫ ≤ 0` for `w ∈ C`. -/
theorem exists_retraction_convex {C : Set F} (hC : IsClosed C) (hCc : Convex ℝ C)
    (hne : C.Nonempty) :
    ∃ p : F → F, Continuous p ∧ (∀ z, p z ∈ C) ∧ (∀ w ∈ C, p w = w) ∧
      ∀ z, ∀ w ∈ C, inner ℝ (z - p z) (w - p z) ≤ 0 := by
  have hex := exists_norm_eq_iInf_of_complete_convex hne hC.isComplete hCc
  choose p hpC hpmin using hex
  have hvar : ∀ z, ∀ w ∈ C, inner ℝ (z - p z) (w - p z) ≤ 0 :=
    fun z => (norm_eq_iInf_iff_real_inner_le_zero hCc (hpC z)).1 (hpmin z)
  have hfix : ∀ w ∈ C, p w = w := by
    intro w hw
    have h := hvar w w hw
    rw [real_inner_self_eq_norm_sq] at h
    have h0 : ‖w - p w‖ = 0 := by nlinarith [norm_nonneg (w - p w)]
    exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm
  have hlip : ∀ z z', ‖p z - p z'‖ ≤ ‖z - z'‖ := by
    intro z z'
    have h1 := hvar z (p z') (hpC z')
    have h2 := hvar z' (p z) (hpC z)
    have key : ‖p z - p z'‖ ^ 2 ≤ inner ℝ (z - z') (p z - p z') := by
      have hid : inner ℝ (z - z') (p z - p z') - ‖p z - p z'‖ ^ 2 =
          -inner ℝ (z - p z) (p z' - p z) - inner ℝ (z' - p z') (p z - p z') := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [inner_sub_left, inner_sub_right, real_inner_comm]
        ring
      linarith
    have hcs := real_inner_le_norm (z - z') (p z - p z')
    rcases (norm_nonneg (p z - p z')).eq_or_lt with h0 | hpos
    · rw [← h0]
      exact norm_nonneg _
    · nlinarith
  refine ⟨p, ?_, hpC, hfix, hvar⟩
  exact (LipschitzWith.of_dist_le_mul (K := 1) fun z z' => by
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    exact hlip z z').continuous

/-- **Paths in the complement of a compact subset of a convex domain can be pushed into the
domain.** If `K ⊆ Ω` is compact, `Ω` is open and convex, and `x, y ∈ Ω` are joined in `Kᶜ`, then
they are joined in `Ω ∖ K`. -/
theorem joinedIn_diff_of_joinedIn_compl {Ω K : Set F} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) {x y : F} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (h : JoinedIn Kᶜ x y) : JoinedIn (Ω \ K) x y := by
  set K' := insert x (insert y K) with hK'
  have hK'c : IsCompact K' := (hK.insert y).insert x
  have hK'Ω : K' ⊆ Ω := insert_subset hx (insert_subset hy hKΩ)
  obtain ⟨δ, hδ, hδΩ⟩ := hK'c.exists_cthickening_subset_open hΩ hK'Ω
  set ε := δ / 2 with hε
  have hε0 : 0 < ε := by positivity
  set C := {w : F | ball w ε ⊆ Ω} with hC
  have hCΩ : C ⊆ Ω := fun w hw => hw (mem_ball_self hε0)
  have hballC : ∀ k ∈ K', ball k ε ⊆ C := by
    intro k hk w hw z hz
    apply hδΩ
    apply mem_cthickening_of_dist_le z k δ K' hk
    have := dist_triangle z w k
    rw [mem_ball] at hw hz
    linarith
  have hCcl : IsClosed C := by
    refine isClosed_of_closure_subset fun w hw z hz => ?_
    rw [mem_ball] at hz
    obtain ⟨w', hw'C, hww'⟩ := Metric.mem_closure_iff.1 hw (ε - dist z w) (by linarith)
    apply hw'C
    rw [mem_ball]
    have := dist_triangle z w w'
    linarith
  have hCc : Convex ℝ C := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab z hz
    set v := z - (a • w₁ + b • w₂) with hv
    have hvn : ‖v‖ < ε := by rw [hv, ← dist_eq_norm]; exact hz
    have h1 : w₁ + v ∈ Ω := hw₁ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hvn)
    have h2 : w₂ + v ∈ Ω := hw₂ (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hvn)
    have hz' : z = a • (w₁ + v) + b • (w₂ + v) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul, hv]
      abel
    rw [hz']
    exact hΩc h1 h2 ha hb hab
  have hxC : x ∈ C := hballC x (mem_insert _ _) (mem_ball_self hε0)
  have hyC : y ∈ C := hballC y (mem_insert_of_mem _ (mem_insert _ _)) (mem_ball_self hε0)
  obtain ⟨p, hpc, hpC, hfix, hvar⟩ := exists_retraction_convex hCcl hCc ⟨x, hxC⟩
  -- the projection never lands in `K` from outside `K`
  have hpK : ∀ z, p z ∈ K → z ∈ K := by
    intro z hz
    by_contra hzK
    have hne : z - p z ≠ 0 := by
      intro h0
      rw [sub_eq_zero] at h0
      exact hzK (h0 ▸ hz)
    have hn : 0 < ‖z - p z‖ := norm_pos_iff.2 hne
    set w := p z + (ε / (2 * ‖z - p z‖)) • (z - p z) with hw
    have hwC : w ∈ C := by
      apply hballC (p z) (mem_insert_of_mem _ (mem_insert_of_mem _ hz))
      rw [mem_ball, dist_eq_norm, hw, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      have : ε / (2 * ‖z - p z‖) * ‖z - p z‖ = ε / 2 := by field_simp
      linarith
    have hv := hvar z w hwC
    rw [hw, add_sub_cancel_left, inner_smul_right, real_inner_self_eq_norm_sq] at hv
    have : 0 < ε / (2 * ‖z - p z‖) * ‖z - p z‖ ^ 2 := by positivity
    linarith
  have hJ := h.map hpc.continuousOn
  rw [hfix x hxC, hfix y hyC] at hJ
  refine hJ.mono ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨hCΩ (hpC z), fun hzK => hz (hpK z hzK)⟩

end Proj

/-! ### The bisection in the plane -/

lemma isCompact_junctionSet {d : ℕ} {γ : ℝ → Rd d} {A α β : ℝ} (hγ : ArcModuli γ A α β)
    (hA0 : 0 ≤ A) (hα : 0 < α) {m : ℕ} {r ρ : ℝ} (hr : 0 ≤ r) (hrρ : r ≤ ρ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) : IsCompact (junctionSet γ m r ρ a b) :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_junctionSet a b)
    (junctionSet_subset_closedBall hγ hA0 hα hr hrρ ha hab hb)

/-- **Bisection of Lemma 4.1′ in the plane.** Under the separation condition
`A(2ρ + r)^β < 2^{-m}` and the leaf condition `A 2^{-mα} + ρ < u`, points at distance `≥ u` from the
arc are joined in the complement `S_Jᶜ` of the junction set of every dyadic interval
`J = [i 2^{-k}, (i+1) 2^{-k}]` of level `k ≤ m`. -/
theorem joinedIn_compl_junctionSet_two {γ : ℝ → Rd 2} {A α β : ℝ}
    (hγ : ArcModuli γ A α β) (hA : 1 ≤ A) (hα : 0 < α) (hβ : 0 < β)
    {r ρ u : ℝ} (hr : 0 ≤ r) (hρ : ρ = r + A ^ (1 + α) * (2 * r) ^ (α * β)) {m : ℕ}
    (hsep : A * (2 * ρ + r) ^ β < (2 : ℝ)⁻¹ ^ m) (hleaf : A * ((2 : ℝ)⁻¹ ^ m) ^ α + ρ < u)
    {x y : Rd 2} (hxu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t))
    (hyu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) :
    ∀ k ≤ m, ∀ i : ℕ, i < 2 ^ k →
      JoinedIn (junctionSet γ m r ρ ((i : ℝ) / 2 ^ k) (((i : ℝ) + 1) / 2 ^ k))ᶜ x y := by
  have hA0 : 0 ≤ A := by linarith
  have hrρ : r ≤ ρ := by
    have : 0 ≤ A ^ (1 + α) * (2 * r) ^ (α * β) := by positivity
    rw [hρ]
    linarith
  have hleaf0 : 0 ≤ A * ((2 : ℝ)⁻¹ ^ m) ^ α := by positivity
  -- dyadic endpoints
  have hend : ∀ k i : ℕ, i < 2 ^ k → 0 ≤ (i : ℝ) / 2 ^ k ∧
      (i : ℝ) / 2 ^ k ≤ ((i : ℝ) + 1) / 2 ^ k ∧ ((i : ℝ) + 1) / 2 ^ k ≤ 1 := by
    intro k i hi
    have h2 : (0 : ℝ) < 2 ^ k := by positivity
    have hi' : (i : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hi
    refine ⟨by positivity, div_le_div_of_nonneg_right (by linarith) h2.le, ?_⟩
    rw [div_le_one h2]
    exact hi'
  suffices H : ∀ n k : ℕ, k + n = m → ∀ i : ℕ, i < 2 ^ k →
      JoinedIn (junctionSet γ m r ρ ((i : ℝ) / 2 ^ k) (((i : ℝ) + 1) / 2 ^ k))ᶜ x y by
    intro k hk i hi
    exact H (m - k) k (by omega) i hi
  intro n
  induction n with
  | zero =>
    -- the leaves: `S_J` lies in a ball `B̄(γ(i 2^{-m}), A 2^{-mα} + ρ)` avoided by `x, y`
    intro k hk i hi
    have hkm : k = m := by omega
    subst hkm
    obtain ⟨ha, hab, hb⟩ := hend k i hi
    have haI : (i : ℝ) / 2 ^ k ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
    have hba : ((i : ℝ) + 1) / 2 ^ k - (i : ℝ) / 2 ^ k = (2 : ℝ)⁻¹ ^ k := by
      rw [div_sub_div_same, add_sub_cancel_left, inv_pow, one_div]
    have hsub := junctionSet_subset_closedBall (m := k) hγ hA0 hα hr hrρ ha hab hb
    rw [hba] at hsub
    have hfar : ∀ z : Rd 2, (∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist z (γ t)) →
        z ∈ univ \ closedBall (γ ((i : ℝ) / 2 ^ k)) (A * ((2 : ℝ)⁻¹ ^ k) ^ α + ρ) := by
      intro z hzu
      refine ⟨mem_univ z, ?_⟩
      rw [mem_closedBall, not_le]
      have := hzu _ haI
      linarith
    exact (joinedIn_convex_diff_closedBall le_rfl isOpen_univ convex_univ (subset_univ _)
      (hfar x hxu) (hfar y hyu)).mono fun w hw hwS => hw.2 (hsub hwS)
  | succ n ih =>
    -- Janiszewski at the midpoint, with the splitting identity
    intro k hk i hi
    have hi1 : 2 * i < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have hi2 : 2 * i + 1 < 2 ^ (k + 1) := by rw [pow_succ]; omega
    have h1 := ih (k + 1) (by omega) (2 * i) hi1
    have h2 := ih (k + 1) (by omega) (2 * i + 1) hi2
    have h2k : (0 : ℝ) < 2 ^ k := by positivity
    have e1 : ((2 * i : ℕ) : ℝ) / 2 ^ (k + 1) = (i : ℝ) / 2 ^ k := by
      push_cast
      rw [pow_succ]
      field_simp
    have e2 : ((2 * i : ℕ) : ℝ) + 1 = ((2 * i + 1 : ℕ) : ℝ) := by push_cast; ring
    have e3 : (((2 * i + 1 : ℕ) : ℝ) + 1) / 2 ^ (k + 1) = ((i : ℝ) + 1) / 2 ^ k := by
      push_cast
      rw [pow_succ]
      field_simp
      ring
    rw [e1, e2] at h1
    rw [e3] at h2
    set a := (i : ℝ) / 2 ^ k with ha_def
    set b := ((i : ℝ) + 1) / 2 ^ k with hb_def
    set t := ((2 * i + 1 : ℕ) : ℝ) / 2 ^ (k + 1) with ht_def
    obtain ⟨ha, -, hb⟩ := hend k i hi
    have hat : a ≤ t := by
      rw [← e1, ht_def]
      exact div_le_div_of_nonneg_right (by push_cast; linarith) (by positivity)
    have htb : t ≤ b := by
      rw [← e3, ht_def]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    -- `t` is a dyadic point of level `m`
    have htj : ∃ j : ℕ, j ≤ 2 ^ m ∧ t = (j : ℝ) / 2 ^ m := by
      refine ⟨(2 * i + 1) * 2 ^ n, ?_, ?_⟩
      · rw [← hk, show k + (n + 1) = (k + 1) + n by omega, pow_add]
        exact Nat.mul_le_mul_right _ hi2.le
      · have hpow : (2 : ℝ) ^ m = 2 ^ (k + 1) * 2 ^ n := by
          rw [← pow_add, ← hk]
          congr 1
          omega
        rw [ht_def, hpow]
        push_cast
        field_simp
    have hsplit := junctionSet_inter hγ hA hα hβ hr hρ hsep ha hat htb hb htj
    have hc1 := isCompact_junctionSet (m := m) hγ hA0 hα hr hrρ ha hat (htb.trans hb)
    have hc2 := isCompact_junctionSet (m := m) hγ hA0 hα hr hrρ (ha.trans hat) htb hb
    have hpc : IsPreconnected (junctionSet γ m r ρ a t ∩ junctionSet γ m r ρ t b) := by
      rw [hsplit]
      exact (convex_closedBall _ _).isPreconnected
    exact (janiszewski_two hc1 hc2 hpc h1 h2).mono
      (compl_subset_compl.2 (junctionSet_subset_union hat htb))

/-! ### Lemma 4.1′ in the plane -/

/-- **Lemma 4.1′ for `d = 2`, explicit constant** (`lemma41_clearance_explicit` without
`3 ≤ d`): clearance `c u^{1/(αβ)²}`, `c = clearanceConst A α β`. -/
theorem lemma41_clearance_explicit_two {A α β : ℝ} (hA : 1 ≤ A) (hα : 0 < α)
    (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) {γ : ℝ → Rd 2} (hγ : ArcModuli γ A α β)
    {Ω : Set (Rd 2)} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {b₀ : ℝ}
    (hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) b₀ ⊆ Ω) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hub : u ≤ b₀ / 2) {x y : Rd 2} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t)) (hyu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) :
    JoinedIn {w | w ∈ Ω ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      clearanceConst A α β * u ^ ((α * β) ^ 2)⁻¹ < dist w (γ t)} x y := by
  set r := clearanceConst A α β * u ^ ((α * β) ^ 2)⁻¹ with hr
  set ρ := r + A ^ (1 + α) * (2 * r) ^ (α * β) with hρ
  obtain ⟨hr0, hρu, m, hm1, hsep⟩ := clearance_params hA hα hα1 hβ hβ1 hu hu1 hr hρ
  have hA0 : 0 ≤ A := by linarith
  have hrρ : r ≤ ρ := by
    have : 0 ≤ A ^ (1 + α) * (2 * r) ^ (α * β) := by positivity
    rw [hρ]
    linarith
  have hJ := joinedIn_compl_junctionSet_two hγ hA hα hβ hr0.le hρ hsep (by linarith) hxu hyu 0
    (Nat.zero_le m) 0 (by norm_num)
  simp only [Nat.cast_zero, zero_add, pow_zero, div_one] at hJ
  have hKc : IsCompact (junctionSet γ m r ρ 0 1) :=
    isCompact_junctionSet hγ hA0 hα hr0.le hrρ le_rfl zero_le_one le_rfl
  have hKΩ : junctionSet γ m r ρ 0 1 ⊆ Ω := by
    intro w hw
    obtain ⟨s, hs, hws⟩ := exists_dist_le_of_mem_junctionSet hγ hα hr0.le le_rfl le_rfl hw
    rw [max_eq_right hrρ] at hws
    exact hγΩ s hs (by rw [mem_closedBall]; linarith)
  have hJ' := joinedIn_diff_of_joinedIn_compl hΩ hΩc hKc hKΩ hx hy hJ
  refine hJ'.mono fun w hw => ⟨hw.1, fun t ht => ?_⟩
  by_contra hle
  exact hw.2 (mem_junctionSet_iff.2 (Or.inl
    (mem_cthickening_of_dist_le w (γ t) r _ (mem_image_of_mem γ ht) (not_lt.1 hle))))

/-- **Lemma 4.1′ for `2 ≤ d`, explicit constant**: `lemma41_clearance_explicit` with `hd : 2 ≤ d`
(`d = 2`: `lemma41_clearance_explicit_two`; `d ≥ 3`: HDLC). -/
theorem lemma41_clearance_explicit_two_le {d : ℕ} (hd : 2 ≤ d) {A α β : ℝ} (hA : 1 ≤ A)
    (hα : 0 < α) (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) {γ : ℝ → Rd d}
    (hγ : ArcModuli γ A α β) {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω) {b₀ : ℝ}
    (hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) b₀ ⊆ Ω) {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1)
    (hub : u ≤ b₀ / 2) {x y : Rd d} (hx : x ∈ Ω) (hy : y ∈ Ω)
    (hxu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t)) (hyu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) :
    JoinedIn {w | w ∈ Ω ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      clearanceConst A α β * u ^ ((α * β) ^ 2)⁻¹ < dist w (γ t)} x y := by
  rcases Nat.lt_or_ge d 3 with h3 | h3
  · obtain rfl : d = 2 := by omega
    exact lemma41_clearance_explicit_two hA hα hα1 hβ hβ1 hγ hΩ hΩc hγΩ hu hu1 hub hx hy hxu hyu
  · exact lemma41_clearance_explicit h3 hA hα hα1 hβ hβ1 hγ hΩ hΩc hγΩ hu hu1 hub hx hy hxu hyu

/-- **Lemma 4.1′ for `d = 2`** (the form of `lemma41_clearance`). -/
theorem lemma41_clearance_two {A α β : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ → Rd 2, ArcModuli γ A α β →
    ∀ Ω : Set (Rd 2), IsOpen Ω → Convex ℝ Ω → ∀ b₀ : ℝ, 0 < b₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) b₀ ⊆ Ω) →
    ∀ u : ℝ, 0 < u → u ≤ 1 → u ≤ b₀ / 2 → ∀ x y : Rd 2, x ∈ Ω → y ∈ Ω →
      (∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t)) → (∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) →
      JoinedIn {w | w ∈ Ω ∧ ∀ t ∈ Icc (0 : ℝ) 1, c * u ^ ((α * β) ^ 2)⁻¹ < dist w (γ t)} x y :=
  ⟨clearanceConst A α β, clearanceConst_pos (by linarith),
    fun _ hγ _ hΩ hΩc _ _ hγΩ _ hu hu1 hub _ _ hx hy hxu hyu =>
      lemma41_clearance_explicit_two hA hα hα1 hβ hβ1 hγ hΩ hΩc hγΩ hu hu1 hub hx hy hxu hyu⟩

/-! ### Polygonal and box form (HDLC `Topology/Polygonal.lean`, proof verbatim) -/

/-- **Lemma 4.1′, polygonal and box form, explicit constants, `2 ≤ d`** (HDLC's
`lemma41_polygonal_explicit` with `hd : 2 ≤ d`; proof verbatim, clearance from
`lemma41_clearance_explicit_two_le`) (R1′): a polygonal path from `x` to
`y` with at most `C u^{-d/(αβ)²}` edges (`C = polygonalConst d A α β R₀`), every segment in `Ω` at
distance `≥ c u^{1/(αβ)²}` from the arc (`c = polygonalClearanceConst A α β`). -/
theorem lemma41_polygonal_explicit_two_le {d : ℕ} (hd : 2 ≤ d) {A α β R₀ : ℝ} (hA : 1 ≤ A) (hα : 0 < α)
    (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hR₀ : 0 < R₀) {γ : ℝ → Rd d}
    (hγ : ArcModuli γ A α β) {Ω : Set (Rd d)} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩR : Ω ⊆ closedBall 0 R₀) {b₀ : ℝ} (hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) b₀ ⊆ Ω)
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hub : u ≤ b₀ / 2) {x y : Rd d}
    (hxΩ : closedBall x u ⊆ Ω) (hyΩ : closedBall y u ⊆ Ω)
    (hxu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t)) (hyu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) :
    ∃ (n : ℕ) (z : ℕ → Rd d), z 0 = x ∧ z n = y ∧
      (n : ℝ) ≤ polygonalConst d A α β R₀ * u ^ (-((d : ℝ) / (α * β) ^ 2)) ∧
      ∀ i < n, ∀ w ∈ segment ℝ (z i) (z (i + 1)), w ∈ Ω ∧
        ∀ t ∈ Icc (0 : ℝ) 1, polygonalClearanceConst A α β * u ^ ((α * β) ^ 2)⁻¹ ≤ dist w (γ t) := by
  classical
  have hA0 : 0 < A := by linarith
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hsd : 0 < √(d : ℝ) := Real.sqrt_pos.2 hd0
  set p := ((α * β) ^ 2)⁻¹ with hp
  have hab : 0 < α * β := mul_pos hα hβ
  have hab1 : α * β ≤ 1 := by nlinarith
  have hp1 : 1 ≤ p := (one_le_inv₀ (pow_pos hab 2)).2 (pow_le_one₀ hab.le hab1)
  set c₁ := clearanceConst A α β with hc₁
  have hc₁0 : 0 < c₁ := clearanceConst_pos hA0
  have hc₁1 : c₁ ≤ 1 := clearanceConst_le_one hA hα hβ
  set c₂ := c₁ / 2 ^ p with hc₂
  have hc₂0 : 0 < c₂ := by positivity
  set r := c₂ * u ^ p with hr
  have hr' : c₁ * (u / 2) ^ p = r := by
    rw [Real.div_rpow hu.le (by norm_num), hr, hc₂]
    ring
  have hr0 : 0 < r := by positivity
  have hru : r ≤ u / 2 := by
    rw [← hr']
    have h1 : (u / 2) ^ p ≤ u / 2 := by
      have := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0 < u / 2) (by linarith) hp1
      rwa [Real.rpow_one] at this
    have h0 : 0 ≤ (u / 2) ^ p := by positivity
    nlinarith
  -- the eroded domain `Ω_κ = {w : B̄(w, u/2) ⊆ Ω}`
  set Ωκ := erodedSet Ω (u / 2) with hΩκ
  have hΩκo : IsOpen Ωκ := isOpen_erodedSet hΩ (by positivity)
  have hΩκc : Convex ℝ Ωκ := convex_erodedSet hΩc _
  have hΩκΩ : ∀ w ∈ Ωκ, closedBall w (u / 2) ⊆ Ω := fun w hw => hw
  have hγΩκ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) (b₀ / 2) ⊆ Ωκ := by
    intro t ht w hw
    rw [mem_closedBall] at hw
    exact (closedBall_subset_closedBall' (by linarith)).trans (hγΩ t ht)
  have hxκ : x ∈ Ωκ := (closedBall_subset_closedBall (by linarith)).trans hxΩ
  have hyκ : y ∈ Ωκ := (closedBall_subset_closedBall (by linarith)).trans hyΩ
  -- the path of Lemma 4.1′ in `Ω_κ`, with clearance `r`
  have hJ := lemma41_clearance_explicit_two_le hd hA hα hα1 hβ hβ1 hγ hΩκo hΩκc hγΩκ (u := u / 2)
    (by positivity) (by linarith) (by linarith) hxκ hyκ (fun t ht => by linarith [hxu t ht])
    (fun t ht => by linarith [hyu t ht])
  rw [← hc₁, ← hp, hr'] at hJ
  obtain ⟨P, hP⟩ := hJ
  have hPext : ∀ s, P.extend s ∈ Ωκ ∧ ∀ t ∈ Icc (0 : ℝ) 1, r < dist (P.extend s) (γ t) :=
    fun s => hP _
  -- uniform continuity: steps `1/N` move `Π` by less than `e = r/4`
  set e := r / 4 with he
  have he0 : 0 < e := by positivity
  obtain ⟨δ, hδ, hδP⟩ := Metric.uniformContinuousOn_iff.1
    (isCompact_Icc.uniformContinuousOn_of_continuous P.continuous_extend.continuousOn) e he0
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hNpos : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hN0 : N ≠ 0 := by
    rintro rfl
    simp at hNpos
  set pt : ℕ → Rd d := fun i => P.extend ((i : ℝ) / N) with hpt
  have hpt0 : pt 0 = x := by simp [hpt]
  have hptN : pt N = y := by simp [hpt, div_self hNpos.ne']
  have hstep : ∀ i < N, dist (pt (i + 1)) (pt i) < e := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
    apply hδP
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one hNpos]
      push_cast
      linarith
    · refine ⟨by positivity, ?_⟩
      rw [div_le_one hNpos]
      linarith
    · rw [Real.dist_eq]
      push_cast
      rw [← sub_div, add_sub_cancel_left, abs_of_pos (by positivity)]
      exact (one_div_lt hNpos hδ).2 hN
  -- lattice rounding of the nodes `Π(i/N)`, `0 < i < N`
  set η := e / √(d : ℝ) with hη
  have hη0 : 0 < η := by positivity
  have hηe : η * √(d : ℝ) = e := by
    rw [hη]
    field_simp
  set M := ⌈R₀ / η⌉ with hM
  set F' : Finset (Rd d) := insert x (insert y (latticeBox d η M)) with hF'
  set z₀ : ℕ → Rd d := fun i => if i = 0 then x else if i = N then y else latticeSnap η (pt i)
    with hz₀
  have hz₀pt : ∀ i ≤ N, z₀ i ∈ F' ∧ ‖z₀ i - pt i‖ ≤ e := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0
      have : z₀ 0 = x := by simp [hz₀]
      rw [this, hpt0, sub_self, norm_zero]
      exact ⟨Finset.mem_insert_self _ _, he0.le⟩
    by_cases hiN : i = N
    · subst hiN
      have : z₀ i = y := by simp [hz₀, h0]
      rw [this, hptN, sub_self, norm_zero]
      exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), he0.le⟩
    · have : z₀ i = latticeSnap η (pt i) := by simp [hz₀, h0, hiN]
      rw [this]
      refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (latticeSnap_mem_latticeBox hη0 ?_)), (norm_latticeSnap_sub_le hη0 _).trans hηe.le⟩
      have := hΩR (hΩκΩ _ (hPext ((i : ℝ) / N)).1 (mem_closedBall_self (by positivity)))
      rwa [mem_closedBall, dist_zero_right] at this
  -- every segment of the chain lies in `Ω` at distance `≥ r/2` from the arc
  set G := {w : Rd d | w ∈ Ω ∧ ∀ t ∈ Icc (0 : ℝ) 1, r / 2 ≤ dist w (γ t)} with hG
  have hseg : ∀ i < N, segment ℝ (z₀ i) (z₀ (i + 1)) ⊆ G := by
    intro i hi
    have h1 := (hz₀pt i hi.le).2
    have h2 := (hz₀pt (i + 1) hi).2
    have hst := hstep i hi
    rw [dist_eq_norm] at hst
    have h2' : ‖z₀ (i + 1) - pt i‖ ≤ 2 * e := by
      calc ‖z₀ (i + 1) - pt i‖ = ‖(z₀ (i + 1) - pt (i + 1)) + (pt (i + 1) - pt i)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ ‖z₀ (i + 1) - pt (i + 1)‖ + ‖pt (i + 1) - pt i‖ := norm_add_le _ _
        _ ≤ 2 * e := by linarith
    have hB : segment ℝ (z₀ i) (z₀ (i + 1)) ⊆ closedBall (pt i) (2 * e) :=
      (convex_closedBall _ _).segment_subset
        (by rw [mem_closedBall, dist_eq_norm]; linarith)
        (by rw [mem_closedBall, dist_eq_norm]; exact h2')
    intro w hw
    have hwB := hB hw
    rw [mem_closedBall] at hwB
    refine ⟨hΩκΩ _ (hPext ((i : ℝ) / N)).1 (by rw [mem_closedBall]; linarith), fun t ht => ?_⟩
    have hfar := (hPext ((i : ℝ) / N)).2 t ht
    have htri := dist_triangle (pt i) w (γ t)
    rw [dist_comm (pt i) w] at htri
    have : dist (pt i) (γ t) = dist (P.extend ((i : ℝ) / N)) (γ t) := rfl
    linarith
  -- a shortest chain has fewer than `#F'` steps
  obtain ⟨n, z, hz0, hzn, hncard, -, hzseg⟩ :=
    exists_shortChain_lt_card (x := x) (y := y) F' (fun a b => segment ℝ a b ⊆ G)
      ⟨N, z₀, by simp [hz₀], by simp [hz₀, hN0], fun i hi => (hz₀pt i hi).1, hseg⟩
  refine ⟨n, z, hz0, hzn, ?_, fun i hi w hw => ?_⟩
  · -- the edge count
    have hcardF : F'.card ≤ (M + 1 - -M).toNat ^ d + 2 := by
      have h1 : F'.card ≤ (insert y (latticeBox d η M)).card + 1 := Finset.card_insert_le _ _
      have h2 := Finset.card_insert_le y (latticeBox d η M)
      have h3 := card_latticeBox_le (d := d) η M
      omega
    have hn1 : n ≤ (M + 1 - -M).toNat ^ d + 1 := by omega
    have hM0 : 0 ≤ M := Int.ceil_nonneg (by positivity)
    have hk : (((M + 1 - -M).toNat : ℕ) : ℝ) = 2 * (M : ℝ) + 1 := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg (by omega)]
      push_cast
      ring
    have hMlt : (M : ℝ) < R₀ / η + 1 := Int.ceil_lt_add_one _
    have hRη : R₀ / η * r = 4 * √(d : ℝ) * R₀ := by
      rw [hη, he]
      field_simp
    have hbase : 2 * (M : ℝ) + 1 ≤ (8 * √(d : ℝ) * R₀ + 3) / r := by
      rw [le_div_iff₀ hr0]
      have hr1 : r ≤ 1 := by linarith
      nlinarith
    have hpow : (2 * (M : ℝ) + 1) ^ d ≤
        ((8 * √(d : ℝ) * R₀ + 3) / c₂) ^ d * ((u ^ p) ^ d)⁻¹ := by
      calc (2 * (M : ℝ) + 1) ^ d ≤ ((8 * √(d : ℝ) * R₀ + 3) / r) ^ d :=
            pow_le_pow_left₀ (by positivity) hbase d
        _ = ((8 * √(d : ℝ) * R₀ + 3) / c₂) ^ d * ((u ^ p) ^ d)⁻¹ := by
            rw [hr, ← div_div, div_pow, div_eq_mul_inv]
    set U := u ^ (-((d : ℝ) / (α * β) ^ 2)) with hU
    have hupd : ((u ^ p) ^ d)⁻¹ = U := by
      rw [hU, Real.rpow_neg hu.le, ← Real.rpow_natCast, ← Real.rpow_mul hu.le, hp]
      congr 2
      ring
    have hU1 : 1 ≤ U := by
      rw [← hupd]
      have : (u ^ p) ^ d ≤ 1 := pow_le_one₀ (by positivity) (Real.rpow_le_one hu.le hu1 (by positivity))
      exact (one_le_inv₀ (by positivity)).2 this
    have hC : polygonalConst d A α β R₀ = ((8 * √(d : ℝ) * R₀ + 3) / c₂) ^ d + 2 := by
      rw [polygonalConst, ← hc₁, ← hp, ← hc₂]
    have hn1' : (n : ℝ) ≤ (2 * (M : ℝ) + 1) ^ d + 1 := by
      rw [← hk]
      exact_mod_cast hn1
    rw [hupd] at hpow
    rw [hC]
    calc (n : ℝ) ≤ ((8 * √(d : ℝ) * R₀ + 3) / c₂) ^ d * U + 1 := by linarith
      _ ≤ ((8 * √(d : ℝ) * R₀ + 3) / c₂) ^ d * U + 2 * U := by linarith
      _ = (((8 * √(d : ℝ) * R₀ + 3) / c₂) ^ d + 2) * U := by ring
  · -- the clearance
    obtain ⟨hwΩ, hwd⟩ := hzseg i hi hw
    refine ⟨hwΩ, fun t ht => ?_⟩
    have hc : polygonalClearanceConst A α β * u ^ p = r / 2 := by
      rw [polygonalClearanceConst, ← hc₁, ← hp, hr, hc₂]
      ring
    rw [hc]
    exact hwd t ht

/-- **Lemma 4.1′, polygonal form, `2 ≤ d`** (HDLC's `lemma41_polygonal` with `hd : 2 ≤ d`; lattice discretization of the path of `lemma41_clearance`;
shortest chain on the lattice): at most `C u^{-C}` edges, clearance `c u^{1/(αβ)²}`. -/
theorem lemma41_polygonal_two_le {d : ℕ} (hd : 2 ≤ d) {A α β R₀ : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hR₀ : 0 < R₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ γ : ℝ → Rd d, ArcModuli γ A α β →
    ∀ Ω : Set (Rd d), IsOpen Ω → Convex ℝ Ω → Ω ⊆ closedBall 0 R₀ → ∀ b₀ : ℝ, 0 < b₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) b₀ ⊆ Ω) →
    ∀ u : ℝ, 0 < u → u ≤ 1 → u ≤ b₀ / 2 → ∀ x y : Rd d,
      closedBall x u ⊆ Ω → closedBall y u ⊆ Ω →
      (∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t)) → (∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) →
      ∃ (n : ℕ) (z : ℕ → Rd d), z 0 = x ∧ z n = y ∧ (n : ℝ) ≤ C * u ^ (-C) ∧
        ∀ i < n, ∀ w ∈ segment ℝ (z i) (z (i + 1)), w ∈ Ω ∧
          ∀ t ∈ Icc (0 : ℝ) 1, c * u ^ ((α * β) ^ 2)⁻¹ ≤ dist w (γ t) := by
  have hA0 : 0 < A := by linarith
  set C₁ := polygonalConst d A α β R₀ with hC₁
  have hC₁ : 0 < C₁ := polygonalConst_pos hA0 hR₀.le
  set q := (d : ℝ) / (α * β) ^ 2 with hq
  refine ⟨polygonalClearanceConst A α β, max C₁ q, polygonalClearanceConst_pos hA0,
    lt_max_of_lt_left hC₁, fun γ hγ Ω hΩ hΩc hΩR b₀ _ hγΩ u hu hu1 hub x y hxΩ hyΩ hxu hyu => ?_⟩
  obtain ⟨n, z, hz0, hzn, hn, hseg⟩ := lemma41_polygonal_explicit_two_le hd hA hα hα1 hβ hβ1 hR₀ hγ hΩ
    hΩc hΩR hγΩ hu hu1 hub hxΩ hyΩ hxu hyu
  refine ⟨n, z, hz0, hzn, hn.trans ?_, hseg⟩
  rw [← hq]
  have hU : u ^ (-q) ≤ u ^ (-max C₁ q) :=
    Real.rpow_le_rpow_of_exponent_ge hu hu1 (neg_le_neg (le_max_right _ _))
  have hU0 : 0 ≤ u ^ (-q) := Real.rpow_nonneg hu.le _
  calc C₁ * u ^ (-q) ≤ max C₁ q * u ^ (-q) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) hU0
    _ ≤ max C₁ q * u ^ (-max C₁ q) :=
        mul_le_mul_of_nonneg_left hU (hC₁.le.trans (le_max_left _ _))


/-- **RB-L41: planar Lemma 4.1′, polygonal and box form** — HDLC's `lemma41_polygonal_explicit`
(`HigherDimLQGContinuity/Topology/Polygonal.lean`) at `d = 2`: same hypotheses (without `hd`), same
conclusion. A polygonal path from `x` to `y` with at most `C u^{-2/(αβ)²}` edges
(`C = polygonalConst 2 A α β R₀`), every segment in `Ω` at distance `≥ c u^{1/(αβ)²}` from the arc
(`c = polygonalClearanceConst A α β`). -/
theorem lemma41_two {A α β R₀ : ℝ} (hA : 1 ≤ A) (hα : 0 < α)
    (hα1 : α ≤ 1) (hβ : 0 < β) (hβ1 : β ≤ 1) (hR₀ : 0 < R₀) {γ : ℝ → Rd 2}
    (hγ : ArcModuli γ A α β) {Ω : Set (Rd 2)} (hΩ : IsOpen Ω) (hΩc : Convex ℝ Ω)
    (hΩR : Ω ⊆ closedBall 0 R₀) {b₀ : ℝ} (hγΩ : ∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) b₀ ⊆ Ω)
    {u : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hub : u ≤ b₀ / 2) {x y : Rd 2}
    (hxΩ : closedBall x u ⊆ Ω) (hyΩ : closedBall y u ⊆ Ω)
    (hxu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t)) (hyu : ∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) :
    ∃ (n : ℕ) (z : ℕ → Rd 2), z 0 = x ∧ z n = y ∧
      (n : ℝ) ≤ polygonalConst 2 A α β R₀ * u ^ (-(((2 : ℕ) : ℝ) / (α * β) ^ 2)) ∧
      ∀ i < n, ∀ w ∈ segment ℝ (z i) (z (i + 1)), w ∈ Ω ∧
        ∀ t ∈ Icc (0 : ℝ) 1, polygonalClearanceConst A α β * u ^ ((α * β) ^ 2)⁻¹ ≤ dist w (γ t) :=
  lemma41_polygonal_explicit_two_le le_rfl hA hα hα1 hβ hβ1 hR₀ hγ hΩ hΩc hΩR hγΩ hu hu1 hub hxΩ
    hyΩ hxu hyu

/-- **Planar Lemma 4.1′, polygonal form** (HDLC's `lemma41_polygonal` at `d = 2`). -/
theorem lemma41_polygonal_two {A α β R₀ : ℝ} (hA : 1 ≤ A) (hα : 0 < α) (hα1 : α ≤ 1)
    (hβ : 0 < β) (hβ1 : β ≤ 1) (hR₀ : 0 < R₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ γ : ℝ → Rd 2, ArcModuli γ A α β →
    ∀ Ω : Set (Rd 2), IsOpen Ω → Convex ℝ Ω → Ω ⊆ closedBall 0 R₀ → ∀ b₀ : ℝ, 0 < b₀ →
      (∀ t ∈ Icc (0 : ℝ) 1, closedBall (γ t) b₀ ⊆ Ω) →
    ∀ u : ℝ, 0 < u → u ≤ 1 → u ≤ b₀ / 2 → ∀ x y : Rd 2,
      closedBall x u ⊆ Ω → closedBall y u ⊆ Ω →
      (∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist x (γ t)) → (∀ t ∈ Icc (0 : ℝ) 1, u ≤ dist y (γ t)) →
      ∃ (n : ℕ) (z : ℕ → Rd 2), z 0 = x ∧ z n = y ∧ (n : ℝ) ≤ C * u ^ (-C) ∧
        ∀ i < n, ∀ w ∈ segment ℝ (z i) (z (i + 1)), w ∈ Ω ∧
          ∀ t ∈ Icc (0 : ℝ) 1, c * u ^ ((α * β) ^ 2)⁻¹ ≤ dist w (γ t) :=
  lemma41_polygonal_two_le le_rfl hA hα hα1 hβ hβ1 hR₀

end SmallParameterAllDim.R2.Topology

end
