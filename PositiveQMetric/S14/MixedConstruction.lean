import PositiveQMetric.S14.PrefixComparison
import PositiveQMetric.S14.Endpoint
import Mathlib.Tactic

/-!
# From actual attachments and one finite core to all-arm connectors

SV-14.14, Proposition 13.8 and (13.10), paper text lines 3180–3212.
The attachments are to literal arm contacts; the reserve in the final
coefficient converts the constrained infimum into an actual connecting path.
-/
set_option autoImplicit false
noncomputable section
open Set Topology
open scoped ENNReal

namespace PositiveQMetric.S14

theorem ActualConnector.mono {d : ℕ} {E : ExtMetric (Fin d → ℝ)}
    {z u v : Fin d → ℝ} {r : ℝ} {cost cost' : ℝ≥0∞}
    (h : ActualConnector E z r u v cost) (hc : cost ≤ cost') :
    ActualConnector E z r u v cost' := by
  obtain ⟨σ,a,b,hσ,h0,h1,hV,hlen⟩ := h
  exact ⟨σ,a,b,hσ,h0,h1,hV,hlen.trans hc⟩

theorem ActualConnector.endpoints_mem {d : ℕ} {E : ExtMetric (Fin d → ℝ)}
    {z u v : Fin d → ℝ} {r : ℝ} {cost : ℝ≥0∞}
    (h : ActualConnector E z r u v cost) :
    u ∈ workingAnnulus z r ∧ v ∈ workingAnnulus z r := by
  obtain ⟨σ,a,b,hσ,h0,h1,hV,_⟩ := h
  exact ⟨h0 ▸ hV ⟨le_rfl,hσ.1⟩,h1 ▸ hV ⟨hσ.1,le_rfl⟩⟩

theorem ActualConnector.internal_le {d : ℕ} {E : ExtMetric (Fin d → ℝ)}
    {z u v : Fin d → ℝ} {r : ℝ} {cost : ℝ≥0∞}
    (h : ActualConnector E z r u v cost)
    (hu : u ∈ workingAnnulus z r) (hv : v ∈ workingAnnulus z r) :
    E.internal (workingAnnulus z r) (⟨u,hu⟩,⟨v,hv⟩) ≤ cost := by
  obtain ⟨σ,a,b,hσ,h0,h1,hV,hlen⟩ := h
  have hh := (E.internal_le_len _ hσ hV).trans hlen
  simpa only [h0,h1] using hh

/-- Strict reserve gives an actual constrained path, including when the
internal distance itself is not attained. -/
theorem actualConnector_of_internal_lt {d : ℕ} (E : ExtMetric (Fin d → ℝ))
    {z u v : Fin d → ℝ} {r : ℝ} {cost : ℝ≥0∞}
    (hu : u ∈ workingAnnulus z r) (hv : v ∈ workingAnnulus z r)
    (h : E.internal (workingAnnulus z r) (⟨u,hu⟩,⟨v,hv⟩) < cost) :
    ActualConnector E z r u v cost := by
  rw [E.internal_eq_iInf_len] at h
  simp only [iInf_lt_iff,exists_prop] at h
  obtain ⟨P,a,b,hP,hV,h0,h1,hlen⟩ := h
  exact ⟨P,a,b,hP,h0,h1,hV,hlen.le⟩

/-- The deterministic assembly in SV-14.14. The one menu contains both arm
representatives. The core cost is absorbed by the lower D-arm crossing bound.
No E-path on the D-arm is presumed. -/
theorem mixed_connector_of_attachments_and_core {d : ℕ}
    (D E : ExtMetric (Fin d → ℝ)) {z : Fin d → ℝ} {r a H b sD R ε K : ℝ}
    (hr : 0 < r) (ha : 0 ≤ a) (hH : 0 ≤ H) (hb : 0 < b)
    (hsD : 0 < sD) (hR : 0 < R) (hε : 0 < ε)
    (haε : a ≤ ε/4) (ha1 : a ≤ 1/4) (hK : 1/4+H/b < K)
    (menu : Finset (Fin d → ℝ))
    (hmenu : ∀ q ∈ menu, q ∈ workingAnnulus z r)
    (hcore : ∀ (q) (hq : q ∈ menu) (q') (hq' : q' ∈ menu),
      E.internal (workingAnnulus z r)
        (⟨q,hmenu q hq⟩,⟨q',hmenu q' hq'⟩) ≤
          ENNReal.ofReal (H*R*sD))
    (hlower : ∀ AD : RectArm D z r, ENNReal.ofReal (b*sD) ≤ D.len AD.curve 0 AD.duration)
    (hD : ∀ AD : RectArm D z r, ∃ u ∈ Icc (0 : ℝ) AD.duration,
      ∃ q ∈ menu, ActualConnector E z r q (AD.curve u)
        (ENNReal.ofReal (a*R) * D.len AD.curve 0 AD.duration))
    (hE : ∀ AE : RectArm E z r, ∃ v ∈ Icc (0 : ℝ) AE.duration,
      ∃ q ∈ menu, ActualConnector E z r q (AE.curve v)
        (ENNReal.ofReal a * E.len AE.curve 0 AE.duration)) :
    ∀ AD : RectArm D z r, ∀ AE : RectArm E z r,
      ∃ u ∈ Icc (0 : ℝ) AD.duration, ∃ v ∈ Icc (0 : ℝ) AE.duration,
        ActualConnector E z r (AE.curve v) (AD.curve u)
          (ENNReal.ofReal ε * E.len AE.curve 0 AE.duration +
            ENNReal.ofReal (K*R) * D.len AD.curve 0 AD.duration) := by
  intro AD AE
  obtain ⟨u,hu,qD,hqD,hconnD⟩ := hD AD
  obtain ⟨v,hv,qE,hqE,hconnE⟩ := hE AE
  have hxD := hconnD.endpoints_mem.2
  have hxE := hconnE.endpoints_mem.2
  refine ⟨u,hu,v,hv,actualConnector_of_internal_lt E hxE hxD ?_⟩
  let V := workingAnnulus z r
  let xD : V := ⟨AD.curve u,hxD⟩
  let xE : V := ⟨AE.curve v,hxE⟩
  let pD : V := ⟨qD,hmenu qD hqD⟩
  let pE : V := ⟨qE,hmenu qE hqE⟩
  have hd := hconnD.internal_le (hmenu qD hqD) hxD
  have he := hconnE.internal_le (hmenu qE hqE) hxE
  have he' : E.internal V (xE,pE) ≤ ENNReal.ofReal a * E.len AE.curve 0 AE.duration := by
    change (E.internalMetric V) (xE,pE) ≤ _
    rw [(E.internalMetric V).comm xE pE]
    exact he
  have ht : E.internal V (xE,xD) ≤
      ENNReal.ofReal a * E.len AE.curve 0 AE.duration +
      ENNReal.ofReal (H*R*sD) +
      ENNReal.ofReal (a*R) * D.len AD.curve 0 AD.duration := by
    calc E.internal V (xE,xD)
        ≤ E.internal V (xE,pE) + E.internal V (pE,xD) :=
          (E.internalMetric V).triangle xE pE xD
      _ ≤ E.internal V (xE,pE) + (E.internal V (pE,pD)+E.internal V (pD,xD)) :=
          add_le_add le_rfl ((E.internalMetric V).triangle pE pD xD)
      _ ≤ _ := by
        exact (add_le_add he' (add_le_add (hcore qE hqE qD hqD) hd)).trans_eq
          (add_assoc _ _ _).symm
  apply ht.trans_lt
  let LD := (D.len AD.curve 0 AD.duration).toReal
  let LE := (E.len AE.curve 0 AE.duration).toReal
  have hLD : 0 < LD := ENNReal.toReal_pos (ne_of_gt (AD.length_pos hr)) AD.finite_length.ne
  have hLE : 0 ≤ LE := ENNReal.toReal_nonneg
  have hKpos : 0 < K := by have hh := div_nonneg hH hb.le; linarith
  have hlow : b*sD ≤ LD := by
    have hh := ENNReal.toReal_mono AD.finite_length.ne (hlower AD)
    simpa only [ENNReal.toReal_ofReal (mul_pos hb hsD).le] using hh
  have hmass : H*R*sD ≤ (H/b)*R*LD := by
    have heq : (H/b)*(b*sD) = H*sD := by field_simp
    have hh := mul_le_mul_of_nonneg_left hlow (div_nonneg hH hb.le)
    rw [heq] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hR.le
    nlinarith
  have hstrict : a*LE+H*R*sD+(a*R)*LD < ε*LE+(K*R)*LD := by
    have heps : a*LE ≤ ε*LE := mul_le_mul_of_nonneg_right (by linarith) hLE
    have hcoef : a+H/b < K := by linarith
    have hsave := mul_lt_mul_of_pos_right hcoef (mul_pos hR hLD)
    nlinarith
  rw [← ENNReal.ofReal_toReal AD.finite_length.ne,
    ← ENNReal.ofReal_toReal AE.finite_length.ne]
  rw [← ENNReal.ofReal_mul ha,← ENNReal.ofReal_mul (mul_nonneg ha hR.le),
    ← ENNReal.ofReal_mul hε.le,← ENNReal.ofReal_mul (by positivity : 0 ≤ K*R)]
  rw [← ENNReal.ofReal_add (mul_nonneg ha hLE) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (mul_nonneg hε.le hLE) (by positivity)]
  exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr hstrict

/-- The attachment to its own menu representative already supplies the
seed. This argument does not need an E-arm or an E-germ at the contact. -/
theorem seed_of_menu_attachment {d : ℕ} (D E : ExtMetric (Fin d → ℝ))
    {z : Fin d → ℝ} {r a R K : ℝ} (hR : 0 ≤ R) (haK : a ≤ K)
    (menu : Finset (Fin d → ℝ)) (hnonsingular : ∀ q ∈ menu, E.Nonsingular q)
    (hD : ∀ AD : RectArm D z r, ∃ u ∈ Icc (0 : ℝ) AD.duration,
      ∃ q ∈ menu, ActualConnector E z r q (AD.curve u)
        (ENNReal.ofReal (a*R) * D.len AD.curve 0 AD.duration)) :
    ∀ AD : RectArm D z r, ∃ q ∈ menu, E.Nonsingular q ∧
      ∃ u ∈ Icc (0 : ℝ) AD.duration,
        ActualConnector E z r q (AD.curve u)
          (ENNReal.ofReal (K*R) * D.len AD.curve 0 AD.duration) := by
  intro AD
  obtain ⟨u,hu,q,hq,hconn⟩ := hD AD
  exact ⟨q,hq,hnonsingular q hq,u,hu,hconn.mono
    (mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right haK hR)) le_rfl)⟩

/-- SV-14.8–9 produce an actual attachment from summably paid shrinking
links. The endpoint is the literal contact, and the path stays in V. -/
theorem attachment_of_summable_links {d : ℕ} (E : LSCMetric (Fin d → ℝ))
    {z x : Fin d → ℝ} {r : ℝ} (hx : x ∈ workingAnnulus z r)
    (q : ℕ → (Fin d → ℝ))
    (J : ∀ n, Path (E.toExtMetric.pt (q n)) (E.toExtMetric.pt (q (n+1))))
    (u : ℕ → ℝ) (hu0 : ∀ n, 0 ≤ u n) (hu : Summable u)
    (hlen : ∀ n, LQGMetric.MetricGeometry.pathLength (J n) ≤ ENNReal.ofReal (u n))
    (hq : Filter.Tendsto q Filter.atTop (𝓝 x)) (e : ℕ → ℝ)
    (he : Filter.Tendsto e Filter.atTop (𝓝 0))
    (hshrink : ∀ n t, dist (E.toExtMetric.val (J n t)) x ≤ e n)
    (hV : ∀ n t, E.toExtMetric.val (J n t) ∈ workingAnnulus z r) :
    ActualConnector E.toExtMetric z r (q 0) x (ENNReal.ofReal (∑' n, u n)) := by
  have hsum : (∑' n, ENNReal.ofReal (u n)) ≠ ∞ :=
    ne_of_lt hu.tsum_ofReal_lt_top
  obtain ⟨P,hP,_,h0,h1,hPlen,hPrange⟩ := append_endpoint_of_summable_links E q x J
    (fun n => ENNReal.ofReal (u n)) hsum hlen hq e he hshrink
  refine ⟨P,0,1,hP,h0,h1,?_,?_⟩
  · intro t ht
    rcases hPrange t ht with ht' | ht'
    · obtain ⟨n,p,⟨s,hs⟩,hp⟩ := mem_iUnion.mp ht'
      subst p
      rw [← hp]
      exact hV n s
    · exact (mem_singleton_iff.mp ht') ▸ hx
  · simpa only [ENNReal.ofReal_tsum_of_nonneg hu0 hu] using hPlen

end PositiveQMetric.S14

#print axioms PositiveQMetric.S14.mixed_connector_of_attachments_and_core
#print axioms PositiveQMetric.S14.seed_of_menu_attachment
#print axioms PositiveQMetric.S14.attachment_of_summable_links
