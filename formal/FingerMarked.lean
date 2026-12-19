import FingerChamber
import FingerOrientation

/-!
# Marked-triple extraction, with all four signs

Each of the eight octants is specified using the actual orientations
of the three old source disks. The fourth bit is measured by the
radial vector of the original sphere at its pole. Local extraction is
relative to the full exterior. The comparison of insertion classes
after extraction allows the feet to move.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Trace Represents Like Valid Fits Kit Sized normalized_transport trace_static)
open Insertion (count)
open SphereQ.Convert (site eventBits kit outgoing)

variable {u : U} {f : SphereQ.Map} {F : Movie} {t s L : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data u f}
  {b : Fin 3 → Bool} {x : Classes u}

def Colors (K : Data u f) (b : Fin 3 → Bool) (g : SphereQ.Map) (N : Kit) :=
  count (N.bits g) = count b + K.bubbleBit.toNat ∧ N.bits g 3 = K.bubbleBit

def Extraction (K : Data u f) (b : Fin 3 → Bool) (x : Classes u) (c : Y) (L : ℝ) :=
  ∃ (g : SphereQ.Map) (N : Kit) (j : Tubes.Width), Good u g ∧ Valid u g N ∧
    Fits N j ∧ Sized u g N j L ∧ Colors K b g N ∧ Represents u g N j x ∧
    Trace u g N.center f c ∧
    ∀ η, widthOK L η → FixedJoin u K.exterior K.bubble (N.apply g j L η)

theorem count_signs (M : EventModel F t (K.tube 0) K.four A ε)
    (hf : ∀ s z, z ∉ K.support → F s z = f z) (hb : DirectionChoice K A b ε)
    (h3 : eventBits M 3 = K.bubbleBit) : count (eventBits M) = count b + K.bubbleBit.toNat := by
  unfold count
  rw [Fin.sum_univ_castSucc]
  have hq : eventBits M (Fin.last 3) = K.bubbleBit := h3
  simp_rw [hq,first_signs M hf hb]
  exact congrArg (fun r => r + K.bubbleBit.toNat) (Equiv.sum_comp M.p (fun j => (b j).toNat))

theorem chart_extraction (ho : Once u F t (K.tube 0) K.four A K.exterior K.reserve)
    (h0 : F 0 = K.bubble) (h1 : FixedJoin u K.supportᶜ (F 1) f)
    (hf : ∀ s z, z ∉ K.support → F s z = f z)
    (hu : IsOpen u) (hx : At u K.bubble x)
    (M : EventModel F t (K.tube 0) K.four A ε)
    (hb : DirectionChoice K A b ε) (h3 : eventBits M 3 = K.bubbleBit) :
    ∀ᶠ L in 𝓝[>] (0:ℝ), Extraction K b x (arc M L) L := by
  obtain ⟨s,⟨_,hr⟩,hs⟩ := ((returning ho h0 h1 hf hu hx M).and (connect_site M hf hu)).exists
  filter_upwards [hr,hs,Convert.calibrated M ho.regular ho.event] with L hL hsite hcal
  obtain ⟨α,he⟩ := hL
  let N := kit (outgoing M L) M.a L α
  have hc : N.bits (F (t+window L)) = eventBits M := hcal he.realization
  have hh : Colors K b (F (t+window L)) N := by
    unfold Colors
    rw [hc]
    exact ⟨count_signs M hf hb h3,h3⟩
  have hg : Good u (F (t+window L)) := by
    obtain ⟨G,_,hG,_,hstart,_⟩ := he.transport
    exact hstart ▸ hG.good 0
  refine ⟨_,_,_,hg,he.realization.valid,he.realization.fits,he.realization.sized,
    hh,he.represents,?_,he.fix⟩
  rw [he.realization.center]
  exact he.transport.trans (trace_static K.good (hsite.symm.mono fun _ h => h.2))

/-- The class of the given bubble has an actual four-finger representative
with the selected signs, for all sufficiently small scales. -/
theorem marked (K : Data u f) (h : Round K) (hu : IsOpen u) (hx : At u K.bubble x)
    (b : Fin 3 → Bool) :
    ∃ g c, Access K b g c ∧ ∀ᶠ L in 𝓝[>] (0:ℝ), Extraction K b x (c L) L := by
  obtain ⟨_,_,A,ho,h0,h1,hf,τ,hs,rfl,rfl⟩ := K.once_tilt h
  obtain ⟨ε,hε,hb⟩ := choose_direction ho hf b
  obtain ⟨M⟩ := ho.event.model ho.regular hε
  exact ⟨levels M,arc M,sector_access M hf hu hb,
    chart_extraction ho h0 h1 hf hu hx M hb (event_bubble_bit h hs ho.event M)⟩

/-- A different placement on the original pointed background can now
be used anywhere in the chamber specified by this center curve. -/
theorem pointed_marked {z : Y} (K : Data {z}ᶜ f) (h : Round K) (b : Fin 3 → Bool) :
    ∃ g c, Access K b g c ∧ ∀ (N : Kit) (j : Tubes.Width),
      Valid {z}ᶜ f N → Fits N j → Colors K b f N →
      (∀ᶠ L in 𝓝[>] (0:ℝ), JoinedIn (range f)ᶜ (c L) N.center) →
      ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
        Joined {z}ᶜ K.bubble (N.apply f j a η) := by
  obtain ⟨x,hx⟩ := At.exists K.bubble_good
  obtain ⟨g,c,hc,he⟩ := marked K h isClosed_singleton.isOpen_compl hx b
  refine ⟨g,c,hc,?_⟩
  intro N j hn hj hbits hp
  obtain ⟨_,⟨f',B,k,_,hv,hk,_,hs,hx',ht,_⟩,hc'⟩ := (he.and hp).exists
  obtain ⟨y,hy⟩ := hn.represents K.good isClosed_singleton.isOpen_compl hj
  have hl : Like f' B f N := ⟨hs.1.trans hbits.1.symm,hs.2.trans hbits.2.symm⟩
  have heq := (normalized_transport z).like hv hn hl hk hj hx' hy
    (ht.trans (trace_static K.good hc'))
  filter_upwards [hy] with a ha
  filter_upwards [ha] with η hη
  exact (at_iff hx hη).mpr heq

end SphereQ.Finger
end
#print axioms SphereQ.Finger.marked
#print axioms SphereQ.Finger.pointed_marked
