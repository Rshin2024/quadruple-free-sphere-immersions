import FingerReturn

/-!
# Comparison with other placements in the selected pointed chamber

The choice of octant is encoded by the first three inequalities of
InteriorPoint. Matching signs means equality of the negative-finger
count and of the fourth bit. The center may be anywhere in the resulting
chamber of the original immersion.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (Trace Represents Like Valid Fits Kit normalized_transport trace_static)
open SphereQ.Convert (Realization site outgoing kit)

variable {z : Y} {f : SphereQ.Map} {F : Movie} {t s L : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data {z}ᶜ f} {x : Classes ({z}ᶜ : U)}
  {M : EventModel F t (K.tube 0) K.four A ε} {α : Tubes.Placement}

theorem Returned.pointed (h : Returned K x M s L α)
    {N : Kit} {j : Tubes.Width} {y : Classes ({z}ᶜ : U)}
    (hn : Valid {z}ᶜ f N) (hj : Fits N j) (hy : Represents {z}ᶜ f N j y)
    (hc : JoinedIn (range f)ᶜ (site M L s) N.center)
    (hs : Like (F (t+window L)) (kit (outgoing M L) M.a L α) f N) :
    x = y := by
  apply (normalized_transport z).like h.realization.valid hn hs h.realization.fits hj
    h.represents hy
  rw [h.realization.center]
  exact h.transport.trans (trace_static K.good hc)

theorem Returned.small_insertions (h : Returned K x M s L α)
    (hx : At {z}ᶜ K.bubble x)
    {N : Kit} {j : Tubes.Width} (hn : Valid {z}ᶜ f N) (hj : Fits N j)
    (hc : JoinedIn (range f)ᶜ (site M L s) N.center)
    (hs : Like (F (t+window L)) (kit (outgoing M L) M.a L α) f N) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
      Joined {z}ᶜ K.bubble (N.apply f j a η) := by
  obtain ⟨y,hy⟩ := hn.represents K.good isClosed_singleton.isOpen_compl hj
  have he := h.pointed hn hj hy hc hs
  filter_upwards [hy] with a ha
  filter_upwards [ha] with η hη
  exact (at_iff hx hη).mpr he

/-- In the unpunctured target even the sign and chamber restrictions
drop out. -/
theorem all_insertions (K : Data univ f) {N : Kit} {j : Tubes.Width}
    (hn : Valid univ f N) (hj : Fits N j) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ),
      Joined univ K.bubble (N.apply f j a η) := by
  obtain ⟨y,hy⟩ := hn.represents K.good isOpen_univ hj
  have hx := marked_insertion K hn hj hy
  filter_upwards [hy] with a ha
  filter_upwards [ha] with η hη
  exact (at_iff hx hη).mpr rfl

end SphereQ.Finger
end
#print axioms SphereQ.Finger.Returned.small_insertions
#print axioms SphereQ.Finger.all_insertions
