import FingerSectors

/-!
# A chamber of the original surface determined by the octant

The center curve approaches the marked value, stays in the three
selected half-spaces, and joins the moving center of the insertion.
All these comparisons avoid the prescribed omitted point.
-/
noncomputable section
open Set Filter Function Metric MarkedDisks ChartMovie ChartMovie.Crossing
open scoped Topology ContDiff
namespace SphereQ.Finger
open Attachments (polar)
open SphereQ.Convert (site eventNormal eventBits)
open TestSpheres (orientation)

variable {u : U} {f : SphereQ.Map} {F : Movie} {t s L : ℝ}
  {A : World →L[ℝ] Levels} {ε : Fin 3 → ℝ} {K : Data u f}
  {b : Fin 3 → Bool} (M : EventModel F t (K.tube 0) K.four A ε)

def arc (L : ℝ) := site M L 0

theorem arc_zero : arc M 0 = K.tube 0 := by
  change K.tube 0 + M.ψ 0 = _
  rw [M.inverse_zero,add_zero]

theorem arc_smooth : ContDiff ℝ ∞ (arc M) :=
  contDiff_const.add (M.ambient.inv_smooth.comp (f:=fun L => (0,pole L))
    (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_id.prodMk contDiff_id))))

theorem positive_near (hf : ∀ s z, z ∉ K.support → F s z = f z) (hu : IsOpen u) :
    ∃ δ > (0:ℝ), ∀ s ∈ Icc 0 δ, ∀ L ∈ Ioc 0 δ,
      site M L s ∈ u \ range f ∧ ∀ i : Fin 3, 0 < ε i * M.G (s,M.ψ (s,pole L)) i.castSucc := by
  have hh : ∀ᶠ w : World in 𝓝 0, K.tube 0 + w.2 ∈ u :=
    (continuous_const.add continuous_snd).continuousAt.preimage_mem_nhds
      (hu.mem_nhds (show K.tube 0 + (0:Y) ∈ u by
        rw [add_zero];exact K.inside 0 K.toShape.center))
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (M.inverse_tends.eventually
    (hh.and ((old_fibres M hf).and M.equations)))
  refine ⟨r/2,half_pos hr,?_⟩
  intro s hs L hL
  have hq : dist ((s,pole L):World) 0 < r := by
    rw [dist_zero_right]
    simp only [pole,Prod.norm_def,Real.norm_eq_abs,abs_of_nonneg hs.1,
      abs_of_pos hL.1,max_lt_iff]
    exact ⟨hs.2.trans_lt (half_lt_self hr),
      hL.2.trans_lt (half_lt_self hr),hL.2.trans_lt (half_lt_self hr),hL.2.trans_lt (half_lt_self hr)⟩
  obtain ⟨hin,hmem,hEq⟩ := he hq
  have hp (i : Fin 3) : 0 < ε i * M.G (s,M.ψ (s,pole L)) i.castSucc := by
    obtain ⟨j,rfl⟩ := M.p.surjective i
    apply (hEq.1 j).2.mp
    change 0 < axis j (M.χ (s,M.ψ (s,pole L)))
    rw [M.ambient.right]
    fin_cases j <;> exact hL.1
  refine ⟨⟨hin,fun hz => ?_⟩,hp⟩
  obtain ⟨i,hi⟩ := hmem.mp hz
  exact (hp i).ne' (mul_eq_zero_of_right _ hi)

structure Access (K : Data u f) (b : Fin 3 → Bool)
    (g : Fin 3 → Y → ℝ) (c : ℝ → Y) : Prop where
  octant : Octant K b g
  start : c 0 = K.tube 0
  smooth : ContDiff ℝ ∞ c
  enters : ∀ᶠ L in 𝓝[>] (0:ℝ), c L ∈ u \ range f ∧ ∀ i, 0 < g i (c L)

theorem sector_access (hf : ∀ s z, z ∉ K.support → F s z = f z) (hu : IsOpen u)
    (hb : DirectionChoice K A b ε) : Access K b (levels M) (arc M) := by
  obtain ⟨δ,hδ,h⟩ := positive_near M hf hu
  refine ⟨level_octant M hf hb,arc_zero M,arc_smooth M,?_⟩
  filter_upwards [Attachments.small_range hδ] with L hL
  obtain ⟨hf',hp⟩ := h 0 ⟨le_rfl,hδ.le⟩ L hL
  exact ⟨hf',fun i => by
    rw [levels,arc,site,add_sub_cancel_left]
    exact hp i⟩

theorem connect_site (hf : ∀ s z, z ∉ K.support → F s z = f z) (hu : IsOpen u) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᶠ L in 𝓝[>] (0:ℝ),
      JoinedIn (u \ range f) (arc M L) (site M L s) := by
  obtain ⟨δ,hδ,h⟩ := positive_near M hf hu
  filter_upwards [Attachments.small_range hδ] with s hs
  filter_upwards [Attachments.small_range hδ] with L hL
  let c := fun t => site M L (t*s)
  have hc : Continuous c :=
    (Convert.site_smooth M L).continuous.comp (continuous_id.mul continuous_const)
  refine JoinedIn.ofLine hc.continuousOn (by simp [c,arc]) (by simp [c]) ?_
  rintro _ ⟨t,ht,rfl⟩
  exact (h _ ⟨mul_nonneg ht.1 hs.1.le,
    (mul_le_of_le_one_left hs.1.le ht.2).trans hs.2⟩ L hL).1

end SphereQ.Finger
end
#print axioms SphereQ.Finger.sector_access
#print axioms SphereQ.Finger.connect_site
