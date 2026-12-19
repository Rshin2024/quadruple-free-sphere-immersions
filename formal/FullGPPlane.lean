import FullGPRelative
import FullGPFlatten

/-!
# Ordinary coordinate planes for the ordered loci

In independent stereographic coordinates there is no common image
variable in the ambient space. The reduced equations cut out the
ordered locus itself. At a boundary time their derivative remains
surjective with time frozen, so time supplies the half-space cut.
-/
noncomputable section
open Set Function Filter Module ChartMovie.Crossing
open scoped ContDiff Topology
namespace SphereQ.FullGP
open GP

variable {F : Movie} {k n : ℕ} {c : Fin (k+1) → S} {t : ℝ} {y : Y}

def patch (c : Fin n → S) : OpenPartialHomeomorph (Variables n) (Configuration n) :=
  (OpenPartialHomeomorph.refl ℝ).prod (OpenPartialHomeomorph.pi
    (X:=fun _ : Fin n => P) (Y:=fun _ => S) fun i => param (c i))

theorem patch_at (p : Fin n → S) (t : ℝ) : patch p (t,0) = (t,p) :=
  Prod.ext rfl (funext fun _ => at_center _)

theorem patch_source (p : Fin n → S) : (patch p).source = univ := by
  apply eq_univ_of_forall
  intro z
  refine ⟨mem_univ _,fun i _ => ?_⟩
  change z.2 i ∈ (chartAt P (p i)).target
  rw [param_target]
  exact mem_univ _

theorem reduced_iff (c : Fin (k+1) → S) (x : Variables (k+1)) :
    patch c x ∈ ordered F (k+1) ↔ x.1 ∈ I ∧
      Injective (fun i => param (c i) (x.2 i)) ∧ reduced F c x = 0 := by
  constructor
  · rintro ⟨hx,v,hi,he⟩
    have hrow : rows F c x = fun _ => v := funext he
    exact ⟨hx,hi,by rw [reduced,hrow,remove_constant]⟩
  · rintro ⟨hx,hi,he⟩
    exact ⟨hx,rows F c x (Fin.last k),hi,remove_kernel he⟩

theorem drop_target (hf : Smooth F) (c : Fin (k+1) → S) (z v : Data (k+1)) :
    fderiv ℝ (reduced F c) (z.1,z.2.1) (v.1,v.2.1) =
      remove k (fderiv ℝ (system F c) z v) := by
  have hh : fderiv ℝ (system F c) z v =
      fderiv ℝ (rows F c) (z.1,z.2.1) (v.1,v.2.1) - (fun _ => v.2.2) := by
    funext i
    rw [Pi.sub_apply,system_derivative hf,rows_deriv hf]
  rw [hh,map_sub,remove_constant,sub_zero,reduced_deriv hf]
  rfl

theorem reduced_onto (hf : Smooth F) {z : Data (k+1)}
    (hr : Surjective (fderiv ℝ (system F c) z)) :
    Surjective (fderiv ℝ (reduced F c) (z.1,z.2.1)) := by
  intro a
  obtain ⟨r,rfl⟩ := remove_onto k a
  obtain ⟨v,hv⟩ := hr r
  exact ⟨(v.1,v.2.1),(drop_target hf c z v).trans (congrArg (remove k) hv)⟩

def time (n : ℕ) : Variables n →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (Fin n → P)

set_option maxHeartbeats 600000 in
theorem reduced_end (hf : Regular F) (hr : Endpoint (F t) (k+1))
    (hp : Meets (F t) c y) :
    Surjective ((time (k+1)).prod (fderiv ℝ (reduced F c) (t,0))) := by
  have hi : Injective (fun i => param (c i) ((0 : Fin (k+1) → P) i)) := by
    simpa only [Pi.zero_apply,at_center] using hp.1
  have he : fixed (F t) c (0,y) = 0 := by
    funext i
    change F t (param (c i) 0) - y = 0
    rw [at_center,hp.2,sub_self]
  have hs := end_onto hf hr (c:=c) (z:=(0,y)) hi he
  have hd := (system_smooth hf.1 c).differentiable (by simp) (t,0,y)
  rw [(hasFDerivAt_fst.prodMk hd.hasFDerivAt).fderiv] at hs
  rintro ⟨a,b⟩
  obtain ⟨r,rfl⟩ := remove_onto k b
  obtain ⟨v,hv⟩ := hs (a,r)
  have hv' : v.1 = a := congrArg Prod.fst hv
  have hv'' : fderiv ℝ (system F c) (t,0,y) v = r := congrArg Prod.snd hv
  exact ⟨(v.1,v.2.1),Prod.ext hv' ((drop_target hf.1 c (t,0,y) v).trans
    (congrArg (remove k) hv''))⟩

theorem reduced_center (hf : Smooth F) (hr : Interior F (k+1))
    (hp : Meets (F t) c y) (ht : t ∈ OpenI) :
    Surjective (fderiv ℝ (reduced F c) (t,0)) := by
  have hi : Injective (points c (t,0,y)) := by
    rw [show points c (t,0,y) = c from funext fun _ => at_center _]
    exact hp.1
  have he : system F c (t,0,y) = 0 := by
    funext i
    change F t (param (c i) 0) - y = 0
    rw [at_center,hp.2,sub_self]
  exact reduced_onto hf (hr c _ ht hi he)

def boundary (t : ℝ) (n : ℕ) : Variables n →L[ℝ] ℝ :=
  if t = 0 then time n else if t = 1 then -time n else 0

theorem boundary_zero (ht : t ∈ I) (n : ℕ) : boundary t n = 0 ↔ t ∈ OpenI := by
  have hn : time n ≠ 0 := fun he =>
    one_ne_zero (show (1:ℝ) = 0 from DFunLike.congr_fun he (1,0))
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    simp [boundary,OpenI,hn]
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h']
    simp [boundary,OpenI,hn]
  exact ⟨fun _ => ⟨h,h'⟩,fun _ => by simp [boundary,h.ne',h'.ne]⟩

theorem time_test (ht : t ∈ I) (n : ℕ) :
    ∀ᶠ x : Variables n in 𝓝 (t,0), x.1 ∈ I ↔ 0 ≤ boundary t n (x-(t,0)) := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    filter_upwards [(continuous_fst.tendsto ((0:ℝ),(0:Fin n → P))).eventually
      (gt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx
    rw [boundary,if_pos rfl]
    change 0 ≤ x.1 ∧ x.1 ≤ 1 ↔ 0 ≤ x.1-0
    simp [hx.le]
  rcases ht.2.eq_or_lt with h'|h'
  · rw [h']
    filter_upwards [(continuous_fst.tendsto ((1:ℝ),(0:Fin n → P))).eventually
      (lt_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx
    rw [boundary,if_neg one_ne_zero,if_pos rfl]
    change 0 ≤ x.1 ∧ x.1 ≤ 1 ↔ 0 ≤ -(x.1-1)
    simp [hx.le]
  filter_upwards [(continuous_fst.tendsto (t,(0:Fin n → P))).eventually
    (isOpen_Ioo.eventually_mem (show t ∈ OpenI from ⟨h,h'⟩))] with x hx
  rw [(boundary_zero ht n).mpr ⟨h,h'⟩]
  exact ⟨fun _ => le_rfl,fun _ => Ioo_subset_Icc_self hx⟩

end SphereQ.FullGP
end
#print axioms SphereQ.FullGP.reduced_end
#print axioms SphereQ.FullGP.time_test
