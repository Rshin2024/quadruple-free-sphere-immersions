import MountSigns

/-!
# Exterior signs in physical space

The direction is the derivative of the actual transported radial ray.
The residual increases in that direction. Its determinant with the
two derivatives in the old wall's positive parameter coordinates has
the prescribed sign, on either side of the wall.
-/

noncomputable section
namespace Mount.Window
open Set Filter Topology MarkedDisks
open TestSpheres (Pt Param z orientation det Ready residual)
open SphereQ (S U Map)
open scoped ContDiff Manifold

variable {f : Map} {x y : S} {u : U} (W : Window f x u)
  {R s : Values} {b : Signs} {i : Fin 5} {p : Plane} {X : Pt} {q : Param} {m n : ℕ}

def source (i : Fin 5) (p : Plane) := W.original (foot i p)
def radial (i : Fin 5) (X : Pt) :=
  fderiv ℝ (W.C.toWorld ∘ W.encode) (box X) (box X - centre i)
def ray (i : Fin 5) (X : Pt) (t : ℝ) := W.world (X+t • (X-TestSpheres.center (z i)))

theorem radial_derivative (i : Fin 5) (X : Pt) : HasDerivAt (W.ray i X) (W.radial i X) 0 := by
  have hc := W.C.smooth.comp W.encode_smooth
  have hd := ((hasDerivAt_id' (0:ℝ)).smul_const (box X - centre i)).const_add (box X)
  rw [one_smul] at hd
  have he := ((hc.differentiable (by simp) (box X)).hasFDerivAt).comp_hasDerivAt_of_eq 0 hd
    (by simp)
  have hf : W.ray i X = (W.C.toWorld ∘ W.encode) ∘ (fun t : ℝ => box X + t • (box X - centre i)) := by
    funext t
    simp only [ray,world,Function.comp_apply]
    congr 2
    simp only [box,centre,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    exact Prod.ext (by dsimp; ring) rfl
  rw [hf]
  exact he

theorem ray_exterior (hq : 0 < TestSpheres.radiusSq q (z i)) (hx : residual q X (z i) = 0) :
    ∃ m, 0 < m ∧ HasDerivAt
      (fun t => residual q (W.localPoint (W.ray i X t)) (z i)) m 0 := by
  have hp := TestSpheres.outward_normal hq hx
  have hd := TestSpheres.residual_derivative q X (X-TestSpheres.center (z i)) 0 (z i)
  refine ⟨_,hp,?_⟩
  simpa only [ray,W.local_world,mul_zero,add_zero,Prod.mk.eta,sub_zero] using hd

theorem source_smooth (i : Fin 5) :
    ContMDiff 𝓘(ℝ,Plane) (𝓡 2) ∞ (W.source i) := by
  have hd : ContDiff ℝ ∞ (fun p : Plane => W.scale • foot i p + SphereQ.ctr x) :=
    ((contDiff_const (c := W.scale)).smul (foot_chart i).smooth).add contDiff_const
  exact (SphereQ.param_smooth x).comp hd.contMDiff

theorem source_old (i : Fin 5) (hp : ‖p‖ < 4) :
    f (W.source i p) = W.C.toWorld (WallSwitch.wall (W.scale • foot i p)) := by
  exact W.wall.chart (by linarith [W.pos,W.source_bound (site_bound (tag_some.mp (tag_foot i hp)))])

theorem source_value (R s : Values) (b : Signs) (i : Fin 5) (hp : ‖p‖ < 4) :
    W.mounted R s b (W.source i p) = W.C.toWorld (W.encode
      (arm i (polarities W.side b i) (R i) (s i) p)) := by
  rw [source,W.mounted_original _ _ _ (site_bound (tag_some.mp (tag_foot i hp))),
    assembly_foot _ _ _ _ hp]

theorem source_lift (h : Stage m n q) (b : Signs) (hx : study X)
    (he : W.slice m n q b y = W.world X) (hl : W.label y = some i) :
    ∃ p, ‖p‖ < 4 ∧ y = W.source i p ∧
      arm i (polarities W.side b i) (radii m n q i) 1 p = box X ∧ weights m n i = 1 := by
  have ht : site i (W.oldCode y) := tag_some.mp hl
  obtain ⟨hy,j,hj,hs,_⟩ := W.world_fibre h.config b hx he
  have hiji : j = i := Option.some.inj (hj.symm.trans hl)
  subst j
  let p := read i (W.oldCode y)
  have hu : y = W.source i p := by rw [source,show foot i p = W.oldCode y from foot_read i _,← hy]
  refine ⟨p,ht,hu,?_,hs.1⟩
  rw [slice,hu,W.source_value _ _ _ _ ht,hs.1,world] at he
  exact W.encode_chart.inj (W.C.forward.inj he)

theorem signed_preimage (hf : SphereQ.Imm f) (h : Stage m n q) (b : Signs) (hx : study X)
    (he : W.slice m n q b y = W.world X) (hl : W.label y = some i) :
    ∃ p, ‖p‖ < 4 ∧ y = W.source i p ∧
      let A := fderiv ℝ (W.slice m n q b ∘ W.source i) p
      0 < orientation (b i) * det (W.radial i X) (A e₁) (A e₂) := by
  obtain ⟨p,hp,hy,harm,hs⟩ := W.source_lift h b hx he hl
  let F := arm i (polarities W.side b i) (radii m n q i) 1
  have hR := (h.config.shapes i).radius
  have hm : Main (unbox (F p)) := by
    rw [show F p = box X from harm,unbox_box]
    exact hx.1
  have hj := cap_sign i hR hp (strict_of_main i _ hR hp hm)
  have heq : W.slice m n q b ∘ W.source i =ᶠ[𝓝 p] (W.C.toWorld ∘ W.encode) ∘ F := by
    filter_upwards [continuous_norm.continuousAt.eventually_lt continuousAt_const hp] with v hv
    simp only [Function.comp_apply,F,slice,W.source_value _ _ _ i hv,hs]
  have hd := (arm_smooth i (polarities W.side b i) (radii m n q i) hp.le).differentiableAt (by simp)
  refine ⟨p,hp,hy,?_⟩
  rw [heq.fderiv_eq,fderiv_comp p ((W.C.smooth.comp W.encode_smooth).differentiable
      (by simp) (F p)) hd,radial,← harm]
  exact W.physical_volume hf (b i) (F p) (F p - centre i)
    (fderiv ℝ F p e₁) (fderiv ℝ F p e₂) hj

end Mount.Window
