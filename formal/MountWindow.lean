import MountFibers

/-!
# Shrinking the experiment to a single regular foot

Both sides of an isolated old sheet are available. A reflection in the
local wall exchanges the two sides and is accompanied by a reversal
of all source signs. The scale is independent of the auxiliary parameters
and of the five independent coorientation choices.
-/

noncomputable section
namespace Mount
open Set Filter Topology Metric MarkedDisks
open WallSwitch (Chart vec wall distSq Wall Ambient)
open TestSpheres (Pt Param z orientation)
open SphereQ (S Map U)
open scoped ContDiff

def reflect (e : Bool) (Y : Pt) : Pt := (orientation e * Y.1,Y.2)
def polarities (e : Bool) (b : Signs) : Signs := fun i => xor e (b i)

theorem reflected_sign (e : Bool) (b : Signs) (i : Fin 5) :
    orientation e * orientation (polarities e b i) = orientation (b i) := by
  unfold polarities
  cases e <;> cases b i <;> norm_num [orientation]

@[simp] theorem reflect_reflect (e : Bool) (Y : Pt) : reflect e (reflect e Y) = Y :=
  Prod.ext ((orient e).mul _) rfl

@[simp] theorem reflect_wall (e : Bool) (p : Plane) : reflect e (wall p) = wall p :=
  Prod.ext (mul_zero _) rfl

theorem reflect_chart (e : Bool) : Chart (reflect e) :=
  Chart.of_inverse (r := reflect e) (by unfold reflect; fun_prop)
    (by unfold reflect; fun_prop) (reflect_reflect e)

theorem reflect_sq (e : Bool) (Y : Pt) : distSq 0 (reflect e Y) = distSq 0 Y := by
  simp only [distSq,reflect,sub_zero,mul_pow,(orient e).sq,one_mul]

theorem dist_smul (a : ℝ) (Y : Pt) : distSq 0 (a • Y) = a^2 * distSq 0 Y := by
  simp only [distSq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  ring

structure Window (f : Map) (x : S) (u : U) where
  C : Ambient
  L : ℝ
  side : Bool
  wall : Wall f x u C L

variable {f : Map} {x y : S} {u : U} {R s : Values} {p : Plane} {X Y : Pt}

theorem windows (hf : SphereQ.Imm f) (hx : ∀ y, f y = f x → y = x) (hu : u ∈ 𝓝 (f x)) :
    ∃ C : Ambient, ∃ ε > (0:ℝ), ∀ L ∈ Ioo (0:ℝ) ε, ∀ e : Bool,
      ∃ W : Window f x u, W.C = C ∧ W.L = L ∧ W.side = e := by
  obtain ⟨C,r,hr,h⟩ := WallSwitch.wall_exists hf hx hu
  exact ⟨C,r,hr,fun L hL e => ⟨⟨C,L,e,h L hL⟩,rfl,rfl,rfl⟩⟩

namespace Window
variable (W : Window f x u)

def scale := W.L / 1000
theorem pos : 0 < W.L := W.wall.positive
theorem scale_pos : 0 < W.scale := div_pos W.pos (by norm_num)
theorem scale_ne : W.scale ≠ 0 := W.scale_pos.ne'

def encode (Y : Pt) := W.scale • reflect W.side Y
def decode (Y : Pt) := reflect W.side (W.scale⁻¹ • Y)
def world (X : Pt) := W.C.toWorld (W.encode (box X))
def localPoint (Y : Pt) := unbox (W.decode (W.C.toLocal Y))
def original (p : Plane) := WallSwitch.patch x (W.scale • p)
def oldCode (y : S) := W.scale⁻¹ • WallSwitch.code f W.C y

@[simp] theorem decode_encode (Y : Pt) : W.decode (W.encode Y) = Y := by
  rw [decode,encode,inv_smul_smul₀ W.scale_ne,reflect_reflect]
@[simp] theorem encode_decode (Y : Pt) : W.encode (W.decode Y) = Y := by
  rw [decode,encode,reflect_reflect,smul_inv_smul₀ W.scale_ne]
@[simp] theorem local_world (X : Pt) : W.localPoint (W.world X) = X := by
  rw [localPoint,world,W.C.left,decode_encode,unbox_box]
@[simp] theorem world_local (Y : Pt) : W.world (W.localPoint Y) = Y := by
  rw [world,localPoint,box_unbox,encode_decode,W.C.right]

theorem encode_smooth : ContDiff ℝ ∞ W.encode :=
  (contDiff_const (c := W.scale)).smul (reflect_chart W.side).smooth
theorem decode_smooth : ContDiff ℝ ∞ W.decode :=
  (reflect_chart W.side).smooth.comp (f := fun Y : Pt => W.scale⁻¹ • Y)
    (by fun_prop)
theorem encode_chart : Chart W.encode :=
  Chart.of_inverse W.encode_smooth W.decode_smooth W.decode_encode
theorem world_chart : Chart W.world :=
  W.C.forward.comp (W.encode_chart.comp box_chart)
theorem local_chart : Chart W.localPoint :=
  Chart.of_inverse ((show ContDiff ℝ ∞ unbox by unfold unbox; fun_prop).comp
    (W.decode_smooth.comp W.C.inverse_smooth)) W.world_chart.smooth W.world_local

theorem original_injective : Function.Injective W.original :=
  (WallSwitch.patch_injective x).comp (smul_right_injective Plane W.scale_ne)

theorem encode_bound (h : distSq 0 Y ≤ 3000^2) : distSq 0 (W.encode Y) ≤ (3*W.L)^2 := by
  rw [encode,dist_smul,reflect_sq]
  calc
    _ ≤ W.scale ^ 2 * 3000^2 := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by unfold scale; ring

theorem source_bound (hp : ‖p‖ ≤ 40) : ‖W.scale • p‖ ≤ W.L := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos W.scale_pos]
  have h := mul_le_mul_of_nonneg_left hp W.scale_pos.le
  unfold scale at h ⊢
  linarith [W.pos]

def board (R s : Values) (b : Signs) (p : Plane) :=
  W.encode (assembly R s (polarities W.side b) (W.scale⁻¹ • p))

def mounted (R s : Values) (b : Signs) : Map :=
  WallSwitch.graft f W.C W.L (W.board R s b)

theorem board_eq (R s : Values) (b : Signs) (p : Plane) :
    W.board R s b (W.scale • p) = W.encode (assembly R s (polarities W.side b) p) := by
  rw [board,inv_smul_smul₀ W.scale_ne]

theorem encode_wall (p : Plane) : W.encode (WallSwitch.wall (W.scale⁻¹ • p)) = WallSwitch.wall p := by
  rw [encode,reflect_wall,map_smul,smul_inv_smul₀ W.scale_ne]

theorem mounted_original (R s : Values) (b : Signs) (hp : ‖p‖ ≤ 40) :
    W.mounted R s b (W.original p) =
      W.C.toWorld (W.encode (assembly R s (polarities W.side b) p)) := by
  rw [mounted,original,W.wall.graft_chart _ (by linarith [W.source_bound hp,W.pos]),W.board_eq]

theorem oldCode_original (hp : ‖p‖ ≤ 40) : W.oldCode (W.original p) = p := by
  rw [oldCode,original,WallSwitch.code,WallSwitch.coords,
    W.wall.chart (by linarith [W.source_bound hp,W.pos]),W.C.left,WallSwitch.transverse_wall,
    inv_smul_smul₀ W.scale_ne]

theorem outside (R s : Values) (b : Signs)
    (hy : (8*W.L)^2 ≤ distSq 0 (WallSwitch.coords f W.C y)) :
    W.mounted R s b y = f y := by
  rw [mounted,WallSwitch.graft]
  split
  · rename_i hh
    have h' : distSq 0 (WallSwitch.coords f W.C y) ≤ (20*W.L)^2 := by nlinarith
    rw [(W.wall.exact h').1,WallSwitch.wall_sq] at hy
    have hm : 40 < ‖W.scale⁻¹ • WallSwitch.code f W.C y‖ := by
      have ht := (sq_le_sq₀ (show 0 ≤ 8*W.L by linarith [W.pos]) (norm_nonneg _)).mp hy
      by_contra! hn
      have hb := W.source_bound hn
      rw [smul_inv_smul₀ W.scale_ne] at hb
      linarith [W.pos]
    rw [board,assembly_outer _ _ _ hm,W.encode_wall]
    exact (W.wall.old h').symm
  rfl

theorem changed (h : Valid R s) (b : Signs) (he : W.mounted R s b y ≠ f y) :
    distSq 0 (WallSwitch.coords f W.C y) < (8*W.L)^2 ∧
    distSq 0 (W.C.toLocal (W.mounted R s b y)) ≤ (3*W.L)^2 := by
  have hy : distSq 0 (WallSwitch.coords f W.C y) < (8*W.L)^2 :=
    lt_of_not_ge fun hn => he (W.outside R s b hn)
  have hh : distSq 0 (WallSwitch.coords f W.C y) < (16*W.L)^2 := by nlinarith
  have hn : assembly R s (polarities W.side b) (W.oldCode y) ≠ WallSwitch.wall (W.oldCode y) := by
    intro hq
    apply he
    rw [mounted,WallSwitch.graft,if_pos hh,board,← oldCode,hq,oldCode,W.encode_wall]
    exact (W.wall.old (by nlinarith)).symm
  rw [mounted,WallSwitch.graft,if_pos hh,W.C.left]
  exact ⟨hy,W.encode_bound (h.support _ _ hn).2⟩

theorem inside (h : Valid R s) (hf : ∀ y, f y ∈ u) (b : Signs) (y : S) :
    W.mounted R s b y ∈ u := by
  by_cases he : W.mounted R s b y = f y
  · rw [he]; exact hf _
  have hs := (W.changed h b he).2
  have hi := W.wall.inside (W.C.toLocal (W.mounted R s b y)) (by nlinarith)
  rwa [W.C.right] at hi

theorem mounted_zero (R : Values) (b : Signs) : W.mounted R 0 b = f := by
  funext y
  rw [mounted,WallSwitch.graft]
  split
  · rename_i hh
    rw [board,assembly_zero,W.encode_wall]
    exact (W.wall.old (by nlinarith)).symm
  rfl

end Window
end Mount
