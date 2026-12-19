import Certificate

/-!
# Coordinates for a switch at one wall

The source is the oriented yz-plane. The two lateral feet use outward
coordinates along -y and -z. The bubble uses outward coordinates along
the bisector in the positive quadrant. The two coordinates at each foot
are positively oriented in the wall.
-/
noncomputable section
open Set Filter Metric MarkedDisks MarkedProfile
open scoped ContDiff Topology
namespace WallSwitch


abbrev Pt := FixedFoot.Point

def Sign (k : ℝ) : Prop := k = -1 ∨ k = 1

variable {k L η s : ℝ}

theorem Sign.sq (h : Sign k) : k ^ 2 = 1 := by
  rcases h with rfl|rfl <;> norm_num

theorem Sign.abs (h : Sign k) (x : ℝ) : |k*x| = |x| := by
  rcases h with rfl|rfl <;> simp

theorem Sign.mul (h : Sign k) (x : ℝ) : k*(k*x) = x := by
  rcases h with rfl|rfl <;> simp

section Charts

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : F → G}

structure Chart (f : E → F) : Prop where
  smooth : ContDiff ℝ ∞ f
  inj : Function.Injective f
  rank : ∀ p, Function.Injective (fderiv ℝ f p)

theorem Chart.of_inverse {r : F → E} (hf : ContDiff ℝ ∞ f)
    (hr : ContDiff ℝ ∞ r) (hi : Function.LeftInverse r f) : Chart f := by
  refine ⟨hf, hi.injective, fun p => ?_⟩
  have he := fderiv_comp p (hr.differentiable (by simp) (f p))
    (hf.differentiable (by simp) p)
  rw [hi.id, fderiv_id] at he
  exact Function.LeftInverse.injective
    (g := fderiv ℝ r (f p)) (fun v => congrArg (fun d : E →L[ℝ] E => d v) he.symm)

theorem rank_comp {p : E} (hf : ContDiffAt ℝ ∞ f p) (hg : ContDiffAt ℝ ∞ g (f p))
    (rf : Function.Injective (fderiv ℝ f p)) (rg : Function.Injective (fderiv ℝ g (f p))) :
    Function.Injective (fderiv ℝ (g ∘ f) p) := by
  rw [fderiv_comp p (hg.differentiableAt (by simp)) (hf.differentiableAt (by simp))]
  exact rg.comp rf

theorem Chart.comp (hg : Chart g) (hf : Chart f) : Chart (g ∘ f) :=
  ⟨hg.smooth.comp hf.smooth, hg.inj.comp hf.inj,
    fun p => rank_comp hf.smooth.contDiffAt hg.smooth.contDiffAt (hf.rank p) (hg.rank _)⟩

end Charts

def vec : ℝ × ℝ →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => WithLp.toLp 2 ![x.1,x.2]
    map_add' := by intro x y; ext i; fin_cases i <;> rfl
    map_smul' := by intro c x; ext i; fin_cases i <;> rfl }

@[simp] theorem vec_zero (x : ℝ × ℝ) : vec x 0 = x.1 := rfl
@[simp] theorem vec_one (x : ℝ × ℝ) : vec x 1 = x.2 := rfl
@[simp] theorem vec_eta (p : Plane) : vec (p 0,p 1) = p := by
  ext i
  fin_cases i <;> rfl

def wall : Plane →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => (0,p 0,p 1)
    map_add' := by intro x y; simp
    map_smul' := by intro c x; simp }

theorem wall_chart : Chart wall :=
  Chart.of_inverse wall.contDiff (vec.contDiff.comp contDiff_snd)
    (fun p => vec_eta p)

def origin (s : ℝ) : Pt := (s,0,0)

def distSq (s : ℝ) (X : Pt) : ℝ := (X.1-s)^2 + X.2.1^2 + X.2.2^2

theorem abs_plane (p : Plane) : |p 0| ≤ ‖p‖ ∧ |p 1| ≤ ‖p‖ := by
  constructor <;> apply abs_le_of_sq_le_sq _ (norm_nonneg p) <;>
    rw [plane_norm] <;> linarith [sq_nonneg (p 0),sq_nonneg (p 1)]

/-- Coordinates of the unit ray in the wall. -/
def a : Fin 3 → ℝ
  | 0 => -1
  | 1 => 0
  | 2 => (Real.sqrt 2)⁻¹

def b : Fin 3 → ℝ
  | 0 => 0
  | 1 => -1
  | 2 => (Real.sqrt 2)⁻¹

theorem unit (i : Fin 3) : a i ^ 2 + b i ^ 2 = 1 := by
  fin_cases i <;> norm_num [a,b, inv_pow]

def turn (i : Fin 3) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => vec (a i * p 0 - b i * p 1, b i * p 0 + a i * p 1)
    map_add' := by
      intro x y
      ext j
      fin_cases j <;> simp <;> ring
    map_smul' := by
      intro c x
      ext j
      fin_cases j <;> simp <;> ring }

def back (i : Fin 3) : Plane →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap {
    toFun := fun p => vec (a i * p 0 + b i * p 1, -b i * p 0 + a i * p 1)
    map_add' := by
      intro x y
      ext j
      fin_cases j <;> simp <;> ring
    map_smul' := by
      intro c x
      ext j
      fin_cases j <;> simp <;> ring }

@[simp] theorem turn_zero (i : Fin 3) (p : Plane) :
    turn i p 0 = a i * p 0 - b i * p 1 := rfl
@[simp] theorem turn_one (i : Fin 3) (p : Plane) :
    turn i p 1 = b i * p 0 + a i * p 1 := rfl
@[simp] theorem back_zero (i : Fin 3) (p : Plane) :
    back i p 0 = a i * p 0 + b i * p 1 := rfl
@[simp] theorem back_one (i : Fin 3) (p : Plane) :
    back i p 1 = -b i * p 0 + a i * p 1 := rfl

@[simp] theorem back_turn (i : Fin 3) (p : Plane) : back i (turn i p) = p := by
  ext j
  fin_cases j <;> simp
  · linear_combination p 0 * unit i
  · linear_combination p 1 * unit i

@[simp] theorem turn_back (i : Fin 3) (p : Plane) : turn i (back i p) = p := by
  ext j
  fin_cases j <;> simp
  · linear_combination p 0 * unit i
  · linear_combination p 1 * unit i

theorem turn_norm (i : Fin 3) (p : Plane) : ‖turn i p‖ = ‖p‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [plane_norm, turn_zero, turn_one]
  linear_combination (p 0 ^ 2 + p 1 ^ 2) * unit i

/-- The global location of a point with coordinates p at foot i. -/
def site (L : ℝ) (i : Fin 3) (p : Plane) : Plane :=
  turn i (vec (7*L,0) + p)

def locate (L : ℝ) (i : Fin 3) (p : Plane) : Plane :=
  back i p - vec (7*L,0)

@[simp] theorem site_locate (L : ℝ) (i : Fin 3) (p : Plane) :
    site L i (locate L i p) = p := by simp [site, locate]

@[simp] theorem locate_site (L : ℝ) (i : Fin 3) (p : Plane) :
    locate L i (site L i p) = p := by simp [site, locate]

theorem locate_chart (L : ℝ) (i : Fin 3) : Chart (locate L i) :=
  Chart.of_inverse ((back i).contDiff.sub contDiff_const)
    ((turn i).contDiff.comp (contDiff_const.add contDiff_id)) (site_locate L i)

theorem site_chart (L : ℝ) (i : Fin 3) : Chart (site L i) :=
  Chart.of_inverse ((turn i).contDiff.comp (contDiff_const.add contDiff_id))
    (locate_chart L i).smooth (locate_site L i)

/-- Change the horizontal coordinates from an axial ray frame to the wall frame. -/
def place (i : Fin 3) (Z : Pt) : Pt :=
  (Z.1, a i * Z.2.1 - b i * Z.2.2, b i * Z.2.1 + a i * Z.2.2)

def unplace (i : Fin 3) (X : Pt) : Pt :=
  (X.1, a i * X.2.1 + b i * X.2.2, -b i * X.2.1 + a i * X.2.2)

theorem place_chart (i : Fin 3) : Chart (place i) := by
  refine Chart.of_inverse (r := unplace i) ?_ ?_ ?_
  · unfold place; fun_prop
  · unfold unplace; fun_prop
  · rintro ⟨x,q,v⟩
    exact Prod.ext rfl (Prod.ext
      (congrArg (fun p : Plane => p 0) (back_turn i (vec (q,v))))
      (congrArg (fun p : Plane => p 1) (back_turn i (vec (q,v)))))

theorem placed_sq (i : Fin 3) (s : ℝ) (Z : Pt) :
    distSq s (place i Z) = distSq s Z := by
  simp only [distSq,place]
  linear_combination (Z.2.1^2 + Z.2.2^2) * unit i

theorem site_wall (L : ℝ) (i : Fin 3) (p : Plane) :
    place i (0, 7*L + p 0, p 1) = wall (site L i p) := by
  change _ = (0,site L i p 0,site L i p 1)
  simp [place,site]
  constructor <;> ring

end WallSwitch
end
