import MotionCenter
import Room

/-! # Fitting the moving room to a prescribed path of centers -/
noncomputable section
open Set Filter Function Metric
open scoped Topology ContDiff Manifold
namespace SphereQ.Attachments
open WallSwitch (Ambient)
open GP (cutoff cutoff_off cutoff_smooth)
open Access (shift)

variable {u : U} {f g : Map} {K N : Kit} {a b d : Y} {F : Movie} {c : ℝ → Y}

theorem trace_pointed (hf : Good {a}ᶜ f) (hg : Good {a}ᶜ g) (hj : Joined {a}ᶜ f g)
    (hb : JoinedIn (range f)ᶜ a b) (hd : JoinedIn (range g)ᶜ a d) :
    Trace {a}ᶜ f b g d := by
  have h : Trace {a}ᶜ f a g a := by
    obtain ⟨F,hF,h0,h1⟩ := hj
    exact ⟨F,fun _ => a,hF,contDiff_const,h0,rfl,h1,rfl,fun t => (hF.good t).inside⟩
  exact ((trace_static hf hb.symm).trans h).trans (trace_static hg hd)

theorem shift_near (hf : Smooth F) (hc : ContDiff ℝ ∞ c) (h : ∀ t x, F t x ≠ c t) :
    ∀ᶠ B in 𝓝 (0:Y), ∀ t ∈ I, ∀ x, F t x ≠ shift c B t := by
  apply isCompact_Icc.eventually_forall_of_forall_eventually
  intro t _
  apply uniform_eventual
  intro x
  have hs : Continuous (fun z : (Y × ℝ) × S => F z.1.2 z.2 - shift c z.1.1 z.1.2) :=
    (hf.cont.comp (continuous_fst.snd.prodMk continuous_snd)).sub
      ((hc.continuous.comp continuous_fst.snd).add
        ((cutoff_smooth.continuous.comp continuous_fst.snd).smul continuous_fst.fst))
  have hn : F t x - shift c 0 t ≠ 0 := by simpa [shift] using sub_ne_zero.mpr (h t x)
  filter_upwards [(hs.tendsto ((0,t),x)).eventually (eventually_ne_nhds hn)] with z hz
  exact sub_ne_zero.mp hz

structure Travel (u : U) (f : Map) (b : Y) (g : Map) (d : Y) (F : Movie) (c : ℝ → Y) : Prop where
  allowed : Allowed u F
  smooth : ContDiff ℝ ∞ c
  left : F 0 = f
  start : c 0 = b
  right : F 1 = g
  stop : c 1 = d
  away : ∀ t ∈ I, ∀ x, F t x ≠ c t
  inside : ∀ t ∈ I, c t ∈ u

theorem Trace.avoid (h : Trace {a}ᶜ f b g d) (hb : b ≠ a) (hd : d ≠ a) :
    ∃ F c, Travel {a}ᶜ f b g d F c := by
  obtain ⟨F,c,hF,hc,h0,c0,h1,c1,h⟩ := h
  obtain ⟨B,hB,ha⟩ := Route.choose_near (shift_near hF.smooth hc h) (Access.point_ae hc a)
  have h₀ : shift c B 0 = b := by simp [shift,cutoff_off (t:=0) (by simp),c0]
  have h₁ : shift c B 1 = d := by simp [shift,cutoff_off (t:=1) (by simp),c1]
  refine ⟨F,shift c B,hF,Access.shift_smooth hc B,h0,h₀,h1,h₁,hB,?_⟩
  intro t ht
  change shift c B t ≠ a
  rcases ht.1.eq_or_lt with he|he
  · rwa [← he,h₀]
  rcases ht.2.eq_or_lt with he'|he'
  · rwa [he',h₁]
  exact ha t ⟨he,he'⟩

structure Chambers (u : U) (f : Map) (K : Kit) (g : Map) (N : Kit)
    (F : Movie) (Q : ℝ → Ambient) : Prop where
  allowed : Allowed u F
  left : F 0 = f
  right : F 1 = g
  world : ContDiff ℝ ∞ (fun z : ℝ × Y => (Q z.1).toWorld z.2)
  local_map : ContDiff ℝ ∞ (fun z : ℝ × Y => (Q z.1).toLocal z.2)
  start : (Q 0).toWorld =ᶠ[𝓝 0] K.room.toWorld
  finish : (Q 1).toWorld =ᶠ[𝓝 0] N.room.toWorld
  away : ∀ t ∈ I, ∀ x, F t x ≠ (Q t).toWorld 0
  inside : ∀ t ∈ I, (Q t).toWorld 0 ∈ u

theorem Trace.rooms (h : Trace {a}ᶜ f K.center g N.center)
    (hk : Valid {a}ᶜ f K) (hn : Valid {a}ᶜ g N)
    (hs : 0 < handed K * handed N) :
    ∃ F Q, Chambers {a}ᶜ f K g N F Q := by
  obtain ⟨F,c,hc⟩ := h.avoid hk.center hn.center
  obtain ⟨Q,hQ,hL,h0,h₀,h₁⟩ := Rooms.connect K.room N.room hs hc.smooth hc.start hc.stop
  exact ⟨F,Q,hc.allowed,hc.left,hc.right,hQ,hL,h₀,h₁,
    fun t ht x => by rw [h0];exact hc.away _ ht x,
    fun t ht => by rw [h0];exact hc.inside _ ht⟩

end SphereQ.Attachments
end
#print axioms SphereQ.Attachments.trace_pointed
#print axioms SphereQ.Attachments.Trace.rooms
