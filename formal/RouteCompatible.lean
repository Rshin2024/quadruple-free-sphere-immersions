import RouteTests

/-!
# From the incidence tests to compatibility on the whole punctured arc

Only the common initial center is deleted. In particular this conclusion
continues to hold when the radius used for the local tip model decreases.
-/
noncomputable section
open Set Filter Function Metric
namespace SphereQ.Route

abbrev Station := {u : Arc // u.2 ∈ Ioc (0:ℝ) 1}
def onArc (A : Curves) (t : ℝ) (u : Station) := val A t u.val
def Compatible (F : Movie) (A : Curves) (t : ℝ) :=
  Routing.Compatible (F t) (onArc A t)

/-- Unperturbed data on the collars and the old source. -/
structure Fixed (F : Movie) (A : Curves) (m : Sites) (b t : ℝ) : Prop where
  different : Injective (fun i => m i t)
  ends : ∀ i, A i t 1 = F t (m i t)
  clear : ∀ i q, q ∈ Ioc 0 b → ∀ x, F t x ≠ A i t q
  collars : ∀ u v : Station, u.val.2 ≤ b → v.val.2 ≤ b →
    onArc A t u = onArc A t v → u = v

variable {F : Movie} {A : Curves} {m : Sites} {b t : ℝ} {u v w : Station} {x y z : S}

theorem Fixed.at_end (s : Fixed F A m b t) (he : u.val.2 = 1) :
    onArc A t u = F t (m u.val.1 t) := by
  unfold onArc val
  rw [he,s.ends]

theorem Fixed.after (s : Fixed F A m b t) (he : F t x = onArc A t u) :
    b < u.val.2 :=
  lt_of_not_ge fun h => s.clear _ _ ⟨u.property.1,h⟩ x he

theorem Tests.one_all (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (s : Fixed F A m b t) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ex : F t x = onArc A t u) (ey : F t y = onArc A t u)
    (ez : F t z = onArc A t u) : False := by
  rcases u.property.2.eq_or_lt with h1|h1
  · rw [s.at_end h1] at ex ey ez
    exact h.foot_one ht _ hxy hxz hyz ex ey ez
  exact h.interior_one (u:=u.val) ht ⟨s.after ex,h1⟩ hxy hxz hyz ex ey ez

theorem Tests.two_all (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (s : Fixed F A m b t) (hn : u ≠ v) (he : onArc A t v = onArc A t u)
    (ex : F t x = onArc A t u) : False := by
  have hu := s.after ex
  have hv := s.after (ex.trans he.symm)
  rcases u.property.2.eq_or_lt with h1|h1 <;> rcases v.property.2.eq_or_lt with h2|h2
  · rw [s.at_end h1,s.at_end h2] at he
    apply h.foot_pair ht _ _ _ he
    exact fun e => hn (Subtype.ext (Prod.ext (s.different e.symm) (h1.trans h2.symm)))
  · exact h.foot_mix (u:=v.val) ht _ ⟨hv,h2⟩ (he.trans (s.at_end h1))
  · exact h.foot_mix (u:=u.val) ht _ ⟨hu,h1⟩ (he.symm.trans (s.at_end h2))
  exact h.interior_two (u:=u.val) (v:=v.val) ht ⟨hu,h1⟩ ⟨hv,h2⟩
    (mt Subtype.ext hn) he ex

theorem Tests.no_end (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (s : Fixed F A m b t) (hn : u ≠ v) (he : onArc A t v = onArc A t u) :
    u.val.2 < 1 :=
  u.property.2.lt_of_ne (fun e => h.two_all ht s hn he (s.at_end e).symm)

theorem Tests.with_fixed (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (s : Fixed F A m b t) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    (he : onArc A t v = onArc A t u) (hf : onArc A t w = onArc A t u)
    (hu : u.val.2 ≤ b) : False := by
  have hv : b < v.val.2 := lt_of_not_ge fun h' => huv (s.collars u v hu h' he.symm)
  have hw : b < w.val.2 := lt_of_not_ge fun h' => huw (s.collars u w hu h' hf.symm)
  exact h.fixed _ ht v.val w.val ⟨hv,h.no_end ht s huv.symm he.symm⟩
    ⟨hw,h.no_end ht s huw.symm hf.symm⟩ (mt Subtype.ext hvw) u.val hu he hf

theorem Tests.compatible (h : Tests F A m b) (ht : t ∈ Ioo (0:ℝ) 1)
    (s : Fixed F A m b t) : Compatible F A t := by
  refine ⟨fun _ _ _ _ => h.one_all ht s,fun _ _ _ => h.two_all ht s,?_⟩
  intro u v w huv huw hvw he hf
  have hu := h.no_end ht s huv he
  have hv := h.no_end ht s huv.symm he.symm
  have hw := h.no_end ht s huw.symm hf.symm
  rcases le_or_gt u.val.2 b with hu'|hu'
  · exact h.with_fixed ht s huv huw hvw he hf hu'
  rcases le_or_gt v.val.2 b with hv'|hv'
  · exact h.with_fixed ht s huv.symm hvw huw he.symm (hf.trans he.symm) hv'
  rcases le_or_gt w.val.2 b with hw'|hw'
  · exact h.with_fixed ht s huw.symm hvw.symm huv hf.symm (he.trans hf.symm) hw'
  exact h.interior_three (u:=u.val) (v:=v.val) (w:=w.val) ht
    ⟨hu',hu⟩ ⟨hv',hv⟩ ⟨hw',hw⟩ (mt Subtype.ext huv)
    (mt Subtype.ext huw) (mt Subtype.ext hvw) he hf

theorem Compatible.restrict {X : Type*} (h : Compatible F A t)
    {g : X → Y} {ι : X → Station} (hi : Injective ι)
    (hg : ∀ x, g x = onArc A t (ι x)) : Routing.Compatible (F t) g := by
  refine ⟨?_,?_,?_⟩
  · intro a x y z hxy hxz hyz hx hy hz
    rw [hg] at hx hy hz
    exact h.one _ _ _ _ hxy hxz hyz hx hy hz
  · intro a c x hn hc hx
    rw [hg,hg] at hc
    rw [hg] at hx
    exact h.two _ _ _ (hi.ne hn) hc hx
  · intro a c d hac had hcd hc hd
    rw [hg,hg] at hc hd
    exact h.three _ _ _ (hi.ne hac) (hi.ne had) (hi.ne hcd) hc hd

end SphereQ.Route
end
#print axioms SphereQ.Route.Tests.compatible
