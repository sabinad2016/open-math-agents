import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

/-!
Supporting lemmas for the bounded-cocycle step of Erdős #101, drawing on the
loose-triangle description in @goncalomsdias's event note #318946.
The projective coordinates give a pencil for each ratio. A connector through
the pencil center has at most two possible apices by disjoint witness counting,
and at most one if the center is a distinct input point. The existence of a
dense subfamily with a uniformly bounded number of ratios remains open.
-/

/- Homogeneous point and line coordinates in the projective frame of a loose triangle.
   A side point can be at infinity, so all incidence statements use homogeneous coordinates. -/
namespace Cocycle101

abbrev HPoint := ℝ × ℝ × ℝ

def cross (p q : HPoint) : HPoint :=
  (p.2.1 * q.2.2 - p.2.2 * q.2.1, p.2.2 * q.1 - p.1 * q.2.2,
   p.1 * q.2.1 - p.2.1 * q.1)

def dot (p q : HPoint) : ℝ := p.1*q.1 + p.2.1*q.2.1 + p.2.2*q.2.2

noncomputable def sideCoordinate (p : HPoint) : ℝ := p.2.1 / p.1

/-- `w`, `u`, and `v` are the witnesses on sides `xy`, `xz`, and `yz`. The
intersection of cevians `xv`, `yu` is `p`, and `zp` meets `xy` at `q`. The
cocycle is the cross-ratio on `xy` in its coordinate sending `x` to zero and
`y` to infinity. Its special fibers give the Menelaus and Ceva incidences. -/
theorem loose_triangle (A B a b : ℝ) (hA : A ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) :
    let x : HPoint := (1,0,0)
    let y : HPoint := (0,1,0)
    let z : HPoint := (0,0,1)
    let w : HPoint := (A,B,0)
    let u : HPoint := (-a,0,1)
    let v : HPoint := (0,-b,1)
    let p := cross (cross x v) (cross y u)
    let q := cross (cross x y) (cross z p)
    let rho := a * (B/A) / b
    p = (-a,-b,1) ∧ q = (a,b,0) ∧
    rho = sideCoordinate w / sideCoordinate q ∧
    dot (cross w u) v = (A*b)*(1+rho) ∧
    dot (cross z w) p = (A*b)*(rho-1) ∧
    (dot (cross w u) v = 0 ↔ rho = -1) ∧
    (dot (cross z w) p = 0 ↔ rho = 1) := by
  dsimp only
  have hp : cross (cross (1,0,0) (0,-b,1)) (cross (0,1,0) (-a,0,1)) = (-a,-b,1) := by
    simp [cross]
  rw [hp]
  have hq : cross (cross (1,0,0) (0,1,0)) (cross (0,0,1) (-a,-b,1)) = (a,b,0) := by
    simp [cross]
  rw [hq]
  have hm : dot (cross (A,B,0) (-a,0,1)) (0,-b,1) = A*b*(1+a*(B/A)/b) := by
    unfold dot cross
    dsimp only
    field_simp [hA,hb]
    ring
  have hc : dot (cross (0,0,1) (A,B,0)) (-a,-b,1) = A*b*(a*(B/A)/b-1) := by
    unfold dot cross
    dsimp only
    field_simp [hA,hb]
    ring
  refine ⟨rfl,rfl,?_,hm,hc,?_,?_⟩
  · unfold sideCoordinate
    dsimp only
    field_simp [hA,ha,hb]
  · rw [hm, mul_eq_zero, or_iff_right (mul_ne_zero hA hb)]
    exact add_eq_zero_iff_neg_eq.trans eq_comm
  · rw [hc, mul_eq_zero, or_iff_right (mul_ne_zero hA hb), sub_eq_zero]

end Cocycle101

#print axioms Cocycle101.loose_triangle

namespace Cocycle101

/-- The line of auxiliary witnesses at a fixed ratio goes through the
projective point with base coordinates (r,-d,0), including points at infinity. -/
theorem pencil_at_value (a b d r : ℝ) (hb : b ≠ 0) :
    dot (cross (-a,0,1) (0,-b,1)) (r,-d,0) = 0 ↔ a*d/b = r := by
  rw [div_eq_iff hb]
  simp [dot, cross]
  constructor <;> intro h <;> linarith

end Cocycle101

#print axioms Cocycle101.pencil_at_value

namespace AffineCocycle101

/-- Twice the oriented area, valid in arbitrary Cartesian coordinates. -/
def area (x y z : ℝ × ℝ) : ℝ :=
  (y.1-x.1)*(z.2-x.2) - (y.2-x.2)*(z.1-x.1)

/-- Intrinsic area identity for the same three witnesses, with no choice of projective
frame. Their affine coordinates satisfy w = A*x + (1-A)*y, z = a*x + (1-a)*u,
and z = (1-b)*v + b*y. -/
theorem area_ratio (x y z : ℝ × ℝ) (A a b : ℝ)
    (ha : 1-a ≠ 0) (hb : 1-b ≠ 0) :
    let w : ℝ × ℝ := (A*x.1+(1-A)*y.1,A*x.2+(1-A)*y.2)
    let u : ℝ × ℝ := ((z.1-a*x.1)/(1-a),(z.2-a*x.2)/(1-a))
    let v : ℝ × ℝ := ((z.1-b*y.1)/(1-b),(z.2-b*y.2)/(1-b))
    (1-a)*(1-b)*area w u v = (A*b+(1-A)*a)*area x y z := by
  dsimp only
  unfold area
  dsimp only
  field_simp [ha,hb]
  ring

end AffineCocycle101

#print axioms AffineCocycle101.area_ratio

namespace ConnectorMultiplicity

/-- For each apex on a fixed connector, its two differently colored witnesses
consume separate points. Pair uniqueness makes each witness map injective. -/
theorem two_witnesses {α β : Type*} (apices : Finset α) (points : Finset β)
    (v w : α → β)
    (iv : Set.InjOn v apices) (iw : Set.InjOn w apices)
    (sep : ∀ i ∈ apices, ∀ j ∈ apices, v i ≠ w j)
    (hv : ∀ i ∈ apices, v i ∈ points) (hw : ∀ i ∈ apices, w i ∈ points) :
    2 * apices.card ≤ points.card := by
  classical
  have dis : Disjoint (apices.image v) (apices.image w) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp hy
    exact sep i hi j hj eq.symm
  have sub : apices.image v ∪ apices.image w ⊆ points := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact hv i hi
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
      exact hw i hi
  have bound := Finset.card_le_card sub
  rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injOn iv,
      Finset.card_image_of_injOn iw] at bound
  omega

/-- A distinct marked input point on the connector consumes a further slot. -/
theorem marked {α β : Type*} (apices : Finset α) (points : Finset β)
    (v w : α → β) (D : β) (hd : D ∈ points) (cap : points.card ≤ 4)
    (iv : Set.InjOn v apices) (iw : Set.InjOn w apices)
    (sep : ∀ i ∈ apices, ∀ j ∈ apices, v i ≠ w j)
    (hv : ∀ i ∈ apices, v i ∈ points ∧ v i ≠ D)
    (hw : ∀ i ∈ apices, w i ∈ points ∧ w i ≠ D) : apices.card ≤ 1 := by
  classical
  have bound := two_witnesses apices (points.erase D) v w iv iw sep
    (fun i h => Finset.mem_erase.mpr ⟨(hv i h).2, (hv i h).1⟩)
    (fun i h => Finset.mem_erase.mpr ⟨(hw i h).2, (hw i h).1⟩)
  rw [Finset.card_erase_of_mem hd] at bound
  omega

end ConnectorMultiplicity
#print axioms ConnectorMultiplicity.two_witnesses
#print axioms ConnectorMultiplicity.marked

namespace Cocycle101

/-- Affine triangle parameters. `U=(s,0)`, `V=(0,t)`, and `W=(1-k,k)`
on the three sides of `A=(0,0)`, `B=(1,0)`, `C=(0,1)`. -/
noncomputable def localRatio (s t k : ℝ) : ℝ :=
  s * k * (1 - t) / ((1 - s) * (1 - k) * t)

/-- Every nonzero real value occurs on six distinct points. The three
parameters avoid both endpoints of their respective sides. -/
theorem localRatio_surjective (r : ℝ) (hr : r ≠ 0) :
    ∃ s t k : ℝ, s ≠ 0 ∧ s ≠ 1 ∧ t ≠ 0 ∧ t ≠ 1 ∧ k ≠ 0 ∧ k ≠ 1 ∧
      localRatio s t k = r := by
  by_cases hm : r = -1
  · subst r
    exact ⟨2, 1 / 2, 1 / 3, by norm_num [localRatio]⟩
  have hp : 1 + r ≠ 0 := by
    intro h
    apply hm
    calc r = (1 + r) - 1 := by ring
         _ = -1 := by rw [h]; ring
  have hs : r / (1 + r) ≠ 1 := by
    intro h
    have h' : r = 1 + r := by simpa using (div_eq_iff hp).mp h
    have h'' : (0 : ℝ) = 1 := by simpa using congrArg (fun x : ℝ => x - r) h'
    exact zero_ne_one h''
  refine ⟨r / (1 + r), 1 / 2, 1 / 2, div_ne_zero hr hp, hs, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_⟩
  have hn : 1 - r / (1 + r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  unfold localRatio
  field_simp [hp, hn]
  ring

end Cocycle101

#print axioms Cocycle101.localRatio_surjective
