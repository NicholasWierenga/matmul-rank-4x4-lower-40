module

public import FourAvoid344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! Within a conic class, proportionality of the projected words
lifts to the full contractions. -/
namespace Chart
variable (c : Chart a η)

theorem param_eq {i j : I} (hi : c.quad i = 0) (hj : c.quad j = 0)
    (eq : c.param i = c.param j) : points a η i = points a η j := by
  have scaled (u) : rectWord a η u i * c.X j = rectWord a η u j * c.X i := by
    obtain ⟨b,d,e,rfl⟩ := c.t.span u
    simp only [map_add,map_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    change (b*c.X i + d*c.Y i + e*c.Z' i) * c.X j = (b*c.X j + d*c.Y j + e*c.Z' j) * c.X i
    rw [← c.times' i hi,← c.times' j hj,← c.times i,← c.times j,eq]
    ring
  obtain ⟨r,hr⟩ := a.exists_normalizing_row η c.h.n.nonzero c.h.n.one
  have hx := scaled r
  rw [rectWord_value,rectWord_value,show r ⬝ᵥ points a η i = 1 from hr i,
    show r ⬝ᵥ points a η j = 1 from hr j,one_mul,one_mul] at hx
  apply word_equal a η c.h.n
  intro m hm
  rw [← rectWord_range _ _ c.h.n.nonzero] at hm
  obtain ⟨v,rfl⟩ := hm
  exact mul_right_cancel₀ (c.live i) (by rw [← scaled, hx])

theorem low [IsAlgClosed K] (D : M4 K) (k : K)
    (shift : ∀ u, D *ᵥ c.B' u - k • (D *ᵥ c.A u) ∈ Submodule.span K {η}) :
    D.rank ≤ 2 := by
  let X := Submodule.span K {η} ⊔ Submodule.span K {D *ᵥ c.A c.t.p}
  have sub : Submodule.span K {η} ≤ X := le_sup_left
  have step (u) (hu : D *ᵥ c.A u ∈ X) : D *ᵥ c.B' u ∈ X :=
    (X.sub_mem_iff_left (X.smul_mem k hu)).mp (sub (shift u))
  have p : D *ᵥ c.A c.t.p ∈ X := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have q : D *ᵥ c.A c.t.q ∈ X := by rw [A,c.fst];exact step _ p
  have r : D *ᵥ c.A c.t.r ∈ X := by rw [A,c.snd];exact step _ q
  have all : D.mulVecLin.range ≤ X := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨b,d,e,k',rfl⟩ := c.columns x
    rw [map_add,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
    exact X.add_mem (X.add_mem (X.add_mem (X.smul_mem b p) (X.smul_mem d q))
      (X.smul_mem e r)) (X.smul_mem k' (step _ r))
  apply (Submodule.finrank_mono all).trans
  exact (up_one _ _).trans_eq (by rw [finrank_span_singleton c.h.n.nonzero])

theorem lift_d [IsAlgClosed K] (thin : Gen.Thin a.V η)
    {i j : I} (eq : points a η i = points a η j) (k : K)
    (rel : ∀ g : coordinateHyperplane η, ∀ u, c.d g.val u i = k * c.d g.val u j)
    (u : Three K) :
    (a.V i - k • a.V j) *ᵥ c.B' u = c.param i • ((a.V i - k • a.V j) *ᵥ c.A u) := by
  let D := a.V i - k • a.V j
  have vx : c.X j = c.X i := by rw [X,rectWord_value,rectWord_value,eq]
  have vy : c.Y j = c.Y i := by rw [Y,rectWord_value,rectWord_value,eq]
  have shift (v) : D *ᵥ c.B' v - c.param i • (D *ᵥ c.A v) ∈ Submodule.span K {η} := by
    apply pair_span
    intro g
    have e := rel g v
    rw [(c.dot g.val v i).1,(c.dot g.val v j).1,vx,vy,← c.times i] at e
    apply mul_left_cancel₀ (c.live i)
    change c.X i * _ = c.X i * _
    unfold D
    simp only [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    linear_combination e
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp (shift u)
  have rz : r = 0 := by
    by_contra rn
    apply thin i j k (c.low D (c.param i) shift)
    apply (D.mulVecLin.range.smul_mem_iff rn).mp
    rw [hr]
    exact ⟨c.B' u - c.param i • c.A u,by change D *ᵥ _ = _;rw [mulVec_sub,mulVec_smul]⟩
  exact sub_eq_zero.mp (hr.symm.trans (by rw [rz,zero_smul]))

theorem of_shift {i : I} (hi : c.quad i = 0) (D : M4 K)
    (shift : ∀ u, D *ᵥ c.B' u = c.param i • (D *ᵥ c.A u))
    (f : Column a η) (u : Three K) :
    c.X i • (D *ᵥ arrow f u) = rectWord a η u i • (D *ᵥ arrow f c.t.p) := by
  obtain ⟨x,y,rfl⟩ := c.pair f
  have val (v : Three K) : D *ᵥ arrow (x • c.f + y • c.g) v =
      x • (D *ᵥ c.A v) + y • c.param i • (D *ᵥ c.A v) := by
    have e : arrow (x • c.f + y • c.g) v = x • c.A v + y • c.B' v := by
      apply (dotProductEquiv K (Fin 4)).injective
      apply LinearMap.ext
      intro w
      change arrow _ _ ⬝ᵥ w = (_ + _) ⬝ᵥ w
      rw [dotProduct_comm,dotProduct_comm _ w,dotProduct_add,dotProduct_smul,dotProduct_smul,
        A,B',arrow_val,arrow_val,arrow_val]
      rfl
    rw [e,mulVec_add,mulVec_smul,mulVec_smul,shift]
  have q : D *ᵥ c.A c.t.q = c.param i • (D *ᵥ c.A c.t.p) := by rw [A,c.fst];exact shift _
  have r : D *ᵥ c.A c.t.r = c.param i • (D *ᵥ c.A c.t.q) := by rw [A,c.snd];exact shift _
  rw [val,val]
  obtain ⟨b,d,e,rfl⟩ := c.t.span u
  simp only [map_add,map_smul,mulVec_add,mulVec_smul,r,q,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  rw [show rectWord a η c.t.r i = _ from (c.times' i hi).symm,
    show rectWord a η c.t.q i = _ from (c.times i).symm]
  unfold Y X
  rw [show rectWord a η c.t.q i = _ from (c.times i).symm]
  unfold X
  module

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.of_shift

