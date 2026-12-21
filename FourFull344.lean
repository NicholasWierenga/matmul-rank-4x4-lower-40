module

public import FourClass344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


namespace Chart
variable (c : Chart a η)
variable [IsAlgClosed K] (thin : Gen.Thin a.V η)
include thin

theorem lift (i j : I) (hi : c.quad i = 0) (eq : points a η i = points a η j) (k : K)
    (rel : ∀ g : coordinateHyperplane η, ∀ u, c.d g.val u i = k * c.d g.val u j)
    (z) (hz : z ∈ total a η) : z i = k * z j := by
  let D := a.V i - k • a.V j
  have shift := c.lift_d thin eq k rel
  let T : Test K →ₗ[K] V K := D.mulVecLin.comp ((mulVecBilin K K).flip (points a η i))
  have ker : L a η ≤ T.ker := by
    rw [c.L_eq]
    apply Submodule.span_le.mpr
    rintro _ ⟨f,u,v,rfl⟩
    change D *ᵥ (skew f u v *ᵥ points a η i) = 0
    rw [skew,sub_mulVec (vecMulVec _ _) (vecMulVec _ _),vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,op_smul_eq_smul,
      mulVec_sub,mulVec_smul,mulVec_smul,← rectWord_value,← rectWord_value]
    refine Or.resolve_left (smul_eq_zero.mp ?_) (show c.X i ≠ 0 from c.live i)
    rw [smul_sub,smul_comm (c.X i),smul_comm (c.X i),c.of_shift hi D shift,
      c.of_shift hi D shift,smul_comm,sub_self]
  let F := (LinearMap.proj i : (I → K) →ₗ[K] K) - k • LinearMap.proj j
  have sub : total a η ≤ F.ker := by
    apply iSup_le
    intro g
    rintro _ ⟨U,hU,rfl⟩
    have e : D *ᵥ (U *ᵥ points a η i) = 0 := ker hU
    unfold D at e
    rw [sub_mulVec,smul_mulVec,sub_eq_zero] at e
    change g.val ⬝ᵥ (a.V i *ᵥ (U *ᵥ points a η i)) -
      k * (g.val ⬝ᵥ (a.V j *ᵥ (U *ᵥ points a η j))) = 0
    rw [e,eq,dotProduct_smul,smul_eq_mul,sub_self]
  exact sub_eq_zero.mp (show z i - k*z j = 0 from sub hz)

theorem silent (i : I) (hi : c.quad i = 0) (dead : ¬ c.Live i)
    (z) (hz : z ∈ total a η) : z i = 0 := by
  have rel (g : coordinateHyperplane η) (u) : c.d g.val u i = 0 * c.d g.val u i := by
    rw [zero_mul]
    exact by_contra fun ne => dead ⟨hi,g,u,ne⟩
  exact (c.lift thin i i hi rfl 0 rel z hz).trans (zero_mul _)

theorem same {i j : I} (hi : c.Live i) (hj : c.Live j) (eq : c.param i = c.param j) :
    ∃ k : K, ∀ z ∈ total a η, z i = k * z j := by
  obtain ⟨k,hk⟩ := c.proportional hi hj eq
  exact ⟨k,c.lift thin i j hi.1 (c.param_eq hi.1 hj.1 eq) k
    (fun g u => hk _ (c.residual g u).1)⟩

theorem interpolate (safe : initialSafe a η) (nz : ∀ i, a.V i ≠ 0)
    (z) (hz : z ∈ total a η) :
    ∃ w ∈ delta a η, ∀ i, c.quad i = 0 → z i = w i := by
  have sub : delta a η ≤ total a η := by
    apply iSup_le
    intro g
    rintro _ ⟨T,hT,rfl⟩
    exact in_words (Submodule.mem_top (x:=g.val)) hT
  have eq (i j) (hi : c.Live i) (hj : c.Live j)
      (he : c.param i = c.param j) (w) (hw : w ∈ delta a η)
      (val : z j = w j) : z i = w i := by
    obtain ⟨k,hk⟩ := c.same thin hi hj he
    rw [hk _ hz,hk _ (sub hw),val]
  suffices ∃ w ∈ delta a η, ∀ i, c.Live i → z i = w i by
    obtain ⟨w,hw,ok⟩ := this
    refine ⟨w,hw,?_⟩
    intro i hi
    by_cases live : c.Live i
    · exact ok i live
    rw [c.silent thin i hi live _ hz,c.silent thin i hi live _ (sub hw)]
  by_cases none : ∀ i, ¬ c.Live i
  · exact ⟨0,Submodule.zero_mem _,fun i hi => (none i hi).elim⟩
  push Not at none
  obtain ⟨i,hi⟩ := none
  by_cases one : ∀ j, c.Live j → c.param j = c.param i
  · obtain ⟨g,u,n⟩ := hi.2
    let b := z i / c.d g.val u i
    refine ⟨_,(delta a η).smul_mem b (c.residual g u).1,?_⟩
    intro j hj
    exact eq _ _ hj hi (one _ hj) _ ((delta a η).smul_mem b (c.residual g u).1)
      (div_mul_cancel₀ _ n).symm
  push Not at one
  obtain ⟨j,hj,ne⟩ := one
  obtain ⟨x,hx,xn,xz⟩ := c.separate hi hj ne.symm
  obtain ⟨y,hy,yn,yz⟩ := c.separate hj hi ne
  let w := (z i/x i) • x + (z j/y j) • y
  have hw : w ∈ delta a η := Submodule.add_mem _ (Submodule.smul_mem _ _ hx)
    (Submodule.smul_mem _ _ hy)
  refine ⟨w,hw,?_⟩
  intro k hk
  by_cases ik : c.param i = c.param k
  · apply eq _ _ hk hi ik.symm _ hw
    simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,yz,mul_zero,add_zero,div_mul_cancel₀ _ xn]
  have jk : c.param j = c.param k :=
    by_contra fun neq => c.no_three safe nz hi hj hk ne.symm ik neq
  apply eq _ _ hk hj jk.symm _ hw
  simp only [w,Pi.add_apply,Pi.smul_apply,smul_eq_mul,xz,mul_zero,zero_add,div_mul_cancel₀ _ yn]

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.interpolate

