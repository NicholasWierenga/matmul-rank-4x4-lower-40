module

public import PuncturedLift40

@[expose] public section

/-!
# Filling a missing label in a cyclic rotation

If the reciprocal identities of two rows agree away from one label,
their difference is supported on this label. Its output matrix vanishes
because both physical matrices kill the distinguished column.
-/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {b : Square K I} {f : V K} {i : I} {w : I → K}

def Accepted (b : Square K I) (f : V K) (w : I → K) (i : I)
    (s : V K) (X : M4 K) : Prop :=
  X *ᵥ f = 0 ∧ ∀ j ≠ i, w j * b.toCoefficients.beta X j = words b f s j

private theorem kill_output {s : V K} {X : M4 K} (hx : X *ᵥ f = 0) :
    gammaOut b (words b f s * b.toCoefficients.beta X) = 0 := by
  change gammaOut b (b.toCoefficients.alpha (vecMulVec f s) * _) = 0
  rw [gammaOut_mul,mul_vecMulVec,hx,zero_vecMulVec]

theorem Accepted.relation {s t : V K} {X Y : M4 K} (hx : Accepted b f w i s X)
    (hy : Accepted b f w i t Y) (hn : b.W i ≠ 0) :
    words b f s * b.toCoefficients.beta Y = words b f t * b.toCoefficients.beta X := by
  classical
  let z := words b f s * b.toCoefficients.beta Y - words b f t * b.toCoefficients.beta X
  have zero : gammaOut b z = 0 := by
    unfold z
    rw [map_sub,kill_output hy.1,kill_output hx.1,sub_zero]
  have eq : z = Pi.single i (z i) := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    rw [Pi.single_eq_of_ne h]
    unfold z
    rw [Pi.sub_apply,Pi.mul_apply,Pi.mul_apply,← hx.2 j h,← hy.2 j h]
    ring
  have zi : z i = 0 := by
    have sum : gammaOut b (Pi.single i (z i)) = z i • b.W i := by
      simp [gammaOut,Fintype.linearCombination_apply,Pi.single_apply]
    rw [eq,sum] at zero
    exact (smul_eq_zero.mp zero).resolve_right hn
  apply sub_eq_zero.mp
  change z = 0
  exact eq.trans (by rw [zi,Pi.single_zero])

theorem fill [Infinite K] (hf : f ≠ 0) (hn : b.W i ≠ 0) (live : ∀ j, b.U j *ᵥ f ≠ 0)
    (choose : ∀ s, ∃ X, Accepted b f w i s X) :
    ∃ z : fullZ b f, ∀ s X, Accepted b f w i s X → realize b f z s = X := by
  classical
  have proper (j : I) : ((LinearMap.proj j).comp (words b f)).ker ≠ ⊤ := by
    intro eq
    obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ (live j)
    have e : words b f v j = 0 := LinearMap.mem_ker.mp
      (show v ∈ ((LinearMap.proj j).comp (words b f)).ker by rw [eq];trivial)
    rw [words_apply,show pts b f j = b.U j *ᵥ f from rfl,hv] at e
    exact one_ne_zero e
  obtain ⟨t,ht⟩ := Submodule.exists_forall_notMem_of_forall_ne_top _ proper
  have tn (j) : words b f t j ≠ 0 := ht j
  obtain ⟨Y,hy⟩ := choose t
  let z : I → K := fun j => b.toCoefficients.beta Y j / words b f t j
  have code (s X) (hx : Accepted b f w i s X) :
      b.toCoefficients.beta X = words b f s * z := by
    funext j
    unfold z
    rw [Pi.mul_apply,← mul_div_assoc,eq_div_iff (tn j),mul_comm]
    exact congrFun (hy.relation hx hn) j
  have mem : z ∈ fullZ b f := by
    apply (fullZ_iff b f hf _).mpr
    intro s
    obtain ⟨X,hx⟩ := choose s
    refine ⟨X,?_,code s X hx⟩
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨r,rfl⟩
    change f ⬝ᵥ (r ᵥ* X) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,hx.1,dotProduct_zero]
  refine ⟨⟨z,mem⟩,fun s X hx => b.beta_injective ?_⟩
  rw [beta_realize,code s X hx]


variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K}
variable {u v : P3 K} {d : D3 a η J}

theorem rotate_endpoint [IsAlgClosed K] (rect : RectBound K 3 33)
    (rd : Ready a η J R f) (hr : Fintype.card I = 39)
    (hz : finrank K (Z3 a η J) ≤ 3) (hd : d ≠ 0)
    (fn : f ≠ 0) (hk : J.mulVecLin.ker = Submodule.span K {f})
    (ind : Independent u v) (hu : raw a η J d u = 0) (hv : raw a η J d v = 0) :
    ∃ z : fullZ a.rotate.rotate f, ∃ s t : V K,
      realize a.rotate.rotate f z s = vecMulVec η (u ᵥ* J) ∧
      realize a.rotate.rotate f z t = vecMulVec η (v ᵥ* J) := by
  obtain ⟨i,h⟩ := puncture rect rd hr hz hd hk ind hu hv
  have choose : ∀ s, ∃ X, Accepted a.rotate.rotate f d.val i s X := by
    intro s
    obtain ⟨A,hA⟩ := h s
    exact ⟨A*J,by rw [← mulVec_mulVec,rd.hf,mulVec_zero],hA⟩
  obtain ⟨z,hz'⟩ := fill fn (b:=a.rotate.rotate) (rd.nonzero i).2.1 rd.hw choose
  have obtain_row (r : P3 K) (rn : r ≠ 0) (h : raw a η J d r = 0) :
      ∃ s, realize a.rotate.rotate f z s = vecMulVec η (r ᵥ* J) := by
    obtain ⟨s,_,hs⟩ := first_in_line rect rd hr hk hd rn h
    refine ⟨s,hz' _ _ ⟨?_,?_⟩⟩
    · rw [vecMulVec_mulVec,← dotProduct_mulVec,rd.hf,dotProduct_zero,op_smul_eq_smul,zero_smul]
    intro j _
    change d.val j * word a η J r j = a.toCoefficients.gamma (vecMulVec f s) j
    rw [hs,Pi.mul_apply,mul_comm]
  obtain ⟨s,hs⟩ := obtain_row _ ind.nx hu
  obtain ⟨t,ht⟩ := obtain_row _ (fun h => ind.out (by rw [h]; exact Submodule.zero_mem _)) hv
  exact ⟨z,s,t,hs,ht⟩

end
end Length39.Three

#print axioms Length39.Three.rotate_endpoint
