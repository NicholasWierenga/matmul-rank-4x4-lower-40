module

public import FourChart344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

def skew (f : Column a η) (u v : Three K) : Test K :=
  vecMulVec (arrow f v) u - vecMulVec (arrow f u) v

def S (a : Rect K I) (η : V K) : Submodule K (Test K) :=
  Submodule.span K {T | ∃ f : Column a η, ∃ u v, T = skew f u v}

theorem inS (f : Column a η) (u v : Three K) : skew f u v ∈ S a η :=
  Submodule.subset_span ⟨f,u,v,rfl⟩

def G (a : Rect K I) (η : V K) :=
  (matrixTracePairing.flip.comp (S a η).subtype).flip.ker

theorem pairing (C : Left (K:=K)) (f : Column a η) (u v : Three K) :
    matrixTracePairing C (skew f u v) =
      (u ᵥ* C) ⬝ᵥ arrow f v - (v ᵥ* C) ⬝ᵥ arrow f u := by
  rw [skew,map_sub,matrixTracePairing_apply,matrixTracePairing_apply,vecMulVec_mul,vecMulVec_mul,
    trace_vecMulVec,trace_vecMulVec,dotProduct_comm,dotProduct_comm (arrow f u)]

theorem inG {C : Left (K:=K)} (hc : rowLinearEquiv C ∈ jointSymmetrizer (B a η)) :
    C ∈ G a η := by
  have le : S a η ≤ (matrixTracePairing C).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,u,v,rfl⟩
    rw [SetLike.mem_coe,LinearMap.mem_ker,pairing,arrow_val,arrow_val,sub_eq_zero]
    apply congrArg f
    apply Subtype.ext
    apply LinearMap.ext
    intro z
    change response a η v (u ᵥ* C) z = response a η u (v ᵥ* C) z
    rw [response_val,response_val]
    have eq := hc z v u
    simp only [rowLinearEquiv_apply,vecMulLinear_apply] at eq
    exact congrArg Subtype.val eq
  apply LinearMap.mem_ker.mpr
  exact LinearMap.ext fun T => le T.property

theorem G_sym {C : Left (K:=K)} (hc : C ∈ G a η) (f : Column a η) (u v : Three K) :
    (u ᵥ* C) ⬝ᵥ arrow f v = (v ᵥ* C) ⬝ᵥ arrow f u := by
  rw [← sub_eq_zero,← pairing]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hc) ⟨_,inS f u v⟩

namespace Chart
variable (c : Chart a η)

theorem row_zero [IsAlgClosed K] (x : V K)
    (x₀ : x ⬝ᵥ c.A c.t.p = 0) (x₁ : x ⬝ᵥ c.A c.t.q = 0)
    (x₂ : x ⬝ᵥ c.A c.t.r = 0) (x₃ : x ⬝ᵥ c.B' c.t.r = 0) : x = 0 := by
  by_contra h
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one x h
  obtain ⟨b,d,e,k,rfl⟩ := c.columns v
  rw [dotProduct_comm] at hv
  simp only [dotProduct_add,dotProduct_smul,x₀,x₁,x₂,x₃,smul_zero,add_zero] at hv
  exact zero_ne_one hv

theorem determine [IsAlgClosed K] {C : Left (K:=K)} (hc : C ∈ G a η)
    (first : c.t.p ᵥ* C = 0) (q : (c.t.q ᵥ* C) ⬝ᵥ c.B' c.t.r = 0)
    (r : (c.t.r ᵥ* C) ⬝ᵥ c.B' c.t.r = 0) : C = 0 := by
  have x (v : Three K) (f : Column a η) : (v ᵥ* C) ⬝ᵥ arrow f c.t.p = 0 := by
    rw [G_sym hc,first,zero_dotProduct]
  have y (v : Three K) : (v ᵥ* C) ⬝ᵥ arrow c.f c.t.q = 0 := by rw [c.fst,x]
  have qz : c.t.q ᵥ* C = 0 := c.row_zero _ (x _ _) (y _)
    ((G_sym hc c.f _ _).trans (y _)) q
  have rz : c.t.r ᵥ* C = 0 := c.row_zero _ (x _ _) (y _) (by
    unfold A
    rw [c.snd,G_sym hc,qz,zero_dotProduct]) r
  apply rowLinearEquiv.injective
  rw [map_zero]
  apply LinearMap.ext
  intro x
  obtain ⟨b,d,e,rfl⟩ := c.t.span x
  simp only [rowLinearEquiv_apply,vecMulLinear_apply,add_vecMul,smul_vecMul,
    first,qz,rz,smul_zero,add_zero,LinearMap.zero_apply]

include c in
theorem sixG [IsAlgClosed K] : finrank K (G a η) ≤ 6 := by
  let f := (dotProductBilin K K).flip (c.B' c.t.r)
  let read := ((vecMulBilin K K c.t.p).prod ((f.comp (vecMulBilin K K c.t.q)).prod
    (f.comp (vecMulBilin K K c.t.r)))).domRestrict (G a η)
  have inj : Function.Injective read := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro C h
    exact Subtype.ext (c.determine C.property (congrArg Prod.fst h)
      (congrArg Prod.fst (congrArg Prod.snd h)) (congrArg Prod.snd (congrArg Prod.snd h)))
  have d := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_prod,V] using d

include c in
theorem G_eq [IsAlgClosed K] : Phys a η = G a η := by
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · exact fun C h => inG (H_sym a η c.h.n.nonzero ⟨C,h,rfl⟩)
  rw [dim_phys,c.h.he]
  exact c.sixG

include c in
theorem L_eq [IsAlgClosed K] : L a η = S a η := by
  apply Eq.symm
  apply Submodule.eq_of_le_of_finrank_le
  · intro T hT
    apply LinearMap.mem_ker.mpr
    exact LinearMap.ext fun C =>
      DFunLike.congr_fun (LinearMap.mem_ker.mp (c.G_eq.le C.property)) ⟨_,hT⟩
  let R := (matrixTracePairing.comp (Phys a η).subtype)
  have d := Subspace.finrank_add_finrank_dualCoannihilator_eq R.range
  have eq : R.range.dualCoannihilator = R.flip.ker := by
    ext T
    rw [Submodule.mem_dualCoannihilator,LinearMap.mem_ker]
    constructor
    · exact fun h => LinearMap.ext fun C => h (R C) ⟨C,rfl⟩
    rintro h _ ⟨C,rfl⟩
    exact DFunLike.congr_fun h C
  have inj : Function.Injective R := fun _ _ h => Subtype.ext (matrixTracePairing_injective h)
  rw [eq,LinearMap.finrank_range_of_inj inj,dim_phys,c.h.he,
    Module.finrank_matrix,finrank_self,Fintype.card_fin,Fintype.card_fin] at d
  let f := (matrixTracePairing.flip.comp (S a η).subtype).flip
  have e := f.finrank_range_add_finrank_ker
  have b := f.range.finrank_le
  rw [Module.finrank_linearMap,finrank_self,mul_one] at b
  rw [Module.finrank_matrix,finrank_self,Fintype.card_fin,Fintype.card_fin] at e
  have six : finrank K f.ker ≤ 6 := c.sixG
  change finrank K R.flip.ker ≤ _
  omega

end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.L_eq

