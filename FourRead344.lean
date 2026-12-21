module

public import FourSkew344

@[expose] public section

namespace Rect33.Low.Four
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Rect K I} {η : V K}


/-! Each column of a test induces a linear equation on the two residual
words. The common kernel of the equations is the physical conductor. -/
local instance : AddCommGroup (planeValues a η) :=
  Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _

def read (a : Rect K I) (x : V K) : V K →ₗ[K] (I → K) :=
  a.toCoefficients.beta.comp (vecMulVecBilin K K x)

theorem read_eq (g x : V K) (i : I) : read a x g i = g ⬝ᵥ (a.V i *ᵥ x) := by
  change trace (a.V i * vecMulVec x g) = _
  rw [mul_vecMulVec,trace_vecMulVec,dotProduct_comm]

theorem skew_coeff (g : V K) (f : Column a η) (u v : Three K) :
    coeff a η g (skew f u v) =
      rectWord a η u * read a (arrow f v) g - rectWord a η v * read a (arrow f u) g := by
  funext i
  change g ⬝ᵥ a.toCoefficients.physicalContraction η i (skew f u v) = _
  rw [skew,map_sub,dotProduct_sub,Coefficients.physicalContraction_rankOne,
    Coefficients.physicalContraction_rankOne]
  rfl

theorem read_delta (g : coordinateHyperplane η) (f : Column a η) (u v : Three K)
    (h : Frame a η) :
    rectWord a η u * read a (arrow f v) g.val -
      rectWord a η v * read a (arrow f u) g.val ∈ delta a η := by
  rw [← skew_coeff]
  apply in_words g.property
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro C
  have hh := inG (H_sym a η h.n.nonzero (show rowLinearEquiv C.val ∈ Rank344.H a η
    from ⟨C.val,C.property,rfl⟩))
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp hh) ⟨_,inS f u v⟩

namespace Chart
variable (c : Chart a η)
abbrev U (η : V K) := coordinateHyperplane η × coordinateHyperplane η

def slot (u : Three K) : U η →ₗ[K] (I → K) :=
  ((read a (c.A u)).domRestrict (coordinateHyperplane η)).coprod
    ((read a (c.B' u)).domRestrict (coordinateHyperplane η))

theorem slot_mem (u) (w : U η) : c.slot u w ∈ rectB a η := by
  have one (x) (g : coordinateHyperplane η) : read a x g.val ∈ rectB a η := by
    refine ⟨_,(mem_matricesInto _ _).mpr ?_,rfl⟩
    rintro _ ⟨v,rfl⟩
    change v ᵥ* vecMulVec x g.val ∈ coordinateHyperplane η
    rw [vecMul_vecMulVec]
    exact Submodule.smul_mem _ _ g.property
  exact (rectB a η).add_mem (one _ w.1) (one _ w.2)

def slotL (w : U η) : Three K →ₗ[K] (I → K) :=
  a.toCoefficients.beta.comp
    ((((vecMulVecBilin K K).flip w.1.val).comp c.A) +
     (((vecMulVecBilin K K).flip w.2.val).comp c.B'))

theorem slot_eq (w : U η) (u) : c.slot u w = c.slotL w u :=
  (map_add a.toCoefficients.beta _ _).symm

def cross (u v : Three K) : U η →ₗ[K] delta a η :=
  (((LinearMap.mulLeft K (rectWord a η u)).comp (c.slot v)) -
    ((LinearMap.mulLeft K (rectWord a η v)).comp (c.slot u))).codRestrict _ fun w => by
  change rectWord a η u * (read a (c.A v) w.1.val + read a (c.B' v) w.2.val) -
    rectWord a η v * (read a (c.A u) w.1.val + read a (c.B' u) w.2.val) ∈ _
  rw [mul_add,mul_add,add_sub_add_comm]
  exact (delta a η).add_mem (read_delta _ _ _ _ c.h) (read_delta _ _ _ _ c.h)

abbrev Poly (X : Submodule K (I → K)) := X × X × X

def syz : U η →ₗ[K] Poly (delta a η) :=
  (c.cross c.t.q c.t.r).prod ((c.cross c.t.r c.t.p).prod (c.cross c.t.p c.t.q))

def lead : U η →ₗ[K] (I → K) :=
  (LinearMap.mulLeft K (rectWord a η c.t.p)⁻¹).comp (c.slot c.t.p)

theorem normalize (w : U η) :
    c.slot c.t.p w = rectWord a η c.t.p * c.lead w := by
  funext i
  exact (mul_inv_cancel_left₀ (c.live i) (c.slot c.t.p w i)).symm

theorem lead_mem {w : U η} (hw : w ∈ c.syz.ker) : c.lead w ∈ Z a η := by
  have eq := LinearMap.mem_ker.mp hw
  have x : rectWord a η c.t.p * c.slot c.t.q w -
      rectWord a η c.t.q * c.slot c.t.p w = 0 :=
    congrArg Subtype.val (congrArg Prod.snd (congrArg Prod.snd eq))
  have y : rectWord a η c.t.r * c.slot c.t.p w -
      rectWord a η c.t.p * c.slot c.t.r w = 0 :=
    congrArg Subtype.val (congrArg Prod.fst (congrArg Prod.snd eq))
  have p := c.normalize w
  have inj := Conic.coord_inj (rectWord a η c.t.p) c.live
  have q : c.slot c.t.q w = rectWord a η c.t.q * c.lead w := by
    apply inj
    simp only [LinearMap.mulLeft_apply]
    rw [sub_eq_zero.mp x,p,mul_left_comm]
  have r : c.slot c.t.r w = rectWord a η c.t.r * c.lead w := by
    apply inj
    simp only [LinearMap.mulLeft_apply]
    rw [← sub_eq_zero.mp y,p,mul_left_comm]
  rw [Z,mem_conductor,← rectWord_range _ _ c.h.n.nonzero]
  rintro _ ⟨u,rfl⟩
  suffices rectWord a η u * c.lead w = c.slot u w by rw [this];exact c.slot_mem u w
  obtain ⟨i,j,k,rfl⟩ := c.t.span u
  rw [c.slot_eq]
  simp only [map_add,map_smul,add_mul,smul_mul_assoc]
  rw [← c.slot_eq,← c.slot_eq,← c.slot_eq,p,q,r]

theorem lead_inj : Function.Injective c.lead := by
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro w hw
  have e : c.slot c.t.p w = 0 := by rw [c.normalize,hw,mul_zero]
  rw [c.slot_eq] at e
  have mat := a.beta_injective (e.trans (map_zero _).symm)
  change vecMulVec (c.A c.t.p) w.1.val + vecMulVec (c.B' c.t.p) w.2.val = 0 at mat
  have pn : c.t.p ≠ 0 := by
    obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [c.h.hr];decide)
    exact fun z => c.live i (by rw [z,map_zero];rfl)
  have nz : c.A c.t.p ≠ 0 := fun h =>
    pn (arrow_inj c.p c.f c.fn (h.trans (map_zero _).symm))
  have zero (j : Fin 4) : w.1.val j = 0 ∧ w.2.val j = 0 := by
    have hv : w.1.val j • c.A c.t.p + w.2.val j • c.B' c.t.p = 0 := by
      funext i
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm (w.1.val j),mul_comm (w.2.val j)]
      exact congrArg (fun M => M i j) mat
    by_cases z : w.2.val j = 0
    · rw [z,zero_smul,add_zero] at hv
      exact ⟨(smul_eq_zero.mp hv).resolve_right nz,z⟩
    apply False.elim
    apply arrow_ind c.p c.f c.g c.independent c.t.p pn ((w.2.val j)⁻¹ * -w.1.val j)
    rw [mul_smul,neg_smul,← eq_neg_of_add_eq_zero_right hv,inv_smul_smul₀ z]
  exact Prod.ext (Subtype.ext (funext fun i => (zero i).1)) (Subtype.ext (funext fun i => (zero i).2))

theorem syz_two : 2 ≤ finrank K c.syz.range := by
  have sub : c.syz.ker.map c.lead ≤ Z a η := by
    rintro _ ⟨w,h,rfl⟩
    exact c.lead_mem h
  have le := Submodule.finrank_mono sub
  rw [← (Submodule.equivMapOfInjective _ c.lead_inj _).finrank_eq,c.h.hz] at le
  have d := c.syz.finrank_range_add_finrank_ker
  have dh : finrank K (coordinateHyperplane η) = 3 := Nat.add_right_cancel (hyper_dim η c.h.n.nonzero)
  rw [Module.finrank_prod,dh] at d
  omega
end Chart

end
end Rect33.Low.Four
#print axioms Rect33.Low.Four.Chart.syz_two

