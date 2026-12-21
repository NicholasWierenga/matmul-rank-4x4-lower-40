module

public import OnePuncture40
public import OneGeneric40
public import PunctureKernel40
public import HankelSpace40

@[expose] public section

namespace Length39.Four.Relations.Global
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η p s : V K} {S : Set (V K)}

namespace Pencil
variable (P : Pencil a η S)

def matrix : P.coeff →ₗ[K] P3 K →ₗ[K] M4 K :=
  P.tests.leftInverse.compRight K |>.comp
    ((((LinearMap.mul K P.Cut).flip).compl₂ P.mult).domRestrict P.coeff)

def family : P.coeff →ₗ[K] P3 K →ₗ[K] Chart K :=
  ((mulLeftLinearMap (Fin 4) K P.J).compRight K).comp P.matrix

abbrev B := Submodule.span K {C : Chart K | ∃ w u, P.family w u = C}

theorem family_at (w : P.coeff) (u : P3 K) : P.family w u = P.J * P.matrix w u := rfl

theorem test_at [Infinite K] (w : P.coeff) (u : P3 K) :
    P.tests (P.matrix w u) = P.mult u * w.val := by
  obtain ⟨C,e⟩ := mem_conductor.mp w.property (P.mult u) ⟨u,rfl⟩
  change P.tests (P.tests.leftInverse (P.mult u * w.val)) = _
  rw [← e, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr P.tests_inj)]

theorem test_label [Infinite K] (w : P.coeff) (u : P3 K) (i : I) (hi : i ∉ P.erase) :
    a.toCoefficients.gamma (P.matrix w u) i = P.m u i * w.val ⟨i,hi⟩ :=
  congrFun (P.test_at w u) ⟨i,hi⟩

theorem swap [Infinite K] (w : P.coeff) (u v : P3 K) (i : I) :
    a.toCoefficients.gamma (P.matrix w u) i * P.m v i =
      a.toCoefficients.gamma (P.matrix w v) i * P.m u i := by
  by_cases hi : i ∈ P.erase
  · rw [show P.m v i = 0 from hi v,show P.m u i = 0 from hi u,mul_zero,mul_zero]
  rw [P.test_label w u i hi,P.test_label w v i hi]
  ring

theorem symmetric [Infinite K] (w : P.coeff) (u v : P3 K) :
    v ᵥ* P.family w u = u ᵥ* P.family w v := by
  rw [P.family_at,P.family_at,← vecMul_vecMul, ← vecMul_vecMul]
  apply hyperplaneInput_injective η P.A.data.win.prep.hη
  apply Subtype.ext
  rw [hyperplaneInput_val,hyperplaneInput_val,← vecMulVec_mul η (v ᵥ* P.J),← vecMulVec_mul η (u ᵥ* P.J)]
  rw [a.rotate.rotate.exact_formula,a.rotate.rotate.exact_formula]
  exact Finset.sum_congr rfl (fun i _ => congrArg (· • a.V i) (P.swap w u v i))

theorem exchange [Infinite K] (w : P.coeff) (z : fullZ a η) (u v : P3 K) :
    P.matrix w u * realize a η z (P.J.vecMulLinear v) =
      P.matrix w v * realize a η z (P.J.vecMulLinear u) := by
  rw [a.rotate.exact_formula,a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (realize a η z (P.J.vecMulLinear v)) i *
    a.toCoefficients.gamma (P.matrix w u) i) • a.U i =
    (a.toCoefficients.beta (realize a η z (P.J.vecMulLinear u)) i *
    a.toCoefficients.gamma (P.matrix w v) i) • a.U i
  rw [beta_realize,beta_realize,← P.at_row,← P.at_row,Pi.mul_apply,Pi.mul_apply,
    mul_comm _ (a.toCoefficients.gamma _ _),mul_comm _ (a.toCoefficients.gamma _ _),
    ← mul_assoc,← mul_assoc,P.swap]

theorem pencil_eq [Infinite K] (w : P.coeff) (T : Maps K) (hT : T ∈ fullMaps a η)
    (u v : P3 K) : P.matrix w u *ᵥ T (P.J.vecMulLinear v) =
      P.matrix w v *ᵥ T (P.J.vecMulLinear u) := by
  induction hT using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨z,hz,b,rfl⟩ := hx
    change P.matrix w u *ᵥ (realize a η ⟨z,hz⟩ (P.J.vecMulLinear v) *ᵥ b) =
      P.matrix w v *ᵥ (realize a η ⟨z,hz⟩ (P.J.vecMulLinear u) *ᵥ b)
    rw [mulVec_mulVec,mulVec_mulVec,P.exchange]
  | zero => simp
  | add x y _ _ hx hy => rw [LinearMap.add_apply,LinearMap.add_apply,mulVec_add,mulVec_add,hx,hy]
  | smul c x _ hx => rw [LinearMap.smul_apply,LinearMap.smul_apply,mulVec_smul,mulVec_smul,hx]

abbrev down (T : Maps K) := transposeColumn (T.comp P.J.vecMulLinear)

theorem common [Infinite K] (T : Maps K) (hT : T ∈ fullMaps a η) (C : Chart K) (hc : C ∈ P.B) (u v : P3 K) :
    P.down T (u ᵥ* C) ⬝ᵥ v = P.down T (v ᵥ* C) ⬝ᵥ u := by
  rw [down,transpose_pair,transpose_pair]
  induction hc using Submodule.span_induction with
  | mem C hC =>
    obtain ⟨w,t,rfl⟩ := hC
    rw [P.symmetric,P.symmetric w t,P.family_at,P.family_at,← vecMul_vecMul,← vecMul_vecMul,
      ← dotProduct_mulVec (t ᵥ* P.J),← dotProduct_mulVec (t ᵥ* P.J),
      LinearMap.comp_apply,LinearMap.comp_apply,P.pencil_eq w T hT]
  | zero => simp
  | add x y _ _ hx hy => rw [vecMul_add,vecMul_add,add_dotProduct,add_dotProduct,hx,hy]
  | smul c x _ hx => rw [vecMul_smul,vecMul_smul,smul_dotProduct,smul_dotProduct,hx]

theorem regular_rows [Infinite K] (C : Chart K) (hc : C ∈ P.B) :
    Blocks.regular (d:=P.down P.D) (e:=P.down P.E) C :=
  ⟨P.common _ P.left C hc,P.common _ P.other C hc⟩

def pad : P.Cut →ₗ[K] (I → K) where
  toFun w i := if hi : i ∈ P.erase then 0 else w ⟨i,hi⟩
  map_add' := by intro x y; funext i; simp only [Pi.add_apply];split <;> simp
  map_smul' := by intro c x; funext i; simp only [Pi.smul_apply,RingHom.id_apply];split <;> simp

theorem pad_off (w : P.Cut) (i : I) (hi : i ∈ P.erase) : P.pad w i = 0 := by simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_left hi]
theorem pad_on (w : P.Cut) (i : I) (hi : i ∉ P.erase) : P.pad w i = w ⟨i,hi⟩ := by simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,dite_eq_right hi]

theorem pad_inj : Function.Injective P.pad := by
  intro x y e
  funext i
  exact (P.pad_on _ _ i.property).symm.trans ((congrFun e i.val).trans (P.pad_on _ _ i.property))

theorem kernel [Infinite K] : finrank K P.family.ker ≤ 3 := by
  let T := P.pad.comp P.coeff.subtype
  have inj : Function.Injective T := P.pad_inj.comp P.coeff.subtype_injective
  rw [(Submodule.equivMapOfInjective T inj P.family.ker).finrank_eq]
  apply puncture_kernel P.A P.p P.pn P.erase P.mask
  · rintro _ ⟨w,_,rfl⟩ i hi
    exact P.pad_off w.val i hi
  rintro _ ⟨w,hw,rfl⟩ x hx
  obtain ⟨u,rfl⟩ := P.image.ge (show x ∈ coordinateHyperplane P.p from hx)
  have zero : P.J * P.matrix w u = 0 :=
    DFunLike.congr_fun (LinearMap.mem_ker.mp hw) u
  have line : (P.matrix w u).transpose ∈ matricesInto (S:=Fin 4) (Submodule.span K {P.p}) := by
    apply (mem_matricesInto _ _).mpr
    rintro _ ⟨q,rfl⟩
    rw [vecMulLinear_apply,vecMul_transpose,← P.line,LinearMap.mem_ker,mulVecLin_apply,
      mulVec_mulVec,zero,zero_mulVec]
  obtain ⟨y,hy⟩ := (transpose_mem_matricesInto_span_iff P.p _).mp line
  refine ⟨y,?_⟩
  intro i hi
  change vecMulVec P.p y = P.matrix w u at hy
  change a.toCoefficients.gamma _ i = words a η _ i * P.pad w.val i
  rw [hy,P.test_label w u i hi,P.at_row,P.pad_on _ _ hi]

theorem big [IsAlgClosed K] : 3 ≤ finrank K (Hankel.prol P.B) := by
  have inc : P.family.range ≤ Hankel.prol P.B := by
    rintro _ ⟨w,rfl⟩
    exact ⟨fun u => Submodule.subset_span ⟨w,u,rfl⟩,P.symmetric w⟩
  have cut := P.dual_cut.1
  have high := P.bounds.1
  have low := P.kernel
  have dim : finrank K P.family.range + finrank K P.family.ker = P.d :=
    P.family.finrank_range_add_finrank_ker
  exact le_trans (by omega) (Submodule.finrank_mono inc)

end Pencil

end
end Length39.Four.Relations.Global

#print axioms Length39.Four.Relations.Global.Pencil.big
