module

public import RegularImage40

@[expose] public section

/-! The singular member of the defect pencil yields a family of symmetric forms. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {c : I → Kˣ} {S : Set (V K)} {r s x y g t : V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K} {u v : P3 K}


structure Edge (a : Square K I) (η r : V K) extends CyclicAction a η r where
  v : V K
  vn : v ≠ 0
  q : I → K
  b : V K
  line : (P.flip b).ker = Submodule.span K {v}
  l : Dual K (V K)
  active : ∃ x, l (P x b) ≠ 0
  silent : a.toCoefficients.supportedTestImage (directed a η (coordinateHyperplane v)) ≤ l.ker
  carry : ∀ f ∈ coordinateHyperplane v, ∃ y d, toCyclicAction.Fits q b f y d ∧
    words a η v * y = 0 ∧ P v d = 0

theorem RegularCase.edge [IsAlgClosed K] (A : RegularCase a η S)
    (rect : RectBound K 3 33) (gen : Polar.Generic a η) : ∃ r, Nonempty (Edge a η r) := by
  obtain ⟨dz,r,⟨U⟩⟩ := A.full_action rect
  obtain ⟨T,rfl⟩ := A.cyclic rect U
  obtain ⟨q,b,out,C,bad⟩ := A.singular_coordinates T.toFullAction
  have one := T.one_kernel rect A.data out C bad
  obtain ⟨v,hv,vn⟩ := (T.P.flip b).ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp bad)
  have line := (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
    (one.le.trans_eq (finrank_span_singleton vn).symm)).symm
  let H := coordinateHyperplane v
  let J := directed a η H
  have lift (f) (hf : f ∈ H) : ∃ y d, T.Fits q b f y d ∧
      words a η v * y = 0 ∧ T.P v d = 0 := by
    obtain ⟨y,d,F⟩ := C f
    obtain ⟨k,hk⟩ := Submodule.mem_span_singleton.mp (T.rank_one_action vn line d)
    exact CyclicAction.Fits.shift (T:=T) (q:=q) (y:=y) (d:=d) F k hv
      ((dotProduct_comm _ _).trans hf) hk.symm
  have flag (i) : words a η v i = 0 ↔ i ∈ J := by rw [words_apply]; rfl
  have h3 := hyper_dim v vn
  have mass := test_two rect A.data.win.prep A.data.size out
    (show 2 ≤ finrank K H by unfold H;omega)
    (by
      intro f hf
      obtain ⟨y,d,F,off,_⟩ := lift f hf
      exact F.supported (fun i e => (flag i).mp e) off)
  obtain ⟨p,pn,hit⟩ := T.column_onto A.data.win.prep dz vn line
  have low := image_gap A.data rect gen pn (G:=J) (fun i hi => hit i ((flag i).mpr hi)) mass
  let M := a.toCoefficients.supportedTestImage J
  have size := (T.P.flip b).finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V],one] at size
  have no : ¬ (T.P.flip b).range ≤ M := by
    intro sub
    have h := (Submodule.finrank_mono sub).trans low
    omega
  obtain ⟨_,⟨x,rfl⟩,outside⟩ := Set.not_subset.mp no
  obtain ⟨l,nz,kill⟩ := Submodule.exists_le_ker_of_notMem outside
  exact ⟨r,⟨⟨T,v,vn,q,b,line,l,⟨x,nz⟩,kill,lift⟩⟩⟩

namespace Edge
variable (E : Edge a η r)
variable {y z : I → K} {d e : V K}

def testRow : V K →ₗ[K] Dual K (V K) := (E.l.compRight K).comp E.P.flip
abbrev h : Dual K (V K) := E.testRow E.b
def bil : V K →ₗ[K] V K →ₗ[K] Dual K (V K) := (E.testRow.compRight K).comp E.P.flip
abbrev kernel := coordinateHyperplane E.v

theorem dim : finrank K E.kernel = 3 := Nat.add_right_cancel (hyper_dim E.v E.vn)

theorem symm (d x t : V K) : E.bil d x t = E.bil d t x :=
  congrArg E.l (E.commute t x d)

theorem on_row (F : E.toCyclicAction.Fits E.q E.b f y d)
    (off : words a η E.v * y = 0) (fx : f ⬝ᵥ x = 0) (t : V K) :
    E.bil d x t + (f ⬝ᵥ t) * E.h x = 0 := by
  obtain ⟨C,eq,row⟩ := F x
  rw [fx,zero_smul,add_zero] at eq
  let G := directed a η E.kernel
  have test : C ∈ a.toCoefficients.supportedTests G := by
    apply (Coefficients.mem_supportedTests _ _ _).mpr
    intro i hi
    have vn : words a η E.v i ≠ 0 := fun h => hi ((words_apply _ _ _ _).symm.trans h)
    rw [← eq,Pi.mul_apply,(mul_eq_zero.mp (congrFun off i)).resolve_left vn,mul_zero]
  have inc : C.vecMulLinear.range ≤ a.toCoefficients.supportedTestImage G :=
    le_iSup (fun X : a.toCoefficients.supportedTests G => X.val.vecMulLinear.range) ⟨C,test⟩
  have van : E.l (t ᵥ* C) = 0 := E.silent (inc ⟨t,rfl⟩)
  rw [row,map_add,map_smul,map_add,map_smul,smul_eq_mul,E.commute x t] at van
  exact van

theorem open_row (F : E.toCyclicAction.Fits E.q E.b f y d)
    (off : words a η E.v * y = 0) (fx : f ⬝ᵥ x = 1)
    (G : E.toCyclicAction.Fits E.q E.b g z e)
    (oz : words a η E.v * z = 0) (gx : g ⬝ᵥ x = 1) (gt : g ⬝ᵥ t = 0) :
    E.bil d x t + (f ⬝ᵥ t) * E.h x = - E.h t := by
  have zero : words a η E.v * (y - (1:K) • z) = 0 := by
    rw [one_smul,mul_sub,off,oz,sub_zero]
  have small := E.on_row (F.sub G 1) zero
    (show (f - (1:K) • g) ⬝ᵥ x = 0 by rw [one_smul,sub_dotProduct,fx,gx,sub_self]) t
  rw [one_smul,one_smul,map_sub,LinearMap.sub_apply,LinearMap.sub_apply,sub_dotProduct,
    gt,sub_zero] at small
  have other := E.on_row G oz gt x
  rw [gx,one_mul,E.symm e t x] at other
  linear_combination small + other

theorem identity (fn : f ≠ 0) (F : E.toCyclicAction.Fits E.q E.b f y d)
    (off : words a η E.v * y = 0) (x t : V K) :
    E.bil d x t = -((f ⬝ᵥ t) * E.h x + (f ⬝ᵥ x) * E.h t) := by
  obtain ⟨g,gn,out,gt⟩ : ∃ g ∈ E.kernel, g ∉ Submodule.span K {f} ∧ g ⬝ᵥ t = 0 := by
    have small := count_kernel ((dotProductBilin K K).flip t) E.kernel
    have cap := (E.kernel.map ((dotProductBilin K K).flip t)).finrank_le
    rw [finrank_self] at cap
    have no : ¬ (E.kernel ⊓ ((dotProductBilin K K).flip t).ker : Submodule K _)
        ≤ Submodule.span K {f} := by
      intro le
      have bound := Submodule.finrank_mono le
      rw [finrank_span_singleton fn] at bound
      rw [E.dim] at small
      omega
    obtain ⟨g,hg,ng⟩ := Set.not_subset.mp no
    exact ⟨g,hg.1,ng,hg.2⟩
  obtain ⟨z,e,G,oz,_⟩ := E.carry _ gn
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
  have fu : f ⬝ᵥ u = 1 := (dotProduct_comm _ _).trans hu
  obtain ⟨w,gw,h⟩ := separate_row _ _ out
  have fw := h _ (Submodule.mem_span_singleton_self _)
  let p := u + ((1-g ⬝ᵥ u)/(g ⬝ᵥ w)) • w
  have fp : f ⬝ᵥ p = 1 := by unfold p; rw [dotProduct_add,dotProduct_smul,fw,smul_zero,add_zero,fu]
  have gp : g ⬝ᵥ p = 1 := by
    unfold p
    rw [dotProduct_add,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ gw,add_sub_cancel]
  have atp := E.open_row F off fp G oz gp gt
  have cut : f ⬝ᵥ (x - (f ⬝ᵥ x) • p) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,fp,smul_eq_mul,mul_one,sub_self]
  have point := E.on_row F off cut t
  rw [map_sub,map_smul,LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,
    smul_eq_mul,smul_eq_mul] at point
  linear_combination point + (f ⬝ᵥ x) * atp

end Edge

end
end Length39.Three

#print axioms Length39.Three.Edge.identity

