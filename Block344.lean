module

public import BlockBudget344

@[expose] public section

/-! A zero divisor in the first conductor gives a two-dimensional
test space on a stationary column plane. Removing the support of any
nonzero test in that space leaves at most two first dimensions. -/
namespace Rect33.Low
open Matrix Module MMRank Projection44 Rank344 Rank39
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]


structure Block (a : Rect K I) (G : Set I) : Prop where
  ten : G.ncard ≤ 10
  eight : 8 ≤ finrank K (Submodule.span K (a.U '' G))
  plane : ∃ H : Submodule K (Three K), finrank K H = 2 ∧
    ∀ i ∈ G, (a.U i).transpose ∈ matricesInto (S:=Fin 4) H
  tests : finrank K (a.toCoefficients.supportedTests G) = 2
  live : ∃ C ∈ a.toCoefficients.supportedTests G, support a C = G
  off : ∀ C ∈ a.toCoefficients.supportedTests G, C ≠ 0 →
    finrank K (Submodule.span K (a.U '' (G \ support a C))) ≤ 2

variable {a : Rect K I} {η : V K}

theorem same_at_zero (n : Normal a η) (H : Submodule K (Three K))
    (d : finrank K H = 2) (u : Three K) (out : ¬H ≤ (dotProductBilin K K u).ker)
    (i j : I) (hi : points a η i ∈ H) (hj : points a η j ∈ H)
    (zi : rectWord a η u i = 0) (zj : rectWord a η u j = 0) :
    points a η i = points a η j := by
  let L := H ⊓ (dotProductBilin K K u).ker
  have lt : L < H := lt_of_le_of_ne inf_le_left (fun e => out (inf_eq_left.mp e))
  have dim := Submodule.finrank_lt_finrank_of_lt lt
  have mem : points a η i ∈ L :=
    ⟨hi,LinearMap.mem_ker.mpr ((rectWord_value a η u i).symm.trans zi)⟩
  have eq : Submodule.span K {points a η i} = L := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
    rw [finrank_span_singleton (nonzero_points a η n i)]
    omega
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp
    (eq.ge (show points a η j ∈ L from
      ⟨hj,LinearMap.mem_ker.mpr ((rectWord_value a η u j).symm.trans zj)⟩))
  obtain ⟨r,hr⟩ := a.exists_normalizing_row η n.nonzero n.one
  have val := congrArg (fun y => r ⬝ᵥ y) hc
  change r ⬝ᵥ (c • points a η i) = r ⬝ᵥ points a η j at val
  have unit (k : I) : r ⬝ᵥ points a η k = 1 := hr k
  rw [dotProduct_smul,unit,unit,smul_eq_mul,mul_one] at val
  rwa [val,one_smul] at hc

variable (hr : Fintype.card I = 32) (n : Normal a η)
    (dir : MatrixDirectionGeneric a.U η)
include hr n dir

theorem block_of_zero [Infinite K] (w : I → K) (hw : w ∈ D a η) (wn : w ≠ 0)
    (x : I → K) (hx : x ∈ M a η) (xn : x ≠ 0) (zero : x*w = 0) :
    Block a {i | w i ≠ 0} := by
  let G := {i | w i ≠ 0}
  let X := a.toCoefficients.supportedTests G
  let A := (M a η).map (LinearMap.mulRight K w)
  obtain ⟨H,dh,cols,core⟩ := a.conductor_support_stationary_columns η n.nonzero n.gen ⟨w,hw⟩
  change finrank K H = finrank K A at dh
  have win : w ∈ A := ⟨1,n.one,one_mul _⟩
  have pos := Submodule.one_le_finrank_iff.mpr (A.ne_bot_iff.mpr ⟨w,win,wn⟩)
  have high : finrank K A ≤ 2 := by
    let f := (LinearMap.mulRight K w).domRestrict (M a η)
    have ne := f.ker.ne_bot_iff.mpr ⟨⟨x,hx⟩,zero,fun e => xn (congrArg Subtype.val e)⟩
    have d := f.finrank_range_add_finrank_ker
    rw [sizeM a η n.nonzero] at d
    have lo := Submodule.one_le_finrank_iff.mpr ne
    unfold A
    rw [← LinearMap.range_domRestrict]
    exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left lo _).trans d.le)
  have sub : A ≤ X.map a.toCoefficients.gamma := by
    rintro _ ⟨m,hm,rfl⟩
    obtain ⟨C,hC⟩ := mem_conductor.mp hw _ hm
    refine ⟨C,?_,hC⟩
    apply (Coefficients.mem_supportedTests _ G _).mpr
    intro i hi
    rw [hC,Pi.mul_apply,show w i = 0 from not_not.mp hi,mul_zero]
  obtain ⟨C,hC,live⟩ := sub win
  have dim : finrank K H = 2 := by
    by_contra h
    have one : finrank K H = 1 := by rw [dh] at h ⊢;omega
    have hz := (column_line a hr η n H G cols one).1
    have zz : C = 0 := hz.le hC
    exact wn (by rw [← live,zz,map_zero])
  obtain ⟨cap,ten⟩ := plane_cap a H dim hr η n G cols
  have eq := Submodule.eq_of_le_of_finrank_le sub
    ((Submodule.finrank_map_le _ _).trans (show finrank K X ≤ finrank K A from
      cap.trans (dim.symm.trans dh).le))
  have two : finrank K X = 2 := by
    rw [(Submodule.equivMapOfInjective _ a.gamma_injective _).finrank_eq,← eq,← dh]
    exact dim
  have big := Submodule.finrank_mono (matricesColumns_le_of_le_core _ H core.le)
  rw [LinearEquiv.finrank_map_eq,finrank_matricesInto,Fintype.card_fin,dim] at big
  refine ⟨ten,big,⟨H,dim,cols⟩,two,⟨C,hC,?_⟩,?_⟩
  · ext i
    change a.toCoefficients.gamma C i ≠ 0 ↔ w i ≠ 0
    rw [live]
  intro B hb bn
  obtain ⟨m,hm,he⟩ := eq.ge (Submodule.mem_map_of_mem hb)
  rw [← rectWord_range a η n.nonzero] at hm
  obtain ⟨u,rfl⟩ := hm
  change rectWord a η u * w = a.toCoefficients.gamma B at he
  have mem (i : I) (hi : i ∈ G) : points a η i ∈ H := by
    have h := (mem_matricesInto _ _).mp (cols i hi) (LinearMap.mem_range_self _ η)
    rwa [vecMulLinear_apply,vecMul_transpose] at h
  have out : ¬H ≤ (dotProductBilin K K u).ker := by
    intro h
    apply bn
    apply a.gamma_injective
    rw [← he,map_zero]
    funext i
    by_cases hi : i ∈ G
    · rw [Pi.mul_apply,rectWord_value,show u ⬝ᵥ points a η i = 0 from h (mem i hi),zero_mul];rfl
    rw [Pi.mul_apply,show w i = 0 from not_not.mp hi,mul_zero];rfl
  have off (i : I) (hi : i ∈ G \ support a B) : rectWord a η u i = 0 := by
    have hz : a.toCoefficients.gamma B i = 0 := not_not.mp hi.2
    rw [← he,Pi.mul_apply] at hz
    exact (mul_eq_zero.mp hz).resolve_right hi.1
  exact one_point hr n dir _ (fun i hi j hj =>
    same_at_zero n H dim u out i j (mem _ hi.1) (mem _ hj.1) (off _ hi) (off _ hj))

end
end Rect33.Low

#print axioms Rect33.Low.block_of_zero

