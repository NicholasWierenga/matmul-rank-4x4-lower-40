module

public import Hessian40
public import RegularAlgebra40

@[expose] public section

/-! Restrict the second words to a pair consisting of a simple and
an invertible first evaluation. The pair then has at most three words. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}

variable {M N : Maps K} {r s t : K}


def goodRows (d : Rank344.D a η) : Set (V K) :=
  {r | Function.Injective (Cubic.matrix a η d r).mulVecLin}

theorem goodRows_open (d : Rank344.D a η) : OpenLine K (goodRows d) := by
  let Q : Family K := (Matrix.mulVecBilin K K).comp (Cubic.matrix a η d)
  have eq : goodRows d = {r | finrank K (Q r).ker ≤ 0} := by
    ext r
    change Function.Injective (Q r) ↔ finrank K (Q r).ker ≤ 0
    rw [← LinearMap.ker_eq_bot,← Submodule.finrank_eq_zero,nonpos_iff_eq_zero]
  rw [eq]
  exact kernel_open Q _

theorem goodRows_nz {x : V K} (hx : x ∈ goodRows d) : x ≠ 0 := by
  intro e
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  apply vn
  apply hx
  change Cubic.matrix a η d x *ᵥ v = Cubic.matrix a η d x *ᵥ 0
  rw [e,map_zero,zero_mulVec,zero_mulVec]

theorem pair_exchange (d : Rank344.D a η) {z : I → K} (m : z ∈ pairZ a η x y) :
    Cubic.matrix a η d x * block a η z y = Cubic.matrix a η d y * block a η z x := by
  obtain ⟨hx,hy⟩ := (plane_mem _ _ _ _).mp m
  rw [a.rotate.exact_formula,a.rotate.exact_formula]
  apply Finset.sum_congr rfl
  intro i _
  change (a.toCoefficients.beta (block a η z y) i *
    a.toCoefficients.gamma (Cubic.matrix a η d x) i) • a.U i =
    (a.toCoefficients.beta (block a η z x) i *
    a.toCoefficients.gamma (Cubic.matrix a η d y) i) • a.U i
  rw [(recover_block hy).1,(recover_block hx).1,Cubic.evaluate,Cubic.evaluate]
  simp only [Pi.mul_apply]
  congr 1
  ring

namespace FourRows
variable [IsAlgClosed K] (A : FourRows a η S d)
include A

theorem good_live : ∃ r ∈ goodRows d, Live a η r := by
  obtain ⟨p,hp⟩ := unit_row A.data.win.prep
  let L := fun i : I => ((LinearMap.proj i).comp (words a η)).ker
  have proper (i : I) : L i ≠ ⊤ := by
    intro eq
    have e : words a η p i = 0 := eq.ge (show p ∈ (⊤ : Submodule K _) from trivial)
    rw [hp,Pi.one_apply] at e
    exact one_ne_zero e
  obtain ⟨r,hr,lp⟩ := (goodRows_open d).avoid A.hessian L proper
  exact ⟨r,hr,lp⟩

theorem sparse : ¬ PairRich a η := by
  intro rich
  obtain ⟨r,hr,live⟩ := A.good_live
  obtain ⟨x,xn,small⟩ := A.simple_point
  let C := Cubic.matrix a η d
  let L := (C x).mulVecLin.range.comap (C r).mulVecLin
  have low : finrank K L ≤ 1 := by
    rw [atPoint_eq] at small
    have lim : L.map (C r).mulVecLin ≤ (C x).mulVecLin.range :=
      Submodule.map_le_iff_le_comap.mpr le_rfl
    have h := (Submodule.finrank_mono lim).trans small
    rwa [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj
      (fun _ _ e => Subtype.ext (hr e))] at h
  have kill (z : I → K) (hz : z ∈ pairZ a η r x) (s : V K)
      (hs : s ∈ coordinateOrthogonal L) : s ᵥ* block a η z x = 0 := by
    apply blocked_matrix
    intro y
    apply hs
    change C r *ᵥ (block a η z x *ᵥ y) ∈ (C x).mulVecLin.range
    unfold C
    rw [mulVec_mulVec,pair_exchange d hz,← mulVec_mulVec]
    exact ⟨_,rfl⟩
  have hi := occupied A.data.win.prep (pairZ a η r x) xn live
    (fun _ hz => ((plane_mem _ _ _ _).mp hz).2)
    (fun _ hz => ((plane_mem _ _ _ _).mp hz).1) _ kill
  rw [finrank_coordinateOrthogonal,Fintype.card_fin] at hi
  exact (show ∀ n : ℕ, n ≤ 1 → 4 ≤ (4-(4-n))*3 → False by omega)
    _ low ((rich _ live _ xn).trans hi)

theorem full_four : 4 ≤ finrank K (fullMaps a η) := by
  apply Nat.le_trans _ (response_to_columns a η)
  apply (sparse_four A.data A.rect A.sparse _).2
  intro U op ne
  obtain ⟨f,hf,inS,_,c,J,R,G,_,dim,_⟩ := A.tight U op ne
  exact ⟨f,⟨hf,inS⟩,c,J,R,G.rd,dim.le⟩

end FourRows
end
end Length39.Three
#print axioms Length39.Three.FourRows.full_four

/-! At a general full row, the full column maps attain all four
values. This makes evaluation on every compatible chart injective. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable {L : Submodule K (Maps K)} {P : Submodule K (V K)}
    {T U : Family K} {x y l : V K} {d : Rank344.D a η}

variable {M N : Maps K} {r s t : K}


theorem good_charts (d : Rank344.D a η) (ne : (goodRows d).Nonempty) :
    ∃ W : Set (V K), OpenLine K W ∧ W.Nonempty ∧
      ∀ f ∈ W, ∃ x ∈ goodRows d, f ⬝ᵥ x = 0 := by
  obtain ⟨x,hx⟩ := ne
  have dim : finrank K (coordinateHyperplane x) = 3 := Nat.add_right_cancel
    (hyper_dim _ (goodRows_nz hx))
  obtain ⟨f,hf,fn⟩ := (coordinateHyperplane x).ne_bot_iff.mp
    (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  let T := simple K (V K) v x - simple K (V K) x v
  have eq (g : V K) : T g = (v ⬝ᵥ g) • x - (x ⬝ᵥ g) • v := rfl
  have unit : T f = x := by
    rw [eq,hv,show x ⬝ᵥ f = 0 from hf,one_smul,zero_smul,sub_zero]
  refine ⟨_,(goodRows_open d).preimage T,⟨f,show T f ∈ goodRows d by rwa [unit]⟩,?_⟩
  intro g hg
  refine ⟨T g,hg,?_⟩
  rw [eq,dotProduct_sub,dotProduct_smul,dotProduct_smul,dotProduct_comm g x,
    dotProduct_comm g v,smul_eq_mul,smul_eq_mul,mul_comm,sub_self]

namespace FourRows
variable [IsAlgClosed K] (A : FourRows a η S d)
include A

theorem onto (hx : x ∈ goodRows d) : Function.Surjective (evalAt (fullMaps a η) x) := by
  have inj : Function.Injective (evalAt (fullMaps a η) x) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro F h
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    apply hx
    have swap : forms a η d (F.val y) x = forms a η d (F.val x) y :=
      (A.full F.property).swap y trivial x trivial
    change forms a η d (F.val y) x = forms a η d 0 x
    rw [swap,show F.val x = 0 from h,map_zero,LinearMap.zero_apply,LinearMap.zero_apply]
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  apply le_antisymm (Submodule.finrank_le _)
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]]
  exact A.full_four

theorem chart_injective (fn : f ≠ 0) (G : Refined (a.rescale c) η J R f 3)
    (u : P3 K) (hu : u ᵥ* J ∈ goodRows d) :
    Function.Injective (Rank38.evalH (a.rescale c) η J u) := by
  let P := J.vecMulLinear.codRestrict (coordinateHyperplane f) (by
    intro v
    change f ⬝ᵥ (v ᵥ* J) = 0
    rw [dotProduct_comm,← dotProduct_mulVec,G.rd.hf,dotProduct_zero])
  apply (injective_iff_map_eq_zero _).mpr
  intro C hC
  have eq : u ᵥ* C.val = 0 := hC
  have van (v : P3 K) : v ᵥ* C.val = 0 := by
    apply dotProduct_eq_zero_iff.mp
    intro y
    obtain ⟨F,e⟩ := A.onto hu y
    have sym := column_pair fn G.rd P (fun _ => rfl) (restrict f F.val)
      (mapped_full a η f ⟨F.val,F.property,rfl⟩)
    have s := sym _ C.property v u
    change v ᵥ* C.val ⬝ᵥ F.val (u ᵥ* J) = u ᵥ* C.val ⬝ᵥ F.val (v ᵥ* J) at s
    rwa [show F.val (u ᵥ* J) = y from e,eq,zero_dotProduct] at s
  apply Subtype.ext
  ext i j
  have e := congrFun (van (Pi.single i 1)) j
  simpa using e

theorem regular_at (G : Refined (a.rescale c) η J R f 3)
    (cost : finrank K (M3 (a.rescale c) η J * B0 (a.rescale c) η) = 21)
    (dim : finrank K (D3 (a.rescale c) η J) = 3)
    (hx : x ∈ goodRows d) (fx : f ⬝ᵥ x = 0) :
    Regular (a.rescale c) η J R f := by
  obtain ⟨u,rfl⟩ : x ∈ J.vecMulLinear.range := by
    rw [chart_image _ G.fn _ _ G.rd.core.hR G.rd.hf]
    exact fx
  have un : u ≠ 0 := fun e => goodRows_nz hx (by rw [e,map_zero])
  have inj := A.chart_injective G.fn G u hx
  have gap := rank_gap _ _ _ G.rd.core.hη G.loss G.rd.core.h1 (by rw [dim];decide)
    u un (by rw [LinearMap.ker_eq_bot.mpr inj,finrank_bot];decide)
  have hi := (Rank38.evalH (a.rescale c) η J u).range.finrank_le
  rw [LinearMap.finrank_range_of_inj inj,show finrank K (V K) = 4 by simp [V]] at hi
  have b : finrank K (projected (a.rescale c) η J) = 4 :=
    (show ∀ s b : ℕ, s = 3 → s < b → b ≤ 4 → b = 4 by omega) _ _ dim gap hi
  exact ⟨G.toGood,G.fn,G.loss,b,dim,(first_dim_scale a η c).le.trans A.one.le,
    cost.le,u,(LinearMap.finrank_range_of_inj inj).trans b⟩

theorem regular : RegularCase a η S := by
  obtain ⟨W,op,ne,all⟩ := good_charts d A.hessian
  refine ⟨A.data,A.pos,A.toBoundary.dim,A.count,?_⟩
  intro U ou live
  obtain ⟨f,⟨fw,fu⟩,fs,hi,c,J,R,G,cost,dim,_⟩ := A.tight _ (op.inter ou)
    (meet_open _ _ op ou ne live)
  obtain ⟨x,hx,fx⟩ := all _ fw
  exact ⟨f,⟨fu,fs⟩,hi,c,J,R,A.regular_at G cost dim hx fx⟩

end FourRows
end
end Length39.Three
#print axioms Length39.Three.FourRows.regular

/-! Positive full second conductor in the three-dimensional case. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}

variable [IsAlgClosed K] [CharZero K]

theorem no_positive (A : Data a η S 3) (rect : RectBound K 3 33)
    (gen : Polar.Generic a η) (dense : DenseGood a η S 3) (pos : 1 ≤ finrank K (fullZ a η))
    (regular : RegularCase a η S → False) : False := by
  have B := to_boundary (to_rich A rect gen dense pos) rect regular
  obtain ⟨d,dn⟩ := B.element
  have four : finrank K (rowSpace a η) = 4 := by
    have lo := B.two_rows rect
    have hi := (rowSpace a η).finrank_le
    rw [show finrank K (V K) = 4 by simp [V]] at hi
    have two : finrank K (rowSpace a η) ≠ 2 := B.not_two rect
    have three : finrank K (rowSpace a η) ≠ 3 := B.not_three rect
    omega
  have T : FourRows a η S d := ⟨B,dn,four,rect⟩
  exact regular T.regular

end
end Length39.Three
#print axioms Length39.Three.no_positive
