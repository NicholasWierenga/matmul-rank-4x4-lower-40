module

public import FourWideFive40

@[expose] public section

/-! Four full maps require equality at dual rank twenty-six.
Every chart contains a row of rank two. At a row with no supported
test, all omitted label generators belong to the combined span. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


structure Box (a : Square K I) (η : V K) (S : Set (V K)) : Prop where
  data : Data a η S 4
  rect : RectBound K 3 33
  full : finrank K (fullZ a η) = 4
  dim : finrank K (planeValues a η) = 4

namespace Box
variable [IsAlgClosed K] (B : Box a η S)
include B

theorem row (hf : f ∈ S) : ∃ v ∈ lowRows a η, f ⬝ᵥ v = 0 := by
  by_contra! no
  have reg : RegularAt a η f := by
    intro v vn fv
    by_contra! bad
    exact no _ ⟨vn,bad⟩ fv
  obtain ⟨b,bn,kill⟩ := blocked_at B.data B.rect le_rfl hf reg
  apply FiveFour.proper_block (B.data.win.center _ hf).1 reg B.dim bn
  intro v hv
  rw [lineOf,LinearMap.mem_ker,LinearMap.flip_apply]
  exact kill v hv

theorem dual : finrank K (dualTest a η).range = 26 := by
  have h := dual27 (a:=a) B.data.win.prep.hη B.data.size
  have eq := B.dim
  have full := B.full
  have no := no_dual_27 B.data B.rect (by omega) (by omega)
  refine le_antisymm (Nat.le_of_lt_succ (lt_of_le_of_ne h no)) ?_
  by_contra! small
  obtain ⟨U,op,ne,gen⟩ := pair_open B.data.win.prep
  obtain ⟨f,hf,hu⟩ := meet_open _ _ B.data.win.line op B.data.win.live ne
  have reg := regular_chart B.data B.rect B.full.ge B.dim (Nat.le_of_lt_succ small) hf (gen f hu)
  obtain ⟨v,⟨vn,bad⟩,fv⟩ := B.row hf
  exact (by decide : ¬ (2:ℕ) ≤ 1) (bad.trans (reg v vn fv))

theorem tight (hr : r ∈ lowRows a η) (empty : Four.testNumber a η r = 0)
    (i : I) (zi : words a η r i = 0) : dualTest a η (Pi.single i 1) ∈ combined a η := by
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  obtain ⟨x,hx,y,hy,xn,out⟩ := Four.two_members _ hr.2
  have lim := SixRow.pair_bound hr.1 (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
  have cost := SixRow.pair_cost a η r xn out
  change finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) = 0 at empty
  rw [empty,add_zero] at cost
  have sub : combined a η ≤ (dualTest a η).range := combined_sub B.data.win.prep.hη
  apply exact_cost (K:=K) (X:=Double K) (Y:=Pair K) (pairAt r x y) sub 20 26 2
    (CleanRows.twenty B.data B.full.ge B.dim).ge B.dual.le lim (Nat.add_le_add_left cost 20)
  refine ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
  change (readAt r x (dualTest a η (Pi.single i 1)),readAt r y (dualTest a η (Pi.single i 1))) = 0
  rw [atom,atom,zi,zero_smul,zero_smul]
  rfl

theorem wide_at_some (hf : f ∈ S) (gen : PairFree a η f) :
    ∃ v : V K, v ≠ 0 ∧ f ⬝ᵥ v = 0 ∧ finrank K (response a η v).ker ≤ 1 := by
  by_contra! small
  have back : (dualTest a η).range ≤ combined a η := by
    rintro _ ⟨x,rfl⟩
    have e : x = ∑ i, x i • Pi.single i (1 : K) := by funext i;simp [Pi.single_apply]
    rw [e,map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    obtain ⟨w,wn,van,empty⟩ := Four.clean_cut B.rect B.data hf gen i
    have vn : w.val ≠ 0 := fun e => wn (Subtype.ext e)
    exact B.tight ⟨vn,small w.val vn w.property⟩ empty i van
  have cap := Submodule.finrank_mono back
  rw [B.dual,CleanRows.twenty B.data B.full.ge B.dim] at cap
  contradiction
end Box

end
end Length39.WideFour

#print axioms Length39.WideFour.Box.row
#print axioms Length39.WideFour.Box.dual
#print axioms Length39.WideFour.Box.wide_at_some
