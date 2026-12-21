module

public import AtMostFour40
public import FourDual40

@[expose] public section

/-! With five full column maps every good chart has high row rank.
The first conductor then supplies a common annihilator. Every label
would belong to the combined span by evaluating outside its tests. -/
namespace Length39.WideFour
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth High39.Planes High39.Tests Length39.Projected Length39.Joint SixRow
noncomputable section
open scoped Classical
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {n : ℕ}
variable {f g r s b : V K}


theorem regular [Infinite K] (A : Data a η S n) (rect : RectBound K 3 33)
    (hi : finrank K (planeValues a η) = 5) (hf : f ∈ S) : RegularAt a η f := by
  intro r rn hr
  by_contra! bad
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  obtain ⟨x,hx,y,hy,xn,out⟩ := Four.two_members _ bad
  have sub : combined a η ≤ (dualTest a η).range := combined_sub A.win.prep.hη
  have small : finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) ≤ 1 :=
    Four.row_supported_one rect A hf ⟨r,hr⟩ (fun e => rn (congrArg Subtype.val e))
  have lo := SixRow.pair_bound rn (LinearMap.mem_ker.mp hx) (LinearMap.mem_ker.mp hy)
  have cost := SixRow.pair_cost a η r xn out
  have large := FiveMaps.twenty_three hi
  have low := dual27 (a:=a) A.win.prep.hη A.size
  have l := Submodule.finrank_mono (inf_le_inf_right (pairAt r x y).ker sub)
  have h := count_kernel (pairAt r x y) (combined a η)
  have k := count_kernel (pairAt r x y) (dualTest a η).range
  omega

theorem blocked_at [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33)
    (small : n ≤ 4) (hf : f ∈ S) (reg : RegularAt a η f) :
    ∃ b : V K, b ≠ 0 ∧ ∀ v : V K, f ⬝ᵥ v = 0 → response a η v b = 0 := by
  obtain ⟨fn,c,J,R,_,rd,_⟩ := A.win.center _ hf
  have dim := (projected_dimension _ _ _ _ _ _ rd fn).trans (A.win.dim f hf)
  have le (u : P3 K) : blocked (family (a.rescale c) η J) u ≤ (response a η (u ᵥ* J)).ker := by
    intro x hx
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro z
    have h := congrArg Subtype.val (mem_blocked.mp hx (embed a η c J z))
    change x ᵥ* second (a.rescale c) η J (embed a η c J z) u = 0 at h
    rw [compare_realize] at h
    exact h
  have cap : HighRows (a.rescale c) η J := by
    intro u un
    have vn : u ᵥ* J ≠ 0 := fun h => un (rows_inj _ _ rd.core.hR (h.trans J.vecMulLinear.map_zero.symm))
    have hv : f ⬝ᵥ (u ᵥ* J) = 0 := by rw [dotProduct_comm,← dotProduct_mulVec,rd.hf,dotProduct_zero]
    exact (Submodule.finrank_mono (le u)).trans (reg _ vn hv)
  by_contra no
  apply Four.wide_budget rect rd A.size (dim.le.trans small) cap
  intro L dl all
  obtain ⟨b,hb,bn⟩ := L.ne_bot_iff.mp (by intro e;rw [e,finrank_bot] at dl;contradiction)
  apply no
  refine ⟨b,bn,?_⟩
  intro v hv
  obtain ⟨u,rfl⟩ := (chart_image f fn J R rd.core.hR rd.hf).ge
    (show v ∈ coordinateHyperplane f from hv)
  exact le u (all u hb)

theorem clean_rank (bn : b ≠ 0) (zero : Four.testNumber a η r = 0) :
    4 ≤ finrank K (evaluatedDual a η r b) := by
  have ne : coordinateOrthogonal (evaluatedDual a η r b) = ⊥ := by
    apply eq_bot_iff.mpr
    intro p hp
    have h := supported_at p hp
    change finrank K (a.toCoefficients.supportedTests (ZeroSet a η r)) = 0 at zero
    have eq : vecMulVec p b = 0 := (Submodule.finrank_eq_zero.mp zero).le h
    exact ((outerProduct_eq_zero_iff _ _).mp eq).resolve_right bn
  have d := finrank_coordinateOrthogonal (evaluatedDual a η r b)
  rw [ne,finrank_bot,Fintype.card_fin] at d
  exact Nat.sub_eq_zero_iff_le.mp d.symm

section
variable {X Y : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    [AddCommGroup Y] [Module K Y] {U W : Submodule K X}
omit [Fintype I] in
theorem exact_cost (T : X →ₗ[K] Y) (sub : U ≤ W) (k d l : ℕ)
    (du : k ≤ finrank K U) (dw : finrank K W ≤ d)
    (low : finrank K (U.map T) ≤ l) (high : d+l ≤ k + finrank K (W.map T)) :
    W ⊓ T.ker ≤ U := by
  have inc := inf_le_inf_right T.ker sub
  have h := count_kernel T U
  have g := count_kernel T W
  exact (Submodule.eq_of_le_of_finrank_le inc (by omega)).ge.trans inf_le_left
end

theorem no_five [IsAlgClosed K] (A : Data a η S n) (rect : RectBound K 3 33)
    (small : n ≤ 4) (hi : finrank K (planeValues a η) = 5) : False := by
  obtain ⟨U,op,ne,gen⟩ := pair_open A.win.prep
  obtain ⟨f,hf,hu⟩ := meet_open _ _ A.win.line op A.win.live ne
  have reg := regular A rect hi hf
  obtain ⟨b,bn,kill⟩ := blocked_at A rect small hf reg
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  have up := dual27 (a:=a) A.win.prep.hη A.size
  have sub : combined a η ≤ (dualTest a η).range := combined_sub A.win.prep.hη
  have all (i : I) : dualTest a η (Pi.single i 1) ∈ combined a η := by
    obtain ⟨w,wn,van,empty⟩ := Four.clean_cut rect A hf (gen f hu) i
    have vn : w.val ≠ 0 := fun e => wn (Subtype.ext e)
    have h := clean_rank bn empty
    apply exact_cost (K:=K) (X:=Double K) (Y:=V K) (readAt w.val b) sub 24 27 1
      (combined_size hi _ (reg _ vn w.property)).ge up (combined_row vn (kill _ w.property))
      (Nat.add_le_add_left h 24)
    refine ⟨⟨_,rfl⟩,LinearMap.mem_ker.mpr ?_⟩
    rw [atom,van,zero_smul]
  have back : (dualTest a η).range ≤ combined a η := by
    rintro _ ⟨x,rfl⟩
    have e : x = ∑ i, x i • Pi.single i (1 : K) := by funext i;simp [Pi.single_apply]
    rw [e,map_sum]
    exact Submodule.sum_mem _ (fun i _ => by rw [map_smul];exact Submodule.smul_mem _ _ (all i))
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by rw [A.size];decide)
  obtain ⟨w,wn,_⟩ := Four.clean_cut rect A hf (gen f hu) i
  have eq := combined_size hi _ (reg _ (fun h => wn (Subtype.ext h)) w.property)
  exact FiveMaps.impossible A rect hi ((Submodule.finrank_mono back).trans
    (eq.le.trans (by decide)))

end
end Length39.WideFour

#print axioms Length39.WideFour.no_five
