module

public import SameImage40

@[expose] public section

/-! Removing the two-dimensional full first conductor by a rank-two
column map on a chart where its rank is preserved. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


theorem five_rows [CharZero K] [IsAlgClosed K] (rect : RectBound K 3 33)
    (G : Good a η J R f 3) (b : finrank K (projected a η J) = 5) :
    (∀ v : P3 K, v ≠ 0 → 2 ≤ finrank K (evalH a η J v).range) ∧
    ∃ v, 3 ≤ finrank K (evalH a η J v).range := by
  let E := chartEval a η J
  have low := (projected_budget G.rd.core G.size).2.2.1
  have cap (v : P3 K) (vn : v ≠ 0) : 2 ≤ finrank K (E v).range := by
    have h := Rank38.row_cap a η J R G.rd.core v vn
    change 24 + 3 * finrank K (E v).ker ≤ _ at h
    have up := chart_upper a η J G.rd.core.hη
    have dim := (E v).finrank_range_add_finrank_ker
    rw [b] at dim
    omega
  refine ⟨cap,show ∃ v, 3 ≤ finrank K (E v).range from ?_⟩
  by_contra! none
  obtain ⟨d,u,nz⟩ := have_diagonal (a:=a) G.rd.core.hη (J:=J) (by omega)
  have fix := tiny_fixed (E:=E) (Y:=Y a η J)
    (by omega) (fun v => Nat.le_of_lt_succ (none v)) (faithful_eval a η J)
    (symY _ _ _ G.rd.core.hη) (eval_spans a η J) u d nz (by
      intro v h x
      have vn : v ≠ 0 := fun e => h (by rw [e,map_zero];rfl)
      exact (Nat.le_of_lt_succ (none x)).trans (cap _ vn))
  have pos := cap u (fun e => nz (by rw [e,map_zero];rfl))
  have cost := product_budget rect G u (Nat.le_trans (by decide) pos)
    (Nat.le_of_lt (none u)) fix
  change _ + (3 * (4-finrank K (E u).range) + 3) ≤ _ at cost
  have := none u
  omega

theorem no_flat_five [CharZero K] [IsAlgClosed K] (rect : RectBound K 3 33)
    (G : Good (a.rescale c) η J R f 3) (fn : f ≠ 0)
    (b : finrank K (projected (a.rescale c) η J) = 5)
    (W : Submodule K (V K)) (dim : finrank K W ≤ 3)
    (rows : ∀ v, (evalH (a.rescale c) η J v).range ≤ W)
    (mF : F ∈ fullMaps a η) (rank : finrank K (restrict f F).range = 2) : False := by
  obtain ⟨cap,u,du⟩ := five_rows rect G b
  have eq := Submodule.eq_of_le_of_finrank_le (rows u) (dim.trans du)
  have hu := le_antisymm ((Submodule.finrank_mono (rows u)).trans dim) du
  obtain ⟨L,dl,flat,_⟩ := flat_extract fn G cap u hu (fun v => (rows v).trans eq.ge)
  let T := L.mkQ.comp (restrict f F)
  have nz : T ≠ 0 := by
    intro e
    have sub : (restrict f F).range ≤ L := by
      rintro _ ⟨v,rfl⟩
      exact (Submodule.Quotient.mk_eq_zero L).mp (DFunLike.congr_fun e v)
    exact (by decide : ¬ (2:ℕ) ≤ 1) (rank.ge.trans ((Submodule.finrank_mono sub).trans dl.le))
  have inj : Function.Injective T := flat _ (mapped_full _ _ _ ⟨F,mF,rfl⟩) nz
  have high := LinearMap.finrank_range_of_inj inj
  have low : finrank K T.range ≤ 2 := by
    unfold T
    rw [LinearMap.range_comp]
    exact (Submodule.finrank_map_le _ _).trans rank.le
  rw [high] at low
  have hh := hyper_dim _ fn
  omega

theorem often_refined [Infinite K] (A : Data a η S n) (dense : DenseGood a η S n) :
    Often (fun f => f ∈ S ∧ ∃ c J R, Refined (a.rescale c) η J R f n) := by
  intro V opV liveV
  obtain ⟨T,op,ne,mx⟩ := maximal_charts a η
  obtain ⟨U,u,nu,max⟩ := choose_joint (Full.space a η)
  obtain ⟨f,⟨hs,hv,ht,hu⟩,c,J,R,G,loss⟩ := dense (V ∩ (T ∩ U)) (opV.inter (op.inter u))
    (meet_open _ _ opV (op.inter u) liveV (meet_open T U op u ne nu))
  refine ⟨f,hv,hs,c,J,R,⟨G,A.thin,(mx f ht J R G.ker G.rd.core.hR).rescale c,
    (A.win.center f hs).1,loss⟩,?_,Five39.max_rescale a η A.max c⟩
  rw [space_rescale]
  exact max f hu J R G.ker G.rd.core.hR

def Rich (a : Square K I) (η f : V K) : Prop :=
  3 ≤ finrank K (projectedMaps a η f) ∧ ∃ c J R, Refined (a.rescale c) η J R f 3

theorem rich_charts [IsAlgClosed K] (A : Data a η S 3)
    (dense : DenseGood a η S 3) (pos : 1 ≤ finrank K (fullZ a η))
    (count : finrank K (fullZ a η) + 4 ≤ 3 * finrank K (fullMaps a η)) :
    Often (fun f => f ∈ S ∧ Rich a η f) := by
  obtain ⟨T,op,live,_,high⟩ := three_columns A.win pos count
  intro U u l
  obtain ⟨f,⟨hf,ht⟩,hs,e⟩ := often_refined A dense _ (u.inter op) (meet_open _ _ u op l live)
  exact ⟨f,hf,hs,high _ ht,e⟩

theorem TwoFive.contra [CharZero K] [IsAlgClosed K] (A : TwoFive a η)
    (rect : RectBound K 3 33) (dense : Often (fun f => f ∈ S ∧ Rich a η f)) : False := by
  obtain ⟨F,mF,d⟩ := some_two A.prep A.pos
  have dim := le_antisymm (A.low mF) d
  have h := F.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at h
  obtain ⟨v,hv,vn⟩ := F.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨f,out,_,high,c,J,R,G⟩ := (dense.avoid vn).get
  have keep : finrank K (restrict f F).range = 2 :=
    (congrArg (fun X : Submodule K (V K) => finrank K X) (skip_kernel F (u:=v) hv out)).trans dim
  have first := (first_dim_scale a η c).trans A.two
  have five : finrank K (Rank344.E (a.rescale c) η) = 5 := by
    rw [star_scale,LinearEquiv.finrank_map_eq,A.five]
  have lo := G.star_projection rect first.ge
  have up := (column_limits rect G.fn G.toGood high).1
  have b : finrank K (projected (a.rescale c) η J) = 5 := by omega
  have eq := G.star_equal rect first.ge (by omega) (by omega)
  obtain ⟨y,yn,ann⟩ := A.miss
  refine no_flat_five rect G.toGood G.fn b (coordinateHyperplane y)
    (Nat.add_right_cancel (hyper_dim _ yn)).le ?_ mF keep
  intro u
  rintro _ ⟨⟨C,hC⟩,rfl⟩
  rw [← eq] at hC
  obtain ⟨D,hD,rfl⟩ := hC
  rw [phys_scale] at hD
  change y ⬝ᵥ (u ᵥ* (J * D)) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,← mulVec_mulVec,ann _ hD,mulVec_zero,dotProduct_zero]

end
end Length39.Three
#print axioms Length39.Three.TwoFive.contra
