module

public import PairSharp40

@[expose] public section

/-! An overlap of the physical and diagonal readings would force a rank drop at every row. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open High39.Tests Length39.Projected
variable {X : Type*} [AddCommGroup X] [Module K X] [FiniteDimensional K X]
variable (D : Submodule K (X →ₗ[K] V K)) (J : X →ₗ[K] V K)

theorem overlap (four : finrank K D = 4) (large : 3 ≤ finrank K X)
    (inj : Function.Injective J)
    (s : V K) (sn : s ≠ 0) (hs : diag J s ∈ (pack D).range)
    (t : V K) (ht : diag J t ∈ (pack D).range) : t ∈ Submodule.span K {s} := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  by_contra out
  obtain ⟨x,xs,xt⟩ := unit_separate s t
    (by
      intro mem
      have tn : t ≠ 0 := fun e => out (by rw [e];exact Submodule.zero_mem _)
      have he := Submodule.eq_of_le_of_finrank_le
        ((Submodule.span_singleton_le_iff_mem _ _).mpr mem)
        (by rw [finrank_span_singleton sn,finrank_span_singleton tn])
      exact out (he.ge (Submodule.subset_span (Set.mem_singleton _))))
  obtain ⟨y,yt,ys⟩ := unit_separate t s out
  obtain ⟨g,hg⟩ := hs
  obtain ⟨k,hk⟩ := ht
  let T := (unpack D g).prod (unpack D k)
  have le : (J.prodMap J).range ≤ T.range := by
    rintro _ ⟨⟨u,w⟩,rfl⟩
    refine ⟨Q D u x + Q D w y,?_⟩
    apply Prod.ext
    · change unpack D g (_ + _) = J u
      rw [map_add,pair_value D J hg,pair_value D J hg,xs,ys,one_smul,zero_smul,add_zero]
    change unpack D k (_ + _) = J w
    rw [map_add,pair_value D J hk,pair_value D J hk,xt,yt,one_smul,zero_smul,zero_add]
  have jinj : Function.Injective (J.prodMap J) :=
    fun _ _ e => Prod.ext (inj (congrArg Prod.fst e)) (inj (congrArg Prod.snd e))
  have cap := (Submodule.finrank_mono le).trans T.finrank_range_le
  rw [LinearMap.finrank_range_of_inj jinj,Module.finrank_prod,dual_dim D,four] at cap
  omega

theorem mixed_lower (four : finrank K D = 4) (large : 3 ≤ finrank K X)
    (inj : Function.Injective J) (p : X) (np : J p ≠ 0) :
    19 ≤ finrank K (both D J) := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  let C := (pack D).range
  let L := (diag J).range
  have cap : finrank K ↥(C ⊓ L : Submodule K (Space K X)) ≤ 1 := by
    by_cases bot : C ⊓ L = ⊥
    · rw [bot,finrank_bot];decide
    obtain ⟨_,⟨hs,⟨s,rfl⟩⟩,hn⟩ := (Submodule.ne_bot_iff _).mp bot
    have sn : s ≠ 0 := fun e => hn (by rw [e,map_zero])
    have sub : C ⊓ L ≤ Submodule.span K {diag J s} := by
      rintro _ ⟨ht,⟨t,rfl⟩⟩
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (overlap D J four large inj s sn hs t ht)
      exact Submodule.mem_span_singleton.mpr ⟨c,by rw [← map_smul,hc]⟩
    exact (Submodule.finrank_mono sub).trans_eq (finrank_span_singleton (show diag J s ≠ 0 from hn))
  have dl : finrank K L = 4 := by
    unfold L
    rw [LinearMap.finrank_range_of_inj (diag_inj J p np)]
    simp [V]
  have dc : finrank K C = 16 := by
    unfold C
    rw [LinearMap.finrank_range_of_inj (pack_inj D)]
    simp [four,Module.finrank_pi_fintype]
  have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Space K X) C L
  change 19 ≤ finrank K ↥(C ⊔ L : Submodule K (Space K X))
  omega


theorem overlap_drop (four : finrank K D = 4) (large : 3 ≤ finrank K X)
    (inj : Function.Injective J) (p : X)
    (low : finrank K (both D J) < 20) : 2 ≤ finrank K (Q D p).ker := by
  let _ : AddCommGroup D := Submodule.addCommGroup (R:=K) (M:=X →ₗ[K] V K) _
  let _ : AddCommGroup (Space K X) := LinearMap.addCommGroup
  have ex : ((pack D).range ⊓ (diag J).range : Submodule K (Space K X)) ≠ ⊥ := by
    intro h
    have eq := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Space K X)
      (pack D).range (diag J).range
    let _ : Nontrivial X := Module.nontrivial_of_finrank_pos (show 0 < finrank K X by omega)
    obtain ⟨r,rn⟩ := exists_ne (0 : X)
    have nz : J r ≠ 0 := fun e => rn (inj (e.trans J.map_zero.symm))
    rw [h,finrank_bot,LinearMap.finrank_range_of_inj (pack_inj D),
      LinearMap.finrank_range_of_inj (diag_inj J r nz),
      show finrank K (Fin 4 → D) = 16 by simp [four,Module.finrank_pi_fintype],
      show finrank K (V K) = 4 by simp [V]] at eq
    unfold both at low
    omega
  obtain ⟨_,⟨⟨g,hg⟩,⟨s,rfl⟩⟩,nz⟩ := (Submodule.ne_bot_iff _).mp ex
  have sn : s ≠ 0 := fun e => nz (by rw [e,map_zero])
  obtain ⟨b,bs⟩ := exists_dotProduct_eq_one _ sn
  let T := unpack D g
  have big : J.range ≤ T.range := by
    rintro _ ⟨u,rfl⟩
    exact ⟨Q D u b,by rw [show T = unpack D g from rfl,pair_value D J hg,bs,one_smul]⟩
  have ker : (coordinateHyperplane s).map (Q D p) ≤ T.ker := by
    rintro _ ⟨x,hx,rfl⟩
    apply LinearMap.mem_ker.mpr
    unfold T
    rw [pair_value D J hg,dotProduct_comm,show s ⬝ᵥ x = 0 from hx,zero_smul]
  have high := Submodule.finrank_mono big
  rw [LinearMap.finrank_range_of_inj inj] at high
  have low := Submodule.finrank_mono ker
  have eq := T.finrank_range_add_finrank_ker
  rw [dual_dim D,four] at eq
  have d := count_kernel (Q D p) (coordinateHyperplane s)
  rw [show finrank K (coordinateHyperplane s) = 3 from Nat.add_right_cancel (hyper_dim _ sn)] at d
  apply le_trans _ (Submodule.finrank_mono (show coordinateHyperplane s ⊓ (Q D p).ker ≤ (Q D p).ker from inf_le_right))
  exact (show ∀ a b c d : ℕ, 3 ≤ a → a ≤ b → b+c=4 →
    ∀ e : ℕ, d ≤ c → d+e=3 → 2 ≤ e by intros;omega) _ _ _ _ large high eq _ low d

end
end Length39.Four
