module

public import Intertwine40

@[expose] public section

/-! Rank estimates for full column maps. -/
namespace Length39.Three
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last Length39.Small
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f u v : V K} {S : Set (V K)} {n : ℕ}
variable {F G : Maps K} {J : Chart K} {R : Test K} {c : I → Kˣ}


omit [Fintype I] in
theorem joint_range (c : F.ker ⊔ G.ker = ⊤) :
    F.range ⊔ G.range ≤ (F+G).range := by
  have decomp (v : V K) := Submodule.mem_sup.mp (show v ∈ F.ker ⊔ G.ker by rw [c];trivial)
  apply sup_le
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := decomp v
    exact ⟨y,by rw [LinearMap.add_apply,map_add,LinearMap.mem_ker.mp hx,
      LinearMap.mem_ker.mp hy,zero_add,add_zero]⟩
  · rintro _ ⟨v,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := decomp v
    exact ⟨x,by rw [LinearMap.add_apply,map_add,LinearMap.mem_ker.mp hx,
      LinearMap.mem_ker.mp hy,zero_add,add_zero]⟩

omit [Fintype I] in
theorem pair_kernel (df : finrank K F.range = 1) (dg : finrank K G.range = 1)
    (sum : finrank K (F+G).range ≤ 1) (ne : F.range ≠ G.range) :
    F.ker = G.ker := by
  have limit : F.ker ⊔ G.ker ≠ ⊤ := by
    intro cov
    have sub := joint_range cov
    exact ne ((Submodule.eq_of_le_of_finrank_le (le_sup_left.trans sub) (sum.trans df.ge)).trans
      (Submodule.eq_of_le_of_finrank_le (le_sup_right.trans sub) (sum.trans dg.ge)).symm)
  have cap := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr limit)
  rw [finrank_top] at cap
  have d := F.finrank_range_add_finrank_ker
  have e := G.finrank_range_add_finrank_ker
  exact (Submodule.eq_of_le_of_finrank_le
      (show F.ker ≤ F.ker ⊔ G.ker from le_sup_left) (by omega)).trans
    (Submodule.eq_of_le_of_finrank_le
      (show G.ker ≤ F.ker ⊔ G.ker from le_sup_right) (by omega)).symm

theorem active_full (prep : Prepared a η) (pos : 1 ≤ finrank K (fullZ a η))
    (un : u ≠ 0) : ∃ G ∈ fullMaps a η, G u ≠ 0 := by
  obtain ⟨z,hz,zn⟩ := (fullZ a η).ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp pos)
  by_contra! van
  have zero : realize a η ⟨z,hz⟩ u = 0 :=
    Full.matrix_ext (fun x => by rw [zero_mulVec]; exact van _ (full_in hz x))
  have eq := beta_realize a η ⟨z,hz⟩ u
  rw [zero,map_zero] at eq
  have e := (prep.hnz _ (words_mem _ _ u) _ (conductor_le_of_one_mem _ _ prep.h1 hz)
    eq.symm).resolve_right zn
  exact un (words_injective _ _ prep.hη (e.trans (map_zero _).symm))

theorem some_two (prep : Prepared a η) (pos : 1 ≤ finrank K (fullZ a η)) :
    ∃ F ∈ fullMaps a η, 2 ≤ finrank K F.range := by
  by_contra! tiny
  have dim (F : Maps K) (m : F ∈ fullMaps a η) (nz : F ≠ 0) : finrank K F.range = 1 :=
    le_antisymm (Nat.le_of_lt_succ (tiny _ m))
      (Submodule.one_le_finrank_iff.mpr (mt LinearMap.range_eq_bot.mp nz))
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  obtain ⟨F,mF,fv⟩ := active_full prep pos vn
  have df := dim _ mF (fun h => fv (by rw [h];rfl))
  obtain ⟨G,mG,bad⟩ := Length39.Three.full_outside prep pos df
  have dg := dim _ mG (fun h => bad (by rw [h,LinearMap.comp_zero]))
  have ne : F.range ≠ G.range := by
    intro e
    apply bad
    apply LinearMap.ext
    intro u
    exact (Submodule.Quotient.mk_eq_zero _).mpr (e.ge ⟨u,rfl⟩)
  have same {D H : Maps K} (md : D ∈ fullMaps a η) (mh : H ∈ fullMaps a η)
      (dd : finrank K D.range = 1) (dh : finrank K H.range = 1)
      (dif : D.range ≠ H.range) : D.ker = H.ker :=
    pair_kernel dd dh (Nat.le_of_lt_succ (tiny _ ((fullMaps a η).add_mem md mh))) dif
  have d := F.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  obtain ⟨x,hx,xn⟩ := F.ker.ne_bot_iff.mp (Submodule.one_le_finrank_iff.mp (by omega))
  obtain ⟨H,mH,nh⟩ := active_full prep pos xn
  have dh := dim _ mH (fun h => nh (by rw [h];rfl))
  have eq : F.ker = H.ker := by
    by_cases e : F.range = H.range
    · exact (same mF mG df dg ne).trans (same mG mH dg dh (ne.symm.trans_eq e))
    exact same mF mH df dh e
  exact nh (LinearMap.mem_ker.mp (eq.le hx))

abbrev nullRows (a : Square K I) (η u : V K) :=
  coordinateOrthogonal ((Full.rowEval u).domRestrict (Rank344.Phys a η)).range

theorem null_cap (prep : Prepared a η) (hr : Fintype.card I = 39)
    (un : u ≠ 0) : finrank K (nullRows a η u) + finrank K (Rank344.E a η) ≤ 7 := by
  let B := (Full.rowEval u).domRestrict (Rank344.Phys a η)
  have hi : finrank K B.ker ≤ 3 := physical_row_cap prep hr.le _ un
  have e := B.finrank_range_add_finrank_ker
  change _ + _ = finrank K (Rank344.Phys a η) at e
  rw [Rank344.dim_phys] at e
  have size := B.range.finrank_le
  rw [show finrank K (V K) = 4 by simp [V]] at size
  unfold nullRows
  rw [finrank_coordinateOrthogonal,Fintype.card_fin]
  change 4 - finrank K B.range + _ ≤ _
  omega

theorem null_range (hn : η ≠ 0) (mem : F ∈ fullMaps a η) (kill : F u = 0) :
    F.range ≤ nullRows a η u := by
  rintro _ ⟨v,rfl⟩ _ ⟨C,rfl⟩
  change (u ᵥ* C.val) ⬝ᵥ F v = 0
  rw [full_sym hn mem _ C.property,kill,dotProduct_zero]

theorem some_failure [IsAlgClosed K] (high : 2 ≤ finrank K (fullMaps a η)) :
    ∃ F ∈ fullMaps a η, F ≠ 0 ∧ ¬ Function.Injective F := by
  by_contra! every
  let T := fullMaps a η
  let _ : AddCommGroup T := Submodule.addCommGroup (R:=K) (M:=Maps K) _
  have nz (u : V K) (G : T) (zero : T.subtype.flip u G = 0) : u = 0 ∨ G = 0 := by
    by_cases gn : G.val = 0
    · exact Or.inr (Subtype.ext gn)
    exact Or.inl (every _ G.property gn (zero.trans (map_zero _).symm))
  have lim := finrank_right_le_one_of_nonsingular_bilinear (K:=K) (T:=V K) (U:=T)
    (V:=V K) rfl T.subtype.flip nz
  exact (by decide : ¬ (2:ℕ) ≤ 1) (high.trans lim)

theorem full_at_most_five [IsAlgClosed K] (prep : Prepared a η)
    (hr : Fintype.card I = 39) (pos : 1 ≤ finrank K (fullZ a η))
    (big : 2 ≤ finrank K (fullMaps a η)) :
    finrank K (Rank344.E a η) ≤ 5 := by
  by_contra! high
  have low (D : Maps K) (md : D ∈ fullMaps a η) (bad : ¬ Function.Injective D) :
      finrank K D.range ≤ 1 := by
    obtain ⟨u,hu,un⟩ := D.ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp bad)
    have lim := null_cap prep hr un
    exact (Submodule.finrank_mono (null_range prep.hη md (u:=u) hu)).trans (by omega : finrank K (nullRows a η u) ≤ 1)
  obtain ⟨F,mF,df⟩ := some_two prep pos
  have fi : Function.Injective F := by
    by_contra bad
    have := low _ mF bad
    omega
  obtain ⟨G,mG,gn,bad⟩ := some_failure big
  have dg := low _ mG bad
  obtain ⟨_,⟨v,rfl⟩,vn⟩ := G.range.ne_bot_iff.mp (mt LinearMap.range_eq_bot.mp gn)
  obtain ⟨x,hx⟩ := LinearMap.injective_iff_surjective.mp fi (G v)
  have xn : x ≠ 0 := fun h => vn (hx.symm.trans (by rw [h,map_zero]))
  have sub : (F.domRestrict G.ker).range ≤ nullRows a η x := by
    rintro _ ⟨u,rfl⟩ _ ⟨C,rfl⟩
    change (x ᵥ* C.val) ⬝ᵥ F u.val = 0
    rw [full_sym prep.hη mF _ C.property,hx,full_sym prep.hη mG _ C.property,
      LinearMap.mem_ker.mp u.property,dotProduct_zero]
  have up := Submodule.finrank_mono sub
  rw [LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (fi h))] at up
  have d := G.finrank_range_add_finrank_ker
  rw [show finrank K (V K) = 4 by simp [V]] at d
  have lim := null_cap prep hr xn
  have t : finrank K G.ker ≤ finrank K (nullRows a η x) := up
  omega

end
end Length39.Three
#print axioms Length39.Three.full_at_most_five
