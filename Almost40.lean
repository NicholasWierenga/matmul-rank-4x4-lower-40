module

public import CommutatorBasis40

@[expose] public section

/-! If every commutator has range in a common line, a three-dimensional system containing the identity has a common eigenvector. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {J : H →ₗ[K] End K (V K)} {e x y : H}

/-- It suffices to assume that evaluation on the exceptional line is injective. -/
theorem almost [CharZero K] [IsAlgClosed K] (unit : J e = 1)
    (dim : finrank K H = 3) (L : Submodule K (V K)) (small : finrank K L ≤ 1)
    (test : ∀ z ∈ L, z ≠ 0 → Function.Injective (J.flip z))
    (line : ∀ i j v, bracket (J i) (J j) v ∈ L) :
    ∃ v : V K, v ≠ 0 ∧ ∀ i, ∃ c : K, J i v = c • v := by
  by_cases swap : ∀ i j, bracket (J i) (J j) = 0
  · apply Cubic.simultaneous J
    intro i j v
    exact DFunLike.congr_fun (sub_eq_zero.mp (swap i j)) v
  push Not at swap
  obtain ⟨i,j,ne⟩ := swap
  let A := J i
  let B := J j
  let C := bracket A B
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp ne
  let z := C v
  have zn : z ≠ 0 := hv
  have inside : ∀ w, C w ∈ Submodule.span K {z} := by
    have sub : Submodule.span K {z} ≤ L := (Submodule.span_singleton_le_iff_mem _ _).mpr (line i j v)
    exact fun w => (Submodule.eq_of_le_of_finrank_le sub
      (small.trans_eq (finrank_span_singleton zn).symm)).ge (line i j w)
  obtain ⟨cz,az,bz,aa,bb,ab,ba⟩ := bracket_words A B zn inside
  have exp (h : H) : ∃ a b c : K, J h = a • (1 : End K (V K)) + b • A + c • B := by
    obtain ⟨a,b,c,rfl⟩ := decomp unit ne dim h
    exact ⟨a,b,c,by rw [map_add,map_add,map_smul,map_smul,map_smul,unit]⟩
  let W := C.ker
  have cap : finrank K W ≤ 3 := Nat.le_of_lt_succ
    ((Submodule.finrank_lt_finrank_of_lt
      (lt_top_iff_ne_top.mpr (show W ≠ ⊤ from fun h => ne (LinearMap.ker_eq_top.mp h)))).trans_eq
      (by rw [finrank_top];simp [V]))
  have span : (J.flip z).range = W := by
    apply Submodule.eq_of_le_of_finrank_le
    · rintro _ ⟨h,rfl⟩
      change C (J h z) = 0
      obtain ⟨a,b,c,hc⟩ := exp h
      rw [hc,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
        LinearMap.smul_apply,Module.End.one_apply,map_add,map_add,map_smul,map_smul,map_smul]
      rw [show C z = 0 from cz,show C (A z) = 0 from az,show C (B z) = 0 from bz,
        smul_zero,smul_zero,smul_zero,add_zero,add_zero]
    rw [LinearMap.finrank_range_of_inj (test z (line i j v) zn),dim]
    exact cap
  have stable (w : V K) (hw : w ∈ W) : A w ∈ W ∧ B w ∈ W := by
    obtain ⟨h,rfl⟩ := span.ge hw
    obtain ⟨a,b,c,hc⟩ := exp h
    change C (A (J h z)) = 0 ∧ C (B (J h z)) = 0
    unfold C
    simp only [hc,LinearMap.add_apply,LinearMap.smul_apply,Module.End.one_apply,map_add,map_smul,
      az,bz,aa,bb,ab,ba,smul_zero,zero_add,true_and]
  let U : End K W := (A.domRestrict W).codRestrict W (fun w => (stable _ w.property).1)
  let V' : End K W := (B.domRestrict W).codRestrict W (fun w => (stable _ w.property).2)
  have comm (w : W) : U (V' w) = V' (U w) := Subtype.ext (sub_eq_zero.mp (show C w.val = 0 from w.property))
  let _ : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    ((Submodule.ne_bot_iff _).mpr ⟨z,cz,zn⟩)
  let φ : Bool → End K W := fun b => if b then U else V'
  obtain ⟨w,wn,eig⟩ := Cubic.simultaneous φ (by
    intro x y w
    cases x <;> cases y
    · rfl
    · exact (comm w).symm
    · exact comm w
    · rfl)
  obtain ⟨s,hs⟩ := eig true
  obtain ⟨t,ht⟩ := eig false
  have sw : A w.val = s • w.val := congrArg Subtype.val hs
  have tw : B w.val = t • w.val := congrArg Subtype.val ht
  refine ⟨w.val,fun e => wn (Subtype.ext e),?_⟩
  intro h
  obtain ⟨a,b,c,hc⟩ := exp h
  refine ⟨a+b*s+c*t,?_⟩
  rw [hc,LinearMap.add_apply,LinearMap.add_apply,LinearMap.smul_apply,LinearMap.smul_apply,
    LinearMap.smul_apply,Module.End.one_apply,sw,tw,smul_smul,smul_smul,add_smul,add_smul]

end
end Length39.Four.Relations
