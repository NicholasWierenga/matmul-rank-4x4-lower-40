module

public import TightBound40

@[expose] public section

/-! At minimum growth a zero of a projected multiplier cannot cover
all active positions above a nonzero full multiplier. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {R : Test K} {f : V K}

theorem minimal_meets (M L D : Submodule K (I → K)) (sub : L ≤ M) (one : (1 : I → K) ∈ L)
    (nz : ∀ m ∈ M, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (small : finrank K (L * D) < 2 * finrank K D)
    (m n : I → K) (hm : m ∈ M) (hn : n ∈ L) (mn : m ≠ 0) (nn : n ≠ 0) :
    ∃ i, active D i ∧ m i ≠ 0 ∧ n i ≠ 0 := by
  by_contra! disj
  let E := L * D
  let F := (LinearMap.mulLeft K m).domRestrict E
  let L' (x : I → K) := D.map (LinearMap.mulLeft K x)
  have dim (x : I → K) (hx : x ∈ M) (xn : x ≠ 0) : finrank K (L' x) = finrank K D := by
    have inj : Function.Injective ((LinearMap.mulLeft K x).domRestrict D) := by
      apply LinearMap.ker_eq_bot.mp
      apply LinearMap.ker_eq_bot'.mpr
      intro d hd
      exact Subtype.ext ((nz _ hx _ d.property hd).resolve_left xn)
    unfold L'
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj inj]
  have zero (d : I → K) (hd : d ∈ D) : m*(n*d) = 0 := by
    funext i
    change m i * (n i * d i) = 0
    by_cases hm0 : m i = 0
    · rw [hm0,zero_mul]
    by_cases hd0 : d i = 0
    · rw [hd0,mul_zero,mul_zero]
    rw [disj i ⟨_,hd,hd0⟩ hm0,zero_mul,mul_zero]
  have ker : L' n ≤ F.ker.map E.subtype := by
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨⟨n*d,Submodule.mul_mem_mul hn hd⟩,zero d hd,rfl⟩
  have lower := Submodule.finrank_mono ker
  rw [dim n (sub hn) nn,Submodule.finrank_map_subtype_eq] at lower
  have inc : L' m ≤ F.range := by
    rintro _ ⟨d,hd,rfl⟩
    exact ⟨⟨d,le_mul_of_one_mem _ _ one hd⟩,rfl⟩
  have high := Submodule.finrank_mono inc
  rw [dim m hm mn] at high
  have size := F.finrank_range_add_finrank_ker
  change finrank K E < _ at small
  omega

theorem ample_minimal (fr : Frame a η J R) (D : Submodule K (I → K))
    (nz : ∀ m ∈ Rank344.M a η, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (small : finrank K (M3 a η J * D) < 2 * finrank K D) :
    ample (fun i : {i | active D i} => pts a η i.val) := by
  intro φ hφ
  obtain ⟨hm,mn⟩ := full_eval a η fr.hη φ hφ
  let G := {i | active D i}
  let p := fun i : G => pts a η i.val
  let L := Submodule.span K (p '' {i | φ (p i) ≠ 0})
  have top : L.map J.mulVecLin = ⊤ := by
    by_contra ht
    obtain ⟨x,_,hx⟩ := IsConcreteLE.exists_of_lt (lt_top_iff_ne_top.mpr ht)
    obtain ⟨ψ,hψ,hL⟩ := Submodule.exists_le_ker_of_notMem hx
    let u := (dotProductEquiv K (Fin 3)).symm ψ
    have eq (v : P3 K) : u ⬝ᵥ v = ψ v :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 3)).apply_symm_apply ψ) v
    have un : u ≠ 0 := fun z => hψ (by rw [← eq,z,zero_dotProduct])
    have wn : word a η J u ≠ 0 := fun z =>
      un (word_injective _ _ _ fr.hη (rows_inj _ _ fr.hR) (z.trans (map_zero _).symm))
    obtain ⟨i,hi,live,n⟩ := minimal_meets _ _ D (M_sub a η J) fr.h1 nz small _ _ hm ⟨u,rfl⟩ mn wn
    have mem : pts a η i ∈ L := Submodule.subset_span ⟨⟨i,hi⟩,live,rfl⟩
    apply n
    rw [value,← dotProduct_mulVec,eq]
    exact hL (Submodule.mem_map_of_mem mem)
  have le := Submodule.finrank_map_le J.mulVecLin L
  rw [top,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at le
  exact le

theorem conic_growth [Infinite K] (fr : Frame a η J R) (safe : safeAmple (pts a η) J)
    (D : Submodule K (I → K)) (hd : 3 ≤ finrank K D)
    (nz : ∀ m ∈ Rank344.M a η, ∀ w ∈ D, m*w = 0 → m = 0 ∨ w = 0)
    (many : finrank K D + 4 ≤ (evalLabel a η J '' {i | active D i}).ncard) :
    finrank K D + 3 ≤ finrank K (M3 a η J * D) := by
  have inj := word_injective a η J fr.hη (rows_inj _ _ fr.hR)
  have hm : finrank K (M3 a η J) = 3 := by
    rw [M3,LinearMap.finrank_range_of_inj inj]
    simp [P3]
  have no := fun m (hm : m ∈ M3 a η J) d (hd : d ∈ D) => nz _ (M_sub a η J hm) _ hd
  have lo := coordinate_product_growth_of_noZeroDivisors _ D
    (Submodule.one_le_finrank_iff.mp (by omega : 1 ≤ finrank K (M3 a η J)))
    (Submodule.one_le_finrank_iff.mp (by omega)) no
  by_contra! bad
  obtain ⟨A,hA,ha,off⟩ := safe _ (ample_minimal fr D nz (by omega))
  obtain ⟨N,le,two,four,live⟩ := shorten _ hm fr.h1 (evalLabel a η J)
    (fun i j h => funext fun m => h _ m.property) A ha D
    (by omega) no (by omega) (fun _ h => hA h) many
  have val (u : P3 K) (i : I) : word a η J u i = u ⬝ᵥ (J *ᵥ pts a η i) := by
    rw [value,← dotProduct_mulVec]
  exact conic_contradiction _ _ off _ inj val _ two four live
    (fun m hm d hd => no m hm d (le hd))

end
end Length39.Small

#print axioms Length39.Small.conic_growth
