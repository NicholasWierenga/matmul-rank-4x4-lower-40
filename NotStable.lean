module

public import NoRedundancy

@[expose] public section

/-! The product of the full multiplier space with the second
code cannot be invariant. Otherwise point words on wide first
coefficients would contradict minimality. -/
namespace High39.Growth
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {M B : Submodule K (I → K)}

variable {a : Square K I} {η : V K}

theorem all_active (prep : Prepared a η) (i : I) : active (B0 a η) i := by
  by_contra miss
  have missing : ¬ active (smallCode a η ⊥) i := by
    rintro ⟨_,⟨T,_,rfl⟩,nz⟩
    apply miss
    let A := rowLinearEquiv.symm ((coordinateHyperplane η).subtype.comp T)
    refine ⟨_,⟨A,(mem_matricesInto _ _).mpr ?_,rfl⟩,nz⟩
    rw [← rowLinearEquiv_apply]
    unfold A
    rw [LinearEquiv.apply_symm_apply]
    rintro _ ⟨x,rfl⟩
    exact (T x).property
  have h := missing_rows a η prep.hη prep.hreg ⊥ (by rw [finrank_bot];decide) i missing
  apply (prep.hn i).2.1
  apply rowLinearEquiv.injective
  rw [rowLinearEquiv_apply,map_zero]
  exact LinearMap.range_eq_bot.mp (le_bot_iff.mp ((mem_matricesInto _ _).mp h))

theorem silent_product (prep : Prepared a η) :
    allProducts a η ≤ (gammaOut a).ker := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨A,hA,rfl⟩ _ ⟨B,hB,rfl⟩
  obtain ⟨v,hv⟩ := hyperplaneInput_surjective η prep.hη ⟨A,hA⟩
  have hval : vecMulVec η v = A := congrArg Subtype.val hv
  rw [LinearMap.mem_ker,gammaOut_mul,← hval,mul_vecMulVec]
  have e : B *ᵥ η = 0 := by
    funext j
    have q : η ⬝ᵥ (Pi.single j 1 ᵥ* B) = 0 :=
      (mem_matricesInto _ _).mp hB ⟨Pi.single j 1,rfl⟩
    rwa [dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at q
  rw [e,zero_vecMulVec]

theorem wide_constant (prep : Prepared a η) (i : I) (wide : 2 ≤ (a.U i).rank)
    (j : I) (same : ∀ m ∈ Rank344.M a η, m i = m j) : a.U j = a.U i := by
  have eq : a.U i *ᵥ η = a.U j *ᵥ η := by
    funext k
    have h := same _ (words_mem a η (Pi.single k 1))
    rw [words_apply,words_apply,single_dotProduct,single_dotProduct,one_mul,one_mul] at h
    exact h
  have ne : a.U i *ᵥ η ≠ 0 := by
    obtain ⟨u,hu⟩ := a.exists_normalizing_row η prep.hη prep.h1
    intro e
    have h := hu i
    rw [e,dotProduct_zero] at h
    exact zero_ne_one h
  by_contra out
  have c := (common_columns _ _ η _ ne rfl eq.symm (Ne.symm out)
    (prep.hdir i j (by intro r s;rw [eq,mul_comm]))).1
  have h := Submodule.finrank_mono ((mem_matricesInto _ _).mp c)
  rw [finrank_span_singleton ne,Matrix.vecMulLinear_transpose] at h
  exact (by decide : ¬ (2:ℕ) ≤ 1) (wide.trans h)

theorem not_stable (prep : Prepared a η) (hr : Fintype.card I = 38)
    (stable : Rank344.M a η * allProducts a η ≤ allProducts a η) : False := by
  have ex : ∃ i, 2 ≤ (a.U i).rank := by
    by_contra! no
    have cap := rank_one_cost a.rotate.rotate (fun i => Nat.le_of_lt_succ (no i))
    omega
  obtain ⟨i,hi⟩ := ex
  let C := (LinearMap.proj i : (I → K) →ₗ[K] K).ker
  have eq := le_antisymm stable (le_mul_of_one_mem _ _ prep.h1)
  have vanish : allProducts a η ≤ C := by
    apply invariant_le_of_pointWords _ _ C prep.h1 eq
    intro y hy py
    by_contra yn
    apply no_redundancy (a:=a) hr y (silent_product prep hy) i yn
    intro j hj
    exact wide_constant prep i hi j (fun m hm =>
      (isPointWord_iff_constant_on_support _ y).mp py |>.2 m hm i j yn hj)
  obtain ⟨z,hz,zn⟩ := all_active prep i
  exact zn (vanish (le_mul_of_one_mem (Rank344.M a η) (B0 a η) prep.h1 hz))

end
end High39.Growth
