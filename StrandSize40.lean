module

public import OutputJump40

@[expose] public section

/-! The inverse image of a line of defect values consists of
one-argument defects. A plane of values restricts this inverse
image by at most four conditions. -/
namespace Length39.FiveJump
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth DefectRatio Length39.Section Length39.Section.System

noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {v f r : V K}
variable {L E : Submodule K (I → K)}
variable {H : Submodule K (V K)} {D : Submodule K (Maps K)}

variable {q t : QuotB a η}

def angles (q : QuotB a η) := (globalDefect a η).range.comap (tensor.flip q)

def strands (q : QuotB a η) :=
  conductor (extensionBy a η (Submodule.span K {q})) (Rank344.M a η)

theorem strands_iff (p : Prepared a η) (qn : q ≠ 0) (y : I → K) :
    y ∈ strands q ↔ ∃ f, globalDefect a η y = tensor f q := by
  rw [strands,extension_iff p]
  constructor
  · intro h
    obtain ⟨ℓ,ne,_⟩ := Submodule.exists_le_ker_of_notMem
      (show q ∉ (⊥ : Submodule K (QuotB a η)) from qn)
    let ψ := (ℓ q)⁻¹ • ℓ
    have one : ψ q = 1 := inv_mul_cancel₀ ne
    let F := ψ.comp (globalDefect a η y)
    let f := (dotProductEquiv K (Fin 4)).symm F
    refine ⟨f,?_⟩
    apply LinearMap.ext
    intro u
    have e : f ⬝ᵥ u = ψ (globalDefect a η y u) :=
      DFunLike.congr_fun ((dotProductEquiv K (Fin 4)).apply_symm_apply F) u
    change globalDefect a η y u = (f ⬝ᵥ u) • q
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (h u)
    rw [e,← hc,map_smul,one,smul_eq_mul,mul_one]
  rintro ⟨f,hf⟩ u
  exact Submodule.mem_span_singleton.mpr ⟨f ⬝ᵥ u,by rw [hf];rfl⟩

theorem strands_dim (p : Prepared a η) (qn : q ≠ 0) :
    finrank K (strands q) = finrank K (angles q) + finrank K (fullZ a η) := by
  let Q := globalDefect a η
  let T : V K →ₗ[K] V K →ₗ[K] QuotB a η := tensor.flip q
  have inj : Function.Injective T := by
    apply (injective_iff_map_eq_zero _).mpr
    intro f e
    by_contra fn
    obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ fn
    have z : (f ⬝ᵥ u) • q = 0 := DFunLike.congr_fun e u
    rw [dotProduct_comm,hu,one_smul] at z
    exact qn z
  have eq : (strands q).map Q = (angles q).map T := by
    apply le_antisymm
    · rintro _ ⟨y,hy,rfl⟩
      obtain ⟨f,hf⟩ := (strands_iff p qn y).mp hy
      exact ⟨f,⟨y,hf⟩,hf.symm⟩
    rintro _ ⟨f,⟨y,hy⟩,rfl⟩
    exact ⟨_,(strands_iff p qn y).mpr ⟨f,hy⟩,hy⟩
  have sub : Q.ker ≤ strands q := by
    intro y hy
    exact (strands_iff p qn y).mpr ⟨0,(LinearMap.mem_ker.mp hy).trans (by rw [map_zero];rfl)⟩
  have d := count_kernel Q (strands q)
  rw [eq,inf_eq_right.mpr sub,← (Submodule.equivMapOfInjective _ inj (angles q)).finrank_eq] at d
  exact d.symm.trans (by rw [show Q.ker = fullZ a η from global_ker p.hη])

theorem strands_overlap (p : Prepared a η) (apart : t ∉ Submodule.span K {q}) :
    strands q ⊓ strands t ≤ fullZ a η := by
  rw [← global_ker p.hη]
  intro y hy
  apply LinearMap.mem_ker.mpr
  apply LinearMap.ext
  intro u
  have hq := (extension_iff p (Submodule.span K {q}) y).mp hy.1 u
  have ht := (extension_iff p (Submodule.span K {t}) y).mp hy.2 u
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp ht
  by_cases cn : c = 0
  · rw [← hc,cn,zero_smul];rfl
  exact False.elim (apart ((Submodule.smul_mem_iff _ cn).mp (hc.symm ▸ hq)))

theorem small_loss (p : Prepared a η) (W : Submodule K (QuotB a η))
    (dim : finrank K W = 2) (hq : q ∈ W) (qn : q ≠ 0)
    (high : 11 ≤ finrank K (conductor (extensionBy a η W) (Rank344.M a η))) :
    7 ≤ finrank K (strands q) := by
  let L := Submodule.span K {q}
  have low : ¬ W ≤ L := by
    intro h
    have le := Submodule.finrank_mono h
    rw [dim,show finrank K L = 1 from finrank_span_singleton qn] at le
    contradiction
  obtain ⟨z,hz,zn⟩ := Set.not_subset.mp low
  obtain ⟨ℓ,ne,zero⟩ := Submodule.exists_le_ker_of_notMem zn
  have ker : W ⊓ ℓ.ker ≤ L := by
    have sub : L ≤ W ⊓ ℓ.ker := le_inf ((Submodule.span_singleton_le_iff_mem _ _).mpr hq) zero
    have strict : W ⊓ ℓ.ker < W := lt_of_le_not_ge inf_le_left (fun e => ne (e hz).2)
    have hi := Submodule.finrank_lt_finrank_of_lt strict
    rw [dim] at hi
    exact (Submodule.eq_of_le_of_finrank_le sub
      ((Nat.le_of_lt_succ hi).trans_eq (finrank_span_singleton qn).symm)).ge
  let Q := (ℓ.compRight K).comp (globalDefect a η)
  let M := conductor (extensionBy a η W) (Rank344.M a η)
  have sub : M ⊓ Q.ker ≤ strands q := by
    intro y hy
    apply (extension_iff p L _).mpr
    exact fun u => ker ⟨(extension_iff p W _).mp hy.1 u,
      DFunLike.congr_fun (LinearMap.mem_ker.mp hy.2) u⟩
  have cap : finrank K (M.map Q) ≤ 4 := (M.map Q).finrank_le.trans_eq
    (by rw [show finrank K (V K →ₗ[K] K) = 4 by simp [V]])
  have d := count_kernel Q M
  have lo := Submodule.finrank_mono sub
  change 11 ≤ finrank K M at high
  omega

theorem strands_le (p : Prepared a η) {W : Submodule K (QuotB a η)}
    (hq : q ∈ W) : strands q ≤ extensionBy a η W := by
  intro y hy
  have h := conductor_le_of_one_mem _ (Rank344.M a η) p.h1 hy
  exact ((Submodule.span_singleton_le_iff_mem _ _).mpr hq) h

theorem near_rank (p : Prepared a η) {W : Submodule K (QuotB a η)}
    (sub : E ≤ extensionBy a η W) (rn : r ≠ 0) :
    finrank K E ≤ finrank K (E.map (LinearMap.mulLeft K (words a η r))) + finrank K W := by
  let Q := (B0 a η).mkQ
  let F := LinearMap.mulLeft K (words a η r)
  let U := E ⊓ F.ker
  have ker : U ⊓ Q.ker = ⊥ := by
    have wn : words a η r ≠ 0 := fun e =>
      rn (words_injective a η p.hη (e.trans (map_zero _).symm))
    apply eq_bot_iff.mpr
    intro x hx
    exact (p.hnz _ (words_mem _ _ r) x ((Submodule.Quotient.mk_eq_zero _).mp hx.2)
      hx.1.2).resolve_left wn
  have cap := count_kernel Q U
  rw [ker,finrank_bot,add_zero] at cap
  have le : U.map Q ≤ W := by rintro _ ⟨x,hx,rfl⟩;exact sub hx.1
  exact (count_kernel F E).ge.trans (Nat.add_le_add_left
    (cap.ge.trans (Submodule.finrank_mono le)) _)

end
end Length39.FiveJump
#print axioms Length39.FiveJump.small_loss
