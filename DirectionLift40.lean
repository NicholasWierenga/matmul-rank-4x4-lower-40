module

public import StrongLow40
public import GlueOpen40

@[expose] public section

/-! A linear variation which is represented by a pure tensor in its
own direction is represented by a common row in every direction. -/
namespace Length39.Small
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39 Three SixLimit
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {R : Test K}
variable {c : I → Kˣ} {S : Set (V K)}

namespace Glue

variable {B : Submodule K (Chart K)} {u v α β : P3 K} {s t : V K}

structure Firm (B : Submodule K (Chart K)) (u : P3 K) : Prop where
  nz : u ≠ 0
  dim : finrank K ((Rank38.rowEval u).domRestrict B).ker = 1
  rk : ∀ X ∈ B, u ᵥ* X = 0 → X ≠ 0 → 2 ≤ finrank K X.vecMulLinear.range

theorem firm_on [CharZero K] [IsAlgClosed K] (G : Low a η J R f) (rect : RectBound K 3 33)
    (T : Set (P3 K)) (op : OpenLine K T) (ne : T.Nonempty) :
    ∃ u ∈ T, Firm (projected a η J) u := by
  obtain ⟨u,hu,p,r⟩ := G.strong_on rect T op ne
  refine ⟨u,hu,?_,?_,r⟩
  · intro e
    subst u
    obtain ⟨x,xn⟩ := exists_ne (0 : V K)
    obtain ⟨y,hy⟩ := p x
    exact xn (hy.symm.trans (zero_vecMul y.val))
  have eq := (evalH a η J u).finrank_range_add_finrank_ker
  rw [G.five,LinearMap.range_eq_top.mpr p,finrank_top,
    show finrank K (V K) = 4 by simp [V]] at eq
  exact Nat.add_left_cancel (show 4 + finrank K (evalH a η J u).ker = 4 + 1 from eq)

theorem separate3 (out : β ∉ Submodule.span K {α}) :
    ∃ x : P3 K, x ⬝ᵥ α = 0 ∧ x ⬝ᵥ β = 1 := by
  obtain ⟨φ,nz,hs⟩ := Submodule.exists_le_ker_of_notMem out
  obtain ⟨x,rfl⟩ := (dotProductEquiv K (Fin 3)).surjective φ
  have n : x ⬝ᵥ β ≠ 0 := nz
  have z : x ⬝ᵥ α = 0 := hs (Submodule.mem_span_singleton_self _)
  exact ⟨(x ⬝ᵥ β)⁻¹ • x,by rw [smul_dotProduct,z,smul_zero],
    by rw [smul_dotProduct,smul_eq_mul,inv_mul_cancel₀ n]⟩

theorem Firm.mult (h : Firm B u) {X Y : Chart K}
    (m : X ∈ B) (k : u ᵥ* X = 0) (n : X ≠ 0) (m' : Y ∈ B) (k' : u ᵥ* Y = 0) :
    ∃ c : K, Y = c • X := by
  let x : B := ⟨X,m⟩
  have xn : x ≠ 0 := fun e => n (congrArg Subtype.val e)
  have eq : Submodule.span K {x} = ((Rank38.rowEval u).domRestrict B).ker := by
    refine Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr k) ?_
    rw [h.dim,finrank_span_singleton xn]
  have y : (⟨Y,m'⟩ : B) ∈ Submodule.span K {x} := eq.ge k'
  obtain ⟨d,hd⟩ := Submodule.mem_span_singleton.mp y
  exact ⟨d,congrArg Subtype.val hd.symm⟩

theorem Firm.pure (h : Firm B u) (k : u ⬝ᵥ α = 0) (n : α ≠ 0)
    (m : vecMulVec α s ∈ B) : s = 0 := by
  have eq : vecMulVec α s = 0 := by
    by_contra z
    have b := h.rk _ m (by rw [vecMul_vecMulVec,k,zero_smul]) z
    have le : (vecMulVec α s).vecMulLinear.range ≤ Submodule.span K {s} := by
      rintro _ ⟨v,rfl⟩
      rw [vecMulLinear_apply,vecMul_vecMulVec]
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
    have c := b.trans (Submodule.finrank_mono le)
    by_cases hs : s = 0
    · exact z (by rw [hs];ext; simp [vecMulVec])
    rw [finrank_span_singleton hs] at c
    contradiction
  obtain ⟨w,hw⟩ := exists_dotProduct_eq_one _ n
  have e := congrArg (fun A => w ᵥ* A) eq
  simpa [vecMul_vecMulVec,hw] using e

def represents (B : Submodule K (Chart K)) (A : P3 K →ₗ[K] Chart K) (s : V K) :
    Submodule K (P3 K) :=
  B.comap (A - (vecMulVecBilin K K).flip s)

variable {A : P3 K →ₗ[K] Chart K}
theorem rep_iff : α ∈ represents B A s ↔ A α - vecMulVec α s ∈ B := Iff.rfl

theorem Firm.unique (h : Firm B u) (k : u ⬝ᵥ α = 0) (n : α ≠ 0)
    (a : α ∈ represents B A s) (b : α ∈ represents B A t) : s = t := by
  apply sub_eq_zero.mp
  apply h.pure k n
  have diff := B.sub_mem (rep_iff.mp b) (rep_iff.mp a)
  rwa [sub_sub_sub_cancel_left,← vecMulVec_sub] at diff

theorem extend_line (A : P3 K →ₗ[K] Chart K) (B : Submodule K (Chart K))
    (dense : ∀ T : Set (P3 K), OpenLine K T → T.Nonempty →
      ∃ γ ∈ T, ∃ s, γ ∈ represents B A s) (h : Firm B u) (k : u ⬝ᵥ α = 0) :
    ∃ s, α ∈ represents B A s := by
  by_cases n : α = 0
  · exact ⟨0,n ▸ Submodule.zero_mem _⟩
  let P : P3 K →ₗ[K] (K × V K) →ₗ[K] (Chart K ⧸ B) :=
    { toFun := fun γ => B.mkQ.comp
        (((LinearMap.fst K K (V K)).smulRight (A γ)) -
          ((vecMulVecBilin K K γ).comp (LinearMap.snd K K (V K))))
      map_add' := by
        intro γ ρ
        apply LinearMap.ext
        rintro ⟨d,x⟩
        change B.mkQ (d • A (γ+ρ) - vecMulVec (γ+ρ) x) =
          B.mkQ (d • A γ - vecMulVec γ x) + B.mkQ (d • A ρ - vecMulVec ρ x)
        rw [map_add A,smul_add,add_vecMulVec,← map_add]
        congr 1
        abel
      map_smul' := by
        intro r γ
        apply LinearMap.ext
        rintro ⟨d,x⟩
        change B.mkQ (d • A (r • γ) - vecMulVec (r • γ) x) =
          r • B.mkQ (d • A γ - vecMulVec γ x)
        rw [map_smul A,smul_vecMulVec,smul_comm d,← smul_sub,map_smul] }
  have bad : ¬Function.Injective (P α) := by
    intro inj
    obtain ⟨γ,i,x,m⟩ := dense _ (affine_inj P (fun x y => ⟨P y,fun t => by rw [map_add,map_smul]⟩))
      ⟨α,inj⟩
    have e : P γ (1,x) = 0 := by
      change B.mkQ ((1 : K) • A γ - vecMulVec γ x) = 0
      rw [one_smul]
      exact (Submodule.Quotient.mk_eq_zero _).mpr (rep_iff.mp m)
    exact one_ne_zero (congrArg Prod.fst ((show Function.Injective (P γ) from i) (e.trans (map_zero _).symm)))
  obtain ⟨⟨d,x⟩,m,nz⟩ := (P α).ker.ne_bot_iff.mp (mt LinearMap.ker_eq_bot.mp bad)
  have b : d • A α - vecMulVec α x ∈ B := (Submodule.Quotient.mk_eq_zero _).mp m
  have dn : d ≠ 0 := by
    intro z
    rw [z,zero_smul,zero_sub] at b
    exact nz (Prod.ext z (h.pure k n (B.neg_mem_iff.mp b)))
  refine ⟨d⁻¹ • x,rep_iff.mpr ?_⟩
  have mem := B.smul_mem d⁻¹ b
  rwa [smul_sub,inv_smul_smul₀ dn,← vecMulVec_smul] at mem

end Glue
end
end Length39.Small

