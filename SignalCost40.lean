module

public import SignalIso40
public import FirstRows40

@[expose] public section

/-! The full matrices of the projected first conductor enforce the rank condition in the signal argument. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart Length39.Small
variable {I H : Type*} [Fintype I] [AddCommGroup H] [Module K H]
variable {T : H →ₗ[K] P3 K →ₗ[K] V K}
variable {a : Square K I} {η f : V K} {J : Chart K} {Q : Test K}

omit [Fintype I] in
theorem linear_read (S : Submodule K (V K)) (small : finrank K S ≤ 1) :
    ∃ t : V K, ∀ v ∈ S, v ⬝ᵥ t = 0 → v = 0 := by
  by_cases eq : S = ⊥
  · exact ⟨0,fun v h _ => eq.le h⟩
  obtain ⟨x,hx,xn⟩ := (Submodule.ne_bot_iff _).mp eq
  have h := Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    (small.trans_eq (finrank_span_singleton xn).symm)
  obtain ⟨u,hu⟩ := exists_dotProduct_eq_one _ xn
  refine ⟨u,?_⟩
  intro v hv e
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp (h.ge hv)
  rw [smul_dotProduct,dotProduct_comm,hu,smul_eq_mul,mul_one] at e
  rw [e,zero_smul]

def firstForm (a : Square K I) (η : V K) (J : Chart K) (t : V K) :
    D3 a η J →ₗ[K] P3 K →ₗ[K] Dual K (V K) where
  toFun d := ((dotProductBilin K K).comp ((mulVecBilin K K).flip t)).comp (first a η J d)
  map_add' := by
    intro x y
    have eq : first a η J (x+y) = first a η J x + first a η J y := by
      apply LinearMap.ext
      intro u
      apply a.gamma_injective
      rw [LinearMap.add_apply,map_add,gamma_first,gamma_first,gamma_first,Submodule.coe_add,mul_add]
    rw [eq,LinearMap.comp_add]
  map_smul' := by
    intro c x
    have eq : first a η J (c • x) = c • first a η J x := by
      apply LinearMap.ext
      intro u
      apply a.gamma_injective
      rw [LinearMap.smul_apply,map_smul,gamma_first,gamma_first,Submodule.coe_smul_of_tower,
        mul_smul_comm]
    rw [eq,LinearMap.comp_smul];rfl

theorem signal_cost [IsAlgClosed K] (ok : AllRows T a η J) (rect : RectBound K 3 33)
    (rd : Ready a η J Q f) (hr : Fintype.card I = 39) (big : 2 ≤ finrank K (D3 a η J))
    (X W : Submodule K (P3 K)) (S : Submodule K (V K))
    (low : 4 ≤ finrank K X + finrank K W) (small : finrank K S ≤ 1)
    (kill : ∀ d, ∀ x ∈ X, ∀ w ∈ W, pencil a η J d x w = 0)
    (into : ∀ C ∈ symmSpace T, ∀ x ∈ X, C x ∈ S) : False := by
  let L := W.map J.vecMulLinear
  let Y := L.dualAnnihilator
  have cost := Subspace.finrank_add_finrank_dualAnnihilator_eq L
  have inj := rows_inj J Q rd.core.hR
  have e : finrank K L = finrank K W := by
    unfold L
    rw [← LinearMap.range_domRestrict,LinearMap.finrank_range_of_inj (fun _ _ h => Subtype.ext (inj h))]
  rw [show finrank K (V K) = 4 by simp [V],e] at cost
  have le : finrank K Y ≤ finrank K X := by unfold Y;omega
  have xp : 0 < finrank K X := by
    have hi := W.finrank_le
    rw [show finrank K (P3 K) = 3 by simp [P3]] at hi
    omega
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos xp
  obtain ⟨t,test⟩ := linear_read S small
  let F := firstForm a η J t
  have sub (d : D3 a η J) (x : X) : F d x.val ∈ Y := by
    apply (Submodule.mem_dualAnnihilator _).mpr
    rintro _ ⟨w,hw,rfl⟩
    change (first a η J d x.val *ᵥ t) ⬝ᵥ (w ᵥ* J) = 0
    have m := kill d x.val x.property w hw
    change rowLinearEquiv (J * first a η J d x.val) w = 0 at m
    rw [rowLinearEquiv_apply,vecMulLinear_apply,← vecMul_vecMul] at m
    rw [dotProduct_comm,dotProduct_mulVec,m,zero_dotProduct]
  let G : D3 a η J →ₗ[K] X →ₗ[K] Y :=
    { toFun d := ((F d).domRestrict X).codRestrict Y (sub d)
      map_add' := by
        intro p q
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_add F p q) x.val)
      map_smul' := by
        intro c p
        apply LinearMap.ext
        intro x
        exact Subtype.ext (DFunLike.congr_fun (map_smul F c p) x.val) }
  obtain ⟨d,dn,x,xn,z⟩ := some_singular (K:=K) (H:=D3 a η J) (X:=X) (Y:=Y) G big le
  have zero : first a η J d x.val = 0 := by
    apply rowLinearEquiv.injective
    rw [map_zero,rowLinearEquiv_apply]
    apply LinearMap.ext
    intro y
    apply test _ (into _ (ok.first_sym d y) _ x.property)
    change (y ᵥ* first a η J d x.val) ⬝ᵥ t = 0
    rw [← dotProduct_mulVec,dotProduct_comm]
    exact DFunLike.congr_fun (congrArg Subtype.val z) y
  have dz := gamma_first a η J d x.val
  rw [zero,map_zero] at dz
  have nz := projected_nozero a η J rect rd.nonzero rd.core.hη rd.core.hgen
    inj rd.core.hg rd.core.h1 hr.le
  have wn : word a η J x.val ≠ 0 := fun e =>
    xn (Subtype.ext (word_injective _ _ _ rd.core.hη inj (e.trans (map_zero _).symm)))
  exact dn (Subtype.ext ((nz _ ⟨x.val,rfl⟩ _ d.property dz.symm).resolve_left wn))

end
end Length39.Four.Relations
