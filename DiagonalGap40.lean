module

public import NoReading40

@[expose] public section

/-! On each free plane the output family is diagonal. Two
different such planes span a complement to the original column. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

variable {U H : Submodule K (V K)}

omit [Fintype I] in
theorem scalar_factor {f g : Dual K (V K)} (fn : f ≠ 0)
    (sub : ∀ v, f v = 0 → g v = 0) :
    ∃ c, ∀ v, g v = f v * c := by
  obtain ⟨x,hx⟩ := DFunLike.ne_iff.mp fn
  let w := (f x)⁻¹ • x
  have eq : f w = 1 := (map_smul f _ x).trans (inv_mul_cancel₀ hx)
  refine ⟨g w,?_⟩
  intro v
  have z := sub (v-f v • w)
    (by rw [map_sub,map_smul,eq,smul_eq_mul,mul_one,sub_self])
  rw [map_sub,map_smul,smul_eq_mul] at z
  exact sub_eq_zero.mp z

namespace Gap
variable (G : Gap a η) (A : Scene a η)
  (small : finrank K (dualTest a η).ker ≤ 15)
  (many : finrank K (planeValues a η) < finrank K (fullZ a η))

def recover : Module.End K (V K) :=
  (((mulVecBilin K K).flip (Pi.single 0 1)).comp
    (LinearMap.applyₗ (Pi.single 0 1))).comp G.output

theorem recovered {w : V K} (diag : ∀ v, G.output θ v = vecMulVec w v) :
    G.adjusted G.recover θ = 0 := by
  have hw : G.recover θ = w := by
    change G.output θ (Pi.single 0 1) *ᵥ Pi.single 0 1 = w
    rw [diag,vecMulVec_mulVec,dotProduct_single,Pi.single_eq_same,mul_one,op_smul_eq_smul,one_smul]
  apply LinearMap.ext
  intro v
  change G.output θ v - vecMulVec (G.recover θ) v = 0
  rw [hw,diag,sub_self]

theorem on_eta : G.adjusted G.recover η = 0 := by
  apply G.recovered (w:=0)
  intro v
  rw [zero_vecMulVec]
  apply rowLinearEquiv.injective
  rw [map_zero]
  exact DFunLike.congr_fun (LinearMap.mem_ker.mp G.mem) v

include A small many in
theorem on_plane [IsAlgClosed K] (P : Plane η H) (sub : U ≤ H)
    (du : 2 ≤ finrank K U) (D : Free a η U) :
    U ≤ (G.adjusted G.recover).ker := by
  have all (θ : V K) (ht : θ ∈ U) : ∃ s l, G.fits θ s l := by
    by_cases h : θ = 0
    · refine ⟨0,0,?_⟩
      intro v _
      rw [h,map_zero,LinearMap.zero_apply,zero_vecMulVec]
    obtain ⟨z,zn,hz⟩ := contract_live many θ
    obtain ⟨s,hs⟩ := G.fit_exists hz (G.live_defect A D hz ht h zn)
    exact ⟨s,_,hs⟩
  obtain ⟨B,hB⟩ := G.fit_linear U all
  have zero (L : Dual K (M4 K)) :
      ∀ θ ∈ U, ((L.compRight K).comp (G.adjusted B)) θ = 0 := by
    apply G.no_reading A D small many P sub du
    intro θ ht tn z zn hz
    have l := G.live_defect A D hz ht tn zn
    obtain ⟨s,hs⟩ := G.fit_exists hz l
    apply scalar_factor (g:=L.comp (G.adjusted B θ)) l
    intro v hv
    change L (G.output θ v - vecMulVec (B θ) v) = 0
    rw [hB θ ht s _ hs,hs v hv,sub_self,map_zero]
  intro θ ht
  apply LinearMap.mem_ker.mpr
  apply G.recovered (w:=B θ)
  intro v
  apply sub_eq_zero.mp
  by_contra bad
  obtain ⟨L,ne,_⟩ := Submodule.exists_le_ker_of_notMem
    (show G.output θ v - vecMulVec (B θ) v ∉ (⊥ : Submodule K (M4 K)) from bad)
  exact ne (DFunLike.congr_fun (zero L θ ht) v)

include A small many in
theorem on_all [IsAlgClosed K] : ∀ θ, G.adjusted G.recover θ = 0 := by
  let W := (G.adjusted G.recover).ker
  obtain ⟨H,P⟩ := plane_exists A.prep.hη
  have full (F : Submodule K (V K)) (df : finrank K F ≤ 1) :
      ∃ U : Submodule K (V K), U ≤ H ⊓ W ∧ 2 ≤ finrank K U ∧
        ∀ θ ∈ U, θ ≠ 0 → θ ∉ F := by
    obtain ⟨U,sub,du,free⟩ := plane_free A small P F df
    have D : Free a η U :=
      ⟨fun v hv vn => P.free v (sub hv) vn,fun v hv vn => (free _ hv vn).2⟩
    exact ⟨U,le_inf sub (G.on_plane A small many P sub du D),du,fun v hv vn => (free v hv vn).1⟩
  have sub : H ≤ W := by
    by_contra out
    have low : finrank K (H ⊓ W : Submodule K (V K)) < 3 := by
      rw [← P.dim]
      exact Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge inf_le_left (fun e => out (e.trans inf_le_right)))
    obtain ⟨U,le,du,_⟩ := full ⊥ (by rw [finrank_bot];decide)
    obtain ⟨u,hu,un⟩ := (Submodule.ne_bot_iff _).mp (Submodule.one_le_finrank_iff.mp
      (show 1 ≤ finrank K U by omega))
    obtain ⟨V',sub,dv,avoid⟩ := full _ (finrank_span_singleton un).le
    have eq := Submodule.eq_of_le_of_finrank_le sub ((Nat.le_of_lt_succ low).trans dv)
    exact avoid u (eq.ge (le hu)) un (Submodule.subset_span (Set.mem_singleton _))
  have out : η ∉ H := fun e =>
    P.free η e A.prep.hη (Submodule.subset_span (Set.mem_singleton _))
  have wide : H ⊔ Submodule.span K {η} = ⊤ := Submodule.eq_top_of_finrank_eq
    (by rw [Submodule.finrank_sup_span_singleton out,P.dim];simp [V])
  have top : ⊤ ≤ W := wide.ge.trans (sup_le sub
    ((Submodule.span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr G.on_eta)))
  exact fun θ => LinearMap.mem_ker.mp (top (show θ ∈ ⊤ from trivial))

end Gap

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Gap.on_all
