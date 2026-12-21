module

public import DefectRatio40

@[expose] public section

/-! A nonzero linear readout on a free plane would turn its
distinct projective directions into an injective map from the
field to a finite family of normalized words. -/
namespace Length39.DoubleColumn
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η θ : V K} {S : Set (V K)} {n : ℕ} {y : I → K}

variable {U H : Submodule K (V K)}

theorem row_inside (z : fullZ a η) (hz : z ∈ (contract a η θ).ker) :
    rowSub z ≤ pairRows η θ := by
  rintro _ ⟨_,⟨v,rfl⟩,rfl⟩
  exact ⟨(fullTable a η z v).property,DFunLike.congr_fun (LinearMap.mem_ker.mp hz) v⟩

theorem same_direction [Infinite K] (A : Scene a η)
    (small : finrank K (dualTest a η).ker ≤ 15)
    (P : Plane η H) {φ : V K} (ht : θ ∈ H) (tn : θ ≠ 0) (hp : φ ∈ H)
    (z : fullZ a η) (zn : z ≠ 0) (hz : z ∈ (contract a η θ).ker)
    (hw : z ∈ (contract a η φ).ker) : φ ∈ Submodule.span K {θ} := by
  have eq := Submodule.eq_of_le_of_finrank_le (row_inside z hz)
    ((pairRows_dim A.prep.hη (P.free _ ht tn)).le.trans (low_row A small z zn))
  apply P.same A.prep.hη ht tn hp
  intro x hx
  exact (dotProduct_comm x φ).trans (show φ ⬝ᵥ x = 0 from (row_inside z hw (eq.ge hx)).2)

theorem contract_live
    (many : finrank K (planeValues a η) < finrank K (fullZ a η)) (θ : V K) :
    ∃ z : fullZ a η, z ≠ 0 ∧ z ∈ (contract a η θ).ker := by
  let _ : AddCommGroup (planeValues a η) :=
    Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  have ne : (contract a η θ).ker ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Subspace.dual_finrank_eq];exact many)
  obtain ⟨z,hz,zn⟩ := (Submodule.ne_bot_iff _).mp ne
  exact ⟨z,zn,hz⟩

namespace Gap
variable (G : Gap a η) (A : Scene a η) (D : Free a η U)
  (small : finrank K (dualTest a η).ker ≤ 15)
  (many : finrank K (planeValues a η) < finrank K (fullZ a η))
  (P : Plane η H) (sub : U ≤ H) (du : 2 ≤ finrank K U)
include A D small many P sub du

theorem no_reading [IsAlgClosed K] (F : V K →ₗ[K] Dual K (V K))
    (prop : ∀ θ ∈ U, θ ≠ 0 → ∀ z : fullZ a η, z ≠ 0 → z ∈ (contract a η θ).ker →
      ∃ c : K, ∀ v, F θ v = G.ℓ θ z.val v * c) :
    ∀ θ ∈ U, F θ = 0 := by
  classical
  intro t ht
  by_contra bad
  obtain ⟨v,hv⟩ := DFunLike.ne_iff.mp bad
  have live : F t v ≠ 0 := hv
  let l := F.flip v
  have dim := count_kernel l U
  have hi := (U.map l).finrank_le
  rw [finrank_self] at hi
  have ne : U ⊓ l.ker ≠ ⊥ := Submodule.one_le_finrank_iff.mp
    ((show ∀ m n d : ℕ, m+n=d → m ≤ 1 → 2 ≤ d → 1 ≤ n by omega) _ _ _ dim hi du)
  obtain ⟨p,hp,pn⟩ := (Submodule.ne_bot_iff _).mp ne
  let u (r : K) := t + r • p
  have inside (r) : u r ∈ U := U.add_mem ht (U.smul_mem _ hp.1)
  have read (r) : l (u r) = F t v := by
    rw [show u r = t + r • p from rfl,map_add,map_smul,LinearMap.mem_ker.mp hp.2,smul_zero,add_zero]
    rfl
  have un (r) : u r ≠ 0 := fun e => live ((read r).symm.trans (by rw [e,map_zero]))
  choose w wn zero using fun r => contract_live many (u r)
  choose c eq using fun r => prop _ (inside r) (un r) (w r) (wn r) (zero r)
  have cn (r) : c r ≠ 0 := by
    intro he
    have e := eq r v
    rw [he,mul_zero] at e
    exact live ((read r).symm.trans e)
  let W (i : I) := Set.range (fun r => (w r).val i * c r)
  let _ : ∀ i, Finite (W i) := fun i =>
    (G.finite_ratio A D u w inside un wn zero F c eq i).to_subtype
  let f : K → ((i : I) → W i) := fun r i => ⟨_,r,rfl⟩
  have inj : Function.Injective f := by
    intro r s h
    have e : c r • w r = c s • w s := by
      apply Subtype.ext
      funext i
      change c r * (w r).val i = c s * (w s).val i
      rw [mul_comm,mul_comm (c s)]
      exact congrArg Subtype.val (congrFun h i)
    obtain ⟨b,hb⟩ := Submodule.mem_span_singleton.mp (same_direction A small P
      (sub (inside r)) (un r) (sub (inside s)) (c r • w r) (smul_ne_zero (cn r) (wn r))
      (Submodule.smul_mem _ _ (zero r)) (by rw [e];exact Submodule.smul_mem _ _ (zero s)))
    have both := congrArg l hb
    rw [map_smul,read,read,smul_eq_mul] at both
    have one := mul_right_cancel₀ live (both.trans (one_mul _).symm)
    rw [one,one_smul] at hb
    exact smul_left_injective K pn (add_left_cancel (show t+r • p = t+s • p from hb))
  let _ : Finite K := Finite.of_injective f inj
  exact not_finite K

end Gap

end
end Length39.DoubleColumn

#print axioms Length39.DoubleColumn.Gap.no_reading
