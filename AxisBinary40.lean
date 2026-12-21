module

public import AxisSkew40

@[expose] public section

/-! If every simple symmetrizer has nonzero value at its axis, the
    symmetric bilinear map is diagonal in a basis of its three-space. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]

open Length39.Four.Chart Length39.Three
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]

variable {T : H →ₗ[K] Rect K}
variable {X : P3 K →ₗ[K] Rect K}
variable {r : P3 K}

structure Triple (T : H →ₗ[K] Rect K) (X : P3 K →ₗ[K] Rect K) : Prop where
  inj : Function.Injective X
  sym : ∀ x y, X x y = X y x
  full : X.range = symmSpace T
  all : Spanning T
  simple : ∃ r, r ≠ 0 ∧ finrank K (X r).range = 1
  price : ∀ r, r ≠ 0 → finrank K (X r).range = 1 → finrank K (T.flip r).range = 2

def Transverse (X : P3 K →ₗ[K] Rect K) : Prop :=
  ∀ x, x ≠ 0 → finrank K (X x).range = 1 → X x x ≠ 0

namespace Triple
variable (A : Triple T X)
include A

omit [FiniteDimensional K H] in
theorem law (u : P3 K) (h : H) (x y : P3 K) : X u x ⬝ᵥ T h y = X u y ⬝ᵥ T h x :=
  (show X u ∈ symmSpace T from A.full.le ⟨u,rfl⟩) h x y

omit [FiniteDimensional K H] in
theorem price_one (rn : r ≠ 0) (xr : X r r ≠ 0) (p q : P3 K)
    (pr : X r p = 0) (qr : X r q = 0) (pq : X p q = 0) (pn : p ≠ 0) (qn : q ≠ 0) :
    finrank K (X p).range = 1 := by
  have out : q ∉ Submodule.span K {r} := by
    intro h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp h
    rw [map_smul] at qr
    exact qn (by rw [(smul_eq_zero.mp qr).resolve_right xr,zero_smul])
  have sub : Submodule.span K {r} ⊔ Submodule.span K {q} ≤ (X p).ker :=
    sup_le ((Submodule.span_singleton_le_iff_mem _ _).mpr
      (show r ∈ (X p).ker from (A.sym p r).trans pr))
      ((Submodule.span_singleton_le_iff_mem _ _).mpr pq)
  have hi := Submodule.finrank_mono sub
  rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton rn] at hi
  have pos := Submodule.one_le_finrank_iff.mpr (show (X p).range ≠ ⊥ from
    fun e => pn (A.inj ((LinearMap.range_eq_bot.mp e).trans (map_zero _).symm)))
  have dim := (X p).finrank_range_add_finrank_ker
  rw [show finrank K (P3 K) = 3 by simp [P3]] at dim
  omega

omit [FiniteDimensional K H] in
theorem diagonal [IsAlgClosed K] (nz : Transverse X) :
    ∃ v : Fin 3 → P3 K, (∀ i, X (v i) (v i) ≠ 0) ∧ ∀ i j, i ≠ j → X (v i) (v j) = 0 := by
  obtain ⟨r,rn,one⟩ := A.simple
  have xr := nz r rn one
  let M := (X r).ker
  let Y := coordinateOrthogonal (T.flip r).range
  have dy : finrank K Y = 2 := by
    unfold Y
    rw [finrank_coordinateOrthogonal,Fintype.card_fin,A.price r rn one]
  have dm : finrank K M = 2 := by
    have h := (X r).finrank_range_add_finrank_ker
    rw [one,show finrank K (P3 K) = 3 by simp [P3]] at h
    unfold M
    omega
  have inc (x y : M) : X x.val y.val ∈ Y := by
    rintro _ ⟨h,rfl⟩
    change T h r ⬝ᵥ X x.val y.val = 0
    rw [dotProduct_comm,A.law,A.sym x.val r,show X r x.val = 0 from x.property,zero_dotProduct]
  let F : M →ₗ[K] M →ₗ[K] Y :=
    { toFun x := ((X x.val).domRestrict M).codRestrict Y (inc x)
      map_add' := by
        intro x y
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_add X x.val y.val) v.val)
      map_smul' := by
        intro c x
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_smul X c x.val) v.val) }
  let _ : Nontrivial M := Module.nontrivial_of_finrank_pos ((by decide : 0<2).trans_le dm.ge)
  obtain ⟨p,pn,q,qn,z⟩ := some_singular (K:=K) (H:=M) (X:=M) (Y:=Y) F dm.ge (dy.le.trans dm.ge)
  have hp : p.val ≠ 0 := fun e => pn (Subtype.ext e)
  have hq : q.val ≠ 0 := fun e => qn (Subtype.ext e)
  have zp : X r p.val = 0 := p.property
  have zq : X r q.val = 0 := q.property
  have pq : X p.val q.val = 0 := congrArg Subtype.val z
  have qp : X q.val p.val = 0 := (A.sym _ _).trans pq
  have pp := nz p.val hp (A.price_one rn xr _ _ zp zq pq hp hq)
  have qq := nz q.val hq (A.price_one rn xr _ _ zq zp qp hq hp)
  refine ⟨![r,p.val,q.val],?_,?_⟩
  · intro i
    fin_cases i <;> first | exact xr | exact pp | exact qq
  intro i j h
  have pr := (A.sym p.val r).trans zp
  have qr := (A.sym q.val r).trans zq
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact zp | exact zq | exact pq | exact qp | exact pr | exact qr

end Triple

end
end Length39.Four.Relations
