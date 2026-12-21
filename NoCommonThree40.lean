module

public import FixedGeneric40

@[expose] public section

/-! The full system of three physical maps spans the whole output space. -/
namespace Length39.Four.Relations
open Module Matrix MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last
noncomputable section
variable {K : Type*} [Field K]


open Length39.Four.Chart Length39.Small
variable {I : Type*} [Fintype I]
variable {a : Square K I} {η f : V K} {J : Chart K} {Q : Test K}
variable {H : Type*} [AddCommGroup H] [Module K H] [FiniteDimensional K H]
variable {T : H →ₗ[K] End K (V K)}

open Length39.WideFour
variable {S : Set (V K)} {b : V K} {c : I → Kˣ}

namespace Physical
variable (P : Physical T)
include P

omit [Fintype I] in
theorem not_small [IsAlgClosed K] (bn : b ≠ 0) (ann : ∀ h v, b ⬝ᵥ T h v = 0)
    (i : H) (ni : i ≠ 0) : 2 ≤ finrank K (T i).range := by
  by_contra! low
  let X := (T i).ker
  let Y := coordinateHyperplane b
  have dx : 3 ≤ finrank K X := by
    have e := (T i).finrank_range_add_finrank_ker
    rw [show finrank K (V K) = 4 by simp [V]] at e
    unfold X
    omega
  let _ : Nontrivial X := Module.nontrivial_of_finrank_pos ((by decide : 0 < 3).trans_le dx)
  let F : H →ₗ[K] X →ₗ[K] Y :=
    { toFun h := ((T h).domRestrict X).codRestrict Y (fun v => ann h v.val)
      map_add' := by
        intro h k
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_add T h k) v.val)
      map_smul' := by
        intro c h
        apply LinearMap.ext
        intro v
        exact Subtype.ext (DFunLike.congr_fun (map_smul T c h) v.val) }
  obtain ⟨D,hD⟩ := Submodule.exists_isCompl (Submodule.span K {i})
  have dk := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span K {i}) D
  rw [hD.sup_eq_top,hD.inf_eq_bot,finrank_top,finrank_bot,finrank_span_singleton ni,P.dim] at dk
  obtain ⟨j,jn,x,xn,z⟩ := some_singular (K:=K) (X:=X) (Y:=Y) (H:=D)
    (F.domRestrict D) (by omega) ((show finrank K Y = 3 from Nat.add_right_cancel (hyper_dim _ bn)).le.trans dx)
  have mem : j.val ∈ (T.flip x.val).ker := by
    change T j.val x.val = 0
    exact congrArg Subtype.val (show (F j.val) x = 0 from z)
  have nz : x.val ≠ 0 := fun e => xn (Subtype.ext e)
  have eq := P.kernel ni nz (show T i x.val = 0 from x.property)
  have zero : j.val ∈ (Submodule.span K {i} ⊓ D : Submodule K H) := ⟨eq.le mem,j.property⟩
  exact jn (Subtype.ext (hD.inf_eq_bot.le zero))


theorem no_common [CharZero K] [IsAlgClosed K] [Uncountable K]
    (A : Data a η S 4) (rect : RectBound K 3 33) (sub : T.range ≤ fullMaps a η)
    (bn : b ≠ 0) (ann : ∀ h v, b ⬝ᵥ T h v = 0) : False := by
  have rank := P.not_small bn ann
  apply Fixed.no_fixed_at A rect bn S A.win.line A.win.live
  intro f hf
  have fn := (A.win.center f hf).1
  refine ⟨fn,?_⟩
  by_contra bad
  let L := Fixed.diff a η b
  have bot : fibre L f = ⊥ := by
    apply eq_bot_iff.mpr
    intro z hz
    change z = 0
    by_contra nn
    exact bad ⟨z,nn,fun v fv => (Submodule.Quotient.mk_eq_zero _).mp (hz v fv)⟩
  obtain ⟨v,hv⟩ := exists_dotProduct_eq_one _ fn
  let U := {g : V K | finrank K (wedge L v g).ker ≤ 0}
  let X := (S ∩ U) ∩ {g | g ∉ coordinateHyperplane v}
  have op : OpenLine K X := (A.win.line.inter (kernel_open _ _)).inter (outside_open _)
  have live : f ∈ X := by
    refine ⟨⟨hf,?_⟩,fun e => zero_ne_one ((show v ⬝ᵥ f = 0 from e).symm.trans hv)⟩
    change finrank K (wedge L v f).ker ≤ 0
    rw [wedge_ker _ _ _ (by rw [dotProduct_comm,hv]; exact one_ne_zero),bot,finrank_bot]
  obtain ⟨g,⟨⟨hg,gu⟩,gv⟩,gen⟩ := typical_live T X op ⟨f,live⟩
  obtain ⟨gn,c,J,Q,_,rd,_⟩ := A.win.center g hg
  have small := P.three_sym gen rank J.vecMulLinear (rows_inj J Q rd.core.hR)
    (chart_image g gn J Q rd.core.hR rd.hf)
  obtain ⟨y,yn,w⟩ := fixed_word gn rd A.size (A.win.dim _ hg)
    (chart_balances gn rd sub) small bn (fun h u => ann h _)
  have h : fibre L g = ⊥ := by
    change finrank K (wedge L v g).ker ≤ 0 at gu
    rw [wedge_ker L v g (fun e => gv ((dotProduct_comm _ _).trans e))] at gu
    exact Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero gu)
  exact yn (h.le (show y ∈ fibre L g from
    fun t gt => (Submodule.Quotient.mk_eq_zero _).mpr (w t gt)))

end Physical

end
end Length39.Four.Relations
