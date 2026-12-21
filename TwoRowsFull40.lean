module

public import NoJumpThree40
public import ReverseColumns40

@[expose] public section

/-! A four-space of full maps has a generic projected image of dimension at least four. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39 High39.Last
noncomputable section
variable {K : Type*} [Field K]
variable {I : Type*} [Fintype I] {a : Square K I} {η f : V K}
variable {J : Chart K} {Q : Test K} {c : I → Kˣ}

variable {S : Set (V K)} {p q : V K}
open Length39.Section Length39.Three DefectRatio

theorem not_same_line [IsAlgClosed K] (pr : Prepared a η)
    (full : finrank K (fullZ a η) = 3) (pn : p ≠ 0) (out : q ∉ Submodule.span K {p})
    (L : Submodule K (V K)) (one : finrank K L = 1)
    (left : (evalAt (fullMaps a η) p).range ≤ L)
    (right : (evalAt (fullMaps a η) q).range ≤ L) : False := by
  let O := coordinateOrthogonal L
  let W := Submodule.span K {p} ⊔ Submodule.span K {q}
  let B : W →ₗ[K] fullZ a η →ₗ[K] M4 K :=
    { toFun w := ((block a η).flip w.val).domRestrict _
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro z
        exact map_add (block a η z.val) u.val v.val
      map_smul' := by
        intro c u
        apply LinearMap.ext
        intro z
        exact map_smul (block a η z.val) c u.val }
  let R := ⨆ w : W, (B w).range
  have cap : finrank K R ≤ 3 := by
    have into : R ≤ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
      apply iSup_le
      rintro w _ ⟨z,rfl⟩
      exact realize_mem _ _ z w.val
    have van (x : V K) (hx : x ∈ O) : R ≤ (vecMulBilin K K x).ker := by
      apply iSup_le
      rintro w _ ⟨z,rfl⟩
      apply LinearMap.mem_ker.mpr
      apply blocked_matrix
      intro y
      apply hx
      obtain ⟨u,hu,v,hv,e⟩ := Submodule.mem_sup.mp w.property
      obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hu
      obtain ⟨d,rfl⟩ := Submodule.mem_span_singleton.mp hv
      change High39.Last.column a η z.val y w.val ∈ L
      rw [← e,map_add,map_smul,map_smul]
      let F : fullMaps a η := ⟨_,full_in z.property y⟩
      exact L.add_mem (L.smul_mem _ (left ⟨F,rfl⟩)) (L.smul_mem _ (right ⟨F,rfl⟩))
    have bound := image_bound pr.hη R.subtype R.subtype_injective (fun z => into z.property) O
      (fun z x hx => van x hx z.property)
    unfold O at bound
    rwa [finrank_coordinateOrthogonal,one,Fintype.card_fin] at bound
  let T : W →ₗ[K] fullZ a η →ₗ[K] R :=
    { toFun w := (B w).codRestrict _ (fun z => (le_iSup (fun w => (B w).range) w) ⟨z,rfl⟩)
      map_add' := by
        intro u v
        apply LinearMap.ext
        intro z
        exact Subtype.ext (DFunLike.congr_fun (map_add B u v) z)
      map_smul' := by
        intro t u
        apply LinearMap.ext
        intro z
        exact Subtype.ext (DFunLike.congr_fun (map_smul B t u) z) }
  let _ : Nontrivial (fullZ a η) := Module.nontrivial_of_finrank_pos (by rw [full];decide)
  obtain ⟨u,un,z,zn,zero⟩ := some_singular T
    (by unfold W; rw [Submodule.finrank_sup_span_singleton out,finrank_span_singleton pn])
    (cap.trans_eq full.symm)
  have wz := beta_realize a η z u.val
  rw [show realize a η z u.val = 0 from congrArg Subtype.val zero,map_zero] at wz
  have wn : words a η u.val ≠ 0 := fun h =>
    un (Subtype.ext (words_injective _ _ pr.hη (h.trans (map_zero _).symm)))
  have mem := conductor_le_of_one_mem _ _ pr.h1 z.property
  exact zn (Subtype.ext ((pr.hnz _ (words_mem _ _ _) _ mem wz.symm).resolve_left wn))

end
end Length39.Four
