module

public import UnitSlice

@[expose] public section

/-! Diagonal tests which kill the common row contribute three
further dimensions. A nonzero overlap would give a rank-one
evaluation on a row of rank at least three. -/
namespace High39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}

theorem normal_kernel (v : V K) : (normalizedRead a η v).ker = (response a η v).ker := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.mem_ker]
  exact ⟨fun e => congrArg Subtype.val e,fun e => Subtype.ext e⟩

theorem diagonal_disjoint (d : finrank K (planeValues a η) ≤ 5)
    (v : V K) (hv : finrank K (response a η v).ker ≤ 1)
    (s : V K) (h : diagonal K s ∈ (probes a η).range) : s = 0 := by
  obtain ⟨R,hR⟩ := h
  have eq (u x : V K) : R (normalizedRead a η u x) = (s ⬝ᵥ x) • u :=
    DFunLike.congr_fun (DFunLike.congr_fun hR u) x
  by_contra sn
  obtain ⟨x,hx⟩ := exists_dotProduct_eq_one _ sn
  have onto : Function.Surjective R := by
    intro u
    exact ⟨_,(eq u x).trans (by rw [dotProduct_comm,hx,one_smul])⟩
  have rd := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=planeValues a η) (V₂:=V K) R
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V]] at rd
  let H := coordinateHyperplane s
  let T := (normalizedRead a η v).domRestrict H
  have sub : T.range ≤ R.ker := by
    rintro _ ⟨y,rfl⟩
    change R (normalizedRead a η v y.val) = 0
    rw [eq,show s ⬝ᵥ y.val = 0 from y.property,zero_smul]
  have ker : T.ker.map H.subtype ≤ (response a η v).ker := by
    rw [← normal_kernel]
    rintro _ ⟨y,hy,rfl⟩
    exact hy
  have hi := (Submodule.finrank_mono ker).trans hv
  rw [Submodule.finrank_map_subtype_eq] at hi
  have lo := Submodule.finrank_mono sub
  have dim := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=H) (V₂:=planeValues a η) T
  have hH : finrank K H + 1 = 4 := hyper_dim _ sn
  omega

omit [Fintype I] in
theorem diagonal_inj : Function.Injective (diagonal K) := by
  intro x y h
  have e := (map_sub (diagonal K) x y).trans (sub_eq_zero.mpr h)
  apply sub_eq_zero.mp
  by_contra ne
  obtain ⟨s,hs⟩ := exists_dotProduct_eq_one _ ne
  obtain ⟨v,vn⟩ := exists_ne (0 : V K)
  have z : ((x-y) ⬝ᵥ s) • v = 0 := DFunLike.congr_fun (DFunLike.congr_fun e v) s
  rw [dotProduct_comm,hs,one_smul] at z
  exact vn z

variable {b : V K}
theorem four_bound (prep : Prepared a η) (hr : Fintype.card I = 38)
    (bn : b ≠ 0) (kill : Entire a η b)
    (v : V K) (hv : finrank K (response a η v).ker ≤ 1) :
    finrank K (planeValues a η) ≤ 4 := by
  obtain ⟨B,hB,hb⟩ := prep.h1
  obtain ⟨p,hp⟩ := hyperplaneInput_surjective η prep.hη ⟨B,hB⟩
  have one : words a η p = 1 := (congrArg a.toCoefficients.alpha
    (congrArg Subtype.val hp)).trans hb
  have bound := five_bound prep.hη hr one bn kill
  let U := (probes a η).range
  let W := (coordinateHyperplane b).map (diagonal K)
  have eq : U ⊓ W = (⊥ : Submodule K (Double K)) := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,⟨s,_,rfl⟩⟩
    rw [diagonal_disjoint bound v hv s h,map_zero]
    exact Submodule.zero_mem _
  have sub : U ⊔ W ≤ inactive a η p b := by
    apply sup_le (silent_probes kill p)
    rintro _ ⟨s,hs,rfl⟩
    refine ⟨diagonal_mem prep.hη s,?_⟩
    change (s ⬝ᵥ b) • p = 0
    rw [dotProduct_comm,show b ⬝ᵥ s = 0 from hs,zero_smul]
  have high := (Submodule.finrank_mono sub).trans (inactive_upper prep.hη hr one bn)
  have dw : finrank K W = 3 := by
    rw [show W = (coordinateHyperplane b).map (diagonal K) from rfl,
      ← (Submodule.equivMapOfInjective _ diagonal_inj _).finrank_eq]
    exact Nat.add_right_cancel (show finrank K (coordinateHyperplane b) + 1 = 3+1 from hyper_dim b bn)
  have du : finrank K U = 4 * finrank K (planeValues a η) := probe_size
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K) U W
  rw [eq,finrank_bot,dw,du] at h
  omega

end
end High39
