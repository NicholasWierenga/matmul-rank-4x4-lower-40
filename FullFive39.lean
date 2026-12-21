module

public import Reduction39

@[expose] public section

/-! A live row rules out six independent full physical maps
even with the length-39 dual budget of twenty-seven. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


theorem dual27 (hη : η ≠ 0) (hr : Fintype.card I = 39) :
    finrank K (dualTest a η).range ≤ 27 := by
  have sub : B0 a η ≤ (dualTest a η).ker := by
    rintro _ ⟨B,hB,rfl⟩
    apply LinearMap.mem_ker.mpr
    apply LinearMap.ext
    intro v
    apply LinearMap.ext
    intro x
    have h : η ⬝ᵥ (x ᵥ* B) = 0 := (mem_matricesInto _ _).mp hB ⟨x,rfl⟩
    rw [from_beta,dotProduct_mulVec,dotProduct_comm,h,zero_smul]
    rfl
  have le := Submodule.finrank_mono sub
  rw [B0,a.finrank_betaInto,Fintype.card_fin] at le
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=I → K) (V₂:=Double K) (dualTest a η)
  rw [Module.finrank_fintype_fun_eq_card,hr] at d
  have h := hyper_dim η hη
  omega


theorem inactive23 (hη : η ≠ 0) (hr : Fintype.card I = 39)
    (one : words a η r = 1) {b : V K} (bn : b ≠ 0) :
    finrank K (inactive a η r b) ≤ 23 := by
  let W := (dualTest a η).range
  let T := (readAt r b).domRestrict W
  obtain ⟨g,hg⟩ := exists_dotProduct_eq_one _ bn
  obtain ⟨y,hy⟩ := diagonal_mem (a:=a) hη g
  have onto : Function.Surjective T := by
    intro v
    refine ⟨⟨_,⟨words a η v * y,rfl⟩⟩,?_⟩
    have e : dualTest a η (words a η v * y) r = dualTest a η y v := by
      change rowLinearEquiv (gammaOut a (words a η r * (words a η v * y))) =
        rowLinearEquiv (gammaOut a (words a η v * y))
      rw [one,one_mul]
    change dualTest a η (words a η v * y) r b = _
    rw [e,hy]
    exact (congrArg (fun t : K => t • v) hg).trans (one_smul K v)
  have eq : T.ker.map W.subtype = inactive a η r b := by
    ext Q
    constructor
    · rintro ⟨q,hq,rfl⟩
      exact ⟨q.property,hq⟩
    · rintro ⟨h,k⟩
      exact ⟨⟨Q,h⟩,k,rfl⟩
  let _ : AddCommGroup W := Submodule.addCommGroup (R:=K) (M:=Double K) W
  have d := LinearMap.finrank_range_add_finrank_ker (K:=K) (V:=W) (V₂:=V K) T
  rw [LinearMap.range_eq_top.mpr onto,finrank_top,show finrank K (V K) = 4 by simp [V],
    ← Submodule.finrank_map_subtype_eq W T.ker,eq] at d
  have h : finrank K W ≤ 27 := dual27 hη hr
  omega


theorem diag_clear (d : finrank K (planeValues a η) ≤ 6)
    (v : V K) (hv : finrank K (response a η v).ker ≤ 0)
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


theorem full_five (prep : Prepared a η) (hr : Fintype.card I = 39) :
    finrank K (planeValues a η) ≤ 5 := by
  by_contra! big
  let _ : AddCommGroup (Double K) := LinearMap.addCommGroup
  obtain ⟨r,one⟩ := unit_row prep
  let Q := (probes a η).range
  let L := (diagonal K).range
  have cap := (Submodule.finrank_mono (combined_sub (a:=a) prep.hη)).trans (dual27 prep.hη hr)
  change finrank K ↥(Q ⊔ L : Submodule K (Double K)) ≤ 27 at cap
  have dq : finrank K Q = 4 * finrank K (planeValues a η) := probe_size
  have dl : finrank K L = 4 := by
    unfold L
    rw [LinearMap.finrank_range_of_inj diagonal_inj];simp [V]
  have le := Submodule.finrank_mono (show Q ≤ Q ⊔ L from le_sup_left)
  have low : finrank K (planeValues a η) ≤ 6 := by omega
  have reg : (response a η r).ker = ⊥ := by
    by_contra ne
    obtain ⟨b,hb,bn⟩ := (Submodule.ne_bot_iff _).mp ne
    have sub : Q ≤ inactive a η r b := by
      apply le_inf probes_sub
      rintro _ ⟨T,rfl⟩
      change T (normalizedRead a η r b) = 0
      rw [show normalizedRead a η r b = 0 from Subtype.ext (LinearMap.mem_ker.mp hb),map_zero]
    have lim := (Submodule.finrank_mono sub).trans (inactive23 prep.hη hr one bn)
    omega
  have dis : Q ⊓ L = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨h,⟨s,rfl⟩⟩
    rw [diag_clear low r (by rw [reg,finrank_bot]) s h,map_zero]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (K:=K) (V:=Double K) Q L
  rw [dis,finrank_bot] at h
  omega

end
end Length39
