module

public import SharedImage

@[expose] public section

/-! All projected evaluations cannot have rank two when the
second conductor has dimension at least five. -/
namespace Five39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable (a : Square K I)

open Rank344
variable (η : V K) (J : Chart K)
variable (R : Test K) (fr : Frame a η J R) (safe : safeAmple (pts a η) J)

include fr safe in
theorem fixed_choice [Infinite K] (hz : 5 ≤ finrank K (Z3 a η J))
    (Y : Submodule K (Output a η J)) (dy : finrank K Y = 2)
    (sub : ∀ u : P3 K, (sight (family a η J) u).range ≤ Y) : False := by
  have reg (z : Z3 a η J) (h : ∀ q ∈ Y, q z = 0) : z = 0 := by
    obtain ⟨u,un⟩ := exists_ne (0 : P3 K)
    have e : family a η J z u = 0 := by
      apply LinearMap.ext
      intro s
      exact h _ (sub u ⟨s,rfl⟩)
    exact (family_nz _ _ _ fr.hη (rows_inj _ _ fr.hR) fr.h1 fr.hnz z u e).resolve_right un
  have df : finrank K (coordinateHyperplane η) = 3 := by
    have h := hyper_dim η fr.hη
    omega
  obtain ⟨N,dn,g,gn,all⟩ := shared_line (X:=↥(Z3 a η J)) (F:=↥(coordinateHyperplane η))
    hz df Y dy reg
  let D := N.map (Z3 a η J).subtype
  have dd : finrank K D = 2 := by unfold D;rw [Submodule.finrank_map_subtype_eq,dn]
  have into : M3 a η J * D ≤ B0 a η := by
    apply Submodule.mul_le.mpr
    rintro m hm _ ⟨z,_,rfl⟩
    exact mem_conductor.mp z.property _ hm
  let L := Submodule.span K {g.val}
  have hL : finrank K L = 1 := finrank_span_singleton (show g.val ≠ 0 from
    fun e => gn (Subtype.ext e))
  have prod : M3 a η J * D ≤ (matricesInto (S:=Fin 4) L).map a.toCoefficients.beta := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ _ ⟨z,hz,rfl⟩
    refine ⟨second a η J z u,(mem_matricesInto _ _).mpr ?_,beta_second _ _ _ z u⟩
    rintro _ ⟨s,rfl⟩
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (all _ (sub u ⟨s,rfl⟩) z hz)
    exact Submodule.mem_span_singleton.mpr ⟨c,congrArg Subtype.val hc⟩
  have cap := (Submodule.finrank_mono prod).trans (Submodule.finrank_map_le _ _)
  rw [finrank_matricesInto,hL,Fintype.card_fin] at cap
  have lo := ample_growth _ _ _ R fr safe D dd.ge into
  omega

include fr safe in
theorem shared_plane [Infinite K] (hz : 5 ≤ finrank K (Z3 a η J))
    (Y : Submodule K (Output a η J)) (dy : finrank K Y = 1)
    (L : Submodule K (V K)) (dl : finrank K L = 3)
    (same : ∀ u, u ≠ 0 → Y.comap (sight (family a η J) u) = L) : False := by
  obtain ⟨y,hy,yn⟩ := Y.ne_bot_iff.mp (fun h => by rw [h,finrank_bot] at dy;omega)
  let _ : AddCommGroup (Output a η J) := LinearMap.addCommGroup
  have eq := Submodule.eq_of_le_of_finrank_le (K:=K) (V:=Output a η J)
    ((Submodule.span_singleton_le_iff_mem y Y).mpr hy)
    (by rw [dy,finrank_span_singleton yn])
  let D := y.ker.map (Z3 a η J).subtype
  have dd : 2 ≤ finrank K D := by
    unfold D
    rw [Submodule.finrank_map_subtype_eq]
    have sz := y.finrank_range_add_finrank_ker
    have hi := y.range.finrank_le
    have hf := hyper_dim η fr.hη
    omega
  have into : M3 a η J * D ≤ B0 a η := by
    apply Submodule.mul_le.mpr
    rintro m hm _ ⟨z,_,rfl⟩
    exact mem_conductor.mp z.property _ hm
  have prod : M3 a η J * D ≤ smallCode a η L := by
    apply Submodule.mul_le.mpr
    rintro _ ⟨u,rfl⟩ _ ⟨z,hz,rfl⟩
    refine ⟨family a η J z u,?_,?_⟩
    · change family a η J z u ∈ smallRows η L
      by_cases un : u = 0
      · rw [un,map_zero];exact Submodule.zero_mem _
      rw [smallRows,Submodule.mem_iInf]
      intro s
      have mem : sight (family a η J) u s.val ∈ Y := (same u un).ge s.property
      obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp (eq.ge mem)
      change sight (family a η J) u s.val z = 0
      rw [← hc,LinearMap.smul_apply,LinearMap.mem_ker.mp hz,smul_zero]
    · have ex : (coordinateHyperplane η).subtype.comp (family a η J z u) =
          rowLinearEquiv (second a η J z u) := by rw [rowLinearEquiv_apply];rfl
      change a.toCoefficients.beta (rowLinearEquiv.symm
        ((coordinateHyperplane η).subtype.comp (family a η J z u))) = _
      rw [ex,LinearEquiv.symm_apply_apply]
      exact beta_second a η J z u
  have cap := (Submodule.finrank_map_le (a.betaOnLinearInto (coordinateHyperplane η))
    (smallRows η L)).trans (smallRows_dim η fr.hη L)
  change finrank K (smallCode a η L) ≤ (4-finrank K L)*3 at cap
  have upper := (Submodule.finrank_mono prod).trans cap
  have lower := ample_growth _ _ _ R fr safe D dd into
  omega

end
end Five39
