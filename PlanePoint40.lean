module

public import PlaneRank40

@[expose] public section

/-! A two-dimensional plane column space forces a two-dimensional
pointwise image of the alternating label operators. -/
namespace Length39.Small.Plane
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 High39
open High39.Last
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f v : V K}
variable {J : Chart K} {R : Test K} {C : Submodule K (M4 K)}
variable {D E : ColMap K}

abbrev joined (D : ColMap K) : (P3 K × P3 K) →ₗ[K] V K × V K := D.prodMap D

abbrev onPlane (a : Square K I) (η : V K) (J : Chart K) (p : P3 K × P3 K) :=
  planeColumns a η (p.1 ᵥ* J) (p.2 ᵥ* J)

theorem column_pair {hf : J *ᵥ f = 0}
    (d : D ∈ SixLimit.columns a η J hf) (p : P3 K × P3 K) :
    joined D p ∈ onPlane a η J p := by
  let T : ColMap K →ₗ[K] V K × V K :=
    { toFun := fun L => (L p.1,L p.2)
      map_add' := by intros;rfl
      map_smul' := by intros;rfl }
  suffices sub : SixLimit.columns a η J hf ≤ (onPlane a η J p).comap T from sub d
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨z,hz,h,rfl⟩
  refine Submodule.subset_span ⟨z,?_,?_,h,rfl⟩
  · exact (atZ_iff _ _ _ _).mp hz _ (SixLimit.chartRows J hf p.1).property
  · exact (atZ_iff _ _ _ _).mp hz _ (SixLimit.chartRows J hf p.2).property

theorem pair_eq {hf : J *ᵥ f = 0}
    (d : D ∈ SixLimit.columns a η J hf) (e : E ∈ SixLimit.columns a η J hf)
    {p : P3 K × P3 K} (inj : Function.Injective (pair (joined D) (joined E) p))
    (dim : finrank K (onPlane a η J p) ≤ 2) :
    (pair (joined D) (joined E) p).range = onPlane a η J p := by
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨w,rfl⟩
    rw [pair_val]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (column_pair d p))
      (Submodule.smul_mem _ _ (column_pair e p))
  rw [LinearMap.finrank_range_of_inj inj,finrank_prod,finrank_self]
  exact dim

theorem kill_eta {X : M4 K} (hx : X ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η)) :
    X *ᵥ η = 0 := by
  funext i
  have h : η ⬝ᵥ (Pi.single i 1 ᵥ* X) = 0 :=
    (mem_matricesInto _ _).mp hx ⟨Pi.single i 1,rfl⟩
  rwa [dotProduct_comm,← dotProduct_mulVec,single_dotProduct,one_mul] at h

theorem interpolate {u v : P3 K} (inj : Function.Injective (pair (joined D) (joined E) (u,v)))
    {X Y : M4 K} (hx : X *ᵥ η = 0) (hy : Y *ᵥ η = 0)
    (hit : ∀ t, (X *ᵥ t,Y *ᵥ t) ∈ (pair (joined D) (joined E) (u,v)).range) :
    ∃ h : Coeff η, paint η D E u h = X ∧ paint η D E v h = Y := by
  choose c hc using fun i : Fin 4 => (show ∃ w : K × K,
    pair (joined D) (joined E) (u,v) w =
      (X *ᵥ Pi.single i 1, Y *ᵥ Pi.single i 1) from hit (Pi.single i 1))
  let s : V K := fun i => (c i).1
  let r : V K := fun i => (c i).2
  have ex : vecMulVec (D u) s + vecMulVec (E u) r = X := by
    ext i j
    have h := congrFun (congrArg Prod.fst (hc j)) i
    change (s j • D u + r j • E u) i = _ at h
    simpa [vecMulVec_apply,mul_comm] using h
  have ey : vecMulVec (D v) s + vecMulVec (E v) r = Y := by
    ext i j
    have h := congrFun (congrArg Prod.snd (hc j)) i
    change (s j • D v + r j • E v) i = _ at h
    simpa [vecMulVec_apply,mul_comm] using h

  rw [← ex,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
    op_smul_eq_smul] at hx
  rw [← ey,add_mulVec,vecMulVec_mulVec,vecMulVec_mulVec,op_smul_eq_smul,
    op_smul_eq_smul] at hy
  have zero : (s ⬝ᵥ η,r ⬝ᵥ η) = (0 : K × K) := by
    apply inj
    rw [map_zero]
    exact Prod.ext hx hy
  have hs : η ⬝ᵥ s = 0 := (dotProduct_comm _ _).trans (congrArg Prod.fst zero)
  have hr : η ⬝ᵥ r = 0 := (dotProduct_comm _ _).trans (congrArg Prod.snd zero)
  exact ⟨(⟨s,hs⟩,⟨r,hr⟩),ex,ey⟩

theorem pair_lift {u v : P3 K} (unit : ∀ i, word a η J u i ≠ 0)
    (z : Pairs a η J u v) (t : V K) :
    (betaRead a η z.val.1 *ᵥ t, betaRead a η z.val.2 *ᵥ t) ∈ onPlane a η J (u,v) := by
  let y : I → K := fun i => z.val.1.val i / word a η J u i
  have xu : word a η J u * y = z.val.1.val := by
    funext i
    exact mul_div_cancel₀ _ (unit i)
  have xv : word a η J v * y = z.val.2.val := by
    funext i
    have h := congrFun (pair_left _ _ _ z) i
    change word a η J v i * z.val.1.val i = word a η J u i * z.val.2.val i at h
    change word a η J v i * (z.val.1.val i / word a η J u i) = z.val.2.val i
    rw [← mul_div_assoc,h,mul_div_assoc,mul_div_cancel₀ _ (unit i)]
  have lift (w : P3 K) (b : B0 a η) (hit : word a η J w * y = b.val) :
      block a η y (w ᵥ* J) = betaRead a η b := by
    change a.toCoefficients.beta.leftInverse (word a η J w * y) = _
    rw [hit,← beta_read a η b,LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr
      a.beta_injective)]
  refine Submodule.subset_span ⟨y,?_,?_,t,?_⟩
  · change word a η J u * y ∈ _
    rw [xu];exact z.val.1.property
  · change word a η J v * y ∈ _
    rw [xv];exact z.val.2.property
  change _ = (block a η y (u ᵥ* J) *ᵥ t,block a η y (v ᵥ* J) *ᵥ t)
  rw [lift u _ xu,lift v _ xv]

theorem pairs_four (G : Low a η J R f) (u v : P3 K) :
    4 ≤ finrank K (Pairs a η J u v) := by
  have inc : M2 a η J u v * B0 a η ≤ M3 a η J * B0 a η :=
    mul_le_mul_left (plane_sub a η J u v) _
  have small := (Submodule.finrank_mono inc).trans G.small
  have dim := pair_size (B0 a η) (word a η J u) (word a η J v)
  have hb : finrank K (B0 a η) = 12 := by
    rw [B0,a.finrank_betaInto,Fintype.card_fin,show finrank K (coordinateHyperplane η) = 3 from
      Nat.add_right_cancel (hyper_dim η G.rd.core.hη)]
  rw [hb] at dim
  unfold M2 at small
  unfold Pairs
  omega

def writePair (a : Square K I) (η : V K) (D E : ColMap K) (u v : P3 K) :
    Coeff η →ₗ[K] (B0 a η × B0 a η) :=
  ((signal a η D E u).codRestrict _ (signal_mem u)).prod
    ((signal a η D E v).codRestrict _ (signal_mem v))

theorem write_lift {u v : P3 K} (unit : ∀ i, word a η J u i ≠ 0)
    (inj : Function.Injective (pair (joined D) (joined E) (u,v)))
    (hit : onPlane a η J (u,v) = (pair (joined D) (joined E) (u,v)).range)
    (z : Pairs a η J u v) :
    ∃ h : Coeff η, writePair a η D E u v h = z.val := by
  obtain ⟨h,hx,hy⟩ := interpolate (η:=η) inj (kill_eta (read_into a η z.val.1))
    (kill_eta (read_into a η z.val.2)) (fun t => hit.le (pair_lift unit z t))
  refine ⟨h,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change a.toCoefficients.beta (paint η D E u h) = _
    rw [hx,beta_read]
  change a.toCoefficients.beta (paint η D E v h) = _
  rw [hy,beta_read]

theorem written_zero {u v : P3 K} {h : Coeff η}
    (mem : writePair a η D E u v h ∈ Pairs a η J u v) :
    h ∈ (values (op a η J D E) (crossProduct u v)).range.dualCoannihilator := by
  let Q := values (op a η J D E) (crossProduct u v)
  have sub : Q.range ≤ (LinearMap.applyₗ (R:=K) (M₂:=K) h).ker := by
    unfold Q
    rw [value_range]
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change op a η J D E i (crossProduct u v) h = 0
    rw [op_cross,sub_eq_zero]
    exact congrFun (pair_left _ _ _ ⟨_,mem⟩).symm i
  exact (Submodule.mem_dualCoannihilator h).mpr fun l hl => sub hl

theorem point_cap (G : Low a η J R f) {u v : P3 K} (unit : ∀ i, word a η J u i ≠ 0)
    (inj : Function.Injective (pair (joined D) (joined E) (u,v)))
    (hit : onPlane a η J (u,v) = (pair (joined D) (joined E) (u,v)).range) :
    finrank K (values (op a η J D E) (crossProduct u v)).range ≤ 2 := by
  let W := (values (op a η J D E) (crossProduct u v)).range
  let L := W.dualCoannihilator
  let F := writePair a η D E u v
  have sub : Pairs a η J u v ≤ L.map F := by
    intro z hz
    obtain ⟨h,hh⟩ := write_lift unit inj hit ⟨z,hz⟩
    change F h = z at hh
    have mem : F h ∈ Pairs a η J u v := by rw [hh];exact hz
    exact ⟨h,written_zero mem,hh⟩
  have lo : 4 ≤ finrank K L := (pairs_four G u v).trans
    ((Submodule.finrank_mono sub).trans (Submodule.finrank_map_le F L))
  have dim : finrank K W + finrank K L = 6 :=
    (Subspace.finrank_add_finrank_dualCoannihilator_eq W).trans (coeff_dim G.rd.core.hη)
  change finrank K W ≤ 2
  omega

end
end Length39.Small.Plane

#print axioms Length39.Small.Plane.point_cap

