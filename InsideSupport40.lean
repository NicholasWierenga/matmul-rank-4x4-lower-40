module

public import NoDual26

@[expose] public section

/-! A second column may be chosen generically inside any three-space containing η. Any killed base word then vanishes on that entire three-space. -/
namespace Length39.Four
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
open High39.Last High39.Growth
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {S : Set (V K)} {f g r s v : V K}


open Length39.DoubleColumn
variable {H : Submodule K (V K)} {θ : V K}

abbrev lastRow (a : Square K I) (H : Submodule K (V K)) :=
  a.toCoefficients.betaInto (coordinateOrthogonal H)

def Selects (a : Square K I) (η θ : V K) (H : Submodule K (V K)) : Prop :=
  ∀ G : Set I, (∃ B : M4 K, ¬(∀ x ∈ H, B *ᵥ x = 0) ∧ B *ᵥ η = 0 ∧
    ∀ i ∉ G, a.toCoefficients.beta B i = 0) →
    ∃ B : M4 K, B *ᵥ θ ≠ 0 ∧ B *ᵥ η = 0 ∧ ∀ i ∉ G, a.toCoefficients.beta B i = 0

theorem select_inside [Infinite K] (a : Square K I) (hn : η ≠ 0) (dim : finrank K H = 3) :
    ∃ θ ∈ H, θ ∉ Submodule.span K {η} ∧ Selects a η θ H := by
  classical
  let T := {G : Set I | ∃ B : M4 K, ¬(∀ x ∈ H, B *ᵥ x = 0) ∧ B *ᵥ η = 0 ∧
    ∀ i ∉ G, a.toCoefficients.beta B i = 0}
  have ex (G : T) : ∃ B : M4 K, ¬(∀ x ∈ H, B *ᵥ x = 0) ∧ B *ᵥ η = 0 ∧
      ∀ i ∉ G.val, a.toCoefficients.beta B i = 0 := G.property
  choose B nz zero supp using ex
  let P := Submodule.span K {η}
  let U : Option T → Submodule K H := fun o =>
    (o.elim P (fun G => (B G).mulVecLin.ker)).comap H.subtype
  have proper (o) : U o ≠ ⊤ := by
    cases o with
    | none =>
      intro h
      have le : H ≤ P := fun z hz => show (⟨z,hz⟩ : H) ∈ U none from by rw [h];trivial
      have d := (Submodule.finrank_mono le).trans_eq (finrank_span_singleton hn)
      rw [dim] at d
      contradiction
    | some G =>
      intro e
      apply nz G
      intro z hz
      exact (show (⟨z,hz⟩ : H) ∈ U (some G) by rw [e];trivial)
  obtain ⟨θ,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  exact ⟨θ.val,θ.property,avoid none,fun G h =>
    ⟨B ⟨G,h⟩,avoid (some ⟨G,h⟩),zero ⟨G,h⟩,supp ⟨G,h⟩⟩⟩

theorem Selects.killed (ok : Selects a η θ H) (prep : Prepared a η)
    (m : I → K) (hm : m ∈ (pairSource a η θ).range) (mn : m ≠ 0)
    (z : I → K) (hz : z ∈ B0 a η) (prod : m*z = 0) : z ∈ lastRow a H := by
  obtain ⟨⟨u,v⟩,rfl⟩ := hm
  obtain ⟨B,hB,rfl⟩ := hz
  refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
  have annihilate : ∀ x ∈ H, B *ᵥ x = 0 := by
    by_contra h
    let G := {i | a.toCoefficients.beta B i ≠ 0}
    obtain ⟨C,cn,ce,supp⟩ := ok G ⟨B,h,base_zero hB,fun i e => not_not.mp e⟩
    have other : (words a η u + words a θ v) * a.toCoefficients.beta C = 0 := by
      funext i
      rw [Pi.mul_apply,Pi.zero_apply]
      by_cases hi : i ∈ G
      · have z : (words a η u + words a θ v) i = 0 :=
          (mul_eq_zero.mp (congrFun prod i)).resolve_right hi
        rw [z,zero_mul]
      rw [supp i hi,mul_zero]
    have eq := congrArg (gammaOut a) other
    change gammaOut a ((a.toCoefficients.alpha (vecMulVec η u) +
      a.toCoefficients.alpha (vecMulVec θ v)) * a.toCoefficients.beta C) = gammaOut a 0 at eq
    rw [add_mul,map_add,gammaOut_mul,gammaOut_mul,mul_vecMulVec,mul_vecMulVec,
      ce,zero_vecMulVec,zero_add,map_zero] at eq
    have vz := ((outerProduct_eq_zero_iff _ _).mp eq).resolve_left cn
    subst v
    change (words a η u + words a θ 0) * a.toCoefficients.beta B = 0 at prod
    change words a η u + words a θ 0 ≠ 0 at mn
    rw [map_zero,add_zero] at prod mn
    have e := (prep.hnz _ (words_mem _ _ u) _ ⟨B,hB,rfl⟩ prod).resolve_left mn
    have bz := a.beta_injective (e.trans (map_zero _).symm)
    exact h (fun x _ => by rw [bz,zero_mulVec])
  rintro _ ⟨y,rfl⟩ x hx
  change x ⬝ᵥ (y ᵥ* B) = 0
  rw [dotProduct_comm,← dotProduct_mulVec,annihilate _ hx,dotProduct_zero]

theorem lastRow_le (a : Square K I) (mem : η ∈ H) : lastRow a H ≤ B0 a η := by
  rintro _ ⟨B,hB,rfl⟩
  refine ⟨B,(mem_matricesInto _ _).mpr ?_,rfl⟩
  intro x hx
  exact (mem_matricesInto _ _).mp hB hx η mem

theorem lastRow_dim (a : Square K I) (d : finrank K H = 3) :
    finrank K (lastRow a H) = 4 := by
  rw [lastRow,a.finrank_betaInto,finrank_coordinateOrthogonal,Fintype.card_fin,d]

end
end Length39.Four
