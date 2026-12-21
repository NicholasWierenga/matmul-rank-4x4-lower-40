module

public import DualTwentySeven

@[expose] public section

/-! Any prepared column can be extended to a two-plane with
the no-zero-divisor property. For each possible support choose
one witness matrix and avoid its kernel. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}
variable {θ : V K}


def pairSource (a : Square K I) (η θ : V K) : V K × V K →ₗ[K] (I → K) :=
  (words a η).coprod (words a θ)

abbrev pairRows (η θ : V K) := coordinateHyperplane η ⊓ coordinateHyperplane θ

abbrev pairTarget (a : Square K I) (η θ : V K) :=
  a.toCoefficients.betaInto (pairRows η θ)

def Admissible (a : Square K I) (η θ : V K) : Prop :=
  θ ∉ Submodule.span K {η} ∧
  ∀ G : Set I, (∃ B : M4 K, B ≠ 0 ∧ B *ᵥ η = 0 ∧
      ∀ i ∉ G, a.toCoefficients.beta B i = 0) →
    ∃ B : M4 K, B *ᵥ θ ≠ 0 ∧ B *ᵥ η = 0 ∧ ∀ i ∉ G, a.toCoefficients.beta B i = 0

theorem choose_second [Infinite K] (a : Square K I) (hn : η ≠ 0) :
    ∃ θ, Admissible a η θ := by
  classical
  let T := {G : Set I | ∃ B : M4 K, B ≠ 0 ∧ B *ᵥ η = 0 ∧
    ∀ i ∉ G, a.toCoefficients.beta B i = 0}
  have ex (G : T) : ∃ B : M4 K, B ≠ 0 ∧ B *ᵥ η = 0 ∧
      ∀ i ∉ G.val, a.toCoefficients.beta B i = 0 := G.property
  choose B nz zero supp using ex
  let P := Submodule.span K {η}
  let U : Option T → Submodule K (V K) := fun o => o.elim P (fun G => (B G).mulVecLin.ker)
  have proper (o) : U o ≠ ⊤ := by
    cases o with
    | none =>
      intro h
      change P = ⊤ at h
      have d : finrank K P = 1 := finrank_span_singleton hn
      rw [h,finrank_top,show finrank K (V K) = 4 by simp [V]] at d
      contradiction
    | some G =>
      intro e
      apply nz G
      ext i j
      have h : B G *ᵥ Pi.single j 1 = 0 :=
        (show Pi.single j 1 ∈ U (some G) by rw [e];trivial)
      simpa using congrFun h i
  obtain ⟨θ,avoid⟩ := Submodule.exists_forall_notMem_of_forall_ne_top U proper
  exact ⟨θ,avoid none,fun G h => ⟨B ⟨G,h⟩,avoid (some ⟨G,h⟩),zero ⟨G,h⟩,supp ⟨G,h⟩⟩⟩

theorem Admissible.nz (ok : Admissible a η θ) (prep : Prepared a η) :
    ∀ m ∈ (pairSource a η θ).range, ∀ x ∈ pairTarget a η θ, m*x = 0 → m = 0 ∨ x = 0 := by
  rintro _ ⟨⟨u,v⟩,rfl⟩ _ ⟨B,hB,rfl⟩ prod
  by_cases bn : B = 0
  · exact Or.inr (by rw [bn,map_zero])
  let G := {i | a.toCoefficients.beta B i ≠ 0}
  have rows : B ∈ matricesInto (S:=Fin 4) (coordinateHyperplane η) := by
    apply (mem_matricesInto _ _).mpr
    exact fun _ hy => ((mem_matricesInto _ _).mp hB hy).1
  obtain ⟨C,cn,ce,supp⟩ := ok.2 G ⟨B,bn,High39.Last.base_zero rows,fun i h => not_not.mp h⟩
  have other : (words a η u + words a θ v) * a.toCoefficients.beta C = 0 := by
    funext i
    rw [Pi.mul_apply,Pi.zero_apply]
    by_cases h : i ∈ G
    · have z : (words a η u + words a θ v) i = 0 := (mul_eq_zero.mp (congrFun prod i)).resolve_right h
      rw [z,zero_mul]
    rw [supp i h,mul_zero]
  have eq := congrArg (gammaOut a) other
  change gammaOut a ((a.toCoefficients.alpha (vecMulVec η u) +
    a.toCoefficients.alpha (vecMulVec θ v)) * a.toCoefficients.beta C) = gammaOut a 0 at eq
  rw [add_mul,map_add,gammaOut_mul,gammaOut_mul,mul_vecMulVec,mul_vecMulVec,
    ce,zero_vecMulVec,zero_add,map_zero] at eq
  have vz := ((outerProduct_eq_zero_iff _ _).mp eq).resolve_left cn
  subst v
  change (words a η u + words a θ 0) * a.toCoefficients.beta B = 0 at prod
  change words a η u + words a θ 0 = 0 ∨ _
  rw [map_zero,add_zero] at prod ⊢
  exact prep.hnz _ (words_mem _ _ u) _ ⟨B,rows,rfl⟩ prod

end
end Length39
