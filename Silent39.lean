module

public import ExactSeven39

@[expose] public section

/-! Products of projected first-conductor words with zero
projected matrices lie in the four-dimensional space of tests
killed by the chart. No nonzero full multiplier kills such a test. -/
namespace Length39
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {n : ℕ}


def silent (a : Square K I) (J : Chart K) : Submodule K (I → K) :=
  (mulLeftLinearMap (Fin 4) K J).ker.map a.toCoefficients.gamma

theorem silent_four (right : J * R = 1) : finrank K (silent a J) ≤ 4 := by
  let g := mulLeftLinearMap (Fin 4) K J
  have sur : Function.Surjective g := by
    intro C
    refine ⟨R*C,?_⟩
    change J * (R*C) = C
    rw [← Matrix.mul_assoc,right,Matrix.one_mul]
  have h := g.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr sur,finrank_top,
    show finrank K (Matrix (Fin 4) (Fin 4) K) = 16 by simp [Module.finrank_matrix],
    show finrank K (Matrix (Fin 3) (Fin 4) K) = 12 by simp [Module.finrank_matrix]] at h
  exact (Submodule.finrank_map_le a.toCoefficients.gamma g.ker).trans (by omega)

theorem silent_regular (fr : Frame a η J R) :
    ∀ m ∈ Rank344.M a η, ∀ y ∈ silent a J, m*y = 0 → m = 0 ∨ y = 0 := by
  rintro _ ⟨A,hA,rfl⟩ _ ⟨C,hC,rfl⟩ zero
  obtain ⟨u,hu⟩ := hyperplaneInput_surjective η fr.hη ⟨A,hA⟩
  rw [← show (hyperplaneInput η u).val = A from congrArg Subtype.val hu] at zero ⊢
  change words a η u * a.toCoefficients.gamma C = 0 at zero
  by_cases un : u = 0
  · left
    change words a η u = 0
    rw [un,map_zero]
  right
  let G := {i | a.toCoefficients.gamma C i ≠ 0}
  have sub : evaluated a η G ≤ coordinateHyperplane u := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,hi,rfl⟩
    have z : words a η u i * a.toCoefficients.gamma C i = 0 := congrFun zero i
    exact (words_apply a η u i).symm.trans ((mul_eq_zero.mp z).resolve_right hi)
  have proper : groupCore a G ≠ ⊤ := by
    intro top
    have all := (core_le a η fr.hη G).trans sub
    rw [top,top_le_iff] at all
    have d := hyper_dim _ un
    rw [all,finrank_top,finrank_fintype_fun_eq_card,Fintype.card_fin] at d
    contradiction
  have eq : C = 0 := by
    ext i j
    let x : V K := Pi.single j 1
    have mem : C *ᵥ x ∈ groupCore a G := by
      intro v
      rw [← Matrix.mul_vecMulVec]
      apply a.mul_mem_span_of_gamma_supported
      intro i hi
      exact by_contra hi
    let p : groupCore a G := ⟨_,mem⟩
    have he : J.mulVecLin.domRestrict (groupCore a G) p =
        J.mulVecLin.domRestrict (groupCore a G) 0 := by
      rw [map_zero]
      change J *ᵥ (C *ᵥ x) = 0
      rw [mulVec_mulVec,show J*C = 0 from hC,zero_mulVec]
    have hv : C *ᵥ x = 0 := congrArg Subtype.val (fr.hs G proper he)
    simpa [x] using congrFun hv i
  rw [eq,map_zero]

theorem silent_product (zero : ∀ d : D3 a η J, raw a η J d = 0) :
    M3 a η J * D3 a η J ≤ silent a J := by
  apply Submodule.mul_le.mpr
  rintro _ ⟨u,rfl⟩ d hd
  let x : D3 a η J := ⟨d,hd⟩
  exact ⟨first a η J x u,DFunLike.congr_fun (zero x) u,gamma_first a η J x u⟩

end
end Length39
