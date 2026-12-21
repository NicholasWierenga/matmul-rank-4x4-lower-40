module

public import ExtraDirection

@[expose] public section

/-! On every regular chart the matrices from the projected
conductor are readings of the full response. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Planes
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {b : V K}

variable {z : I → K} [IsAlgClosed K]

theorem extra_functional (prep : Prepared a η) (hr : Fintype.card I = 38)
    (d : finrank K (planeValues a η) = 4) (h : Spot a η f r b)
    (fn : f ≠ 0) (wide : RegularAt a η f) (hz : z ∈ atZ a η f) (p : V K) :
    ∃ φ : Dual K (planeValues a η), ∀ v, f ⬝ᵥ v = 0 → ∀ x,
      φ (normalizedRead a η v x) = (x ᵥ* block a η z v) ⬝ᵥ p := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  obtain ⟨g,gn,mem⟩ := extra_inside prep hr d h (wide _ h.rn h.incident) hz p
  obtain ⟨_,⟨L,rfl⟩,_,⟨s,rfl⟩,e⟩ := Submodule.mem_sup.mp mem
  have fit (v : V K) (hv : f ⬝ᵥ v = 0) (x : V K) :
      L (normalizedRead a η v x) + (s ⬝ᵥ x) • v = ((x ᵥ* block a η z v) ⬝ᵥ p) • g :=
    (DFunLike.congr_fun (DFunLike.congr_fun e v) x).trans (extra_read hz p g v x hv)
  have cap (v : V K) (hv : v ∈ coordinateHyperplane f) (vn : v ≠ 0) :
      finrank K (normalizedRead a η v).ker ≤ 1 := by
    rw [normal_kernel]
    exact wide v vn hv
  have zero := no_diagonal (K:=K) (Y:=planeValues a η) d (normalizedRead a η)
    (coordinateHyperplane f) (Nat.add_right_cancel (hyper_dim _ fn)) cap L g gn s
    (fun v hv x => Submodule.mem_span_singleton.mpr ⟨_,(fit v hv x).symm⟩)
  obtain ⟨q,hq⟩ := exists_dotProduct_eq_one _ gn
  refine ⟨(dotProductBilin K K q).comp L,?_⟩
  intro v hv x
  have eq := fit v hv x
  rw [zero,zero_dotProduct,zero_smul,add_zero] at eq
  change q ⬝ᵥ L (normalizedRead a η v x) = _
  rw [eq,dotProduct_smul,hq,smul_eq_mul,mul_one]

theorem transfer (G : Window a η S 7) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) (hf : f ∈ S) (wide : RegularAt a η f)
    (hz : z ∈ atZ a η f) :
    ∃ T : Table a η, ∀ v, f ⬝ᵥ v = 0 → a.toCoefficients.beta (fromTable a η v T) = words a η v * z := by
  obtain ⟨r,b,h⟩ := spot G hr hf
  choose φ hφ using fun i : Fin 4 =>
    extra_functional G.prep hr (value_four G hr many) h (G.center _ hf).1 wide hz (Pi.single i 1)
  let L : planeValues a η →ₗ[K] V K := LinearMap.pi φ
  let F := coordinateHyperplane η
  let T : Table a η := F.subtype.leftInverse.comp L
  refine ⟨T,?_⟩
  intro v hv
  rw [← block_beta _ _ hz hv]
  apply congrArg a.toCoefficients.beta
  apply rowLinearEquiv.injective
  apply LinearMap.ext
  intro x
  rw [rowLinearEquiv_apply,rowLinearEquiv_apply,vecMulLinear_apply,vecMulLinear_apply,table_row]
  let y : F := ⟨_,(mem_matricesInto _ _).mp (block_mem _ _ hz hv) ⟨x,rfl⟩⟩
  have e : L (normalizedRead a η v x) = F.subtype y := by
    funext j
    have eq := hφ j v hv x
    rw [dotProduct_single,mul_one] at eq
    exact eq
  unfold T
  rw [LinearMap.comp_apply,e,LinearMap.leftInverse_apply_of_inj F.ker_subtype]
  rfl

end
end High39.Transfer
