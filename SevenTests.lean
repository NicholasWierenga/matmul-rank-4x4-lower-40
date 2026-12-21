module

public import TransferTable

@[expose] public section

/-! A varying kernel tests simultaneous lifts of a coordinate
word and a linear reading. Its dimension is at least seven at
every nonzero center, by affine-line specialization. -/
namespace High39.Transfer
open Matrix Module MMRank Projection44 Rank38 Square39 Moving39 Rank344 Five39 High39.Planes
noncomputable section
variable {K I : Type*} [Field K] [Fintype I]
variable {a : Square K I} {η : V K} {J : Chart K} {u : P3 K}
variable {S : Set (V K)} {f g r s : V K}
variable {R : Test K} {b : V K}

abbrev Data (a : Square K I) (η : V K) := (I → K) × Table a η

def discrepancy (a : Square K I) (η : V K) : Data a η →ₗ[K] V K →ₗ[K] (I → K) where
  toFun d := a.toCoefficients.beta.comp ((fromTable a η).flip d.2) -
    (LinearMap.mulRight K d.1).comp (words a η)
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro v
    change a.toCoefficients.beta (fromTable a η v (x.2+y.2)) - words a η v * (x.1+y.1) =
      (a.toCoefficients.beta (fromTable a η v x.2) - words a η v * x.1) +
      (a.toCoefficients.beta (fromTable a η v y.2) - words a η v * y.1)
    rw [map_add,map_add,mul_add]
    abel
  map_smul' := by
    intro c x
    apply LinearMap.ext
    intro v
    change a.toCoefficients.beta (fromTable a η v (c • x.2)) - words a η v * (c • x.1) =
      c • (a.toCoefficients.beta (fromTable a η v x.2) - words a η v * x.1)
    rw [map_smul,map_smul,mul_smul_comm,smul_sub]

def lifted (a : Square K I) (η t : V K) :
    V K →ₗ[K] Data a η →ₗ[K] V K →ₗ[K] (I → K) where
  toFun f :=
    { toFun := fun d => (discrepancy a η d).comp (rowProject t f)
      map_add' := by intro d e;rw [map_add,LinearMap.add_comp]
      map_smul' := by intro c d;rw [map_smul,LinearMap.smul_comp];rfl }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro d
    change (discrepancy a η d).comp (rowProject t (f+g)) =
      (discrepancy a η d).comp (rowProject t f) + (discrepancy a η d).comp (rowProject t g)
    rw [map_add,LinearMap.comp_add]
  map_smul' := by
    intro c f
    apply LinearMap.ext
    intro d
    change (discrepancy a η d).comp (rowProject t (c • f)) =
      c • (discrepancy a η d).comp (rowProject t f)
    rw [map_smul,LinearMap.comp_smul]

variable {t : V K}

theorem passes_iff (tn : t ⬝ᵥ f ≠ 0) (d : Data a η) :
    d ∈ (lifted a η t f).ker ↔ ∀ v, f ⬝ᵥ v = 0 →
      a.toCoefficients.beta (fromTable a η v d.2) = words a η v * d.1 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro e v hv
    obtain ⟨w,rfl⟩ := (row_range t f tn).ge (show v ∈ coordinateHyperplane f from hv)
    exact sub_eq_zero.mp (DFunLike.congr_fun e w)
  intro h
  apply LinearMap.ext
  intro w
  exact sub_eq_zero.mpr (h _ ((row_range t f tn).le ⟨w,rfl⟩))

theorem seven_tests [IsAlgClosed K] (G : Window a η S 7) (hr : Fintype.card I = 38)
    (many : 6 ≤ finrank K (fullZ a η)) (tn : t ⬝ᵥ f ≠ 0) :
    7 ≤ finrank K (lifted a η t f).ker := by
  let _ : AddCommGroup (planeValues a η) := Submodule.addCommGroup (R:=K) (M:=FullOutput a η) _
  let _ : AddCommGroup (Table a η) := LinearMap.addCommGroup
  by_contra! low
  let U := {g | finrank K (lifted a η t g).ker ≤ 6} ∩ {g | g ∉ coordinateHyperplane t}
  have op : OpenLine K U := (kernel_open (K:=K) (X:=Data a η) (Y:=V K →ₗ[K] (I → K))
    (lifted a η t) 6).inter (outside_open _)
  have H : Window a η (S ∩ U) 7 :=
    ⟨G.prep,G.line.inter op,meet_open _ _ G.line op G.live ⟨f,Nat.le_of_lt_succ low,tn⟩,
      fun x hx => G.center x hx.1,fun x hx => G.dim x hx.1⟩
  obtain ⟨g,hg,wide⟩ := chart_cap H many
  let L := (lifted a η t g).ker
  let P : Data a η →ₗ[K] (I → K) := LinearMap.fst K _ _
  have sub : atZ a η g ≤ L.map P := by
    intro z hz
    obtain ⟨T,hT⟩ := transfer G hr many hg.1 wide hz
    exact ⟨(z,T),(passes_iff hg.2.2 _).mpr hT,rfl⟩
  have hi := (Submodule.finrank_mono sub).trans ((Submodule.finrank_map_le _ _).trans hg.2.1)
  rw [G.dim g hg.1] at hi
  omega

end
end High39.Transfer
