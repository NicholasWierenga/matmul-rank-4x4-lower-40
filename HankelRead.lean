module

public import HankelRows

@[expose] public section

/-! Six readings determine every common symmetrizer. -/
namespace Square39
open Matrix Module Projection44 MMRank
noncomputable section
variable {K : Type*} [Field K]

abbrev Six (K : Type*) := Fin 6 → K

namespace Blocks
variable {d e : RowMap K} (B : Blocks d e)

def samples : Chart K →ₗ[K] Six K where
  toFun X := ![B.data X 0 0,B.data X 0 1,B.data X 0 2,B.data X 0 3,B.data X 1 3,B.data X 2 3]
  map_add' := by
    intro X Y
    funext i
    fin_cases i <;> simp [data,vecMul_add]
  map_smul' := by
    intro c X
    funext i
    fin_cases i <;> simp [data,vecMul_smul]

theorem reads (X : Chart K) (h : regular (d:=d) (e:=e) X) (i : Fin 3) (j : Fin 4) :
    B.data X i j = B.samples X ⟨i.val+j.val,by omega⟩ := by
  have a : B.data X 1 0 = B.data X 0 1 := (B.shift X h 1 0).2
  have b : B.data X 2 0 = B.data X 0 2 := (B.shift X h 2 0).2
  have c : B.data X 2 1 = B.data X 1 2 := (B.shift X h 2 1).2
  have x : B.data X 1 1 = B.data X 0 2 := (B.shift X h 1 0).1
  have y : B.data X 2 1 = B.data X 0 3 := (B.shift X h 2 0).1
  have z : B.data X 2 2 = B.data X 1 3 := (B.shift X h 2 1).1
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · exact a
  · exact x
  · exact c.symm.trans y
  · rfl
  · exact b
  · exact y
  · exact z
  · rfl

theorem sample_ext (X Y : Chart K) (hx : regular (d:=d) (e:=e) X)
    (hy : regular (d:=d) (e:=e) Y) (h : B.samples X = B.samples Y) : X = Y := by
  apply B.test_ext
  intro i
  apply B.C.symm.injective
  funext j
  change B.data X i j = B.data Y i j
  rw [B.reads X hx,B.reads Y hy,h]

end Blocks
end
end Square39
