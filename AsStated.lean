module

public import StatementCheck
public import Rank40Solution

public section

theorem MatrixRankCertificate.asStated40 :
    LeapsInBounds.MatMulRank.LowerBound 4 4 4 40 :=
  MatrixRankCertificate.exactLower40

#print axioms MatrixRankCertificate.asStated40
