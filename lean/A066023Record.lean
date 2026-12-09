import A066023PackedData
import A066023Isolation
namespace A066023.Kronecker
/-- Evidence for an auxiliary polynomial on one rational interval. -/
def Compatible (i j H K : ℕ) (c : Core) : Prop :=
  ∃ v qi qj ql cp cm : Rows, ∃ e : List ℕ,
    v.length ≤ 28 ∧ cycloCert v i 13 qi=true ∧ cycloCert v j 13 qj=true ∧
    linearCert v 4 ql=true ∧ cellCert v cp H K 1=true ∧ cellCert v cm H K (-1)=true ∧
    coreCert v c e=true
end A066023.Kronecker
