import A066023CellBound

namespace A066023.Kronecker
def unpackRow (bits : ℕ) : ℕ → ℕ → List ℤ
  | 0, _ => []
  | k+1, v =>
    let r := v % (2^bits)
    (if r%2=0 then (r/2:ℕ) else -((r+1)/2:ℕ) : ℤ) :: unpackRow bits k (v/(2^bits))

def unpackRows (v : List (ℕ×ℕ×ℕ)) : Rows := v.map (fun t => unpackRow t.1 t.2.1 t.2.2)
end A066023.Kronecker
