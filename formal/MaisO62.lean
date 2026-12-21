import MaisO62.Upper
import MaisO62.Classify

/-! Checked results. The exclusion of width fifteen is not complete yet. -/

namespace MaisO62

theorem width_bracket : IsNet 16 ∧ ∀ H, IsNet H → 15 ≤ H :=
  ⟨net_sixteen, fun _ h => h.fifteen_le⟩

end MaisO62

#print axioms MaisO62.width_bracket
#print axioms MaisO62.IsNet.remaining
#print axioms MaisO62.Conn.bound
#print axioms MaisO62.Conn.row
#print axioms MaisO62.isLeast_sixteen
