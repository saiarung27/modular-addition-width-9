import MaisO62.Upper
import MaisO62.RankTwelve

/-! Checked bounds. The exclusion of widths thirteen to fifteen is not formalized yet. -/

namespace MaisO62

theorem width_bracket : IsNet 16 ∧ ∀ H, IsNet H → 13 ≤ H :=
  ⟨net_sixteen, fun _ h => h.thirteen_le⟩

end MaisO62

#print axioms MaisO62.width_bracket
#print axioms MaisO62.Conn.bound
#print axioms MaisO62.Conn.support
#print axioms MaisO62.isLeast_sixteen
