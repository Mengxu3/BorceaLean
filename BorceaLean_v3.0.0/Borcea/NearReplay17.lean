import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert204 : Certified 130000 256000 10000 20000 :=
  .leaf 200 30 598844274 [⟨0,0,1,22772,10888⟩,⟨20,26,61333,25000,0⟩] (by decide +kernel)

end Borcea.Near
