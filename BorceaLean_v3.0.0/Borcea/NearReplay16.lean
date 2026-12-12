import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert192 : Certified 130000 161500 0 625 :=
  .leaf 90 10 53316081 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert193 : Certified 130000 161500 625 1250 :=
  .leaf 90 20 236837168 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert194 : Certified 161500 193000 0 625 :=
  .leaf 90 10 110165797 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert195 : Certified 161500 193000 625 1250 :=
  .leaf 90 20 210680891 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert196 : Certified 130000 193000 1250 2500 :=
  .leaf 90 20 259919303 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert197 : Certified 193000 224500 0 625 :=
  .leaf 90 10 144030283 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert198 : Certified 193000 224500 625 1250 :=
  .leaf 90 20 171951501 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert199 : Certified 224500 256000 0 1250 :=
  .leaf 90 10 19734052 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert200 : Certified 193000 256000 1250 2500 :=
  .leaf 90 20 263972143 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert201 : Certified 130000 256000 2500 5000 :=
  .leaf 120 10 623065862 [⟨20,0,105601,8209,6510⟩,⟨32,8,197030,25000,0⟩] (by decide +kernel)
theorem cert202 : Certified 130000 256000 5000 7500 :=
  .leaf 160 30 348238362 [⟨10,0,26401,9927,6503⟩,⟨32,8,127601,25000,0⟩] (by decide +kernel)
theorem cert203 : Certified 130000 256000 7500 10000 :=
  .leaf 200 30 518530612 [⟨0,0,1,19505,16746⟩,⟨32,8,62017,25000,0⟩] (by decide +kernel)
end Borcea.Near
