import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert132 : Certified 4000 11875 15000 20000 :=
  .leaf 160 20 617593905 [⟨0,0,26401,20324,3614⟩,⟨0,33,99426,25000,0⟩] (by decide +kernel)
theorem cert133 : Certified 11875 19750 10000 20000 :=
  .leaf 160 30 779390000 [⟨0,0,26401,20311,3540⟩,⟨0,33,99426,25000,0⟩] (by decide +kernel)
theorem cert134 : Certified 19750 23687 0 625 :=
  .leaf 90 30 101423872 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert135 : Certified 19750 23687 625 1250 :=
  .leaf 90 30 145647315 [⟨30,0,216301,25000,0⟩] (by decide +kernel)
theorem cert136 : Certified 23687 27625 0 625 :=
  .leaf 90 30 122636816 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert137 : Certified 23687 27625 625 1250 :=
  .leaf 90 30 178175000 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert138 : Certified 19750 23687 1250 2500 :=
  .leaf 90 30 80251285 [⟨30,0,216301,5482,4878⟩,⟨32,8,258587,7326,6886⟩,⟨28,17,281801,12966,12722⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert139 : Certified 23687 27625 1250 2500 :=
  .leaf 90 30 121086845 [⟨30,0,216301,9450,9113⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert140 : Certified 27625 31562 0 625 :=
  .leaf 90 30 135581969 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert141 : Certified 27625 31562 625 1250 :=
  .leaf 90 30 202261807 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert142 : Certified 31562 35500 0 1250 :=
  .leaf 90 30 22488153 [⟨30,0,216301,5583,5441⟩,⟨32,8,258587,11366,11297⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert143 : Certified 27625 35500 1250 2500 :=
  .leaf 90 30 69116614 [⟨30,0,216301,4933,4252⟩,⟨32,8,258587,6265,5744⟩,⟨31,11,266474,9903,9582⟩,⟨31,11,266474,25000,0⟩] (by decide +kernel)
end Borcea.Near
