import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert168 : Certified 59125 67000 0 1250 :=
  .leaf 90 20 9428137 [⟨30,0,216301,9700,9619⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert169 : Certified 51250 67000 1250 2500 :=
  .leaf 90 30 110021742 [⟨30,0,216301,11159,10875⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert170 : Certified 35500 51250 2500 3750 :=
  .leaf 100 20 147804630 [⟨25,0,165001,5377,3853⟩,⟨32,8,236107,6625,5461⟩,⟨28,17,252732,16136,15694⟩,⟨32,8,236107,25000,0⟩] (by decide +kernel)
theorem cert171 : Certified 35500 51250 3750 5000 :=
  .leaf 120 30 175395667 [⟨20,0,105601,6143,3568⟩,⟨28,17,202916,7586,5705⟩,⟨28,17,202916,25000,0⟩] (by decide +kernel)
theorem cert172 : Certified 51250 67000 2500 3750 :=
  .leaf 100 30 289722872 [⟨25,0,165001,9369,8585⟩,⟨32,8,236107,25000,0⟩] (by decide +kernel)
theorem cert173 : Certified 51250 67000 3750 5000 :=
  .leaf 120 30 424076141 [⟨20,0,105601,15523,14695⟩,⟨32,8,197030,25000,0⟩] (by decide +kernel)
theorem cert174 : Certified 35500 67000 5000 7500 :=
  .leaf 160 20 229827225 [⟨10,0,26401,8864,4724⟩,⟨28,17,124538,25000,0⟩] (by decide +kernel)
theorem cert175 : Certified 35500 67000 7500 10000 :=
  .leaf 170 20 802378645 [⟨0,0,14851,12414,7355⟩,⟨28,17,107554,25000,0⟩] (by decide +kernel)
theorem cert176 : Certified 35500 67000 10000 20000 :=
  .leaf 180 20 840439358 [⟨0,0,6601,22512,10333⟩,⟨15,29,82684,25000,0⟩] (by decide +kernel)
theorem cert177 : Certified 67000 82750 0 625 :=
  .leaf 90 20 75527473 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert178 : Certified 67000 82750 625 1250 :=
  .leaf 90 30 68851438 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert179 : Certified 82750 98500 0 625 :=
  .leaf 90 20 93034549 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
end Borcea.Near
