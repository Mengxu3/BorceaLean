import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert156 : Certified 19750 27625 6250 7500 :=
  .leaf 120 10 714624265 [⟨20,0,105601,8519,4040⟩,⟨15,29,205288,9849,6383⟩,⟨25,21,205148,25000,0⟩] (by decide +kernel)
theorem cert157 : Certified 27625 35500 5000 7500 :=
  .leaf 150 20 372336653 [⟨10,0,41251,9330,5549⟩,⟨28,17,142349,25000,0⟩] (by decide +kernel)
theorem cert158 : Certified 19750 35500 7500 10000 :=
  .leaf 160 30 680709002 [⟨10,0,26401,11031,4656⟩,⟨20,26,119517,25000,0⟩] (by decide +kernel)
theorem cert159 : Certified 19750 35500 10000 20000 :=
  .leaf 170 20 862149837 [⟨0,0,14851,22039,9258⟩,⟨15,29,97585,25000,0⟩] (by decide +kernel)
theorem cert160 : Certified 35500 43375 0 625 :=
  .leaf 90 30 62651366 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert161 : Certified 35500 43375 625 1250 :=
  .leaf 90 30 159556782 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert162 : Certified 43375 51250 0 625 :=
  .leaf 90 30 61329694 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert163 : Certified 43375 51250 625 1250 :=
  .leaf 90 30 178718694 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert164 : Certified 35500 43375 1250 2500 :=
  .leaf 90 30 137901421 [⟨30,0,216301,12343,12087⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert165 : Certified 43375 51250 1250 2500 :=
  .leaf 90 30 183359858 [⟨30,0,216301,18248,18075⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert166 : Certified 51250 59125 0 625 :=
  .leaf 90 30 44674840 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert167 : Certified 51250 59125 625 1250 :=
  .leaf 90 30 181523728 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
end Borcea.Near
