import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert120 : Certified 17781 19750 3750 4375 :=
  .leaf 90 30 328822058 [⟨30,0,216301,7948,6635⟩,⟨25,21,290358,18275,17743⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert121 : Certified 15812 19750 4375 5000 :=
  .leaf 100 30 282656730 [⟨25,0,165001,7132,5085⟩,⟨28,17,252732,9845,8480⟩,⟨28,17,252732,25000,0⟩] (by decide +kernel)
theorem cert122 : Certified 11875 13843 5000 6250 :=
  .leaf 100 30 406984732 [⟨25,0,165001,8729,6093⟩,⟨20,26,266055,16020,14750⟩,⟨32,8,236107,25000,0⟩] (by decide +kernel)
theorem cert123 : Certified 13843 15812 5000 6250 :=
  .leaf 100 30 463539359 [⟨25,0,165001,8624,5942⟩,⟨20,26,266055,16086,14822⟩,⟨32,8,236107,25000,0⟩] (by decide +kernel)
theorem cert124 : Certified 11875 15812 6250 7500 :=
  .leaf 120 30 529401571 [⟨20,0,105601,11317,8474⟩,⟨28,17,202916,25000,0⟩] (by decide +kernel)
theorem cert125 : Certified 15812 19750 5000 6250 :=
  .leaf 120 30 330620882 [⟨20,0,105601,9021,6505⟩,⟨25,21,205148,25000,0⟩] (by decide +kernel)
theorem cert126 : Certified 15812 19750 6250 7500 :=
  .leaf 120 30 644909729 [⟨20,0,105601,11041,8102⟩,⟨28,17,202916,25000,0⟩] (by decide +kernel)
theorem cert127 : Certified 11875 19750 7500 10000 :=
  .leaf 150 30 568844001 [⟨10,0,41251,10900,4337⟩,⟨10,31,128557,25000,0⟩] (by decide +kernel)
theorem cert128 : Certified 4000 5968 10000 12500 :=
  .leaf 100 30 594185858 [⟨0,0,165001,13498,5093⟩,⟨0,33,253882,22613,18844⟩,⟨28,17,252732,25000,0⟩] (by decide +kernel)
theorem cert129 : Certified 5968 7937 10000 12500 :=
  .leaf 120 30 717748566 [⟨0,0,105601,16640,10983⟩,⟨25,21,205148,25000,0⟩] (by decide +kernel)
theorem cert130 : Certified 4000 7937 12500 15000 :=
  .leaf 120 20 649846311 [⟨0,0,105601,15464,3759⟩,⟨0,33,190535,21472,15363⟩,⟨25,21,205148,25000,0⟩] (by decide +kernel)
theorem cert131 : Certified 7937 11875 10000 15000 :=
  .leaf 140 30 743006477 [⟨0,0,59401,17560,9129⟩,⟨20,26,159422,25000,0⟩] (by decide +kernel)
end Borcea.Near
