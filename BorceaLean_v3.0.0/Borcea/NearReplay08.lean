import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert96 : Certified 7937 11875 6250 7500 :=
  .leaf 120 30 332774978 [⟨20,0,105601,8510,4021⟩,⟨15,29,205288,9054,5071⟩,⟨10,31,201197,14007,11829⟩,⟨28,17,202916,25000,0⟩] (by decide +kernel)
theorem cert97 : Certified 7937 11875 7500 10000 :=
  .leaf 140 30 473933548 [⟨10,0,59401,10626,3593⟩,⟨0,33,139090,17793,14717⟩,⟨28,17,161166,25000,0⟩] (by decide +kernel)
theorem cert98 : Certified 11875 13843 0 625 :=
  .leaf 90 30 98477449 [⟨33,0,243574,14370,14356⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert99 : Certified 11875 13843 625 1250 :=
  .leaf 90 30 117790236 [⟨30,0,216301,13536,13478⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert100 : Certified 13843 15812 0 625 :=
  .leaf 90 30 117989456 [⟨33,0,243574,20175,20165⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert101 : Certified 13843 15812 625 1250 :=
  .leaf 90 30 142381134 [⟨30,0,216301,18433,18390⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert102 : Certified 11875 13843 1250 1875 :=
  .leaf 90 30 136142564 [⟨30,0,216301,12403,12260⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert103 : Certified 11875 13843 1875 2500 :=
  .leaf 90 30 153587639 [⟨30,0,216301,11046,10759⟩,⟨31,11,266474,25000,0⟩] (by decide +kernel)
theorem cert104 : Certified 13843 15812 1250 2500 :=
  .leaf 90 35 81010101 [⟨30,0,216301,4909,4224⟩,⟨32,8,258587,5548,4952⟩,⟨32,8,258587,6171,5641⟩,⟨31,11,266474,6995,6532⟩,⟨28,17,281801,8476,8098⟩,⟨25,21,290358,13365,13129⟩,⟨31,11,266474,25000,0⟩] (by decide +kernel)
theorem cert105 : Certified 15812 19750 0 625 :=
  .leaf 90 30 69794783 [⟨33,0,243574,13067,13052⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert106 : Certified 15812 19750 625 1250 :=
  .leaf 90 30 102733835 [⟨30,0,216301,14234,14179⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
theorem cert107 : Certified 15812 19750 1250 1875 :=
  .leaf 90 30 133467843 [⟨30,0,216301,13694,13565⟩,⟨32,8,258587,25000,0⟩] (by decide +kernel)
end Borcea.Near
