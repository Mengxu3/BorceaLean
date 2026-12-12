import Borcea.NearPlan

/-! Kernel-checked certificates on the entire compact rectangle. -/
namespace Borcea.Near
set_option maxRecDepth 8000
set_option maxHeartbeats 3000000

theorem cert180 : Certified 82750 98500 625 1250 :=
  .leaf 90 30 33633236 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert181 : Certified 67000 98500 1250 2500 :=
  .leaf 90 20 211366288 [⟨30,0,216301,25000,0⟩] (by decide +kernel)
theorem cert182 : Certified 98500 114250 0 625 :=
  .leaf 90 20 89572332 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert183 : Certified 98500 114250 625 1250 :=
  .leaf 90 20 324076550 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert184 : Certified 114250 130000 0 1250 :=
  .leaf 90 15 16897711 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert185 : Certified 98500 130000 1250 2500 :=
  .leaf 90 20 349966617 [⟨33,0,243574,25000,0⟩] (by decide +kernel)
theorem cert186 : Certified 67000 98500 2500 3750 :=
  .leaf 100 30 246443520 [⟨25,0,165001,5487,4005⟩,⟨31,11,241452,10109,9387⟩,⟨32,8,236107,25000,0⟩] (by decide +kernel)
theorem cert187 : Certified 67000 98500 3750 5000 :=
  .leaf 120 30 424249135 [⟨20,0,105601,12761,11740⟩,⟨32,8,197030,25000,0⟩] (by decide +kernel)
theorem cert188 : Certified 98500 130000 2500 5000 :=
  .leaf 120 20 467700076 [⟨20,0,105601,12220,11150⟩,⟨32,8,197030,25000,0⟩] (by decide +kernel)
theorem cert189 : Certified 67000 130000 5000 7500 :=
  .leaf 160 30 417595422 [⟨10,0,26401,14886,12858⟩,⟨32,8,127601,25000,0⟩] (by decide +kernel)
theorem cert190 : Certified 67000 130000 7500 10000 :=
  .leaf 180 20 756509326 [⟨0,0,6601,12948,8225⟩,⟨28,17,91298,25000,0⟩] (by decide +kernel)
theorem cert191 : Certified 67000 130000 10000 20000 :=
  .leaf 200 30 672874582 [⟨0,0,1,25000,0⟩] (by decide +kernel)
end Borcea.Near
