import Borcea.ExteriorReplay000
import Borcea.ExteriorReplay001
import Borcea.ExteriorReplay002
import Borcea.ExteriorReplay003
import Borcea.ExteriorReplay004
import Borcea.ExteriorReplay005
import Borcea.ExteriorReplay006
import Borcea.ExteriorReplay007
import Borcea.ExteriorReplay008
import Borcea.ExteriorReplay009
import Borcea.ExteriorReplay010
import Borcea.ExteriorReplay011
import Borcea.ExteriorReplay012
import Borcea.ExteriorReplay013
import Borcea.ExteriorReplay014
import Borcea.ExteriorReplay015
import Borcea.ExteriorReplay016
import Borcea.ExteriorReplay017
import Borcea.ExteriorReplay018
import Borcea.ExteriorReplay019
import Borcea.ExteriorReplay020
import Borcea.ExteriorReplay021
import Borcea.ExteriorReplay022

namespace Borcea.Exterior.Replay
set_option maxRecDepth 16384
set_option maxHeartbeats 0

theorem part0 : NatRange.Accepted ⟨0,25000000,0,62500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk535 chunk940

theorem part1 : NatRange.Accepted ⟨0,12500000,62500000,125000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk636 chunk129

theorem part2 : NatRange.Accepted ⟨12500000,25000000,62500000,125000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk771 chunk419

theorem part3 : NatRange.Accepted ⟨0,25000000,62500000,125000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part1 part2

theorem part4 : NatRange.Accepted ⟨0,25000000,62500000,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part3 chunk0

theorem part5 : NatRange.Accepted ⟨0,25000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part0 part4

theorem part6 : NatRange.Accepted ⟨25000000,37500000,62500000,125000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk871 chunk637

theorem part7 : NatRange.Accepted ⟨25000000,50000000,62500000,125000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part6 chunk42

theorem part8 : NatRange.Accepted ⟨25000000,50000000,62500000,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part7 chunk536

theorem part9 : NatRange.Accepted ⟨25000000,50000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk228 part8

theorem part10 : NatRange.Accepted ⟨0,50000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part5 part9

theorem part11 : NatRange.Accepted ⟨0,25000000,62500000,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk1 chunk130

theorem part12 : NatRange.Accepted ⟨0,25000000,0,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk772 part11

theorem part13 : NatRange.Accepted ⟨25000000,50000000,0,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk1006 chunk420

theorem part14 : NatRange.Accepted ⟨0,50000000,0,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part12 part13

theorem part15 : NatRange.Accepted ⟨0,50000000,0,125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part10 part14

theorem part16 : NatRange.Accepted ⟨0,12500000,125000000,156250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk229 chunk638

theorem part17 : NatRange.Accepted ⟨0,12500000,156250000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk43 chunk421

theorem part18 : NatRange.Accepted ⟨0,12500000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part16 part17

theorem part19 : NatRange.Accepted ⟨12500000,25000000,156250000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk230 chunk639

theorem part20 : NatRange.Accepted ⟨12500000,25000000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk44 part19

theorem part21 : NatRange.Accepted ⟨0,25000000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part18 part20

theorem part22 : NatRange.Accepted ⟨0,12500000,125000000,187500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk640 chunk422

theorem part23 : NatRange.Accepted ⟨12500000,25000000,125000000,187500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk773 chunk537

theorem part24 : NatRange.Accepted ⟨0,25000000,125000000,187500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t part22 part23

theorem part25 : NatRange.Accepted ⟨0,25000000,125000000,187500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part21 part24

theorem part26 : NatRange.Accepted ⟨0,12500000,187500000,218750000,6000000000,6151123046⟩ :=
  NatRange.Accepted.split .t chunk2 chunk45

theorem part27 : NatRange.Accepted ⟨0,12500000,187500000,218750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l part26 chunk329

theorem part28 : NatRange.Accepted ⟨0,6250000,218750000,250000000,6000000000,6151123046⟩ :=
  NatRange.Accepted.split .b chunk330 chunk331

theorem part29 : NatRange.Accepted ⟨0,12500000,218750000,250000000,6000000000,6151123046⟩ :=
  NatRange.Accepted.split .t part28 chunk3

theorem part30 : NatRange.Accepted ⟨0,12500000,218750000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l part29 chunk231

theorem part31 : NatRange.Accepted ⟨0,12500000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part27 part30

theorem part32 : NatRange.Accepted ⟨12500000,25000000,187500000,218750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk83 chunk538

theorem part33 : NatRange.Accepted ⟨12500000,25000000,218750000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk4 chunk423

theorem part34 : NatRange.Accepted ⟨12500000,25000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part32 part33

theorem part35 : NatRange.Accepted ⟨0,25000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part31 part34

theorem part36 : NatRange.Accepted ⟨0,12500000,187500000,250000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk332 chunk333

theorem part37 : NatRange.Accepted ⟨12500000,25000000,187500000,250000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk424 chunk425

theorem part38 : NatRange.Accepted ⟨0,25000000,187500000,250000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t part36 part37

theorem part39 : NatRange.Accepted ⟨0,25000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part35 part38

theorem part40 : NatRange.Accepted ⟨0,25000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part25 part39

theorem part41 : NatRange.Accepted ⟨25000000,37500000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk232 chunk5

theorem part42 : NatRange.Accepted ⟨37500000,50000000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk426 chunk131

theorem part43 : NatRange.Accepted ⟨25000000,50000000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part41 part42

theorem part44 : NatRange.Accepted ⟨25000000,50000000,125000000,187500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk6 chunk132

theorem part45 : NatRange.Accepted ⟨25000000,50000000,125000000,187500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part43 part44

theorem part46 : NatRange.Accepted ⟨25000000,37500000,187500000,218750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk233 chunk641

theorem part47 : NatRange.Accepted ⟨25000000,37500000,218750000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk133 chunk539

theorem part48 : NatRange.Accepted ⟨25000000,37500000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part46 part47

theorem part49 : NatRange.Accepted ⟨37500000,50000000,187500000,218750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk427 chunk642

theorem part50 : NatRange.Accepted ⟨37500000,50000000,218750000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk234 chunk643

theorem part51 : NatRange.Accepted ⟨37500000,50000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part49 part50

theorem part52 : NatRange.Accepted ⟨25000000,50000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part48 part51

theorem part53 : NatRange.Accepted ⟨25000000,37500000,187500000,250000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk644 chunk540

theorem part54 : NatRange.Accepted ⟨37500000,50000000,187500000,250000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk645 chunk646

theorem part55 : NatRange.Accepted ⟨25000000,50000000,187500000,250000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t part53 part54

theorem part56 : NatRange.Accepted ⟨25000000,50000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part52 part55

theorem part57 : NatRange.Accepted ⟨25000000,50000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part45 part56

theorem part58 : NatRange.Accepted ⟨0,50000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part40 part57

theorem part59 : NatRange.Accepted ⟨0,12500000,125000000,187500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk334 chunk774

theorem part60 : NatRange.Accepted ⟨12500000,25000000,125000000,187500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk541 chunk872

theorem part61 : NatRange.Accepted ⟨0,25000000,125000000,187500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part59 part60

theorem part62 : NatRange.Accepted ⟨0,12500000,187500000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk235 chunk775

theorem part63 : NatRange.Accepted ⟨12500000,25000000,187500000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk428 chunk873

theorem part64 : NatRange.Accepted ⟨0,25000000,187500000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part62 part63

theorem part65 : NatRange.Accepted ⟨0,25000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part61 part64

theorem part66 : NatRange.Accepted ⟨25000000,37500000,125000000,187500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk647 chunk941

theorem part67 : NatRange.Accepted ⟨25000000,50000000,125000000,187500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part66 chunk134

theorem part68 : NatRange.Accepted ⟨25000000,37500000,187500000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk542 chunk942

theorem part69 : NatRange.Accepted ⟨37500000,50000000,187500000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk648 chunk943

theorem part70 : NatRange.Accepted ⟨25000000,50000000,187500000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part68 part69

theorem part71 : NatRange.Accepted ⟨25000000,50000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part67 part70

theorem part72 : NatRange.Accepted ⟨0,50000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part65 part71

theorem part73 : NatRange.Accepted ⟨0,50000000,125000000,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part58 part72

theorem part74 : NatRange.Accepted ⟨0,50000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part15 part73

theorem part75 : NatRange.Accepted ⟨50000000,75000000,62500000,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk135 chunk777

theorem part76 : NatRange.Accepted ⟨50000000,75000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk776 part75

theorem part77 : NatRange.Accepted ⟨75000000,100000000,62500000,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk649 chunk944

theorem part78 : NatRange.Accepted ⟨75000000,100000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk1007 part77

theorem part79 : NatRange.Accepted ⟨50000000,100000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part76 part78

theorem part80 : NatRange.Accepted ⟨50000000,75000000,0,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk1108 chunk778

theorem part81 : NatRange.Accepted ⟨75000000,100000000,0,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk1109 chunk874

theorem part82 : NatRange.Accepted ⟨50000000,100000000,0,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part80 part81

theorem part83 : NatRange.Accepted ⟨50000000,100000000,0,125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part79 part82

theorem part84 : NatRange.Accepted ⟨50000000,62500000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk650 chunk335

theorem part85 : NatRange.Accepted ⟨62500000,75000000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk779 chunk543

theorem part86 : NatRange.Accepted ⟨50000000,75000000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part84 part85

theorem part87 : NatRange.Accepted ⟨50000000,75000000,125000000,187500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part86 chunk236

theorem part88 : NatRange.Accepted ⟨50000000,62500000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk84 chunk7

theorem part89 : NatRange.Accepted ⟨62500000,75000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk237 chunk85

theorem part90 : NatRange.Accepted ⟨50000000,75000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part88 part89

theorem part91 : NatRange.Accepted ⟨50000000,75000000,187500000,250000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk46 chunk136

theorem part92 : NatRange.Accepted ⟨50000000,75000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part90 part91

theorem part93 : NatRange.Accepted ⟨50000000,75000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part87 part92

theorem part94 : NatRange.Accepted ⟨75000000,87500000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk780 chunk651

theorem part95 : NatRange.Accepted ⟨75000000,100000000,125000000,187500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part94 chunk137

theorem part96 : NatRange.Accepted ⟨75000000,100000000,125000000,187500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part95 chunk544

theorem part97 : NatRange.Accepted ⟨75000000,87500000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk429 chunk238

theorem part98 : NatRange.Accepted ⟨87500000,100000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk545 chunk336

theorem part99 : NatRange.Accepted ⟨75000000,100000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part97 part98

theorem part100 : NatRange.Accepted ⟨75000000,100000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part99 chunk138

theorem part101 : NatRange.Accepted ⟨75000000,100000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part96 part100

theorem part102 : NatRange.Accepted ⟨50000000,100000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part93 part101

theorem part103 : NatRange.Accepted ⟨50000000,75000000,187500000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk86 chunk140

theorem part104 : NatRange.Accepted ⟨50000000,75000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk139 part103

theorem part105 : NatRange.Accepted ⟨75000000,100000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk546 chunk141

theorem part106 : NatRange.Accepted ⟨50000000,100000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part104 part105

theorem part107 : NatRange.Accepted ⟨50000000,100000000,125000000,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part102 part106

theorem part108 : NatRange.Accepted ⟨50000000,100000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part83 part107

theorem part109 : NatRange.Accepted ⟨0,100000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part74 part108

theorem part110 : NatRange.Accepted ⟨0,25000000,0,125000000,7208984375,7813476562⟩ :=
  NatRange.Accepted.split .b chunk1110 chunk875

theorem part111 : NatRange.Accepted ⟨0,25000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l part110 chunk430

theorem part112 : NatRange.Accepted ⟨25000000,50000000,0,125000000,7208984375,7813476562⟩ :=
  NatRange.Accepted.split .b chunk1111 chunk1008

theorem part113 : NatRange.Accepted ⟨25000000,50000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l part112 chunk781

theorem part114 : NatRange.Accepted ⟨0,50000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part111 part113

theorem part115 : NatRange.Accepted ⟨0,25000000,125000000,250000000,7208984375,7813476562⟩ :=
  NatRange.Accepted.split .b chunk782 chunk783

theorem part116 : NatRange.Accepted ⟨0,25000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l part115 chunk431

theorem part117 : NatRange.Accepted ⟨25000000,50000000,125000000,250000000,7208984375,7813476562⟩ :=
  NatRange.Accepted.split .b chunk876 chunk877

theorem part118 : NatRange.Accepted ⟨25000000,50000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l part117 chunk652

theorem part119 : NatRange.Accepted ⟨0,50000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part116 part118

theorem part120 : NatRange.Accepted ⟨0,50000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part114 part119

theorem part121 : NatRange.Accepted ⟨50000000,75000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk432 chunk945

theorem part122 : NatRange.Accepted ⟨75000000,100000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk784 chunk1009

theorem part123 : NatRange.Accepted ⟨50000000,100000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part121 part122

theorem part124 : NatRange.Accepted ⟨50000000,75000000,125000000,250000000,7208984375,7813476562⟩ :=
  NatRange.Accepted.split .b chunk1010 chunk946

theorem part125 : NatRange.Accepted ⟨50000000,75000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l part124 chunk785

theorem part126 : NatRange.Accepted ⟨75000000,100000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk87 chunk878

theorem part127 : NatRange.Accepted ⟨50000000,100000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part125 part126

theorem part128 : NatRange.Accepted ⟨50000000,100000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part123 part127

theorem part129 : NatRange.Accepted ⟨0,100000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part120 part128

theorem part130 : NatRange.Accepted ⟨0,100000000,0,250000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part109 part129

theorem part131 : NatRange.Accepted ⟨0,6250000,250000000,281250000,6000000000,6151123046⟩ :=
  NatRange.Accepted.split .b chunk337 chunk338

theorem part132 : NatRange.Accepted ⟨0,12500000,250000000,281250000,6000000000,6151123046⟩ :=
  NatRange.Accepted.split .t part131 chunk8

theorem part133 : NatRange.Accepted ⟨0,12500000,250000000,281250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l part132 chunk339

theorem part134 : NatRange.Accepted ⟨0,12500000,281250000,312500000,6000000000,6151123046⟩ :=
  NatRange.Accepted.split .t chunk47 chunk88

theorem part135 : NatRange.Accepted ⟨0,12500000,281250000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l part134 chunk433

theorem part136 : NatRange.Accepted ⟨0,12500000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part133 part135

theorem part137 : NatRange.Accepted ⟨12500000,25000000,250000000,281250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk9 chunk434

theorem part138 : NatRange.Accepted ⟨12500000,25000000,281250000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk48 chunk435

theorem part139 : NatRange.Accepted ⟨12500000,25000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part137 part138

theorem part140 : NatRange.Accepted ⟨0,25000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part136 part139

theorem part141 : NatRange.Accepted ⟨0,12500000,250000000,312500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk340 chunk436

theorem part142 : NatRange.Accepted ⟨12500000,25000000,250000000,312500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk437 chunk547

theorem part143 : NatRange.Accepted ⟨0,25000000,250000000,312500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t part141 part142

theorem part144 : NatRange.Accepted ⟨0,25000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part140 part143

theorem part145 : NatRange.Accepted ⟨0,12500000,312500000,343750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk49 chunk548

theorem part146 : NatRange.Accepted ⟨0,12500000,343750000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk239 chunk653

theorem part147 : NatRange.Accepted ⟨0,12500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part145 part146

theorem part148 : NatRange.Accepted ⟨12500000,25000000,312500000,343750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk142 chunk549

theorem part149 : NatRange.Accepted ⟨12500000,25000000,343750000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk240 chunk654

theorem part150 : NatRange.Accepted ⟨12500000,25000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part148 part149

theorem part151 : NatRange.Accepted ⟨0,25000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part147 part150

theorem part152 : NatRange.Accepted ⟨0,12500000,312500000,375000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk550 chunk655

theorem part153 : NatRange.Accepted ⟨0,25000000,312500000,375000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t part152 chunk10

theorem part154 : NatRange.Accepted ⟨0,25000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part151 part153

theorem part155 : NatRange.Accepted ⟨0,25000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part144 part154

theorem part156 : NatRange.Accepted ⟨25000000,37500000,250000000,281250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk89 chunk551

theorem part157 : NatRange.Accepted ⟨25000000,37500000,281250000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk143 chunk552

theorem part158 : NatRange.Accepted ⟨25000000,37500000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part156 part157

theorem part159 : NatRange.Accepted ⟨37500000,50000000,250000000,281250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk241 chunk656

theorem part160 : NatRange.Accepted ⟨37500000,50000000,281250000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk242 chunk657

theorem part161 : NatRange.Accepted ⟨37500000,50000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part159 part160

theorem part162 : NatRange.Accepted ⟨25000000,50000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part158 part161

theorem part163 : NatRange.Accepted ⟨25000000,37500000,250000000,312500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk553 chunk554

theorem part164 : NatRange.Accepted ⟨37500000,50000000,250000000,312500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .b chunk658 chunk659

theorem part165 : NatRange.Accepted ⟨25000000,50000000,250000000,312500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t part163 part164

theorem part166 : NatRange.Accepted ⟨25000000,50000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part162 part165

theorem part167 : NatRange.Accepted ⟨25000000,37500000,312500000,343750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk243 chunk660

theorem part168 : NatRange.Accepted ⟨25000000,37500000,343750000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk341 chunk661

theorem part169 : NatRange.Accepted ⟨25000000,37500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part167 part168

theorem part170 : NatRange.Accepted ⟨37500000,50000000,312500000,343750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk244 chunk662

theorem part171 : NatRange.Accepted ⟨37500000,50000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part170 chunk11

theorem part172 : NatRange.Accepted ⟨25000000,50000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part169 part171

theorem part173 : NatRange.Accepted ⟨25000000,50000000,312500000,375000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk90 chunk144

theorem part174 : NatRange.Accepted ⟨25000000,50000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part172 part173

theorem part175 : NatRange.Accepted ⟨25000000,50000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part166 part174

theorem part176 : NatRange.Accepted ⟨0,50000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part155 part175

theorem part177 : NatRange.Accepted ⟨0,12500000,250000000,312500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk438 chunk879

theorem part178 : NatRange.Accepted ⟨12500000,25000000,250000000,312500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk555 chunk947

theorem part179 : NatRange.Accepted ⟨0,25000000,250000000,312500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part177 part178

theorem part180 : NatRange.Accepted ⟨0,25000000,312500000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk91 chunk145

theorem part181 : NatRange.Accepted ⟨0,25000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part179 part180

theorem part182 : NatRange.Accepted ⟨25000000,37500000,250000000,312500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .l chunk556 chunk948

theorem part183 : NatRange.Accepted ⟨25000000,50000000,250000000,312500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part182 chunk50

theorem part184 : NatRange.Accepted ⟨25000000,50000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part183 chunk51

theorem part185 : NatRange.Accepted ⟨0,50000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part181 part184

theorem part186 : NatRange.Accepted ⟨0,50000000,250000000,375000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part176 part185

theorem part187 : NatRange.Accepted ⟨0,12500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk12 chunk146

theorem part188 : NatRange.Accepted ⟨12500000,25000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk52 chunk245

theorem part189 : NatRange.Accepted ⟨0,25000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part187 part188

theorem part190 : NatRange.Accepted ⟨0,25000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part189 chunk147

theorem part191 : NatRange.Accepted ⟨0,12500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk439 chunk663

theorem part192 : NatRange.Accepted ⟨12500000,25000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk440 chunk664

theorem part193 : NatRange.Accepted ⟨0,25000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part191 part192

theorem part194 : NatRange.Accepted ⟨0,25000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part193 chunk665

theorem part195 : NatRange.Accepted ⟨0,25000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part190 part194

theorem part196 : NatRange.Accepted ⟨25000000,37500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk53 chunk246

theorem part197 : NatRange.Accepted ⟨37500000,50000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk92 chunk247

theorem part198 : NatRange.Accepted ⟨25000000,50000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part196 part197

theorem part199 : NatRange.Accepted ⟨25000000,50000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part198 chunk248

theorem part200 : NatRange.Accepted ⟨25000000,37500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk441 chunk666

theorem part201 : NatRange.Accepted ⟨37500000,50000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk442 chunk557

theorem part202 : NatRange.Accepted ⟨25000000,50000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part200 part201

theorem part203 : NatRange.Accepted ⟨25000000,50000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part202 chunk667

theorem part204 : NatRange.Accepted ⟨25000000,50000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part199 part203

theorem part205 : NatRange.Accepted ⟨0,50000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part195 part204

theorem part206 : NatRange.Accepted ⟨0,25000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk342 chunk786

theorem part207 : NatRange.Accepted ⟨25000000,50000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk443 chunk787

theorem part208 : NatRange.Accepted ⟨0,50000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part206 part207

theorem part209 : NatRange.Accepted ⟨0,50000000,375000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part205 part208

theorem part210 : NatRange.Accepted ⟨0,50000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part186 part209

theorem part211 : NatRange.Accepted ⟨50000000,62500000,250000000,281250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk343 chunk668

theorem part212 : NatRange.Accepted ⟨50000000,62500000,281250000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk344 chunk669

theorem part213 : NatRange.Accepted ⟨50000000,62500000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part211 part212

theorem part214 : NatRange.Accepted ⟨62500000,75000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk13 chunk14

theorem part215 : NatRange.Accepted ⟨50000000,75000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part213 part214

theorem part216 : NatRange.Accepted ⟨50000000,75000000,250000000,312500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk54 chunk93

theorem part217 : NatRange.Accepted ⟨50000000,75000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part215 part216

theorem part218 : NatRange.Accepted ⟨50000000,62500000,312500000,343750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk345 chunk670

theorem part219 : NatRange.Accepted ⟨50000000,62500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part218 chunk15

theorem part220 : NatRange.Accepted ⟨62500000,75000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk16 chunk55

theorem part221 : NatRange.Accepted ⟨50000000,75000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part219 part220

theorem part222 : NatRange.Accepted ⟨50000000,75000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part221 chunk17

theorem part223 : NatRange.Accepted ⟨50000000,75000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part217 part222

theorem part224 : NatRange.Accepted ⟨75000000,87500000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk94 chunk56

theorem part225 : NatRange.Accepted ⟨87500000,100000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk148 chunk95

theorem part226 : NatRange.Accepted ⟨75000000,100000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part224 part225

theorem part227 : NatRange.Accepted ⟨75000000,100000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part226 chunk57

theorem part228 : NatRange.Accepted ⟨75000000,87500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk58 chunk96

theorem part229 : NatRange.Accepted ⟨87500000,100000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk97 chunk149

theorem part230 : NatRange.Accepted ⟨75000000,100000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part228 part229

theorem part231 : NatRange.Accepted ⟨75000000,100000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part230 chunk98

theorem part232 : NatRange.Accepted ⟨75000000,100000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part227 part231

theorem part233 : NatRange.Accepted ⟨50000000,100000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part223 part232

theorem part234 : NatRange.Accepted ⟨50000000,75000000,250000000,312500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk99 chunk150

theorem part235 : NatRange.Accepted ⟨50000000,75000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part234 chunk151

theorem part236 : NatRange.Accepted ⟨75000000,100000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk100 chunk152

theorem part237 : NatRange.Accepted ⟨50000000,100000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part235 part236

theorem part238 : NatRange.Accepted ⟨50000000,100000000,250000000,375000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part233 part237

theorem part239 : NatRange.Accepted ⟨50000000,62500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk101 chunk249

theorem part240 : NatRange.Accepted ⟨62500000,75000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk153 chunk250

theorem part241 : NatRange.Accepted ⟨50000000,75000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part239 part240

theorem part242 : NatRange.Accepted ⟨50000000,75000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part241 chunk251

theorem part243 : NatRange.Accepted ⟨50000000,62500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk444 chunk558

theorem part244 : NatRange.Accepted ⟨62500000,75000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk445 chunk559

theorem part245 : NatRange.Accepted ⟨50000000,75000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part243 part244

theorem part246 : NatRange.Accepted ⟨50000000,75000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part245 chunk560

theorem part247 : NatRange.Accepted ⟨50000000,75000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part242 part246

theorem part248 : NatRange.Accepted ⟨75000000,87500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk154 chunk252

theorem part249 : NatRange.Accepted ⟨87500000,100000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk155 chunk253

theorem part250 : NatRange.Accepted ⟨75000000,100000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part248 part249

theorem part251 : NatRange.Accepted ⟨75000000,100000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part250 chunk254

theorem part252 : NatRange.Accepted ⟨75000000,87500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk346 chunk561

theorem part253 : NatRange.Accepted ⟨87500000,100000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk347 chunk446

theorem part254 : NatRange.Accepted ⟨75000000,100000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part252 part253

theorem part255 : NatRange.Accepted ⟨75000000,100000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part254 chunk562

theorem part256 : NatRange.Accepted ⟨75000000,100000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part251 part255

theorem part257 : NatRange.Accepted ⟨50000000,100000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part247 part256

theorem part258 : NatRange.Accepted ⟨50000000,75000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk447 chunk671

theorem part259 : NatRange.Accepted ⟨75000000,100000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk448 chunk672

theorem part260 : NatRange.Accepted ⟨50000000,100000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part258 part259

theorem part261 : NatRange.Accepted ⟨50000000,100000000,375000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part257 part260

theorem part262 : NatRange.Accepted ⟨50000000,100000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part238 part261

theorem part263 : NatRange.Accepted ⟨0,100000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part210 part262

theorem part264 : NatRange.Accepted ⟨0,25000000,250000000,375000000,7208984375,7813476562⟩ :=
  NatRange.Accepted.split .b chunk880 chunk1011

theorem part265 : NatRange.Accepted ⟨0,25000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l part264 chunk949

theorem part266 : NatRange.Accepted ⟨25000000,50000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk102 chunk950

theorem part267 : NatRange.Accepted ⟨0,50000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part265 part266

theorem part268 : NatRange.Accepted ⟨0,25000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk881 chunk1112

theorem part269 : NatRange.Accepted ⟨25000000,50000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk882 chunk1113

theorem part270 : NatRange.Accepted ⟨0,50000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part268 part269

theorem part271 : NatRange.Accepted ⟨0,50000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part267 part270

theorem part272 : NatRange.Accepted ⟨50000000,75000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk156 chunk951

theorem part273 : NatRange.Accepted ⟨75000000,100000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk348 chunk1012

theorem part274 : NatRange.Accepted ⟨50000000,100000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part272 part273

theorem part275 : NatRange.Accepted ⟨50000000,75000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk883 chunk1114

theorem part276 : NatRange.Accepted ⟨75000000,100000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk884 chunk1115

theorem part277 : NatRange.Accepted ⟨50000000,100000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part275 part276

theorem part278 : NatRange.Accepted ⟨50000000,100000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part274 part277

theorem part279 : NatRange.Accepted ⟨0,100000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part271 part278

theorem part280 : NatRange.Accepted ⟨0,100000000,250000000,500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part263 part279

theorem part281 : NatRange.Accepted ⟨0,100000000,0,500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part130 part280

theorem part282 : NatRange.Accepted ⟨0,50000000,0,125000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .t chunk157 chunk673

theorem part283 : NatRange.Accepted ⟨0,50000000,0,250000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b part282 chunk255

theorem part284 : NatRange.Accepted ⟨0,50000000,0,250000000,9626953125,10835937500⟩ :=
  NatRange.Accepted.split .b chunk1013 chunk1073

theorem part285 : NatRange.Accepted ⟨0,50000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part283 part284

theorem part286 : NatRange.Accepted ⟨50000000,100000000,0,250000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk788 chunk674

theorem part287 : NatRange.Accepted ⟨50000000,100000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part286 chunk862

theorem part288 : NatRange.Accepted ⟨0,100000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part285 part287

theorem part289 : NatRange.Accepted ⟨0,50000000,250000000,500000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk885 chunk1116

theorem part290 : NatRange.Accepted ⟨0,50000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part289 chunk952

theorem part291 : NatRange.Accepted ⟨50000000,100000000,250000000,500000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk953 chunk1074

theorem part292 : NatRange.Accepted ⟨50000000,100000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part291 chunk954

theorem part293 : NatRange.Accepted ⟨0,100000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part290 part292

theorem part294 : NatRange.Accepted ⟨0,100000000,0,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .b part288 part293

theorem part295 : NatRange.Accepted ⟨0,100000000,0,500000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .l part281 part294

theorem part296 : NatRange.Accepted ⟨0,25000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk256 chunk955

theorem part297 : NatRange.Accepted ⟨0,25000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part296 chunk59

theorem part298 : NatRange.Accepted ⟨25000000,50000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk158 chunk886

theorem part299 : NatRange.Accepted ⟨25000000,50000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk675 chunk1014

theorem part300 : NatRange.Accepted ⟨25000000,50000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part298 part299

theorem part301 : NatRange.Accepted ⟨0,50000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part297 part300

theorem part302 : NatRange.Accepted ⟨0,50000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk676 chunk563

theorem part303 : NatRange.Accepted ⟨0,50000000,500000000,625000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part301 part302

theorem part304 : NatRange.Accepted ⟨0,25000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk677 chunk956

theorem part305 : NatRange.Accepted ⟨25000000,50000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk449 chunk887

theorem part306 : NatRange.Accepted ⟨0,50000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part304 part305

theorem part307 : NatRange.Accepted ⟨0,50000000,625000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part306 chunk957

theorem part308 : NatRange.Accepted ⟨0,50000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part303 part307

theorem part309 : NatRange.Accepted ⟨50000000,75000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk60 chunk888

theorem part310 : NatRange.Accepted ⟨50000000,75000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk450 chunk1015

theorem part311 : NatRange.Accepted ⟨50000000,75000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part309 part310

theorem part312 : NatRange.Accepted ⟨75000000,100000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk257 chunk159

theorem part313 : NatRange.Accepted ⟨75000000,100000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part312 chunk789

theorem part314 : NatRange.Accepted ⟨75000000,100000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk258 chunk958

theorem part315 : NatRange.Accepted ⟨75000000,100000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part313 part314

theorem part316 : NatRange.Accepted ⟨50000000,100000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part311 part315

theorem part317 : NatRange.Accepted ⟨50000000,100000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk451 chunk349

theorem part318 : NatRange.Accepted ⟨50000000,100000000,500000000,625000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part316 part317

theorem part319 : NatRange.Accepted ⟨50000000,75000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk259 chunk678

theorem part320 : NatRange.Accepted ⟨75000000,100000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk18 chunk452

theorem part321 : NatRange.Accepted ⟨50000000,100000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part319 part320

theorem part322 : NatRange.Accepted ⟨50000000,100000000,625000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part321 chunk790

theorem part323 : NatRange.Accepted ⟨50000000,100000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part318 part322

theorem part324 : NatRange.Accepted ⟨0,100000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part308 part323

theorem part325 : NatRange.Accepted ⟨0,50000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b chunk679 chunk1075

theorem part326 : NatRange.Accepted ⟨50000000,100000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b chunk453 chunk1016

theorem part327 : NatRange.Accepted ⟨0,100000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part325 part326

theorem part328 : NatRange.Accepted ⟨0,100000000,500000000,750000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part324 part327

theorem part329 : NatRange.Accepted ⟨0,50000000,750000000,875000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l chunk680 chunk1147

theorem part330 : NatRange.Accepted ⟨0,50000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part329 chunk791

theorem part331 : NatRange.Accepted ⟨50000000,100000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t chunk681 chunk454

theorem part332 : NatRange.Accepted ⟨50000000,100000000,750000000,875000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part331 chunk1076

theorem part333 : NatRange.Accepted ⟨50000000,100000000,875000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l chunk792 chunk1164

theorem part334 : NatRange.Accepted ⟨50000000,100000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part332 part333

theorem part335 : NatRange.Accepted ⟨0,100000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part330 part334

theorem part336 : NatRange.Accepted ⟨0,100000000,750000000,1000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part335 chunk793

theorem part337 : NatRange.Accepted ⟨0,100000000,500000000,1000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part328 part336

theorem part338 : NatRange.Accepted ⟨0,100000000,500000000,750000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t chunk794 chunk564

theorem part339 : NatRange.Accepted ⟨0,100000000,500000000,1000000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .b part338 chunk1148

theorem part340 : NatRange.Accepted ⟨0,100000000,500000000,1000000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .l part337 part339

theorem part341 : NatRange.Accepted ⟨0,100000000,0,1000000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .b part295 part340

theorem part342 : NatRange.Accepted ⟨0,50000000,0,250000000,10835937500,13253906250⟩ :=
  NatRange.Accepted.split .b chunk889 chunk1077

theorem part343 : NatRange.Accepted ⟨50000000,100000000,0,250000000,10835937500,13253906250⟩ :=
  NatRange.Accepted.split .b chunk1017 chunk1078

theorem part344 : NatRange.Accepted ⟨0,100000000,0,250000000,10835937500,13253906250⟩ :=
  NatRange.Accepted.split .t part342 part343

theorem part345 : NatRange.Accepted ⟨0,100000000,0,250000000,13253906250,15671875000⟩ :=
  NatRange.Accepted.split .t chunk350 chunk682

theorem part346 : NatRange.Accepted ⟨0,100000000,0,250000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .l part344 part345

theorem part347 : NatRange.Accepted ⟨0,100000000,250000000,500000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .l chunk890 chunk1165

theorem part348 : NatRange.Accepted ⟨0,100000000,0,500000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .b part346 part347

theorem part349 : NatRange.Accepted ⟨0,100000000,0,1000000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .b part348 chunk795

theorem part350 : NatRange.Accepted ⟨0,100000000,0,1000000000,6000000000,15671875000⟩ :=
  NatRange.Accepted.split .l part341 part349

theorem part351 : NatRange.Accepted ⟨0,100000000,1000000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t chunk1018 chunk351

theorem part352 : NatRange.Accepted ⟨0,100000000,1000000000,1250000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part351 chunk1195

theorem part353 : NatRange.Accepted ⟨0,100000000,1000000000,1500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part352 chunk959

theorem part354 : NatRange.Accepted ⟨0,100000000,1000000000,1500000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .l part353 chunk1215

theorem part355 : NatRange.Accepted ⟨0,100000000,1000000000,2000000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .b part354 chunk1149

theorem part356 : NatRange.Accepted ⟨0,100000000,1000000000,2000000000,6000000000,15671875000⟩ :=
  NatRange.Accepted.split .l part355 chunk1254

theorem part357 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,15671875000⟩ :=
  NatRange.Accepted.split .b part350 part356

theorem part358 : NatRange.Accepted ⟨0,50000000,0,250000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .l chunk1019 chunk1079

theorem part359 : NatRange.Accepted ⟨50000000,100000000,0,250000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .l chunk1020 chunk1117

theorem part360 : NatRange.Accepted ⟨0,100000000,0,250000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .t part358 part359

theorem part361 : NatRange.Accepted ⟨0,100000000,0,500000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .b part360 chunk1196

theorem part362 : NatRange.Accepted ⟨0,100000000,0,500000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .l part361 chunk796

theorem part363 : NatRange.Accepted ⟨0,100000000,0,1000000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .b part362 chunk1197

theorem part364 : NatRange.Accepted ⟨0,100000000,0,2000000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .b part363 chunk1280

theorem part365 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,25343750000⟩ :=
  NatRange.Accepted.split .l part357 part364

theorem part366 : NatRange.Accepted ⟨0,100000000,0,250000000,25343750000,35015625000⟩ :=
  NatRange.Accepted.split .t chunk565 chunk683

theorem part367 : NatRange.Accepted ⟨0,100000000,0,500000000,25343750000,35015625000⟩ :=
  NatRange.Accepted.split .b part366 chunk1231

theorem part368 : NatRange.Accepted ⟨0,100000000,0,500000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .l part367 chunk863

theorem part369 : NatRange.Accepted ⟨0,100000000,0,1000000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .b part368 chunk1255

theorem part370 : NatRange.Accepted ⟨0,100000000,0,2000000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .b part369 chunk1281

theorem part371 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,44687500000⟩ :=
  NatRange.Accepted.split .l part365 part370

theorem part372 : NatRange.Accepted ⟨0,100000000,0,250000000,44687500000,64031250000⟩ :=
  NatRange.Accepted.split .l chunk1021 chunk1022

theorem part373 : NatRange.Accepted ⟨0,100000000,0,500000000,44687500000,64031250000⟩ :=
  NatRange.Accepted.split .b part372 chunk1232

theorem part374 : NatRange.Accepted ⟨0,100000000,0,500000000,64031250000,83375000000⟩ :=
  NatRange.Accepted.split .b chunk797 chunk1256

theorem part375 : NatRange.Accepted ⟨0,100000000,0,500000000,44687500000,83375000000⟩ :=
  NatRange.Accepted.split .l part373 part374

theorem part376 : NatRange.Accepted ⟨0,100000000,0,1000000000,44687500000,83375000000⟩ :=
  NatRange.Accepted.split .b part375 chunk1271

theorem part377 : NatRange.Accepted ⟨0,100000000,0,2000000000,44687500000,83375000000⟩ :=
  NatRange.Accepted.split .b part376 chunk1272

theorem part378 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,83375000000⟩ :=
  NatRange.Accepted.split .l part371 part377

theorem part379 : NatRange.Accepted ⟨0,100000000,0,250000000,83375000000,122062500000⟩ :=
  NatRange.Accepted.split .l chunk891 chunk960

theorem part380 : NatRange.Accepted ⟨0,100000000,0,500000000,83375000000,122062500000⟩ :=
  NatRange.Accepted.split .b part379 chunk1257

theorem part381 : NatRange.Accepted ⟨0,100000000,0,250000000,122062500000,160750000000⟩ :=
  NatRange.Accepted.split .t chunk566 chunk567

theorem part382 : NatRange.Accepted ⟨0,100000000,0,500000000,122062500000,160750000000⟩ :=
  NatRange.Accepted.split .b part381 chunk1258

theorem part383 : NatRange.Accepted ⟨0,100000000,0,500000000,83375000000,160750000000⟩ :=
  NatRange.Accepted.split .l part380 part382

theorem part384 : NatRange.Accepted ⟨0,100000000,0,1000000000,83375000000,160750000000⟩ :=
  NatRange.Accepted.split .b part383 chunk1259

theorem part385 : NatRange.Accepted ⟨0,100000000,0,2000000000,83375000000,160750000000⟩ :=
  NatRange.Accepted.split .b part384 chunk1260

theorem part386 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,160750000000⟩ :=
  NatRange.Accepted.split .l part378 part385

theorem part387 : NatRange.Accepted ⟨0,100000000,0,250000000,160750000000,238125000000⟩ :=
  NatRange.Accepted.split .l chunk684 chunk685

theorem part388 : NatRange.Accepted ⟨0,100000000,0,500000000,160750000000,238125000000⟩ :=
  NatRange.Accepted.split .b part387 chunk1233

theorem part389 : NatRange.Accepted ⟨0,50000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .l chunk686 chunk687

theorem part390 : NatRange.Accepted ⟨50000000,100000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .l chunk688 chunk689

theorem part391 : NatRange.Accepted ⟨0,100000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .t part389 part390

theorem part392 : NatRange.Accepted ⟨0,100000000,0,500000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .b part391 chunk1234

theorem part393 : NatRange.Accepted ⟨0,100000000,0,500000000,160750000000,315500000000⟩ :=
  NatRange.Accepted.split .l part388 part392

theorem part394 : NatRange.Accepted ⟨0,100000000,0,1000000000,160750000000,315500000000⟩ :=
  NatRange.Accepted.split .b part393 chunk1235

theorem part395 : NatRange.Accepted ⟨0,100000000,0,2000000000,160750000000,315500000000⟩ :=
  NatRange.Accepted.split .b part394 chunk1216

theorem part396 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,315500000000⟩ :=
  NatRange.Accepted.split .l part386 part395

theorem part397 : NatRange.Accepted ⟨0,100000000,0,250000000,315500000000,392875000000⟩ :=
  NatRange.Accepted.split .t chunk455 chunk456

theorem part398 : NatRange.Accepted ⟨0,100000000,0,250000000,392875000000,470250000000⟩ :=
  NatRange.Accepted.split .t chunk457 chunk458

theorem part399 : NatRange.Accepted ⟨0,100000000,0,250000000,315500000000,470250000000⟩ :=
  NatRange.Accepted.split .l part397 part398

theorem part400 : NatRange.Accepted ⟨0,100000000,0,500000000,315500000000,470250000000⟩ :=
  NatRange.Accepted.split .b part399 chunk1198

theorem part401 : NatRange.Accepted ⟨0,50000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .l chunk459 chunk460

theorem part402 : NatRange.Accepted ⟨50000000,100000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .l chunk461 chunk462

theorem part403 : NatRange.Accepted ⟨0,100000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .t part401 part402

theorem part404 : NatRange.Accepted ⟨0,100000000,0,500000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .b part403 chunk1199

theorem part405 : NatRange.Accepted ⟨0,100000000,0,500000000,315500000000,625000000000⟩ :=
  NatRange.Accepted.split .l part400 part404

theorem part406 : NatRange.Accepted ⟨0,100000000,0,1000000000,315500000000,625000000000⟩ :=
  NatRange.Accepted.split .b part405 chunk1200

theorem part407 : NatRange.Accepted ⟨0,100000000,0,2000000000,315500000000,625000000000⟩ :=
  NatRange.Accepted.split .b part406 chunk1166

theorem part408 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,625000000000⟩ :=
  NatRange.Accepted.split .l part396 part407

theorem block0 : NatRange.Accepted ⟨0,100000000,0,2000000000,6000000000,625000000000⟩ := part408

theorem part409 : NatRange.Accepted ⟨100000000,125000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk1023 chunk260

theorem part410 : NatRange.Accepted ⟨125000000,150000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk1118 chunk690

theorem part411 : NatRange.Accepted ⟨100000000,150000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part409 part410

theorem part412 : NatRange.Accepted ⟨100000000,150000000,0,125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk160 chunk691

theorem part413 : NatRange.Accepted ⟨100000000,150000000,0,125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part411 part412

theorem part414 : NatRange.Accepted ⟨100000000,125000000,125000000,187500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk161 chunk798

theorem part415 : NatRange.Accepted ⟨100000000,112500000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk692 chunk463

theorem part416 : NatRange.Accepted ⟨112500000,125000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk693 chunk568

theorem part417 : NatRange.Accepted ⟨100000000,125000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part415 part416

theorem part418 : NatRange.Accepted ⟨100000000,125000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part417 chunk464

theorem part419 : NatRange.Accepted ⟨100000000,125000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part414 part418

theorem part420 : NatRange.Accepted ⟨125000000,150000000,125000000,187500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk465 chunk892

theorem part421 : NatRange.Accepted ⟨125000000,150000000,187500000,250000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk61 chunk162

theorem part422 : NatRange.Accepted ⟨125000000,150000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part421 chunk569

theorem part423 : NatRange.Accepted ⟨125000000,150000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part420 part422

theorem part424 : NatRange.Accepted ⟨100000000,150000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part419 part423

theorem part425 : NatRange.Accepted ⟨100000000,125000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk694 chunk352

theorem part426 : NatRange.Accepted ⟨125000000,150000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk893 chunk570

theorem part427 : NatRange.Accepted ⟨100000000,150000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part425 part426

theorem part428 : NatRange.Accepted ⟨100000000,150000000,125000000,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part424 part427

theorem part429 : NatRange.Accepted ⟨100000000,150000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part413 part428

theorem part430 : NatRange.Accepted ⟨150000000,175000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk1150 chunk799

theorem part431 : NatRange.Accepted ⟨150000000,200000000,0,125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part430 chunk353

theorem part432 : NatRange.Accepted ⟨150000000,200000000,0,125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part431 chunk800

theorem part433 : NatRange.Accepted ⟨150000000,175000000,125000000,187500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk695 chunk961

theorem part434 : NatRange.Accepted ⟨150000000,175000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk62 chunk696

theorem part435 : NatRange.Accepted ⟨150000000,175000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part433 part434

theorem part436 : NatRange.Accepted ⟨175000000,200000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk261 chunk801

theorem part437 : NatRange.Accepted ⟨175000000,200000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk163 part436

theorem part438 : NatRange.Accepted ⟨150000000,200000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part435 part437

theorem part439 : NatRange.Accepted ⟨150000000,175000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk962 chunk697

theorem part440 : NatRange.Accepted ⟨175000000,200000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk1024 chunk802

theorem part441 : NatRange.Accepted ⟨150000000,200000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part439 part440

theorem part442 : NatRange.Accepted ⟨150000000,200000000,125000000,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part438 part441

theorem part443 : NatRange.Accepted ⟨150000000,200000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part432 part442

theorem part444 : NatRange.Accepted ⟨100000000,200000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part429 part443

theorem part445 : NatRange.Accepted ⟨100000000,125000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk963 chunk1080

theorem part446 : NatRange.Accepted ⟨100000000,150000000,0,125000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part445 chunk354

theorem part447 : NatRange.Accepted ⟨100000000,125000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk355 chunk964

theorem part448 : NatRange.Accepted ⟨125000000,150000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk571 chunk1025

theorem part449 : NatRange.Accepted ⟨100000000,150000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part447 part448

theorem part450 : NatRange.Accepted ⟨100000000,150000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part446 part449

theorem part451 : NatRange.Accepted ⟨150000000,175000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk698 chunk1026

theorem part452 : NatRange.Accepted ⟨175000000,200000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk803 chunk1081

theorem part453 : NatRange.Accepted ⟨150000000,200000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part451 part452

theorem part454 : NatRange.Accepted ⟨150000000,200000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b chunk572 part453

theorem part455 : NatRange.Accepted ⟨100000000,200000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part450 part454

theorem part456 : NatRange.Accepted ⟨100000000,200000000,0,250000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part444 part455

theorem part457 : NatRange.Accepted ⟨100000000,112500000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk262 chunk164

theorem part458 : NatRange.Accepted ⟨112500000,125000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk356 chunk263

theorem part459 : NatRange.Accepted ⟨100000000,125000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part457 part458

theorem part460 : NatRange.Accepted ⟨100000000,125000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part459 chunk165

theorem part461 : NatRange.Accepted ⟨100000000,112500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk166 chunk167

theorem part462 : NatRange.Accepted ⟨112500000,125000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk168 chunk169

theorem part463 : NatRange.Accepted ⟨100000000,125000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part461 part462

theorem part464 : NatRange.Accepted ⟨100000000,125000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part463 chunk170

theorem part465 : NatRange.Accepted ⟨100000000,125000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part460 part464

theorem part466 : NatRange.Accepted ⟨125000000,137500000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk466 chunk264

theorem part467 : NatRange.Accepted ⟨137500000,150000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk467 chunk357

theorem part468 : NatRange.Accepted ⟨125000000,150000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part466 part467

theorem part469 : NatRange.Accepted ⟨125000000,150000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part468 chunk265

theorem part470 : NatRange.Accepted ⟨125000000,137500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk266 chunk171

theorem part471 : NatRange.Accepted ⟨137500000,150000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk267 chunk172

theorem part472 : NatRange.Accepted ⟨125000000,150000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part470 part471

theorem part473 : NatRange.Accepted ⟨125000000,150000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part472 chunk173

theorem part474 : NatRange.Accepted ⟨125000000,150000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part469 part473

theorem part475 : NatRange.Accepted ⟨100000000,150000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part465 part474

theorem part476 : NatRange.Accepted ⟨100000000,125000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk268 chunk269

theorem part477 : NatRange.Accepted ⟨125000000,150000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk358 chunk270

theorem part478 : NatRange.Accepted ⟨100000000,150000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part476 part477

theorem part479 : NatRange.Accepted ⟨100000000,150000000,250000000,375000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part475 part478

theorem part480 : NatRange.Accepted ⟨100000000,112500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk174 chunk271

theorem part481 : NatRange.Accepted ⟨112500000,125000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk175 chunk272

theorem part482 : NatRange.Accepted ⟨100000000,125000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part480 part481

theorem part483 : NatRange.Accepted ⟨100000000,125000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part482 chunk273

theorem part484 : NatRange.Accepted ⟨100000000,112500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk359 chunk468

theorem part485 : NatRange.Accepted ⟨112500000,125000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk274 chunk360

theorem part486 : NatRange.Accepted ⟨100000000,125000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part484 part485

theorem part487 : NatRange.Accepted ⟨100000000,125000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part486 chunk469

theorem part488 : NatRange.Accepted ⟨100000000,125000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part483 part487

theorem part489 : NatRange.Accepted ⟨125000000,137500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk176 chunk275

theorem part490 : NatRange.Accepted ⟨137500000,150000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk177 chunk178

theorem part491 : NatRange.Accepted ⟨125000000,150000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part489 part490

theorem part492 : NatRange.Accepted ⟨125000000,150000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part491 chunk179

theorem part493 : NatRange.Accepted ⟨125000000,137500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk276 chunk361

theorem part494 : NatRange.Accepted ⟨137500000,150000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk180 chunk277

theorem part495 : NatRange.Accepted ⟨125000000,150000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part493 part494

theorem part496 : NatRange.Accepted ⟨125000000,150000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part495 chunk362

theorem part497 : NatRange.Accepted ⟨125000000,150000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part492 part496

theorem part498 : NatRange.Accepted ⟨100000000,150000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part488 part497

theorem part499 : NatRange.Accepted ⟨100000000,125000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk470 chunk573

theorem part500 : NatRange.Accepted ⟨125000000,150000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk363 chunk471

theorem part501 : NatRange.Accepted ⟨100000000,150000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part499 part500

theorem part502 : NatRange.Accepted ⟨100000000,150000000,375000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part498 part501

theorem part503 : NatRange.Accepted ⟨100000000,150000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part479 part502

theorem part504 : NatRange.Accepted ⟨150000000,162500000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk574 chunk364

theorem part505 : NatRange.Accepted ⟨162500000,175000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk575 chunk472

theorem part506 : NatRange.Accepted ⟨150000000,175000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part504 part505

theorem part507 : NatRange.Accepted ⟨150000000,175000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part506 chunk365

theorem part508 : NatRange.Accepted ⟨150000000,162500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk278 chunk181

theorem part509 : NatRange.Accepted ⟨162500000,175000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk279 chunk182

theorem part510 : NatRange.Accepted ⟨150000000,175000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part508 part509

theorem part511 : NatRange.Accepted ⟨150000000,175000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part510 chunk183

theorem part512 : NatRange.Accepted ⟨150000000,175000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part507 part511

theorem part513 : NatRange.Accepted ⟨175000000,200000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk19 chunk20

theorem part514 : NatRange.Accepted ⟨175000000,200000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part513 chunk473

theorem part515 : NatRange.Accepted ⟨175000000,187500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk280 chunk184

theorem part516 : NatRange.Accepted ⟨187500000,200000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk281 chunk185

theorem part517 : NatRange.Accepted ⟨175000000,200000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part515 part516

theorem part518 : NatRange.Accepted ⟨175000000,200000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part517 chunk186

theorem part519 : NatRange.Accepted ⟨175000000,200000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part514 part518

theorem part520 : NatRange.Accepted ⟨150000000,200000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part512 part519

theorem part521 : NatRange.Accepted ⟨150000000,175000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk366 chunk282

theorem part522 : NatRange.Accepted ⟨175000000,200000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk474 chunk283

theorem part523 : NatRange.Accepted ⟨150000000,200000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part521 part522

theorem part524 : NatRange.Accepted ⟨150000000,200000000,250000000,375000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part520 part523

theorem part525 : NatRange.Accepted ⟨150000000,162500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk187 chunk188

theorem part526 : NatRange.Accepted ⟨162500000,175000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk103 chunk104

theorem part527 : NatRange.Accepted ⟨150000000,175000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part525 part526

theorem part528 : NatRange.Accepted ⟨150000000,175000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part527 chunk105

theorem part529 : NatRange.Accepted ⟨150000000,162500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk189 chunk190

theorem part530 : NatRange.Accepted ⟨162500000,175000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk106 chunk107

theorem part531 : NatRange.Accepted ⟨150000000,175000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part529 part530

theorem part532 : NatRange.Accepted ⟨150000000,175000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part531 chunk191

theorem part533 : NatRange.Accepted ⟨150000000,175000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part528 part532

theorem part534 : NatRange.Accepted ⟨175000000,187500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk108 chunk63

theorem part535 : NatRange.Accepted ⟨187500000,200000000,406250000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk367 chunk699

theorem part536 : NatRange.Accepted ⟨187500000,200000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk64 part535

theorem part537 : NatRange.Accepted ⟨175000000,200000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part534 part536

theorem part538 : NatRange.Accepted ⟨175000000,200000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part537 chunk21

theorem part539 : NatRange.Accepted ⟨175000000,187500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk22 chunk23

theorem part540 : NatRange.Accepted ⟨187500000,200000000,437500000,468750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk284 chunk700

theorem part541 : NatRange.Accepted ⟨187500000,200000000,468750000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk285 chunk576

theorem part542 : NatRange.Accepted ⟨187500000,200000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part540 part541

theorem part543 : NatRange.Accepted ⟨175000000,200000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part539 part542

theorem part544 : NatRange.Accepted ⟨175000000,200000000,437500000,500000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk368 chunk286

theorem part545 : NatRange.Accepted ⟨175000000,200000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part543 part544

theorem part546 : NatRange.Accepted ⟨175000000,200000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part538 part545

theorem part547 : NatRange.Accepted ⟨150000000,200000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part533 part546

theorem part548 : NatRange.Accepted ⟨150000000,175000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk287 chunk369

theorem part549 : NatRange.Accepted ⟨175000000,200000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk109 chunk110

theorem part550 : NatRange.Accepted ⟨150000000,200000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part548 part549

theorem part551 : NatRange.Accepted ⟨150000000,200000000,375000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part547 part550

theorem part552 : NatRange.Accepted ⟨150000000,200000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part524 part551

theorem part553 : NatRange.Accepted ⟨100000000,200000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part503 part552

theorem part554 : NatRange.Accepted ⟨100000000,125000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk475 chunk1027

theorem part555 : NatRange.Accepted ⟨125000000,150000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk476 chunk1028

theorem part556 : NatRange.Accepted ⟨100000000,150000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part554 part555

theorem part557 : NatRange.Accepted ⟨100000000,125000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk804 chunk1119

theorem part558 : NatRange.Accepted ⟨125000000,150000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk805 chunk1082

theorem part559 : NatRange.Accepted ⟨100000000,150000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part557 part558

theorem part560 : NatRange.Accepted ⟨100000000,150000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part556 part559

theorem part561 : NatRange.Accepted ⟨150000000,175000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk577 chunk1029

theorem part562 : NatRange.Accepted ⟨175000000,200000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk578 chunk1030

theorem part563 : NatRange.Accepted ⟨150000000,200000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part561 part562

theorem part564 : NatRange.Accepted ⟨150000000,175000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk701 chunk1083

theorem part565 : NatRange.Accepted ⟨175000000,200000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk702 chunk1084

theorem part566 : NatRange.Accepted ⟨150000000,200000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part564 part565

theorem part567 : NatRange.Accepted ⟨150000000,200000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part563 part566

theorem part568 : NatRange.Accepted ⟨100000000,200000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part560 part567

theorem part569 : NatRange.Accepted ⟨100000000,200000000,250000000,500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part553 part568

theorem part570 : NatRange.Accepted ⟨100000000,200000000,0,500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part456 part569

theorem part571 : NatRange.Accepted ⟨200000000,250000000,0,125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l chunk477 chunk1031

theorem part572 : NatRange.Accepted ⟨200000000,225000000,187500000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk370 chunk806

theorem part573 : NatRange.Accepted ⟨200000000,225000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk478 part572

theorem part574 : NatRange.Accepted ⟨200000000,250000000,125000000,250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part573 chunk965

theorem part575 : NatRange.Accepted ⟨200000000,250000000,125000000,250000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk65 chunk192

theorem part576 : NatRange.Accepted ⟨200000000,250000000,125000000,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part574 part575

theorem part577 : NatRange.Accepted ⟨200000000,250000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part571 part576

theorem part578 : NatRange.Accepted ⟨200000000,300000000,0,250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part577 chunk1284

theorem part579 : NatRange.Accepted ⟨200000000,225000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk895 chunk1085

theorem part580 : NatRange.Accepted ⟨200000000,250000000,125000000,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part579 chunk193

theorem part581 : NatRange.Accepted ⟨200000000,250000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b chunk894 part580

theorem part582 : NatRange.Accepted ⟨250000000,300000000,125000000,250000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t chunk371 chunk1120

theorem part583 : NatRange.Accepted ⟨250000000,300000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b chunk1032 part582

theorem part584 : NatRange.Accepted ⟨200000000,300000000,0,250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part581 part583

theorem part585 : NatRange.Accepted ⟨200000000,300000000,0,250000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part578 part584

theorem part586 : NatRange.Accepted ⟨200000000,225000000,250000000,312500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk66 chunk807

theorem part587 : NatRange.Accepted ⟨200000000,225000000,250000000,312500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part586 chunk479

theorem part588 : NatRange.Accepted ⟨200000000,212500000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk288 chunk111

theorem part589 : NatRange.Accepted ⟨200000000,225000000,312500000,375000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part588 chunk480

theorem part590 : NatRange.Accepted ⟨200000000,225000000,312500000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part589 chunk67

theorem part591 : NatRange.Accepted ⟨200000000,225000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part587 part590

theorem part592 : NatRange.Accepted ⟨200000000,250000000,250000000,375000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part591 chunk194

theorem part593 : NatRange.Accepted ⟨200000000,225000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk481 chunk195

theorem part594 : NatRange.Accepted ⟨225000000,250000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk482 chunk68

theorem part595 : NatRange.Accepted ⟨200000000,250000000,250000000,375000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part593 part594

theorem part596 : NatRange.Accepted ⟨200000000,250000000,250000000,375000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part592 part595

theorem part597 : NatRange.Accepted ⟨200000000,212500000,406250000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk289 chunk579

theorem part598 : NatRange.Accepted ⟨200000000,212500000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk24 part597

theorem part599 : NatRange.Accepted ⟨200000000,225000000,375000000,437500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part598 chunk196

theorem part600 : NatRange.Accepted ⟨200000000,225000000,375000000,437500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk290 chunk197

theorem part601 : NatRange.Accepted ⟨200000000,225000000,375000000,437500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part599 part600

theorem part602 : NatRange.Accepted ⟨200000000,212500000,437500000,468750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk198 chunk580

theorem part603 : NatRange.Accepted ⟨200000000,212500000,468750000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk112 chunk483

theorem part604 : NatRange.Accepted ⟨200000000,212500000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part602 part603

theorem part605 : NatRange.Accepted ⟨200000000,225000000,437500000,500000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part604 chunk69

theorem part606 : NatRange.Accepted ⟨200000000,225000000,437500000,500000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk199 chunk70

theorem part607 : NatRange.Accepted ⟨200000000,225000000,437500000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part605 part606

theorem part608 : NatRange.Accepted ⟨200000000,225000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part601 part607

theorem part609 : NatRange.Accepted ⟨225000000,250000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk703 chunk484

theorem part610 : NatRange.Accepted ⟨200000000,250000000,375000000,500000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part608 part609

theorem part611 : NatRange.Accepted ⟨200000000,225000000,437500000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk372 chunk200

theorem part612 : NatRange.Accepted ⟨200000000,225000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk25 part611

theorem part613 : NatRange.Accepted ⟨225000000,250000000,375000000,437500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk201 chunk966

theorem part614 : NatRange.Accepted ⟨225000000,250000000,437500000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk113 chunk896

theorem part615 : NatRange.Accepted ⟨225000000,250000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part613 part614

theorem part616 : NatRange.Accepted ⟨200000000,250000000,375000000,500000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part612 part615

theorem part617 : NatRange.Accepted ⟨200000000,250000000,375000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part610 part616

theorem part618 : NatRange.Accepted ⟨200000000,250000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part596 part617

theorem part619 : NatRange.Accepted ⟨200000000,300000000,250000000,500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part618 chunk1285

theorem part620 : NatRange.Accepted ⟨200000000,225000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk581 chunk1033

theorem part621 : NatRange.Accepted ⟨225000000,250000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk485 chunk1034

theorem part622 : NatRange.Accepted ⟨200000000,250000000,250000000,375000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part620 part621

theorem part623 : NatRange.Accepted ⟨200000000,225000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk486 chunk1035

theorem part624 : NatRange.Accepted ⟨225000000,250000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk291 chunk967

theorem part625 : NatRange.Accepted ⟨200000000,250000000,375000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part623 part624

theorem part626 : NatRange.Accepted ⟨200000000,250000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part622 part625

theorem part627 : NatRange.Accepted ⟨250000000,275000000,250000000,375000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .l chunk487 chunk1036

theorem part628 : NatRange.Accepted ⟨250000000,300000000,250000000,375000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t part627 chunk1037

theorem part629 : NatRange.Accepted ⟨250000000,275000000,375000000,500000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .l chunk202 chunk968

theorem part630 : NatRange.Accepted ⟨250000000,300000000,375000000,500000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t part629 chunk969

theorem part631 : NatRange.Accepted ⟨250000000,300000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part628 part630

theorem part632 : NatRange.Accepted ⟨200000000,300000000,250000000,500000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part626 part631

theorem part633 : NatRange.Accepted ⟨200000000,300000000,250000000,500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part619 part632

theorem part634 : NatRange.Accepted ⟨200000000,300000000,0,500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part585 part633

theorem part635 : NatRange.Accepted ⟨100000000,300000000,0,500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .t part570 part634

theorem part636 : NatRange.Accepted ⟨100000000,150000000,0,250000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk1038 chunk897

theorem part637 : NatRange.Accepted ⟨100000000,150000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part636 chunk869

theorem part638 : NatRange.Accepted ⟨150000000,200000000,0,250000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk1121 chunk970

theorem part639 : NatRange.Accepted ⟨150000000,200000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part638 chunk373

theorem part640 : NatRange.Accepted ⟨100000000,200000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part637 part639

theorem part641 : NatRange.Accepted ⟨100000000,150000000,250000000,500000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk971 chunk1086

theorem part642 : NatRange.Accepted ⟨100000000,150000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part641 chunk972

theorem part643 : NatRange.Accepted ⟨150000000,200000000,250000000,500000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk973 chunk1039

theorem part644 : NatRange.Accepted ⟨150000000,200000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part643 chunk974

theorem part645 : NatRange.Accepted ⟨100000000,200000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part642 part644

theorem part646 : NatRange.Accepted ⟨100000000,200000000,0,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .b part640 part645

theorem part647 : NatRange.Accepted ⟨200000000,250000000,0,250000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk1122 chunk975

theorem part648 : NatRange.Accepted ⟨200000000,250000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part647 chunk704

theorem part649 : NatRange.Accepted ⟨250000000,300000000,0,250000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk1151 chunk976

theorem part650 : NatRange.Accepted ⟨250000000,300000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part649 chunk898

theorem part651 : NatRange.Accepted ⟨200000000,300000000,0,250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part648 part650

theorem part652 : NatRange.Accepted ⟨200000000,250000000,250000000,500000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk899 chunk900

theorem part653 : NatRange.Accepted ⟨200000000,250000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part652 chunk901

theorem part654 : NatRange.Accepted ⟨250000000,300000000,250000000,500000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk808 chunk705

theorem part655 : NatRange.Accepted ⟨250000000,300000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part654 chunk809

theorem part656 : NatRange.Accepted ⟨200000000,300000000,250000000,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part653 part655

theorem part657 : NatRange.Accepted ⟨200000000,300000000,0,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .b part651 part656

theorem part658 : NatRange.Accepted ⟨100000000,300000000,0,500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part646 part657

theorem part659 : NatRange.Accepted ⟨100000000,300000000,0,500000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .l part635 part658

theorem part660 : NatRange.Accepted ⟨100000000,125000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk203 chunk71

theorem part661 : NatRange.Accepted ⟨100000000,125000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part660 chunk706

theorem part662 : NatRange.Accepted ⟨100000000,125000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk72 chunk810

theorem part663 : NatRange.Accepted ⟨100000000,125000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part661 part662

theorem part664 : NatRange.Accepted ⟨137500000,150000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk374 chunk375

theorem part665 : NatRange.Accepted ⟨125000000,150000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk26 part664

theorem part666 : NatRange.Accepted ⟨125000000,150000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part665 chunk488

theorem part667 : NatRange.Accepted ⟨125000000,150000000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk292 chunk114

theorem part668 : NatRange.Accepted ⟨125000000,150000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part667 chunk707

theorem part669 : NatRange.Accepted ⟨125000000,150000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part666 part668

theorem part670 : NatRange.Accepted ⟨100000000,150000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part663 part669

theorem part671 : NatRange.Accepted ⟨125000000,150000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk708 chunk811

theorem part672 : NatRange.Accepted ⟨100000000,150000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk204 part671

theorem part673 : NatRange.Accepted ⟨100000000,150000000,500000000,625000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part670 part672

theorem part674 : NatRange.Accepted ⟨100000000,125000000,625000000,687500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk376 chunk977

theorem part675 : NatRange.Accepted ⟨100000000,125000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part674 chunk115

theorem part676 : NatRange.Accepted ⟨125000000,150000000,625000000,687500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk73 chunk812

theorem part677 : NatRange.Accepted ⟨125000000,150000000,687500000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk377 chunk978

theorem part678 : NatRange.Accepted ⟨125000000,150000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part676 part677

theorem part679 : NatRange.Accepted ⟨100000000,150000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part675 part678

theorem part680 : NatRange.Accepted ⟨100000000,150000000,625000000,750000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk902 chunk709

theorem part681 : NatRange.Accepted ⟨100000000,150000000,625000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part679 part680

theorem part682 : NatRange.Accepted ⟨100000000,150000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part673 part681

theorem part683 : NatRange.Accepted ⟨150000000,162500000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk293 chunk294

theorem part684 : NatRange.Accepted ⟨162500000,175000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk116 chunk205

theorem part685 : NatRange.Accepted ⟨150000000,175000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part683 part684

theorem part686 : NatRange.Accepted ⟨150000000,175000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part685 chunk295

theorem part687 : NatRange.Accepted ⟨150000000,162500000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk378 chunk489

theorem part688 : NatRange.Accepted ⟨162500000,175000000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk206 chunk296

theorem part689 : NatRange.Accepted ⟨150000000,175000000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part687 part688

theorem part690 : NatRange.Accepted ⟨150000000,175000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part689 chunk490

theorem part691 : NatRange.Accepted ⟨150000000,175000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part686 part690

theorem part692 : NatRange.Accepted ⟨175000000,187500000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk27 chunk28

theorem part693 : NatRange.Accepted ⟨187500000,200000000,500000000,531250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk207 chunk582

theorem part694 : NatRange.Accepted ⟨187500000,200000000,531250000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk208 chunk583

theorem part695 : NatRange.Accepted ⟨187500000,200000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part693 part694

theorem part696 : NatRange.Accepted ⟨175000000,200000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part692 part695

theorem part697 : NatRange.Accepted ⟨175000000,200000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part696 chunk29

theorem part698 : NatRange.Accepted ⟨175000000,187500000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk74 chunk75

theorem part699 : NatRange.Accepted ⟨187500000,200000000,562500000,593750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk209 chunk584

theorem part700 : NatRange.Accepted ⟨187500000,200000000,593750000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk297 chunk710

theorem part701 : NatRange.Accepted ⟨187500000,200000000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part699 part700

theorem part702 : NatRange.Accepted ⟨175000000,200000000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part698 part701

theorem part703 : NatRange.Accepted ⟨175000000,200000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part702 chunk76

theorem part704 : NatRange.Accepted ⟨175000000,200000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part697 part703

theorem part705 : NatRange.Accepted ⟨150000000,200000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part691 part704

theorem part706 : NatRange.Accepted ⟨150000000,175000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk491 chunk711

theorem part707 : NatRange.Accepted ⟨175000000,200000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk210 chunk379

theorem part708 : NatRange.Accepted ⟨150000000,200000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part706 part707

theorem part709 : NatRange.Accepted ⟨150000000,200000000,500000000,625000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part705 part708

theorem part710 : NatRange.Accepted ⟨150000000,175000000,625000000,687500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk211 chunk30

theorem part711 : NatRange.Accepted ⟨150000000,175000000,625000000,687500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part710 chunk585

theorem part712 : NatRange.Accepted ⟨150000000,175000000,687500000,750000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk492 chunk298

theorem part713 : NatRange.Accepted ⟨150000000,175000000,687500000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part712 chunk813

theorem part714 : NatRange.Accepted ⟨150000000,175000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part711 part713

theorem part715 : NatRange.Accepted ⟨175000000,187500000,625000000,687500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk117 chunk212

theorem part716 : NatRange.Accepted ⟨187500000,200000000,625000000,656250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk299 chunk712

theorem part717 : NatRange.Accepted ⟨187500000,200000000,625000000,687500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part716 chunk31

theorem part718 : NatRange.Accepted ⟨175000000,200000000,625000000,687500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part715 part717

theorem part719 : NatRange.Accepted ⟨175000000,200000000,625000000,687500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part718 chunk213

theorem part720 : NatRange.Accepted ⟨187500000,200000000,687500000,750000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk118 chunk214

theorem part721 : NatRange.Accepted ⟨175000000,200000000,687500000,750000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk32 part720

theorem part722 : NatRange.Accepted ⟨175000000,200000000,687500000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part721 chunk493

theorem part723 : NatRange.Accepted ⟨175000000,200000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part719 part722

theorem part724 : NatRange.Accepted ⟨150000000,200000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part714 part723

theorem part725 : NatRange.Accepted ⟨175000000,200000000,625000000,750000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk494 chunk713

theorem part726 : NatRange.Accepted ⟨150000000,200000000,625000000,750000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk300 part725

theorem part727 : NatRange.Accepted ⟨150000000,200000000,625000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part724 part726

theorem part728 : NatRange.Accepted ⟨150000000,200000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part709 part727

theorem part729 : NatRange.Accepted ⟨100000000,200000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part682 part728

theorem part730 : NatRange.Accepted ⟨100000000,150000000,500000000,625000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t chunk714 chunk586

theorem part731 : NatRange.Accepted ⟨100000000,150000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part730 chunk814

theorem part732 : NatRange.Accepted ⟨175000000,200000000,500000000,625000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk815 chunk1123

theorem part733 : NatRange.Accepted ⟨150000000,200000000,500000000,625000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t chunk301 part732

theorem part734 : NatRange.Accepted ⟨150000000,200000000,625000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t chunk816 chunk587

theorem part735 : NatRange.Accepted ⟨150000000,200000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part733 part734

theorem part736 : NatRange.Accepted ⟨100000000,200000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part731 part735

theorem part737 : NatRange.Accepted ⟨100000000,200000000,500000000,750000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part729 part736

theorem part738 : NatRange.Accepted ⟨100000000,125000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk588 chunk817

theorem part739 : NatRange.Accepted ⟨125000000,150000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk77 chunk495

theorem part740 : NatRange.Accepted ⟨100000000,150000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part738 part739

theorem part741 : NatRange.Accepted ⟨100000000,150000000,750000000,875000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part740 chunk818

theorem part742 : NatRange.Accepted ⟨100000000,150000000,875000000,1000000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t chunk819 chunk496

theorem part743 : NatRange.Accepted ⟨100000000,150000000,875000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part742 chunk1087

theorem part744 : NatRange.Accepted ⟨100000000,150000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part741 part743

theorem part745 : NatRange.Accepted ⟨150000000,175000000,750000000,812500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk215 chunk903

theorem part746 : NatRange.Accepted ⟨150000000,175000000,812500000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk589 chunk1040

theorem part747 : NatRange.Accepted ⟨150000000,175000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part745 part746

theorem part748 : NatRange.Accepted ⟨175000000,200000000,750000000,812500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk302 chunk33

theorem part749 : NatRange.Accepted ⟨175000000,200000000,750000000,812500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part748 chunk715

theorem part750 : NatRange.Accepted ⟨175000000,200000000,812500000,875000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk590 chunk303

theorem part751 : NatRange.Accepted ⟨175000000,200000000,812500000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part750 chunk820

theorem part752 : NatRange.Accepted ⟨175000000,200000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part749 part751

theorem part753 : NatRange.Accepted ⟨150000000,200000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part747 part752

theorem part754 : NatRange.Accepted ⟨150000000,200000000,750000000,875000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk904 chunk591

theorem part755 : NatRange.Accepted ⟨150000000,200000000,750000000,875000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part753 part754

theorem part756 : NatRange.Accepted ⟨150000000,175000000,875000000,1000000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk304 chunk716

theorem part757 : NatRange.Accepted ⟨175000000,200000000,875000000,937500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk305 chunk979

theorem part758 : NatRange.Accepted ⟨175000000,200000000,875000000,1000000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part757 chunk34

theorem part759 : NatRange.Accepted ⟨150000000,200000000,875000000,1000000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part756 part758

theorem part760 : NatRange.Accepted ⟨150000000,200000000,875000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part759 chunk717

theorem part761 : NatRange.Accepted ⟨150000000,200000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part755 part760

theorem part762 : NatRange.Accepted ⟨100000000,200000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part744 part761

theorem part763 : NatRange.Accepted ⟨150000000,200000000,750000000,1000000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b chunk718 chunk1041

theorem part764 : NatRange.Accepted ⟨100000000,200000000,750000000,1000000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t chunk821 part763

theorem part765 : NatRange.Accepted ⟨100000000,200000000,750000000,1000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part762 part764

theorem part766 : NatRange.Accepted ⟨100000000,200000000,500000000,1000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part737 part765

theorem part767 : NatRange.Accepted ⟨200000000,212500000,500000000,531250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk78 chunk497

theorem part768 : NatRange.Accepted ⟨200000000,212500000,531250000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk79 chunk498

theorem part769 : NatRange.Accepted ⟨200000000,212500000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part767 part768

theorem part770 : NatRange.Accepted ⟨212500000,225000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk380 chunk381

theorem part771 : NatRange.Accepted ⟨200000000,225000000,500000000,562500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part769 part770

theorem part772 : NatRange.Accepted ⟨200000000,225000000,500000000,562500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk216 chunk35

theorem part773 : NatRange.Accepted ⟨200000000,225000000,500000000,562500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part771 part772

theorem part774 : NatRange.Accepted ⟨200000000,212500000,562500000,593750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk36 chunk499

theorem part775 : NatRange.Accepted ⟨200000000,212500000,593750000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk80 chunk500

theorem part776 : NatRange.Accepted ⟨200000000,212500000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part774 part775

theorem part777 : NatRange.Accepted ⟨212500000,225000000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk382 chunk383

theorem part778 : NatRange.Accepted ⟨200000000,225000000,562500000,625000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part776 part777

theorem part779 : NatRange.Accepted ⟨200000000,225000000,562500000,625000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk217 chunk37

theorem part780 : NatRange.Accepted ⟨200000000,225000000,562500000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part778 part779

theorem part781 : NatRange.Accepted ⟨200000000,225000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part773 part780

theorem part782 : NatRange.Accepted ⟨225000000,250000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk384 chunk385

theorem part783 : NatRange.Accepted ⟨200000000,250000000,500000000,625000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part781 part782

theorem part784 : NatRange.Accepted ⟨200000000,225000000,500000000,562500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk386 chunk218

theorem part785 : NatRange.Accepted ⟨200000000,225000000,562500000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk501 chunk306

theorem part786 : NatRange.Accepted ⟨200000000,225000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part784 part785

theorem part787 : NatRange.Accepted ⟨225000000,250000000,500000000,562500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk81 chunk905

theorem part788 : NatRange.Accepted ⟨225000000,250000000,562500000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk119 chunk906

theorem part789 : NatRange.Accepted ⟨225000000,250000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part787 part788

theorem part790 : NatRange.Accepted ⟨200000000,250000000,500000000,625000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part786 part789

theorem part791 : NatRange.Accepted ⟨200000000,250000000,500000000,625000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part783 part790

theorem part792 : NatRange.Accepted ⟨200000000,212500000,625000000,656250000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk82 chunk592

theorem part793 : NatRange.Accepted ⟨200000000,212500000,656250000,687500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk120 chunk593

theorem part794 : NatRange.Accepted ⟨200000000,212500000,625000000,687500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part792 part793

theorem part795 : NatRange.Accepted ⟨200000000,225000000,625000000,687500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part794 chunk38

theorem part796 : NatRange.Accepted ⟨200000000,225000000,625000000,687500000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk307 chunk121

theorem part797 : NatRange.Accepted ⟨200000000,225000000,625000000,687500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part795 part796

theorem part798 : NatRange.Accepted ⟨200000000,212500000,687500000,718750000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk219 chunk594

theorem part799 : NatRange.Accepted ⟨200000000,212500000,718750000,750000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .l chunk308 chunk719

theorem part800 : NatRange.Accepted ⟨200000000,212500000,687500000,750000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b part798 part799

theorem part801 : NatRange.Accepted ⟨200000000,225000000,687500000,750000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part800 chunk220

theorem part802 : NatRange.Accepted ⟨200000000,225000000,687500000,750000000,6302246093,6604492187⟩ :=
  NatRange.Accepted.split .t chunk502 chunk309

theorem part803 : NatRange.Accepted ⟨200000000,225000000,687500000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part801 part802

theorem part804 : NatRange.Accepted ⟨200000000,225000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part797 part803

theorem part805 : NatRange.Accepted ⟨225000000,250000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk503 chunk504

theorem part806 : NatRange.Accepted ⟨200000000,250000000,625000000,750000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part804 part805

theorem part807 : NatRange.Accepted ⟨200000000,225000000,625000000,750000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk122 chunk310

theorem part808 : NatRange.Accepted ⟨225000000,250000000,625000000,687500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk221 chunk907

theorem part809 : NatRange.Accepted ⟨225000000,250000000,687500000,750000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk311 chunk980

theorem part810 : NatRange.Accepted ⟨225000000,250000000,625000000,750000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part808 part809

theorem part811 : NatRange.Accepted ⟨200000000,250000000,625000000,750000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part807 part810

theorem part812 : NatRange.Accepted ⟨200000000,250000000,625000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part806 part811

theorem part813 : NatRange.Accepted ⟨200000000,250000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part791 part812

theorem part814 : NatRange.Accepted ⟨200000000,300000000,500000000,750000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part813 chunk1286

theorem part815 : NatRange.Accepted ⟨200000000,225000000,500000000,625000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk720 chunk1088

theorem part816 : NatRange.Accepted ⟨225000000,250000000,500000000,625000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk387 chunk1042

theorem part817 : NatRange.Accepted ⟨200000000,250000000,500000000,625000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part815 part816

theorem part818 : NatRange.Accepted ⟨225000000,250000000,625000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .l chunk595 chunk1089

theorem part819 : NatRange.Accepted ⟨200000000,250000000,625000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t chunk222 part818

theorem part820 : NatRange.Accepted ⟨200000000,250000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part817 part819

theorem part821 : NatRange.Accepted ⟨250000000,275000000,500000000,625000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .l chunk223 chunk981

theorem part822 : NatRange.Accepted ⟨250000000,300000000,500000000,625000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t part821 chunk982

theorem part823 : NatRange.Accepted ⟨250000000,275000000,625000000,750000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .l chunk312 chunk1043

theorem part824 : NatRange.Accepted ⟨250000000,300000000,625000000,750000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t part823 chunk1044

theorem part825 : NatRange.Accepted ⟨250000000,300000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part822 part824

theorem part826 : NatRange.Accepted ⟨200000000,300000000,500000000,750000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part820 part825

theorem part827 : NatRange.Accepted ⟨200000000,300000000,500000000,750000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part814 part826

theorem part828 : NatRange.Accepted ⟨200000000,212500000,750000000,812500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk39 chunk123

theorem part829 : NatRange.Accepted ⟨200000000,225000000,750000000,812500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part828 chunk388

theorem part830 : NatRange.Accepted ⟨200000000,225000000,750000000,812500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part829 chunk124

theorem part831 : NatRange.Accepted ⟨200000000,212500000,812500000,875000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .b chunk313 chunk389

theorem part832 : NatRange.Accepted ⟨200000000,225000000,812500000,875000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t part831 chunk596

theorem part833 : NatRange.Accepted ⟨200000000,225000000,812500000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part832 chunk390

theorem part834 : NatRange.Accepted ⟨200000000,225000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part830 part833

theorem part835 : NatRange.Accepted ⟨200000000,250000000,750000000,875000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part834 chunk224

theorem part836 : NatRange.Accepted ⟨200000000,225000000,750000000,875000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk505 chunk721

theorem part837 : NatRange.Accepted ⟨225000000,250000000,750000000,812500000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk506 chunk1045

theorem part838 : NatRange.Accepted ⟨225000000,250000000,750000000,875000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b part837 chunk125

theorem part839 : NatRange.Accepted ⟨200000000,250000000,750000000,875000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t part836 part838

theorem part840 : NatRange.Accepted ⟨200000000,250000000,750000000,875000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part835 part839

theorem part841 : NatRange.Accepted ⟨200000000,225000000,875000000,937500000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk314 chunk722

theorem part842 : NatRange.Accepted ⟨200000000,225000000,875000000,937500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part841 chunk597

theorem part843 : NatRange.Accepted ⟨200000000,225000000,937500000,1000000000,6000000000,6302246093⟩ :=
  NatRange.Accepted.split .t chunk598 chunk908

theorem part844 : NatRange.Accepted ⟨200000000,225000000,937500000,1000000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l part843 chunk822

theorem part845 : NatRange.Accepted ⟨200000000,225000000,875000000,1000000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part842 part844

theorem part846 : NatRange.Accepted ⟨200000000,250000000,875000000,1000000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part845 chunk599

theorem part847 : NatRange.Accepted ⟨225000000,250000000,875000000,1000000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .b chunk391 chunk723

theorem part848 : NatRange.Accepted ⟨200000000,250000000,875000000,1000000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk600 part847

theorem part849 : NatRange.Accepted ⟨200000000,250000000,875000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part846 part848

theorem part850 : NatRange.Accepted ⟨200000000,250000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part840 part849

theorem part851 : NatRange.Accepted ⟨200000000,300000000,750000000,1000000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part850 chunk1287

theorem part852 : NatRange.Accepted ⟨200000000,250000000,750000000,875000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t chunk724 chunk225

theorem part853 : NatRange.Accepted ⟨200000000,250000000,750000000,1000000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part852 chunk392

theorem part854 : NatRange.Accepted ⟨250000000,275000000,750000000,875000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .l chunk725 chunk1090

theorem part855 : NatRange.Accepted ⟨250000000,300000000,750000000,875000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t part854 chunk1091

theorem part856 : NatRange.Accepted ⟨250000000,300000000,875000000,1000000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t chunk393 chunk1124

theorem part857 : NatRange.Accepted ⟨250000000,300000000,750000000,1000000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part855 part856

theorem part858 : NatRange.Accepted ⟨200000000,300000000,750000000,1000000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t part853 part857

theorem part859 : NatRange.Accepted ⟨200000000,300000000,750000000,1000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part851 part858

theorem part860 : NatRange.Accepted ⟨200000000,300000000,500000000,1000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part827 part859

theorem part861 : NatRange.Accepted ⟨100000000,300000000,500000000,1000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .t part766 part860

theorem part862 : NatRange.Accepted ⟨150000000,200000000,500000000,750000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l chunk909 chunk1167

theorem part863 : NatRange.Accepted ⟨100000000,200000000,500000000,750000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t chunk859 part862

theorem part864 : NatRange.Accepted ⟨100000000,200000000,500000000,1000000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .b part863 chunk726

theorem part865 : NatRange.Accepted ⟨200000000,250000000,500000000,750000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l chunk507 chunk1125

theorem part866 : NatRange.Accepted ⟨250000000,300000000,500000000,750000000,8417968750,9626953125⟩ :=
  NatRange.Accepted.split .b chunk727 chunk910

theorem part867 : NatRange.Accepted ⟨250000000,300000000,500000000,750000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l part866 chunk1046

theorem part868 : NatRange.Accepted ⟨200000000,300000000,500000000,750000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part865 part867

theorem part869 : NatRange.Accepted ⟨250000000,300000000,750000000,1000000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .l chunk728 chunk1152

theorem part870 : NatRange.Accepted ⟨200000000,300000000,750000000,1000000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t chunk601 part869

theorem part871 : NatRange.Accepted ⟨200000000,300000000,500000000,1000000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .b part868 part870

theorem part872 : NatRange.Accepted ⟨100000000,300000000,500000000,1000000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t part864 part871

theorem part873 : NatRange.Accepted ⟨100000000,300000000,500000000,1000000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .l part861 part872

theorem part874 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .b part659 part873

theorem part875 : NatRange.Accepted ⟨100000000,150000000,0,250000000,10835937500,13253906250⟩ :=
  NatRange.Accepted.split .b chunk1092 chunk1126

theorem part876 : NatRange.Accepted ⟨100000000,200000000,0,250000000,10835937500,13253906250⟩ :=
  NatRange.Accepted.split .t part875 chunk864

theorem part877 : NatRange.Accepted ⟨100000000,200000000,0,250000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .l part876 chunk823

theorem part878 : NatRange.Accepted ⟨100000000,200000000,250000000,500000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .l chunk824 chunk1168

theorem part879 : NatRange.Accepted ⟨100000000,200000000,0,500000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .b part877 part878

theorem part880 : NatRange.Accepted ⟨200000000,300000000,0,250000000,10835937500,13253906250⟩ :=
  NatRange.Accepted.split .t chunk394 chunk602

theorem part881 : NatRange.Accepted ⟨200000000,300000000,0,250000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .l part880 chunk983

theorem part882 : NatRange.Accepted ⟨200000000,300000000,250000000,500000000,10835937500,13253906250⟩ :=
  NatRange.Accepted.split .t chunk984 chunk911

theorem part883 : NatRange.Accepted ⟨200000000,300000000,250000000,500000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .l part882 chunk1153

theorem part884 : NatRange.Accepted ⟨200000000,300000000,0,500000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .b part881 part883

theorem part885 : NatRange.Accepted ⟨100000000,300000000,0,500000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .t part879 part884

theorem part886 : NatRange.Accepted ⟨100000000,200000000,500000000,1000000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .b chunk985 chunk1201

theorem part887 : NatRange.Accepted ⟨200000000,300000000,500000000,1000000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .b chunk860 chunk1047

theorem part888 : NatRange.Accepted ⟨100000000,300000000,500000000,1000000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .t part886 part887

theorem part889 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,10835937500,15671875000⟩ :=
  NatRange.Accepted.split .b part885 part888

theorem part890 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,6000000000,15671875000⟩ :=
  NatRange.Accepted.split .l part874 part889

theorem part891 : NatRange.Accepted ⟨100000000,150000000,1000000000,1125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l chunk825 chunk1169

theorem part892 : NatRange.Accepted ⟨100000000,150000000,1000000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part891 chunk986

theorem part893 : NatRange.Accepted ⟨175000000,200000000,1000000000,1125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b chunk508 chunk826

theorem part894 : NatRange.Accepted ⟨150000000,200000000,1000000000,1125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t chunk729 part893

theorem part895 : NatRange.Accepted ⟨150000000,200000000,1000000000,1125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part894 chunk1048

theorem part896 : NatRange.Accepted ⟨150000000,200000000,1125000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l chunk603 chunk1154

theorem part897 : NatRange.Accepted ⟨150000000,200000000,1000000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part895 part896

theorem part898 : NatRange.Accepted ⟨100000000,200000000,1000000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part892 part897

theorem part899 : NatRange.Accepted ⟨100000000,200000000,1000000000,1250000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part898 chunk912

theorem part900 : NatRange.Accepted ⟨150000000,200000000,1250000000,1500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b chunk827 chunk1155

theorem part901 : NatRange.Accepted ⟨100000000,200000000,1250000000,1500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t chunk1127 part900

theorem part902 : NatRange.Accepted ⟨100000000,200000000,1250000000,1500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part901 chunk1236

theorem part903 : NatRange.Accepted ⟨100000000,200000000,1000000000,1500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part899 part902

theorem part904 : NatRange.Accepted ⟨200000000,225000000,1000000000,1062500000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .l chunk315 chunk987

theorem part905 : NatRange.Accepted ⟨200000000,225000000,1000000000,1125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .b part904 chunk126

theorem part906 : NatRange.Accepted ⟨200000000,250000000,1000000000,1125000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t part905 chunk988

theorem part907 : NatRange.Accepted ⟨200000000,250000000,1000000000,1125000000,6604492187,7208984375⟩ :=
  NatRange.Accepted.split .t chunk1049 chunk730

theorem part908 : NatRange.Accepted ⟨200000000,250000000,1000000000,1125000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part906 part907

theorem part909 : NatRange.Accepted ⟨200000000,250000000,1125000000,1250000000,6000000000,6604492187⟩ :=
  NatRange.Accepted.split .t chunk316 chunk1128

theorem part910 : NatRange.Accepted ⟨200000000,250000000,1125000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l part909 chunk989

theorem part911 : NatRange.Accepted ⟨200000000,250000000,1000000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part908 part910

theorem part912 : NatRange.Accepted ⟨200000000,300000000,1000000000,1250000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part911 chunk1288

theorem part913 : NatRange.Accepted ⟨250000000,300000000,1000000000,1125000000,7250000000,8417968750⟩ :=
  NatRange.Accepted.split .t chunk913 chunk1170

theorem part914 : NatRange.Accepted ⟨250000000,300000000,1000000000,1250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .b part913 chunk828

theorem part915 : NatRange.Accepted ⟨200000000,300000000,1000000000,1250000000,7208984375,8417968750⟩ :=
  NatRange.Accepted.split .t chunk604 part914

theorem part916 : NatRange.Accepted ⟨200000000,300000000,1000000000,1250000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part912 part915

theorem part917 : NatRange.Accepted ⟨200000000,250000000,1250000000,1375000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .l chunk861 chunk1156

theorem part918 : NatRange.Accepted ⟨200000000,250000000,1250000000,1500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .b part917 chunk605

theorem part919 : NatRange.Accepted ⟨200000000,300000000,1250000000,1500000000,6000000000,7208984375⟩ :=
  NatRange.Accepted.split .t part918 chunk1289

theorem part920 : NatRange.Accepted ⟨200000000,300000000,1250000000,1500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .l part919 chunk990

theorem part921 : NatRange.Accepted ⟨200000000,300000000,1000000000,1500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b part916 part920

theorem part922 : NatRange.Accepted ⟨100000000,300000000,1000000000,1500000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .t part903 part921

theorem part923 : NatRange.Accepted ⟨200000000,300000000,1000000000,1250000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t chunk1130 chunk914

theorem part924 : NatRange.Accepted ⟨200000000,300000000,1000000000,1500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .b part923 chunk1217

theorem part925 : NatRange.Accepted ⟨100000000,300000000,1000000000,1500000000,8417968750,10835937500⟩ :=
  NatRange.Accepted.split .t chunk1129 part924

theorem part926 : NatRange.Accepted ⟨100000000,300000000,1000000000,1500000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .l part922 part925

theorem part927 : NatRange.Accepted ⟨200000000,300000000,1500000000,2000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .b chunk1005 chunk1131

theorem part928 : NatRange.Accepted ⟨100000000,300000000,1500000000,2000000000,6000000000,8417968750⟩ :=
  NatRange.Accepted.split .t chunk991 part927

theorem part929 : NatRange.Accepted ⟨100000000,300000000,1500000000,2000000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .l part928 chunk1273

theorem part930 : NatRange.Accepted ⟨100000000,300000000,1000000000,2000000000,6000000000,10835937500⟩ :=
  NatRange.Accepted.split .b part926 part929

theorem part931 : NatRange.Accepted ⟨100000000,300000000,1000000000,2000000000,6000000000,15671875000⟩ :=
  NatRange.Accepted.split .l part930 chunk1072

theorem part932 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,15671875000⟩ :=
  NatRange.Accepted.split .b part890 part931

theorem part933 : NatRange.Accepted ⟨100000000,200000000,0,250000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .t chunk606 chunk731

theorem part934 : NatRange.Accepted ⟨100000000,200000000,0,500000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .b part933 chunk1171

theorem part935 : NatRange.Accepted ⟨100000000,200000000,0,500000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .l part934 chunk870

theorem part936 : NatRange.Accepted ⟨200000000,300000000,0,250000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .t chunk829 chunk830

theorem part937 : NatRange.Accepted ⟨200000000,300000000,0,500000000,15671875000,20507812500⟩ :=
  NatRange.Accepted.split .b part936 chunk1157

theorem part938 : NatRange.Accepted ⟨200000000,300000000,0,500000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .l part937 chunk867

theorem part939 : NatRange.Accepted ⟨100000000,300000000,0,500000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .t part935 part938

theorem part940 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .b part939 chunk992

theorem part941 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,15671875000,25343750000⟩ :=
  NatRange.Accepted.split .b part940 chunk1274

theorem part942 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,25343750000⟩ :=
  NatRange.Accepted.split .l part932 part941

theorem part943 : NatRange.Accepted ⟨100000000,200000000,0,250000000,25343750000,35015625000⟩ :=
  NatRange.Accepted.split .t chunk732 chunk831

theorem part944 : NatRange.Accepted ⟨100000000,200000000,0,500000000,25343750000,35015625000⟩ :=
  NatRange.Accepted.split .b part943 chunk1218

theorem part945 : NatRange.Accepted ⟨100000000,200000000,0,500000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .l part944 chunk865

theorem part946 : NatRange.Accepted ⟨200000000,300000000,0,500000000,25343750000,35015625000⟩ :=
  NatRange.Accepted.split .b chunk733 chunk1219

theorem part947 : NatRange.Accepted ⟨200000000,300000000,0,500000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .l part946 chunk832

theorem part948 : NatRange.Accepted ⟨100000000,300000000,0,500000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .t part945 part947

theorem part949 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .b part948 chunk1220

theorem part950 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,25343750000,44687500000⟩ :=
  NatRange.Accepted.split .b part949 chunk1282

theorem part951 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,44687500000⟩ :=
  NatRange.Accepted.split .l part942 part950

theorem part952 : NatRange.Accepted ⟨100000000,200000000,0,250000000,44687500000,64031250000⟩ :=
  NatRange.Accepted.split .l chunk1050 chunk1093

theorem part953 : NatRange.Accepted ⟨100000000,200000000,0,500000000,44687500000,64031250000⟩ :=
  NatRange.Accepted.split .b part952 chunk1237

theorem part954 : NatRange.Accepted ⟨200000000,300000000,0,250000000,44687500000,64031250000⟩ :=
  NatRange.Accepted.split .l chunk1051 chunk1052

theorem part955 : NatRange.Accepted ⟨200000000,300000000,0,500000000,44687500000,64031250000⟩ :=
  NatRange.Accepted.split .b part954 chunk1221

theorem part956 : NatRange.Accepted ⟨100000000,300000000,0,500000000,44687500000,64031250000⟩ :=
  NatRange.Accepted.split .t part953 part955

theorem part957 : NatRange.Accepted ⟨100000000,200000000,0,500000000,64031250000,83375000000⟩ :=
  NatRange.Accepted.split .b chunk833 chunk1261

theorem part958 : NatRange.Accepted ⟨200000000,300000000,0,500000000,64031250000,83375000000⟩ :=
  NatRange.Accepted.split .b chunk834 chunk1262

theorem part959 : NatRange.Accepted ⟨100000000,300000000,0,500000000,64031250000,83375000000⟩ :=
  NatRange.Accepted.split .t part957 part958

theorem part960 : NatRange.Accepted ⟨100000000,300000000,0,500000000,44687500000,83375000000⟩ :=
  NatRange.Accepted.split .l part956 part959

theorem part961 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,44687500000,83375000000⟩ :=
  NatRange.Accepted.split .b part960 chunk1275

theorem part962 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,44687500000,83375000000⟩ :=
  NatRange.Accepted.split .b part961 chunk1276

theorem part963 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,83375000000⟩ :=
  NatRange.Accepted.split .l part951 part962

theorem part964 : NatRange.Accepted ⟨100000000,200000000,0,250000000,83375000000,122062500000⟩ :=
  NatRange.Accepted.split .l chunk915 chunk916

theorem part965 : NatRange.Accepted ⟨100000000,200000000,0,500000000,83375000000,122062500000⟩ :=
  NatRange.Accepted.split .b part964 chunk1263

theorem part966 : NatRange.Accepted ⟨200000000,300000000,0,250000000,83375000000,122062500000⟩ :=
  NatRange.Accepted.split .l chunk917 chunk918

theorem part967 : NatRange.Accepted ⟨200000000,300000000,0,500000000,83375000000,122062500000⟩ :=
  NatRange.Accepted.split .b part966 chunk1238

theorem part968 : NatRange.Accepted ⟨100000000,300000000,0,500000000,83375000000,122062500000⟩ :=
  NatRange.Accepted.split .t part965 part967

theorem part969 : NatRange.Accepted ⟨100000000,200000000,0,250000000,122062500000,160750000000⟩ :=
  NatRange.Accepted.split .t chunk607 chunk608

theorem part970 : NatRange.Accepted ⟨100000000,200000000,0,500000000,122062500000,160750000000⟩ :=
  NatRange.Accepted.split .b part969 chunk1264

theorem part971 : NatRange.Accepted ⟨200000000,300000000,0,250000000,122062500000,160750000000⟩ :=
  NatRange.Accepted.split .t chunk609 chunk610

theorem part972 : NatRange.Accepted ⟨200000000,300000000,0,500000000,122062500000,160750000000⟩ :=
  NatRange.Accepted.split .b part971 chunk1265

theorem part973 : NatRange.Accepted ⟨100000000,300000000,0,500000000,122062500000,160750000000⟩ :=
  NatRange.Accepted.split .t part970 part972

theorem part974 : NatRange.Accepted ⟨100000000,300000000,0,500000000,83375000000,160750000000⟩ :=
  NatRange.Accepted.split .l part968 part973

theorem part975 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,83375000000,160750000000⟩ :=
  NatRange.Accepted.split .b part974 chunk1266

theorem part976 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,83375000000,160750000000⟩ :=
  NatRange.Accepted.split .b part975 chunk1267

theorem part977 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,160750000000⟩ :=
  NatRange.Accepted.split .l part963 part976

theorem part978 : NatRange.Accepted ⟨100000000,200000000,0,250000000,160750000000,238125000000⟩ :=
  NatRange.Accepted.split .l chunk734 chunk735

theorem part979 : NatRange.Accepted ⟨100000000,200000000,0,500000000,160750000000,238125000000⟩ :=
  NatRange.Accepted.split .b part978 chunk1239

theorem part980 : NatRange.Accepted ⟨200000000,300000000,0,250000000,160750000000,199437500000⟩ :=
  NatRange.Accepted.split .t chunk736 chunk737

theorem part981 : NatRange.Accepted ⟨200000000,300000000,0,250000000,160750000000,238125000000⟩ :=
  NatRange.Accepted.split .l part980 chunk738

theorem part982 : NatRange.Accepted ⟨200000000,300000000,0,500000000,160750000000,238125000000⟩ :=
  NatRange.Accepted.split .b part981 chunk1240

theorem part983 : NatRange.Accepted ⟨100000000,300000000,0,500000000,160750000000,238125000000⟩ :=
  NatRange.Accepted.split .t part979 part982

theorem part984 : NatRange.Accepted ⟨100000000,150000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .l chunk739 chunk740

theorem part985 : NatRange.Accepted ⟨150000000,200000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .l chunk741 chunk742

theorem part986 : NatRange.Accepted ⟨100000000,200000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .t part984 part985

theorem part987 : NatRange.Accepted ⟨100000000,200000000,0,500000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .b part986 chunk1241

theorem part988 : NatRange.Accepted ⟨200000000,250000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .l chunk743 chunk744

theorem part989 : NatRange.Accepted ⟨250000000,300000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .l chunk745 chunk746

theorem part990 : NatRange.Accepted ⟨200000000,300000000,0,250000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .t part988 part989

theorem part991 : NatRange.Accepted ⟨200000000,300000000,0,500000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .b part990 chunk1222

theorem part992 : NatRange.Accepted ⟨100000000,300000000,0,500000000,238125000000,315500000000⟩ :=
  NatRange.Accepted.split .t part987 part991

theorem part993 : NatRange.Accepted ⟨100000000,300000000,0,500000000,160750000000,315500000000⟩ :=
  NatRange.Accepted.split .l part983 part992

theorem part994 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,160750000000,315500000000⟩ :=
  NatRange.Accepted.split .b part993 chunk1242

theorem part995 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,160750000000,315500000000⟩ :=
  NatRange.Accepted.split .b part994 chunk1223

theorem part996 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,315500000000⟩ :=
  NatRange.Accepted.split .l part977 part995

theorem part997 : NatRange.Accepted ⟨100000000,200000000,0,250000000,315500000000,392875000000⟩ :=
  NatRange.Accepted.split .t chunk509 chunk395

theorem part998 : NatRange.Accepted ⟨100000000,200000000,0,250000000,392875000000,470250000000⟩ :=
  NatRange.Accepted.split .t chunk510 chunk511

theorem part999 : NatRange.Accepted ⟨100000000,200000000,0,250000000,315500000000,470250000000⟩ :=
  NatRange.Accepted.split .l part997 part998

theorem part1000 : NatRange.Accepted ⟨100000000,200000000,0,500000000,315500000000,470250000000⟩ :=
  NatRange.Accepted.split .b part999 chunk1202

theorem part1001 : NatRange.Accepted ⟨200000000,300000000,0,250000000,315500000000,392875000000⟩ :=
  NatRange.Accepted.split .t chunk396 chunk397

theorem part1002 : NatRange.Accepted ⟨200000000,300000000,0,250000000,392875000000,470250000000⟩ :=
  NatRange.Accepted.split .t chunk398 chunk399

theorem part1003 : NatRange.Accepted ⟨200000000,300000000,0,250000000,315500000000,470250000000⟩ :=
  NatRange.Accepted.split .l part1001 part1002

theorem part1004 : NatRange.Accepted ⟨200000000,300000000,0,500000000,315500000000,470250000000⟩ :=
  NatRange.Accepted.split .b part1003 chunk1203

theorem part1005 : NatRange.Accepted ⟨100000000,300000000,0,500000000,315500000000,470250000000⟩ :=
  NatRange.Accepted.split .t part1000 part1004

theorem part1006 : NatRange.Accepted ⟨100000000,150000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .l chunk512 chunk513

theorem part1007 : NatRange.Accepted ⟨150000000,200000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .l chunk514 chunk400

theorem part1008 : NatRange.Accepted ⟨100000000,200000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .t part1006 part1007

theorem part1009 : NatRange.Accepted ⟨100000000,200000000,0,500000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1008 chunk1204

theorem part1010 : NatRange.Accepted ⟨200000000,250000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .l chunk401 chunk402

theorem part1011 : NatRange.Accepted ⟨250000000,300000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .l chunk403 chunk404

theorem part1012 : NatRange.Accepted ⟨200000000,300000000,0,250000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .t part1010 part1011

theorem part1013 : NatRange.Accepted ⟨200000000,300000000,0,500000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1012 chunk1205

theorem part1014 : NatRange.Accepted ⟨100000000,300000000,0,500000000,470250000000,625000000000⟩ :=
  NatRange.Accepted.split .t part1009 part1013

theorem part1015 : NatRange.Accepted ⟨100000000,300000000,0,500000000,315500000000,625000000000⟩ :=
  NatRange.Accepted.split .l part1005 part1014

theorem part1016 : NatRange.Accepted ⟨100000000,300000000,0,1000000000,315500000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1015 chunk1206

theorem part1017 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,315500000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1016 chunk1172

theorem part1018 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,625000000000⟩ :=
  NatRange.Accepted.split .l part996 part1017

theorem block1 : NatRange.Accepted ⟨100000000,300000000,0,2000000000,6000000000,625000000000⟩ := part1018

theorem part1019 : NatRange.Accepted ⟨300000000,350000000,125000000,250000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t chunk405 chunk1094

theorem part1020 : NatRange.Accepted ⟨300000000,350000000,0,250000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .b chunk919 part1019

theorem part1021 : NatRange.Accepted ⟨300000000,350000000,0,250000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .b chunk1132 chunk993

theorem part1022 : NatRange.Accepted ⟨300000000,350000000,0,250000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .l part1020 part1021

theorem part1023 : NatRange.Accepted ⟨350000000,400000000,0,250000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b chunk1133 chunk920

theorem part1024 : NatRange.Accepted ⟨300000000,400000000,0,250000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .t part1022 part1023

theorem part1025 : NatRange.Accepted ⟨300000000,325000000,250000000,375000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l chunk515 chunk994

theorem part1026 : NatRange.Accepted ⟨300000000,350000000,250000000,375000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1025 chunk995

theorem part1027 : NatRange.Accepted ⟨300000000,325000000,375000000,500000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .b chunk747 chunk611

theorem part1028 : NatRange.Accepted ⟨300000000,325000000,375000000,500000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l part1027 chunk921

theorem part1029 : NatRange.Accepted ⟨300000000,350000000,375000000,500000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1028 chunk748

theorem part1030 : NatRange.Accepted ⟨300000000,350000000,250000000,500000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .b part1026 part1029

theorem part1031 : NatRange.Accepted ⟨300000000,350000000,250000000,500000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .b chunk749 chunk406

theorem part1032 : NatRange.Accepted ⟨300000000,350000000,250000000,500000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .l part1030 part1031

theorem part1033 : NatRange.Accepted ⟨350000000,400000000,375000000,500000000,10150000000,11107421875⟩ :=
  NatRange.Accepted.split .t chunk835 chunk1095

theorem part1034 : NatRange.Accepted ⟨350000000,400000000,250000000,500000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b chunk516 part1033

theorem part1035 : NatRange.Accepted ⟨300000000,400000000,250000000,500000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .t part1032 part1034

theorem part1036 : NatRange.Accepted ⟨300000000,400000000,0,500000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b part1024 part1035

theorem part1037 : NatRange.Accepted ⟨300000000,350000000,0,250000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b chunk1096 chunk1053

theorem part1038 : NatRange.Accepted ⟨350000000,400000000,0,250000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b chunk1054 chunk750

theorem part1039 : NatRange.Accepted ⟨300000000,400000000,0,250000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .t part1037 part1038

theorem part1040 : NatRange.Accepted ⟨300000000,350000000,250000000,500000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b chunk996 chunk922

theorem part1041 : NatRange.Accepted ⟨350000000,400000000,375000000,500000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .l chunk836 chunk1134

theorem part1042 : NatRange.Accepted ⟨350000000,400000000,250000000,500000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b chunk517 part1041

theorem part1043 : NatRange.Accepted ⟨300000000,400000000,250000000,500000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .t part1040 part1042

theorem part1044 : NatRange.Accepted ⟨300000000,400000000,0,500000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b part1039 part1043

theorem part1045 : NatRange.Accepted ⟨300000000,400000000,0,500000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .l part1036 part1044

theorem part1046 : NatRange.Accepted ⟨400000000,450000000,0,250000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .b chunk1097 chunk837

theorem part1047 : NatRange.Accepted ⟨400000000,500000000,0,250000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1046 chunk1055

theorem part1048 : NatRange.Accepted ⟨400000000,450000000,375000000,500000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t chunk838 chunk1098

theorem part1049 : NatRange.Accepted ⟨400000000,450000000,250000000,500000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .b chunk518 part1048

theorem part1050 : NatRange.Accepted ⟨400000000,500000000,250000000,500000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1049 chunk923

theorem part1051 : NatRange.Accepted ⟨400000000,500000000,0,500000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .b part1047 part1050

theorem part1052 : NatRange.Accepted ⟨300000000,500000000,0,500000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1045 part1051

theorem part1053 : NatRange.Accepted ⟨300000000,325000000,500000000,625000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .b chunk317 chunk40

theorem part1054 : NatRange.Accepted ⟨300000000,325000000,500000000,625000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l part1053 chunk751

theorem part1055 : NatRange.Accepted ⟨300000000,350000000,500000000,625000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1054 chunk407

theorem part1056 : NatRange.Accepted ⟨300000000,325000000,625000000,687500000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .t chunk612 chunk997

theorem part1057 : NatRange.Accepted ⟨300000000,325000000,687500000,750000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .t chunk519 chunk924

theorem part1058 : NatRange.Accepted ⟨300000000,325000000,625000000,750000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .b part1056 part1057

theorem part1059 : NatRange.Accepted ⟨300000000,325000000,625000000,750000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l part1058 chunk520

theorem part1060 : NatRange.Accepted ⟨300000000,350000000,625000000,750000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1059 chunk127

theorem part1061 : NatRange.Accepted ⟨300000000,350000000,500000000,750000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .b part1055 part1060

theorem part1062 : NatRange.Accepted ⟨300000000,350000000,500000000,625000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .t chunk925 chunk613

theorem part1063 : NatRange.Accepted ⟨300000000,350000000,625000000,750000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .t chunk926 chunk408

theorem part1064 : NatRange.Accepted ⟨300000000,350000000,500000000,750000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .b part1062 part1063

theorem part1065 : NatRange.Accepted ⟨300000000,350000000,500000000,750000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .l part1061 part1064

theorem part1066 : NatRange.Accepted ⟨350000000,400000000,500000000,625000000,10150000000,11107421875⟩ :=
  NatRange.Accepted.split .t chunk614 chunk1056

theorem part1067 : NatRange.Accepted ⟨350000000,400000000,625000000,750000000,10150000000,11107421875⟩ :=
  NatRange.Accepted.split .t chunk409 chunk1057

theorem part1068 : NatRange.Accepted ⟨350000000,400000000,500000000,750000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b part1066 part1067

theorem part1069 : NatRange.Accepted ⟨300000000,400000000,500000000,750000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .t part1065 part1068

theorem part1070 : NatRange.Accepted ⟨300000000,325000000,750000000,812500000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .t chunk410 chunk927

theorem part1071 : NatRange.Accepted ⟨300000000,325000000,812500000,875000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .t chunk411 chunk928

theorem part1072 : NatRange.Accepted ⟨300000000,325000000,750000000,875000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .b part1070 part1071

theorem part1073 : NatRange.Accepted ⟨300000000,325000000,750000000,875000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l part1072 chunk521

theorem part1074 : NatRange.Accepted ⟨300000000,350000000,750000000,875000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1073 chunk128

theorem part1075 : NatRange.Accepted ⟨300000000,325000000,875000000,937500000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .t chunk522 chunk998

theorem part1076 : NatRange.Accepted ⟨300000000,325000000,937500000,1000000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .t chunk615 chunk999

theorem part1077 : NatRange.Accepted ⟨300000000,325000000,875000000,1000000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .b part1075 part1076

theorem part1078 : NatRange.Accepted ⟨300000000,325000000,875000000,1000000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l part1077 chunk752

theorem part1079 : NatRange.Accepted ⟨300000000,350000000,875000000,1000000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1078 chunk318

theorem part1080 : NatRange.Accepted ⟨300000000,350000000,750000000,1000000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .b part1074 part1079

theorem part1081 : NatRange.Accepted ⟨300000000,350000000,750000000,875000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .t chunk1000 chunk523

theorem part1082 : NatRange.Accepted ⟨300000000,350000000,875000000,1000000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .t chunk1058 chunk753

theorem part1083 : NatRange.Accepted ⟨300000000,350000000,750000000,1000000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .b part1081 part1082

theorem part1084 : NatRange.Accepted ⟨300000000,350000000,750000000,1000000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .l part1080 part1083

theorem part1085 : NatRange.Accepted ⟨350000000,400000000,750000000,875000000,10150000000,11107421875⟩ :=
  NatRange.Accepted.split .t chunk524 chunk1059

theorem part1086 : NatRange.Accepted ⟨350000000,400000000,875000000,1000000000,10150000000,11107421875⟩ :=
  NatRange.Accepted.split .t chunk616 chunk1099

theorem part1087 : NatRange.Accepted ⟨350000000,400000000,750000000,1000000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b part1085 part1086

theorem part1088 : NatRange.Accepted ⟨300000000,400000000,750000000,1000000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .t part1084 part1087

theorem part1089 : NatRange.Accepted ⟨300000000,400000000,500000000,1000000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b part1069 part1088

theorem part1090 : NatRange.Accepted ⟨300000000,350000000,500000000,750000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b chunk839 chunk929

theorem part1091 : NatRange.Accepted ⟨350000000,400000000,500000000,625000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .l chunk754 chunk1135

theorem part1092 : NatRange.Accepted ⟨350000000,400000000,625000000,750000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .l chunk617 chunk1136

theorem part1093 : NatRange.Accepted ⟨350000000,400000000,500000000,750000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b part1091 part1092

theorem part1094 : NatRange.Accepted ⟨300000000,400000000,500000000,750000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .t part1090 part1093

theorem part1095 : NatRange.Accepted ⟨350000000,400000000,750000000,875000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .l chunk755 chunk1158

theorem part1096 : NatRange.Accepted ⟨350000000,400000000,750000000,1000000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b part1095 chunk319

theorem part1097 : NatRange.Accepted ⟨300000000,400000000,750000000,1000000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .t chunk618 part1096

theorem part1098 : NatRange.Accepted ⟨300000000,400000000,500000000,1000000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b part1094 part1097

theorem part1099 : NatRange.Accepted ⟨300000000,400000000,500000000,1000000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .l part1089 part1098

theorem part1100 : NatRange.Accepted ⟨400000000,450000000,500000000,625000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t chunk840 chunk1060

theorem part1101 : NatRange.Accepted ⟨400000000,450000000,625000000,750000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t chunk756 chunk1061

theorem part1102 : NatRange.Accepted ⟨400000000,450000000,500000000,750000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .b part1100 part1101

theorem part1103 : NatRange.Accepted ⟨400000000,500000000,500000000,750000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1102 chunk757

theorem part1104 : NatRange.Accepted ⟨400000000,450000000,750000000,875000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t chunk841 chunk1062

theorem part1105 : NatRange.Accepted ⟨400000000,450000000,875000000,1000000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t chunk930 chunk1137

theorem part1106 : NatRange.Accepted ⟨400000000,450000000,750000000,1000000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .b part1104 part1105

theorem part1107 : NatRange.Accepted ⟨400000000,500000000,750000000,1000000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1106 chunk758

theorem part1108 : NatRange.Accepted ⟨400000000,500000000,500000000,1000000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .b part1103 part1107

theorem part1109 : NatRange.Accepted ⟨300000000,500000000,500000000,1000000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1099 part1108

theorem part1110 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .b part1052 part1109

theorem part1111 : NatRange.Accepted ⟨300000000,350000000,0,250000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk1063 chunk1138

theorem part1112 : NatRange.Accepted ⟨350000000,400000000,0,250000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk1001 chunk1139

theorem part1113 : NatRange.Accepted ⟨300000000,400000000,0,250000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t part1111 part1112

theorem part1114 : NatRange.Accepted ⟨350000000,400000000,250000000,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk1064 chunk1173

theorem part1115 : NatRange.Accepted ⟨300000000,400000000,250000000,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t chunk842 part1114

theorem part1116 : NatRange.Accepted ⟨300000000,400000000,0,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .b part1113 part1115

theorem part1117 : NatRange.Accepted ⟨400000000,450000000,0,250000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk843 chunk1100

theorem part1118 : NatRange.Accepted ⟨450000000,500000000,0,250000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk412 chunk1065

theorem part1119 : NatRange.Accepted ⟨400000000,500000000,0,250000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t part1117 part1118

theorem part1120 : NatRange.Accepted ⟨400000000,450000000,250000000,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk844 chunk1140

theorem part1121 : NatRange.Accepted ⟨450000000,500000000,250000000,500000000,13514843750,15922265625⟩ :=
  NatRange.Accepted.split .b chunk1002 chunk845

theorem part1122 : NatRange.Accepted ⟨450000000,500000000,250000000,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l part1121 chunk1101

theorem part1123 : NatRange.Accepted ⟨400000000,500000000,250000000,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t part1120 part1122

theorem part1124 : NatRange.Accepted ⟨400000000,500000000,0,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .b part1119 part1123

theorem part1125 : NatRange.Accepted ⟨300000000,500000000,0,500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t part1116 part1124

theorem part1126 : NatRange.Accepted ⟨300000000,400000000,500000000,750000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t chunk1102 chunk846

theorem part1127 : NatRange.Accepted ⟨300000000,400000000,500000000,1000000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .b part1126 chunk931

theorem part1128 : NatRange.Accepted ⟨400000000,450000000,500000000,750000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk932 chunk1174

theorem part1129 : NatRange.Accepted ⟨450000000,500000000,500000000,750000000,13514843750,15922265625⟩ :=
  NatRange.Accepted.split .b chunk847 chunk848

theorem part1130 : NatRange.Accepted ⟨450000000,500000000,500000000,750000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l part1129 chunk1103

theorem part1131 : NatRange.Accepted ⟨400000000,500000000,500000000,750000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t part1128 part1130

theorem part1132 : NatRange.Accepted ⟨450000000,500000000,750000000,1000000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .l chunk413 chunk1159

theorem part1133 : NatRange.Accepted ⟨400000000,500000000,750000000,1000000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t chunk619 part1132

theorem part1134 : NatRange.Accepted ⟨400000000,500000000,500000000,1000000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .b part1131 part1133

theorem part1135 : NatRange.Accepted ⟨300000000,500000000,500000000,1000000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t part1127 part1134

theorem part1136 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .b part1125 part1135

theorem part1137 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,8700000000,18329687500⟩ :=
  NatRange.Accepted.split .l part1110 part1136

theorem part1138 : NatRange.Accepted ⟨300000000,325000000,1000000000,1062500000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .t chunk759 chunk1066

theorem part1139 : NatRange.Accepted ⟨300000000,325000000,1000000000,1125000000,8700000000,9301855468⟩ :=
  NatRange.Accepted.split .b part1138 chunk41

theorem part1140 : NatRange.Accepted ⟨300000000,325000000,1000000000,1125000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l part1139 chunk933

theorem part1141 : NatRange.Accepted ⟨300000000,350000000,1000000000,1125000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1140 chunk620

theorem part1142 : NatRange.Accepted ⟨300000000,325000000,1125000000,1250000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .l chunk226 chunk1141

theorem part1143 : NatRange.Accepted ⟨300000000,350000000,1125000000,1250000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t part1142 chunk1067

theorem part1144 : NatRange.Accepted ⟨300000000,350000000,1000000000,1250000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .b part1141 part1143

theorem part1145 : NatRange.Accepted ⟨300000000,350000000,1000000000,1250000000,9903710937,11107421875⟩ :=
  NatRange.Accepted.split .b chunk621 chunk1104

theorem part1146 : NatRange.Accepted ⟨300000000,350000000,1000000000,1250000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .l part1144 part1145

theorem part1147 : NatRange.Accepted ⟨350000000,400000000,1000000000,1125000000,10150000000,11107421875⟩ :=
  NatRange.Accepted.split .t chunk934 chunk1142

theorem part1148 : NatRange.Accepted ⟨350000000,400000000,1000000000,1250000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b part1147 chunk849

theorem part1149 : NatRange.Accepted ⟨300000000,400000000,1000000000,1250000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .t part1146 part1148

theorem part1150 : NatRange.Accepted ⟨300000000,350000000,1250000000,1375000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .t chunk935 chunk1207

theorem part1151 : NatRange.Accepted ⟨300000000,350000000,1250000000,1500000000,8700000000,9903710937⟩ :=
  NatRange.Accepted.split .b part1150 chunk1105

theorem part1152 : NatRange.Accepted ⟨300000000,350000000,1250000000,1500000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .l part1151 chunk1208

theorem part1153 : NatRange.Accepted ⟨300000000,400000000,1250000000,1500000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .t part1152 chunk1160

theorem part1154 : NatRange.Accepted ⟨300000000,400000000,1000000000,1500000000,8700000000,11107421875⟩ :=
  NatRange.Accepted.split .b part1149 part1153

theorem part1155 : NatRange.Accepted ⟨350000000,400000000,1000000000,1250000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b chunk760 chunk1143

theorem part1156 : NatRange.Accepted ⟨300000000,400000000,1000000000,1250000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .t chunk1106 part1155

theorem part1157 : NatRange.Accepted ⟨300000000,400000000,1000000000,1500000000,11107421875,13514843750⟩ :=
  NatRange.Accepted.split .b part1156 chunk1224

theorem part1158 : NatRange.Accepted ⟨300000000,400000000,1000000000,1500000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .l part1154 part1157

theorem part1159 : NatRange.Accepted ⟨400000000,450000000,1000000000,1250000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .b chunk761 chunk1161

theorem part1160 : NatRange.Accepted ⟨400000000,500000000,1000000000,1250000000,11600000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1159 chunk1175

theorem part1161 : NatRange.Accepted ⟨400000000,500000000,1000000000,1500000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .b part1160 chunk1144

theorem part1162 : NatRange.Accepted ⟨300000000,500000000,1000000000,1500000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1158 part1161

theorem part1163 : NatRange.Accepted ⟨300000000,400000000,1500000000,2000000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .l chunk866 chunk1277

theorem part1164 : NatRange.Accepted ⟨300000000,500000000,1500000000,2000000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .t part1163 chunk1243

theorem part1165 : NatRange.Accepted ⟨300000000,500000000,1000000000,2000000000,8700000000,13514843750⟩ :=
  NatRange.Accepted.split .b part1162 part1164

theorem part1166 : NatRange.Accepted ⟨400000000,500000000,1000000000,1250000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t chunk1145 chunk762

theorem part1167 : NatRange.Accepted ⟨400000000,500000000,1000000000,1500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .b part1166 chunk1244

theorem part1168 : NatRange.Accepted ⟨300000000,500000000,1000000000,1500000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .t chunk1162 part1167

theorem part1169 : NatRange.Accepted ⟨300000000,500000000,1000000000,2000000000,13514843750,18329687500⟩ :=
  NatRange.Accepted.split .b part1168 chunk1278

theorem part1170 : NatRange.Accepted ⟨300000000,500000000,1000000000,2000000000,8700000000,18329687500⟩ :=
  NatRange.Accepted.split .l part1165 part1169

theorem part1171 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,8700000000,18329687500⟩ :=
  NatRange.Accepted.split .b part1137 part1170

theorem part1172 : NatRange.Accepted ⟨300000000,400000000,0,500000000,18329687500,23144531250⟩ :=
  NatRange.Accepted.split .b chunk936 chunk1163

theorem part1173 : NatRange.Accepted ⟨300000000,400000000,0,500000000,18329687500,27959375000⟩ :=
  NatRange.Accepted.split .l part1172 chunk939

theorem part1174 : NatRange.Accepted ⟨400000000,500000000,0,500000000,18329687500,23144531250⟩ :=
  NatRange.Accepted.split .b chunk763 chunk1068

theorem part1175 : NatRange.Accepted ⟨400000000,500000000,0,500000000,23144531250,27959375000⟩ :=
  NatRange.Accepted.split .b chunk1069 chunk1176

theorem part1176 : NatRange.Accepted ⟨400000000,500000000,0,500000000,18329687500,27959375000⟩ :=
  NatRange.Accepted.split .l part1174 part1175

theorem part1177 : NatRange.Accepted ⟨300000000,500000000,0,500000000,18329687500,27959375000⟩ :=
  NatRange.Accepted.split .t part1173 part1176

theorem part1178 : NatRange.Accepted ⟨400000000,500000000,500000000,1000000000,18329687500,27959375000⟩ :=
  NatRange.Accepted.split .l chunk868 chunk1146

theorem part1179 : NatRange.Accepted ⟨300000000,500000000,500000000,1000000000,18329687500,27959375000⟩ :=
  NatRange.Accepted.split .t chunk1107 part1178

theorem part1180 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,18329687500,27959375000⟩ :=
  NatRange.Accepted.split .b part1177 part1179

theorem part1181 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,18329687500,27959375000⟩ :=
  NatRange.Accepted.split .b part1180 chunk1245

theorem part1182 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,8700000000,27959375000⟩ :=
  NatRange.Accepted.split .l part1171 part1181

theorem part1183 : NatRange.Accepted ⟨300000000,400000000,0,500000000,27959375000,37589062500⟩ :=
  NatRange.Accepted.split .b chunk850 chunk1209

theorem part1184 : NatRange.Accepted ⟨300000000,400000000,0,500000000,27959375000,47218750000⟩ :=
  NatRange.Accepted.split .l part1183 chunk851

theorem part1185 : NatRange.Accepted ⟨400000000,500000000,0,250000000,27959375000,37589062500⟩ :=
  NatRange.Accepted.split .t chunk852 chunk764

theorem part1186 : NatRange.Accepted ⟨400000000,500000000,0,500000000,27959375000,37589062500⟩ :=
  NatRange.Accepted.split .b part1185 chunk1177

theorem part1187 : NatRange.Accepted ⟨400000000,500000000,0,500000000,37589062500,47218750000⟩ :=
  NatRange.Accepted.split .b chunk937 chunk1225

theorem part1188 : NatRange.Accepted ⟨400000000,500000000,0,500000000,27959375000,47218750000⟩ :=
  NatRange.Accepted.split .l part1186 part1187

theorem part1189 : NatRange.Accepted ⟨300000000,500000000,0,500000000,27959375000,47218750000⟩ :=
  NatRange.Accepted.split .t part1184 part1188

theorem part1190 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,27959375000,47218750000⟩ :=
  NatRange.Accepted.split .b part1189 chunk938

theorem part1191 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,27959375000,47218750000⟩ :=
  NatRange.Accepted.split .b part1190 chunk1283

theorem part1192 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,8700000000,47218750000⟩ :=
  NatRange.Accepted.split .l part1182 part1191

theorem part1193 : NatRange.Accepted ⟨300000000,400000000,0,250000000,47218750000,66478125000⟩ :=
  NatRange.Accepted.split .l chunk1070 chunk1071

theorem part1194 : NatRange.Accepted ⟨300000000,400000000,0,500000000,47218750000,66478125000⟩ :=
  NatRange.Accepted.split .b part1193 chunk1226

theorem part1195 : NatRange.Accepted ⟨400000000,500000000,0,250000000,47218750000,66478125000⟩ :=
  NatRange.Accepted.split .l chunk1003 chunk1004

theorem part1196 : NatRange.Accepted ⟨400000000,500000000,0,500000000,47218750000,66478125000⟩ :=
  NatRange.Accepted.split .b part1195 chunk1210

theorem part1197 : NatRange.Accepted ⟨300000000,500000000,0,500000000,47218750000,66478125000⟩ :=
  NatRange.Accepted.split .t part1194 part1196

theorem part1198 : NatRange.Accepted ⟨300000000,400000000,0,500000000,66478125000,85737500000⟩ :=
  NatRange.Accepted.split .b chunk765 chunk1246

theorem part1199 : NatRange.Accepted ⟨400000000,500000000,0,250000000,66478125000,85737500000⟩ :=
  NatRange.Accepted.split .t chunk766 chunk767

theorem part1200 : NatRange.Accepted ⟨400000000,500000000,0,500000000,66478125000,85737500000⟩ :=
  NatRange.Accepted.split .b part1199 chunk1247

theorem part1201 : NatRange.Accepted ⟨300000000,500000000,0,500000000,66478125000,85737500000⟩ :=
  NatRange.Accepted.split .t part1198 part1200

theorem part1202 : NatRange.Accepted ⟨300000000,500000000,0,500000000,47218750000,85737500000⟩ :=
  NatRange.Accepted.split .l part1197 part1201

theorem part1203 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,47218750000,85737500000⟩ :=
  NatRange.Accepted.split .b part1202 chunk1248

theorem part1204 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,47218750000,85737500000⟩ :=
  NatRange.Accepted.split .b part1203 chunk1279

theorem part1205 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,8700000000,85737500000⟩ :=
  NatRange.Accepted.split .l part1192 part1204

theorem part1206 : NatRange.Accepted ⟨300000000,400000000,0,250000000,85737500000,124256250000⟩ :=
  NatRange.Accepted.split .l chunk853 chunk854

theorem part1207 : NatRange.Accepted ⟨300000000,400000000,0,500000000,85737500000,124256250000⟩ :=
  NatRange.Accepted.split .b part1206 chunk1249

theorem part1208 : NatRange.Accepted ⟨400000000,500000000,0,250000000,85737500000,124256250000⟩ :=
  NatRange.Accepted.split .l chunk768 chunk769

theorem part1209 : NatRange.Accepted ⟨400000000,500000000,0,500000000,85737500000,124256250000⟩ :=
  NatRange.Accepted.split .b part1208 chunk1250

theorem part1210 : NatRange.Accepted ⟨300000000,500000000,0,500000000,85737500000,124256250000⟩ :=
  NatRange.Accepted.split .t part1207 part1209

theorem part1211 : NatRange.Accepted ⟨300000000,400000000,0,250000000,124256250000,162775000000⟩ :=
  NatRange.Accepted.split .t chunk525 chunk526

theorem part1212 : NatRange.Accepted ⟨300000000,400000000,0,500000000,124256250000,162775000000⟩ :=
  NatRange.Accepted.split .b part1211 chunk1268

theorem part1213 : NatRange.Accepted ⟨400000000,450000000,0,250000000,124256250000,162775000000⟩ :=
  NatRange.Accepted.split .l chunk855 chunk856

theorem part1214 : NatRange.Accepted ⟨450000000,500000000,0,250000000,124256250000,162775000000⟩ :=
  NatRange.Accepted.split .l chunk857 chunk858

theorem part1215 : NatRange.Accepted ⟨400000000,500000000,0,250000000,124256250000,162775000000⟩ :=
  NatRange.Accepted.split .t part1213 part1214

theorem part1216 : NatRange.Accepted ⟨400000000,500000000,0,500000000,124256250000,162775000000⟩ :=
  NatRange.Accepted.split .b part1215 chunk1251

theorem part1217 : NatRange.Accepted ⟨300000000,500000000,0,500000000,124256250000,162775000000⟩ :=
  NatRange.Accepted.split .t part1212 part1216

theorem part1218 : NatRange.Accepted ⟨300000000,500000000,0,500000000,85737500000,162775000000⟩ :=
  NatRange.Accepted.split .l part1210 part1217

theorem part1219 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,85737500000,162775000000⟩ :=
  NatRange.Accepted.split .b part1218 chunk1269

theorem part1220 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,85737500000,162775000000⟩ :=
  NatRange.Accepted.split .b part1219 chunk1270

theorem part1221 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,8700000000,162775000000⟩ :=
  NatRange.Accepted.split .l part1205 part1220

theorem part1222 : NatRange.Accepted ⟨300000000,400000000,0,250000000,162775000000,201293750000⟩ :=
  NatRange.Accepted.split .t chunk622 chunk623

theorem part1223 : NatRange.Accepted ⟨300000000,400000000,0,250000000,201293750000,239812500000⟩ :=
  NatRange.Accepted.split .t chunk770 chunk624

theorem part1224 : NatRange.Accepted ⟨300000000,400000000,0,250000000,162775000000,239812500000⟩ :=
  NatRange.Accepted.split .l part1222 part1223

theorem part1225 : NatRange.Accepted ⟨300000000,400000000,0,500000000,162775000000,239812500000⟩ :=
  NatRange.Accepted.split .b part1224 chunk1252

theorem part1226 : NatRange.Accepted ⟨400000000,500000000,0,250000000,162775000000,201293750000⟩ :=
  NatRange.Accepted.split .t chunk527 chunk414

theorem part1227 : NatRange.Accepted ⟨400000000,500000000,0,250000000,201293750000,239812500000⟩ :=
  NatRange.Accepted.split .t chunk625 chunk528

theorem part1228 : NatRange.Accepted ⟨400000000,500000000,0,250000000,162775000000,239812500000⟩ :=
  NatRange.Accepted.split .l part1226 part1227

theorem part1229 : NatRange.Accepted ⟨400000000,500000000,0,500000000,162775000000,239812500000⟩ :=
  NatRange.Accepted.split .b part1228 chunk1253

theorem part1230 : NatRange.Accepted ⟨300000000,500000000,0,500000000,162775000000,239812500000⟩ :=
  NatRange.Accepted.split .t part1225 part1229

theorem part1231 : NatRange.Accepted ⟨300000000,350000000,0,250000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .l chunk626 chunk627

theorem part1232 : NatRange.Accepted ⟨350000000,400000000,0,250000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .l chunk628 chunk629

theorem part1233 : NatRange.Accepted ⟨300000000,400000000,0,250000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .t part1231 part1232

theorem part1234 : NatRange.Accepted ⟨300000000,400000000,0,500000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .b part1233 chunk1227

theorem part1235 : NatRange.Accepted ⟨400000000,450000000,0,250000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .l chunk630 chunk631

theorem part1236 : NatRange.Accepted ⟨450000000,500000000,0,250000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .l chunk529 chunk530

theorem part1237 : NatRange.Accepted ⟨400000000,500000000,0,250000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .t part1235 part1236

theorem part1238 : NatRange.Accepted ⟨400000000,500000000,0,500000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .b part1237 chunk1228

theorem part1239 : NatRange.Accepted ⟨300000000,500000000,0,500000000,239812500000,316850000000⟩ :=
  NatRange.Accepted.split .t part1234 part1238

theorem part1240 : NatRange.Accepted ⟨300000000,500000000,0,500000000,162775000000,316850000000⟩ :=
  NatRange.Accepted.split .l part1230 part1239

theorem part1241 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,162775000000,316850000000⟩ :=
  NatRange.Accepted.split .b part1240 chunk1229

theorem part1242 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,162775000000,316850000000⟩ :=
  NatRange.Accepted.split .b part1241 chunk1230

theorem part1243 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,8700000000,316850000000⟩ :=
  NatRange.Accepted.split .l part1221 part1242

theorem part1244 : NatRange.Accepted ⟨300000000,350000000,0,250000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .b chunk415 chunk1211

theorem part1245 : NatRange.Accepted ⟨350000000,400000000,0,125000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .l chunk632 chunk633

theorem part1246 : NatRange.Accepted ⟨350000000,400000000,0,250000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .b part1245 chunk1212

theorem part1247 : NatRange.Accepted ⟨300000000,400000000,0,250000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .t part1244 part1246

theorem part1248 : NatRange.Accepted ⟨350000000,400000000,0,250000000,393887500000,470925000000⟩ :=
  NatRange.Accepted.split .b chunk320 chunk1178

theorem part1249 : NatRange.Accepted ⟨300000000,400000000,0,250000000,393887500000,470925000000⟩ :=
  NatRange.Accepted.split .t chunk416 part1248

theorem part1250 : NatRange.Accepted ⟨300000000,400000000,0,250000000,316850000000,470925000000⟩ :=
  NatRange.Accepted.split .l part1247 part1249

theorem part1251 : NatRange.Accepted ⟨300000000,400000000,0,500000000,316850000000,470925000000⟩ :=
  NatRange.Accepted.split .b part1250 chunk1213

theorem part1252 : NatRange.Accepted ⟨400000000,450000000,0,125000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .l chunk634 chunk635

theorem part1253 : NatRange.Accepted ⟨400000000,450000000,0,250000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .b part1252 chunk1179

theorem part1254 : NatRange.Accepted ⟨450000000,500000000,0,125000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .l chunk531 chunk532

theorem part1255 : NatRange.Accepted ⟨450000000,500000000,0,250000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .b part1254 chunk1180

theorem part1256 : NatRange.Accepted ⟨400000000,500000000,0,250000000,316850000000,393887500000⟩ :=
  NatRange.Accepted.split .t part1253 part1255

theorem part1257 : NatRange.Accepted ⟨400000000,450000000,0,250000000,393887500000,470925000000⟩ :=
  NatRange.Accepted.split .b chunk321 chunk1181

theorem part1258 : NatRange.Accepted ⟨475000000,500000000,0,125000000,393887500000,470925000000⟩ :=
  NatRange.Accepted.split .l chunk533 chunk534

theorem part1259 : NatRange.Accepted ⟨450000000,500000000,0,125000000,393887500000,470925000000⟩ :=
  NatRange.Accepted.split .t chunk322 part1258

theorem part1260 : NatRange.Accepted ⟨450000000,500000000,0,250000000,393887500000,470925000000⟩ :=
  NatRange.Accepted.split .b part1259 chunk1182

theorem part1261 : NatRange.Accepted ⟨400000000,500000000,0,250000000,393887500000,470925000000⟩ :=
  NatRange.Accepted.split .t part1257 part1260

theorem part1262 : NatRange.Accepted ⟨400000000,500000000,0,250000000,316850000000,470925000000⟩ :=
  NatRange.Accepted.split .l part1256 part1261

theorem part1263 : NatRange.Accepted ⟨400000000,500000000,0,500000000,316850000000,470925000000⟩ :=
  NatRange.Accepted.split .b part1262 chunk1214

theorem part1264 : NatRange.Accepted ⟨300000000,500000000,0,500000000,316850000000,470925000000⟩ :=
  NatRange.Accepted.split .t part1251 part1263

theorem part1265 : NatRange.Accepted ⟨300000000,350000000,0,250000000,470925000000,547962500000⟩ :=
  NatRange.Accepted.split .b chunk417 chunk1183

theorem part1266 : NatRange.Accepted ⟨300000000,350000000,0,250000000,547962500000,625000000000⟩ :=
  NatRange.Accepted.split .b chunk418 chunk1184

theorem part1267 : NatRange.Accepted ⟨300000000,350000000,0,250000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .l part1265 part1266

theorem part1268 : NatRange.Accepted ⟨350000000,400000000,0,250000000,470925000000,547962500000⟩ :=
  NatRange.Accepted.split .b chunk323 chunk1185

theorem part1269 : NatRange.Accepted ⟨350000000,400000000,0,250000000,547962500000,625000000000⟩ :=
  NatRange.Accepted.split .b chunk324 chunk1186

theorem part1270 : NatRange.Accepted ⟨350000000,400000000,0,250000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .l part1268 part1269

theorem part1271 : NatRange.Accepted ⟨300000000,400000000,0,250000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .t part1267 part1270

theorem part1272 : NatRange.Accepted ⟨300000000,400000000,0,500000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1271 chunk1187

theorem part1273 : NatRange.Accepted ⟨400000000,450000000,0,250000000,470925000000,547962500000⟩ :=
  NatRange.Accepted.split .b chunk325 chunk1188

theorem part1274 : NatRange.Accepted ⟨400000000,450000000,0,250000000,547962500000,625000000000⟩ :=
  NatRange.Accepted.split .b chunk326 chunk1189

theorem part1275 : NatRange.Accepted ⟨400000000,450000000,0,250000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .l part1273 part1274

theorem part1276 : NatRange.Accepted ⟨450000000,500000000,0,125000000,470925000000,547962500000⟩ :=
  NatRange.Accepted.split .t chunk327 chunk227

theorem part1277 : NatRange.Accepted ⟨450000000,500000000,0,250000000,470925000000,547962500000⟩ :=
  NatRange.Accepted.split .b part1276 chunk1190

theorem part1278 : NatRange.Accepted ⟨450000000,500000000,0,250000000,547962500000,625000000000⟩ :=
  NatRange.Accepted.split .b chunk328 chunk1191

theorem part1279 : NatRange.Accepted ⟨450000000,500000000,0,250000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .l part1277 part1278

theorem part1280 : NatRange.Accepted ⟨400000000,500000000,0,250000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .t part1275 part1279

theorem part1281 : NatRange.Accepted ⟨400000000,500000000,0,500000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1280 chunk1192

theorem part1282 : NatRange.Accepted ⟨300000000,500000000,0,500000000,470925000000,625000000000⟩ :=
  NatRange.Accepted.split .t part1272 part1281

theorem part1283 : NatRange.Accepted ⟨300000000,500000000,0,500000000,316850000000,625000000000⟩ :=
  NatRange.Accepted.split .l part1264 part1282

theorem part1284 : NatRange.Accepted ⟨300000000,500000000,0,1000000000,316850000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1283 chunk1193

theorem part1285 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,316850000000,625000000000⟩ :=
  NatRange.Accepted.split .b part1284 chunk1194

theorem part1286 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,6000000000,625000000000⟩ :=
  NatRange.Accepted.split .l part1243 part1285

theorem block2 : NatRange.Accepted ⟨300000000,500000000,0,2000000000,6000000000,625000000000⟩ := part1286

end Borcea.Exterior.Replay
