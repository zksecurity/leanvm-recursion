/-
Copyright (c) 2026 zkSecurity.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractRegistry
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractConstruction
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopCasesSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SourceLoopDomainSynthesis
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.ContractHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.SynthesisHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.FlowHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopFlowHints
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.LoopPinned
public import LeanVmSecurity.Recursion.Guest.Translation.Dsl.QueryWindows

/-! Complete pinned contract candidates consume exact specialization, lexical-map and nested occurrence certificates. -/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
@[expose] public section
namespace LeanVmSecurity.Recursion.Translation.Dsl.RegistryPinned

/-- Nested helpers retain the lexical source environment established by the complete enclosing prefix. -/
def loopOccurrence (raw : Array Translation.Pinned.RawInstruction) (state : ContractRegistry.State)
    (index : Nat) : Option LoopOccurrence := do
  let occurrence ← LoopHints.candidates.lookup index
  if index != 419 then return occurrence
  let parent ← LoopHints.candidates.lookup 89
  let helper ← CompilerData.functions[89]?
  let selected ← LoopPinned.obligation parent.outer helper parent.statement
  let hints ← LoopFlowHints.candidates.lookup 89
  let .node _ _ finish _ _ ← hints.find? (fun (.node line _ _ _ _) => line == 1876)
  let preceding := selected.body.takeWhile fun statement => match statement with | .for_ 1876 .. => false | _ => true
  let locations := hints.takeWhile fun (.node line _ _ _ _) => line != 1876
  let stop := helper.entry + finish - 1
  let (_, result) ← SourceTraceSynthesis.body Pinned.source raw state.functions state.loops helper.entry stop
    (SourceTraceSynthesis.workBudget helper.size) helper.entry (LoopState.sourceMap parent.outer selected.counter)
    selected.equations [] preceding locations
  let outer ← result.finalMap
  pure { occurrence with outer := outer }

/-- Auxiliary observation omits the rank quotient assertion while retaining the later original dimension checks. -/
def rankObservation : Nat → Stmt → Stmt
  | 0, statement => statement
  | fuel + 1, statement => match statement with
    | .assertLt 2165 _ _ => .assertEq 2165 (.lit 0) (.lit 0)
    | .unroll line name lo hi body => .unroll line name lo hi (body.map (rankObservation fuel))
    | .if_ line eq left right yes no force =>
      .if_ line eq left right (yes.map (rankObservation fuel)) (no.map (rankObservation fuel)) force
    | other => other

/-- Construct an explicit complete-range entry using only previously established function and loop contracts. -/
def candidate (raw : Array Translation.Pinned.RawInstruction) (state : ContractRegistry.State) (index : Nat) :
    Option ContractRegistry.Entry := do
  let helper ← CompilerData.functions[index]?
  if helper.source.name.startsWith "__loop" then
    let occurrence ← loopOccurrence raw state index
    let selected ← LoopPinned.obligation occurrence.outer helper occurrence.statement
    let hints ← LoopFlowHints.candidates.lookup index
    if let .for_ 1566 _ _ (.runtime (.genPow exponent)) _ := occurrence.statement then
      let count ← occurrence.outer.integer Pinned.source exponent
      let prefixes ← (List.range (count + 1)).mapM (QueryWindows.decodedPrefix Pinned.source occurrence.outer)
      let postconditions ← QueryWindows.decodedPrefix Pinned.source occurrence.outer count
      let cutpoints := prefixes.map (List.map (Postconditions.inFrame (.local LeanVmSecurity.Field.g)))
      let contract : LoopContract.Contract := ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop,
        selected.equations, [], postconditions, .finite count, cutpoints⟩
      let certificate ← SourceLoopCasesSynthesis.candidate Pinned.source raw state.functions state.loops contract count hints
      return .loopCases contract certificate
    if let .for_ 1410 _ _ _ _ := occurrence.statement then
      let counts := QueryWindows.counts Pinned.source occurrence.outer
      guard (!counts.isEmpty)
      let entries ← counts.mapM fun count => do
        let outerFacts ← QueryWindows.equations Pinned.source occurrence.outer count
        let contract : LoopContract.Contract := ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop,
          selected.equations ++ outerFacts.map (Postconditions.inFrame (.local LeanVmSecurity.Field.g)), [], selected.postconditions, .finite count, []⟩
        let certificate ← SourceLoopDomainSynthesis.candidate Pinned.source raw state.functions state.loops contract count hints
        pure (contract, certificate)
      return .bounded entries
    let certificate ← SourceLoopSynthesis.candidate Pinned.source raw state.functions state.loops helper occurrence.outer
      selected.counter selected.body selected.stop selected.equations [] selected.postconditions hints
    pure (.loop ⟨helper, occurrence.outer, selected.counter, selected.body, selected.stop, selected.equations, [], selected.postconditions, .all, []⟩ certificate)
  else
    let (_, name, constants) ← ContractHints.candidates.find? (fun hint => hint.1 == index)
    let home ← ContractConstruction.contract Pinned.source helper name constants
    if name == "opening_queries" then
      let counts := QueryWindows.counts Pinned.source home.map
      guard (!counts.isEmpty)
      let hints ← FlowHints.candidates.lookup index
      let entries ← counts.mapM fun count => do
        let equations ← QueryWindows.equations Pinned.source home.map count
        ContractConstruction.sourceEntry Pinned.source raw state.functions state.loops
          { home with equations := home.equations ++ equations } hints
      return .functions entries
    if name == "verify_tables" then
      let hints ← FlowHints.candidates.lookup index
      let .node _ begin _ _ _ ← hints.find? (fun (.node line _ _ _ _) => line == 2214)
      let statements := home.home.source.body.takeWhile (fun statement => match statement with | .match_ 2214 .. => false | _ => true)
      let observations := hints.takeWhile (fun (.node line _ _ _ _) => line != 2214)
      return .function (← ContractConstruction.retrospectiveEntry Pinned.source raw state.functions state.loops
        home (home.home.entry + begin) (statements.map (rankObservation 16)) observations hints)
    let instructions := raw.extract helper.entry (helper.entry + helper.size)
    let structured := instructions.any (fun instruction => instruction.instruction.opcode == .keccak) ||
      (instructions.filter (fun instruction => instruction.instruction.opcode == .jump)).size > 1
    if !structured && home.equations.isEmpty && home.postconditions.isEmpty then
      if let some hints := SynthesisHints.candidates.lookup index then
        if let some entry := ContractConstruction.staticEntry Pinned.source raw home hints then
          if ContractTable.checkEntry Pinned.source raw state.functions state.loops entry then
            return .function entry
        if let some entry := ContractConstruction.memoryEntry Pinned.source raw home hints then
          if ContractTable.checkEntry Pinned.source raw state.functions state.loops entry then
            return .function entry
    let hints ← FlowHints.candidates.lookup index
    pure (.function (← ContractConstruction.sourceEntry Pinned.source raw state.functions state.loops home hints))

/-- An explicit complete-range candidate must independently validate before it extends the available contracts. -/
def step (raw : Array Translation.Pinned.RawInstruction) (state : ContractRegistry.State) (index : Nat) :
    Option ContractRegistry.State := do
  let entry ← candidate raw state index
  ContractRegistry.checkEntry Pinned.source raw state entry

/-- Candidate generation cannot bypass complete-body soundness or make unresolved callees available. -/
theorem step_sound (raw : Array Translation.Pinned.RawInstruction) (state : ContractRegistry.State) (index : Nat)
    (result : ContractRegistry.State) (sound : state.Sound Pinned.source raw)
    (checked : step raw state index = some result) : result.Sound Pinned.source raw := by
  unfold step at checked
  obtain ⟨entry, _, accepted⟩ := Option.bind_eq_some_iff.mp checked
  exact ContractRegistry.checkEntry_sound Pinned.source raw state sound entry result accepted

/-- Check every explicit compiler index in dependency order, rejecting any unresolved complete range. -/
def check (raw : Array Translation.Pinned.RawInstruction) : ContractRegistry.State → List Nat → Option ContractRegistry.State
  | state, [] => some state
  | state, index :: rest => do
    let next ← step raw state index
    check raw next rest

/-- Every resulting pinned contract is proved over the exact original source and the complete supplied program. -/
theorem check_sound (raw : Array Translation.Pinned.RawInstruction) (indices : List Nat)
    (state result : ContractRegistry.State) (sound : state.Sound Pinned.source raw)
    (checked : check raw state indices = some result) : result.Sound Pinned.source raw := by
  induction indices generalizing state with
  | nil => cases checked; exact sound
  | cons index rest ih =>
    unfold check at checked
    obtain ⟨next, accepted, tail⟩ := Option.bind_eq_some_iff.mp checked
    exact ih next (step_sound raw state index next sound accepted) tail

/-- Every listed complete-range obligation must independently accept in this exact dependency order. -/
def checkedIndices : List Nat := [1, 2, 3, 4, 16, 22, 34, 35, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 81, 82, 83, 84, 85, 86, 87, 88, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 262, 266, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 387, 390, 391, 402, 404, 405, 406, 407, 408, 409, 410, 411, 412, 413, 415, 418, 420, 430, 432, 437, 447, 448, 449, 450, 451, 463, 464, 465, 466, 467, 481, 482, 483, 484, 485, 486, 500, 501, 502, 503, 504, 505, 515, 516, 517, 518, 519, 529, 530, 531, 532, 533, 546, 547, 548, 549, 550, 551, 558, 559, 560, 561, 567, 568, 569, 570, 578, 579, 580, 581, 582, 590, 591, 592, 593, 594, 601, 602, 603, 604, 605, 613, 614, 615, 616, 617, 628, 629, 630, 631, 632, 633, 639, 640, 641, 642, 648, 649, 650, 651, 658, 659, 660, 661, 662, 669, 670, 671, 672, 673, 680, 681, 682, 683, 684, 691, 692, 693, 694, 695, 706, 707, 708, 709, 710, 711, 717, 718, 719, 720, 726, 727, 728, 729, 736, 737, 738, 739, 740, 747, 748, 749, 750, 751, 758, 759, 760, 761, 762, 770, 771, 772, 773, 774, 784, 785, 786, 787, 788, 789, 845, 847, 849, 851, 853, 855, 857, 859, 861, 863, 865, 867, 869, 871, 873, 875, 877, 880, 882, 884, 887, 889, 891, 893, 895, 897, 899, 901, 32, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807, 808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826, 827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 417, 433, 438, 442, 544, 553, 903, 905, 907, 909, 911, 913, 915, 917, 931, 934, 936, 938, 945, 947, 949, 951, 953, 7, 8, 265, 267, 414, 416, 419, 421, 422, 423, 424, 425, 426, 427, 428, 429, 431, 435, 436, 440, 441, 444, 445, 452, 453, 455, 456, 458, 459, 461, 462, 468, 469, 471, 472, 474, 475, 477, 478, 479, 480, 487, 488, 490, 491, 493, 494, 496, 497, 498, 499, 506, 507, 509, 511, 513, 514, 520, 521, 523, 525, 527, 528, 534, 535, 537, 539, 541, 542, 543, 552, 555, 556, 557, 562, 564, 565, 566, 571, 573, 574, 575, 576, 583, 585, 586, 587, 588, 595, 597, 598, 599, 600, 606, 608, 609, 610, 611, 618, 620, 622, 624, 625, 627, 634, 636, 637, 638, 643, 645, 646, 647, 652, 654, 655, 656, 657, 663, 665, 666, 667, 668, 674, 676, 677, 678, 679, 685, 687, 688, 689, 690, 696, 698, 700, 702, 703, 705, 712, 714, 715, 716, 721, 723, 724, 725, 730, 732, 733, 734, 735, 741, 743, 744, 745, 746, 752, 754, 755, 756, 757, 763, 765, 767, 768, 769, 775, 777, 779, 780, 781, 783, 5, 80, 6, 31, 300, 301, 332, 333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 351, 352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 370, 371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 13, 21, 955, 956, 957, 958, 959, 960, 961, 962, 963, 964, 965, 966, 967, 968, 969, 970, 971, 972, 973, 974, 975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 987, 988, 989, 990, 878, 885, 919, 921, 923, 925, 927, 929, 932, 846, 848, 850, 852, 854, 856, 858, 860, 862, 864, 866, 868, 870, 872, 874, 876, 879, 881, 883, 886, 888, 890, 892, 894, 896, 898, 900, 902, 904, 906, 908, 910, 912, 914, 916, 918, 920, 922, 924, 926, 928, 930, 933, 935, 937, 939, 940, 941, 942, 943, 944, 946, 948, 950, 952, 954, 10, 14, 19, 28, 30, 434, 439, 443, 446, 454, 457, 460, 470, 473, 476, 489, 492, 495, 508, 510, 512, 522, 524, 526, 536, 538, 540, 545, 554, 563, 572, 577, 584, 589, 596, 607, 612, 619, 621, 623, 626, 635, 644, 653, 664, 675, 686, 697, 699, 701, 704, 713, 722, 731, 742, 753, 764, 766, 776, 778, 782, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 261, 403, 29, 388, 389, 27, 33, 9, 263, 264, 330, 331, 368, 369, 15, 12, 350, 89, 17, 349, 25, 26, 24, 23, 11]

/-- The explicit registry rejects a missing candidate or any failed complete source, frame or continuation obligation. -/
def accepted (raw : Array Translation.Pinned.RawInstruction) : Bool :=
  (check raw ⟨#[], #[]⟩ checkedIndices).isSome

/-- Accepted complete pinned construction exports both proved function contracts and proved anchored loop contracts. -/
theorem accepted_sound (raw : Array Translation.Pinned.RawInstruction) (checked : accepted raw = true) :
    ∃ result, check raw ⟨#[], #[]⟩ checkedIndices = some result ∧ result.Sound Pinned.source raw := by
  obtain ⟨result, generated⟩ := Option.isSome_iff_exists.mp checked
  exact ⟨result, generated, check_sound raw checkedIndices ⟨#[], #[]⟩ result
    (by constructor <;> intro contract member <;> cases member) generated⟩

end LeanVmSecurity.Recursion.Translation.Dsl.RegistryPinned
