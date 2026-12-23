import Target
import EdgeCombine
import EdgePicture
import EdgeGroup0
import EdgeGroup1
import EdgeGroup2
import EdgeGroup3
import EdgeTableGroup0
import EdgeTableGroup1
import EdgeTableGroup2
import EdgeTableGroup3
import EdgeTableGroup4
import EdgeTableGroup5
import EdgeTableGroup6
import EdgeTableGroup7
import EdgeTableGroup8
import EdgeTableGroup9

theorem all_edge_blocks : ∀ b < 40, ∀ u < 10, chunkCheck b u := by
  intro b hb
  interval_cases b
  · exact edgeBlock_00
  · exact edgeBlock_01
  · exact edgeBlock_02
  · exact edgeBlock_03
  · exact edgeBlock_04
  · exact edgeBlock_05
  · exact edgeBlock_06
  · exact edgeBlock_07
  · exact edgeBlock_08
  · exact edgeBlock_09
  · exact edgeBlock_10
  · exact edgeBlock_11
  · exact edgeBlock_12
  · exact edgeBlock_13
  · exact edgeBlock_14
  · exact edgeBlock_15
  · exact edgeBlock_16
  · exact edgeBlock_17
  · exact edgeBlock_18
  · exact edgeBlock_19
  · exact edgeBlock_20
  · exact edgeBlock_21
  · exact edgeBlock_22
  · exact edgeBlock_23
  · exact edgeBlock_24
  · exact edgeBlock_25
  · exact edgeBlock_26
  · exact edgeBlock_27
  · exact edgeBlock_28
  · exact edgeBlock_29
  · exact edgeBlock_30
  · exact edgeBlock_31
  · exact edgeBlock_32
  · exact edgeBlock_33
  · exact edgeBlock_34
  · exact edgeBlock_35
  · exact edgeBlock_36
  · exact edgeBlock_37
  · exact edgeBlock_38
  · exact edgeBlock_39

theorem all_edge_endpoints : ∀ b < 40, intermediateState b 10 = checkpoint (b+1) := by
  intro b hb
  interval_cases b
  · exact edgeEndpoint_00
  · exact edgeEndpoint_01
  · exact edgeEndpoint_02
  · exact edgeEndpoint_03
  · exact edgeEndpoint_04
  · exact edgeEndpoint_05
  · exact edgeEndpoint_06
  · exact edgeEndpoint_07
  · exact edgeEndpoint_08
  · exact edgeEndpoint_09
  · exact edgeEndpoint_10
  · exact edgeEndpoint_11
  · exact edgeEndpoint_12
  · exact edgeEndpoint_13
  · exact edgeEndpoint_14
  · exact edgeEndpoint_15
  · exact edgeEndpoint_16
  · exact edgeEndpoint_17
  · exact edgeEndpoint_18
  · exact edgeEndpoint_19
  · exact edgeEndpoint_20
  · exact edgeEndpoint_21
  · exact edgeEndpoint_22
  · exact edgeEndpoint_23
  · exact edgeEndpoint_24
  · exact edgeEndpoint_25
  · exact edgeEndpoint_26
  · exact edgeEndpoint_27
  · exact edgeEndpoint_28
  · exact edgeEndpoint_29
  · exact edgeEndpoint_30
  · exact edgeEndpoint_31
  · exact edgeEndpoint_32
  · exact edgeEndpoint_33
  · exact edgeEndpoint_34
  · exact edgeEndpoint_35
  · exact edgeEndpoint_36
  · exact edgeEndpoint_37
  · exact edgeEndpoint_38
  · exact edgeEndpoint_39

theorem all_edge_rows : ∀ b < 100, rowCheck b := by
  intro b hb
  interval_cases b
  · exact edgeTable_00
  · exact edgeTable_01
  · exact edgeTable_02
  · exact edgeTable_03
  · exact edgeTable_04
  · exact edgeTable_05
  · exact edgeTable_06
  · exact edgeTable_07
  · exact edgeTable_08
  · exact edgeTable_09
  · exact edgeTable_10
  · exact edgeTable_11
  · exact edgeTable_12
  · exact edgeTable_13
  · exact edgeTable_14
  · exact edgeTable_15
  · exact edgeTable_16
  · exact edgeTable_17
  · exact edgeTable_18
  · exact edgeTable_19
  · exact edgeTable_20
  · exact edgeTable_21
  · exact edgeTable_22
  · exact edgeTable_23
  · exact edgeTable_24
  · exact edgeTable_25
  · exact edgeTable_26
  · exact edgeTable_27
  · exact edgeTable_28
  · exact edgeTable_29
  · exact edgeTable_30
  · exact edgeTable_31
  · exact edgeTable_32
  · exact edgeTable_33
  · exact edgeTable_34
  · exact edgeTable_35
  · exact edgeTable_36
  · exact edgeTable_37
  · exact edgeTable_38
  · exact edgeTable_39
  · exact edgeTable_40
  · exact edgeTable_41
  · exact edgeTable_42
  · exact edgeTable_43
  · exact edgeTable_44
  · exact edgeTable_45
  · exact edgeTable_46
  · exact edgeTable_47
  · exact edgeTable_48
  · exact edgeTable_49
  · exact edgeTable_50
  · exact edgeTable_51
  · exact edgeTable_52
  · exact edgeTable_53
  · exact edgeTable_54
  · exact edgeTable_55
  · exact edgeTable_56
  · exact edgeTable_57
  · exact edgeTable_58
  · exact edgeTable_59
  · exact edgeTable_60
  · exact edgeTable_61
  · exact edgeTable_62
  · exact edgeTable_63
  · exact edgeTable_64
  · exact edgeTable_65
  · exact edgeTable_66
  · exact edgeTable_67
  · exact edgeTable_68
  · exact edgeTable_69
  · exact edgeTable_70
  · exact edgeTable_71
  · exact edgeTable_72
  · exact edgeTable_73
  · exact edgeTable_74
  · exact edgeTable_75
  · exact edgeTable_76
  · exact edgeTable_77
  · exact edgeTable_78
  · exact edgeTable_79
  · exact edgeTable_80
  · exact edgeTable_81
  · exact edgeTable_82
  · exact edgeTable_83
  · exact edgeTable_84
  · exact edgeTable_85
  · exact edgeTable_86
  · exact edgeTable_87
  · exact edgeTable_88
  · exact edgeTable_89
  · exact edgeTable_90
  · exact edgeTable_91
  · exact edgeTable_92
  · exact edgeTable_93
  · exact edgeTable_94
  · exact edgeTable_95
  · exact edgeTable_96
  · exact edgeTable_97
  · exact edgeTable_98
  · exact edgeTable_99

theorem edge_table_exact : ∀ k < 10000, edgeValue k = edgeSpiralEntry k := by
  intro k hk
  let b := k/100
  let i := k%100
  have hb : b < 100 := by dsimp [b]; omega
  have hi : i < 100 := by dsimp [i]; omega
  have he : 100*b+i=k := by dsimp [b,i]; omega
  have ht := row_checked b i hi (all_edge_rows b hb)
  rwa [he] at ht

theorem wishpool_solution : wishpool_target_prop :=
  ⟨edgeValue, by decide +kernel, all_greedy all_edge_blocks all_edge_endpoints,
    edge_table_exact, edge_picture_checked⟩
