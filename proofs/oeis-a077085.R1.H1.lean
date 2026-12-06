import OMAReductions.R_oeis_a077085_R1
import Mathlib

-- Step oeis-a077085.R1.H1: every listed seed reaches 12960 within 15 iterations of f.
-- Pure finite computation: each value f v is evaluated by the kernel, then the orbits are chained.

namespace OMA.P_oeis_a077085_R1_H1

open OMA.S_oeis_a077085

theorem f_534 : f 534 = 624 := by unfold f; decide +kernel
theorem f_556 : f 556 = 624 := by unfold f; decide +kernel
theorem f_557 : f 557 = 556 := by unfold f; decide +kernel
theorem f_580 : f 580 = 624 := by unfold f; decide +kernel
theorem f_624 : f 624 = 960 := by unfold f; decide +kernel
theorem f_702 : f 702 = 624 := by unfold f; decide +kernel
theorem f_710 : f 710 = 784 := by unfold f; decide +kernel
theorem f_738 : f 738 = 624 := by unfold f; decide +kernel
theorem f_739 : f 739 = 738 := by unfold f; decide +kernel
theorem f_740 : f 740 = 624 := by unfold f; decide +kernel
theorem f_748 : f 748 = 912 := by unfold f; decide +kernel
theorem f_784 : f 784 = 1400 := by unfold f; decide +kernel
theorem f_789 : f 789 = 624 := by unfold f; decide +kernel
theorem f_822 : f 822 = 960 := by unfold f; decide +kernel
theorem f_823 : f 823 = 822 := by unfold f; decide +kernel
theorem f_841 : f 841 = 960 := by unfold f; decide +kernel
theorem f_852 : f 852 = 960 := by unfold f; decide +kernel
theorem f_853 : f 853 = 852 := by unfold f; decide +kernel
theorem f_900 : f 900 = 3060 := by unfold f; decide +kernel
theorem f_912 : f 912 = 1376 := by unfold f; decide +kernel
theorem f_913 : f 913 = 912 := by unfold f; decide +kernel
theorem f_916 : f 916 = 1032 := by unfold f; decide +kernel
theorem f_924 : f 924 = 960 := by unfold f; decide +kernel
theorem f_931 : f 931 = 624 := by unfold f; decide +kernel
theorem f_938 : f 938 = 624 := by unfold f; decide +kernel
theorem f_960 : f 960 = 1392 := by unfold f; decide +kernel
theorem f_961 : f 961 = 1280 := by unfold f; decide +kernel
theorem f_962 : f 962 = 624 := by unfold f; decide +kernel
theorem f_1020 : f 1020 = 1280 := by unfold f; decide +kernel
theorem f_1021 : f 1021 = 1020 := by unfold f; decide +kernel
theorem f_1029 : f 1029 = 1092 := by unfold f; decide +kernel
theorem f_1032 : f 1032 = 960 := by unfold f; decide +kernel
theorem f_1033 : f 1033 = 1032 := by unfold f; decide +kernel
theorem f_1034 : f 1034 = 1092 := by unfold f; decide +kernel
theorem f_1065 : f 1065 = 960 := by unfold f; decide +kernel
theorem f_1089 : f 1089 = 2388 := by unfold f; decide +kernel
theorem f_1092 : f 1092 = 1696 := by unfold f; decide +kernel
theorem f_1093 : f 1093 = 1092 := by unfold f; decide +kernel
theorem f_1098 : f 1098 = 924 := by unfold f; decide +kernel
theorem f_1126 : f 1126 = 924 := by unfold f; decide +kernel
theorem f_1136 : f 1136 = 1392 := by unfold f; decide +kernel
theorem f_1280 : f 1280 = 1788 := by unfold f; decide +kernel
theorem f_1376 : f 1376 = 960 := by unfold f; decide +kernel
theorem f_1392 : f 1392 = 2080 := by unfold f; decide +kernel
theorem f_1400 : f 1400 = 960 := by unfold f; decide +kernel
theorem f_1600 : f 1600 = 4356 := by unfold f; decide +kernel
theorem f_1696 : f 1696 = 2016 := by unfold f; decide +kernel
theorem f_1788 : f 1788 = 2392 := by unfold f; decide +kernel
theorem f_2016 : f 2016 = 2160 := by unfold f; decide +kernel
theorem f_2080 : f 2080 = 1600 := by unfold f; decide +kernel
theorem f_2160 : f 2160 = 2656 := by unfold f; decide +kernel
theorem f_2388 : f 2388 = 2944 := by unfold f; decide +kernel
theorem f_2392 : f 2392 = 2016 := by unfold f; decide +kernel
theorem f_2656 : f 2656 = 3024 := by unfold f; decide +kernel
theorem f_2944 : f 2944 = 3760 := by unfold f; decide +kernel
theorem f_3024 : f 3024 = 5376 := by unfold f; decide +kernel
theorem f_3060 : f 3060 = 3528 := by unfold f; decide +kernel
theorem f_3528 : f 3528 = 8064 := by unfold f; decide +kernel
theorem f_3760 : f 3760 = 3840 := by unfold f; decide +kernel
theorem f_3840 : f 3840 = 6000 := by unfold f; decide +kernel
theorem f_4356 : f 4356 = 12960 := by unfold f; decide +kernel
theorem f_5376 : f 5376 = 8064 := by unfold f; decide +kernel
theorem f_6000 : f 6000 = 7680 := by unfold f; decide +kernel
theorem f_7680 : f 7680 = 8640 := by unfold f; decide +kernel
theorem f_8064 : f 8064 = 9600 := by unfold f; decide +kernel
theorem f_8640 : f 8640 = 10912 := by unfold f; decide +kernel
theorem f_9600 : f 9600 = 13664 := by unfold f; decide +kernel
theorem f_10912 : f 10912 = 9600 := by unfold f; decide +kernel
theorem f_12288 : f 12288 = 13824 := by unfold f; decide +kernel
theorem f_13664 : f 13664 = 12288 := by unfold f; decide +kernel
theorem f_13824 : f 13824 = 12960 := by unfold f; decide +kernel

end OMA.P_oeis_a077085_R1_H1

open OMA.S_oeis_a077085 OMA.P_oeis_a077085_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a077085_R1.H1 := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_534, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_556, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨8, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_557, f_556, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_580, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨6, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_702, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨8, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_710, f_784, f_1400, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_738, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨8, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_739, f_738, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_740, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨8, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_748, f_912, f_1376, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_784, f_1400, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_789, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨6, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_822, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_823, f_822, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨6, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_841, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨6, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_852, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_853, f_852, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨8, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_900, f_3060, f_3528, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_912, f_1376, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨8, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_913, f_912, f_1376, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_916, f_1032, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨6, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_924, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_931, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_938, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨5, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨14, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_961, f_1280, f_1788, f_2392, f_2016, f_2160, f_2656, f_3024, f_5376, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_962, f_624, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨14, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1020, f_1280, f_1788, f_2392, f_2016, f_2160, f_2656, f_3024, f_5376, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨15, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1021, f_1020, f_1280, f_1788, f_2392, f_2016, f_2160, f_2656, f_3024, f_5376, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨13, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1029, f_1092, f_1696, f_2016, f_2160, f_2656, f_3024, f_5376, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨6, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1032, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1033, f_1032, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨13, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1034, f_1092, f_1696, f_2016, f_2160, f_2656, f_3024, f_5376, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨6, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1065, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨13, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1089, f_2388, f_2944, f_3760, f_3840, f_6000, f_7680, f_8640, f_10912, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨12, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1092, f_1696, f_2016, f_2160, f_2656, f_3024, f_5376, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨13, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1093, f_1092, f_1696, f_2016, f_2160, f_2656, f_3024, f_5376, f_8064, f_9600, f_13664, f_12288, f_13824]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1098, f_924, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨7, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1126, f_924, f_960, f_1392, f_2080, f_1600, f_4356]⟩
  · exact ⟨5, by norm_num, by simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, f_1136, f_1392, f_2080, f_1600, f_4356]⟩
