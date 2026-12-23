import EdgeData

theorem edgeBlock_00 : ∀ u < 10, chunkCheck 0 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_00 : intermediateState 0 10 = checkpoint 1 := by decide +kernel

theorem edgeBlock_01 : ∀ u < 10, chunkCheck 1 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_01 : intermediateState 1 10 = checkpoint 2 := by decide +kernel

theorem edgeBlock_02 : ∀ u < 10, chunkCheck 2 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_02 : intermediateState 2 10 = checkpoint 3 := by decide +kernel

theorem edgeBlock_03 : ∀ u < 10, chunkCheck 3 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_03 : intermediateState 3 10 = checkpoint 4 := by decide +kernel

theorem edgeBlock_04 : ∀ u < 10, chunkCheck 4 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_04 : intermediateState 4 10 = checkpoint 5 := by decide +kernel

theorem edgeBlock_05 : ∀ u < 10, chunkCheck 5 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_05 : intermediateState 5 10 = checkpoint 6 := by decide +kernel

theorem edgeBlock_06 : ∀ u < 10, chunkCheck 6 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_06 : intermediateState 6 10 = checkpoint 7 := by decide +kernel

theorem edgeBlock_07 : ∀ u < 10, chunkCheck 7 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_07 : intermediateState 7 10 = checkpoint 8 := by decide +kernel

theorem edgeBlock_08 : ∀ u < 10, chunkCheck 8 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_08 : intermediateState 8 10 = checkpoint 9 := by decide +kernel

theorem edgeBlock_09 : ∀ u < 10, chunkCheck 9 u := by
  intro u hu
  interval_cases u <;> unfold chunkCheck <;> decide +kernel

theorem edgeEndpoint_09 : intermediateState 9 10 = checkpoint 10 := by decide +kernel
