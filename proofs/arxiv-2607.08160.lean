import OMAStatements.S_arxiv_2607_08160
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_08160.main := by
  intro α β _ _ T hT initial target _ _ B ε h
  obtain ⟨w, hw, hle, hε⟩ := h
  refine ⟨w.map T, Measure.isProbabilityMeasure_map hT.aemeasurable, ?_, ?_⟩
  · rw [← Measure.map_smul]
    exact Measure.map_mono hle hT
  · intro s hs
    rw [map_measureReal_apply hT hs, map_measureReal_apply hT hs]
    exact hε _ (hT hs)
