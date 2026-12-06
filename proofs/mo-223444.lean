import OMAStatements.S_mo_223444
import Mathlib

/-! Proof. Mathlib's tower law for bases `Module.Basis.smulTower` gives the `W`-basis
`(j, i) ↦ v j • u i` of `U`; reindex by swapping the factors, and
`v j • u i = algebraMap V U (v j) * u i = u i * algebraMap V U (v j)`. -/

theorem OMA.solution : type_of% @OMA.S_mo_223444.main := by
  intro W V U _ _ _ _ _ _ _ ι κ u v
  refine ⟨(v.smulTower u).reindex (Equiv.prodComm κ ι), fun i j => ?_⟩
  rw [Module.Basis.reindex_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
    Module.Basis.smulTower_apply, Algebra.smul_def, Algebra.commutes]
