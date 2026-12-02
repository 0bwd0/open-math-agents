import OMAStatements.S_mo_491598
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_491598.main := by
  intro E _ _ s h1 h2
  exact closure_convexHull_extremePoints h1 h2
