-- Prototype: validated inputs, unmetered execution, explicit authorizers,
-- trusted transfer semantics. No claims about signatures, fees or XDR.
import Std

set_option linter.unusedVariables false

abbrev Address := String
abbrev Muxed := Address × Option Nat

structure HostState where
  self : Address := "contract"
  sequence : Int := 0
  allowed : List Address := []
  scope : List String := []
  auth : List (Address × List String) := []
  events : List (List String × String) := []
  funds : Address → Address → Int := fun _ _ => 0
  transfers : List (Address × Address × Address × Int) := []
