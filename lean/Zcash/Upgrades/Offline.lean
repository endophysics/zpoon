module

public import Zcash.Network.Offline

@[expose] public section

namespace Zcash.Upgrades.Offline

open Zcash.Network

/-- The complete effective header policy selected for one configured deployment
height. Header validation consumes these resolved effects rather than testing
raw deployment heights itself. -/
structure HeaderPolicy where
  activeUpgrade : Upgrade
  targetSpacing : Nat
  averagingWindow : Nat
  minimumDifficultyStart : Nat
  minimumDifficultyGap : Nat
  maximumMedianTimeStart : Nat
  maximumMedianTimeGap : Nat

/-- Compose the configured deployment schedule into the exact header-policy
revision effective at `height`. -/
def headerPolicy (height : Nat) : HeaderPolicy :=
  if height = 0 then
    { activeUpgrade := .genesis
      targetSpacing := 150
      averagingWindow := 17
      minimumDifficultyStart := 299_188
      minimumDifficultyGap := 18 * 25
      maximumMedianTimeStart := 653_606
      maximumMedianTimeGap := 90 * 60 }
  else if height < Zcash.Network.Offline.activationHeight .nu7 then
    { activeUpgrade := .nu6_3
      targetSpacing := 75
      averagingWindow := 17
      minimumDifficultyStart := 299_188
      minimumDifficultyGap := 18 * 25
      maximumMedianTimeStart := 653_606
      maximumMedianTimeGap := 90 * 60 }
  else
    { activeUpgrade := .nu7
      targetSpacing := 25
      averagingWindow := 102
      minimumDifficultyStart := 299_188
      minimumDifficultyGap := 18 * 25
      maximumMedianTimeStart := 653_606
      maximumMedianTimeGap := 90 * 60 }

def activeUpgrade (height : Nat) : Upgrade := (headerPolicy height).activeUpgrade
def targetSpacing (height : Nat) : Nat := (headerPolicy height).targetSpacing
def averagingWindow (height : Nat) : Nat := (headerPolicy height).averagingWindow
def difficultySpan (height : Nat) : Nat := averagingWindow height + 11
def averagingTimespan (height : Nat) : Nat := targetSpacing height * averagingWindow height
def minimumDifficultyStart (height : Nat) : Nat := (headerPolicy height).minimumDifficultyStart
def minimumDifficultyGap (height : Nat) : Nat := (headerPolicy height).minimumDifficultyGap
def maximumMedianTimeStart (height : Nat) : Nat := (headerPolicy height).maximumMedianTimeStart
def maximumMedianTimeGap (height : Nat) : Nat := (headerPolicy height).maximumMedianTimeGap

end Zcash.Upgrades.Offline
