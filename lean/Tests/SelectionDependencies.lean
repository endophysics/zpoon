module

import Lean
import Lean.Util.CollectAxioms
meta import Zcash.Meta.CompilerLowering
import Zcash.Chain.Historical.SelectionProofs
import Zcash.Runtime.Historical.BranchProbe

-- BEGIN generated private audit imports (tools/module_audits.py)
import all Aesop
import all Aesop.BaseM
import all Aesop.Builder.Apply
import all Aesop.Builder.Basic
import all Aesop.Builder.Cases
import all Aesop.Builder.Constructors
import all Aesop.Builder.Default
import all Aesop.Builder.Forward
import all Aesop.Builder.NormSimp
import all Aesop.Builder.Tactic
import all Aesop.Builder.Unfold
import all Aesop.BuiltinRules
import all Aesop.BuiltinRules.ApplyHyps
import all Aesop.BuiltinRules.Assumption
import all Aesop.BuiltinRules.DestructProducts
import all Aesop.BuiltinRules.Ext
import all Aesop.BuiltinRules.Intros
import all Aesop.BuiltinRules.Rfl
import all Aesop.BuiltinRules.Split
import all Aesop.BuiltinRules.Subst
import all Aesop.Check
import all Aesop.Constants
import all Aesop.EMap
import all Aesop.ElabM
import all Aesop.Exception
import all Aesop.Forward.LevelIndex
import all Aesop.Forward.Match
import all Aesop.Forward.Match.Types
import all Aesop.Forward.PremiseIndex
import all Aesop.Forward.RuleInfo
import all Aesop.Forward.SlotIndex
import all Aesop.Forward.State
import all Aesop.Forward.State.ApplyGoalDiff
import all Aesop.Forward.State.Initial
import all Aesop.Forward.State.UpdateGoal
import all Aesop.Forward.Substitution
import all Aesop.Frontend
import all Aesop.Frontend.Attribute
import all Aesop.Frontend.Basic
import all Aesop.Frontend.Command
import all Aesop.Frontend.Extension
import all Aesop.Frontend.Extension.Init
import all Aesop.Frontend.RuleExpr
import all Aesop.Frontend.Saturate
import all Aesop.Frontend.Tactic
import all Aesop.Index
import all Aesop.Index.Basic
import all Aesop.Index.DiscrTreeConfig
import all Aesop.Index.Forward
import all Aesop.Index.RulePattern
import all Aesop.Main
import all Aesop.Nanos
import all Aesop.Options.Internal
import all Aesop.Options.Public
import all Aesop.Percent
import all Aesop.Rule
import all Aesop.Rule.Basic
import all Aesop.Rule.Forward
import all Aesop.Rule.Name
import all Aesop.RulePattern
import all Aesop.RulePattern.Cache
import all Aesop.RuleSet
import all Aesop.RuleSet.Filter
import all Aesop.RuleSet.Member
import all Aesop.RuleSet.Name
import all Aesop.RuleTac
import all Aesop.RuleTac.Apply
import all Aesop.RuleTac.Basic
import all Aesop.RuleTac.Cases
import all Aesop.RuleTac.Descr
import all Aesop.RuleTac.ElabRuleTerm
import all Aesop.RuleTac.Forward
import all Aesop.RuleTac.Forward.Basic
import all Aesop.RuleTac.GoalDiff
import all Aesop.RuleTac.Preprocess
import all Aesop.RuleTac.RuleTerm
import all Aesop.RuleTac.Tactic
import all Aesop.Saturate
import all Aesop.Script.Check
import all Aesop.Script.CtorNames
import all Aesop.Script.GoalWithMVars
import all Aesop.Script.Main
import all Aesop.Script.OptimizeSyntax
import all Aesop.Script.SScript
import all Aesop.Script.ScriptM
import all Aesop.Script.SpecificTactics
import all Aesop.Script.Step
import all Aesop.Script.StructureDynamic
import all Aesop.Script.StructureStatic
import all Aesop.Script.Tactic
import all Aesop.Script.TacticState
import all Aesop.Script.UScript
import all Aesop.Script.UScriptToSScript
import all Aesop.Script.Util
import all Aesop.Search.ExpandSafePrefix
import all Aesop.Search.Expansion
import all Aesop.Search.Expansion.Basic
import all Aesop.Search.Expansion.Norm
import all Aesop.Search.Expansion.Simp
import all Aesop.Search.Main
import all Aesop.Search.Queue
import all Aesop.Search.Queue.Class
import all Aesop.Search.RuleSelection
import all Aesop.Search.SearchM
import all Aesop.Stats.Basic
import all Aesop.Stats.Extension
import all Aesop.Stats.File
import all Aesop.Stats.Report
import all Aesop.Tracing
import all Aesop.Tree.AddRapp
import all Aesop.Tree.Check
import all Aesop.Tree.Data
import all Aesop.Tree.Data.ForwardRuleMatches
import all Aesop.Tree.ExtractProof
import all Aesop.Tree.ExtractScript
import all Aesop.Tree.Free
import all Aesop.Tree.RunMetaM
import all Aesop.Tree.State
import all Aesop.Tree.Stats
import all Aesop.Tree.Tracing
import all Aesop.Tree.Traversal
import all Aesop.Tree.TreeM
import all Aesop.Tree.UnsafeQueue
import all Aesop.Util.Basic
import all Aesop.Util.EqualUpToIds
import all Aesop.Util.OrderedHashSet
import all Aesop.Util.Tactic
import all Aesop.Util.Tactic.Ext
import all Aesop.Util.Tactic.Unfold
import all Aesop.Util.Unfold
import all Aesop.Util.UnionFind
import all Aesop.Util.UnorderedArraySet
import all Batteries.Classes.Order
import all Batteries.Classes.RatCast
import all Batteries.CodeAction
import all Batteries.CodeAction.Attr
import all Batteries.CodeAction.Basic
import all Batteries.CodeAction.Deprecated
import all Batteries.CodeAction.Match
import all Batteries.CodeAction.Misc
import all Batteries.Control.AlternativeMonad
import all Batteries.Control.ForInStep.Basic
import all Batteries.Control.ForInStep.Lemmas
import all Batteries.Control.Lemmas
import all Batteries.Control.Nondet.Basic
import all Batteries.Data.Array.Basic
import all Batteries.Data.Array.Merge
import all Batteries.Data.BinomialHeap.Basic
import all Batteries.Data.Char
import all Batteries.Data.Char.AsciiCasing
import all Batteries.Data.Char.Basic
import all Batteries.Data.Except
import all Batteries.Data.Fin.Basic
import all Batteries.Data.Fin.Lemmas
import all Batteries.Data.List.Basic
import all Batteries.Data.List.Lemmas
import all Batteries.Data.List.Pairwise
import all Batteries.Data.List.Perm
import all Batteries.Data.MLList.Basic
import all Batteries.Data.Nat.Basic
import all Batteries.Data.Nat.Lemmas
import all Batteries.Data.UInt
import all Batteries.Lean.AttributeExtra
import all Batteries.Lean.Except
import all Batteries.Lean.Expr
import all Batteries.Lean.HashSet
import all Batteries.Lean.Meta.Basic
import all Batteries.Lean.Meta.DiscrTree
import all Batteries.Lean.Meta.Expr
import all Batteries.Lean.Meta.Inaccessible
import all Batteries.Lean.Meta.InstantiateMVars
import all Batteries.Lean.Meta.SavedState
import all Batteries.Lean.Meta.UnusedNames
import all Batteries.Lean.MonadBacktrack
import all Batteries.Lean.NameMapAttribute
import all Batteries.Lean.PersistentHashMap
import all Batteries.Lean.PersistentHashSet
import all Batteries.Lean.Position
import all Batteries.Lean.Syntax
import all Batteries.Lean.TagAttribute
import all Batteries.Linter
import all Batteries.Linter.Basic
import all Batteries.Linter.Frontend
import all Batteries.Linter.Misc
import all Batteries.Linter.Simp
import all Batteries.Linter.TypeClass
import all Batteries.Linter.UnnecessarySeqFocus
import all Batteries.Linter.UnreachableTactic
import all Batteries.Logic
import all Batteries.Logic.Equiv
import all Batteries.Tactic.Alias
import all Batteries.Tactic.Basic
import all Batteries.Tactic.Case
import all Batteries.Tactic.Congr
import all Batteries.Tactic.Exact
import all Batteries.Tactic.GeneralizeProofs
import all Batteries.Tactic.HelpCmd
import all Batteries.Tactic.Init
import all Batteries.Tactic.PermuteGoals
import all Batteries.Tactic.SeqFocus
import all Batteries.Tactic.Trans
import all Batteries.Tactic.Unreachable
import all Batteries.Util.Cache
import all Batteries.Util.ExtendedBinder
import all Batteries.Util.LibraryNote
import all Batteries.Util.ProofWanted
import all ImportGraph.Graph.TransitiveClosure
import all ImportGraph.Imports.FromSource
import all ImportGraph.Imports.ImportGraph
import all ImportGraph.Imports.Pretty
import all ImportGraph.Imports.Redundant
import all ImportGraph.Imports.RequiredModules
import all ImportGraph.Lean.EnvExtension
import all ImportGraph.Lean.Environment
import all ImportGraph.Lean.Json
import all ImportGraph.Lean.List
import all ImportGraph.Lean.MessageData
import all ImportGraph.Lean.PHashSet
import all ImportGraph.Lean.Syntax
import all ImportGraph.Shake.Algebra
import all ImportGraph.Shake.Basic
import all ImportGraph.Shake.Core
import all ImportGraph.Shake.DeclNeeds
import all ImportGraph.Shake.EnvExtension
import all ImportGraph.Shake.Environment
import all ImportGraph.Shake.Workspace
import all ImportGraph.Tools
import all ImportGraph.Tools.FindHome
import all ImportGraph.Tools.ImportDiff
import all ImportGraph.Tools.MinImports
import all ImportGraph.Tools.NormImports
import all ImportGraph.Tools.RedundantImports
import all ImportGraph.Tools.ShowImports
import all ImportGraph.Util.Diff.Basic
import all ImportGraph.Util.Diff.Message
import all ImportGraph.Util.Diff.Shake
import all ImportGraph.Util.Modules
import all ImportGraph.Util.TableMessage
import all ImportGraph.Widget.Collapsible
import all ImportGraph.Widget.Copy
import all ImportGraph.Widget.GoToModule
import all ImportGraph.WorkspaceModel.Base
import all ImportGraph.WorkspaceModel.Build
import all ImportGraph.WorkspaceModel.Model
import all ImportGraph.WorkspaceModel.Summary
import all ImportGraph.WorkspaceModel.Summary.Cache
import all ImportGraph.WorkspaceModel.Summary.Core
import all ImportGraph.WorkspaceModel.Summary.Get
import all LeanSearchClient
import all LeanSearchClient.Basic
import all LeanSearchClient.LoogleSyntax
import all LeanSearchClient.Syntax
import all Mathlib.Algebra.BigOperators.Group.List.Basic
import all Mathlib.Algebra.BigOperators.Group.List.Defs
import all Mathlib.Algebra.CharZero.Defs
import all Mathlib.Algebra.Divisibility.Basic
import all Mathlib.Algebra.Divisibility.Hom
import all Mathlib.Algebra.Divisibility.Units
import all Mathlib.Algebra.Field.Basic
import all Mathlib.Algebra.Field.Defs
import all Mathlib.Algebra.Field.Rat
import all Mathlib.Algebra.Group.Basic
import all Mathlib.Algebra.Group.Commute.Basic
import all Mathlib.Algebra.Group.Commute.Defs
import all Mathlib.Algebra.Group.Commute.Units
import all Mathlib.Algebra.Group.Defs
import all Mathlib.Algebra.Group.DivInvMonoid
import all Mathlib.Algebra.Group.Equiv.Basic
import all Mathlib.Algebra.Group.Equiv.Defs
import all Mathlib.Algebra.Group.Equiv.Opposite
import all Mathlib.Algebra.Group.Even
import all Mathlib.Algebra.Group.FunLike
import all Mathlib.Algebra.Group.Hom.Basic
import all Mathlib.Algebra.Group.Hom.Defs
import all Mathlib.Algebra.Group.Hom.Instances
import all Mathlib.Algebra.Group.InjSurj
import all Mathlib.Algebra.Group.Int.Defs
import all Mathlib.Algebra.Group.Int.Even
import all Mathlib.Algebra.Group.Invertible.Basic
import all Mathlib.Algebra.Group.Invertible.Defs
import all Mathlib.Algebra.Group.Irreducible.Defs
import all Mathlib.Algebra.Group.Irreducible.Lemmas
import all Mathlib.Algebra.Group.IsApply
import all Mathlib.Algebra.Group.IsCommutative
import all Mathlib.Algebra.Group.Monoid
import all Mathlib.Algebra.Group.Nat.Defs
import all Mathlib.Algebra.Group.Nat.Even
import all Mathlib.Algebra.Group.Nat.Hom
import all Mathlib.Algebra.Group.Opposite
import all Mathlib.Algebra.Group.Pi.Basic
import all Mathlib.Algebra.Group.Pi.Hom
import all Mathlib.Algebra.Group.Pi.Torsion
import all Mathlib.Algebra.Group.PowIterate
import all Mathlib.Algebra.Group.SelfInv
import all Mathlib.Algebra.Group.Semiconj.Basic
import all Mathlib.Algebra.Group.Semiconj.Defs
import all Mathlib.Algebra.Group.Semiconj.Units
import all Mathlib.Algebra.Group.Semigroup
import all Mathlib.Algebra.Group.Torsion
import all Mathlib.Algebra.Group.TypeTags.Basic
import all Mathlib.Algebra.Group.TypeTags.Hom
import all Mathlib.Algebra.Group.Units.Basic
import all Mathlib.Algebra.Group.Units.Defs
import all Mathlib.Algebra.Group.Units.Equiv
import all Mathlib.Algebra.Group.Units.Hom
import all Mathlib.Algebra.Group.WithOne.Defs
import all Mathlib.Algebra.Group.WithOne.Map
import all Mathlib.Algebra.GroupWithZero.Associated
import all Mathlib.Algebra.GroupWithZero.Basic
import all Mathlib.Algebra.GroupWithZero.Commute
import all Mathlib.Algebra.GroupWithZero.Defs
import all Mathlib.Algebra.GroupWithZero.Divisibility
import all Mathlib.Algebra.GroupWithZero.Equiv
import all Mathlib.Algebra.GroupWithZero.Hom
import all Mathlib.Algebra.GroupWithZero.InjSurj
import all Mathlib.Algebra.GroupWithZero.Invertible
import all Mathlib.Algebra.GroupWithZero.Nat
import all Mathlib.Algebra.GroupWithZero.NeZero
import all Mathlib.Algebra.GroupWithZero.Regular
import all Mathlib.Algebra.GroupWithZero.Semiconj
import all Mathlib.Algebra.GroupWithZero.Units.Basic
import all Mathlib.Algebra.GroupWithZero.Units.Lemmas
import all Mathlib.Algebra.GroupWithZero.WithZero
import all Mathlib.Algebra.HierarchyDesign
import all Mathlib.Algebra.NeZero
import all Mathlib.Algebra.Notation.Bracket
import all Mathlib.Algebra.Notation.Defs
import all Mathlib.Algebra.Notation.Pi.Basic
import all Mathlib.Algebra.Notation.Pi.Defs
import all Mathlib.Algebra.Notation.Prod
import all Mathlib.Algebra.Opposites
import all Mathlib.Algebra.Order.AddGroupWithTop
import all Mathlib.Algebra.Order.Group.Defs
import all Mathlib.Algebra.Order.Group.Int
import all Mathlib.Algebra.Order.Group.Lattice
import all Mathlib.Algebra.Order.Group.Nat
import all Mathlib.Algebra.Order.Group.OrderIso
import all Mathlib.Algebra.Order.Group.Synonym
import all Mathlib.Algebra.Order.Group.Unbundled.Abs
import all Mathlib.Algebra.Order.Group.Unbundled.Basic
import all Mathlib.Algebra.Order.Group.Unbundled.Int
import all Mathlib.Algebra.Order.Group.Units
import all Mathlib.Algebra.Order.GroupWithZero.Basic
import all Mathlib.Algebra.Order.GroupWithZero.Canonical
import all Mathlib.Algebra.Order.GroupWithZero.Defs
import all Mathlib.Algebra.Order.IsBotOne
import all Mathlib.Algebra.Order.Monoid.Canonical.Defs
import all Mathlib.Algebra.Order.Monoid.Defs
import all Mathlib.Algebra.Order.Monoid.NatCast
import all Mathlib.Algebra.Order.Monoid.OrderDual
import all Mathlib.Algebra.Order.Monoid.TypeTags
import all Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import all Mathlib.Algebra.Order.Monoid.Unbundled.Defs
import all Mathlib.Algebra.Order.Monoid.Unbundled.ExistsOfLE
import all Mathlib.Algebra.Order.Monoid.Unbundled.MinMax
import all Mathlib.Algebra.Order.Monoid.Unbundled.OrderDual
import all Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import all Mathlib.Algebra.Order.Monoid.Unbundled.TypeTags
import all Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import all Mathlib.Algebra.Order.Monoid.Units
import all Mathlib.Algebra.Order.Monoid.WithTop
import all Mathlib.Algebra.Order.Nonneg.Basic
import all Mathlib.Algebra.Order.Nonneg.Defs
import all Mathlib.Algebra.Order.Positive.Ring
import all Mathlib.Algebra.Order.Ring.Defs
import all Mathlib.Algebra.Order.Ring.Nat
import all Mathlib.Algebra.Order.Ring.Synonym
import all Mathlib.Algebra.Order.Ring.Unbundled.Basic
import all Mathlib.Algebra.Order.Ring.Unbundled.Rat
import all Mathlib.Algebra.Order.Sub.Basic
import all Mathlib.Algebra.Order.Sub.Defs
import all Mathlib.Algebra.Order.Sub.Unbundled.Basic
import all Mathlib.Algebra.Order.ZeroLEOne
import all Mathlib.Algebra.Prime.Defs
import all Mathlib.Algebra.Prime.Lemmas
import all Mathlib.Algebra.Regular.Basic
import all Mathlib.Algebra.Regular.Defs
import all Mathlib.Algebra.Ring.Basic
import all Mathlib.Algebra.Ring.Commute
import all Mathlib.Algebra.Ring.Defs
import all Mathlib.Algebra.Ring.GrindInstances
import all Mathlib.Algebra.Ring.Hom.Defs
import all Mathlib.Algebra.Ring.InjSurj
import all Mathlib.Algebra.Ring.Int.Defs
import all Mathlib.Algebra.Ring.Int.Parity
import all Mathlib.Algebra.Ring.Invertible
import all Mathlib.Algebra.Ring.Nat
import all Mathlib.Algebra.Ring.Parity
import all Mathlib.Algebra.Ring.Rat
import all Mathlib.Algebra.Ring.Semiconj
import all Mathlib.Algebra.Ring.Units
import all Mathlib.Basic.ExistsUnique
import all Mathlib.Basic.FunLike.Basic
import all Mathlib.Basic.FunLike.Embedding
import all Mathlib.Basic.FunLike.Equiv
import all Mathlib.Basic.IsEmpty.Basic
import all Mathlib.Basic.IsEmpty.Defs
import all Mathlib.Basic.Logic.Basic
import all Mathlib.Basic.Nonempty
import all Mathlib.Basic.Nontrivial.Basic
import all Mathlib.Basic.Nontrivial.Defs
import all Mathlib.Basic.SProd
import all Mathlib.Basic.Unique
import all Mathlib.Control.Applicative
import all Mathlib.Control.Basic
import all Mathlib.Control.Combinators
import all Mathlib.Control.EquivFunctor
import all Mathlib.Control.Functor
import all Mathlib.Control.Traversable.Basic
import all Mathlib.Data.Bool.Basic
import all Mathlib.Data.Fin.Basic
import all Mathlib.Data.Fin.SuccPred
import all Mathlib.Data.Int.Basic
import all Mathlib.Data.Int.Cast.Basic
import all Mathlib.Data.Int.Cast.Defs
import all Mathlib.Data.Int.Cast.Lemmas
import all Mathlib.Data.Int.Cast.Pi
import all Mathlib.Data.Int.DivMod
import all Mathlib.Data.Int.Init
import all Mathlib.Data.Int.Notation
import all Mathlib.Data.Int.Order.Basic
import all Mathlib.Data.Int.Sqrt
import all Mathlib.Data.List.Basic
import all Mathlib.Data.List.Defs
import all Mathlib.Data.List.Forall2
import all Mathlib.Data.List.InsertIdx
import all Mathlib.Data.List.Lex
import all Mathlib.Data.List.Monad
import all Mathlib.Data.List.Nodup
import all Mathlib.Data.List.Pairwise
import all Mathlib.Data.List.Perm.Basic
import all Mathlib.Data.List.TFAE
import all Mathlib.Data.List.TakeDrop
import all Mathlib.Data.NNRat.Defs
import all Mathlib.Data.Nat.Basic
import all Mathlib.Data.Nat.BinaryRec
import all Mathlib.Data.Nat.Cast.Basic
import all Mathlib.Data.Nat.Cast.Commute
import all Mathlib.Data.Nat.Cast.Defs
import all Mathlib.Data.Nat.Cast.NeZero
import all Mathlib.Data.Nat.Cast.Order.Basic
import all Mathlib.Data.Nat.Cast.Pi
import all Mathlib.Data.Nat.Find
import all Mathlib.Data.Nat.Init
import all Mathlib.Data.Nat.Notation
import all Mathlib.Data.Nat.Sqrt
import all Mathlib.Data.Option.Basic
import all Mathlib.Data.Option.Defs
import all Mathlib.Data.Option.NAry
import all Mathlib.Data.Ordering.Basic
import all Mathlib.Data.PNat.Basic
import all Mathlib.Data.PNat.Defs
import all Mathlib.Data.PNat.Equiv
import all Mathlib.Data.PNat.Notation
import all Mathlib.Data.Prod.Basic
import all Mathlib.Data.Prod.PProd
import all Mathlib.Data.Quot
import all Mathlib.Data.Rat.Cast.CharZero
import all Mathlib.Data.Rat.Cast.Defs
import all Mathlib.Data.Rat.Defs
import all Mathlib.Data.Rat.Init
import all Mathlib.Data.Rat.Lemmas
import all Mathlib.Data.Set.Basic
import all Mathlib.Data.Set.CoeSort
import all Mathlib.Data.Set.Defs
import all Mathlib.Data.Set.Disjoint
import all Mathlib.Data.Set.Function
import all Mathlib.Data.Set.Image
import all Mathlib.Data.Set.Inclusion
import all Mathlib.Data.Set.Insert
import all Mathlib.Data.Set.Operations
import all Mathlib.Data.Set.Prod
import all Mathlib.Data.Set.Restrict
import all Mathlib.Data.Set.Subsingleton
import all Mathlib.Data.Set.SymmDiff
import all Mathlib.Data.Sigma.Basic
import all Mathlib.Data.String.Defs
import all Mathlib.Data.Subtype
import all Mathlib.Data.Sum.Basic
import all Mathlib.Data.Vector.Basic
import all Mathlib.Data.Vector.Defs
import all Mathlib.Init
import all Mathlib.Lean.ContextInfo
import all Mathlib.Lean.Elab.InfoTree
import all Mathlib.Lean.Elab.Tactic.Basic
import all Mathlib.Lean.Elab.Tactic.Meta
import all Mathlib.Lean.Elab.Term
import all Mathlib.Lean.Environment
import all Mathlib.Lean.Expr.Basic
import all Mathlib.Lean.Expr.Rat
import all Mathlib.Lean.FoldEnvironment
import all Mathlib.Lean.GoalsLocation
import all Mathlib.Lean.Linter
import all Mathlib.Lean.MessageData.Trace
import all Mathlib.Lean.Meta
import all Mathlib.Lean.Meta.Basic
import all Mathlib.Lean.Meta.CongrTheorems
import all Mathlib.Lean.Meta.KAbstractPositions
import all Mathlib.Lean.Meta.RefinedDiscrTree
import all Mathlib.Lean.Meta.RefinedDiscrTree.Basic
import all Mathlib.Lean.Meta.RefinedDiscrTree.Encode
import all Mathlib.Lean.Meta.RefinedDiscrTree.Initialize
import all Mathlib.Lean.Meta.RefinedDiscrTree.Lookup
import all Mathlib.Lean.Meta.Simp
import all Mathlib.Lean.Name
import all Mathlib.Lean.PrettyPrinter.Delaborator
import all Mathlib.Logic.Embedding.Basic
import all Mathlib.Logic.Equiv.Basic
import all Mathlib.Logic.Equiv.Defs
import all Mathlib.Logic.Equiv.Option
import all Mathlib.Logic.Equiv.Prod
import all Mathlib.Logic.Equiv.Sum
import all Mathlib.Logic.Function.Basic
import all Mathlib.Logic.Function.Conjugate
import all Mathlib.Logic.Function.Defs
import all Mathlib.Logic.Function.Iterate
import all Mathlib.Logic.Function.ULift
import all Mathlib.Logic.OpClass
import all Mathlib.Logic.Pairwise
import all Mathlib.Logic.Relation
import all Mathlib.Logic.Relator
import all Mathlib.Order.Basic
import all Mathlib.Order.BooleanAlgebra.Basic
import all Mathlib.Order.BooleanAlgebra.Defs
import all Mathlib.Order.BooleanAlgebra.Set
import all Mathlib.Order.BoundedOrder.Basic
import all Mathlib.Order.BoundedOrder.Lattice
import all Mathlib.Order.Bounds.Defs
import all Mathlib.Order.Compare
import all Mathlib.Order.Defs.Lattice
import all Mathlib.Order.Defs.LinearOrder
import all Mathlib.Order.Defs.PartialOrder
import all Mathlib.Order.Defs.Prop
import all Mathlib.Order.Defs.Unbundled
import all Mathlib.Order.Disjoint
import all Mathlib.Order.GaloisConnection.Defs
import all Mathlib.Order.Heyting.Basic
import all Mathlib.Order.Hom.Basic
import all Mathlib.Order.Lattice
import all Mathlib.Order.Lex
import all Mathlib.Order.Max
import all Mathlib.Order.MinMax
import all Mathlib.Order.Monotone.Basic
import all Mathlib.Order.Monotone.Defs
import all Mathlib.Order.Nat
import all Mathlib.Order.Notation
import all Mathlib.Order.OrderDual
import all Mathlib.Order.PropInstances
import all Mathlib.Order.RelClasses
import all Mathlib.Order.RelIso.Basic
import all Mathlib.Order.SymmDiff
import all Mathlib.Order.TypeTags
import all Mathlib.Order.ULift
import all Mathlib.Order.WithBot
import all Mathlib.Tactic.AdaptationNote
import all Mathlib.Tactic.ApplyAt
import all Mathlib.Tactic.ApplyCongr
import all Mathlib.Tactic.ApplyWith
import all Mathlib.Tactic.Attr.Core
import all Mathlib.Tactic.Attr.Register
import all Mathlib.Tactic.Basic
import all Mathlib.Tactic.Basify.Attr
import all Mathlib.Tactic.Bound.Attribute
import all Mathlib.Tactic.Bound.Init
import all Mathlib.Tactic.ByCases
import all Mathlib.Tactic.ByContra
import all Mathlib.Tactic.CasesM
import all Mathlib.Tactic.Check
import all Mathlib.Tactic.Choose
import all Mathlib.Tactic.ClearExcept
import all Mathlib.Tactic.ClearExclamation
import all Mathlib.Tactic.Clear_
import all Mathlib.Tactic.ClickSuggestions
import all Mathlib.Tactic.ClickSuggestions.Apply
import all Mathlib.Tactic.ClickSuggestions.ApplyAt
import all Mathlib.Tactic.ClickSuggestions.FindPremises
import all Mathlib.Tactic.ClickSuggestions.GRewrite
import all Mathlib.Tactic.ClickSuggestions.Rewrite
import all Mathlib.Tactic.ClickSuggestions.SectionState
import all Mathlib.Tactic.ClickSuggestions.TryPremises
import all Mathlib.Tactic.ClickSuggestions.Unfold
import all Mathlib.Tactic.ClickSuggestions.Util
import all Mathlib.Tactic.Coe
import all Mathlib.Tactic.Common
import all Mathlib.Tactic.CongrExclamation
import all Mathlib.Tactic.CongrM
import all Mathlib.Tactic.Constructor
import all Mathlib.Tactic.Contrapose
import all Mathlib.Tactic.Conv
import all Mathlib.Tactic.Convert
import all Mathlib.Tactic.Core
import all Mathlib.Tactic.CrossRefAttribute
import all Mathlib.Tactic.DSimpPercent
import all Mathlib.Tactic.DeclarationNames
import all Mathlib.Tactic.DefEqAbuse
import all Mathlib.Tactic.DefEqTransformations
import all Mathlib.Tactic.DepRewrite
import all Mathlib.Tactic.DeprecateTo
import all Mathlib.Tactic.Eqns
import all Mathlib.Tactic.ErwQuestion
import all Mathlib.Tactic.ExistsI
import all Mathlib.Tactic.Ext
import all Mathlib.Tactic.ExtendDoc
import all Mathlib.Tactic.ExtractGoal
import all Mathlib.Tactic.FBinop
import all Mathlib.Tactic.FailIfNoProgress
import all Mathlib.Tactic.FastInstance
import all Mathlib.Tactic.Find
import all Mathlib.Tactic.Finiteness.Attr
import all Mathlib.Tactic.FunProp
import all Mathlib.Tactic.FunProp.Attr
import all Mathlib.Tactic.FunProp.Core
import all Mathlib.Tactic.FunProp.Decl
import all Mathlib.Tactic.FunProp.Elab
import all Mathlib.Tactic.FunProp.FunctionData
import all Mathlib.Tactic.FunProp.Mor
import all Mathlib.Tactic.FunProp.Theorems
import all Mathlib.Tactic.FunProp.ToBatteries
import all Mathlib.Tactic.FunProp.Types
import all Mathlib.Tactic.GCongr
import all Mathlib.Tactic.GCongr.Core
import all Mathlib.Tactic.GCongr.ForwardAttr
import all Mathlib.Tactic.GRewrite
import all Mathlib.Tactic.GRewrite.Core
import all Mathlib.Tactic.GRewrite.Elab
import all Mathlib.Tactic.GrindAttrs
import all Mathlib.Tactic.GuardGoalNums
import all Mathlib.Tactic.GuardHypNums
import all Mathlib.Tactic.HaveI
import all Mathlib.Tactic.HigherOrder
import all Mathlib.Tactic.Hint
import all Mathlib.Tactic.InferParam
import all Mathlib.Tactic.Inhabit
import all Mathlib.Tactic.IrreducibleDef
import all Mathlib.Tactic.Lemma
import all Mathlib.Tactic.Lift
import all Mathlib.Tactic.Linter
import all Mathlib.Tactic.Linter.DeclType
import all Mathlib.Tactic.Linter.DeprecatedSyntaxLinter
import all Mathlib.Tactic.Linter.DirectoryDependency
import all Mathlib.Tactic.Linter.DocPrime
import all Mathlib.Tactic.Linter.DocString
import all Mathlib.Tactic.Linter.EmptyLine
import all Mathlib.Tactic.Linter.FlexibleLinter
import all Mathlib.Tactic.Linter.HashCommandLinter
import all Mathlib.Tactic.Linter.HaveILetI
import all Mathlib.Tactic.Linter.HaveLetLinter
import all Mathlib.Tactic.Linter.Header
import all Mathlib.Tactic.Linter.InternalConstructor
import all Mathlib.Tactic.Linter.Lint
import all Mathlib.Tactic.Linter.LongDeclaration
import all Mathlib.Tactic.Linter.MinImports
import all Mathlib.Tactic.Linter.Multigoal
import all Mathlib.Tactic.Linter.NumericProjection
import all Mathlib.Tactic.Linter.OverlappingInstances
import all Mathlib.Tactic.Linter.PPRoundtrip
import all Mathlib.Tactic.Linter.PrivateModule
import all Mathlib.Tactic.Linter.Style
import all Mathlib.Tactic.Linter.SyntaxBased
import all Mathlib.Tactic.Linter.TacticDocumentation
import all Mathlib.Tactic.Linter.UnusedInstancesInType
import all Mathlib.Tactic.Linter.UnusedTactic
import all Mathlib.Tactic.Linter.UpstreamableDecl
import all Mathlib.Tactic.Linter.Whitespace
import all Mathlib.Tactic.MinImports
import all Mathlib.Tactic.MkIffOfInductiveProp
import all Mathlib.Tactic.Monotonicity.Attr
import all Mathlib.Tactic.Nontriviality
import all Mathlib.Tactic.Nontriviality.Core
import all Mathlib.Tactic.NormNum.Basic
import all Mathlib.Tactic.NormNum.Core
import all Mathlib.Tactic.NormNum.Inv
import all Mathlib.Tactic.NormNum.Pow
import all Mathlib.Tactic.NormNum.Result
import all Mathlib.Tactic.NthRewrite
import all Mathlib.Tactic.Observe
import all Mathlib.Tactic.OfNat
import all Mathlib.Tactic.PPWithUniv
import all Mathlib.Tactic.Push
import all Mathlib.Tactic.Push.Attr
import all Mathlib.Tactic.RSuffices
import all Mathlib.Tactic.Recover
import all Mathlib.Tactic.Relation.Rfl
import all Mathlib.Tactic.Rename
import all Mathlib.Tactic.RenameBVar
import all Mathlib.Tactic.Ring
import all Mathlib.Tactic.Ring.Basic
import all Mathlib.Tactic.Ring.Common
import all Mathlib.Tactic.Ring.PNat
import all Mathlib.Tactic.Ring.RingNF
import all Mathlib.Tactic.Says
import all Mathlib.Tactic.ScopedNS
import all Mathlib.Tactic.Set
import all Mathlib.Tactic.SetNotationForOrder
import all Mathlib.Tactic.Setm
import all Mathlib.Tactic.SimpIntro
import all Mathlib.Tactic.SimpRw
import all Mathlib.Tactic.Simproc.ExistsAndEq
import all Mathlib.Tactic.Simps
import all Mathlib.Tactic.Simps.Basic
import all Mathlib.Tactic.Simps.NotationClass
import all Mathlib.Tactic.SplitIfs
import all Mathlib.Tactic.Spread
import all Mathlib.Tactic.Subsingleton
import all Mathlib.Tactic.Substs
import all Mathlib.Tactic.SuccessIfFailWithMsg
import all Mathlib.Tactic.SudoSetOption
import all Mathlib.Tactic.SwapVar
import all Mathlib.Tactic.TFAE
import all Mathlib.Tactic.TacticAnalysis
import all Mathlib.Tactic.TacticAnalysis.Declarations
import all Mathlib.Tactic.Tauto
import all Mathlib.Tactic.TermCongr
import all Mathlib.Tactic.ToAdditive
import all Mathlib.Tactic.ToDual
import all Mathlib.Tactic.ToExpr
import all Mathlib.Tactic.ToFun
import all Mathlib.Tactic.ToLevel
import all Mathlib.Tactic.Trace
import all Mathlib.Tactic.Translate.Attributes
import all Mathlib.Tactic.Translate.Core
import all Mathlib.Tactic.Translate.Expr
import all Mathlib.Tactic.Translate.GuessName
import all Mathlib.Tactic.Translate.Reorder
import all Mathlib.Tactic.Translate.TagUnfoldBoundary
import all Mathlib.Tactic.Translate.ToAdditive
import all Mathlib.Tactic.Translate.ToDual
import all Mathlib.Tactic.Translate.UnfoldBoundary
import all Mathlib.Tactic.TryThis
import all Mathlib.Tactic.TypeStar
import all Mathlib.Tactic.UnsetOption
import all Mathlib.Tactic.Use
import all Mathlib.Tactic.Variable
import all Mathlib.Tactic.WLOG
import all Mathlib.Tactic.Widget.Calc
import all Mathlib.Tactic.Widget.CongrM
import all Mathlib.Tactic.Widget.Conv
import all Mathlib.Tactic.Widget.LibraryRewrite
import all Mathlib.Tactic.Widget.SelectInsertParamsClass
import all Mathlib.Tactic.Widget.SelectPanelUtils
import all Mathlib.Util.AddRelatedDecl
import all Mathlib.Util.AtLocation
import all Mathlib.Util.AtomM
import all Mathlib.Util.AtomM.Recurse
import all Mathlib.Util.CodeActions
import all Mathlib.Util.CodeActions.BinderPlicity
import all Mathlib.Util.CompileInductive
import all Mathlib.Util.CountHeartbeats
import all Mathlib.Util.Delaborators
import all Mathlib.Util.Notation3
import all Mathlib.Util.PPOptions
import all Mathlib.Util.ParseCommand
import all Mathlib.Util.PrintSorries
import all Mathlib.Util.Qq
import all Mathlib.Util.Tactic
import all Mathlib.Util.TermReduce
import all Mathlib.Util.TransImports
import all Mathlib.Util.VersoRoles
import all Mathlib.Util.WhatsNew
import all Mathlib.Util.WithWeakNamespace
import all Plausible
import all Plausible.Arbitrary
import all Plausible.ArbitraryFueled
import all Plausible.Attr
import all Plausible.DeriveArbitrary
import all Plausible.DeriveShrinkable
import all Plausible.Functions
import all Plausible.Gen
import all Plausible.Random
import all Plausible.Sampleable
import all Plausible.Shrinkable
import all Plausible.Tactic
import all Plausible.Testable
import all ProofWidgets.Cancellable
import all ProofWidgets.Compat
import all ProofWidgets.Component.Basic
import all ProofWidgets.Component.FilterDetails
import all ProofWidgets.Component.MakeEditLink
import all ProofWidgets.Component.OfRpcMethod
import all ProofWidgets.Component.Panel.Basic
import all ProofWidgets.Component.RefreshComponent
import all ProofWidgets.Data.Html
import all ProofWidgets.Data.Html.Basic
import all ProofWidgets.Data.Html.Elab
import all ProofWidgets.Data.Html.Jsx
import all ProofWidgets.Util
import all Qq
import all Qq.AssertInstancesCommute
import all Qq.Commands
import all Qq.Delab
import all Qq.ForLean.Do
import all Qq.ForLean.ReduceEval
import all Qq.ForLean.ToExpr
import all Qq.Macro
import all Qq.Match
import all Qq.MatchImpl
import all Qq.MetaM
import all Qq.Simp
import all Qq.SortLocalDecls
import all Qq.Typ
import all Tests.PrivateHistory
import all Zcash.Accounting.PoolEffects.Spec
import all Zcash.Chain.Historical.ActionCompositionProofs
import all Zcash.Chain.Historical.BranchExec
import all Zcash.Chain.Historical.BranchHistoryProofs
import all Zcash.Chain.Historical.BranchJournal
import all Zcash.Chain.Historical.BranchLedgerProofs
import all Zcash.Chain.Historical.BranchProofs
import all Zcash.Chain.Historical.BranchSourceProofs
import all Zcash.Chain.Historical.BranchSpec
import all Zcash.Chain.Historical.CutProofs
import all Zcash.Chain.Historical.Domain
import all Zcash.Chain.Historical.LedgerProofs
import all Zcash.Chain.Historical.NoteTreeActionProofs
import all Zcash.Chain.Historical.NoteTreeProofs
import all Zcash.Chain.Historical.NoteTreeSpec
import all Zcash.Chain.Historical.PoolCompositionProofs
import all Zcash.Chain.Historical.PoolLedgerSpec
import all Zcash.Chain.Historical.PreferenceExec
import all Zcash.Chain.Historical.PreferenceProofs
import all Zcash.Chain.Historical.PreferenceSpec
import all Zcash.Chain.Historical.RegistryProofs
import all Zcash.Chain.Historical.SaplingBalanceProofs
import all Zcash.Chain.Historical.SaplingCompositionProofs
import all Zcash.Chain.Historical.SaplingFixedProofs
import all Zcash.Chain.Historical.SaplingHistoryProofs
import all Zcash.Chain.Historical.SaplingHistorySpec
import all Zcash.Chain.Historical.SaplingProvenanceProofs
import all Zcash.Chain.Historical.SaplingReadbackProofs
import all Zcash.Chain.Historical.SaplingTreeProofs
import all Zcash.Chain.Historical.SaplingTreeSpec
import all Zcash.Chain.Historical.ScriptLocalExec
import all Zcash.Chain.Historical.SeedBranchProofs
import all Zcash.Chain.Historical.SeedCheckpointSpec
import all Zcash.Chain.Historical.SeedExec
import all Zcash.Chain.Historical.SeedIssuanceSpec
import all Zcash.Chain.Historical.SeedProofs
import all Zcash.Chain.Historical.SeedSpec
import all Zcash.Chain.Historical.SeedTraceProofs
import all Zcash.Chain.Historical.SelectionExec
import all Zcash.Chain.Historical.SelectionProofs
import all Zcash.Chain.Historical.SelectionSpec
import all Zcash.Chain.Historical.ShieldedCheckedTreeProofs
import all Zcash.Chain.Historical.ShieldedHistoryProofs
import all Zcash.Chain.Historical.ShieldedHistorySpec
import all Zcash.Chain.Historical.ShieldedMixedProofs
import all Zcash.Chain.Historical.Witness.Exec
import all Zcash.Chain.Historical.Witness.IntervalExec
import all Zcash.Chain.Historical.Witness.IntervalSpec
import all Zcash.Chain.Historical.Witness.ObserverExec
import all Zcash.Chain.Historical.Witness.ObserverSpec
import all Zcash.Chain.Historical.Witness.Retained
import all Zcash.Chain.Historical.Witness.Spec
import all Zcash.Chain.Historical.WorkProofs
import all Zcash.Chain.Historical.WorkSpec
import all Zcash.Chain.Retained
import all Zcash.Header.Equihash
import all Zcash.Pools.Orchard.NoteTree.Witness.Exec
import all Zcash.Pools.Orchard.NoteTree.Witness.Spec
import all Zcash.Pools.Sapling.NoteTree.CodecProofs
import all Zcash.Pools.Sapling.NoteTree.Compression
import all Zcash.Pools.Sapling.NoteTree.CompressionProofs
import all Zcash.Pools.Sapling.Statement.Balance
import all Zcash.Pools.Sapling.Statement.Proofs
import all Zcash.Primitives.Blake2b.CompressionProofs
import all Zcash.Primitives.Blake2b.Proofs
import all Zcash.Primitives.Blake2b256.Compression.Proofs
import all Zcash.Primitives.Blake2b256.Proofs
import all Zcash.Primitives.Equihash.Bits
import all Zcash.Primitives.Equihash.Blocks
import all Zcash.Primitives.Equihash.Codec
import all Zcash.Primitives.Equihash.Exec
import all Zcash.Primitives.Equihash.Spec
import all Zcash.Primitives.Sha256.Exec
import all Zcash.Primitives.Sha256.Fips.Fast
import all Zcash.Primitives.Sha256.Fips.Impl
import all Zcash.Primitives.Sha256.Fips.Lengths
import all Zcash.Primitives.Sha256.Fips.Spec
import all Zcash.Primitives.Sha256.Fips.Vec
import all Zcash.Runtime.Historical.BranchProbe
import all Zcash.Runtime.Historical.BranchRuntime
import all Zcash.Runtime.Historical.Frames
import all Zcash.Runtime.Historical.History
import all Zcash.Runtime.Historical.NoteTree
import all Zcash.Runtime.Historical.Protocol
import all Zcash.Runtime.Historical.SaplingTree
import all Zcash.Runtime.Historical.ScriptBackend
import all Zcash.Runtime.Historical.ScriptTrace
import all Zcash.Runtime.Historical.SelectionProbe
import all Zcash.Runtime.Historical.WitnessProbe
import all Zcash.Runtime.LegacyIdentity.Sha256
import all Zcash.Runtime.SignatureDigest.Blake2b
import all Zcash.Validation.Historical.ActionAuthorizationExec
import all Zcash.Validation.Historical.ActionAuthorizationOwnership
import all Zcash.Validation.Historical.ActionAuthorizationProofs
import all Zcash.Validation.Historical.ConcreteBlakeExec
import all Zcash.Validation.Historical.ConcreteBlakeProofs
import all Zcash.Validation.Historical.ConcreteEquihash
import all Zcash.Validation.Historical.NoteTreeNativeSpec
import all Zcash.Validation.Historical.NoteTreeOccurrenceProofs
import all Zcash.Validation.Historical.PoolEffectsProofs
import all Zcash.Validation.Historical.PoolEffectsSpec
import all Zcash.Validation.Historical.PoolReceiptOwnership
import all Zcash.Validation.Historical.PoolStateEffectsProofs
import all Zcash.Validation.Historical.SaplingAuthorizationProofs
import all Zcash.Validation.Historical.SaplingBalanceProofs
import all Zcash.Validation.Historical.SaplingBalanceSpec
import all Zcash.Validation.Historical.SaplingConstructionProofs
import all Zcash.Validation.Historical.SaplingOwnership
import all Zcash.Validation.Historical.SaplingTreeOccurrenceProofs
import all Zcash.Validation.Historical.SaplingTreePreparationProofs
import all Zcash.Validation.Historical.SaplingTreeValidationProofs
import all Zcash.Validation.Historical.ScriptLocalExec
import all Zcash.Validation.Historical.ScriptShaExec
import all Zcash.Validation.Historical.ShieldedEvents
import all Zcash.Validation.Historical.ShieldedInventory
import all Zcash.Validation.Historical.V5PreparedContextProofs
-- END generated private audit imports

namespace Tests.SelectionDependencies

open Lean Elab Command Meta
open Zcash.Chain.Historical Zcash.Chain.Historical.Branch Zcash.Chain.Historical.Selection
open Zcash.Validation.Historical Zcash.Primitives.Historical
open Zcash.Header.Compact

-- These independently written contracts prevent weakening a headline by adding
-- a premise or replacing the represented eligible set by a different one.
private def maximalContract : Prop := ∀ {p : Interpreters} {root : Path} {s : Book} {t : Tip},
  Registry p root s → winner s = some t → Greatest s.tips s.limits s.current.active t

private def workContract : Prop := ∀ {p : Interpreters} {path : Path},
  Certified p path → SourceTotal path path.state.chainWork

private def staleContract : Prop := ∀ {s : Book} {key : Ticket} {check : Checker Id},
  plan s ≠ .ok key → publish check s key = ⟨s, .stale, 0⟩

private def publicationContract : Prop :=
  ∀ {p : Interpreters} {root : Path} {s : Book} {key : Ticket} {check : Checker Id},
    Managed p root s → Refines p check → (publish check s key).status = .published →
    let next := (publish check s key).book
    ∃ t base old fresh,
      key = ticket s t ∧ Greatest s.tips s.limits s.current.active t ∧
      Permitted s.limits s.current.active s.current.active ∧
      rewind s.current.generation s.current.active (handles s t) = .ok base ∧
      base.records.length = key.ancestor ∧ Extension p base old s.current.active ∧
      Extension p base fresh next.current.active ∧ fresh.map Edge.source = (replacement s t).map Candidate.source ∧
      next.current = (switchM check s.current (handles s t) (replacement s t)).published ∧
      (switchM check s.current (handles s t) (replacement s t)).failure = none ∧
      Matches next.current.active t.path ∧ Certified p next.current.active ∧
      s.current.generation < next.current.generation

private def auditContract : Prop := ∀ (s : Book) (k : Nat) (check : Checker Id) (key : Ticket),
  winner (audit s k).1 = winner s ∧ publish check (audit s k).1 key = publish check s key

private def receiptContract : Prop := ∀ {s : Book} {rank : Nat} {x : Candidate} {parent candidate},
  checkedAt s rank x = .ok (parent, candidate) →
  (∀ t ∈ s.tips, t.rank ≠ rank) ∧
  ∃ n, (rank, n) ∈ s.notices ∧ ∃ t ∈ s.tips,
    t.rank = n.parent ∧ parent = ⟨t.path, s.current.generation⟩ ∧ candidate = x ∧
    x.source.raw = n.source.raw ∧ n.source.receivedAt ≤ x.source.receivedAt ∧ x.source.receivedAt < 2^64

private def clockContract : Prop := ∀ e : RuleError,
  classify (.prepare (.prepare e)) = .timeDeferred ↔ e = .localFuture

private def ordinalContract : Prop := ∀ {p : Interpreters} {root : Path} {s : Book},
  Registry p root s → ∀ n : Notice, first s n = none →
    (∀ r a, (r, a) ∈ s.notices → r < (register s n).2) ∧
    (∀ t ∈ s.tips, t.rank < (register s n).2)

private def bindingContract : Prop := ∀ {check : Checker Id} {s : Book} {rank : Nat}
    {x : Candidate} {c : Controller} {candidate : Candidate} {ok : Checked c candidate},
  checkedAt s rank x = .ok (c, candidate) → check c candidate = .ok ok →
  ∃ n, (rank, n) ∈ s.notices ∧ ∃ t ∈ s.tips,
    t.rank = n.parent ∧ AttemptFor n x.source ∧
    ∃ checked : Checked ⟨t.path, s.current.generation⟩ x,
      check ⟨t.path, s.current.generation⟩ x = .ok checked ∧
      (completeM check s rank x).1.tips = ⟨rank, (install checked).active⟩ :: s.tips ∧
      (install checked).active.records = recorded checked :: t.path.records ∧
      (recorded checked).source = x.source ∧ (recorded checked).before = t.path.state ∧
      (recorded checked).issued = s.current.generation + 1

/-- Inspect private bodies as well as public declarations. No private name is
an exemption: substitutions, externs and unsafe code are rejected at every
project edge. Runtime reachability follows bodies, not just signatures. -/
private meta def closure (env : Environment) (root : Name) (runtime := false) : CommandElabM NameSet := do
  let mut seen : NameSet := {}
  let mut todo := #[root]
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some info := env.find? n | throwError "missing dependency {n} of {root}"
    if Zcash.Meta.unreviewedRuntime env n info then
      throwError "unreviewed project substitution: {n}"
    if runtime && (match info with | .opaqueInfo _ => true | _ => false) then
      -- These two partial stream readers are the existing framing boundary.
      unless [`Zcash.Runtime.Historical.Frames.readBody, `Zcash.Runtime.Historical.Frames.discardOversizedFrame].contains
          ((privateToUserName? n).getD n) do throwError "opaque project body on runtime path: {n}"
    let deps := if runtime then
        match info with
        | .defnInfo d => d.value.getUsedConstants
        | _ => #[]
      else info.getUsedConstantsAsSet.toArray
    for dep in deps do
      if (`Zcash).isPrefixOf ((privateToUserName? dep).getD dep) then todo := todo.push dep
  return seen

set_option maxHeartbeats 3000000 in
run_cmd do
  let env ← getEnv
  let checks := [
    (``work_unique, [``workFor_eq_some_iff]),
    (``genesis_header_work, [``GenesisOrigin, ``workFor_eq_some_iff]),
    (``edge_work, [``Branch.SourceEdge, ``workFor_eq_some_iff]),
    (``stored_total, [``genesis_work, ``edge_work, ``SourceTotal]),
    (``greatest, [``choose_best, ``eligible_iff, ``stored_total, ``total_unique]),
    (``source_greatest, [``greatest, ``Forward.fullSource, ``FullSource.accepted]),
    (``reorder, [``choose_perm, ``eligible_iff]),
    (``checkedAt_info, [``checkedAt, ``findTip, ``AttemptFor]),
    (``register_fresh_rank, [``register, ``Registry]),
    (``register_same_key, [``register, ``Notice.key]),
    (``complete_attempt_binding, [``checkedAt_info, ``complete_success, ``recorded]),
    (``complete_preserves_observation, [``complete_preserves_first, ``register_same_key]),
    (``complete_duplicate, [``checkedAt, ``completeM]),
    (``pure_attempt_receipts, [``validate_steps, ``MixedBlockValidation.finish_success_steps]),
    (``retry_after_deferral, [``attempt_ready, ``completeM, ``AttemptFor]),
    (``attempt_stales_ticket, [``complete_attempt_advances, ``stale_owner]),
    (``clock_status_iff, [``RetryableHeader, ``classify]),
    (``consensus_time_rejected, [``classify]),
    (``localFuture_mono, [``SourceLocalFuture]),
    (``headerChecks_localFuture_iff, [``headerChecks, ``SourceLocalFuture]),
    (``register_idempotent, [``register_rank, ``register]),
    (``managed_start, [``registry_start]),
    (``Managed.afterReceive, [``registry_register, ``receive]),
    (``Managed.afterComplete, [``registry_complete, ``complete_keeps]),
    (``Managed.afterRewind, [``common_cut, ``rewind_cut, ``rewindKnown]),
    (``incumbent, [``permitted_match, ``eligible_iff]),
    (``stale_owner, [``stale, ``ticket]),
    (``common_cut, [``rewind, ``replacement, ``originals]),
    (``stale, [``plan, ``publishM, ``ticket]),
    (``bound, [``plan, ``publishM, ``switchM, ``replacement]),
    (``refused, [``bound, ``switch_fresh, ``stale]),
    (``publication, [``greatest, ``common_cut, ``rebuild_history, ``switch_success]),
    (``replay, [``publication, ``replay_equivalence]),
    (``authorized, [``publication, ``switch_fullSource]),
    (``provenance, [``Managed.afterPublish, ``Certified]),
    (``audit_independent, [``audit, ``winner, ``publish]),
    (``selected_supply, [``Seed.audit_supply, ``Managed.afterPublish])]
  for (name, needed) in checks do
    let some (.thmInfo info) := env.find? name | throwError "not a theorem: {name}"
    let used ← closure env name
    for dep in needed do
      unless used.contains dep do throwError "missing {dep}: {name}"
    let axioms ← collectAxioms name
    for n in axioms do
      unless [``Classical.choice, ``propext, ``Quot.sound].contains n do
        throwError "unexpected axiom {n}: {name}"
    logInfo m!"SELECTION_TYPE {name}: {info.type}"
    IO.println s!"SELECTION_PROOF {name} {info.type.hash} axioms {axioms} needs {needed}"
  liftTermElabM do
    for (name, expected) in [(``greatest, ``maximalContract), (``stored_total, ``workContract),
        (``stale, ``staleContract), (``publication, ``publicationContract),
        (``audit_independent, ``auditContract), (``checkedAt_info, ``receiptContract),
        (``clock_status_iff, ``clockContract), (``register_fresh_rank, ``ordinalContract),
        (``complete_attempt_binding, ``bindingContract)] do
      let statement := (← getConstInfo name).type
      let contract ← unfoldDefinition (mkConst expected)
      unless ← isDefEq statement contract do throwError "changed headline: {name}"
  -- Source predicates and their constructors must not delegate to the
  -- executable score, selector, publisher, or compact work implementation.
  for root in [``SourceCompactTarget, ``SourceCompactWork, ``GenesisWork, ``EdgeWork,
      ``SourceTotal.genesis, ``SourceTotal.step, ``Permitted, ``Greatest,
      ``AttemptFor, ``RetryableHeader, ``SourceLocalFuture] do
    let used ← closure env root true
    let info ← getConstInfo root
    let direct := info.getUsedConstantsAsSet
    for bad in [``Zcash.Header.Compact.workFor, ``decodeCompact, ``score, ``winner, ``eligible, ``choose,
        ``assess, ``publishM, ``switchM, ``Seed.audit, ``checkedAt, ``classify, ``headerChecks] do
      if used.contains bad || direct.contains bad then
        throwError "source predicate {root} depends on executable {bad}"
  -- Reachability starts at the real IO entrypoint and traverses private
  -- dispatch, checker, receipt reuse and the atomic publication path.
  let calls ← closure env ``Zcash.Runtime.Historical.BranchProbe.run true
  for required in [``Zcash.Runtime.Historical.SelectionProbe.operate, ``receive, ``register,
      ``completeM, ``checkedAt, ``plan, ``nominate, ``winner, ``eligible, ``score, ``choose,
      ``publishM, ``ticket, ``handles, ``replacement, ``Edge.result, ``MixedBlockValidation.Accepted.receipts,
      ``switchM, ``rewindKnown, ``validateM, ``classify, ``AttemptFor, ``headerChecks,
      ``Zcash.Runtime.Historical.ScriptTrace.capture, ``MixedBlockValidation.finishM] do
    unless calls.contains required do throwError "disconnected runtime actor: {required}"
  IO.println "SELECTION_GUARDS checked"

#print axioms Zcash.Chain.Historical.Selection.greatest
#print axioms Zcash.Chain.Historical.Selection.stored_total
#print axioms Zcash.Chain.Historical.Selection.publication
#print axioms Zcash.Chain.Historical.Selection.authorized
#print axioms Zcash.Chain.Historical.Selection.provenance
#print axioms Zcash.Chain.Historical.Selection.audit_independent

end Tests.SelectionDependencies
