import HD001.AllSets
import Lean.Util.CollectAxioms

/-! Audit-only commands. This file supplies no lemmas to the proof. -/

#print HD001.Vec
#print HD001.lin
#print HD001.supT
#print HD001.extSup
#print HD001.gaussianSup
#print HD001.imageSum
#print HD001.diamCoeff
#print HD001.signedWidth
#print HD001.pairScale
#print HD001.qValue
#print HD001.endpoint
#print HD001.Process
#print HD001.Weak
#print HD001.Budget
#print HD001.PsiTwoLE
#print HD001.scales
#print HD001.Bound
#print HD001.dx
#print HD001.gamma
#print FoML.ToMathlib.stdGaussianPi
#print HD001.uniformError
#print HD001.errorNorm
#print HD001.universal
#print HD001.oscThreshold
#print HD001.badPairs
#check HD001.planVershynin
#check HD001.planVershynin_allSets
#check HD001.planVershynin_allSets_expanded
#check HD001.planVershynin_certified
#check HD001.integrable_of_psiTwo
#check HD001.repair_laplace
#check HD001.bilinear
#check HD001.split_exists
#check HD001.gaussian_growth
#check HD001.Columns.arbitrary
#check HD001.Columns.finite
#check HD001.Columns.pair_tail
#check HD001.planVershynin_expanded
#check HD001.normalized_oscillation
#check HD001.pair_budget
#check HD001.repair_offset
#print axioms HD001.planVershynin
#print axioms HD001.planVershynin_allSets
#print axioms HD001.planVershynin_allSets_expanded
#print axioms HD001.planVershynin_certified
#print axioms HD001.Columns.suprema_measurable
#print axioms HD001.universal_pos
#print axioms HD001.integrable_of_psiTwo
#print axioms HD001.planVershynin_expanded
#print axioms HD001.normalized_oscillation
#print axioms HD001.Columns.arbitrary
#print axioms HD001.Columns.finite
#print axioms HD001.Columns.finite_square
#print axioms HD001.Columns.cutMax_sq
#print axioms HD001.realized_error_sq_le
#print axioms HD001.mass_sq_sum
#print axioms HD001.fairCut_actualDiagonal
#print axioms HD001.Columns.process
#print axioms HD001.mgf_of_square
#print axioms HD001.cross_square
#print axioms HD001.pair_budget
#print axioms HD001.bilinear
#print axioms HD001.Process.proxy
#print axioms HD001.Process.selected_offset
#print axioms HD001.Process.scalar
#print axioms HD001.Weak.product
#print axioms HD001.Weak.productRight
#print axioms HD001.repair_laplace
#print axioms HD001.repair_offset
#print axioms HD001.Prior.good_prior
#print axioms HD001.Prior.shift_ineq
#print axioms HD001.Prior.center_ineq
#print axioms HD001.Bound.laplaceToSquare
#print axioms HD001.split_exists
#print axioms HD001.Fcost_le
#print axioms HD001.gaussian_growth
#print axioms HD001.twoCuts_imp
#print axioms HD001.dilation_identity
#print axioms HD001.Columns.pair_tail_finite
#print axioms HD001.Columns.pair_tail
#print axioms HD001.Columns.badPairs_meas
#print axioms HD001.gaussianSup_integrable
#print axioms HD001.signed_integrable
#print axioms FoML.ToMathlib.integral_iSup_linear_le
#print axioms FoML.ToMathlib.gaussian_max_lower_explicit

open Lean in
set_option maxHeartbeats 4000000 in
run_cmd do
  let env ← getEnv
  let expected : Array Name := #[`Foundation, `HD001.FairCut, `HD001.Pathwise, `HD001.PairAlgebra, `FoML.ToMathlib.GaussianPi, `FoML.ToMathlib.GaussianTail, `FoML.ToMathlib.GaussianMaxLower, `FoML.ToMathlib.GaussianIntegrationByParts, `FoML.ToMathlib.LogSumExp, `FoML.ToMathlib.SudakovFernique, `FoML.ToMathlib.GaussianSudakov, `HD001.Budget, `HD001.Weak, `HD001.MixtureAlgebra, `HD001.Selection, `HD001.Square, `HD001.GaussianGeometry, `HD001.Tree, `HD001.Anchors, `HD001.Bilinear, `HD001.Column, `HD001.Application, `HD001.Arbitrary, `HD001.Main, `HD001.PairTail, `HD001.Oscillation, `HD001.AllSets]
  let mut seen : Array Name := #[]
  let mut nModules : Nat := 0
  let mut nTheorems : Nat := 0
  let mut nDecls : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (Name.isPrefixOf `HD001 mod) || (Name.isPrefixOf `FoML mod) || mod == `Foundation then
      if !expected.contains mod || seen.contains mod then
        throwError "unexpected module or duplicate {mod}"
      seen := seen.push mod
      nModules := nModules + 1
      let mut nt : Nat := 0
      for c in data.constNames, ci in data.constants do
        if let .axiomInfo _ := ci then throwError "local axiom declaration: {c}"
        if let .thmInfo _ := ci then nt := nt + 1
        nDecls := nDecls + 1
        let axioms ← collectAxioms c
        let kind := match ci with
          | .thmInfo _ => "theorem"
          | _ => "other"
        let joined := String.intercalate "," ((axioms.toList.map (fun a => a.toString)).mergeSort)
        logInfo m!"DECL|{mod.toString}|{kind}|{c.toString}|{joined}"
        for ax in axioms do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            throwError "{c} uses unexpected axiom {ax}"
      nTheorems := nTheorems + nt
      logInfo m!"Audited {mod}, {nt} proof declarations, {data.constNames.size} declarations"
  for m in expected do
    if !seen.contains m then throwError "missing module {m}"
  if nModules != 27 || nTheorems < 600 || nDecls < 800 then throwError "incomplete audit"
  logInfo m!"AUDIT PASSED, {nModules} modules, {nTheorems} proof declarations, {nDecls} declarations"
