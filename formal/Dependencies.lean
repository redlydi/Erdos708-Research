import Erdos708
import Lean.Util.FoldConsts

open Lean in
run_cmd do
  let env ← getEnv
  let localName := fun (n : Name) => Id.run do
    let some idx := env.getModuleIdxFor? n | return false
    return `Erdos708 |>.isPrefixOf env.header.moduleNames[idx.toNat]!
  for (n, ci) in env.constants.toList do
    if localName n then
      let deps := ci.getUsedConstantsAsSet.toList.filter localName
      IO.println (Json.compress (toJson (n.toString, deps.map Name.toString)))
