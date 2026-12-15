import Lean.Elab.ParseImportsFast

/- Read headers with Lake's parser, without elaborating or executing vendored modules. -/
def main : IO Unit := do
  let input ← IO.getStdin
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let path := line.trimAsciiEnd.toString
    let header ← Lean.parseImports' (← IO.FS.readFile path) path
    IO.println <| Lean.Json.compress <| Lean.toJson (header.imports.map fun i => i.module.toString)
