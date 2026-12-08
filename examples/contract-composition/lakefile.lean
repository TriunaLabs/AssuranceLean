import Lake
open Lake DSL
package reportComposition
require assuranceLean from "../../project"
require reportIssuer from "issuer"
require reportReader from "reviewer"
@[default_target]
lean_lib ReportComposition
@[default_target]
lean_exe composition_controls where
  root := `Controls
