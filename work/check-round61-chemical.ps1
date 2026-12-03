$ErrorActionPreference = 'Stop'
$formal = 'E:/Articles/Nonlinear dynamic mechanisms in a RDC/formal'
$lean = Join-Path $formal 'tooling/lean-4.19.0-windows/bin/lean.exe'
$sources = Join-Path (Split-Path $PSScriptRoot) 'outputs'
$dest = Join-Path $PSScriptRoot 'round61-chemical'
$null = New-Item -ItemType Directory -Path $dest -Force
$libs = Get-ChildItem -Directory "$formal/.lake/packages" |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
  Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($dest, (Join-Path $PSScriptRoot 'TriplePointC-check'), $PSScriptRoot) + $libs) -join ';'
$env:LEAN_NUM_THREADS = '2'
$module = 'TriplePointCActiveChemicalSlope'
$modules = @('TriplePointCChemicalVariance','TriplePointCBlowupSource',$module)
$report = @(& $lean --version)
Push-Location $sources
try {
  foreach ($unit in $modules) {
    $diagnostics = @(& $lean -o (Join-Path $dest "$unit.olean") "$unit.lean" 2>&1)
    if ($LASTEXITCODE -ne 0 -or $diagnostics.Count -gt 0) { throw ($diagnostics -join [Environment]::NewLine) }
    $report += "$unit compiled: exit 0; SHA256 $((Get-FileHash "$unit.lean").Hash)"
  }
} finally { Pop-Location }
$names = @('ChemicalVariance.exp_variance_lower','ChemicalVariance.velocity_variance_lower',
  'ChemicalVariance.integrated_velocity_variance','sourcePoint','reactionSources','rescaledReactionSources',
  'reaction_source_neighborhood','selected_blowup_source_budget','selected_blowup_source_vanishes',
  'activeChemicalSlope','activeChemicalSlope_eq','active_exponent_floor',
  'activeChemicalSlope_variance','l2_window_of_active_chemical_remainder','encounter_blowup_activeChemicalSlope')
$audit = Join-Path $dest 'Audit.lean'
@("import $module",'import TriplePointCBlowupSource') + @($names | ForEach-Object { "#print axioms TriplePointC.$_" }) |
  Set-Content -Encoding utf8 -LiteralPath $audit
$lines = @(& $lean $audit 2>&1)
if ($LASTEXITCODE -ne 0) {throw ($lines -join [Environment]::NewLine)}
$lines = (($lines -join [Environment]::NewLine) -replace ',\r?\n\s+', ', ') -split '\r?\n'
if ($lines.Count -ne $names.Count) {throw "Unexpected audit: $lines"}
for ($i=0; $i -lt $names.Count; $i++) {
  $name = "TriplePointC.$($names[$i])"
  if ($lines[$i] -eq "'$name' does not depend on any axioms") {continue}
  if (-not $lines[$i].StartsWith("'$name' depends on axioms: ") -or $lines[$i] -notmatch '\[([^\]]*)\]$') {throw $lines[$i]}
  foreach ($ax in $Matches[1].Split(',')) {
    if ($ax.Trim() -notin @('propext','Classical.choice','Quot.sound')) {throw $lines[$i]}
  }
}
$report += "Fresh import: exit 0; audited declarations: $($names.Count)"
$report += $lines
$report | Set-Content -Encoding utf8 -LiteralPath (Join-Path $sources "$module-audit.txt")
$report
