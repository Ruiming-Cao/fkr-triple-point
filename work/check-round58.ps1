$ErrorActionPreference = 'Stop'
$formal = 'E:/Articles/Nonlinear dynamic mechanisms in a RDC/formal'
$lean = Join-Path $formal 'tooling/lean-4.19.0-windows/bin/lean.exe'
$outputs = Join-Path (Split-Path $PSScriptRoot) 'outputs'
$auditDir = Join-Path $PSScriptRoot 'round58-checked'
$null = New-Item -ItemType Directory -Path $auditDir -Force
$libraries = Get-ChildItem -Directory "$formal/.lake/packages" |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
  Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($auditDir,(Join-Path $PSScriptRoot 'TriplePointC-check'),$PSScriptRoot) + $libraries) -join ';'
$env:LEAN_NUM_THREADS = '2'
$modules = @('TriplePointCProfileLayers','TriplePointCFanFluxPrimitive',
  'TriplePointCFanWedgeAlgebra','TriplePointCHalfWedgeGreen','TriplePointCGlobalProfileGreen',
  'TriplePointCAllowedFamily')
$checks = @('import TriplePointCAllowedFamily')
$report = @(& $lean --version)
Push-Location -LiteralPath $outputs
try {
  foreach ($module in $modules) {
    $source = "$module.lean"
    $build = @(& $lean -o (Join-Path $auditDir "$module.olean") $source 2>&1)
    if ($LASTEXITCODE -ne 0 -or $build.Count -ne 0) { throw "$module build diagnostics: $build" }
    $report += "$module compiled: exit 0; SHA256 $((Get-FileHash -LiteralPath $source).Hash)"
    foreach ($line in Get-Content -Encoding utf8 -LiteralPath $source) {
      if ($line -match '^(theorem|def)\s+([^\s{(:]+)') {
        $checks += "#print axioms TriplePointC.Profile.$($Matches[2])"
      }
    }
  }
} finally { Pop-Location }
$auditSource = Join-Path $auditDir 'Audit.lean'
$checks | Set-Content -LiteralPath $auditSource -Encoding utf8
$rawAudit = @(& $lean $auditSource 2>&1)
$audited = (($rawAudit -join [Environment]::NewLine) -replace ',\r?\n[ \t]+', ', ') -split '\r?\n'
if ($LASTEXITCODE -ne 0 -or $audited.Count -ne ($checks.Count-1)) {
  $audited | Write-Output
  throw "Fresh import exited $LASTEXITCODE and returned $($audited.Count) lines for $($checks.Count-1) declarations."
}
for ($i=0; $i -lt $audited.Count; $i++) {
  $name = $checks[$i+1].Substring('#print axioms '.Length)
  $entry = [string]$audited[$i]
  if ($entry -eq "'$name' does not depend on any axioms") { continue }
  if (-not $entry.StartsWith("'$name' depends on axioms: [") -or
      $entry -notmatch '\[([^\]]*)\]$') { throw $entry }
  foreach ($axiom in $Matches[1].Split(',')) {
    if ($axiom.Trim() -notin @('propext','Classical.choice','Quot.sound')) { throw $entry }
  }
}
$report += "Fresh import: exit 0; audited public declarations: $($audited.Count)"
$report += $audited
$report | Set-Content -LiteralPath (Join-Path $outputs 'TriplePointCAllowedFamily-audit.txt') -Encoding utf8
$report | Select-Object -First 8
