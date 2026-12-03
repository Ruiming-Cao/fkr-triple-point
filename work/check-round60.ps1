$ErrorActionPreference = 'Stop'
$formal = 'E:/Articles/Nonlinear dynamic mechanisms in a RDC/formal'
$lean = Join-Path $formal 'tooling/lean-4.19.0-windows/bin/lean.exe'
$sources = Join-Path (Split-Path $PSScriptRoot) 'outputs'
$build = Join-Path $PSScriptRoot 'round60-integration'
$null = New-Item -ItemType Directory -Path $build -Force
$libraries = Get-ChildItem -Directory "$formal/.lake/packages" |
  ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' } |
  Where-Object { Test-Path -LiteralPath $_ }
$env:LEAN_PATH = (@($build, (Join-Path $PSScriptRoot 'round58-checked'),
  (Join-Path $PSScriptRoot 'TriplePointC-check'), $PSScriptRoot) + $libraries) -join ';'
$env:LEAN_NUM_THREADS = '2'
$report = @(& $lean --version)
$modules = @('TriplePointCBlowupScale','TriplePointCDyadicScales',
  'TriplePointCDilationTransfer','TriplePointCDyadicTangents')
Push-Location -LiteralPath $sources
try {
  foreach ($module in $modules) {
    $path = "$module.lean"
    $diagnostics = @(& $lean -o (Join-Path $build "$module.olean") $path 2>&1)
    if ($LASTEXITCODE -ne 0) { throw "$module compilation failed: $diagnostics" }
    $report += "$module compiled: exit 0; SHA256 $((Get-FileHash -LiteralPath $path).Hash)"
    $report += $diagnostics
  }
} finally { Pop-Location }
$names = @('DyadicTangentsAt','all_scales_iff_dyadic_tangents',
  'DyadicTangentConjecture','finalConjecture_iff_dyadic_tangents')
$auditPath = Join-Path $build 'Audit.lean'
@('import TriplePointCDyadicTangents') + @($names | ForEach-Object { "#print axioms TriplePointC.$_" }) |
  Set-Content -LiteralPath $auditPath -Encoding utf8
$raw = @(& $lean $auditPath 2>&1)
if ($LASTEXITCODE -ne 0) { throw "Independent import failed: $raw" }
$entries = (($raw -join [Environment]::NewLine) -replace ',\r?\n[ \t]+', ', ') -split '\r?\n'
if ($entries.Count -ne $names.Count) { throw "Unexpected audit output: $raw" }
for ($i = 0; $i -lt $names.Count; $i++) {
  $prefix = "'TriplePointC.$($names[$i])' depends on axioms: "
  $entry = $entries[$i]
  if ($entry -eq "'TriplePointC.$($names[$i])' does not depend on any axioms") { continue }
  if (-not $entry.StartsWith($prefix) -or $entry -notmatch '\[([^\]]*)\]$') { throw $entry }
  foreach ($ax in $Matches[1].Split(',')) {
    if ($ax.Trim() -notin @('propext','Classical.choice','Quot.sound')) { throw $entry }
  }
}
$report += 'Fresh import: exit 0; audited declarations in the top-level module: 4'
$report += $entries
$report | Set-Content -LiteralPath (Join-Path $sources 'TriplePointCDyadicTangents-audit.txt') -Encoding utf8
$report
