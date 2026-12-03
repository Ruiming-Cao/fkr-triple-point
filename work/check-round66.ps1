param([string[]]$Modules = @('TriplePointCFanSideSelection','TriplePointCIncomingSideReadout','TriplePointCScaleReadout'))
$ErrorActionPreference = 'Stop'
$formal = 'E:/Articles/Nonlinear dynamic mechanisms in a RDC/formal'
$lean = Join-Path $formal 'tooling/lean-4.19.0-windows/bin/lean.exe'
$src = Join-Path (Split-Path $PSScriptRoot) 'outputs'
$dest = Join-Path $PSScriptRoot 'round66-checked'
$null = New-Item -ItemType Directory -Path $dest -Force
$libs = Get-ChildItem -Directory "$formal/.lake/packages" | ForEach-Object { Join-Path $_.FullName '.lake/build/lib/lean' }
$env:LEAN_PATH = (@($dest,(Join-Path $PSScriptRoot 'round62-checked'),(Join-Path $PSScriptRoot 'round61-chemical'),(Join-Path $PSScriptRoot 'round58-checked'),(Join-Path $PSScriptRoot 'TriplePointC-check'),(Join-Path $PSScriptRoot 'r64anchor'),$PSScriptRoot) + $libs) -join ';'
$env:LEAN_NUM_THREADS = '2'
$report = @(& $lean --version)
$checks = @()
$imports = @()
Push-Location $src
try {
  foreach ($mod in $Modules) {
    $source = "$mod.lean"
    $diag = @(& $lean -o (Join-Path $dest "$mod.olean") $source 2>&1)
    if ($LASTEXITCODE -ne 0 -or $diag.Count -gt 0) { throw ($diag -join [Environment]::NewLine) }
    $report += "$mod compiled: exit 0; SHA256 $((Get-FileHash $source).Hash)"
    $imports += "import $mod"
    $ns = ''
    foreach ($line in Get-Content -LiteralPath $source -Encoding utf8) {
      if ($line -match '^namespace\s+(\S+)') { $ns = $Matches[1] }
      if ($line -match '^(?:noncomputable )?(?:theorem|lemma|def|abbrev|inductive|structure)\s+([^\s{(:]+)') { $checks += "$ns.$($Matches[1])" }
    }
  }
} finally { Pop-Location }
$audit = Join-Path $dest 'Audit.lean'
$imports + @($checks | ForEach-Object { "#print axioms $_" }) | Set-Content -LiteralPath $audit -Encoding utf8
$raw = @(& $lean $audit 2>&1)
if ($LASTEXITCODE -ne 0) { throw ($raw -join [Environment]::NewLine) }
$lines = (($raw -join [Environment]::NewLine) -replace ',\r?\n\s+', ', ') -split '\r?\n'
if ($lines.Count -ne $checks.Count) { throw "Unexpected audit: $raw" }
for ($i=0; $i -lt $checks.Count; $i++) {
  $name = $checks[$i]
  if ($lines[$i] -eq "'$name' does not depend on any axioms") {continue}
  if (-not $lines[$i].StartsWith("'$name' depends on axioms: ") -or $lines[$i] -notmatch '\[([^\]]*)\]$') {throw $lines[$i]}
  foreach ($ax in $Matches[1].Split(',')) {
    if ($ax.Trim() -notin @('propext','Classical.choice','Quot.sound')) {throw $lines[$i]}
  }
}
$report += "Fresh import: exit 0; audited public declarations: $($checks.Count)"
$report += $lines
if (($Modules -join ',') -ceq 'TriplePointCFanSideSelection,TriplePointCIncomingSideReadout,TriplePointCScaleReadout') {
  $report | Set-Content -LiteralPath (Join-Path $src 'TriplePointC-round66-audit.txt') -Encoding utf8
}
$report




